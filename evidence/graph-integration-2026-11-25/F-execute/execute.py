"""Execution of untrusted commands inside scratch workspaces.

The boundary is narrow, and it is not a sandbox:

* the child *environment* is deny-list scrubbed before spawn (tokens, API keys,
  cloud/SSH/browser session material) — variable names only;
* the command runs as its own process group (POSIX ``start_new_session``) or
  inside a Job Object (Windows), and the whole descendant tree is terminated on
  timeout and on exit.

Everything else is unrestricted: the child runs with the caller's identity and
can read credential files (``~/.ssh/id_ed25519`` was measured readable), write
anywhere the caller can, and open sockets. ``scrub_env`` is a name filter, not a
credential boundary.

Output is captured through files rather than pipes because a detached descendant
that inherits a pipe keeps the parent blocked in ``communicate()`` well past the
timeout; with files the wait is bounded by ``timeout_s`` plus a bounded kill
grace (``_KILL_GRACE_S``). Commands must be passed as argument vectors — never
shell strings.
"""

from __future__ import annotations

import ctypes
import os
import signal
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

ISOLATION = "env-scrubbed-scratch"

#: Seconds to wait for the tree to die after a timeout before giving up on it.
_KILL_GRACE_S = 5

_DENY_SUBSTRINGS = (
    "token",
    "secret",
    "password",
    "credential",
    "api_key",
    "apikey",
    "keytab",
    "passfile",
    # measured gaps: pointers to credential material that survived the list
    "netrc",
    "askpass",
)
_DENY_PREFIXES = (
    "aws_",
    "azure_",
    "gcp_",
    "google_",
    "ssh_",
    "vault_",
    "pgpass",
    "kube",
    "docker_",
)

# Windows Job Object constants (winnt.h).
_JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x00002000
_JOB_OBJECT_EXTENDED_LIMIT_INFORMATION = 9


class _IO_COUNTERS(ctypes.Structure):
    _fields_ = [
        ("ReadOperationCount", ctypes.c_uint64),
        ("WriteOperationCount", ctypes.c_uint64),
        ("OtherOperationCount", ctypes.c_uint64),
        ("ReadTransferCount", ctypes.c_uint64),
        ("WriteTransferCount", ctypes.c_uint64),
        ("OtherTransferCount", ctypes.c_uint64),
    ]


class _JOBOBJECT_BASIC_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("PerProcessUserTimeLimit", ctypes.c_int64),
        ("PerJobUserTimeLimit", ctypes.c_int64),
        ("LimitFlags", ctypes.c_uint32),
        ("MinimumWorkingSetSize", ctypes.c_size_t),
        ("MaximumWorkingSetSize", ctypes.c_size_t),
        ("ActiveProcessLimit", ctypes.c_uint32),
        ("Affinity", ctypes.c_size_t),
        ("PriorityClass", ctypes.c_uint32),
        ("SchedulingClass", ctypes.c_uint32),
    ]


class _JOBOBJECT_EXTENDED_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [
        ("BasicLimitInformation", _JOBOBJECT_BASIC_LIMIT_INFORMATION),
        ("IoInfo", _IO_COUNTERS),
        ("ProcessMemoryLimit", ctypes.c_size_t),
        ("JobMemoryLimit", ctypes.c_size_t),
        ("PeakProcessMemoryUsed", ctypes.c_size_t),
        ("PeakJobMemoryUsed", ctypes.c_size_t),
    ]


@dataclass(frozen=True)
class RunResult:
    exit_code: int
    stdout: str
    stderr: str
    timed_out: bool
    isolation: str
    cwd: str
    #: Tree-kill mechanism installed for this run: "job-object", "process-group"
    #: or "none". Records the mechanism, not a verified kill; a failing POSIX
    #: killpg is not distinguished from a successful one.
    tree_kill: str = "none"


def scrub_env(env: dict[str, str]) -> dict[str, str]:
    """Return ``env`` minus credential-bearing variables."""
    clean: dict[str, str] = {}
    for name, value in env.items():
        lowered = name.lower()
        if lowered.startswith(_DENY_PREFIXES):
            continue
        if any(marker in lowered for marker in _DENY_SUBSTRINGS):
            continue
        clean[name] = value
    return clean


def _kernel32() -> ctypes.WinDLL:
    return ctypes.WinDLL("kernel32", use_last_error=True)


def _create_kill_on_close_job() -> int | None:
    """Create a Job Object that kills its members when the last handle closes."""
    if os.name != "nt":
        return None
    try:
        k32 = _kernel32()
        k32.CreateJobObjectW.restype = ctypes.c_void_p
        k32.CreateJobObjectW.argtypes = [ctypes.c_void_p, ctypes.c_wchar_p]
        job = k32.CreateJobObjectW(None, None)
        if not job:
            return None
        info = _JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
        info.BasicLimitInformation.LimitFlags = _JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        k32.SetInformationJobObject.restype = ctypes.c_int
        k32.SetInformationJobObject.argtypes = [
            ctypes.c_void_p,
            ctypes.c_int,
            ctypes.c_void_p,
            ctypes.c_uint32,
        ]
        ok = k32.SetInformationJobObject(
            ctypes.c_void_p(job),
            _JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
            ctypes.byref(info),
            ctypes.sizeof(info),
        )
        if not ok:
            k32.CloseHandle(ctypes.c_void_p(job))
            return None
        return int(job)
    except (AttributeError, OSError):
        return None


def _assign_to_job(job: int, proc: subprocess.Popen) -> bool:
    handle = getattr(proc, "_handle", None)
    if not handle:
        return False
    k32 = _kernel32()
    k32.AssignProcessToJobObject.restype = ctypes.c_int
    k32.AssignProcessToJobObject.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
    return bool(k32.AssignProcessToJobObject(ctypes.c_void_p(job), ctypes.c_void_p(int(handle))))


def _terminate_tree(proc: subprocess.Popen, job: int | None) -> None:
    """Kill the command and every descendant that is still in its group/job."""
    if job is not None:
        k32 = _kernel32()
        k32.TerminateJobObject.restype = ctypes.c_int
        k32.TerminateJobObject.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
        k32.TerminateJobObject(ctypes.c_void_p(job), 124)
    if os.name != "nt":
        try:
            os.killpg(proc.pid, signal.SIGKILL)
            return
        except (ProcessLookupError, PermissionError):
            pass
    if proc.poll() is None:
        proc.kill()


def _close_job(job: int | None) -> None:
    if job is None:
        return
    k32 = _kernel32()
    k32.CloseHandle.restype = ctypes.c_int
    k32.CloseHandle.argtypes = [ctypes.c_void_p]
    k32.CloseHandle(ctypes.c_void_p(job))


def _read_capture(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


def run_command(argv: list[str], cwd: Path, timeout_s: int) -> RunResult:
    """Run ``argv`` in ``cwd`` with a scrubbed environment and timeout.

    On return no descendant of ``argv`` is left running: the process group
    (POSIX) or Job Object (Windows) is terminated on timeout and closed on exit.
    """
    if isinstance(argv, str):
        raise TypeError("argv must be a sequence of arguments, never a shell string")
    arg_list = [str(arg) for arg in argv]
    workdir = Path(cwd)
    env = scrub_env(dict(os.environ))

    popen_kwargs: dict[str, object] = {
        "cwd": str(workdir),
        "env": env,
        "stdin": subprocess.DEVNULL,
        "shell": False,
    }
    if os.name == "nt":
        # Give the tree its own group; the Job Object below is the real boundary.
        popen_kwargs["creationflags"] = subprocess.CREATE_NEW_PROCESS_GROUP
    else:
        popen_kwargs["start_new_session"] = True

    timed_out = False
    tree_kill = "process-group" if os.name != "nt" else "none"
    job = _create_kill_on_close_job()

    with tempfile.TemporaryDirectory(
        prefix="frontier-exec-", ignore_cleanup_errors=True
    ) as capture_dir:
        out_path = Path(capture_dir) / "stdout"
        err_path = Path(capture_dir) / "stderr"
        with out_path.open("wb") as out_file, err_path.open("wb") as err_file:
            try:
                proc = subprocess.Popen(  # noqa: S603 - argv is explicit, shell=False
                    arg_list,
                    stdout=out_file,
                    stderr=err_file,
                    **popen_kwargs,  # type: ignore[arg-type]
                )
            except BaseException:
                _close_job(job)
                raise
            try:
                # Assignment is inside the guarded block: an exception here must
                # still terminate the child and close the job handle.
                if job is not None and _assign_to_job(job, proc):
                    tree_kill = "job-object"
                try:
                    proc.wait(timeout=timeout_s)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    _terminate_tree(proc, job)
                    try:
                        proc.wait(timeout=_KILL_GRACE_S)
                    except subprocess.TimeoutExpired:  # pragma: no cover - unkillable child
                        proc.kill()
                        proc.wait(timeout=_KILL_GRACE_S)
            finally:
                # Descendants must not outlive the command, including after a
                # normal exit where a detached grandchild would otherwise linger.
                _terminate_tree(proc, job)
                _close_job(job)
        stdout = _read_capture(out_path)
        stderr = _read_capture(err_path)

    if timed_out:
        return RunResult(
            exit_code=124,
            stdout=stdout,
            stderr=f"timed out after {timeout_s}s",
            timed_out=True,
            isolation=ISOLATION,
            cwd=str(workdir.resolve()),
            tree_kill=tree_kill,
        )
    return RunResult(
        exit_code=proc.returncode,
        stdout=stdout,
        stderr=stderr,
        timed_out=False,
        isolation=ISOLATION,
        cwd=str(workdir.resolve()),
        tree_kill=tree_kill,
    )
