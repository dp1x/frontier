"""Untrusted experiment execution: env scrubbing, timeout, descendant containment."""

import os
import subprocess
import sys
import time
from pathlib import Path

from frontier import execute as execute_module
from frontier.execute import run_command, scrub_env

# The child spawns a grandchild and then blocks (or exits). The grandchild writes
# a *start* file immediately and a *done* file only after sleeping, so a missing
# done file is evidence of a kill only when the start file proves it existed.
_GRANDCHILD = """\
import os, sys, time
from pathlib import Path
start, done, delay = Path(sys.argv[1]), Path(sys.argv[2]), float(sys.argv[3])
start.write_text(str(os.getpid()), encoding="utf-8")
time.sleep(delay)
done.write_text(str(os.getpid()), encoding="utf-8")
"""

_CHILD = """\
import json, os, subprocess, sys, time
from pathlib import Path
grandchild, start, done, delay, mode, sleep_s, record = sys.argv[1:8]
proc = subprocess.Popen(
    [sys.executable, grandchild, start, done, delay], close_fds=(mode == "closed")
)
Path(record).write_text(
    json.dumps({"child": os.getpid(), "grandchild": proc.pid}), encoding="utf-8"
)
time.sleep(float(sleep_s))
"""


def _scripts(tmp_path: Path) -> tuple[Path, Path]:
    grandchild = tmp_path / "grandchild.py"
    grandchild.write_text(_GRANDCHILD, encoding="utf-8")
    child = tmp_path / "child.py"
    child.write_text(_CHILD, encoding="utf-8")
    return child, grandchild


def _paths(tmp_path: Path) -> tuple[Path, Path, Path]:
    return (
        tmp_path / "grandchild_start.txt",
        tmp_path / "grandchild_done.txt",
        tmp_path / "child.json",
    )


def _argv(
    child: Path,
    grandchild: Path,
    paths: tuple[Path, Path, Path],
    delay: str,
    mode: str,
    child_sleep: str,
) -> list[str]:
    start, done, record = paths
    return [
        sys.executable,
        str(child),
        str(grandchild),
        str(start),
        str(done),
        delay,
        mode,
        child_sleep,
        str(record),
    ]


def test_scrub_env_drops_tokens_and_keys():
    dirty = {
        "PATH": "/usr/bin",
        "GITHUB_TOKEN": "secret",
        "OPENAI_API_KEY": "sk-x",
        "AWS_SECRET_ACCESS_KEY": "x",
        "SSH_AUTH_SOCK": "/tmp/ssh",
        "HARMLESS": "ok",
        "XAI_API_KEY": "x",
    }
    clean = scrub_env(dirty)
    assert "GITHUB_TOKEN" not in clean
    assert "OPENAI_API_KEY" not in clean
    assert "AWS_SECRET_ACCESS_KEY" not in clean
    assert "SSH_AUTH_SOCK" not in clean
    assert "XAI_API_KEY" not in clean
    assert clean["HARMLESS"] == "ok"
    assert "PATH" in clean


def test_scrub_env_drops_credential_pointers():
    # `frontier.execute` probes found these reaching the child: they are paths
    # or config handles to credential material even when the value is not itself
    # a secret.
    dirty = {
        "KUBECONFIG": "/home/u/.kube/config",
        "NETRC": "/home/u/.netrc",
        "DOCKER_CONFIG": "/home/u/.docker",
        "GIT_ASKPASS": "/usr/lib/git-core/git-gui--askpass",
        "KUBE_CONTEXT": "prod",
        "HARMLESS_MARKER": "ok",
    }
    clean = scrub_env(dirty)
    for dropped in ("KUBECONFIG", "NETRC", "DOCKER_CONFIG", "GIT_ASKPASS", "KUBE_CONTEXT"):
        assert dropped not in clean
    assert clean["HARMLESS_MARKER"] == "ok"


def test_run_command_captures_output_in_scratch(tmp_path: Path, monkeypatch):
    monkeypatch.setenv("LEAK_TOKEN", "should-not-appear")
    result = run_command(
        ["python", "-c", "import os,sys; sys.stdout.write(os.environ.get('LEAK_TOKEN','ABSENT'))"],
        cwd=tmp_path,
        timeout_s=15,
    )
    assert result.exit_code == 0
    assert result.stdout == "ABSENT"
    assert result.isolation == "env-scrubbed-scratch"
    assert result.cwd == str(tmp_path.resolve())


def test_run_command_timeout(tmp_path: Path):
    result = run_command(
        ["python", "-c", "import time; time.sleep(30)"],
        cwd=tmp_path,
        timeout_s=1,
    )
    assert result.timed_out is True
    assert result.exit_code != 0


def test_run_command_rejects_shell_strings(tmp_path: Path):
    try:
        run_command("echo pwned", cwd=tmp_path, timeout_s=5)  # type: ignore[arg-type]
        raised = False
    except (TypeError, ValueError):
        raised = True
    assert raised


def test_tree_kill_mechanism_is_reported(tmp_path: Path):
    # This asserts the mechanism that was installed, not that a kill happened;
    # the behavioural tests below carry the evidence that it works.
    result = run_command([sys.executable, "-c", "pass"], cwd=tmp_path, timeout_s=10)
    expected = "job-object" if os.name == "nt" else "process-group"
    assert result.tree_kill == expected


def test_grandchild_beacon_control(tmp_path: Path):
    """Oracle check: the done beacon really is written when nothing kills the tree."""
    _, grandchild = _scripts(tmp_path)
    start, done, _ = _paths(tmp_path)
    proc = subprocess.Popen(
        [sys.executable, str(grandchild), str(start), str(done), "0.3"], close_fds=True
    )
    proc.wait(timeout=15)
    assert start.exists() and done.exists()


def test_run_command_terminates_descendants_on_timeout(tmp_path: Path):
    child, grandchild = _scripts(tmp_path)
    paths = _paths(tmp_path)
    run_dir = tmp_path / "run"
    run_dir.mkdir()

    started = time.monotonic()
    result = run_command(
        _argv(child, grandchild, paths, "3", "closed", "30"), cwd=run_dir, timeout_s=2
    )
    wall_s = time.monotonic() - started

    assert result.timed_out is True
    assert wall_s < 6.0
    # Non-vacuity: the child ran and the grandchild existed before the kill.
    assert paths[2].exists(), "child never ran"
    assert paths[0].exists(), "grandchild never started; beacon-absence would be vacuous"
    time.sleep(2.5)
    assert not paths[1].exists(), "grandchild survived the timeout kill"


def test_run_command_timeout_is_not_extended_by_descendant_holding_handles(tmp_path: Path):
    """A descendant holding the inherited handles must not stretch the timeout.

    Before the temp-file capture + tree-kill change this returned after ~8 s.
    """
    child, grandchild = _scripts(tmp_path)
    paths = _paths(tmp_path)
    run_dir = tmp_path / "run"
    run_dir.mkdir()

    started = time.monotonic()
    result = run_command(
        _argv(child, grandchild, paths, "8", "inherit", "30"), cwd=run_dir, timeout_s=2
    )
    wall_s = time.monotonic() - started

    assert result.timed_out is True
    assert wall_s < 6.0
    assert paths[0].exists(), "grandchild never started"
    time.sleep(2.0)
    assert not paths[1].exists()


def test_run_command_kills_descendants_after_normal_exit(tmp_path: Path):
    child, grandchild = _scripts(tmp_path)
    paths = _paths(tmp_path)
    run_dir = tmp_path / "run"
    run_dir.mkdir()

    result = run_command(
        _argv(child, grandchild, paths, "3", "closed", "1.5"), cwd=run_dir, timeout_s=20
    )

    assert result.exit_code == 0
    assert result.timed_out is False
    assert paths[0].exists(), "grandchild never started; beacon-absence would be vacuous"
    time.sleep(3.0)
    assert not paths[1].exists(), "detached grandchild outlived a completed command"


def test_no_kill_control_beacon_is_written(tmp_path: Path, monkeypatch):
    """With the kill path removed the same setup *does* write the done beacon.

    This is the in-suite control for every ``assert not done.exists()`` above:
    it proves the beacon is written through the real ``run_command`` path when
    no tree kill runs, so those assertions are evidence of the kill rather than
    of a child that never spawned anything.
    """
    monkeypatch.setattr(execute_module, "_terminate_tree", lambda *a, **k: None, raising=False)
    monkeypatch.setattr(execute_module, "_close_job", lambda *a, **k: None, raising=False)

    child, grandchild = _scripts(tmp_path)
    paths = _paths(tmp_path)
    run_dir = tmp_path / "run"
    run_dir.mkdir()

    result = run_command(
        _argv(child, grandchild, paths, "3", "closed", "1.5"), cwd=run_dir, timeout_s=20
    )

    assert result.exit_code == 0
    assert paths[0].exists(), "grandchild never started"
    time.sleep(3.0)
    assert paths[1].exists(), "control failed: no beacon even with the kill path disabled"
