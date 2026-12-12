# EXEC (SYN-09) — Independent security review

**Reviewer role:** independent security reviewer (adversarial; mandate to attack the result, not improve it).
**Review target:** `reports/execute.md` and `reports/execute.patch`; worktree `wt/execute`, branch `exec/2026-11-25-execute` at `f961b7d`, two uncommitted files.
**Worktree access:** read-only. Nothing in `wt/execute` was edited, staged, committed, pushed or fetched. All probe scratch lived in `R:\Temp\fx-review\`; no repository file outside `reviews/` was written.
**Host (measured):** `Windows-10-10.0.26100-SP0`; x86-64 process on ARMv8 silicon (`platform.processor()` = `ARMv8 ... Qualcomm`); Python 3.11.15; `C:\Users\Dhane\frontier\.venv\Scripts\python.exe` is a 262,144-byte launcher (`OriginalFilename py.exe`).
**Date:** 2026-11-25.

---

## Verdict: REVISE

The technical result is **reproduced and, in substance, correct**:

- the pre-fix timeout overrun and descendant survival reproduce (10.67 s and 20.92 s for `timeout_s=1`, beacons written);
- the post-fix behaviour reproduces exactly (1.03 s, no beacons) **once the worktree code is actually imported**;
- the 10-test suite passes (10.66 s), the same suite fails 5/10 against `HEAD`'s `execute.py` (22.41 s), the full `-m "not requires_adapters"` suite passes (246 passed, 150 skipped, 4 deselected, 1 xfailed);
- the four leaked credential pointers, the readable `~/.ssh/id_ed25519` (387 B) and `~/.docker/config.json` (403 B), arbitrary outside-`cwd` read/write and localhost connect/bind all reproduce.

It nevertheless needs revision before it should be recorded as `verified`:

1. **The evidence probes silently measure the wrong tree.** `probe_descendants.py:23` and `probe_env_fs_net.py:22` compute `HERE.parents[3] / "wt" / "execute" / "src"`, which is one parent level too shallow. I ran the unmodified probe against the fixed worktree with no `PYTHONPATH` and it reproduced the **baseline** numbers (10.45 s / 20.47 s / 20.5 s; beacons written) because the import fell through to `C:\Users\Dhane\frontier\src\frontier\execute.py` (the venv's `_editable_impl_frontier.pth` points there). The recorded `runs_fixed/` numbers are only valid because `PYTHONPATH` happened to be set in the author's shell. That is a provenance defect in the evidence, not in the product code — but it is exactly the kind of silent substitution this review exists to catch.
2. **A normative document still states the opposite of the measurement.** `localdocs/security.md:19` ("These never see secrets") and `:27` ("the child gets `PATH`, `SYSTEMROOT`, `TEMP`, `FRONTIER_*` and little else") are falsified both before and after the fix. The patch updated the module docstring but not this file, and `src/frontier/execute.py:3` still opens with "never see credentials" while `:14` of the same docstring says the opposite.
3. **Beacon-absence assertions can pass vacuously.** On my first re-run of the *baseline* probe (cold start of newly written scripts) cases t7/t9 produced no beacon at all with **no kill path present**. A missing beacon is therefore not by itself proof of a tree kill; the suite has no control that the child actually spawned the grandchild inside the same timing window.
4. **`reports/execute.patch` is not byte-identical to `git diff`** (one context line: `—` became `-`). It still applies cleanly to a pristine `HEAD` tree, but the applied file differs from the reviewed worktree by one character.
5. Minor, non-blocking: the "breakaway escape" limitation (`reports/execute.md:254`) is stated as a property but was not measured, and my measurement contradicts it on this host; the job-assignment race is understated given the launcher layer; `tree_kill="process-group"` is asserted optimistically on POSIX (`execute.py:230`); `_assign_to_job` is called outside the `try/finally` (`execute.py:249`).

None of items 1–5 overturns a measured claim. Items 1–3 must be corrected because they are evidence-integrity defects, not stylistic ones.

---

## 1. What I re-ran

All commands from `C:\Users\Dhane\frontier-execution\2026-11-25\wt\execute` with `$env:PYTHONDONTWRITEBYTECODE="1"` and the canonical venv interpreter.

### 1.1 Targeted suite (task 2)

```powershell
$env:PYTHONPATH="C:\Users\Dhane\frontier-execution\2026-11-25\wt\execute\src"
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B -m pytest tests\test_execute.py -v -p no:cacheprovider
```

→ `10 passed in 10.66s` — matches the report's 10.61 s (`raw/07_pytest_execute.log`). Repeated 5× in a row: 10 dots every time, no flakes.

### 1.2 Full suite (task 5)

```powershell
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B -m pytest -o addopts="" -q -m "not requires_adapters" -p no:cacheprovider
```

→ `246 passed, 150 skipped, 4 deselected, 1 xfailed in 164.63s`. Matches `raw/14_pytest_full_summary.log` (143.46 s). No new failures, no new skips.

### 1.3 Falsification: same tests against `HEAD`'s `execute.py` (task 3)

Built `R:\Temp\fx-review\baseline-mod\frontier\execute.py` from `git show HEAD:src/frontier/execute.py`, copied the current `tests/test_execute.py` beside it, `PYTHONPATH` pointing at that directory:

→ `5 failed, 5 passed in 22.41s`, the same five as the report: `test_scrub_env_drops_credential_pointers`, `test_tree_kill_mechanism_is_reported`, `test_run_command_terminates_descendants_on_timeout`, `test_run_command_timeout_is_not_extended_by_pipe_holding_descendant` (`assert 10.265 < 4.0`), `test_run_command_kills_descendants_after_normal_exit`. The report's §9 table (`execute.md:238-244`) is accurate; the tests do discriminate.

### 1.4 Probe: baseline (task 2/3)

`evidence/execute/probes/probe_descendants.py` run with the canonical (== `HEAD`) module:

| case | wall_s | timed_out | grandchild started | grandchild wrote |
|---|---|---|---|---|
| t1 timeout, handles inherited | **10.672** | True | True | **True** |
| t2 timeout, stdout DEVNULL | **10.516** | True | True | **True** |
| t3 no-timeout control | **10.547** | False | True | **True** |
| t4 direct child | 1.031 | True | — | — |
| t5 direct child exit 0 | 0.141 | False | — | — |
| t6 grandchild 20 s | **20.922** | True | True | **True** |
| t7 `close_fds=True` | 1.485† | True | False† | False† |
| t8 base interpreter, direct | 1.141 | True | — | — |
| t9 base interpreter grandchild | 1.328† | True | False† | False† |

† First run only: the child had not written `child_start.json` before the 1 s timeout plus 0.5 s grace, so no grandchild ever started. Re-running just t7/t9 (4 cases) gave 1.015/1.016 s and 1.031/1.016 s with `grandchild_wrote=true` in all four — matching the report's `runs/descendants.json` (t7 1.032 wrote, t9 1.031 wrote). **See §4.3 for why the first run matters.**

### 1.5 Probe: fixed (task 2)

With `PYTHONPATH` set to the worktree `src`, and a wrapper that prints the imported module before running the same probe:

```
USING C:\Users\Dhane\frontier-execution\2026-11-25\wt\execute\src\frontier\execute.py  tree_kill=True
```

| case | wall_s | timed_out | grandchild started | grandchild wrote |
|---|---|---|---|---|
| t1 | **1.031** | True | True | False |
| t2 | **1.031** | True | True | False |
| t3 | **0.203** | False (0) | False | False |
| t4 | 1.016 | True | — | — |
| t5 | 0.125 | False (0) | — | — |
| t6 | **1.031** | True | True | False |
| t7 | **1.031** | True | True | False |
| t8 | 1.031 | True | — | — |
| t9 | **1.031** | True | True | False |

This reproduces `runs_fixed/descendants.json` exactly (1.03 / 0.19 / 0.09). The `grandchild_started=true` rows make the absence of a write **non-vacuous** in the recorded fixed run.

---

## 2. Implementation inspection (`src/frontier/execute.py`, `tests/test_execute.py`)

### 2.1 Job Object / process group — correct on Windows, unverified on POSIX

- Job creation (`execute.py:128-157`) sets `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE` through a hand-rolled `JOBOBJECT_EXTENDED_LIMIT_INFORMATION` (144 bytes on x64; struct layout is correct — `MinimumWorkingSetSize`/`Affinity` align to 8, matching `winnt.h`). `SetInformationJobObject` succeeding is demonstrable: every run reports `tree_kill="job-object"`.
- Assignment (`:161-168`) uses the private `Popen._handle`; acceptable on CPython, but it is an undocumented attribute.
- Termination (`:171-186`): `TerminateJobObject(job, 124)` then, on POSIX, `killpg`, then a direct `kill()` fallback.
- I measured the property, not just the label:
  - a child that immediately spawns a detached grandchild reports `grandchild_in_job=true` under `run_command`, versus `false` when the same child is spawned directly (§3.3);
  - a grandchild that has demonstrably started is dead after a **normal** exit: my stronger control (child sleeps 1.5 s, grandchild writes a start file at t=0 and a `.late` file at t=3) gives `grandchild_started=true, late_write=false`, `exit_code=0`, `tree_kill="job-object"` (§3.4). The suite's own version of this test (`tests/test_execute.py:175-188`, `child_sleep=0`) is weaker but not wrong.
- **POSIX is entirely unmeasured here** (no WSL distro, no Docker — I did not re-check `wsl.exe -l -v`, but the report's claim is consistent with the environment). The POSIX branch has two hazards worth recording:
  - `execute.py:181` calls `os.killpg(proc.pid, SIGKILL)` **after** the child has been reaped in the normal-exit path (`:264`). The PGID survives as long as a descendant holds it, which is the intended case; but if the PGID is gone and the PID has been recycled, this signals an unrelated process group. The usual guard is to only `killpg` while a descendant is known to exist.
  - `execute.py:230` sets `tree_kill="process-group"` **before** the kill is attempted and never revises it if `killpg` raises `PermissionError` (`:181-184`). On POSIX the label is an assertion, not a measurement — and `tests/test_execute.py:122-125` asserts only the label there, so a broken `killpg` would still pass that test.

### 2.2 Temp-file capture — correct, and the mechanism is what actually fixes D1

`execute.py:231-267` opens `stdout`/`stderr` files in a `TemporaryDirectory` and reads them back at `:268-269`. Because there is no pipe, `proc.wait(timeout=timeout_s)` cannot be blocked by a descendant holding the write end. This is the load-bearing part of the fix; the Job Object is the second half.

Two behaviour changes beyond the timeout, only one of which is in the report's file table:

- `stdin=subprocess.DEVNULL` (`:220`) — previously the child inherited the parent's stdin. Not documented as a behaviour change in `execute.md` §8's table context (it is listed in the table itself), and it is an improvement, but a caller piping input into `run_command` would now get EOF.
- Output is decoded with `Path.read_text(encoding="utf-8", errors="replace")`, which also performs universal-newline translation. I measured old vs new on `'a\r\nb\rc\n'`: both yield `a\n\nb\nc\n`. **No regression** — I expected one and there is none.

### 2.3 Timeout semantics

- `timeout_s` now bounds the wait for the direct child (`:251`); wall time is `timeout_s` + kill + reap. Measured 1.031 s for `timeout_s=1` in all six timeout cases.
- The docstring claim at `execute.py:12` ("with files the wait is bounded by ``timeout_s`` alone") is slightly too strong: after the timeout there are two grace waits of `_KILL_GRACE_S = 5` (`:32`, `:257`, `:260`), so a child that survives `TerminateProcess`/`SIGKILL` can delay the return by up to ~10 s. Not reachable in the measured cases; it is an edge case, but the sentence should say "bounded by `timeout_s` plus a bounded kill grace".
- The timeout return (`:269-278`) still hardcodes `exit_code=124` and replaces stderr with `timed out after {timeout_s}s`, exactly as before. Partial stdout is now the file's content rather than `TimeoutExpired.stdout`; strictly better.
- `_terminate_tree` runs twice on the timeout path (`:255` and again in `finally` at `:264`). Harmless (`TerminateJobObject` on an empty job, `poll()` guard), just redundant.

### 2.4 `tree_kill` field

- `RunResult` (`:100-108`) adds `tree_kill: str = "none"` at the end of a frozen dataclass. Verified shape: 7 fields, six-positional construction still works (`RunResult(0, "", "", False, "env-scrubbed-scratch", "C:/x")` → `tree_kill="none"`), equality/`repr` change harmlessly. No other construction site exists in the repo (grep over `*.py`: only `execute.py` and the tests).
- The field is honest about degradation: with job creation forced to fail in memory (`fe._create_kill_on_close_job = lambda: None`), a run returns `tree_kill="none"`, `exit_code=0` — i.e. the old behaviour is reported rather than silently assumed. Good design.
- **Gap:** `_assign_to_job` is called at `:249`, *outside* the `try:` at `:251`. If `_assign_to_job` raises (e.g. `ctypes.WinDLL("kernel32")` fails to load), the exception escapes `run_command` with the child still running and the job handle leaked; the `except BaseException` at `:246` only covers `Popen`. Low probability, cheap to fix by widening the `try`.

### 2.5 Deny-list extension

`_DENY_SUBSTRINGS` gains `netrc`, `askpass`; `_DENY_PREFIXES` gains `kube`, `docker_` (`execute.py:44-55`). This covers the four measured leaks exactly:

| variable | matched by |
|---|---|
| `KUBECONFIG` | prefix `kube` |
| `NETRC` | substring `netrc` |
| `DOCKER_CONFIG` | prefix `docker_` |
| `GIT_ASKPASS` | substring `askpass` |

Verified end-to-end (§3.1): baseline child sees `KUBECONFIG, NETRC, DOCKER_CONFIG, GIT_ASKPASS`; fixed child sees none of the 15 synthetic credential names and still sees `HARMLESS_MARKER`, `PATH`, `USERPROFILE`, `APPDATA`.

This is still a name filter, and the report says so (`execute.md:176`: "a variable-name filter, not a credential boundary"). Names such as `DATABASE_URL`, `CI_JOB_JWT`, `KAGGLE_KEY`, or `GIT_SSH_COMMAND` (the last does match `ssh_` via substring) are not a principled boundary. No claim in the report exceeds this.

### 2.6 Tests

- `tests/test_execute.py:72-88` (new deny-list test) is correct and would have caught the four leaks.
- `:122-125` asserts `tree_kill == "job-object"` on Windows — a label, not the kill. The behavioural tests carry the weight there.
- `:137-152` (timeout) and `:175-188` (normal exit) assert `not beacon.exists()` after a 2 s grandchild delay. That assertion passes if the grandchild never started. On Windows the recorded fixed run shows `grandchild_start.json` present, so the recorded result is non-vacuous; the *test* has no such control (see §4.3).
- `:155-172` is named "pipe-holding descendant" but, after the change, no pipe exists. Its docstring and comment are only true against the pre-fix implementation. It still discriminates (the falsification run fails it at `assert 10.265 < 4.0`), so this is naming, not substance.
- `:128-134` (beacon control) proves the beacon mechanism works, but spawns the grandchild directly from the test process — it does not control for the child's startup latency in the `run_command` path, which is the actual failure mode I hit in §4.3.

---

## 3. Credential / filesystem / network claims (task 4)

All values below are existence/size/readability or rings of synthetic strings; **no secret value is printed anywhere in this review or in the scratch output**.

### 3.1 Environment pointers (task 4, first claim)

`probe_env_fs_net.py`, `SYNTHETIC` values only:

| run | present | absent |
|---|---|---|
| baseline (`HEAD`) | `KUBECONFIG, NETRC, DOCKER_CONFIG, GIT_ASKPASS, HARMLESS_MARKER, PATH, USERPROFILE, APPDATA` | 11 credential names + `HOME` |
| fixed (worktree) | `HARMLESS_MARKER, PATH, USERPROFILE, APPDATA` | all 15 synthetic credential names |

**The report's "4 leaked pointers" and "11/15 → 15/15" are exact.** Note that `HOME` is absent on this host and `USERPROFILE`/`APPDATA` remain — the latter are the reason a child can still find `~/.ssh` without any environment pointer at all.

### 3.2 Credential files, filesystem and localhost (task 4, remaining claims)

Fixed code, child running under `run_command` in `R:\Temp\fx-review\...`:

- `~/.ssh/id_ed25519`: exists, 387 bytes, readable (one-byte read only).
- `~/.docker/config.json`: exists, 403 bytes, readable.
- `~/.aws/credentials`, `~/.netrc`, `~/.kube/config`, `~/.git-credentials`, `%APPDATA%/gcloud/...`: absent on this host — matches the report.
- Outside-`cwd` read: `ok`, 26 bytes. Outside-`cwd` write: `ok`.
- Localhost: `connect ok`, listener received `probe-from-untrusted-child`; `bind ok`.
- External network **not** probed (policy: localhost only). The report says so explicitly (`execute.md:241`, §10.6) and calls internet reach an inference. Correct.

All of §6.3/§7.2 of the report reproduce. The `isolation` label `env-scrubbed-scratch` still overstates what it buys — the report concedes this (§10.6, §11).

### 3.3 Launcher layer (task 3)

- Confirmed the venv `python.exe` is a trampoline: `Popen` pid 2120 vs interpreter pid 12124; 12736 vs 9492; 5480 vs 9920. Killing the launcher kills the interpreter (`interp_alive_after_launcher_kill=False`).
- Consequence for the fix: the object assigned to the Job Object is the **launcher**, not the workload interpreter. I checked whether the interpreter inherits job membership: 25/25 runs report `in_job=true` from inside the interpreter. So the launcher layer does not defeat the job on this host, but it does mean the assignment must win a race against the launcher's own child spawn — a wider window than the report's §10.4 wording ("a child that spawns a descendant in that microsecond window") suggests, because losing it would put the *entire interpreter*, not just a grandchild, outside the job. Not observed; not measured by the author. Recorded as residual risk, not a defect.
- The launcher also explains the baseline t1/t2/t6 data: the grandchild's `ppid` (16716) is not the child pid (8368); the grandchild survives the launcher kill and is only reaped when its own 10–20 s timer expires, which is what stretched `run_command`. The report's note ¹ is correct.

### 3.4 Descendant kill after normal exit (stronger control than the suite's)

My own probe (scratch, not the repo): child sleeps 1.5 s so the grandchild has time to start and write a start file, then exits normally; grandchild writes a `.late` file after 3 s.

```
exit_code=0 timed_out=False wall_s=1.656 tree_kill=job-object
grandchild_started=True  grandchild_late_write=False
```

The grandchild demonstrably existed and was terminated. **The report's §7 row "Descendant reaped after normal completion: PASS" is supported** — more strongly than its own t3 evidence, which shows `grandchild_started=false`.

### 3.5 Breakaway (task 3)

The report (`execute.md:254`) asserts a descendant created with `CREATE_BREAKAWAY_FROM_JOB` "leaves the group/job and survives". **I could not reproduce that on this host.**

- Direct control (no `run_command`): child and grandchild with `CREATE_BREAKAWAY_FROM_JOB` → `spawn_error=null`, `grandchild_in_job=false`, grandchild writes its beacon. So the flag itself works outside the job.
- Under `run_command` (timeout 2 s): `spawn_error=null`, but **`grandchild_in_job=true`**, and the grandchild is killed (`grandchild_wrote=false`).
- Structured query of the spawned grandchild: same result — in job, killed.

So the breakaway bullet is an untested assertion, and on this host the measured answer is the opposite of what it claims (Windows did not honour the breakaway against this job). The direction is conservative (it understates robustness), but it should be labelled as unverified rather than stated as a property.

---

## 4. Confounders and discrimination (task 3)

### 4.1 The evidence pipeline imports the wrong tree when `PYTHONPATH` is unset — **demonstrated**

`probe_descendants.py:23` (and `probe_env_fs_net.py:22`, `smoke_run_command.py:8`) compute:

```python
HERE = Path(__file__).resolve().parent        # ...\2026-11-25\evidence\execute\probes
SRC  = HERE.parents[3] / "wt" / "execute" / "src"   # -> C:\Users\Dhane\frontier-execution\wt\execute\src
```

That path does not exist (the operation root is `...\frontier-execution\2026-11-25`), so `sys.path.insert(0, ...)` is a no-op and `import frontier.execute` falls through to the venv's editable install — `C:\Users\Dhane\frontier\.venv\Lib\site-packages\_editable_impl_frontier.pth` contains `C:\Users\Dhane\frontier\src`, the **canonical checkout at `HEAD`**.

I ran the unmodified `probe_descendants.py` against the fixed worktree with no `PYTHONPATH`:

```
USING C:\Users\Dhane\frontier\src\frontier\execute.py  tree_kill=False
t1 wall_s=10.453  t2 10.469  t3 10.469  t6 20.500  t7 1.031  t9 1.031
grandchild_wrote=true for t1,t2,t3,t6,t7,t9
```

— i.e. the "fixed" code measured as if unfixed. Re-running with `PYTHONPATH` set to the worktree reproduces the report's §7.1 exactly (§1.5 above).

The report's §12 reproduction section does set `PYTHONPATH`, so the recorded runs are reproducible; but the probe script itself gives no indication which module it loaded, and a re-runner who omits the variable gets a confident, wrong answer. This is a **provenance defect in the evidence chain** and should be fixed at the source (correct the path to `parents[2]`, and print the resolved module path as the probe's first line).

### 4.2 Pipe vs temp-file capture

Confirmed by construction and by wall time: with files, `proc.wait()` cannot block on a descendant; the old path's 10.5 s/20.5 s overruns are gone. The t3 no-timeout control returns in 0.203 s with `exit_code=0`.

### 4.3 Vacuity — a demonstrated false pass for beacon-absence

My first baseline probe run (fresh copies of the scripts on a new path) produced:

```
t7_timeout_closed:  wall 1.485, grandchild_started=false, grandchild_wrote=false, child_start.json absent
t9_base_python_grandchild: wall 1.328, grandchild_started=false, grandchild_wrote=false
```

with the **unfixed** code, i.e. a configuration in which the grandchild demonstrably survives when it starts (re-run: 1.015 s, wrote=true). The child had not finished starting within the 1 s timeout plus 0.5 s grace, so the whole "descendant survives the kill" conclusion became a false negative for those cells.

The same failure mode in the other direction is the risk in the fixed runs: `assert not beacon.exists()` passes if the child never spawned the grandchild. The recorded `runs_fixed/` shows `grandchild_start.json` for t1/t2/t6/t7/t9, so **the recorded conclusion is non-vacuous**; the *test suite* has no equivalent start-beacon control in the same path. Cheap fix: have the child write a "grandchild spawned" record before sleeping, and assert it in the timeout test (or have the grandchild write a start file immediately, then a completion file later).

### 4.4 Job-assignment race

25 consecutive `run_command` invocations of a child that reports `IsProcessInJob` about itself: **25/25 in job**. The race is real in principle (assignment happens after `Popen` returns, `execute.py:249`) and is wider than the report states because the assigned process is the launcher; it was not observable here. The report's §10.4 acknowledges the window but not the launcher amplification.

### 4.5 Emulated x64 on ARM64

`platform.machine() == "AMD64"`, `platform.processor()` = `ARMv8 ... Qualcomm`, `sys.base_prefix` = `...\cpython-3.11.15-windows-x86_64-none`. Absolute timings are not representative of native hardware; the ratio (≈10.5 s vs ≈1.03 s) is far outside any emulation noise, and the 5× repeat shows stability. The report's §10.2 is fair.

### 4.6 Do the tests discriminate?

Yes — 5/5 new behavioural assertions fail on `HEAD` (§1.3), including the two that matter: `grandchild survived the timeout kill` and `detached grandchild outlived a completed command`, plus the 10.265 < 4.0 wall-clock assertion. That is the strongest part of the submission.

---

## 5. Public API and callers (task 5)

- `run_command(argv: list[str], cwd: Path, timeout_s: int) -> RunResult` — signature unchanged.
- `RunResult` — six existing fields unchanged in name, order and meaning; `tree_kill` appended with a default. Positional six-argument construction works; keyword construction works; no `asdict`/`astuple` consumer of `RunResult` exists (grep over the worktree: the only `dataclasses.asdict` is in `crypto/x509-pathlen/minimal_oracle.py` on an unrelated class).
- Only caller in the repo outside the tests: `tests/test_vertical_slice.py:48` (SHA-256 of the empty string). It passes in the full run.
- Behaviour changes for callers: descendants are killed after a successful run (deliberate, documented, tested); stdin is `DEVNULL`; output capture uses temp disk; on Windows the child gets `CREATE_NEW_PROCESS_GROUP`. No caller in the repo relies on any of the old behaviours (`grep run_command` over `*.py`, `*.md`, `*.yml`: tests and documentation only).
- CI-equivalent lint: `ruff check src tests` → `All checks passed!`; `ruff format --check src\frontier\execute.py tests\test_execute.py` → `2 files already formatted`. (Note: `ruff format --check src tests` reformats 26 pre-existing files; that is not a CI gate — `ci.yml` only runs `ruff check src tests` — so it is not a regression, but the report's formatting claim should be read as scoped to the two files.)
- `pyproject.toml` requires `>=3.11`, so `ignore_cleanup_errors=True` (`execute.py:234`, 3.10+) is safe; `ci.yml` runs 3.11 and 3.12 on `ubuntu-latest`, which will be the first execution of the POSIX branch.

---

## 6. Exact defects, ordered

| # | Severity | File:line | Defect | Required action |
|---|---|---|---|---|
| D-1 | **High (evidence)** | `evidence/execute/probes/probe_descendants.py:23`, `probe_env_fs_net.py:22`, `smoke_run_command.py:8` | `parents[3]` is one level too shallow; the import silently resolves to `C:\Users\Dhane\frontier\src` (editable install) when `PYTHONPATH` is unset. Demonstrated: the "fixed" probe then reports baseline numbers. | Fix to `parents[2] / "wt" / ...`, print `frontier.execute.__file__` first, and re-record `runs/` and `runs_fixed/`. |
| D-2 | **High (doc/claim)** | `localdocs/security.md:19`, `:27`; `src/frontier/execute.py:3` vs `:14` | Normative doc states the child "never see[s] secrets" and gets "little else"; measured: `~/.ssh/id_ed25519` readable, `USERPROFILE`/`APPDATA` passed through, arbitrary FS read/write. The module docstring contradicts itself in adjacent paragraphs. | Correct `localdocs/security.md` to the measured boundary (or record a scoped correction in the report with an explicit follow-up). Rephrase `execute.py:3` to "the child *environment* is scrubbed; the child is not otherwise confined". |
| D-3 | **Medium (test validity)** | `tests/test_execute.py:152`, `:172`, `:188` | Beacon-absence can be vacuous; demonstrated in the baseline probe (§4.3). | Add a start-beacon in the child→grandchild path and assert `grandchild_started` before asserting `not beacon.exists()`; note the cold-start caveat. |
| D-4 | **Medium (artifact fidelity)** | `reports/execute.patch` | One context line differs from `git diff` (`—` → `-`). `git apply` succeeds on a pristine `HEAD` tree, but the applied file differs from the reviewed worktree by that character. | Regenerate with an explicit UTF-8 pipeline (`git diff | Out-File -Encoding utf8`), or commit the branch so no patch transport is needed. |
| D-5 | Low | `src/frontier/execute.py:249` | `_assign_to_job` is outside the `try/finally`; an exception there leaks the job handle and leaves the child running. | Move assignment inside the guarded block. |
| D-6 | Low | `src/frontier/execute.py:230`, `:181`, `:264` | `tree_kill="process-group"` is asserted before `killpg` is attempted; `killpg` runs after the child is reaped in the normal-exit path (PID-reuse hazard). | Set the label only after a successful `killpg`; guard the call. |
| D-7 | Low | `src/frontier/execute.py:12` | "bounded by `timeout_s` alone" ignores the two 5 s grace waits (`:32`, `:257`, `:260`). | Reword; the report's §8 repeats the same phrase (`execute.md:227`). |
| D-8 | Low | `reports/execute.md:254` | Breakaway escape stated as a property; my measurement shows the opposite on this host (still in job, killed). | Label as untested, or record the measurement both ways. |

---

## 7. Overstatements / understatements in `reports/execute.md`

**Accurate (verified):** §6.2 (D1–D3 numbers), §6.3 (all rows), §7 rows for timeout/descendants/normal-exit/credentials, §8 diff statistics (229 + 133 = 340 insertions, 22 deletions), §9 test counts and the falsification result, §10.1 (POSIX untested), §10.2 (emulation), §10.3 (launcher), §10.6 (no filesystem/network confinement; external reach unprobed), §10.7 (temp-disk cost), §10.8 (descendants killed on success), §10.10 (unbounded hang inferred, not measured — correct to say so).

**Overstated:**
- §10.5 breakaway (§6.4 above) — stated, not measured; contradicted here.
- §10.4 job-assignment race — correct in principle, but it does not mention that with the trampoline the assignment targets the launcher, not the interpreter, which materially widens what a lost race would mean. My 25/25 result is evidence the risk is small, not that the description is complete.
- §8 "with files the wait is bounded by `timeout_s` alone" (repeated from the docstring) ignores the kill grace.
- §7 "Credential env vars blocked … PASS (15/15 synthetic names)" is true for the tested names; the row label could be read as a general property. The body text (§6.3, §10.6) is explicit that it is not — no real overstatement, just a table-row readability issue.

**Understated:**
- §10.6 says the `isolation` label "still overstates the boundary". So does `localdocs/security.md`, which is the repository's normative statement of the boundary and is untouched. The report treats the module docstring as the fix for the documentation problem; it is not.
- The evidence-pipeline defect (D-1) is not mentioned anywhere.

---

## 8. Dissenting interpretations (preserved)

- **A PASS reading is defensible.** Every substantive claim reproduced under my own commands. The probe-path defect is a tooling bug with a working documented workaround (`execute.md` §12 sets `PYTHONPATH`), and the in-suite tests — which pytest runs with `pythonpath=["src"]` from the worktree — did exercise the right code and did discriminate 5/10. On that reading the submission is complete and the defects are follow-ups.
- **A FAIL reading is defensible.** The `runs_fixed/` artifacts do not record which module they imported, and I showed that the same command without the ambient variable yields the opposite conclusion. If evidence must be self-identifying (AGENTS.md: "the repository — its tests, its evidence graph, its deterministic validators — is the memory and the judge"), then unbound measurements are not evidence, and beacon-absence without a start control is an oracle that can pass for the wrong reason. A reviewer applying that bar strictly could refuse the promotion now.
- **I take neither extreme.** The measurements are correct and reproducible; the artifacts that carry them are not yet self-describing, and one normative document still states the opposite of the finding. That is REVISE.

---

## 9. Limitations of this review

- POSIX behaviour was not executed (no WSL distribution, no Docker). All POSIX statements are code reading only.
- One host, one Python build, emulated x64. Timing ratios are robust; absolute values are not.
- I did not test a native (non-Python) child, a child that assigns itself to another job, a child that calls `setsid()` (POSIX), or a deliberately forced job-assignment race. The breakaway result is one shape of escape, not a complete escape survey.
- The credential probes use synthetic variables and one-byte reads of real files; no secret value was read into output. The `~/.ssh` and `~/.docker` checks confirm readability, not content.
- I did not re-verify `wsl.exe -l -v` or the absence of Docker; the report's environment claims on those points are consistent with the rest of the host measurements but were not independently re-run.

---

## 10. What would make this PASS

1. D-1: correct the probe path (or hard-fail when the intended source tree is absent), print the imported `frontier.execute.__file__`, re-record both run sets.
2. D-2: correct `localdocs/security.md` (and the `execute.py:3` sentence) to the measured boundary; the report's own §10.6 wording can be reused nearly verbatim.
3. D-3: add a start-beacon assertion to the two beacon-absence tests.
4. D-4: regenerate the patch from a UTF-8-clean pipeline.
5. D-5/D-6/D-7: small hardening and wording (can be a follow-up mission, but D-5 is a two-line change).
6. D-8: restate the breakaway bullet as unverified, with the measurement I recorded (grandchild stayed in the job and was killed) noted.

---

## 11. Reproduction of this review

```powershell
$env:PYTHONDONTWRITEBYTECODE="1"
$env:PYTHONPATH="C:\Users\Dhane\frontier-execution\2026-11-25\wt\execute\src"   # required: the probes do not set it correctly
cd C:\Users\Dhane\frontier-execution\2026-11-25\wt\execute

# targeted + full suite
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B -m pytest tests\test_execute.py -v -p no:cacheprovider
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B -m pytest -o addopts="" -q -m "not requires_adapters" -p no:cacheprovider

# probes (see R:\Temp\fx-review for the review-owned runs; the evidence copies are unchanged)
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B -c "import sys, runpy; sys.argv=['p', r'R:\Temp\fx-review\repro_fixed']; import frontier.execute as m; print(m.__file__, flush=True); runpy.run_path(r'C:\Users\Dhane\frontier-execution\2026-11-25\evidence\execute\probes\probe_descendants.py', run_name='__main__')"
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B -c "import sys, runpy; sys.argv=['p', r'R:\Temp\fx-review\repro_env']; import frontier.execute as m; print(m.__file__, flush=True); runpy.run_path(r'C:\Users\Dhane\frontier-execution\2026-11-25\evidence\execute\probes\probe_env_fs_net.py', run_name='__main__')"

# baseline falsification
git show HEAD:src/frontier/execute.py | Set-Content -Encoding utf8 R:\Temp\fx-review\baseline-mod\frontier\execute.py
Copy-Item tests\test_execute.py R:\Temp\fx-review\baseline-mod\test_execute_baseline.py
$env:PYTHONPATH="R:\Temp\fx-review\baseline-mod"
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B -m pytest R:\Temp\fx-review\baseline-mod\test_execute_baseline.py -q -p no:cacheprovider -o addopts=""
```

Review-owned probes (not part of the evidence set): `R:\Temp\fx-review\review_probe.py` (newline/stdin/reap/breakaway/fallback/API), `review_probe2.py` (job membership, launcher, breakaway control), `review_probe3.py` (25-run job-assignment race). Raw outputs: `R:\Temp\fx-review\probe*`, `runs_baseline`, `runs_baseline2`, `runs_fixed_pypath`, `runs_env_fs_net*`, `env_baseline.log`.

**Worktree state after this review:** unchanged — `git status --short` still shows only ` M src/frontier/execute.py` and ` M tests/test_execute.py`; nothing added to the index; no commit, push or fetch.
