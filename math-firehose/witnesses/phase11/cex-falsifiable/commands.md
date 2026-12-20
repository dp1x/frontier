# Exact commands (PowerShell, workdir R:\firehose\phase11\agents\cex-falsifiable)

Compilation (Rust; no C/C++ compiler on this machine):

```
rustc -O a401365_search.rs -o a401365_search.exe
rustc -O a401365_extend.rs -o a401365_extend.exe
rustc -O a247824_partial.rs -o a247824_partial.exe
rustc -O lucy.rs -o lucy.exe
rustc -O a245595.rs -o a245595.exe
```

Runs:

```
.\a401365_search.exe 200000 65536
.\a401365_search.exe 1000000000 2097152
.\a401365_search.exe 4000000000 2097152          # 72-108 s depending on machine load; deterministic result
.\a401365_extend.exe 1000000 65536 60             # cross-check: final_S = -1260
.\a401365_extend.exe 10000000000 2097152 240      # background, wall-clock capped
python a401365_brute.py 1000000
.\a247824_partial.exe 50000 100000000
python a247824_prime_candidate.py
.\lucy.exe 1000000000 10000000000 100000000000
.\lucy.exe 1000000000000 10000000000000
.\lucy.exe 81744924555067 81744924555066
.\a245595.exe
python a245595_exact_check.py
```

Notes:
- The prime sieve in `a245595.rs` had an off-by-one (the odd-sieve index 0 represents 1, which was
  counted as a prime). It was fixed; the fixed version prints `pi(1e8) check ... OK` and
  `prime(20239789) = 378309887`.
- `lehmer_pi.rs` was abandoned (its phi recursion does not scale); `lucy.rs` replaced it and was
  validated against published `pi(10^k)` values.
- The 4e9 a401365 run and the background extend run used the same algorithm
  (`a401365_search.rs` u32 / `a401365_extend.rs` u64); both were cross-checked against the Python
  brute force on small ranges.
