# Rebuildable `coset` third-implementation driver

The compiled driver at `bin/coset-driver.exe` is gitignored (`*.exe`), so a clean checkout must rebuild it before the offline regression cell runs.

Pinned inputs:

- `coset` 0.4.2, source commit `dd458359623a459086aa296e34a3d8902e034223`.
- `ciborium` 0.2.2.
- `ed25519-dalek` 2.1.1.
- `rust-driver/Cargo.toml` and `rust-driver/Cargo.lock` pin the full closure; upstream crates are preserved under `upstream/`.

Rebuild from this directory:

```powershell
cargo build --manifest-path rust-driver\Cargo.toml --release --offline
Copy-Item rust-driver\target\release\coset-driver.exe bin\coset-driver.exe -Force
```

This rebuild requires a prepopulated Cargo registry cache containing `ciborium` and `ed25519-dalek`; it is **not self-contained from an empty `CARGO_HOME`**. The preserved `upstream/*.crate` tarballs are provenance and are not wired into Cargo via vendor/path patches. The final reviewer verified that the documented offline build succeeds with a populated cache and fails with an empty cache (exit 101, `no matching package named 'ciborium' found`). A scratch rebuild passed the regression cell functionally but produced a different binary hash (`F3C1889B…` versus the pinned `6EE182E9…`), so byte-identical binary reproduction is not claimed.

`COSET_DRIVER` can point to a driver built elsewhere. The test skips with an explicit reason when the driver is absent; the skip does not claim that the third stack ran.

Evidence from the Phase 5 run: two deterministic invocations of the pinned driver with byte-identical raw/matrix outputs, recorded in `C:\Users\Dhane\Frontier\operations\archive\2026-11-25\phase5\teams\B-cose\hashes.txt`.
