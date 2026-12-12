"""Second-implementation cohort: pyca/cryptography ML-KEM-768 (OpenSSL backend).

Reads the public ciphertexts produced by the Go cohort (ct-arm64.tsv) and
records SHA-256 digests of the public key derived from the shared seed, the
decapsulated shared key, and the implicit-rejection shared key.

pyca/cryptography 50.0.1 exposes seeded key derivation
(MLKEM768PrivateKey.from_seed_bytes) but no derandomised encapsulation, so:
  * `ct_in_sha256` is an ECHO of Go data, not an OpenSSL output;
  * `ss_len_ok` is only a length check (32 bytes), not a decapsulation verdict.
The substantive OpenSSL contributions are `pk_sha256` (1184 bytes derived from
the seed), `ss_dec_sha256` and `ss_rej_sha256`. No secret bytes are printed.
"""

import hashlib
import sys

from cryptography.hazmat.primitives.asymmetric import mlkem


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def seed_for(i: int) -> bytes:
    a = hashlib.sha256(
        f"frontier-exec-2026-11-25/crossisa/mlkem768/seed/{i}".encode()
    ).digest()
    b = hashlib.sha256(
        f"frontier-exec-2026-11-25/crossisa/mlkem768/seed/{i}/part2".encode()
    ).digest()
    return a + b


def openssl_version() -> str:
    try:
        from cryptography.hazmat.backends.openssl.backend import backend

        return backend.openssl_version_text()
    except Exception as exc:  # pragma: no cover - reporting only
        return f"unavailable ({exc})"


def main(ct_path: str) -> int:
    import cryptography

    print(f"META impl pyca-cryptography {cryptography.__version__}")
    print(f"META openssl {openssl_version()}")
    print("META ct_source go-arm64.tsv (echo: this cohort cannot derandomise encapsulation)")
    print("META note ss_len_ok is a length check only; compare ss_dec_sha256 for the real result")
    print("XIMPL case seed_sha256 pk_sha256 pk_len sk_sha256 sk_len ct_in_sha256 ct_len ss_dec_sha256 ss_rej_sha256 ss_len_ok rej_differs")

    cts = {}
    with open(ct_path, "r", encoding="ascii") as fh:
        for line in fh:
            if not line.strip():
                continue
            case, ct_hex, ct_rej_hex = line.rstrip("\n").split("\t")
            cts[int(case)] = (bytes.fromhex(ct_hex), bytes.fromhex(ct_rej_hex))

    failures = 0
    for i in sorted(cts):
        seed = seed_for(i)
        dk = mlkem.MLKEM768PrivateKey.from_seed_bytes(seed)
        pk = dk.public_key().public_bytes_raw()
        sk = dk.private_bytes_raw()
        ct, ct_rej = cts[i]

        ss = dk.decapsulate(ct)
        ss_rej = dk.decapsulate(ct_rej)
        ss_len_ok = len(ss) == 32
        rej_differs = ss != ss_rej
        if not ss_len_ok or not rej_differs:
            failures += 1

        print(
            f"XIMPL {i} {sha256_hex(seed)} {sha256_hex(pk)} {len(pk)} "
            f"{sha256_hex(sk)} {len(sk)} {sha256_hex(ct)} {len(ct)} "
            f"{sha256_hex(ss)} {sha256_hex(ss_rej)} {ss_len_ok} {rej_differs}"
        )

    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
