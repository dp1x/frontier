// Third cohort: RustCrypto ml-kem 0.3.3, a second implementation, run on the
// same fixed seeds and FIPS 203 Encaps_internal randomness as the Go harness.
// Prints SHA-256 digests only; no seed or shared-key bytes are emitted.

use ml_kem::ml_kem_768::{Ciphertext, DecapsulationKey};
use ml_kem::{B32, Decapsulate, KeyExport, Seed};
use sha2::{Digest, Sha256};

const CASES: usize = 5;

fn hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn sha256_hex(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes))
}

fn seed_for(i: usize) -> Seed {
    let a = Sha256::digest(format!("frontier-exec-2026-11-25/crossisa/mlkem768/seed/{i}"));
    let b = Sha256::digest(format!(
        "frontier-exec-2026-11-25/crossisa/mlkem768/seed/{i}/part2"
    ));
    let mut raw = [0u8; 64];
    raw[..32].copy_from_slice(&a);
    raw[32..].copy_from_slice(&b);
    Seed::from(raw)
}

fn m_for(i: usize) -> B32 {
    let a = Sha256::digest(format!("frontier-exec-2026-11-25/crossisa/mlkem768/m/{i}"));
    let mut raw = [0u8; 32];
    raw.copy_from_slice(&a);
    B32::from(raw)
}

fn main() {
    println!("META impl rustcrypto-ml-kem =0.3.3");
    println!("XIMPL case seed_sha256 pk_sha256 pk_len sk_sha256 sk_len ct_sha256 ct_len ss_sha256 ss_len ss_rej_sha256 decaps_ok rej_differs rederive_ok");

    let mut failures = 0;
    for i in 0..CASES {
        let seed = seed_for(i);
        let dk = DecapsulationKey::from_seed(seed);
        let ek = dk.encapsulation_key();
        let pk = ek.to_bytes();
        let sk = dk.to_seed().expect("key initialized from seed");

        let (ct, ss) = ek.encapsulate_deterministic(&m_for(i));
        let ss_dec = dk.decapsulate(&ct);

        let mut ct_rej_bytes = ct.as_slice().to_vec();
        ct_rej_bytes[0] ^= 0x01;
        let ct_rej = Ciphertext::try_from(&ct_rej_bytes[..]).expect("ciphertext length");
        let ss_rej = dk.decapsulate(&ct_rej);

        let dk2 = DecapsulationKey::from_seed(seed_for(i));
        let (ct2, ss2) = dk2.encapsulation_key().encapsulate_deterministic(&m_for(i));
        let rederive_ok = dk2.encapsulation_key().to_bytes().as_slice() == pk.as_slice()
            && ct2 == ct
            && ss2 == ss;

        let decaps_ok = ss == ss_dec;
        let rej_differs = ss != ss_rej;
        if !decaps_ok || !rej_differs || !rederive_ok {
            failures += 1;
        }

        println!(
            "XIMPL {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
            i,
            sha256_hex(seed.as_slice()),
            sha256_hex(pk.as_slice()),
            pk.as_slice().len(),
            sha256_hex(sk.as_slice()),
            sk.as_slice().len(),
            sha256_hex(ct.as_slice()),
            ct.as_slice().len(),
            sha256_hex(ss.as_slice()),
            ss.as_slice().len(),
            sha256_hex(ss_rej.as_slice()),
            decaps_ok,
            rej_differs,
            rederive_ok
        );
    }

    if failures != 0 {
        eprintln!("{failures} case(s) failed self-checks");
        std::process::exit(1);
    }
}
