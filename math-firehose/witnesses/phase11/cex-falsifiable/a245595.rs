// A245595: verify that prime(20239789) divides the large Schroeder number.
//
// Large Schroeder numbers S(k) = A006318(k): 1, 2, 6, 22, 90, 394, ...
// recurrence:  (k+1) S(k) = (6k-3) S(k-1) - (k-2) S(k-2)
//
// To avoid a modular inverse at every step, use W(k) = (k+1)! * S(k):
//   W(0) = 1,  W(1) = 4,
//   W(k) = (6k-3) W(k-1) - k(k-2) W(k-2)        (mod p)
// and S(k) = W(k) * inverse((k+1)!) (mod p).
//
// Also computes S(k) for k in [n-3, n+3] so the index convention can be read off.
// Self-test: S(0..10) must equal A006318 and must match the direct division recurrence.
//
// usage: a245595.exe [n] [limit]
use std::time::Instant;

fn ext_gcd_inv(a: u64, m: u64) -> u64 {
    // inverse of a mod m, m prime, a != 0
    let (mut old_r, mut r) = (m as i128, a as i128);
    let (mut old_s, mut s) = (0i128, 1i128);
    while r != 0 {
        let q = old_r / r;
        let t = old_r - q * r;
        old_r = r;
        r = t;
        let t = old_s - q * s;
        old_s = s;
        s = t;
    }
    ((old_s % m as i128 + m as i128) % m as i128) as u64
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: u64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(20_239_789);
    let limit: u64 = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(420_000_000);
    let t0 = Instant::now();

    // ---- sieve odd numbers up to limit ----
    let half = (limit / 2) as usize; // index i represents 2i+1
    let words = (half + 63) / 64;
    let mut bits = vec![0u64; words]; // bit set = composite
    let mut i: u64 = 1;
    while (2 * i + 1) * (2 * i + 1) < limit {
        if bits[(i / 64) as usize] & (1u64 << (i % 64)) == 0 {
            let p = 2 * i + 1;
            let mut j = (p * p) / 2;
            while j < half as u64 {
                bits[(j / 64) as usize] |= 1u64 << (j % 64);
                j += p;
            }
        }
        i += 1;
    }
    eprintln!("sieve done in {:?}", t0.elapsed());

    // sanity: pi(1e8) must be 5761455 (index 0 is the number 1, not a prime)
    let mut c1e8: u64 = 1; // 2
    for idx in 1..((50_000_000usize).min(half)) {
        if bits[idx / 64] & (1u64 << (idx % 64)) == 0 {
            c1e8 += 1;
        }
    }
    if limit >= 100_000_000 {
        println!("pi(1e8) check: {} (expected 5761455) -> {}", c1e8, if c1e8 == 5761455 { "OK" } else { "BAD" });
    }

    // ---- n-th prime (1-indexed, prime(1) = 2) ----
    let mut count: u64 = 1; // 2
    let mut p: u64 = 0;
    let mut prev_prime: u64 = 2;
    for idx in 1..half {
        if bits[idx / 64] & (1u64 << (idx % 64)) == 0 {
            count += 1;
            if count == n {
                p = 2 * idx as u64 + 1;
                break;
            }
            prev_prime = 2 * idx as u64 + 1;
        }
    }
    if p == 0 {
        println!("n={} not reached below limit {}", n, limit);
        return;
    }
    println!("prime({}) = {}", n, p);
    println!("prime({}) = {}  (previous prime)", n - 1, prev_prime);
    // primality of p by trial division
    let mut prime_ok = p % 2 == 1 && p > 1;
    let mut d: u64 = 3;
    while d * d <= p {
        if p % d == 0 {
            prime_ok = false;
            break;
        }
        d += 2;
    }
    println!("is prime({}) really prime: {}  (trial division to sqrt)", p, prime_ok);
    println!("prime count check: pi(p) = {} , pi(p-1) = {}", n, n - 1);

    // ---- self test on small k against A006318 ----
    let known: [u64; 11] = [1, 2, 6, 22, 90, 394, 1806, 8558, 41586, 206098, 1037718];
    let p0: u64 = 1_000_000_007;
    // W recurrence
    let mut w_prev2: u64 = 1; // W(0)
    let mut w_prev1: u64 = 4; // W(1)
    let mut fact: u64 = 2; // (1+1)! = 2 at k=1
    let mut ok = true;
    for k in 0..11u64 {
        let sval = if k == 0 {
            1
        } else if k == 1 {
            2
        } else {
            let kk = ((k % p0) * ((k - 2) % p0)) % p0;
            let wk = ((6 * k - 3) % p0 * w_prev1 % p0 + p0 * p0 - kk * w_prev2 % p0) % p0;
            w_prev2 = w_prev1;
            w_prev1 = wk;
            fact = fact * ((k + 1) % p0) % p0;
            wk * ext_gcd_inv(fact, p0) % p0
        };
        if sval != known[k as usize] {
            ok = false;
            println!("SELFTEST MISMATCH k={} got {} want {}", k, sval, known[k as usize]);
        }
    }
    // direct division recurrence
    let mut d_prev2: u64 = 1;
    let mut d_prev1: u64 = 2;
    for k in 2..11u64 {
        let num = (((6 * k - 3) % p0) * d_prev1 % p0 + p0 * p0 - ((k - 2) % p0) * d_prev2 % p0) % p0;
        let dk = num * ext_gcd_inv(k + 1, p0) % p0;
        d_prev2 = d_prev1;
        d_prev1 = dk;
        if dk != known[k as usize] {
            ok = false;
            println!("DIRECT SELFTEST MISMATCH k={} got {} want {}", k, dk, known[k as usize]);
        }
    }
    println!("self-test vs A006318 (both recurrences): {}", if ok { "PASS" } else { "FAIL" });

    // ---- main computation mod p: W recurrence up to n+3 ----
    let t1 = Instant::now();
    let lo_k = n.saturating_sub(3);
    let hi_k = n + 3;
    let mut w0: u64 = 1; // W(k-2)
    let mut w1: u64 = 4; // W(k-1)
    let mut f: u64 = 2; // (k)! for k = 1? we track (k+1)! at each k
    // iterate k = 2 ..= hi_k
    let mut results: Vec<(u64, u64)> = Vec::new(); // (k, S(k) mod p)
    let mut k: u64 = 2;
    while k <= hi_k {
        let kp = (k % p) as u64;
        let km2 = ((k - 2) % p) as u64;
        let six = ((6 * k) % p + p - 3 % p) % p;
        let w = (six * w1 % p + p * p - (kp * km2 % p) * w0 % p) % p;
        w0 = w1;
        w1 = w;
        f = f * ((k + 1) % p) % p; // (k+1)!
        if k == 10_000 || k >= lo_k {
            let s = w * ext_gcd_inv(f, p) % p;
            results.push((k, s));
        }
        k += 1;
    }
    eprintln!("recurrence to {} done in {:?}", hi_k, t1.elapsed());
    println!("p = {}", p);
    for (k, s) in &results {
        let mark = if *s == 0 { "   <-- DIVISIBLE" } else { "" };
        println!("S({}) mod p = {}{}", k, s, mark);
    }
    // also check k = n with the (k+1)! inverse: report zero positions
    let zeros: Vec<u64> = results.iter().filter(|(_, s)| *s == 0).map(|(k, _)| *k).collect();
    println!("zero positions among k in [{}, {}]: {:?}", lo_k, hi_k, zeros);
}
