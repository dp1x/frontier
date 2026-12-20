// OeisA247824.conjecture_2: partial verification.
// a(n) = least m > 0 with (m+n) | prime(m) + prime(n)  (prime(k) = k-th prime, prime(1)=2)
// Conjecture: a(n) < n(n-1) for all n > 2.
// Claimed counterexample: n = 1322164, a(n) = 2636932401176.
//
// We can verify: the FC test values a(1..5), that the conjecture holds for all
// n <= N in a computed range, prime(1322164), and the arithmetic of the witness.
// We CANNOT recompute a(1322164): it needs the 2636932401176-th prime (~8e13),
// far beyond a bounded sieve.
//
// usage: a247824_partial.exe [N] [sieve_limit]
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n_max: u64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(50_000);
    let limit: u64 = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(100_000_000);
    let t0 = Instant::now();

    // sieve odd numbers up to limit
    let half = (limit / 2) as usize;
    let mut bits = vec![0u64; (half + 63) / 64];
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
    // primes[0] = 2, primes[1] = 3, ... (prime(k) = primes[k-1])
    let mut primes: Vec<u32> = Vec::with_capacity(6_000_000);
    primes.push(2);
    for idx in 1..half {
        if bits[idx / 64] & (1u64 << (idx % 64)) == 0 {
            primes.push(2 * idx as u32 + 1);
        }
    }
    let k = primes.len() as u64;
    eprintln!("sieve to {} done in {:?}: {} primes", limit, t0.elapsed(), k);
    println!("pi(limit={}) = {}", limit, k);

    // ---- a(n) for small n, compare with FC test theorems a_1..a_5 = 1,5,5,5,2 ----
    let a_small = |n: u64| -> Option<u64> {
        let pn = primes[(n - 1) as usize] as u64;
        for m in 1..=k {
            if (primes[(m - 1) as usize] as u64 + pn) % (m + n) == 0 {
                return Some(m);
            }
        }
        None
    };
    let want = [1u64, 5, 5, 5, 2];
    for n in 1..=5u64 {
        let got = a_small(n);
        println!("a({}) = {:?} (FC test theorem says {})", n, got, want[(n - 1) as usize]);
    }

    // ---- prime(1322164) ----
    let n_cex: u64 = 1_322_164;
    let pn = primes[(n_cex - 1) as usize] as u64;
    println!("prime({}) = {}", n_cex, pn);

    // ---- witness arithmetic ----
    let m_w: u128 = 2_636_932_401_176;
    let nn: u128 = n_cex as u128;
    let bound = nn * (nn - 1);
    println!("n(n-1) = {} ; witness m = {} ; m > n(n-1): {}", bound, m_w, m_w > bound);
    println!("m + n = {}", m_w + nn);

    // ---- can we find any m <= K for n = n_cex? ----
    let mut found: Option<u64> = None;
    for m in 1..=k {
        if (primes[(m - 1) as usize] as u64 + pn) % (m + n_cex) == 0 {
            found = Some(m);
            break;
        }
    }
    println!(
        "search m <= {} (={}-th prime) for n={}: {:?}",
        k, k, n_cex, found
    );

    // ---- conjecture over a range: a(n) < n(n-1) for 3 <= n <= n_max ----
    let mut max_ratio_num = 0u64;
    let mut max_ratio_n = 0u64;
    let mut misses = 0u64;
    let mut violations = 0u64;
    let t1 = Instant::now();
    for n in 3..=n_max {
        let pn = primes[(n - 1) as usize] as u64;
        let mut hit = None;
        for m in 1..=k {
            if (primes[(m - 1) as usize] as u64 + pn) % (m + n) == 0 {
                hit = Some(m);
                break;
            }
        }
        match hit {
            None => misses += 1,
            Some(m) => {
                if m >= n * (n - 1) {
                    violations += 1;
                    println!("COUNTEREXAMPLE in range: n={} a(n)={}", n, m);
                }
                // track largest a(n)/n as a sanity statistic
                if m > max_ratio_num {
                    max_ratio_num = m;
                    max_ratio_n = n;
                }
            }
        }
    }
    println!(
        "range 3..={}: misses(not found below sieve)={} violations={} max a(n)={} at n={} ({:?})",
        n_max,
        misses,
        violations,
        max_ratio_num,
        max_ratio_n,
        t1.elapsed()
    );
}
