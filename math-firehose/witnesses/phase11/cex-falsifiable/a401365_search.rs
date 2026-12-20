// Search for the first n with S_{-4}(n) >= 0, where
//   S(n) = sum_{k=1..n} (-1)^(k - Omega(k)) * chi_{-4}(k),  chi_{-4}(k) = k%4==1 ? 1 : k%4==3 ? -1 : 0
// (exactly the definition in OMA.S_oeis_a401365.S).
//
// Segmented factorization sieve: for each block, divide out every prime p <= sqrt(hi).
// Remaining cofactor > 1 is prime -> one more factor. Tracks Omega parity only.
//
// usage: a401365_search.exe <N> [block]
use std::env;
use std::time::Instant;

fn main() {
    let args: Vec<String> = env::args().collect();
    let n: u64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(1_000_000_000);
    let block: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(1 << 20);
    let t0 = Instant::now();

    // primes up to sqrt(n)
    let lim = (n as f64).sqrt() as u64 + 1;
    let mut is_p = vec![true; (lim + 1) as usize];
    let mut primes: Vec<u32> = Vec::new();
    for i in 2..=lim {
        if is_p[i as usize] {
            primes.push(i as u32);
            let mut j = i * i;
            while j <= lim {
                is_p[j as usize] = false;
                j += i;
            }
        }
    }
    eprintln!("small primes: {} (up to {})", primes.len(), lim);

    let mut s: i64 = 0;
    let mut first_fail: Option<u64> = None;
    let mut max_s: i64 = i64::MIN;
    let mut min_s: i64 = i64::MAX;
    let mut rem = vec![0u32; block];
    let mut om = vec![0u8; block];
    let mut lo: u64 = 1;
    let mut next_report: u64 = 100_000_000;
    while lo <= n {
        let hi = (lo + block as u64 - 1).min(n);
        let len = (hi - lo + 1) as usize;
        for i in 0..len {
            rem[i] = (lo + i as u64) as u32;
            om[i] = 0;
        }
        for &p in &primes {
            let p = p as u64;
            let mut start = ((lo + p - 1) / p) * p;
            let pu = p as u32;
            while start <= hi {
                let idx = (start - lo) as usize;
                om[idx] ^= 1;
                let mut r = rem[idx] / pu;
                while r % pu == 0 {
                    om[idx] ^= 1;
                    r /= pu;
                }
                rem[idx] = r;
                start += p;
            }
        }
        for i in 0..len {
            let k = lo + i as u64;
            let mut o = om[i];
            if rem[i] > 1 {
                o ^= 1;
            }
            let chi: i64 = match k % 4 {
                1 => 1,
                3 => -1,
                _ => 0,
            };
            if chi != 0 {
                // (-1)^(k - Omega) = (-1)^(k + Omega)
                let sign = if (k + o as u64) % 2 == 0 { 1 } else { -1 };
                s += sign * chi;
                if s > max_s {
                    max_s = s;
                }
                if s < min_s {
                    min_s = s;
                }
                if first_fail.is_none() && s >= 0 {
                    first_fail = Some(k);
                    println!("FIRST FAILURE: n = {}  S(n) = {}", k, s);
                }
            }
        }
        lo = hi + 1;
        if lo >= next_report {
            eprintln!(
                "  reached {}  S={}  min={} max={}  elapsed={:?}",
                next_report, s, min_s, max_s, t0.elapsed()
            );
            next_report += 100_000_000;
        }
    }
    println!(
        "N={} first_fail={:?} max_S={} min_S={} final_S={} elapsed={:?}",
        n, first_fail, max_s, min_s, s, t0.elapsed()
    );
}
