// Same computation as a401365_search.rs but with u64 remainders (range > 2^32)
// and a wall-clock cap. Prints a final summary even when the cap is hit.
//
// usage: a401365_extend.exe <N> <block> <time_limit_secs>
use std::env;
use std::time::Instant;

fn main() {
    let args: Vec<String> = env::args().collect();
    let n: u64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(10_000_000_000);
    let block: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(1 << 21);
    let time_limit: u64 = args.get(3).map(|s| s.parse().unwrap()).unwrap_or(240);
    let t0 = Instant::now();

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

    let mut s: i64 = 0;
    let mut first_fail: Option<u64> = None;
    let mut max_s: i64 = i64::MIN;
    let mut min_s: i64 = i64::MAX;
    let mut last_minus1: u64 = 0;
    let mut visits_minus1: u64 = 0;
    let mut rem = vec![0u64; block];
    let mut om = vec![0u8; block];
    let mut lo: u64 = 1;
    let mut reached: u64 = 0;
    'outer: while lo <= n {
        if t0.elapsed().as_secs() >= time_limit {
            break 'outer;
        }
        let hi = (lo + block as u64 - 1).min(n);
        let len = (hi - lo + 1) as usize;
        for i in 0..len {
            rem[i] = lo + i as u64;
            om[i] = 0;
        }
        for &p in &primes {
            let p = p as u64;
            let mut start = ((lo + p - 1) / p) * p;
            while start <= hi {
                let idx = (start - lo) as usize;
                om[idx] ^= 1;
                let mut r = rem[idx] / p;
                while r % p == 0 {
                    om[idx] ^= 1;
                    r /= p;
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
                let sign = if (k + o as u64) % 2 == 0 { 1 } else { -1 };
                s += sign * chi;
                if s > max_s {
                    max_s = s;
                }
                if s < min_s {
                    min_s = s;
                }
                if s == -1 {
                    visits_minus1 += 1;
                    last_minus1 = k;
                }
                if first_fail.is_none() && s >= 0 {
                    first_fail = Some(k);
                    println!("FIRST FAILURE: n = {}  S(n) = {}", k, s);
                }
            }
        }
        reached = hi;
        lo = hi + 1;
    }
    println!(
        "range=[1,{}] reached={} (N={}) first_fail={:?} max_S={} min_S={} final_S={} visits_to_-1={} last_-1_at={} elapsed={:?}",
        n, reached, n, first_fail, max_s, min_s, s, visits_minus1, last_minus1, t0.elapsed()
    );
}
