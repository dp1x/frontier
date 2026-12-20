// Scan m = 1..mmax for solutions of (m + n) | (p_m + p_n), n = 1322164.
// Any hit proves a(n) <= m, directly from the definition of a.
// Usage: scan.exe <sieve_limit> <mmax>
// Needs sieve_limit > p_mmax (about mmax * ln mmax).

use std::env;

fn main() {
    let args: Vec<String> = env::args().collect();
    let lim: u64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(2_000_000_000);
    let mmax: u64 = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(100_000_000);
    let n: u64 = 1_322_164;

    // --- small sieve to get p_n ---
    let pn: u64 = {
        let r: u64 = 30_000_000;
        let mut comp = vec![false; r as usize + 1];
        let mut i = 2u64;
        while i * i <= r {
            if !comp[i as usize] {
                let mut j = i * i;
                while j <= r { comp[j as usize] = true; j += i; }
            }
            i += 1;
        }
        let mut cnt = 0u64;
        let mut last = 0u64;
        for x in 2..=r {
            if !comp[x as usize] {
                cnt += 1;
                last = x;
                if cnt == n { break; }
            }
        }
        assert_eq!(cnt, n);
        last
    };
    println!("p_n = {} (n = {})", pn, n);

    // --- base primes up to sqrt(lim) ---
    let r = (lim as f64).sqrt() as u64 + 1;
    let mut comp = vec![false; r as usize + 1];
    let mut base: Vec<u64> = Vec::new();
    for i in 2..=r {
        if !comp[i as usize] {
            base.push(i);
            let mut j = i * i;
            while j <= r { comp[j as usize] = true; j += i; }
        }
    }

    // --- segmented sieve over odd numbers, scanning primes in order ---
    let seg_odds: u64 = 1 << 23;               // odd numbers per segment (8 Mi)
    let seg_bytes = ((seg_odds + 7) / 8) as usize;
    let mut bits = vec![0u8; seg_bytes];

    let mut m: u64 = 1;      // 2 is the first prime (never appears in the odd-only segment)
    let mut hits: Vec<(u64, u64)> = Vec::new();
    let mut lo: u64 = 1;     // first odd number of current segment
    let mut reported: u64 = 0;

    while lo <= lim {
        let hi = (lo + 2 * seg_odds - 1).min(lim); // last odd number
        for b in bits.iter_mut() { *b = 0; }
        for &p in &base {
            if p == 2 { continue; } // odd-only space: 2 marks nothing
            let p2 = p * p;
            if p2 > hi { break; }
            let start = if p2 >= lo { p2 } else { ((lo + p - 1) / p) * p };
            let mut s = start;
            if s % 2 == 0 { s += p; }
            let mut idx = ((s - lo) / 2) as usize;
            let stride = p as usize;
            while idx < seg_bytes * 8 {
                let x = lo + 2 * idx as u64;
                if x > hi { break; }
                bits[idx >> 3] |= 1 << (idx & 7);
                idx += stride;
            }
        }
        // iterate set-bit-free positions = primes
        let cnt = ((hi - lo) / 2 + 1) as usize;
        for idx in 0..cnt {
            if bits[idx >> 3] & (1 << (idx & 7)) == 0 {
                let x = lo + 2 * idx as u64;
                if x < 2 { continue; }
                m += 1;
                if m <= mmax && (x + pn) % (m + n) == 0 {
                    hits.push((m, x));
                    println!("HIT m = {} p_m = {} (m+n = {}, quotient = {})", m, x, m + n, (x + pn) / (m + n));
                }
                if m >= mmax && m >= n {
                    // still need p_n already known; stop once we covered mmax
                    println!("scanned m up to {} (p = {}), hits: {:?}", m, x, hits);
                    return;
                }
            }
        }
        if m > reported {
            reported = m;
        }
        lo += 2 * seg_odds;
        if m >= mmax && m >= n {
            println!("scanned m up to {} , hits: {:?}", m, hits);
            return;
        }
    }
    println!("done: primes found {}, hits: {:?}", m, hits);
}
