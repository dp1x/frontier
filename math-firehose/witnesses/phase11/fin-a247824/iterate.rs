// Enumerate fixed points m = pi'(k*(m+n) - p_n) + 1 (n = 1322164) for one k,
// using exact Lucy_Hedgehog prime counting, and test whether each fixed point
// is an exact solution (i.e. k*(m+n) - p_n is prime, so it equals p_m).
// Usage: iterate.exe <k> [max_fixed] [max_steps]
use std::env;

fn isqrt(n: u64) -> u64 {
    let mut r = (n as f64).sqrt() as u64;
    while r * r > n { r -= 1; }
    while (r + 1) * (r + 1) <= n { r += 1; }
    r
}

fn prime_pi(n: u64) -> u64 {
    if n < 2 { return 0; }
    let r = isqrt(n) as usize;
    let mut big = vec![0u64; r + 1];
    let mut small = vec![0u32; r + 1];
    for i in 1..=r { big[i] = n / (i as u64) - 1; }
    for v in 1..=r { small[v] = v as u32 - 1; }
    let mut p: usize = 2;
    while p <= r {
        if small[p] > small[p - 1] {
            let sp = small[p - 1];
            let p2 = (p as u64) * (p as u64);
            if p2 > n { break; }
            let imax = std::cmp::min(r as u64, n / p2);
            for i in 1..=imax {
                let ip = (i as usize) * p;
                let s = if ip <= r { big[ip] } else { small[(n / (ip as u64)) as usize] as u64 };
                big[i as usize] -= s - sp as u64;
            }
            let mut v = r;
            while (v as u64) >= p2 {
                small[v] -= small[v / p] - sp;
                v -= 1;
            }
        }
        p += 1;
    }
    big[1]
}

fn is_prime(n: u64) -> bool {
    if n < 2 { return false; }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n % p == 0 { return n == p; }
    }
    let mut d = n - 1;
    let mut s = 0u32;
    while d % 2 == 0 { d /= 2; s += 1; }
    'base: for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = {
            let (mut r, mut b, mut e) = (1u128, (a % n) as u128, d);
            let m = n as u128;
            while e > 0 {
                if e & 1 == 1 { r = r * b % m; }
                b = b * b % m;
                e >>= 1;
            }
            r as u64
        };
        if x == 1 || x == n - 1 { continue; }
        for _ in 0..s - 1 {
            x = ((x as u128 * x as u128) % n as u128) as u64;
            if x == n - 1 { continue 'base; }
        }
        return false;
    }
    true
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let k: u64 = args.get(1).map(|s| s.parse().unwrap()).unwrap_or(16);
    let max_fixed: u32 = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(30);
    let max_steps: u32 = args.get(3).map(|s| s.parse().unwrap()).unwrap_or(1500);
    let n: u64 = 1_322_164;
    let pn: u64 = 20_868_473;
    let bound: u64 = n * (n - 1);

    let mut m: u64 = 1;
    let mut nfixed = 0;
    let mut solutions: Vec<(u64, u64)> = Vec::new();
    let mut calls: u64 = 0;
    loop {
        let mut steps = 0;
        loop {
            let t = k * (m + n) - pn;
            let pit = if t == 0 { 0 } else { prime_pi(t - 1) };
            calls += 1;
            let nm = std::cmp::max(m, std::cmp::min(bound, pit + 1));
            steps += 1;
            if nm >= bound {
                println!("k={} reached bound after {} steps (no fixed point below bound)", k, steps);
                return;
            }
            if nm == m || steps >= max_steps {
                m = nm;
                break;
            }
            m = nm;
        }
        nfixed += 1;
        let t = k * (m + n) - pn;
        let sol = t > 0 && is_prime(t) && prime_pi(t) == m;
        println!("k={} fixed#{} m={} t={} t_prime={} is_solution={}", k, nfixed, m, t, is_prime(t), sol);
        if sol { solutions.push((m, t)); }
        if m >= bound || nfixed >= max_fixed { break; }
        m += 1;
    }
    println!("k={} DONE solutions={:?} pi_calls={}", k, solutions, calls);
}
