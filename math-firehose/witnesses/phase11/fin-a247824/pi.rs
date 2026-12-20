// Exact prime counting  pi(n)  via the Lucy_Hedgehog / Meissel combinatorial DP.
// O(n^{3/4}) time, O(sqrt n) memory.  Validated against known pi(10^k) values.
// Usage: pi.exe <n>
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
    let mut big = vec![0u64; r + 1];    // big[i] = S(n / i),  i = 1..=r
    let mut small = vec![0u32; r + 1];  // small[v] = S(v),    v = 1..=r
    for i in 1..=r { big[i] = n / (i as u64) - 1; }
    for v in 1..=r { small[v] = v as u32 - 1; }
    let mut p: usize = 2;
    while p <= r {
        if small[p] > small[p - 1] {
            // p is prime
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

fn main() {
    let n: u64 = env::args().nth(1).expect("usage: pi <n>").parse().unwrap();
    println!("pi({}) = {}", n, prime_pi(n));
}
