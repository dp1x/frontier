// Lehmer prime counting, used to check pi(81744924555067) against the claimed
// index m = 2636932401176 of the A247824 witness.
//
// pi(x) = phi(x,a) + ((b+a-2)(b-a+1))/2 - sum_{a<=i<b} pi(x/p_i)
//                                   - sum_{a<=i<c} sum_{i<=j<pi(sqrt(x/p_i))} (pi(x/(p_i p_j)) - j)
// with a = pi(x^(1/4)), b = pi(sqrt x), c = pi(cbrt x); standard Meissel-Lehmer.
use std::time::Instant;

const SIEVE_LIMIT: usize = 10_000_000;
const PHI_N: usize = 100_000;
const PHI_K: usize = 100;

struct Ctx {
    primes: Vec<u32>,
    pi: Vec<u32>,
    phi_tab: Vec<u32>, // PHI_N * (PHI_K+1)
}

impl Ctx {
    fn phi(&self, x: u64, s: usize) -> u64 {
        if s == 0 {
            return x;
        }
        if s == 1 {
            return x - x / 2;
        }
        if s < PHI_K && x < PHI_N as u64 {
            return self.phi_tab[x as usize * (PHI_K + 1) + s] as u64;
        }
        self.phi(x, s - 1) - self.phi(x / self.primes[s - 1] as u64, s - 1)
    }

    fn pi_fn(&self, x: u64) -> u64 {
        if x < SIEVE_LIMIT as u64 {
            return self.pi[x as usize] as u64;
        }
        let a = self.pi_fn(isqrt4(x));
        let b = self.pi_fn(isqrt(x));
        let c = self.pi_fn(icbrt(x));
        let mut sum = self.phi(x, a as usize) + ((b + a - 2) * (b - a + 1)) / 2;
        let mut i = a;
        while i < b {
            let w = x / self.primes[i as usize] as u64;
            sum -= self.pi_fn(w);
            if i < c {
                let lim = self.pi_fn(isqrt(w));
                let mut j = i;
                while j < lim {
                    sum -= self.pi_fn(w / self.primes[j as usize] as u64) - j;
                    j += 1;
                }
            }
            i += 1;
        }
        sum
    }
}

fn isqrt(x: u64) -> u64 {
    let mut r = (x as f64).sqrt() as u64;
    while r * r > x {
        r -= 1;
    }
    while (r + 1) * (r + 1) <= x {
        r += 1;
    }
    r
}

fn icbrt(x: u64) -> u64 {
    let mut r = (x as f64).cbrt() as u64;
    while r * r * r > x {
        r -= 1;
    }
    while (r + 1) * (r + 1) * (r + 1) <= x {
        r += 1;
    }
    r
}

fn isqrt4(x: u64) -> u64 {
    isqrt(isqrt(x))
}

fn main() {
    let t0 = Instant::now();
    // sieve
    let mut composite = vec![false; SIEVE_LIMIT + 1];
    let mut primes: Vec<u32> = Vec::new();
    let mut pi = vec![0u32; SIEVE_LIMIT + 1];
    let mut count = 0u32;
    for i in 2..=SIEVE_LIMIT {
        if !composite[i] {
            primes.push(i as u32);
            count += 1;
            if (i as u64) * (i as u64) <= SIEVE_LIMIT as u64 {
                let mut j = i * i;
                while j <= SIEVE_LIMIT {
                    composite[j] = true;
                    j += i;
                }
            }
        }
        pi[i] = count;
    }
    eprintln!("sieve: {} primes, {:?}", primes.len(), t0.elapsed());

    // phi table
    let mut phi_tab = vec![0u32; PHI_N * (PHI_K + 1)];
    for x in 1..PHI_N {
        phi_tab[x * (PHI_K + 1)] = x as u32;
    }
    for s in 1..=PHI_K {
        let p = primes[s - 1] as usize;
        for x in 0..PHI_N {
            let v = phi_tab[x * (PHI_K + 1) + s - 1] - phi_tab[(x / p) * (PHI_K + 1) + s - 1];
            phi_tab[x * (PHI_K + 1) + s] = v;
        }
    }
    eprintln!("phi table: {:?}", t0.elapsed());

    let ctx = Ctx { primes, pi, phi_tab };

    // validation against well-known pi values
    let known: [(u64, u64); 13] = [
        (10, 4),
        (100, 25),
        (1_000, 168),
        (10_000, 1229),
        (100_000, 9592),
        (1_000_000, 78498),
        (10_000_000, 664579),
        (100_000_000, 5761455),
        (1_000_000_000, 50847534),
        (10_000_000_000, 455052511),
        (100_000_000_000, 4118054813),
        (1_000_000_000_000, 37607912018),
        (10_000_000_000_000, 346065536839),
    ];
    let mut ok = true;
    for (x, want) in known {
        let t = Instant::now();
        let got = ctx.pi_fn(x);
        let status = if got == want { "OK" } else { ok = false; "BAD" };
        println!("pi({}) = {} expected {} -> {} ({:?})", x, got, want, status, t.elapsed());
    }
    println!("validation: {}", if ok { "ALL OK" } else { "FAILED" });

    // the A247824 witness check
    let p_m: u64 = 81_744_924_555_067;
    let t = Instant::now();
    let got = ctx.pi_fn(p_m);
    println!("pi({}) = {}  (claimed m = 2636932401176)  [{:?}]", p_m, got, t.elapsed());
    println!("MATCH: {}", got == 2_636_932_401_176);
    // one below and the next prime above
    let below = ctx.pi_fn(p_m - 1);
    println!("pi({}) = {} (should be m-1)", p_m - 1, below);
}
