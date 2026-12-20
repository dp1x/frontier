// Lucy_Hedgehog / Meissel-style prime counting: computes pi(v) for every
// v in { floor(x/i) : i <= sqrt(x) } U { 1..sqrt(x) } in O(x^(3/4)/log x).
//
// usage: lucy.exe <x> [x2 ...]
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

fn lucy(x: u64) -> u64 {
    let r = isqrt(x) as usize;
    // sieve primes to r
    let mut comp = vec![false; r + 1];
    let mut primes: Vec<u32> = Vec::new();
    for i in 2..=r {
        if !comp[i] {
            primes.push(i as u32);
            if i * i <= r {
                let mut j = i * i;
                while j <= r {
                    comp[j] = true;
                    j += i;
                }
            }
        }
    }
    // small[v] = S[v] for v <= r ; large[i] = S[x/i]
    let mut small: Vec<u32> = (0..=r as u32).collect();
    for v in 0..=r {
        small[v] = (v as u32).wrapping_sub(1);
    }
    small[0] = 0;
    let mut large: Vec<u64> = vec![0; r + 1];
    for i in 1..=r {
        large[i] = x / i as u64 - 1;
    }
    for &p in &primes {
        let p = p as u64;
        let p2 = p * p;
        if p2 > x {
            break;
        }
        let sp = small[(p - 1) as usize] as u64;
        let imax = ((x / p2) as usize).min(r);
        for i in 1..=imax {
            let d = i as u64 * p;
            let sub = if d <= r as u64 {
                large[d as usize]
            } else {
                small[(x / d) as usize] as u64
            };
            large[i] -= sub - sp;
        }
        let mut v = r as u64;
        while v >= p2 {
            let sub = small[(v / p) as usize] as u64;
            small[v as usize] -= (sub - sp) as u32;
            v -= 1;
        }
    }
    // verify small[] against sieve pi for a few points
    if x == 1_000_000_000_000 {
        let mut cnt = 0u32;
        let mut check_ok = true;
        for v in 2..=r {
            if !comp[v] {
                cnt += 1;
            }
            if small[v] != cnt {
                check_ok = false;
                eprintln!("small[{}] = {} but sieve count {}", v, small[v], cnt);
                break;
            }
        }
        eprintln!("small[] self-check vs sieve: {}", check_ok);
    }
    large[1]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let xs: Vec<u64> = if args.len() > 1 {
        args[1..].iter().map(|s| s.parse().unwrap()).collect()
    } else {
        vec![1_000_000_000]
    };
    for x in xs {
        let t = std::time::Instant::now();
        let p = lucy(x);
        println!("pi({}) = {}  [{:?}]", x, p, t.elapsed());
    }
}
