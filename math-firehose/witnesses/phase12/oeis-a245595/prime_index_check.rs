// Check that p = 378309887 is the 20239789-th prime (1-indexed), i.e.
// pi(p) = 20239789 and p is prime.  Odd-only sieve.
fn main() {
    let p: usize = 378_309_887;
    let half = p / 2 + 1; // index i represents 2*i+1
    let mut composite = vec![false; half + 1];
    let mut i = 1usize;
    while (2 * i + 1) * (2 * i + 1) <= p {
        if !composite[i] {
            let q = 2 * i + 1;
            let mut j = (q * q) / 2;
            while j <= half {
                composite[j] = true;
                j += q;
            }
        }
        i += 1;
    }
    let mut count = 1usize; // the prime 2
    for i in 1..=half {
        if 2 * i + 1 <= p && !composite[i] {
            count += 1;
        }
    }
    println!("pi({}) = {} (expected 20239789)", p, count);
    println!("{} is prime: {}", p, !composite[p / 2]);
    println!("MATCH: {}", count == 20_239_789 && !composite[p / 2]);
}
