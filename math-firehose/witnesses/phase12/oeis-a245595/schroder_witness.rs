// Verify the A245595 witness: p = 378309887 divides the large Schroder
// number S(20239789).  Recurrence (n+1) S_n = 3(2n-1) S_{n-1} - (n-2) S_{n-2},
// all arithmetic modulo the prime p.
fn inv_mod(a: u64, p: u64) -> u64 {
    // extended Euclid on i128 to avoid overflow
    let (mut t, mut newt) = (0i128, 1i128);
    let (mut r, mut newr) = (p as i128, a as i128);
    while newr != 0 {
        let q = r / newr;
        let tmp = t - q * newt; t = newt; newt = tmp;
        let tmp = r - q * newr; r = newr; newr = tmp;
    }
    if t < 0 { t += p as i128; }
    t as u64
}

fn main() {
    let p: u64 = 378_309_887;
    let n_target: u64 = 20_239_789;
    let mul = |a: u64, b: u64| ((a as u128 * b as u128) % p as u128) as u64;
    let sub = |a: u64, b: u64| (a + p - b % p) % p;
    let (mut s0, mut s1) = (1u64, 2u64); // S(0), S(1)
    if n_target == 0 { println!("S(0) mod p = {}", s0); return; }
    if n_target == 1 { println!("S(1) mod p = {}", s1); return; }
    let mut n: u64 = 2;
    while n <= n_target {
        let c1 = mul(3, (2 * n - 1) % p);
        let c2 = (n - 2) % p;
        let num = sub(mul(c1, s1), mul(c2, s0));
        let s2 = mul(num, inv_mod(n + 1, p));
        s0 = s1; s1 = s2;
        n += 1;
    }
    println!("S({}) mod {} = {}", n_target, p, s1);
}
