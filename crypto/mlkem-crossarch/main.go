// ML-KEM-768 cross-architecture byte-equivalence harness (msn crossisa).
//
// For a small set of publicly derived seeds, derive a decapsulation key,
// encapsulate with fixed FIPS 203 Encaps_internal randomness, decapsulate, and
// emit SHA-256 digests of the byte strings that cross an API boundary.
// Raw secrets (seed, shared keys) are never printed.
//
// Seeds:   seed_i = SHA256("frontier-exec-2026-11-25/crossisa/mlkem768/seed/<i>")
//
//	|| SHA256("frontier-exec-2026-11-25/crossisa/mlkem768/seed/<i>/part2")
//
// Encaps randomness (FIPS 203 m):
//
//	m_i   = SHA256("frontier-exec-2026-11-25/crossisa/mlkem768/m/<i>")
package main

import (
	"bytes"
	"crypto/mlkem"
	"crypto/mlkem/mlkemtest"
	"crypto/sha256"
	"encoding/hex"
	"flag"
	"fmt"
	"os"
	"runtime"
)

const cases = 5

func digest(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

func seedFor(i int) []byte {
	a := sha256.Sum256([]byte(fmt.Sprintf("frontier-exec-2026-11-25/crossisa/mlkem768/seed/%d", i)))
	b := sha256.Sum256([]byte(fmt.Sprintf("frontier-exec-2026-11-25/crossisa/mlkem768/seed/%d/part2", i)))
	return append(a[:], b[:]...)
}

func mFor(i int) []byte {
	h := sha256.Sum256([]byte(fmt.Sprintf("frontier-exec-2026-11-25/crossisa/mlkem768/m/%d", i)))
	return h[:]
}

func main() {
	ctOut := flag.String("ct-out", "", "optional path for public ciphertext hex, one 'case<TAB>ct_hex<TAB>ct_rej_hex' per line")
	flag.Parse()

	fmt.Printf("META go_version %s\n", runtime.Version())
	fmt.Printf("META goos %s\n", runtime.GOOS)
	fmt.Printf("META goarch %s\n", runtime.GOARCH)
	fmt.Printf("META pid %d\n", os.Getpid())
	fmt.Println("KAT case seed_sha256 pk_sha256 pk_len sk_sha256 sk_len ct_sha256 ct_len ss_sha256 ss_len ss_rej_sha256 decaps_ok rej_differs rederive_ok")

	var failures int
	var ctLines []string
	for i := 0; i < cases; i++ {
		seed := seedFor(i)

		dk, err := mlkem.NewDecapsulationKey768(seed)
		if err != nil {
			fmt.Fprintf(os.Stderr, "case %d: keygen: %v\n", i, err)
			os.Exit(1)
		}
		ek := dk.EncapsulationKey()
		pk := ek.Bytes()
		sk := dk.Bytes() // 64-byte seed form; FIPS 203 expanded dk is not exposed

		ss, ct, err := mlkemtest.Encapsulate768(ek, mFor(i))
		if err != nil {
			fmt.Fprintf(os.Stderr, "case %d: encaps: %v\n", i, err)
			os.Exit(1)
		}

		ssDec, err := dk.Decapsulate(ct)
		if err != nil {
			fmt.Fprintf(os.Stderr, "case %d: decaps: %v\n", i, err)
			os.Exit(1)
		}
		decapsOK := bytes.Equal(ss, ssDec)

		// Implicit rejection: a corrupted ciphertext must yield J(z || ct'), which
		// exercises the z half of the seed and the constant-time select.
		ctRej := bytes.Clone(ct)
		ctRej[0] ^= 0x01
		ssRej, err := dk.Decapsulate(ctRej)
		if err != nil {
			fmt.Fprintf(os.Stderr, "case %d: decaps(rej): %v\n", i, err)
			os.Exit(1)
		}
		rejDiffers := !bytes.Equal(ss, ssRej)
		ctLines = append(ctLines, fmt.Sprintf("%d\t%s\t%s", i, hex.EncodeToString(ct), hex.EncodeToString(ctRej)))

		// Re-derivation inside one process: the seeded path must not draw randomness.
		dk2, err := mlkem.NewDecapsulationKey768(seed)
		if err != nil {
			fmt.Fprintf(os.Stderr, "case %d: keygen2: %v\n", i, err)
			os.Exit(1)
		}
		ss3, ct3, err := mlkemtest.Encapsulate768(dk2.EncapsulationKey(), mFor(i))
		if err != nil {
			fmt.Fprintf(os.Stderr, "case %d: encaps2: %v\n", i, err)
			os.Exit(1)
		}
		rederiveOK := bytes.Equal(pk, dk2.EncapsulationKey().Bytes()) &&
			bytes.Equal(ct, ct3) && bytes.Equal(ss, ss3)

		if !decapsOK || !rederiveOK || !rejDiffers {
			failures++
		}

		fmt.Printf("KAT %d %s %s %d %s %d %s %d %s %d %s %t %t %t\n",
			i, digest(seed), digest(pk), len(pk), digest(sk), len(sk),
			digest(ct), len(ct), digest(ss), len(ss), digest(ssRej),
			decapsOK, rejDiffers, rederiveOK)
	}

	if *ctOut != "" {
		// Ciphertexts are public; seeds, decapsulation keys and shared keys are not.
		var b bytes.Buffer
		for _, l := range ctLines {
			b.WriteString(l)
			b.WriteByte('\n')
		}
		if err := os.WriteFile(*ctOut, b.Bytes(), 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "ct-out: %v\n", err)
			os.Exit(1)
		}
	}

	// Randomised path. Not byte-comparable across processes or cohorts; recorded	// only to show where randomness enters (Go draws 32 bytes from the FIPS DRBG
	// per Encapsulate call, see crypto/internal/fips140/mlkem/mlkem768.go).
	dkR, err := mlkem.NewDecapsulationKey768(seedFor(0))
	if err != nil {
		fmt.Fprintf(os.Stderr, "random path: keygen: %v\n", err)
		os.Exit(1)
	}
	ekR := dkR.EncapsulationKey()
	ssA, ctA := ekR.Encapsulate()
	ssB, ctB := ekR.Encapsulate()
	ssDecA, _ := dkR.Decapsulate(ctA)
	ssDecB, _ := dkR.Decapsulate(ctB)
	fmt.Printf("RND encapsulate_distinct_ct %t\n", !bytes.Equal(ctA, ctB))
	fmt.Printf("RND encapsulate_distinct_ss %t\n", !bytes.Equal(ssA, ssB))
	fmt.Printf("RND encapsulate_decaps_ok %t\n", bytes.Equal(ssA, ssDecA) && bytes.Equal(ssB, ssDecB))
	fmt.Printf("RND ct_len %d\n", len(ctA))
	fmt.Printf("RND ss_len %d\n", len(ssA))

	if failures != 0 {
		fmt.Fprintf(os.Stderr, "%d case(s) failed self-checks\n", failures)
		os.Exit(1)
	}
}
