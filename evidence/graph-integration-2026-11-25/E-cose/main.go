// Reviewer-side independent go-cose probe (separate from the mission driver).
// Reads the same fixtures.jsonl, reports UnmarshalCBOR and Verify outcomes only.
package main

import (
	"bufio"
	"crypto/ed25519"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"

	"github.com/veraison/go-cose"
)

type fixture struct {
	ID      string `json:"fixture_id"`
	Group   string `json:"group"`
	Message string `json:"message_hex"`
}

func main() {
	pub, _ := hex.DecodeString("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 1<<20), 1<<20)
	for sc.Scan() {
		var fx fixture
		if err := json.Unmarshal(sc.Bytes(), &fx); err != nil {
			continue
		}
		raw, err := hex.DecodeString(fx.Message)
		if err != nil {
			fmt.Printf("%-4s hex-error\n", fx.ID)
			continue
		}
		var msg cose.Sign1Message
		if err := msg.UnmarshalCBOR(raw); err != nil {
			fmt.Printf("%-4s %-14s DECODE_REJECT %v\n", fx.ID, fx.Group, err)
			continue
		}
		v, err := cose.NewVerifier(cose.AlgorithmEdDSA, ed25519.PublicKey(pub))
		if err != nil {
			fmt.Printf("%-4s %-14s verifier-error %v\n", fx.ID, fx.Group, err)
			continue
		}
		verr := msg.Verify(nil, v)
		fmt.Printf("%-4s %-14s decoded protected=%d unprotected=%d verify_err=%v\n",
			fx.ID, fx.Group, len(msg.Headers.Protected), len(msg.Headers.Unprotected), verr)
	}
}
