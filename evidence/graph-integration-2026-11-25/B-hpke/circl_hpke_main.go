// CIRCL v1.6.5 HPKE Base-mode sender using KEM_XWING / HKDF-SHA256 / AES-128-GCM.
// The recipient X-Wing public key (packed, 1216 bytes) and the 64-byte
// encapsulation seed are supplied by the caller, so the KEM inputs are exactly
// those of the recorded audit; only the HPKE key schedule is CIRCL's.
package main

import (
	"bytes"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"

	"github.com/cloudflare/circl/hpke"
)

type out struct {
	Enc    string `json:"enc"`
	Ct     string `json:"ct"`
	Export string `json:"export"`
}

func mustHex(s string) []byte {
	b, err := hex.DecodeString(s)
	if err != nil {
		panic(err)
	}
	return b
}

func main() {
	if len(os.Args) != 7 {
		fmt.Fprintln(os.Stderr, "usage: circl_hpke pk_hex eseed_hex info_hex aad_hex pt_hex expctx_hex")
		os.Exit(2)
	}
	pkBytes, eseed := mustHex(os.Args[1]), mustHex(os.Args[2])
	info, aad, pt := mustHex(os.Args[3]), mustHex(os.Args[4]), mustHex(os.Args[5])
	expctx := mustHex(os.Args[6])

	scheme := hpke.KEM_XWING.Scheme()
	pk, err := scheme.UnmarshalBinaryPublicKey(pkBytes)
	if err != nil {
		panic(err)
	}
	suite := hpke.NewSuite(hpke.KEM_XWING, hpke.KDF_HKDF_SHA256, hpke.AEAD_AES128GCM)
	sender, err := suite.NewSender(pk, info)
	if err != nil {
		panic(err)
	}
	enc, sealer, err := sender.Setup(bytes.NewReader(eseed))
	if err != nil {
		panic(err)
	}
	ct, err := sealer.Seal(pt, aad)
	if err != nil {
		panic(err)
	}
	exported := sealer.Export(expctx, 32)

	json.NewEncoder(os.Stdout).Encode(out{
		Enc:    hex.EncodeToString(enc),
		Ct:     hex.EncodeToString(ct),
		Export: hex.EncodeToString(exported),
	})
}
