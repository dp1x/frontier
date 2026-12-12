// Command mldsaedge drives a bounded comparison of Go's crypto/mldsa against
// other ML-DSA implementations. It only uses the public crypto/mldsa API.
//
// Modes:
//
//	emit   -out <file>             write deterministic vectors (keys, messages, signatures)
//	signmu -in <file> -out <file>  SignExternalMu (crypto.MLDSAMu) over supplied mu
//	derive -in <file> -out <file>  public key derived from a supplied 32-byte seed
//	signdet -in <file> -out <file> deterministic signature for seed/message/context
//	verify -in <file> -out <file>  verify a JSON list of cases
package main

import (
	"crypto"
	"crypto/mldsa"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"runtime"
)

func paramsFor(name string) (mldsa.Parameters, error) {
	switch name {
	case "ML-DSA-44":
		return mldsa.MLDSA44(), nil
	case "ML-DSA-65":
		return mldsa.MLDSA65(), nil
	case "ML-DSA-87":
		return mldsa.MLDSA87(), nil
	}
	return mldsa.Parameters{}, fmt.Errorf("unknown parameter set %q", name)
}

func mustHex(s string) []byte {
	b, err := hex.DecodeString(s)
	if err != nil {
		panic(err)
	}
	return b
}

func seqSeed(start byte, n int) []byte {
	b := make([]byte, n)
	for i := range b {
		b[i] = start + byte(i)
	}
	return b
}

func pattern(n int) []byte {
	b := make([]byte, n)
	for i := range b {
		b[i] = byte(i*31 + 7)
	}
	return b
}

// ctx255 is a 255-byte context containing NUL, 0xff and high-bit bytes, so the
// byte-string handling of the API is exercised rather than printable ASCII only.
func ctx255() []byte {
	unit := []byte{0x00, 0xff, 0x80, 0x01, 0x7f}
	b := make([]byte, 0, 255)
	for len(b)+len(unit) <= 255 {
		b = append(b, unit...)
	}
	return b
}

type vector struct {
	ID     string `json:"id"`
	Set    string `json:"set"`
	Seed   string `json:"seed"`
	PK     string `json:"pk"`
	Msg    string `json:"msg"`
	Ctx    string `json:"ctx"`
	Sig    string `json:"sig"`
	SigAlt string `json:"sig_alt,omitempty"`
	Note   string `json:"note"`
}

type apiCell struct {
	ID   string `json:"id"`
	OK   bool   `json:"ok"`
	Err  string `json:"err,omitempty"`
	Note string `json:"note"`
}

type emitOut struct {
	GoVersion string            `json:"go_version"`
	Goos      string            `json:"goos"`
	Goarch    string            `json:"goarch"`
	Sets      map[string]meta   `json:"sets"`
	Vectors   []vector          `json:"vectors"`
	APICells  []apiCell         `json:"api_cells"`
	Extra     map[string]string `json:"extra"`
}

type meta struct {
	PublicKeySize int `json:"public_key_size"`
	SignatureSize int `json:"signature_size"`
}

func signDet(sk *mldsa.PrivateKey, msg, ctx []byte) ([]byte, error) {
	return sk.SignDeterministic(msg, &mldsa.Options{Context: string(ctx)})
}

func doEmit(path string) error {
	sets := []string{"ML-DSA-44", "ML-DSA-65", "ML-DSA-87"}
	seeds := map[string][]byte{
		"key1": seqSeed(0x00, 32),
		"key2": seqSeed(0x20, 32),
	}
	baseMsg := []byte("mldsa-edge baseline message")
	out := emitOut{
		GoVersion: runtime.Version(),
		Goos:      runtime.GOOS,
		Goarch:    runtime.GOARCH,
		Sets:      map[string]meta{},
		Extra:     map[string]string{},
	}
	type scenario struct {
		name string
		msg  []byte
		ctx  []byte
	}
	for _, setName := range sets {
		params, err := paramsFor(setName)
		if err != nil {
			return err
		}
		out.Sets[setName] = meta{PublicKeySize: params.PublicKeySize(), SignatureSize: params.SignatureSize()}
		sk1, err := mldsa.NewPrivateKey(params, seeds["key1"])
		if err != nil {
			return err
		}
		sk2, err := mldsa.NewPrivateKey(params, seeds["key2"])
		if err != nil {
			return err
		}
		scenarios := []scenario{
			{"base", baseMsg, []byte("mldsa-edge-v1")},
			{"ctx_empty", baseMsg, []byte("")},
			{"ctx_255", baseMsg, ctx255()},
			{"msg_empty", []byte(""), []byte("mldsa-edge-v1")},
			{"msg_4096", pattern(4096), []byte("mldsa-edge-v1")},
			{"ctx_boundary", []byte("bc"), []byte("a")},
			{"key2", baseMsg, []byte("mldsa-edge-v1")},
		}
		for _, sc := range scenarios {
			sk := sk1
			if sc.name == "key2" {
				sk = sk2
			}
			sig, err := signDet(sk, sc.msg, sc.ctx)
			if err != nil {
				return fmt.Errorf("%s/%s: %w", setName, sc.name, err)
			}
			v := vector{
				ID:   setName + "/" + sc.name,
				Set:  setName,
				Seed: hex.EncodeToString(sk.Bytes()),
				PK:   hex.EncodeToString(sk.PublicKey().Bytes()),
				Msg:  hex.EncodeToString(sc.msg),
				Ctx:  hex.EncodeToString(sc.ctx),
				Sig:  hex.EncodeToString(sig),
			}
			if sc.name == "base" {
				h1, err := sk.Sign(nil, sc.msg, &mldsa.Options{Context: string(sc.ctx)})
				if err != nil {
					return err
				}
				h2, err := sk.Sign(nil, sc.msg, &mldsa.Options{Context: string(sc.ctx)})
				if err != nil {
					return err
				}
				v.SigAlt = hex.EncodeToString(h1)
				v.Note = fmt.Sprintf("hedged_signatures_differ=%t", hex.EncodeToString(h1) != hex.EncodeToString(h2))
			}
			out.Vectors = append(out.Vectors, v)
		}
	}

	// API-level cells for the context option and the crypto.Signer interface.
	sk44, err := mldsa.NewPrivateKey(mldsa.MLDSA44(), seeds["key1"])
	if err != nil {
		return err
	}
	pk44 := sk44.PublicKey()
	add := func(id string, ok bool, err error, note string) {
		c := apiCell{ID: id, OK: ok, Note: note}
		if err != nil {
			c.Err = err.Error()
		}
		out.APICells = append(out.APICells, c)
	}
	// 255-byte context built from a 2-byte UTF-8 sequence plus one ASCII byte:
	// 127*2+1 = 255 bytes, 128 runes.
	utf8_255 := append([]byte{}, []byte("a")...)
	for i := 0; i < 127; i++ {
		utf8_255 = append(utf8_255, 0xc3, 0xa9)
	}
	utf8_256 := []byte{}
	for i := 0; i < 128; i++ {
		utf8_256 = append(utf8_256, 0xc3, 0xa9)
	}
	sig, err := signDet(sk44, baseMsg, []byte("mldsa-edge-v1"))
	add("sign_ctx_255_bytes_accept", err == nil && len(sig) == 2420, err, "ctx = 255-byte byte string")
	_, err = signDet(sk44, baseMsg, make([]byte, 256))
	add("sign_ctx_256_bytes_error", err != nil, err, "FIPS 204 Algorithm 2 step 1 returns error when |ctx|>255")
	_, err = signDet(sk44, baseMsg, utf8_256)
	add("sign_ctx_256_bytes_utf8_error", err != nil, err, "ctx is 128 x U+00E9 = 256 bytes; length is in bytes, not runes")
	sigUtf8, err := signDet(sk44, baseMsg, utf8_255)
	add("sign_ctx_255_bytes_utf8_accept", err == nil && len(sigUtf8) == 2420, err, "ctx is 127 x U+00E9 + 'a' = 255 bytes")
	// nil opts means the zero Options value (empty context).
	sigNil, err := sk44.Sign(nil, baseMsg, nil)
	if err != nil {
		add("sign_nil_opts", false, err, "Sign with nil opts")
	} else {
		add("sign_nil_opts", true, nil, "Sign with nil opts")
		add("verify_nil_opts_accepts_empty_ctx", mldsa.Verify(pk44, baseMsg, sigNil, nil) == nil, mldsa.Verify(pk44, baseMsg, sigNil, nil),
			"Verify with nil opts must equal empty-context verification")
	}
	// A plain crypto.SignerOpts (HashFunc zero) signs with the empty context.
	sigPlain, err := sk44.Sign(nil, baseMsg, crypto.Hash(0))
	if err != nil {
		add("sign_plain_hashopts", false, err, "Sign with crypto.Hash(0) as SignerOpts")
	} else {
		add("sign_plain_hashopts", true, nil, "Sign with crypto.Hash(0) as SignerOpts")
		add("verify_plain_hashopts_empty_ctx", mldsa.Verify(pk44, baseMsg, sigPlain, &mldsa.Options{}) == nil, nil,
			"signature made with crypto.Hash(0) must verify under the empty context")
	}
	// Unknown HashFunc must be rejected.
	_, err = sk44.Sign(nil, baseMsg, crypto.SHA256)
	add("sign_sha256_opts_rejected", err != nil, err, "only HashFunc 0 and crypto.MLDSAMu are accepted")

	// A 64-byte mu that is not a real message representative is accepted by the
	// API but only verifies through the matching external-mu path; the short/long
	// mu cells check the length gate.
	_, err = sk44.Sign(nil, make([]byte, 63), crypto.MLDSAMu)
	add("sign_external_mu_63_error", err != nil, err, "mu must be 64 bytes")
	_, err = sk44.Sign(nil, make([]byte, 65), crypto.MLDSAMu)
	add("sign_external_mu_65_error", err != nil, err, "mu must be 64 bytes")
	_, err = mldsa.NewPrivateKey(mldsa.MLDSA44(), make([]byte, 31))
	add("keygen_seed_31_error", err != nil, err, "seed must be 32 bytes")
	_, err = mldsa.NewPrivateKey(mldsa.MLDSA44(), make([]byte, 33))
	add("keygen_seed_33_error", err != nil, err, "seed must be 32 bytes")

	b, err := json.MarshalIndent(out, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, b, 0o644)
}

type signMuIn struct {
	ID   string `json:"id"`
	Set  string `json:"set"`
	Seed string `json:"seed"`
	Mu   string `json:"mu"`
}

type signMuOut struct {
	ID  string `json:"id"`
	Sig string `json:"sig"`
	Err string `json:"err,omitempty"`
}

func doSignMu(inPath, outPath string) error {
	b, err := os.ReadFile(inPath)
	if err != nil {
		return err
	}
	var in []signMuIn
	if err := json.Unmarshal(b, &in); err != nil {
		return err
	}
	var out []signMuOut
	for _, c := range in {
		o := signMuOut{ID: c.ID}
		params, err := paramsFor(c.Set)
		if err != nil {
			o.Err = err.Error()
			out = append(out, o)
			continue
		}
		sk, err := mldsa.NewPrivateKey(params, mustHex(c.Seed))
		if err != nil {
			o.Err = err.Error()
			out = append(out, o)
			continue
		}
		sig, err := sk.Sign(nil, mustHex(c.Mu), crypto.MLDSAMu)
		if err != nil {
			o.Err = err.Error()
		} else {
			o.Sig = hex.EncodeToString(sig)
		}
		out = append(out, o)
	}
	b, err = json.MarshalIndent(out, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(outPath, b, 0o644)
}

type verifyIn struct {
	ID  string `json:"id"`
	Set string `json:"set"`
	PK  string `json:"pk"`
	Msg string `json:"msg"`
	Ctx string `json:"ctx"`
	Sig string `json:"sig"`
}

type verifyOut struct {
	ID    string `json:"id"`
	OK    bool   `json:"ok"`
	Stage string `json:"stage"`
	Err   string `json:"err,omitempty"`
}

func doVerify(inPath, outPath string) error {
	b, err := os.ReadFile(inPath)
	if err != nil {
		return err
	}
	var in []verifyIn
	if err := json.Unmarshal(b, &in); err != nil {
		return err
	}
	out := make([]verifyOut, 0, len(in))
	for _, c := range in {
		o := verifyOut{ID: c.ID, Stage: "verify"}
		params, err := paramsFor(c.Set)
		if err != nil {
			o.Stage = "params"
			o.Err = err.Error()
			out = append(out, o)
			continue
		}
		pk, err := mldsa.NewPublicKey(params, mustHex(c.PK))
		if err != nil {
			o.Stage = "pk_parse"
			o.Err = err.Error()
			out = append(out, o)
			continue
		}
		err = mldsa.Verify(pk, mustHex(c.Msg), mustHex(c.Sig), &mldsa.Options{Context: string(mustHex(c.Ctx))})
		if err != nil {
			o.Err = err.Error()
		} else {
			o.OK = true
			o.Stage = "ok"
		}
		out = append(out, o)
	}
	b, err = json.MarshalIndent(out, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(outPath, b, 0o644)
}

// keyIn is used by the derive and signdet modes: both start from a raw seed.
type keyIn struct {
	ID   string `json:"id"`
	Set  string `json:"set"`
	Seed string `json:"seed"`
	Msg  string `json:"msg"`
	Ctx  string `json:"ctx"`
}

type keyOut struct {
	ID  string `json:"id"`
	PK  string `json:"pk"`
	Sig string `json:"sig"`
	Err string `json:"err,omitempty"`
}

func doKey(mode, inPath, outPath string) error {
	b, err := os.ReadFile(inPath)
	if err != nil {
		return err
	}
	var in []keyIn
	if err := json.Unmarshal(b, &in); err != nil {
		return err
	}
	out := make([]keyOut, 0, len(in))
	for _, c := range in {
		o := keyOut{ID: c.ID}
		params, err := paramsFor(c.Set)
		if err == nil {
			var sk *mldsa.PrivateKey
			sk, err = mldsa.NewPrivateKey(params, mustHex(c.Seed))
			if err == nil {
				o.PK = hex.EncodeToString(sk.PublicKey().Bytes())
				if mode == "signdet" {
					var sig []byte
					sig, err = sk.SignDeterministic(mustHex(c.Msg), &mldsa.Options{Context: string(mustHex(c.Ctx))})
					if err == nil {
						o.Sig = hex.EncodeToString(sig)
					}
				}
			}
		}
		if err != nil {
			o.Err = err.Error()
		}
		out = append(out, o)
	}
	b, err = json.MarshalIndent(out, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(outPath, b, 0o644)
}

func main() {
	mode := flag.String("mode", "", "emit|signmu|verify")
	in := flag.String("in", "", "input JSON file")
	out := flag.String("out", "", "output JSON file")
	flag.Parse()
	var err error
	switch *mode {
	case "emit":
		err = doEmit(*out)
	case "signmu":
		err = doSignMu(*in, *out)
	case "verify":
		err = doVerify(*in, *out)
	case "derive", "signdet":
		err = doKey(*mode, *in, *out)
	default:
		err = fmt.Errorf("unknown mode %q", *mode)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "error:", err)
		os.Exit(1)
	}
}
