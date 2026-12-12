// COSE_Sign1 duplicate-label probe for go-cose v1.3.0.
//
// Reads JSON lines {"fixture_id", "message_hex", "public_key_hex"} on stdin and
// writes one JSON result per line on stdout.  It reports the library's own
// decode decision, the header maps it ends up with, the bytes it puts in
// Sig_structure, and the result of Verify() with the key supplied per request.
//
// The verification key is supplied by the caller rather than compiled in: a
// hand-transcribed key literal is a silent failure mode in exactly the cells
// that are supposed to be controls.
package main

import (
	"bufio"
	"bytes"
	"crypto/ed25519"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"sort"
	"strings"

	"github.com/fxamacker/cbor/v2"
	"github.com/veraison/go-cose"
)

type request struct {
	FixtureID    string `json:"fixture_id"`
	MessageHex   string `json:"message_hex"`
	PublicKeyHex string `json:"public_key_hex"`
}

type response struct {
	FixtureID         string `json:"fixture_id"`
	DecodeOK          bool   `json:"decode_ok"`
	DecodeError       string `json:"decode_error"`
	ProtectedRawHex   string `json:"protected_raw_hex"`
	ProtectedRendered string `json:"protected_rendered"`
	ProtectedLen      int    `json:"protected_len"`
	UnprotectedRend   string `json:"unprotected_rendered"`
	UnprotectedLen    int    `json:"unprotected_len"`
	AlgProtected      string `json:"alg_protected"`
	AlgProtectedErr   string `json:"alg_protected_error"`
	AlgUnprotected    string `json:"alg_unprotected"`
	MarshalProtected  string `json:"marshal_protected_hex"`
	MarshalProtectErr string `json:"marshal_protected_error"`
	TbsRecomputed     string `json:"tbs_recomputed_hex"`
	TbsRecomputeErr   string `json:"tbs_recomputed_error"`
	SignatureLen      int    `json:"signature_len"`
	PayloadLen        int    `json:"payload_len"`
	PublicKeyHex      string `json:"public_key_hex"`
	VerifyOK          bool   `json:"verify_ok"`
	VerifyError       string `json:"verify_error"`
	DuplicateHint     string `json:"duplicate_hint"`
}

func renderMap(m map[any]any) string {
	if m == nil {
		return "<nil>"
	}
	keys := make([]string, 0, len(m))
	rendered := make(map[string]string, len(m))
	for k, v := range m {
		var key string
		switch typed := k.(type) {
		case int64:
			key = fmt.Sprintf("%d", typed)
		case int:
			key = fmt.Sprintf("%d", typed)
		case string:
			key = fmt.Sprintf("%q", typed)
		case []byte:
			key = fmt.Sprintf("h'%x'", typed)
		default:
			key = fmt.Sprintf("<%T:%v>", k, k)
		}
		switch typed := v.(type) {
		case int64:
			rendered[key] = fmt.Sprintf("%d", typed)
		case []byte:
			rendered[key] = fmt.Sprintf("h'%x'", typed)
		default:
			rendered[key] = fmt.Sprintf("%v", v)
		}
		keys = append(keys, key)
	}
	sort.Strings(keys)
	parts := make([]string, 0, len(keys))
	for _, key := range keys {
		parts = append(parts, key+":"+rendered[key])
	}
	return "{" + strings.Join(parts, ",") + "}"
}

// recomputeTbs rebuilds the Sig_structure go-cose would verify, using the same
// encoder options the library uses, so a verification failure can be attributed.
func recomputeTbs(protected []byte, payload []byte) (string, string) {
	encOpts := cbor.EncOptions{
		Sort:        cbor.SortCoreDeterministic,
		IndefLength: cbor.IndefLengthForbidden,
	}
	encMode, err := encOpts.EncMode()
	if err != nil {
		return "", err.Error()
	}
	tbs, err := encMode.Marshal([]any{
		"Signature1",
		cbor.RawMessage(protected),
		[]byte{},
		payload,
	})
	if err != nil {
		return "", err.Error()
	}
	return hex.EncodeToString(tbs), ""
}

func handle(req request) response {
	out := response{FixtureID: req.FixtureID, PublicKeyHex: req.PublicKeyHex}

	data, err := hex.DecodeString(req.MessageHex)
	if err != nil {
		out.DecodeError = "hex: " + err.Error()
		return out
	}

	var msg cose.Sign1Message
	if err := msg.UnmarshalCBOR(data); err != nil {
		out.DecodeError = err.Error()
		if strings.Contains(strings.ToLower(err.Error()), "duplicate") {
			out.DuplicateHint = "decode_error_mentions_duplicate"
		}
		return out
	}
	out.DecodeOK = true
	out.ProtectedRawHex = hex.EncodeToString(msg.Headers.RawProtected)
	out.ProtectedRendered = renderMap(msg.Headers.Protected)
	out.ProtectedLen = len(msg.Headers.Protected)
	out.UnprotectedRend = renderMap(msg.Headers.Unprotected)
	out.UnprotectedLen = len(msg.Headers.Unprotected)
	out.SignatureLen = len(msg.Signature)
	out.PayloadLen = len(msg.Payload)

	if alg, err := msg.Headers.Protected.Algorithm(); err != nil {
		out.AlgProtectedErr = err.Error()
	} else {
		out.AlgProtected = fmt.Sprintf("%d", int64(alg))
	}
	for _, label := range []any{int64(1), "alg"} {
		if value, ok := msg.Headers.Unprotected[label]; ok {
			out.AlgUnprotected = fmt.Sprintf("%v", value)
			break
		}
	}

	if marshal, err := msg.Headers.MarshalProtected(); err != nil {
		out.MarshalProtectErr = err.Error()
	} else {
		out.MarshalProtected = hex.EncodeToString(marshal)
		if !bytes.Equal(marshal, msg.Headers.RawProtected) {
			out.MarshalProtectErr = "marshal_protected differs from RawProtected"
		}
		out.TbsRecomputed, out.TbsRecomputeErr = recomputeTbs(marshal, msg.Payload)
	}

	pubKey, err := hex.DecodeString(req.PublicKeyHex)
	if err != nil || len(pubKey) != ed25519.PublicKeySize {
		out.VerifyError = fmt.Sprintf("bad public key from request: len=%d err=%v", len(pubKey), err)
		return out
	}
	verifier, err := cose.NewVerifier(cose.AlgorithmEdDSA, ed25519.PublicKey(pubKey))
	if err != nil {
		out.VerifyError = "NewVerifier: " + err.Error()
		return out
	}
	if err := msg.Verify(nil, verifier); err != nil {
		out.VerifyError = err.Error()
		return out
	}
	out.VerifyOK = true
	return out
}

func main() {
	scanner := bufio.NewScanner(os.Stdin)
	scanner.Buffer(make([]byte, 0, 1<<20), 1<<20)
	writer := bufio.NewWriter(os.Stdout)
	defer writer.Flush()

	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			continue
		}
		var req request
		if err := json.Unmarshal([]byte(line), &req); err != nil {
			fmt.Fprintln(os.Stderr, "bad request:", err)
			continue
		}
		payload, err := json.Marshal(handle(req))
		if err != nil {
			fmt.Fprintln(os.Stderr, "bad response:", err)
			continue
		}
		writer.Write(payload)
		writer.WriteString("\n")
		writer.Flush()
	}
	if err := scanner.Err(); err != nil {
		fmt.Fprintln(os.Stderr, "stdin:", err)
		os.Exit(1)
	}
}
