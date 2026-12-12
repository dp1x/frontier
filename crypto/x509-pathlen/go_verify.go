// Command go_verify runs Go's crypto/x509 path validation over a case manifest.
//
// It exists so the Frontier pathLen matrix can include Go without a per-case
// process: one invocation validates every case and prints one JSON object per
// line.  Inputs are DER (PEM is also accepted), so the bytes validated are the
// same bytes the Python adapters use.
//
// Options that would turn this into a different experiment are deliberately
// absent:
//
//   - ExtKeyUsageAny and no DNSName, so the result is the RFC 5280 path check
//     rather than Go's TLS server policy.  Go's server policy also requires a
//     SAN and forbids keyCertSign on a leaf, neither of which is a path-length
//     rule.
//   - CurrentTime is pinned to the manifest's verify time, so validity windows
//     cannot decide a cell.
//
// The trust anchor is added to Roots only.  Go's Verify takes the anchor from
// Roots and never returns it as a path member, so the anchor's own
// pathLenConstraint is only consulted if Go chooses to consult it.
package main

import (
	"crypto/sha256"
	"crypto/x509"
	"encoding/json"
	"encoding/pem"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"
)

type caseSpec struct {
	ID     string   `json:"id"`
	Anchor string   `json:"anchor"`
	Path   []string `json:"path"`
}

type spec struct {
	VerifyTime string     `json:"verify_time"`
	Cases      []caseSpec `json:"cases"`
}

type result struct {
	ID         string   `json:"id"`
	Verdict    string   `json:"verdict"`
	Error      string   `json:"error,omitempty"`
	Reason     string   `json:"reason,omitempty"`
	CertCN     string   `json:"cert_cn,omitempty"`
	CertSHA256 string   `json:"cert_sha256,omitempty"`
	Chain      []string `json:"chain,omitempty"`
}

func load(dir, name string) (*x509.Certificate, error) {
	raw, err := os.ReadFile(filepath.Join(dir, name))
	if err != nil {
		return nil, err
	}
	if block, _ := pem.Decode(raw); block != nil {
		raw = block.Bytes
	}
	return x509.ParseCertificate(raw)
}

func fingerprint(c *x509.Certificate) string {
	sum := sha256.Sum256(c.Raw)
	return fmt.Sprintf("%x", sum)
}

// reason names the Go error class, so the reason-class classifier in Python has
// a structured signal in addition to the message text.
func reason(err error) string {
	switch e := err.(type) {
	case x509.CertificateInvalidError:
		return fmt.Sprintf("CertificateInvalidError(%d)", int(e.Reason))
	case x509.UnknownAuthorityError:
		return "UnknownAuthorityError"
	case x509.HostnameError:
		return "HostnameError"
	case x509.UnhandledCriticalExtension:
		return "UnhandledCriticalExtension"
	case x509.InsecureAlgorithmError:
		return "InsecureAlgorithmError"
	case x509.ConstraintViolationError:
		return "ConstraintViolationError"
	case x509.SystemRootsError:
		return "SystemRootsError"
	default:
		return "other"
	}
}

func main() {
	if len(os.Args) != 3 {
		fmt.Fprintln(os.Stderr, "usage: go_verify <spec.json> <cert-dir>")
		os.Exit(2)
	}
	specPath, certDir := os.Args[1], os.Args[2]

	raw, err := os.ReadFile(specPath)
	if err != nil {
		fmt.Fprintln(os.Stderr, "spec:", err)
		os.Exit(2)
	}
	var s spec
	if err := json.Unmarshal(raw, &s); err != nil {
		fmt.Fprintln(os.Stderr, "spec:", err)
		os.Exit(2)
	}
	at, err := time.Parse(time.RFC3339, s.VerifyTime)
	if err != nil {
		fmt.Fprintln(os.Stderr, "verify_time:", err)
		os.Exit(2)
	}

	enc := json.NewEncoder(os.Stdout)
	for _, c := range s.Cases {
		res := result{ID: c.ID}
		anchor, err := load(certDir, c.Anchor)
		if err != nil {
			res.Verdict, res.Error = "BLOCKED", "anchor load: "+err.Error()
			_ = enc.Encode(res)
			continue
		}
		chain := make([]*x509.Certificate, 0, len(c.Path))
		loadErr := ""
		for _, name := range c.Path {
			cert, err := load(certDir, name)
			if err != nil {
				loadErr = "chain load: " + err.Error()
				break
			}
			chain = append(chain, cert)
		}
		if loadErr != "" || len(chain) == 0 {
			res.Verdict, res.Error = "BLOCKED", loadErr
			_ = enc.Encode(res)
			continue
		}

		roots := x509.NewCertPool()
		roots.AddCert(anchor)
		inter := x509.NewCertPool()
		for _, cert := range chain[:len(chain)-1] {
			inter.AddCert(cert)
		}
		opts := x509.VerifyOptions{
			Roots:         roots,
			Intermediates: inter,
			CurrentTime:   at,
			KeyUsages:     []x509.ExtKeyUsage{x509.ExtKeyUsageAny},
		}
		chains, err := chain[len(chain)-1].Verify(opts)
		if err != nil {
			res.Verdict = "REJECT"
			res.Error = err.Error()
			res.Reason = reason(err)
			if ci, ok := err.(x509.CertificateInvalidError); ok && ci.Cert != nil {
				res.CertCN = ci.Cert.Subject.CommonName
				res.CertSHA256 = fingerprint(ci.Cert)
			}
		} else {
			res.Verdict = "ACCEPT"
			for _, ch := range chains {
				parts := make([]string, 0, len(ch))
				for _, cert := range ch {
					parts = append(parts, cert.Subject.CommonName+"|"+fingerprint(cert))
				}
				res.Chain = append(res.Chain, strings.Join(parts, " -> "))
			}
		}
		_ = enc.Encode(res)
	}
}
