// Command go_client is the Go crypto/tls receiver driver for the TLS
// close-path matrix. It records the exact error identity returned by
// crypto/tls so that io.EOF (clean close) and io.ErrUnexpectedEOF
// (record-truncated close) can be told apart, or shown not to be.
package main

import (
	"crypto/tls"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"net"
	"os"
	"reflect"
	"runtime"
	"syscall"
	"time"
)

type chunk struct {
	N   int    `json:"n"`
	Hex string `json:"hex,omitempty"`
}

type errInfo struct {
	Type       string `json:"type"`
	Str        string `json:"str"`
	IsEOF      bool   `json:"is_io_eof"`
	IsUnexpEOF bool   `json:"is_unexpected_eof"`
	IsReset    bool   `json:"is_econnreset"`
}

type probeInfo struct {
	OK   bool   `json:"ok"`
	Sent int    `json:"sent,omitempty"`
	Err  string `json:"err,omitempty"`
	Type string `json:"type,omitempty"`
}

type result struct {
	Client       string     `json:"client"`
	GoVersion    string     `json:"go_version"`
	Handshake    string     `json:"handshake"`
	Negotiated   any        `json:"negotiated,omitempty"`
	Bytes        int        `json:"bytes_delivered"`
	Chunks       []chunk    `json:"chunks"`
	APIResult    string     `json:"api_result"`
	Error        *errInfo   `json:"error,omitempty"`
	PostEOFProbe *probeInfo `json:"post_eof_probe,omitempty"`
	ElapsedMs    int64      `json:"elapsed_ms"`
}

func classify(err error) (string, *errInfo) {
	if err == nil {
		return "", nil
	}
	info := &errInfo{
		Type:       reflect.TypeOf(err).String(),
		Str:        err.Error(),
		IsEOF:      errors.Is(err, io.EOF),
		IsUnexpEOF: errors.Is(err, io.ErrUnexpectedEOF),
		IsReset:    errors.Is(err, syscall.ECONNRESET) || errors.Is(err, syscall.WSAECONNRESET),
	}
	switch {
	case info.IsReset:
		return "RESET", info
	case errors.Is(err, os.ErrDeadlineExceeded):
		return "TIMEOUT", info
	case info.IsUnexpEOF:
		return "EOF_ERROR", info
	case info.IsEOF:
		return "EOF_CLEAN", info
	default:
		return "OTHER_ERROR", info
	}
}

func main() {
	addr := flag.String("addr", "", "host:port")
	out := flag.String("out", "", "json output path")
	keylog := flag.String("keylog", "", "TLS key log output path")
	timeout := flag.Duration("timeout", 10*time.Second, "dial/read timeout")
	flag.Parse()

	res := result{
		Client:    "go-crypto/tls",
		GoVersion: runtime.Version(),
		Chunks:    []chunk{},
	}
	t0 := time.Now()
	conf := &tls.Config{
		InsecureSkipVerify: true, // self-signed test certificate
		MinVersion:         tls.VersionTLS13,
		MaxVersion:         tls.VersionTLS13,
	}
	if *keylog != "" {
		f, err := os.Create(*keylog)
		if err != nil {
			fmt.Fprintln(os.Stderr, "keylog:", err)
			os.Exit(1)
		}
		defer f.Close()
		conf.KeyLogWriter = f
	}
	dialer := &net.Dialer{Timeout: *timeout}
	raw, err := dialer.Dial("tcp", *addr)
	if err != nil {
		res.Handshake = "failed"
		cls, info := classify(err)
		res.APIResult = "HANDSHAKE_" + cls
		res.Error = info
		res.ElapsedMs = time.Since(t0).Milliseconds()
		write(*out, res)
		return
	}
	conn := tls.Client(raw, conf)
	conn.SetDeadline(time.Now().Add(*timeout))
	if err := conn.Handshake(); err != nil {
		res.Handshake = "failed"
		cls, info := classify(err)
		res.APIResult = "HANDSHAKE_" + cls
		res.Error = info
		res.ElapsedMs = time.Since(t0).Milliseconds()
		raw.Close()
		write(*out, res)
		return
	}
	res.Handshake = "ok"
	st := conn.ConnectionState()
	res.Negotiated = map[string]any{
		"version": tls.VersionName(st.Version),
		"cipher":  tls.CipherSuiteName(st.CipherSuite),
	}
	conn.SetReadDeadline(time.Now().Add(*timeout))

	buf := make([]byte, 65536)
	for {
		n, rerr := conn.Read(buf)
		if n > 0 {
			res.Chunks = append(res.Chunks, chunk{N: n, Hex: fmt.Sprintf("%x", buf[:n])})
			res.Bytes += n
		}
		if rerr != nil {
			cls, info := classify(rerr)
			res.APIResult = cls
			res.Error = info
			break
		}
	}
	// Transport liveness probe: a successful raw write that the server
	// receives proves the peer half-closed (FIN) instead of resetting.
	raw.SetWriteDeadline(time.Now().Add(time.Second))
	if n, werr := raw.Write([]byte("PROBE-AFTER-EOF")); werr != nil {
		res.PostEOFProbe = &probeInfo{OK: false, Err: werr.Error(), Type: reflect.TypeOf(werr).String()}
	} else {
		res.PostEOFProbe = &probeInfo{OK: true, Sent: n}
	}
	time.Sleep(30 * time.Millisecond)
	conn.Close()
	res.ElapsedMs = time.Since(t0).Milliseconds()
	write(*out, res)
}

func write(path string, res result) {
	b, _ := json.MarshalIndent(res, "", " ")
	if path != "" {
		os.WriteFile(path, b, 0o644)
	}
	fmt.Println(string(b))
}
