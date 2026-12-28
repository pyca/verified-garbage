//go:build (amd64 || arm64) && !purego

package tests

import (
	"bufio"
	"bytes"
	"crypto/sha512"
	"encoding/hex"
	"encoding/json"
	"hash"
	"os"
	"path/filepath"
	"runtime"
	"runtime/pprof"
	"strings"
	"sync"
	"testing"

	"github.com/pyca/verified-garbage/go/internal/deps"
	"github.com/pyca/verified-garbage/go/internal/generated/nistec"
)

// The tests run each NIST curve function's dispatcher, and so, choosing each
// (allImplementations), every implementation this CPU has, on
// published vectors: SP 800-56A's ECC CDH primitive test
// (vectors/nist-cavp/ecc-cdh/) and Wycheproof's, from the checkout that
// WYCHEPROOF_ROOT names, as the Rust tests do.

// root is the repository's root, from this package's directory.
const root = "../.."

type (
	publicKeyFn = func(out, d []byte) uint32
	ecdhFn      = func(out, d, peer []byte) uint32
	verifyFn    = func(public, digest, sig []byte) uint32
)

// curve is one curve's functions, each its dispatcher over slices of its
// lengths: the tests run each implementation through it, as the tests choose
// (allImplementations).
type curve struct {
	name      string
	size      int
	publicKey publicKeyFn
	ecdh      ecdhFn
	verify    verifyFn
}

func p384() curve {
	return curve{
		name: "P-384", size: 48,
		publicKey: p384PublicKey(nistec.ECP384PublicKeyAuto),
		ecdh:      p384ECDH(nistec.ECDHP384Auto),
		verify:    p384Verify(nistec.ECDSAP384VerifyAuto),
	}
}

func p521() curve {
	return curve{
		name: "P-521", size: 66,
		publicKey: p521PublicKey(nistec.ECP521PublicKeyAuto),
		ecdh:      p521ECDH(nistec.ECDHP521Auto),
		verify:    p521Verify(nistec.ECDSAP521VerifyAuto),
	}
}

// The curves' functions, whose working space, S, has its own length on each
// architecture.

func p384PublicKey[S any](f func(*[97]byte, *[48]byte, *S) uint32) publicKeyFn {
	return func(out, d []byte) uint32 {
		var s S
		return f((*[97]byte)(out), (*[48]byte)(d), &s)
	}
}

func p384ECDH[S any](f func(*[48]byte, *[48]byte, *[97]byte, *S) uint32) ecdhFn {
	return func(out, d, peer []byte) uint32 {
		var s S
		return f((*[48]byte)(out), (*[48]byte)(d), (*[97]byte)(peer), &s)
	}
}

func p384Verify[S any](f func(*[97]byte, []byte, *[96]byte, *S) uint32) verifyFn {
	return func(public, digest, sig []byte) uint32 {
		var s S
		return f((*[97]byte)(public), digest, (*[96]byte)(sig), &s)
	}
}

func p521PublicKey[S any](f func(*[133]byte, *[66]byte, *S) uint32) publicKeyFn {
	return func(out, d []byte) uint32 {
		var s S
		return f((*[133]byte)(out), (*[66]byte)(d), &s)
	}
}

func p521ECDH[S any](f func(*[66]byte, *[66]byte, *[133]byte, *S) uint32) ecdhFn {
	return func(out, d, peer []byte) uint32 {
		var s S
		return f((*[66]byte)(out), (*[66]byte)(d), (*[133]byte)(peer), &s)
	}
}

func p521Verify[S any](f func(*[133]byte, []byte, *[132]byte, *S) uint32) verifyFn {
	return func(public, digest, sig []byte) uint32 {
		var s S
		return f((*[133]byte)(public), digest, (*[132]byte)(sig), &s)
	}
}

func curves() []curve { return []curve{p384(), p521()} }

func unhex(t testing.TB, s string) []byte {
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

// cdhVector is one vector of the ECC CDH primitive test: the private key d
// has the public key q, and its shared secret with peer is z.
type cdhVector struct{ peer, d, q, z []byte }

// cdhVectors reads the vectors of the curve named `name`, of `size`-byte
// integers, which the file writes with up to two more leading zero bytes.
func cdhVectors(t testing.TB, name string, size int) []cdhVector {
	f, err := os.Open(filepath.Join(root, "vectors/nist-cavp/ecc-cdh/KAS_ECC_CDH_PrimitiveTest.txt"))
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	int_ := func(s string) []byte {
		b := unhex(t, s)
		for _, z := range b[:len(b)-size] {
			if z != 0 {
				t.Fatalf("%s: %s is longer than %d bytes", name, s, size)
			}
		}
		return b[len(b)-size:]
	}
	var vs []cdhVector
	var fields []string
	in := false
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if strings.HasPrefix(line, "[") {
			in = line == "["+name+"]"
			continue
		}
		k, v, ok := strings.Cut(line, " = ")
		if !in || !ok {
			continue
		}
		fields = append(fields, k, v)
		if k != "ZIUT" {
			continue
		}
		want := []string{"COUNT", "QCAVSx", "QCAVSy", "dIUT", "QIUTx", "QIUTy", "ZIUT"}
		if len(fields) != 2*len(want) {
			t.Fatalf("%s: a vector of %d fields", name, len(fields)/2)
		}
		for i, w := range want {
			if fields[2*i] != w {
				t.Fatalf("%s: field %s, not %s", name, fields[2*i], w)
			}
		}
		point := func(x, y string) []byte { return append(append([]byte{4}, int_(x)...), int_(y)...) }
		vs = append(vs, cdhVector{point(fields[3], fields[5]), int_(fields[7]), point(fields[9], fields[11]), int_(fields[13])})
		fields = nil
	}
	if err := sc.Err(); err != nil {
		t.Fatal(err)
	}
	if len(vs) != 25 {
		t.Fatalf("%s: %d vectors, not 25", name, len(vs))
	}
	return vs
}

// implementations is the implementations the generated package pkg
// registers.
func implementations(pkg string) []deps.Implementation {
	var is []deps.Implementation
	for _, i := range deps.Implementations {
		if i.Package == pkg {
			is = append(is, i)
		}
	}
	return is
}

// forEachImplementation calls run once for each implementation the generated
// package pkg registers (IFMA, AVX2, …), with every dispatcher of pkg running
// its implementation of that name, or its base if it has none, and chosen
// whether the CPU can run it; and then once, as "Base", with every dispatcher
// of pkg running its base: as Go's cryptotest.TestAllImplementations does. It
// leaves each dispatcher running its best implementation again.
func forEachImplementation(pkg string, run func(name string, chosen bool)) {
	is := implementations(pkg)
	defer func() {
		for _, i := range is {
			*i.Toggle = i.Available
		}
	}()
	for _, chosen := range is {
		if chosen.Available {
			for _, i := range is {
				*i.Toggle = i.Name == chosen.Name
			}
		}
		run(chosen.Name, chosen.Available)
	}
	for _, i := range is {
		*i.Toggle = false
	}
	run("Base", true)
}

// allImplementations runs f as a subtest for each implementation of the
// generated package pkg (forEachImplementation), skipping one this CPU cannot
// run.
func allImplementations(t *testing.T, pkg string, f func(*testing.T)) {
	forEachImplementation(pkg, func(name string, chosen bool) {
		t.Run(name, func(t *testing.T) {
			if !chosen {
				t.Skip("implementation not supported")
			}
			f(t)
		})
	})
}

// TestCDH checks every implementation on the CDH vectors: each private key's
// public key, and its shared secret with the peer's (and its own) public key.
func TestCDH(t *testing.T) { allImplementations(t, "nistec", testCDH) }

func testCDH(t *testing.T) {
	for _, c := range curves() {
		for _, v := range cdhVectors(t, c.name, c.size) {
			out := make([]byte, 1+2*c.size)
			if r := c.publicKey(out, v.d); r != 1 || !bytes.Equal(out, v.q) {
				t.Errorf("%s public key: %d %x, want %x", c.name, r, out, v.q)
			}
			out = make([]byte, c.size)
			if r := c.ecdh(out, v.d, v.peer); r != 1 || !bytes.Equal(out, v.z) {
				t.Errorf("%s ecdh: %d %x, want %x", c.name, r, out, v.z)
			}
			if r := c.ecdh(out, v.d, v.q); r != 1 {
				t.Errorf("%s ecdh with its own key: %d", c.name, r)
			}
		}
	}
}

// TestInvalidScalar checks that every implementation refuses a private key of
// 0 or of every bit set (above the group's order), and leaves its output 0.
func TestInvalidScalar(t *testing.T) { allImplementations(t, "nistec", testInvalidScalar) }

func testInvalidScalar(t *testing.T) {
	for _, c := range curves() {
		v := cdhVectors(t, c.name, c.size)[0]
		for _, fill := range []byte{0, 0xff} {
			d := bytes.Repeat([]byte{fill}, c.size)
			out := bytes.Repeat([]byte{0xaa}, 1+2*c.size)
			if r := c.publicKey(out, d); r != 0 {
				t.Errorf("%s public key of %x…: %d", c.name, fill, r)
			}
			out = bytes.Repeat([]byte{0xaa}, c.size)
			if r := c.ecdh(out, d, v.peer); r != 0 || !bytes.Equal(out, make([]byte, c.size)) {
				t.Errorf("%s ecdh of %x…: %d %x", c.name, fill, r, out)
			}
		}
	}
}

// wycheproof reads the Wycheproof file `name` into `v`, or skips the test if
// WYCHEPROOF_ROOT is not set (as the Rust tests do).
func wycheproof(t *testing.T, name string, v any) {
	dir := os.Getenv("WYCHEPROOF_ROOT")
	if dir == "" {
		t.Skip("set WYCHEPROOF_ROOT to a checkout of https://github.com/C2SP/wycheproof")
	}
	if !filepath.IsAbs(dir) {
		dir = filepath.Join(root, dir)
	}
	b, err := os.ReadFile(filepath.Join(dir, "testvectors_v1", name))
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, v); err != nil {
		t.Fatal(err)
	}
}

type hexBytes []byte

func (h *hexBytes) UnmarshalJSON(b []byte) error {
	var s string
	if err := json.Unmarshal(b, &s); err != nil {
		return err
	}
	d, err := hex.DecodeString(s)
	*h = d
	return err
}

// TestWycheproofECDH checks every ECDH implementation on Wycheproof's points
// as SEC 1 octet strings: a valid vector gives its shared secret; an invalid
// or acceptable one (a compressed point, which cannot be passed) is refused,
// its output left 0, or cannot be passed.
func TestWycheproofECDH(t *testing.T) { allImplementations(t, "nistec", testWycheproofECDH) }

func testWycheproofECDH(t *testing.T) {
	for _, c := range curves() {
		var file struct {
			TestGroups []struct {
				Curve string
				Tests []struct {
					TcID                    int
					Public, Private, Shared hexBytes
					Result                  string
				}
			}
		}
		name := map[string]string{"P-384": "secp384r1", "P-521": "secp521r1"}[c.name]
		wycheproof(t, "ecdh_"+name+"_ecpoint_test.json", &file)
		valid, refused := 0, 0
		for _, g := range file.TestGroups {
			if g.Curve != name {
				t.Fatalf("%s: curve %s", c.name, g.Curve)
			}
			for _, tc := range g.Tests {
				priv := bytes.TrimPrefix(tc.Private, []byte{0})
				if len(priv) > c.size {
					t.Fatalf("%s tcId %d: a private key of %d bytes", c.name, tc.TcID, len(priv))
				}
				d := append(make([]byte, c.size-len(priv)), priv...)
				if len(tc.Public) != 1+2*c.size {
					if tc.Result == "valid" {
						t.Errorf("%s tcId %d: a valid point of %d bytes", c.name, tc.TcID, len(tc.Public))
					}
					continue
				}
				out := bytes.Repeat([]byte{0xaa}, c.size)
				r := c.ecdh(out, d, tc.Public)
				switch {
				case tc.Result == "valid" && (r != 1 || !bytes.Equal(out, tc.Shared)):
					t.Errorf("%s ecdh tcId %d: %d %x, want %x", c.name, tc.TcID, r, out, tc.Shared)
				case tc.Result != "valid" && (r != 0 || !bytes.Equal(out, make([]byte, c.size))):
					t.Errorf("%s ecdh tcId %d: %d %x, want refused", c.name, tc.TcID, r, out)
				}
				if tc.Result == "valid" {
					valid++
				} else {
					refused++
				}
			}
		}
		if valid == 0 || refused == 0 {
			t.Errorf("%s: %d valid and %d refused vectors", c.name, valid, refused)
		}
	}
}

// TestWycheproofECDSA checks every verification implementation on
// Wycheproof's signatures as r ‖ s, of the message's hash: a valid vector
// verifies; an invalid or acceptable one is refused, or, if its signature is
// not of the curve's length, cannot be passed.
func TestWycheproofECDSA(t *testing.T) { allImplementations(t, "nistec", testWycheproofECDSA) }

func testWycheproofECDSA(t *testing.T) {
	for _, tf := range []struct {
		curve curve
		file  string
		sha   string
		hash  func() hash.Hash
	}{
		{p384(), "ecdsa_secp384r1_sha384_p1363_test.json", "SHA-384", sha512.New384},
		{p384(), "ecdsa_secp384r1_sha512_p1363_test.json", "SHA-512", sha512.New},
		{p521(), "ecdsa_secp521r1_sha512_p1363_test.json", "SHA-512", sha512.New},
	} {
		c := tf.curve
		var file struct {
			TestGroups []struct {
				PublicKey struct {
					Curve        string
					Uncompressed hexBytes
				}
				Sha   string
				Tests []struct {
					TcID     int
					Msg, Sig hexBytes
					Result   string
				}
			}
		}
		wycheproof(t, tf.file, &file)
		valid, refused := 0, 0
		for _, g := range file.TestGroups {
			if g.Sha != tf.sha || len(g.PublicKey.Uncompressed) != 1+2*c.size {
				t.Fatalf("%s: %s, a key of %d bytes", tf.file, g.Sha, len(g.PublicKey.Uncompressed))
			}
			for _, tc := range g.Tests {
				if len(tc.Sig) != 2*c.size {
					if tc.Result != "invalid" {
						t.Errorf("%s tcId %d: a %s signature of %d bytes", tf.file, tc.TcID, tc.Result, len(tc.Sig))
					}
					continue
				}
				h := tf.hash()
				h.Write(tc.Msg)
				digest := h.Sum(nil)
				want := uint32(0)
				if tc.Result == "valid" {
					want = 1
				}
				if r := c.verify(g.PublicKey.Uncompressed, digest, tc.Sig); r != want {
					t.Errorf("%s verify tcId %d (%s): %d", tf.file, tc.TcID, tc.Result, r)
				}
				if tc.Result == "valid" {
					valid++
				} else {
					refused++
				}
			}
		}
		if valid == 0 || refused == 0 {
			t.Errorf("%s: %d valid and %d refused vectors", tf.file, valid, refused)
		}
	}
}

// The tests below check what Go's ABI asks of the code beyond its results:
// that the garbage collector and the scheduler may run around it, and that
// it runs at any depth of a goroutine's stack.

// run is one function on a CDH vector, with its
// scratch buffer on the goroutine's stack, or why it failed.
type run struct {
	name string
	f    func() string
}

func nistecRuns(t testing.TB) []run {
	var rs []run
	for _, c := range curves() {
		v := cdhVectors(t, c.name, c.size)[0]
		rs = append(rs, run{c.name + " public key", func() string {
			out := make([]byte, 1+2*c.size)
			if r := c.publicKey(out, v.d); r != 1 || !bytes.Equal(out, v.q) {
				return "wrong public key"
			}
			return ""
		}}, run{c.name + " ecdh", func() string {
			out := make([]byte, c.size)
			if r := c.ecdh(out, v.d, v.peer); r != 1 || !bytes.Equal(out, v.z) {
				return "wrong shared secret"
			}
			return ""
		}})
	}
	return rs
}

// TestCPUProfile runs every implementation under the CPU profiler, while
// another goroutine collects garbage: so that SIGPROF, and the SIGURG with
// which the garbage collector preempts goroutines, arrive while the verified
// code runs. Their handler reads the current goroutine from a register (R28
// on arm64, which the code never names) and unwinds the stack; a profile
// written, and every result right, is the test.
func TestCPUProfile(t *testing.T) {
	allImplementations(t, "nistec", func(t *testing.T) { testCPUProfile(t, nistecRuns) })
}

func testCPUProfile(t *testing.T, runs func(testing.TB) []run) {
	n := 300
	if testing.Short() {
		n = 10
	}
	var buf bytes.Buffer
	if err := pprof.StartCPUProfile(&buf); err != nil {
		t.Skip("the CPU profiler is in use:", err)
	}
	stop := make(chan struct{})
	done := make(chan struct{})
	go func() {
		defer close(done)
		for {
			select {
			case <-stop:
				return
			default:
				runtime.GC()
			}
		}
	}()
	for _, r := range runs(t) {
		for i := 0; i < n; i++ {
			if e := r.f(); e != "" {
				t.Errorf("%s: %s", r.name, e)
				break
			}
		}
	}
	close(stop)
	<-done
	pprof.StopCPUProfile()
	if buf.Len() == 0 {
		t.Error("the CPU profiler wrote no profile")
	}
}

// TestConcurrentGC runs every implementation on many goroutines while others
// collect garbage, preempt and grow stacks, and checks each result.
func TestConcurrentGC(t *testing.T) {
	allImplementations(t, "nistec", func(t *testing.T) { testConcurrentGC(t, nistecRuns) })
}

func testConcurrentGC(t *testing.T, runs func(testing.TB) []run) {
	n := 50
	if testing.Short() {
		n = 5
	}
	rs := runs(t)
	stop := make(chan struct{})
	var bg sync.WaitGroup
	bg.Add(2)
	go func() {
		defer bg.Done()
		for {
			select {
			case <-stop:
				return
			default:
				runtime.GC()
			}
		}
	}()
	go func() {
		defer bg.Done()
		var sink [][]byte
		for {
			select {
			case <-stop:
				return
			default:
				sink = append(sink, make([]byte, 1<<10))
				if len(sink) > 1<<10 {
					sink = nil
				}
				runtime.Gosched()
			}
		}
	}()
	var wg sync.WaitGroup
	errs := make(chan string, len(rs)*4)
	for _, r := range rs {
		for g := 0; g < 4; g++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				for i := 0; i < n; i++ {
					if e := r.f(); e != "" {
						errs <- r.name + ": " + e
						return
					}
				}
			}()
		}
	}
	wg.Wait()
	close(stop)
	bg.Wait()
	close(errs)
	for e := range errs {
		t.Error(e)
	}
}

// atDepth runs r depth calls deep, each frame holding pad bytes, so that it
// starts at every offset from the end of the goroutine's stack and the stack
// grows (and moves) between calls.
//
//go:noinline
func atDepth(r run, depth int, pad byte) string {
	var frame [64]byte
	frame[pad%64] = pad
	if depth > 0 {
		if e := atDepth(r, depth-1, pad+1); e != "" {
			return e
		}
	} else if e := r.f(); e != "" {
		return e
	}
	if frame[pad%64] != pad {
		return "a caller's frame changed"
	}
	return ""
}

// TestStackDepth runs every implementation at many depths of a new
// goroutine's stack, each on its own goroutine so that its stack starts small.
func TestStackDepth(t *testing.T) {
	allImplementations(t, "nistec", func(t *testing.T) { testStackDepth(t, nistecRuns) })
}

func testStackDepth(t *testing.T, runs func(testing.TB) []run) {
	maxDepth := 300
	if testing.Short() {
		maxDepth = 40
	}
	for _, r := range runs(t) {
		for depth := 0; depth <= maxDepth; depth += 1 + depth/16 {
			done := make(chan string)
			go func() { done <- atDepth(r, depth, byte(depth)) }()
			if e := <-done; e != "" {
				t.Fatalf("%s at depth %d: %s", r.name, depth, e)
			}
		}
	}
}
