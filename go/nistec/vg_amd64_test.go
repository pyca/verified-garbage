//go:build !purego

package nistec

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
	"strings"
	"sync"
	"testing"
)

// The tests run every implementation of each function this CPU has, and its
// dispatcher, on published vectors: SP 800-56A's ECC CDH primitive test
// (vectors/nist-cavp/ecc-cdh/) and Wycheproof's, from the checkout that
// WYCHEPROOF_ROOT names, as the Rust tests do.

// root is the repository's root, from this package's directory.
const root = "../.."

type impl[F any] struct {
	name string
	f    F
}

type (
	publicKeyFn = func(out, d []byte) (uint32, bool)
	ecdhFn      = func(out, d, peer []byte) (uint32, bool)
	verifyFn    = func(public, digest, sig []byte) (uint32, bool)
)

// curve is one curve's functions, each as its implementations and then its
// dispatcher, over slices of its lengths.
type curve struct {
	name      string
	size      int
	publicKey []impl[publicKeyFn]
	ecdh      []impl[ecdhFn]
	verify    []impl[verifyFn]
	chosen    []string
	first     []string
}

// impls is each implementation this CPU has and the dispatcher; with -short
// (under Intel SDE, which runs the code many times slower), only the first,
// the one the CPU it presents adds, and the dispatcher, which runs it: the
// others run natively, where VG_CPU_FEATURES chooses each.
func impls[F, G any](names []string, fs []F, wrap func(F) G, auto G) []impl[G] {
	var out []impl[G]
	for i, f := range fs {
		if i > 0 && testing.Short() {
			break
		}
		out = append(out, impl[G]{names[i], wrap(f)})
	}
	return append(out, impl[G]{"auto", auto})
}

func digestPtr(digest []byte) *byte {
	if len(digest) == 0 {
		return nil
	}
	return &digest[0]
}

func p384() curve {
	type pk = func(*[97]byte, *[48]byte, *[1024]uint64) (uint32, bool)
	type dh = func(*[48]byte, *[48]byte, *[97]byte, *[1024]uint64) (uint32, bool)
	type vf = func(*[97]byte, *byte, uint, *[96]byte, *[1024]uint64) (uint32, bool)
	pkNames, pkFs := vg_ec_p384_public_key_impls()
	dhNames, dhFs := vg_ecdh_p384_impls()
	vNames, vFs := vg_ecdsa_p384_verify_impls()
	return curve{
		name: "P-384", size: 48,
		publicKey: impls(pkNames, pkFs, func(f pk) publicKeyFn {
			return func(out, d []byte) (uint32, bool) {
				var s [1024]uint64
				return f((*[97]byte)(out), (*[48]byte)(d), &s)
			}
		}, func(out, d []byte) (uint32, bool) {
			var s [1024]uint64
			return vg_ec_p384_public_key_auto((*[97]byte)(out), (*[48]byte)(d), &s), true
		}),
		ecdh: impls(dhNames, dhFs, func(f dh) ecdhFn {
			return func(out, d, peer []byte) (uint32, bool) {
				var s [1024]uint64
				return f((*[48]byte)(out), (*[48]byte)(d), (*[97]byte)(peer), &s)
			}
		}, func(out, d, peer []byte) (uint32, bool) {
			var s [1024]uint64
			return vg_ecdh_p384_auto((*[48]byte)(out), (*[48]byte)(d), (*[97]byte)(peer), &s), true
		}),
		verify: impls(vNames, vFs, func(f vf) verifyFn {
			return func(public, digest, sig []byte) (uint32, bool) {
				var s [1024]uint64
				return f((*[97]byte)(public), digestPtr(digest), uint(len(digest)), (*[96]byte)(sig), &s)
			}
		}, func(public, digest, sig []byte) (uint32, bool) {
			var s [1024]uint64
			return vg_ecdsa_p384_verify_auto((*[97]byte)(public), digestPtr(digest), uint(len(digest)), (*[96]byte)(sig), &s), true
		}),
		chosen: []string{vg_ec_p384_public_key_chosen(), vg_ecdh_p384_chosen(), vg_ecdsa_p384_verify_chosen()},
		first:  []string{pkNames[0], dhNames[0], vNames[0]},
	}
}

func p521() curve {
	type pk = func(*[133]byte, *[66]byte, *[1024]uint64) (uint32, bool)
	type dh = func(*[66]byte, *[66]byte, *[133]byte, *[2048]uint64) (uint32, bool)
	type vf = func(*[133]byte, *byte, uint, *[132]byte, *[2048]uint64) (uint32, bool)
	pkNames, pkFs := vg_ec_p521_public_key_impls()
	dhNames, dhFs := vg_ecdh_p521_impls()
	vNames, vFs := vg_ecdsa_p521_verify_impls()
	return curve{
		name: "P-521", size: 66,
		publicKey: impls(pkNames, pkFs, func(f pk) publicKeyFn {
			return func(out, d []byte) (uint32, bool) {
				var s [1024]uint64
				return f((*[133]byte)(out), (*[66]byte)(d), &s)
			}
		}, func(out, d []byte) (uint32, bool) {
			var s [1024]uint64
			return vg_ec_p521_public_key_auto((*[133]byte)(out), (*[66]byte)(d), &s), true
		}),
		ecdh: impls(dhNames, dhFs, func(f dh) ecdhFn {
			return func(out, d, peer []byte) (uint32, bool) {
				var s [2048]uint64
				return f((*[66]byte)(out), (*[66]byte)(d), (*[133]byte)(peer), &s)
			}
		}, func(out, d, peer []byte) (uint32, bool) {
			var s [2048]uint64
			return vg_ecdh_p521_auto((*[66]byte)(out), (*[66]byte)(d), (*[133]byte)(peer), &s), true
		}),
		verify: impls(vNames, vFs, func(f vf) verifyFn {
			return func(public, digest, sig []byte) (uint32, bool) {
				var s [2048]uint64
				return f((*[133]byte)(public), digestPtr(digest), uint(len(digest)), (*[132]byte)(sig), &s)
			}
		}, func(public, digest, sig []byte) (uint32, bool) {
			var s [2048]uint64
			return vg_ecdsa_p521_verify_auto((*[133]byte)(public), digestPtr(digest), uint(len(digest)), (*[132]byte)(sig), &s), true
		}),
		chosen: []string{vg_ec_p521_public_key_chosen(), vg_ecdh_p521_chosen(), vg_ecdsa_p521_verify_chosen()},
		first:  []string{pkNames[0], dhNames[0], vNames[0]},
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

// TestChosen checks that each dispatcher runs the first implementation this
// CPU has, and logs it and the implementations the tests run.
func TestChosen(t *testing.T) {
	for _, c := range curves() {
		var run []string
		for _, im := range c.publicKey {
			run = append(run, "public key "+im.name)
		}
		for _, im := range c.ecdh {
			run = append(run, "ecdh "+im.name)
		}
		for _, im := range c.verify {
			run = append(run, "verify "+im.name)
		}
		t.Logf("%s: the tests run %s", c.name, strings.Join(run, ", "))
		for i, n := range c.chosen {
			t.Logf("%s: the dispatcher runs %s", c.name, n)
			if n != c.first[i] {
				t.Errorf("%s: the dispatcher runs %s, not %s", c.name, n, c.first[i])
			}
		}
	}
}

// TestCDH checks every implementation on the CDH vectors: each private key's
// public key, and its shared secret with the peer's (and its own) public key.
func TestCDH(t *testing.T) {
	for _, c := range curves() {
		for _, v := range cdhVectors(t, c.name, c.size) {
			for _, im := range c.publicKey {
				out := make([]byte, 1+2*c.size)
				if r, ok := im.f(out, v.d); !ok || r != 1 || !bytes.Equal(out, v.q) {
					t.Errorf("%s public key %s: %d %v %x, want %x", c.name, im.name, r, ok, out, v.q)
				}
			}
			for _, im := range c.ecdh {
				out := make([]byte, c.size)
				if r, ok := im.f(out, v.d, v.peer); !ok || r != 1 || !bytes.Equal(out, v.z) {
					t.Errorf("%s ecdh %s: %d %v %x, want %x", c.name, im.name, r, ok, out, v.z)
				}
				if r, ok := im.f(out, v.d, v.q); !ok || r != 1 {
					t.Errorf("%s ecdh %s with its own key: %d %v", c.name, im.name, r, ok)
				}
			}
		}
	}
}

// TestInvalidScalar checks that every implementation refuses a private key of
// 0 or of every bit set (above the group's order), and leaves its output 0.
func TestInvalidScalar(t *testing.T) {
	for _, c := range curves() {
		v := cdhVectors(t, c.name, c.size)[0]
		for _, fill := range []byte{0, 0xff} {
			d := bytes.Repeat([]byte{fill}, c.size)
			for _, im := range c.publicKey {
				out := bytes.Repeat([]byte{0xaa}, 1+2*c.size)
				if r, ok := im.f(out, d); !ok || r != 0 {
					t.Errorf("%s public key %s of %x…: %d %v", c.name, im.name, fill, r, ok)
				}
			}
			for _, im := range c.ecdh {
				out := bytes.Repeat([]byte{0xaa}, c.size)
				if r, ok := im.f(out, d, v.peer); !ok || r != 0 || !bytes.Equal(out, make([]byte, c.size)) {
					t.Errorf("%s ecdh %s of %x…: %d %v %x", c.name, im.name, fill, r, ok, out)
				}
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
func TestWycheproofECDH(t *testing.T) {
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
				for _, im := range c.ecdh {
					out := bytes.Repeat([]byte{0xaa}, c.size)
					r, ok := im.f(out, d, tc.Public)
					switch {
					case !ok:
						t.Errorf("%s ecdh %s tcId %d: MXCSR", c.name, im.name, tc.TcID)
					case tc.Result == "valid" && (r != 1 || !bytes.Equal(out, tc.Shared)):
						t.Errorf("%s ecdh %s tcId %d: %d %x, want %x", c.name, im.name, tc.TcID, r, out, tc.Shared)
					case tc.Result != "valid" && (r != 0 || !bytes.Equal(out, make([]byte, c.size))):
						t.Errorf("%s ecdh %s tcId %d: %d %x, want refused", c.name, im.name, tc.TcID, r, out)
					}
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
func TestWycheproofECDSA(t *testing.T) {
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
				for _, im := range c.verify {
					r, ok := im.f(g.PublicKey.Uncompressed, digest, tc.Sig)
					want := uint32(0)
					if tc.Result == "valid" {
						want = 1
					}
					if !ok || r != want {
						t.Errorf("%s verify %s tcId %d (%s): %d %v", tf.file, im.name, tc.TcID, tc.Result, r, ok)
					}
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

// run is one implementation of one function on a CDH vector, with its
// scratch buffer on the goroutine's stack, or why it failed.
type run struct {
	name string
	f    func() string
}

func runs(t testing.TB) []run {
	var rs []run
	for _, c := range curves() {
		v := cdhVectors(t, c.name, c.size)[0]
		for _, im := range c.publicKey {
			rs = append(rs, run{c.name + " public key " + im.name, func() string {
				out := make([]byte, 1+2*c.size)
				if r, ok := im.f(out, v.d); !ok || r != 1 || !bytes.Equal(out, v.q) {
					return "wrong public key"
				}
				return ""
			}})
		}
		for _, im := range c.ecdh {
			rs = append(rs, run{c.name + " ecdh " + im.name, func() string {
				out := make([]byte, c.size)
				if r, ok := im.f(out, v.d, v.peer); !ok || r != 1 || !bytes.Equal(out, v.z) {
					return "wrong shared secret"
				}
				return ""
			}})
		}
	}
	return rs
}

// TestConcurrentGC runs every implementation on many goroutines while others
// collect garbage, preempt and grow stacks, and checks each result.
func TestConcurrentGC(t *testing.T) {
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
