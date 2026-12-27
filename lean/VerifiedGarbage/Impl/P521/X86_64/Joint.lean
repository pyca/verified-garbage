module

public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64
public import VerifiedGarbage.Impl.P521.GTable9
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Joint

/-! The x86-64 P-521 joint multiplication layout, for public verification. -/

@[expose] public section

namespace VG.Impl.P521.X86_64
open VG VG.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

/-- The verifier's table of `[m]G` for the odd `m` below 256 (`oddRows`: the odd
multiples of the table of `[m]G`, `m = 1 … 256`), which its generator digits of width nine
index, in the static `VG_P521_GTAB`. -/
def p521GTab : CombData :=
  { w := 9, tbl := oddRows Impl.P521.p521G9, start := Impl.P521.p521G9Start, tsym := "VG_P521_GTAB" }

/-- P-521 for verification: `p521` with the table of its generator digits
(`gtab`) in place of the comb, which only signing and key generation run, and
with the parts of the verification that do not compute the points calls of
functions its AVX2 variant shares (`verifyShared`). `p521` already has
`pubVerify`. -/
def p521v : Cfg := { p521 with comb := none, gtab := some p521GTab, verifyShared := true }

/-- `p521v` multiplying with BMI2 and ADX, with the parts of the verification that do not
compute the points calls of functions its vector variants share (`verifyShared`). -/
def p521vx : Cfg := { p521x with comb := none, gtab := some p521GTab }

/-- The joint loop's working space, where the window method works but the
joint method does not: the cached `Z²`, `Z³` of the eight entries at `4096`
(past the products' temporary area, `Mont.fnTmp`), the selected pair at
`5968`, between the window method's bits of `k` and its table of odd
multiples, and the generator's digits of width nine (`gw`), in sixteen bits
each, past the first 8 KiB at `8192`, from the table `p521GTab`. The cache is
built in a loop (`Naf.cacheTable`): each of its eight steps is two calls of
`vg_p521_mul_mod_p`, and unrolled it made `vg_p521_joint` 2 KB longer. -/
def publicJoint : Joint.Cfg :=
  { K := p521v.winCfg Impl.Ecdh.X86_64.PX Impl.Ecdh.X86_64.PY Impl.Ecdh.X86_64.BP,
    gBits := 8192, tsym := "VG_P521_GTAB", cache := 4096, selected := 5968,
    gw := 9, skip := 55 }

def publicJointAdx : Joint.Cfg :=
  {publicJoint with K := p521vx.winCfg Impl.Ecdh.X86_64.PX Impl.Ecdh.X86_64.PY Impl.Ecdh.X86_64.BP}

end VG.Impl.P521.X86_64
