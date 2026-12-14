module

public import VerifiedGarbage.Impl.Ecdsa.P224.X86_64
public import VerifiedGarbage.Impl.P224.CombTable7
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Joint

/-! The x86-64 P-224 joint multiplication layout, for public verification. -/

@[expose] public section

namespace VG.Impl.P224.X86_64
open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64

/-- The verifier's table of `[m]G`, `m = 1 … 64`, which its generator digits of
width seven index: the first table of the 7-bit comb (`Impl/P224/CombTable7.lean`),
in the static `VG_P224_GTAB`. -/
def p224GTab : CombData :=
  { w := 7, tbl := [Impl.P224.p224Comb7T0], start := Impl.P224.p224Comb7T0.getD 63 (0, 0),
    tsym := "VG_P224_GTAB" }

/-- P-224 for verification: `p224` with `pubVerify` (`n < p ≤ 2n`), whose
final check compares `x mod n` with `r` in projective coordinates, and with
the table of its generator digits (`gtab`) in place of the signed comb's,
which only signing and key generation run; the products of the final check
calls of `vg_p224_mul_p` (`verifyColdFn`). Signing and ECDH, which never
read `pubVerify`, keep `p224`. -/
def p224v : Cfg :=
  { p224 with
    pubVerify := true, gtab := some p224GTab, gtop := none, hmb := 0, hfix := [],
    verifyColdFn := some "vg_p224_mul_p" }

/-- The joint loop's working space, P-256's on four words: the cached `Z²`,
`Z³` of the eight entries at `4000`, the selected pair at `5408`, and the
generator's digits at `6000`. Its additions and doublings are calls of
`vg_p224_jac_add_cached`, `vg_p224_jac_add_affine` and `vg_p224_jac_double`
(`Proof/Weierstrass/PointOpsContract.lean`), and the table's `E`'s `Z²` and `Z³`
calls of `vg_p224_mul_p` (`coldFn`). -/
def publicJoint : Joint.Cfg :=
  ⟨p224v.winCfg Impl.Ecdh.X86_64.PX Impl.Ecdh.X86_64.PY Impl.Ecdh.X86_64.BP,
    6000,"VG_P224_GTAB",4000,5408,some Impl.Weierstrass.PointOps.p224,false,false,false,7,
    Impl.Weierstrass.dblJMul,false,false,0,false,some "vg_p224_mul_p"⟩

/-- `publicJoint` for the proofs: the additions' calls run the end of the
addition inline (`Joint.Cfg.flat`), the code of `publicJoint` with its calls
inlined at every depth. -/
def publicJointF : Joint.Cfg := { publicJoint with flat := true }

/-- The joint loop's doubler: a call of `vg_p224_jac_double`. -/
def jointDouble (K : Impl.Weierstrass.WinCfg) (flat : Bool := false) : Prog isa :=
  PointOps.doubleCall Impl.Weierstrass.PointOps.p224 K Impl.Weierstrass.dblJMul flat

end VG.Impl.P224.X86_64
