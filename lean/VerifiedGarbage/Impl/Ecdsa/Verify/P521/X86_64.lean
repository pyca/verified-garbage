module

public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64.Joint
public import VerifiedGarbage.Impl.P521.X86_64.Joint
public import VerifiedGarbage.Impl.P521.X86_64.Shared
public import VerifiedGarbage.Impl.Subst
public import VerifiedGarbage.Impl.Weierstrass.X86_64.JointDouble

/-! # ECDSA verification over P-521 on x86-64: nine-word field elements and scalars

By the public joint method (`Cfg.jointVerify`), with the doubler of any
number of words (`Joint.jacDouble`, its products a call), in a function that
the variants in vectors call too (`pointsP521`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.P521.X86_64 VG.Impl.Weierstrass.X86_64

/-- The doubling `D = 2R`, a call of the function `vg_p521_jac_double_core`:
that of equal points in the additions of the table and of the digits. -/
def dblCoreP521 : Prog isa :=
  .call "vg_p521_jac_double_core" (fprogB publicJoint.K.M (Impl.Weierstrass.dblJMul publicJoint.K.S publicJoint.K.R publicJoint.K.D))

/-- `vg_p521_joint`, `R = [u]G + [v]Q`: the loop's doubling written out (a
call there costs 1-2% of the verification), the additions' doublings of equal
points by `dblCoreP521`, and the end of the digits' two additions a call of
`vg_p521_jac_add_tail`. Written out, the doubling's products were in the
function four times, and the end of the additions twice. The verification
with BMI2 and ADX in vectors calls it too, where its vectors leave `Z` zero. -/
def pointsP521 : Prog isa :=
  .call "vg_p521_joint" (Cfg.jointPoints p521v publicJoint (Joint.jacDouble publicJoint.K)
    (.call "vg_p521_jac_add_tail" (PointOps.tailBody publicJoint.K publicJoint.dbl dblCoreP521)) dblCoreP521)

/-- `vg_ecdsa_p521_verify`: the points a call of `vg_p521_joint` (`pointsP521`). -/
def jointVerifyP521 : Prog isa := Cfg.jointVerifyWith p521v.divs pointsP521

/-- The loop's doubling, whose sums and copies stay written out: calls there
cost about 1% of the verification. -/
def hotP521 (p : Prog isa) : Bool := p = Joint.jacDouble publicJoint.K

/-- `jointVerifyP521`, its repeated code shared. -/
def jointVerifyP521S : Prog isa := jointVerifyP521.shareP521 hotP521

/-- `jointVerifyP521` with its calls inlined at every depth (`Code.inlineAll`):
the code its proofs run, with the products of the check of the point written
out (`flat`). -/
def jointVerifyP521F : Prog isa :=
  Cfg.jointVerifyU p521v (Cfg.jointPoints p521v publicJoint (Joint.jacDouble publicJoint.K)) true

end VG.Impl.Ecdsa.Verify.X86_64
