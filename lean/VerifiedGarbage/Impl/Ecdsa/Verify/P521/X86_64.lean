module

public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64.Joint
public import VerifiedGarbage.Impl.P521.X86_64.Joint
public import VerifiedGarbage.Impl.Weierstrass.X86_64.JointDouble
public import VerifiedGarbage.Impl.Weierstrass.X86_64.LazyP521

/-! # ECDSA verification over P-521 on x86-64: nine-word field elements and scalars

By the public joint method (`Cfg.jointVerify`), with the doubler of any
number of words (`Joint.jacDouble`, its products a call), or, with BMI2 and ADX, of lazy products
(`LazyP521.dblIn`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.P521.X86_64 VG.Impl.Weierstrass.X86_64

/-- The doubling `D = 2R`, a call of the function `vg_p521_jac_double_core`:
that of equal points in the additions of the table and of the digits. -/
def dblCoreP521 : Prog isa :=
  .call "vg_p521_jac_double_core" (fprogB publicJoint.K.M (Impl.Weierstrass.dblJMul publicJoint.K.S publicJoint.K.R publicJoint.K.D))

/-- `vg_ecdsa_p521_verify`: the loop's doubling written out (a call there
costs 1-2% of the verification), the additions' doublings of equal points
by `dblCoreP521`, and the end of the digits' two additions a call of
`vg_p521_jac_add_tail`. Written out, the doubling's products were in the
function four times, and the end of the additions twice. -/
def jointVerifyP521 : Prog isa :=
  Cfg.jointVerify p521v publicJoint
    (Joint.jacDouble publicJoint.K)
    (.call "vg_p521_jac_add_tail" (PointOps.tailBody publicJoint.K publicJoint.dbl dblCoreP521)) dblCoreP521

/-- `jointVerifyP521` with its calls inlined at every depth (`Code.inlineAll`):
the code its proofs run, with the products of the check of the point written
out (`flat`). -/
def jointVerifyP521F : Prog isa :=
  Cfg.jointVerify p521v publicJoint (Joint.jacDouble publicJoint.K) (flat := true)

/-- The doubler with BMI2 and ADX. -/
def jointDoubleP521Adx : Prog isa :=
  LazyP521.prog publicJointAdx.K.M (LazyP521.dblIn publicJointAdx.K.S publicJointAdx.K.R publicJointAdx.K.zero)

/-- The points with BMI2 and ADX: a call of the function that the vector variants share. -/
def pointsP521Adx : Prog isa := .call "vg_p521_joint_adx" (Cfg.jointPoints p521vx publicJointAdx jointDoubleP521Adx)

end VG.Impl.Ecdsa.Verify.X86_64
