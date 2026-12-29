module

public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64.Joint
public import VerifiedGarbage.Impl.P224.X86_64.Joint
public import VerifiedGarbage.Impl.Weierstrass.X86_64.JointDouble
public import VerifiedGarbage.Impl.P224.X86_64.Shared

/-! # ECDSA verification over P-224 on x86-64: four-word field elements and scalars

By the public joint method (`Cfg.jointVerify`), with the doubler of any
number of words (`Joint.jacDouble`) as a call of `vg_p224_jac_double`
(`jointDouble`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.P224.X86_64 VG.Impl.Weierstrass.X86_64

/-- `vg_ecdsa_p224_verify`. -/
def jointVerifyP224 : Prog isa := Cfg.jointVerify p224v publicJoint (jointDouble publicJoint.K)

/-- `jointVerifyP224`, the repeated code of the functions that it calls shared: they put back the callee-saved registers,
which the shared functions take their arguments in, and so save what a call from this code would have left there. -/
def jointVerifyP224S : Prog isa := jointVerifyP224.shareP224 []

end VG.Impl.Ecdsa.Verify.X86_64
