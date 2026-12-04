module

public import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64.Ifma
public import VerifiedGarbage.Proof.Weierstrass.X86_64.P521Literals
public import VerifiedGarbage.Proof.P521.X86_64.JointPartsLitAdx
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointLitAdx
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64.Ifma
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointLitAdx
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.P521Literals
meta import VerifiedGarbage.Proof.P521.X86_64.JointPartsLitAdx
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# ECDSA verification over P-521 on x86-64 with AVX512_IFMA: the code as a literal
-/

@[expose] public section

namespace VG

materialize_code Impl.Ecdsa.Verify.X86_64.jointVerifyP521Ifma

end VG
