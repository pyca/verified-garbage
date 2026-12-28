module

public import VerifiedGarbage.Proof.P384.X86_64.SharedLit
meta import VerifiedGarbage.Proof.P384.X86_64.SharedLit
public import VerifiedGarbage.Proof.P384.X86_64.JointPartsLit
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64.Ifma
public import VerifiedGarbage.Proof.Weierstrass.X86_64.P384Literals
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.MulBaseIfmaLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.P384.X86_64.JointPartsLit
meta import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64.Ifma
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.P384Literals
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.MulBaseIfmaLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# ECDSA verification over P-384 on x86-64 with AVX512_IFMA and AVX2: the code as literals
-/

@[expose] public section

namespace VG

materialize_code Impl.Ecdsa.Verify.X86_64.jointVerifyP384Ifma
materialize_code Impl.Ecdsa.Verify.X86_64.jointVerifyP384IfmaS
materialize_code Impl.Ecdsa.Verify.X86_64.jointVerifyP384Zmm
materialize_code Impl.Ecdsa.Verify.X86_64.jointVerifyP384ZmmS
materialize_code Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2NoAdx
materialize_code Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2NoAdxS

end VG
