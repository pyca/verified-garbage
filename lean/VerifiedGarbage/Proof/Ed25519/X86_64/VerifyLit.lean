module

public import VerifiedGarbage.Impl.Ed25519.X86_64.VerifyShared
public import VerifiedGarbage.Impl.Ed25519.X86_64.VerifyIfma
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Ed25519.X86_64.VerifyShared
meta import VerifiedGarbage.Impl.Ed25519.X86_64.VerifyIfma
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-! A checked literal for the complete verification program. -/

@[expose] public section

namespace VG

-- The code before its field operations are calls, whose literals the outlining is then evaluated on.
materialize_code equationLit := (Impl.Ed25519.X86_64.Shared.equation Impl.X25519.X86_64.baseline
  (Impl.Ed25519.X86_64.windows Impl.X25519.X86_64.baseline))
materialize_code equationAdxLit := (Impl.Ed25519.X86_64.Shared.equation Impl.X25519.X86_64.adx
  (Impl.Ed25519.X86_64.windows Impl.X25519.X86_64.adx))
materialize_code equationIfmaLit := (Impl.Ed25519.X86_64.Shared.equation Impl.X25519.X86_64.adx
  Impl.Ed25519.X86_64.Ifma.windows)

materialize_code verifyEquationLit := (Impl.Ed25519.X86_64.verifyEquation Impl.X25519.X86_64.baseline
  (Impl.Ed25519.X86_64.windows Impl.X25519.X86_64.baseline))
materialize_code verifyEquationAdxLit := (Impl.Ed25519.X86_64.verifyEquation Impl.X25519.X86_64.adx
  (Impl.Ed25519.X86_64.windows Impl.X25519.X86_64.adx))
materialize_code verifyEquationIfmaLit := (Impl.Ed25519.X86_64.verifyEquation Impl.X25519.X86_64.adx
  Impl.Ed25519.X86_64.Ifma.windows)

end VG
