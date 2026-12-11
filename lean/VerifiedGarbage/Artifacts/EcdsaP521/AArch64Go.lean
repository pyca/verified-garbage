module

public import VerifiedGarbage.TCB.AArch64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P521
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Artifacts.EcdsaP521.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.Go.OfAapcs
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDSA verification over P-521 (FIPS 186-5) for Go on arm64 -/

namespace VG.Artifacts.EcdsaP521.AArch64Go

public def artifacts : List (Artifact AArch64Go.target) :=
  Artifact.toGoAArch64s [Spec.Ecdsa.P521.verifyHashApi] EcdsaP521.AArch64.artifacts

spec_apis artifacts

end VG.Artifacts.EcdsaP521.AArch64Go
