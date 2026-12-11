module

public import VerifiedGarbage.TCB.AArch64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
import VerifiedGarbage.Artifacts.EcdsaP384.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.Go.OfAapcs
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDSA verification over P-384 (FIPS 186-5) for Go on arm64 -/

namespace VG.Artifacts.EcdsaP384.AArch64Go

public def artifacts : List (Artifact AArch64Go.target) :=
  Artifact.toGoAArch64s [Spec.Ecdsa.P384.verifyHashApi] EcdsaP384.AArch64.artifacts

spec_apis artifacts

end VG.Artifacts.EcdsaP384.AArch64Go
