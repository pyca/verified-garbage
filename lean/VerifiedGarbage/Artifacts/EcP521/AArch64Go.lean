module

public import VerifiedGarbage.TCB.AArch64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
public import VerifiedGarbage.Spec.EcKey.P521
import VerifiedGarbage.Artifacts.EcP521.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.Go.OfAapcs
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # P-521 public keys (FIPS 186-5 §A.2) for Go on arm64 -/

namespace VG.Artifacts.EcP521.AArch64Go

public def artifacts : List (Artifact AArch64Go.target) :=
  Artifact.toGoAArch64s [Spec.EcKey.P521.publicKeyApi] EcP521.AArch64.artifacts

spec_apis artifacts

end VG.Artifacts.EcP521.AArch64Go
