module

public import VerifiedGarbage.TCB.AArch64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
public import VerifiedGarbage.Spec.EcKey.P384
import VerifiedGarbage.Artifacts.EcP384.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.Go.OfAapcs
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # P-384 public keys (FIPS 186-5 §A.2) for Go on arm64 -/

namespace VG.Artifacts.EcP384.AArch64Go

public def artifacts : List (Artifact AArch64Go.target) :=
  Artifact.toGoAArch64s [Spec.EcKey.P384.publicKeyApi] EcP384.AArch64.artifacts

spec_apis artifacts

end VG.Artifacts.EcP384.AArch64Go
