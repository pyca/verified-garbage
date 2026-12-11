module

public import VerifiedGarbage.TCB.AArch64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ecdh.P521
import VerifiedGarbage.Artifacts.EcdhP521.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.Go.OfAapcs
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ECDH over P-521 (SP 800-56A) for Go on arm64 -/

namespace VG.Artifacts.EcdhP521.AArch64Go

public def artifacts : List (Artifact AArch64Go.target) :=
  Artifact.toGoAArch64s [Spec.Ecdh.P521.exchangeApi] EcdhP521.AArch64.artifacts

spec_apis artifacts

end VG.Artifacts.EcdhP521.AArch64Go
