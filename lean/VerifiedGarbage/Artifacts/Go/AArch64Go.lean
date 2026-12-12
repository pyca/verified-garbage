module

public import VerifiedGarbage.TCB.AArch64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Spec.EcKey.P521
public import VerifiedGarbage.Spec.Ecdh.P384
public import VerifiedGarbage.Spec.Ecdh.P521
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.Spec.Ecdsa.Verify.P521
import VerifiedGarbage.Artifacts.EcP384.AArch64
import VerifiedGarbage.Artifacts.EcP521.AArch64
import VerifiedGarbage.Artifacts.EcdhP384.AArch64
import VerifiedGarbage.Artifacts.EcdhP521.AArch64
import VerifiedGarbage.Artifacts.EcdsaP384.AArch64
import VerifiedGarbage.Artifacts.EcdsaP521.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.Go.OfAapcs
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # The functions of the Go module on arm64 -/

namespace VG.Artifacts.Go.AArch64Go

public def artifacts : List (Artifact AArch64Go.target) :=
  Artifact.toGoAArch64s
    [Spec.EcKey.P384.publicKeyApi, Spec.EcKey.P521.publicKeyApi,
      Spec.Ecdh.P384.exchangeApi, Spec.Ecdh.P521.exchangeApi,
      Spec.Ecdsa.P384.verifyHashApi, Spec.Ecdsa.P521.verifyHashApi]
    (EcP384.AArch64.artifacts ++ EcP521.AArch64.artifacts ++
      EcdhP384.AArch64.artifacts ++ EcdhP521.AArch64.artifacts ++
      EcdsaP384.AArch64.artifacts ++ EcdsaP521.AArch64.artifacts)

spec_apis artifacts

end VG.Artifacts.Go.AArch64Go
