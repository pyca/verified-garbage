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
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Spec.MlKem.Matrix
import VerifiedGarbage.Artifacts.EcP384.AArch64
import VerifiedGarbage.Artifacts.EcP521.AArch64
import VerifiedGarbage.Artifacts.EcdhP384.AArch64
import VerifiedGarbage.Artifacts.EcdhP521.AArch64
import VerifiedGarbage.Artifacts.EcdsaP384.AArch64
import VerifiedGarbage.Artifacts.EcdsaP521.AArch64
import VerifiedGarbage.Artifacts.MlKem.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.Go.OfAapcs
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # The functions of the Go module on arm64 -/

namespace VG.Artifacts.Go.AArch64Go

public def artifacts : List (Artifact AArch64Go.target) :=
  Artifact.toGoAArch64s
    [Spec.EcKey.P384.publicKeyApi, Spec.EcKey.P521.publicKeyApi,
      Spec.Ecdh.P384.exchangeApi, Spec.Ecdh.P521.exchangeApi,
      Spec.Ecdsa.P384.verifyHashApi, Spec.Ecdsa.P521.verifyHashApi,
      Spec.MlKem.checkEkApi, Spec.MlKem.encapsApi, Spec.MlKem.encapsHApi,
      Spec.MlKem.keyGenMatrixApi, Spec.MlKem.decapsMatrixApi,
      Spec.MlKem1024.checkEkApi, Spec.MlKem1024.encapsApi, Spec.MlKem1024.encapsHApi,
      Spec.MlKem1024.keyGenMatrixApi, Spec.MlKem1024.decapsMatrixApi]
    (EcP384.AArch64.artifacts ++ EcP521.AArch64.artifacts ++
      EcdhP384.AArch64.artifacts ++ EcdhP521.AArch64.artifacts ++
      EcdsaP384.AArch64.artifacts ++ EcdsaP521.AArch64.artifacts ++ MlKem.AArch64.artifacts)

spec_apis artifacts

end VG.Artifacts.Go.AArch64Go
