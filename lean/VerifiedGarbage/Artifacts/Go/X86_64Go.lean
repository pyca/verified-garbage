module

public import VerifiedGarbage.TCB.X86_64.Go.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Spec.EcKey.P521
public import VerifiedGarbage.Spec.EcKey.Validate
public import VerifiedGarbage.Spec.Ecdh.P384
public import VerifiedGarbage.Spec.Ecdh.P521
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Curves
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.Spec.Ecdsa.Verify.P521
public import VerifiedGarbage.Spec.Mcdt
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Spec.MlKem.Matrix
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.PreparedKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.Deterministic
import VerifiedGarbage.Artifacts.EcP384.X86_64
import VerifiedGarbage.Artifacts.EcP521.X86_64
import VerifiedGarbage.Artifacts.EcdhP384.X86_64
import VerifiedGarbage.Artifacts.EcdhP521.X86_64
import VerifiedGarbage.Artifacts.EcdsaP384.X86_64
import VerifiedGarbage.Artifacts.EcdsaP521.X86_64
import VerifiedGarbage.Artifacts.Mcdt.X86_64
import VerifiedGarbage.Artifacts.MlKem.X86_64
import VerifiedGarbage.Artifacts.MlDsa.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.Go.OfSysV
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # The functions of the Go module on amd64 -/

namespace VG.Artifacts.Go.X86_64Go

public def artifacts : List (Artifact X86_64Go.target) :=
  Artifact.toGoX86_64s
    [Spec.EcKey.P384.publicKeyApi, Spec.EcKey.P521.publicKeyApi,
      Spec.Ecdh.P384.exchangeApi, Spec.Ecdh.P521.exchangeApi,
      Spec.Ecdsa.P384.verifyHashApi, Spec.Ecdsa.P521.verifyHashApi,
      Spec.Mcdt.enterApi,
      Spec.MlKem.checkEkApi, Spec.MlKem.encapsApi, Spec.MlKem.encapsHApi,
      Spec.MlKem.keyGenMatrixApi, Spec.MlKem.decapsMatrixApi,
      Spec.MlKem1024.checkEkApi, Spec.MlKem1024.encapsApi, Spec.MlKem1024.encapsHApi,
      Spec.MlKem1024.keyGenMatrixApi, Spec.MlKem1024.decapsMatrixApi,
      Spec.MlDsa.keyGen44Api, Spec.MlDsa.pkTr44Api, Spec.MlDsa.preparePublicKey44Api,
      Spec.MlDsa.prepareSecretKey44Api, Spec.MlDsa.preparedSign44Api,
      Spec.MlDsa.preparedSignMessage44Api, Spec.MlDsa.preparedVerify44Api,
      Spec.MlDsa.preparedVerifyMessage44Api, Spec.MlDsa.sign44Api, Spec.MlDsa.signMessage44Api,
      Spec.MlDsa.verify44Api, Spec.MlDsa.verifyMessageCached44Api,
      Spec.MlDsa.keyGen65Api, Spec.MlDsa.pkTr65Api, Spec.MlDsa.preparePublicKey65Api,
      Spec.MlDsa.prepareSecretKey65Api, Spec.MlDsa.preparedSign65Api,
      Spec.MlDsa.preparedSignMessage65Api, Spec.MlDsa.preparedVerify65Api,
      Spec.MlDsa.preparedVerifyMessage65Api, Spec.MlDsa.sign65Api, Spec.MlDsa.signMessage65Api,
      Spec.MlDsa.verify65Api, Spec.MlDsa.verifyMessageCached65Api,
      Spec.MlDsa.keyGen87Api, Spec.MlDsa.pkTr87Api, Spec.MlDsa.preparePublicKey87Api,
      Spec.MlDsa.prepareSecretKey87Api, Spec.MlDsa.preparedSign87Api,
      Spec.MlDsa.preparedSignMessage87Api, Spec.MlDsa.preparedVerify87Api,
      Spec.MlDsa.preparedVerifyMessage87Api, Spec.MlDsa.sign87Api, Spec.MlDsa.signMessage87Api,
      Spec.MlDsa.verify87Api, Spec.MlDsa.verifyMessageCached87Api]
    (EcP384.X86_64.artifacts ++ EcP521.X86_64.artifacts ++
      EcdhP384.X86_64.artifacts ++ EcdhP521.X86_64.artifacts ++
      EcdsaP384.X86_64.artifacts ++ EcdsaP521.X86_64.artifacts ++
      Mcdt.X86_64.artifacts ++ MlKem.X86_64.artifacts ++ MlDsa.X86_64.artifacts)

spec_apis artifacts

end VG.Artifacts.Go.X86_64Go
