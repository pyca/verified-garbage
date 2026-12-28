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
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.Deterministic
import VerifiedGarbage.Proof.EcKey.AArch64.P384.Verified
import VerifiedGarbage.Proof.EcKey.AArch64.P521.Verified
import VerifiedGarbage.Proof.Ecdh.AArch64.P384.Verified
import VerifiedGarbage.Proof.Ecdh.AArch64.P521.Verified
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.AArch64.P384
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.AArch64.P521
import VerifiedGarbage.Proof.P384.AArch64.Law
import VerifiedGarbage.Proof.P521.AArch64.Law
import VerifiedGarbage.Proof.P384.GTable9
import VerifiedGarbage.Proof.P521.GTable9
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Artifacts.MlKem.AArch64
import VerifiedGarbage.Artifacts.MlDsa.AArch64
import VerifiedGarbage.Proof.Framework.AArch64.Go.OfAapcs
import VerifiedGarbage.Proof.Framework.SpecApis
import VerifiedGarbage.Proof.EcKey.AArch64.P384.Lit
import VerifiedGarbage.Proof.EcKey.AArch64.P521.Lit
import VerifiedGarbage.Proof.Ecdh.AArch64.P384.Lit
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P384.Lit
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.Lit

/-! # The functions of the Go module on arm64 -/

namespace VG.Artifacts.Go.AArch64Go

/-- The NIST curves' functions, in stack frames of Go's. -/
def nistec : List (Artifact AArch64.target) := [
  (Spec.EcKey.P384.publicKeyApi Spec.EcKey.P384.compactScratchWords).artifact AArch64.target {
    code := Impl.EcKey.AArch64.Fn.publicKeyP384.go
    verified := Proof.EcKey.AArch64.P384.pk_scrubbed.go Proof.P384.AArch64.hasLaw.law Proof.P384.AArch64.hasLaw.prime Proof.P384.AArch64.hasLaw.inv },
  (Spec.EcKey.P521.publicKeyApi Spec.EcKey.P521.compactScratchWords).artifact AArch64.target {
    code := Impl.EcKey.AArch64.Fn.publicKeyP521.go
    verified := Proof.EcKey.AArch64.P521.pk_scrubbed.go Proof.P521.AArch64.hasLaw.law Proof.P521.AArch64.hasLaw.prime Proof.P521.AArch64.hasLaw.inv },
  (Spec.Ecdh.P384.exchangeApi Spec.EcKey.P384.compactScratchWords).artifact AArch64.target {
    code := Impl.Ecdh.AArch64.Fn.exchangeP384.go
    verified := Proof.Ecdh.AArch64.P384.exchange_scrubbed.go Proof.P384.AArch64.hasLaw.law Proof.P384.AArch64.hasLaw.inv Proof.P384.AArch64.hasLaw.prime Proof.P384.AArch64.hasLaw.killed },
  (Spec.Ecdh.P521.exchangeApi Spec.EcKey.P521.compactScratchWords).artifact AArch64.target {
    code := Impl.Ecdh.AArch64.Fn.exchangeP521.go
    verified := Proof.Ecdh.AArch64.P521.exchange_scrubbed.go Proof.P521.AArch64.hasLaw.law Proof.P521.AArch64.hasLaw.inv Proof.P521.AArch64.hasLaw.prime Proof.P521.AArch64.hasLaw.killed },
  (Spec.Ecdsa.P384.verifyHashApi Spec.EcKey.P384.compactScratchWords).artifact AArch64.target {
    code := Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP384.go
    verified := Proof.Ecdsa.Rfc6979.AArch64.p384Verify.go Proof.P384.AArch64.hasLaw.law Proof.P384.AArch64.hasLaw.prime Proof.P384.AArch64.hasLaw.inv (Proof.P384.gtabOk9 Proof.P384.AArch64.hasLaw.law) },
  (Spec.Ecdsa.P521.verifyHashApi Spec.EcKey.P521.compactScratchWords).artifact AArch64.target {
    code := Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP521.go
    verified := Proof.Ecdsa.Rfc6979.AArch64.p521Verify.go Proof.P521.AArch64.hasLaw.law Proof.P521.AArch64.hasLaw.prime Proof.P521.AArch64.hasLaw.inv (Proof.P521.gtabOk9 Proof.P521.AArch64.hasLaw.law) }]

spec_apis nistec

public def artifacts : List (Artifact AArch64Go.target) :=
  Artifact.toGoAArch64s
    [Spec.EcKey.P384.publicKeyApi Spec.EcKey.P384.compactScratchWords,
      Spec.EcKey.P521.publicKeyApi Spec.EcKey.P521.compactScratchWords,
      Spec.Ecdh.P384.exchangeApi Spec.EcKey.P384.compactScratchWords,
      Spec.Ecdh.P521.exchangeApi Spec.EcKey.P521.compactScratchWords,
      Spec.Ecdsa.P384.verifyHashApi Spec.EcKey.P384.compactScratchWords,
      Spec.Ecdsa.P521.verifyHashApi Spec.EcKey.P521.compactScratchWords,
      Spec.MlKem.checkEkApi, Spec.MlKem.encapsApi, Spec.MlKem.encapsHApi,
      Spec.MlKem.keyGenMatrixApi, Spec.MlKem.decapsMatrixApi,
      Spec.MlKem1024.checkEkApi, Spec.MlKem1024.encapsApi, Spec.MlKem1024.encapsHApi,
      Spec.MlKem1024.keyGenMatrixApi, Spec.MlKem1024.decapsMatrixApi,
      Spec.MlDsa.keyGen44Api, Spec.MlDsa.pkTr44Api, Spec.MlDsa.preparePublicKeyMatrix44Api,
      Spec.MlDsa.prepareSecretKeyMatrix44Api, Spec.MlDsa.matrixSign44Api,
      Spec.MlDsa.matrixSignMessage44Api, Spec.MlDsa.matrixVerify44Api,
      Spec.MlDsa.matrixVerifyMessage44Api, Spec.MlDsa.sign44Api, Spec.MlDsa.signMessage44Api,
      Spec.MlDsa.verify44Api, Spec.MlDsa.verifyMessageCached44Api,
      Spec.MlDsa.keyGen65Api, Spec.MlDsa.pkTr65Api, Spec.MlDsa.preparePublicKeyMatrix65Api,
      Spec.MlDsa.prepareSecretKeyMatrix65Api, Spec.MlDsa.matrixSign65Api,
      Spec.MlDsa.matrixSignMessage65Api, Spec.MlDsa.matrixVerify65Api,
      Spec.MlDsa.matrixVerifyMessage65Api, Spec.MlDsa.sign65Api, Spec.MlDsa.signMessage65Api,
      Spec.MlDsa.verify65Api, Spec.MlDsa.verifyMessageCached65Api,
      Spec.MlDsa.keyGen87Api, Spec.MlDsa.pkTr87Api, Spec.MlDsa.preparePublicKeyMatrix87Api,
      Spec.MlDsa.prepareSecretKeyMatrix87Api, Spec.MlDsa.matrixSign87Api,
      Spec.MlDsa.matrixSignMessage87Api, Spec.MlDsa.matrixVerify87Api,
      Spec.MlDsa.matrixVerifyMessage87Api, Spec.MlDsa.sign87Api, Spec.MlDsa.signMessage87Api,
      Spec.MlDsa.verify87Api, Spec.MlDsa.verifyMessageCached87Api]
    (nistec ++ MlKem.AArch64.artifactsFor .go ++ MlDsa.AArch64.artifactsFor .go)

spec_apis artifacts

end VG.Artifacts.Go.AArch64Go
