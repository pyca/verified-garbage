module

public import VerifiedGarbage.TCB.PPC64LE.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.Deterministic
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Scrub
import VerifiedGarbage.Proof.MlDsa.PPC64LE.KeyGen.Inst
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.MlDsa.PPC64LE.PkTr
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sign.Inst
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.Inst
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Verify.Inst
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ML-DSA (FIPS 204) on PPC64LE -/

namespace VG.Artifacts.MlDsa.PPC64LE

public def artifacts : List (Artifact PPC64LE.target) := [
  Spec.MlDsa.keyGen44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.keyGen44
    verified := Proof.MlDsa.PPC64LE.Scrub.keyGen44_scrubbed },
  Spec.MlDsa.keyGen65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.keyGen65
    verified := Proof.MlDsa.PPC64LE.Scrub.keyGen65_scrubbed },
  Spec.MlDsa.keyGen87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.keyGen87
    verified := Proof.MlDsa.PPC64LE.Scrub.keyGen87_scrubbed },
  Spec.MlDsa.pkTr44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.pkTr44
    verified := Proof.MlDsa.PPC64LE.Scrub.pkTr44_scrubbed },
  Spec.MlDsa.pkTr65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.pkTr65
    verified := Proof.MlDsa.PPC64LE.Scrub.pkTr65_scrubbed },
  Spec.MlDsa.pkTr87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.pkTr87
    verified := Proof.MlDsa.PPC64LE.Scrub.pkTr87_scrubbed },
  Spec.MlDsa.preparePublicKeyMatrix44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.preparePublic44
    verified := Proof.MlDsa.PPC64LE.Scrub.preparePublic44_scrubbed },
  Spec.MlDsa.prepareSecretKeyMatrix44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.prepareSecret44
    verified := Proof.MlDsa.PPC64LE.Scrub.prepareSecret44_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.prepareSecret44_public },
  Spec.MlDsa.preparePublicKeyMatrix65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.preparePublic65
    verified := Proof.MlDsa.PPC64LE.Scrub.preparePublic65_scrubbed },
  Spec.MlDsa.prepareSecretKeyMatrix65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.prepareSecret65
    verified := Proof.MlDsa.PPC64LE.Scrub.prepareSecret65_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.prepareSecret65_public },
  Spec.MlDsa.preparePublicKeyMatrix87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.preparePublic87
    verified := Proof.MlDsa.PPC64LE.Scrub.preparePublic87_scrubbed },
  Spec.MlDsa.prepareSecretKeyMatrix87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.prepareSecret87
    verified := Proof.MlDsa.PPC64LE.Scrub.prepareSecret87_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.prepareSecret87_public },
  Spec.MlDsa.sign44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.sign44
    verified := Proof.MlDsa.PPC64LE.Scrub.sign44_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.sign44_public },
  Spec.MlDsa.sign65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.sign65
    verified := Proof.MlDsa.PPC64LE.Scrub.sign65_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.sign65_public },
  Spec.MlDsa.sign87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.sign87
    verified := Proof.MlDsa.PPC64LE.Scrub.sign87_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.sign87_public },
  Spec.MlDsa.matrixSign44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.signPrepared44
    verified := Proof.MlDsa.PPC64LE.Scrub.signPrepared44_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.signPrepared44_public },
  Spec.MlDsa.matrixSign65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.signPrepared65
    verified := Proof.MlDsa.PPC64LE.Scrub.signPrepared65_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.signPrepared65_public },
  Spec.MlDsa.matrixSign87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.signPrepared87
    verified := Proof.MlDsa.PPC64LE.Scrub.signPrepared87_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.signPrepared87_public },
  Spec.MlDsa.signMessage44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.signMessage44
    verified := Proof.MlDsa.PPC64LE.Scrub.signMessage44_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.signMessage44_public },
  Spec.MlDsa.signMessage65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.signMessage65
    verified := Proof.MlDsa.PPC64LE.Scrub.signMessage65_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.signMessage65_public },
  Spec.MlDsa.signMessage87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.signMessage87
    verified := Proof.MlDsa.PPC64LE.Scrub.signMessage87_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.signMessage87_public },
  Spec.MlDsa.matrixSignMessage44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.preparedSignMessage44
    verified := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessage44_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessage44_public },
  Spec.MlDsa.matrixSignMessage65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.preparedSignMessage65
    verified := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessage65_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessage65_public },
  Spec.MlDsa.matrixSignMessage87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.preparedSignMessage87
    verified := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessage87_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessage87_public },
  Spec.MlDsa.signMessageDeterministic44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Deterministic.signMessage44
    verified := Proof.MlDsa.PPC64LE.Scrub.signMessageDeterministic44_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.signMessageDeterministic44_public },
  Spec.MlDsa.signMessageDeterministic65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Deterministic.signMessage65
    verified := Proof.MlDsa.PPC64LE.Scrub.signMessageDeterministic65_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.signMessageDeterministic65_public },
  Spec.MlDsa.signMessageDeterministic87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Deterministic.signMessage87
    verified := Proof.MlDsa.PPC64LE.Scrub.signMessageDeterministic87_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.signMessageDeterministic87_public },
  Spec.MlDsa.matrixSignMessageDeterministic44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage44
    verified := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessageDeterministic44_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessageDeterministic44_public },
  Spec.MlDsa.matrixSignMessageDeterministic65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage65
    verified := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessageDeterministic65_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessageDeterministic65_public },
  Spec.MlDsa.matrixSignMessageDeterministic87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Deterministic.preparedSignMessage87
    verified := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessageDeterministic87_scrubbed
    publicOutOk := Proof.MlDsa.PPC64LE.Scrub.preparedSignMessageDeterministic87_public },
  Spec.MlDsa.verify44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.verify44
    verified := Proof.MlDsa.PPC64LE.Scrub.verify44_scrubbed },
  Spec.MlDsa.verify65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.verify65
    verified := Proof.MlDsa.PPC64LE.Scrub.verify65_scrubbed },
  Spec.MlDsa.verify87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.verify87
    verified := Proof.MlDsa.PPC64LE.Scrub.verify87_scrubbed },
  Spec.MlDsa.matrixVerify44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.verifyPrepared44
    verified := Proof.MlDsa.PPC64LE.Scrub.verifyPrepared44_scrubbed },
  Spec.MlDsa.matrixVerify65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.verifyPrepared65
    verified := Proof.MlDsa.PPC64LE.Scrub.verifyPrepared65_scrubbed },
  Spec.MlDsa.matrixVerify87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.verifyPrepared87
    verified := Proof.MlDsa.PPC64LE.Scrub.verifyPrepared87_scrubbed },
  Spec.MlDsa.verifyMessageCached44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.verifyMessageCached44
    verified := Proof.MlDsa.PPC64LE.Scrub.verifyMessageCached44_scrubbed },
  Spec.MlDsa.verifyMessageCached65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.verifyMessageCached65
    verified := Proof.MlDsa.PPC64LE.Scrub.verifyMessageCached65_scrubbed },
  Spec.MlDsa.verifyMessageCached87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.verifyMessageCached87
    verified := Proof.MlDsa.PPC64LE.Scrub.verifyMessageCached87_scrubbed },
  Spec.MlDsa.matrixVerifyMessage44Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage44
    verified := Proof.MlDsa.PPC64LE.Scrub.preparedVerifyMessage44_scrubbed },
  Spec.MlDsa.matrixVerifyMessage65Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage65
    verified := Proof.MlDsa.PPC64LE.Scrub.preparedVerifyMessage65_scrubbed },
  Spec.MlDsa.matrixVerifyMessage87Api.artifact PPC64LE.target {
    code := Impl.MlDsa.PPC64LE.Fn.preparedVerifyMessage87
    verified := Proof.MlDsa.PPC64LE.Scrub.preparedVerifyMessage87_scrubbed }]

spec_apis artifacts

end VG.Artifacts.MlDsa.PPC64LE
