module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Sha3.Instances
import VerifiedGarbage.Impl.Sha3.X86_64.Fn
import VerifiedGarbage.Proof.MlDsa.X86_64.CalleeLit
import VerifiedGarbage.Proof.Sha3.X86_64.Instances
import VerifiedGarbage.Proof.Sha3.X86_64.Scrub
import VerifiedGarbage.Proof.Variants.Keccak.X86_64
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.SpecApis


/-! # SHA-3 and SHAKE (FIPS 202) on x86-64 -/

namespace VG.Artifacts.Sha3.X86_64

public def artifacts : List (Artifact X86_64.target) :=
  VG.Proof.Variants.Keccak.X86_64.variants.flatMap fun (v : Proof.Sha3.X86_64.Scrub.Variant) => [
    Spec.Sha3.updateSha3_224Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.absorbSha3_224 v.callee
      verified := Proof.Sha3.X86_64.Scrub.absorbSha3_224_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.absorbSha3_224_spSafe v },
    Spec.Sha3.finalizeSha3_224Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.finalizeSha3_224 v.callee
      verified := Proof.Sha3.X86_64.Scrub.finalizeSha3_224_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.finalizeSha3_224_spSafe v },
    Spec.Sha3.updateSha3_256Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.absorbSha3_256 v.callee
      verified := Proof.Sha3.X86_64.Scrub.absorbSha3_256_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.absorbSha3_256_spSafe v },
    Spec.Sha3.finalizeSha3_256Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.finalizeSha3_256 v.callee
      verified := Proof.Sha3.X86_64.Scrub.finalizeSha3_256_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.finalizeSha3_256_spSafe v },
    Spec.Sha3.updateSha3_384Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.absorbSha3_384 v.callee
      verified := Proof.Sha3.X86_64.Scrub.absorbSha3_384_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.absorbSha3_384_spSafe v },
    Spec.Sha3.finalizeSha3_384Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.finalizeSha3_384 v.callee
      verified := Proof.Sha3.X86_64.Scrub.finalizeSha3_384_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.finalizeSha3_384_spSafe v },
    Spec.Sha3.updateSha3_512Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.absorbSha3_512 v.callee
      verified := Proof.Sha3.X86_64.Scrub.absorbSha3_512_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.absorbSha3_512_spSafe v },
    Spec.Sha3.finalizeSha3_512Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.finalizeSha3_512 v.callee
      verified := Proof.Sha3.X86_64.Scrub.finalizeSha3_512_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.finalizeSha3_512_spSafe v },
    Spec.Sha3.updateShake128Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.absorbShake128 v.callee
      verified := Proof.Sha3.X86_64.Scrub.absorbShake128_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.absorbShake128_spSafe v },
    Spec.Sha3.finalizeShake128Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.finalizeShake128 v.callee v.xofFinRuns
      verified := Proof.Sha3.X86_64.Scrub.finalizeShake128_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.finalizeShake128_spSafe v },
    Spec.Sha3.squeezeShake128Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.squeezeShake128 v.callee
      verified := Proof.Sha3.X86_64.Scrub.squeezeShake128_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.squeezeShake128_spSafe v },
    Spec.Sha3.finalizeShake256Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.finalizeShake256 v.callee v.xofFinRuns
      verified := Proof.Sha3.X86_64.Scrub.finalizeShake256_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.finalizeShake256_spSafe v },
    Spec.Sha3.squeezeShake256Api.artifact X86_64.target {
      suffix := v.callee.suffix
      notWith := v.callee.notWith
      code := Impl.Sha3.X86_64.Fn.squeezeShake256 v.callee
      verified := Proof.Sha3.X86_64.Scrub.squeezeShake256_scrubbed v
      spSafe := Proof.Sha3.X86_64.Scrub.squeezeShake256_spSafe v }]

spec_apis artifacts

end VG.Artifacts.Sha3.X86_64
