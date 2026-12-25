module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Dsa.ParameterSearchContract
public import VerifiedGarbage.Spec.Dsa.PrevalidatedSign
public import VerifiedGarbage.Spec.Dsa.Prevalidated
public import VerifiedGarbage.Spec.Dsa.Generate
public import VerifiedGarbage.Spec.Dsa.Derive
import VerifiedGarbage.Impl.Dsa.X86_64.Fn
import VerifiedGarbage.Proof.Dsa.X86_64.ParameterSearchInitScrub
import VerifiedGarbage.Proof.Dsa.X86_64.BackendScrub
import VerifiedGarbage.Proof.Dsa.X86_64.Slots
import VerifiedGarbage.Proof.Dsa.X86_64.Generation.SearchScrub
import VerifiedGarbage.Proof.Variants.DsaArithmetic.X86_64
import VerifiedGarbage.Proof.Variants.MillerRabin.X86_64
import VerifiedGarbage.Proof.Framework.QualifiedName
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # DSA (FIPS 186-4) on x86-64 -/

namespace VG.Artifacts.Dsa.X86_64

def direct : List (Artifact X86_64.target) := [
  Spec.Dsa.parameterInitApi.artifact X86_64.target { code := Impl.Dsa.X86_64.Fn.parameterInit, verified := Proof.Dsa.X86_64.ParameterSearchInit.init_scrubbed, publicOutOk := Proof.Dsa.X86_64.ParameterSearchInit.init_public, spSafe := Proof.Dsa.X86_64.ParameterSearchInit.init_spSafe }]

end VG.Artifacts.Dsa.X86_64

namespace VG.Artifacts.Dsa.X86_64

open VG.Proof.Dsa.X86_64

public def artifacts : List (Artifact X86_64.target) :=
  direct ++
  (VG.Proof.Variants.DsaArithmetic.X86_64.variants.flatMap fun (a : Proof.Dsa.X86_64.Slots.SlotBackend) => [
    Spec.Dsa.randomSignPrevalidatedApi.artifact X86_64.target {
      suffix := a.backend.suffix
      code := Impl.Dsa.X86_64.Fn.randomSignPrevalidatedS a.backend.level a.backend.suffix (prevalidatedSignerName a.backend) a.nm a.ns
        a.bm a.bs
      verified := Proof.Dsa.X86_64.BackendScrub.randomSign_scrubbed a
      spSafe := Proof.Dsa.X86_64.BackendScrub.randomSign_spSafe a },
    Spec.Dsa.validatePrivateKeyApi.artifact X86_64.target {
      suffix := a.backend.suffix
      code := Impl.Dsa.X86_64.Fn.validatePrivateKeyS a.backend.level a.nm a.ns a.bm a.bs
      verified := Proof.Dsa.X86_64.Slots.validatePrivate_scrubbed a
      spSafe := Proof.Dsa.X86_64.Slots.validatePrivate_spSafe a },
    Spec.Dsa.validatePublicKeyApi.artifact X86_64.target {
      suffix := a.backend.suffix
      code := Impl.Dsa.X86_64.Fn.validatePublicKeyS a.backend.level a.nm a.ns a.bm a.bs
      verified := Proof.Dsa.X86_64.Slots.validatePublic_scrubbed a
      spSafe := Proof.Dsa.X86_64.Slots.validatePublic_spSafe a },
    Spec.Dsa.verifyPrevalidatedApi.artifact X86_64.target {
      suffix := a.backend.suffix
      code := Impl.Dsa.X86_64.Fn.verifyPrevalidatedS a.backend.level a.nm a.ns a.bm a.bs
      verified := Proof.Dsa.X86_64.Slots.verify_scrubbed a
      spSafe := Proof.Dsa.X86_64.Slots.verify_spSafe a },
    Spec.Dsa.generateKeyApi.artifact X86_64.target {
      suffix := a.backend.suffix
      code := Impl.Dsa.X86_64.Fn.generateKeyS a.backend.level a.backend.suffix (keygenCheckName a.backend) (keygenDeriveName a.backend)
        a.nm a.ns a.bm a.bs
      verified := Proof.Dsa.X86_64.BackendScrub.generateKey_scrubbed a
      spSafe := Proof.Dsa.X86_64.BackendScrub.generateKey_spSafe a },
    Spec.Dsa.deriveKeyApi.artifact X86_64.target {
      suffix := a.backend.suffix
      code := Impl.Dsa.X86_64.Fn.deriveKeyS a.backend.level a.nm a.ns a.bm a.bs
      verified := Proof.Dsa.X86_64.Slots.deriveKey_scrubbed a
      spSafe := Proof.Dsa.X86_64.Slots.deriveKey_spSafe a }]) ++
  (Generation.RefillBackend.hashPairs.flatMap fun (p : Generation.RefillBackend.Hashes) =>
    VG.Proof.Variants.MillerRabin.X86_64.variants.map fun (v : Proof.MillerRabin.X86_64.RoundImpl) =>
    Spec.Dsa.parameterSearchApi.artifact X86_64.target {
      suffix := qualifiedName "" [("sha1", p.sha1.suffix), ("sha256", p.sha256.suffix), ("mr", v.suffix)]
      code := Impl.Dsa.X86_64.Fn.parameterSearch (Proof.Dsa.X86_64.Generation.SearchScrub.level p v)
        (Proof.Dsa.X86_64.Generation.SearchScrub.sfx p v)
        (Generation.RefillBackend.addrs p.sha1 v) (Generation.RefillBackend.addrs p.sha256 v)
        (Generation.RefillBackend.addrs p.sha256 v) (Generation.RefillBackend.name 128)
        (Generation.RefillBackend.name 256) (Generation.RefillBackend.name 384) (Generation.RefillBackend.body p.sha1 v 128)
        (Generation.RefillBackend.body p.sha256 v 256) (Generation.RefillBackend.body p.sha256 v 384)
      verified := Proof.Dsa.X86_64.Generation.SearchScrub.search_scrubbed p v
      publicOutOk := Proof.Dsa.X86_64.Generation.SearchScrub.search_public p v
      spSafe := Proof.Dsa.X86_64.Generation.SearchScrub.search_spSafe p v })

spec_apis artifacts

end VG.Artifacts.Dsa.X86_64
