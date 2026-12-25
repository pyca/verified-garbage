module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.Ffdh.CachedKeyGenerationContract
public import VerifiedGarbage.Spec.Ffdh.GenerationContract
public import VerifiedGarbage.Spec.Ffdh.KeyGenerationContract
public import VerifiedGarbage.Spec.Ffdh.Contract
public import VerifiedGarbage.Spec.Ffdh.DerivePublicContract
public import VerifiedGarbage.Spec.Ffdh.SievedContract
import VerifiedGarbage.Impl.Ffdh.X86_64.Fn
import VerifiedGarbage.Impl.Ffdh.X86_64.ScalarPower
import VerifiedGarbage.Proof.Ffdh.X86_64.ScalarPower
import VerifiedGarbage.Proof.Ffdh.X86_64.SharedR2
import VerifiedGarbage.Proof.Ffdh.X86_64.IfmaShared
import VerifiedGarbage.Proof.Ffdh.X86_64.InitScrub
import VerifiedGarbage.Proof.Ffdh.X86_64.RoundScrub
import VerifiedGarbage.Proof.Ffdh.X86_64.DomainScrub
import VerifiedGarbage.Proof.Variants.MillerRabin.X86_64
import VerifiedGarbage.Proof.Variants.FfdhExp.X86_64
import VerifiedGarbage.Proof.Framework.QualifiedName
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # Finite-field Diffie–Hellman (SP 800-56A) on x86-64 -/

namespace VG.Artifacts.Ffdh.X86_64
open VG.X86_64

def direct : List (Artifact X86_64.target) := [
  Spec.Ffdh.parameterInitApi.artifact target { code := Impl.Ffdh.X86_64.Fn.parameterInit, verified := Proof.Ffdh.X86_64.Scrub.parameterInit_scrubbed, publicOutOk := Proof.Ffdh.X86_64.Scrub.parameterInit_public, spSafe := Proof.Ffdh.X86_64.Scrub.parameterInit_spSafe },
  Spec.Ffdh.keyInitApi.artifact target { code := Impl.Ffdh.X86_64.Fn.keyInit, verified := Proof.Ffdh.X86_64.Scrub.keyInit_scrubbed, spSafe := Proof.Ffdh.X86_64.Scrub.keyInit_spSafe }]
end VG.Artifacts.Ffdh.X86_64

-- Emit FFDH domain operations for every shared arithmetic backend and exponentiation
namespace VG.Artifacts.Ffdh.X86_64.MillerRabinFfdhExp

open VG.Impl.Ffdh.X86_64

def artifacts (v : Proof.MillerRabin.X86_64.RoundImpl) (e : Proof.Ffdh.X86_64.ExpImpl) :
    List (Artifact X86_64.target) := [
  Spec.Ffdh.checkPublicApi.artifact X86_64.target (
    if v.suffix.isEmpty && e.suffix.isEmpty then {
      code := Impl.Ffdh.X86_64.Fn.checkPublicSharedR2
        (Proof.Variants.FfdhExp.X86_64.base.code SharedR2.mul)
      verified := Proof.Ffdh.X86_64.SharedR2.publicBase_verified }
    else if e.suffix == Proof.Ffdh.X86_64.IfmaShared.ifma.suffix then {
      suffix := qualifiedName "" [("mr", Proof.Ffdh.X86_64.IfmaShared.arith.suffix), ("exp", e.suffix)]
      code := Impl.Ffdh.X86_64.Fn.checkPublicIfma Proof.Ffdh.X86_64.IfmaShared.arith.mm
      verified := Proof.Ffdh.X86_64.IfmaShared.public_scrubbed }
    else {
    suffix := qualifiedName "" [("mr", v.suffix), ("exp", e.suffix)]
    code := Impl.Ffdh.X86_64.Fn.checkPublic (Proof.Ffdh.X86_64.DomainScrub.level v e)
      (qualifiedName "vg_ffdh_check_public_body" [("mr", v.suffix), ("exp", e.suffix)]) v.mm (e.code v.mm)
    verified := Proof.Ffdh.X86_64.DomainScrub.public_scrubbed v e _
    spSafe := Proof.Ffdh.X86_64.DomainScrub.public_spSafe v e _ }),
  Spec.Ffdh.exchangeApi.artifact X86_64.target (
    if v.suffix.isEmpty && e.suffix.isEmpty then {
      code := Impl.Ffdh.X86_64.Fn.exchangeScalar
      verified := Proof.Ffdh.X86_64.ScalarPower.exchange_scrubbed }
    else if e.suffix == Proof.Ffdh.X86_64.IfmaShared.ifma.suffix then {
      suffix := qualifiedName "" [("mr", Proof.Ffdh.X86_64.IfmaShared.arith.suffix), ("exp", e.suffix)]
      code := Impl.Ffdh.X86_64.Fn.exchangeIfma Proof.Ffdh.X86_64.IfmaShared.arith.mm
      verified := Proof.Ffdh.X86_64.IfmaShared.exchange_scrubbed }
    else {
    suffix := qualifiedName "" [("mr", v.suffix), ("exp", e.suffix)]
    code := Impl.Ffdh.X86_64.Fn.exchange (Proof.Ffdh.X86_64.DomainScrub.level v e)
      (qualifiedName "vg_ffdh_exchange_body" [("mr", v.suffix), ("exp", e.suffix)]) v.mm (e.code v.mm)
    verified := Proof.Ffdh.X86_64.DomainScrub.exchange_scrubbed v e _
    spSafe := Proof.Ffdh.X86_64.DomainScrub.exchange_spSafe v e _ }),
  Spec.Ffdh.checkPrivateApi.artifact X86_64.target (
    if v.suffix.isEmpty && e.suffix.isEmpty then {
      code := Impl.Ffdh.X86_64.Fn.checkPrivateScalar
      verified := Proof.Ffdh.X86_64.ScalarPower.private_scrubbed }
    else if e.suffix == Proof.Ffdh.X86_64.IfmaShared.ifma.suffix then {
      suffix := qualifiedName "" [("mr", Proof.Ffdh.X86_64.IfmaShared.arith.suffix), ("exp", e.suffix)]
      code := Impl.Ffdh.X86_64.Fn.checkPrivateIfma Proof.Ffdh.X86_64.IfmaShared.arith.mm
      verified := Proof.Ffdh.X86_64.IfmaShared.private_scrubbed }
    else {
    suffix := qualifiedName "" [("mr", v.suffix), ("exp", e.suffix)]
    code := Impl.Ffdh.X86_64.Fn.checkPrivate (Proof.Ffdh.X86_64.DomainScrub.level v e)
      (qualifiedName "vg_ffdh_check_private_body" [("mr", v.suffix), ("exp", e.suffix)]) v.mm (e.code v.mm)
    verified := Proof.Ffdh.X86_64.DomainScrub.private_scrubbed v e _
    spSafe := Proof.Ffdh.X86_64.DomainScrub.private_spSafe v e _ }),
  Spec.Ffdh.derivePublicApi.artifact X86_64.target (
    if v.suffix.isEmpty && e.suffix.isEmpty then {
      code := Impl.Ffdh.X86_64.Fn.derivePublicScalar
      verified := Proof.Ffdh.X86_64.ScalarPower.derive_scrubbed }
    else if e.suffix == Proof.Ffdh.X86_64.IfmaShared.ifma.suffix then {
      suffix := qualifiedName "" [("mr", Proof.Ffdh.X86_64.IfmaShared.arith.suffix), ("exp", e.suffix)]
      code := Impl.Ffdh.X86_64.Fn.derivePublicIfma Proof.Ffdh.X86_64.IfmaShared.arith.mm
      verified := Proof.Ffdh.X86_64.IfmaShared.derive_scrubbed }
    else {
    suffix := qualifiedName "" [("mr", v.suffix), ("exp", e.suffix)]
    code := Impl.Ffdh.X86_64.Fn.derivePublic (Proof.Ffdh.X86_64.DomainScrub.level v e)
      (qualifiedName "vg_ffdh_derive_public_body" [("mr", v.suffix), ("exp", e.suffix)]) v.mm (e.code v.mm)
    verified := Proof.Ffdh.X86_64.DomainScrub.derive_scrubbed v e _
    spSafe := Proof.Ffdh.X86_64.DomainScrub.derive_spSafe v e _ }),
  Spec.Ffdh.checkDomainApi.artifact X86_64.target (
    if e.suffix == Proof.Ffdh.X86_64.IfmaShared.ifma.suffix then {
      suffix := qualifiedName "" [("mr", Proof.Ffdh.X86_64.IfmaShared.arith.suffix), ("exp", e.suffix)]
      code := Impl.Ffdh.X86_64.Fn.checkDomainIfma Proof.Ffdh.X86_64.IfmaShared.arith.mm
      verified := Proof.Ffdh.X86_64.IfmaShared.domain_scrubbed }
    else {
    suffix := qualifiedName "" [("mr", v.suffix), ("exp", e.suffix)]
    code := Impl.Ffdh.X86_64.Fn.checkDomain (Proof.Ffdh.X86_64.DomainScrub.level v e) v.mm (e.code v.mm)
    verified := Proof.Ffdh.X86_64.DomainScrub.domain_scrubbed v e
    spSafe := Proof.Ffdh.X86_64.DomainScrub.domain_spSafe v e })]

end VG.Artifacts.Ffdh.X86_64.MillerRabinFfdhExp

namespace VG.Artifacts.Ffdh.X86_64

public def artifacts : List (Artifact X86_64.target) :=
  (VG.Proof.Variants.MillerRabin.X86_64.arithVariants.flatMap fun (v : Proof.MillerRabin.X86_64.RoundImpl) => [
    Spec.Ffdh.generationPrecomputeApi.artifact X86_64.target (
      if v.suffix.isEmpty then {
        code := Impl.Ffdh.X86_64.Fn.precomputeSharedR2
        verified := Proof.Ffdh.X86_64.SharedR2.precompute_verified }
      else {
      suffix := v.suffix
      code := Impl.Ffdh.X86_64.Fn.generationPrecompute v.level v.mm v.suffix
      verified := Proof.Ffdh.X86_64.RoundScrub.precompute_scrubbed v
      spSafe := Proof.Ffdh.X86_64.RoundScrub.precompute_spSafe v }),
    Spec.Ffdh.cachedKeySearchApi.artifact X86_64.target {
      suffix := v.suffix
      code := Impl.Ffdh.X86_64.Fn.cachedKeySearchVia v.level v.mmName v.mmBody
      verified := Proof.Ffdh.X86_64.RoundScrub.key_scrubbed v
      spSafe := Proof.Ffdh.X86_64.RoundScrub.key_spSafe v }]) ++
  direct ++
  (VG.Proof.Variants.FfdhExp.X86_64.domainVariants.flatMap fun (v, e) => MillerRabinFfdhExp.artifacts v e) ++
  (VG.Proof.Variants.MillerRabin.X86_64.variants.flatMap fun (v : Proof.MillerRabin.X86_64.RoundImpl) => [
    Spec.Ffdh.sievedParameterSearchApi.artifact X86_64.target {
      suffix := v.suffix
      code := Impl.Ffdh.X86_64.Fn.sievedParameterSearch v.level v.mmName v.mmBody ("vg_ffdh_prepare_modulus" ++ v.arithSuffix) v.name v.code
      verified := Proof.Ffdh.X86_64.RoundScrub.search_scrubbed v
      publicOutOk := Proof.Ffdh.X86_64.RoundScrub.search_public v
      spSafe := Proof.Ffdh.X86_64.RoundScrub.search_spSafe v }])

spec_apis artifacts

end VG.Artifacts.Ffdh.X86_64
