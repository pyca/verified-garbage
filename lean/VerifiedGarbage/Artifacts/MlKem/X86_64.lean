module

public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Spec.MlKem.Matrix
import VerifiedGarbage.Impl.MlKem.X86_64.Fn
import VerifiedGarbage.Proof.MlKem.X86_64.CheckEkScrub
import VerifiedGarbage.Proof.MlKem.X86_64.KemScrub
import VerifiedGarbage.Proof.MlKem.X86_64.MatrixScrub
import VerifiedGarbage.Proof.MlKem.X86_64.Shared
import VerifiedGarbage.Proof.Variants.MlKemSample4.X86_64
import VerifiedGarbage.Proof.Variants.Zeroize.X86_64
import VerifiedGarbage.Proof.Framework.SpecApis

/-! # ML-KEM (FIPS 203) on x86-64 -/

namespace VG.Artifacts.MlKem.X86_64

def direct : List (Artifact X86_64.target) := [
  Spec.MlKem.checkEkApi.artifact X86_64.target { code := Impl.MlKem.X86_64.Fn.checkEk, verified := Proof.MlKem.X86_64.Scrub.checkEk_scrubbed, spSafe := Proof.MlKem.X86_64.Scrub.checkEk_spSafe },
  Spec.MlKem.checkEkApi.artifact X86_64.target { suffix := "_avx2", code := Impl.MlKem.X86_64.Fn.checkEkAvx2, verified := Proof.MlKem.X86_64.Scrub.checkEkAvx2_scrubbed, spSafe := Proof.MlKem.X86_64.Scrub.checkEkAvx2_spSafe }]

end VG.Artifacts.MlKem.X86_64

-- ML-KEM-768 and ML-KEM-1024 (FIPS 203) on x86-64: key generation, encapsulation (hashing the key, or with `H(ek)` given) and decapsulation
namespace VG.Artifacts.MlKem.X86_64.MlKemSample4Zeroize

open VG.Proof.MlKem.X86_64 (Sample4Impl)
open VG.Proof.Zeroize.X86_64 (ZeroizeImpl)


/-- The functions over `v`, wiping with `z`: none where `Wipe.skip` (an
implementation of `vg_mlkem_sample_ntt4` that needs CPU features is emitted
only with an implementation of `vg_zeroize` that needs some of them). -/
def artifacts (v : Sample4Impl) (z : ZeroizeImpl) : List (Artifact X86_64.target) :=
  if Proof.MlKem.X86_64.Wipe.skip v z then [] else
  -- `vg_mlkem768_encaps_h` hashes nothing one block at a time: emitted only
  -- with the implementations that have their own functions (no `apiSuffix`).
  (if v.apiSuffix.isEmpty then [
  Spec.MlKem.encapsHApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.encapsH (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.KemScrub.encapsH_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.KemScrub.encapsH_public v z
    spSafe := Proof.MlKem.X86_64.KemScrub.encapsH_spSafe v z }] else []) ++ [
  Spec.MlKem.encapsApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.encapsE v.entry (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.Shared.encapsE_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.Shared.encapsE_public v z
    spSafe := Proof.MlKem.X86_64.Shared.encapsE_spSafe v z
    notWith := v.callee.keccak.notWith },
  Spec.MlKem.keyGenMatrixApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.keyGenME v.entry (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.Shared.keyGenME_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.Shared.keyGenME_public v z
    spSafe := Proof.MlKem.X86_64.Shared.keyGenME_spSafe v z
    notWith := v.callee.keccak.notWith },
  Spec.MlKem.decapsMatrixApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.decapsME v.entry (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.Shared.decapsME_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.Shared.decapsME_public v z
    spSafe := Proof.MlKem.X86_64.Shared.decapsME_spSafe v z
    notWith := v.callee.keccak.notWith },
  Spec.MlKem1024.encapsHApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.encapsH1024E v.entry (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.Shared.encapsH1024E_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.Shared.encapsH1024E_public v z
    spSafe := Proof.MlKem.X86_64.Shared.encapsH1024E_spSafe v z
    notWith := v.callee.keccak.notWith },
  Spec.MlKem1024.encapsApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.encaps1024E v.entry (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.Shared.encaps1024E_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.Shared.encaps1024E_public v z
    spSafe := Proof.MlKem.X86_64.Shared.encaps1024E_spSafe v z
    notWith := v.callee.keccak.notWith },
  Spec.MlKem1024.keyGenMatrixApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.keyGen1024ME v.entry (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.Shared.keyGen1024ME_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.Shared.keyGen1024ME_public v z
    spSafe := Proof.MlKem.X86_64.Shared.keyGen1024ME_spSafe v z
    notWith := v.callee.keccak.notWith },
  Spec.MlKem1024.decapsMatrixApi.artifact X86_64.target {
    suffix := Proof.MlKem.X86_64.Wipe.suffix v z
    code := Impl.MlKem.X86_64.Fn.decaps1024ME v.entry (Proof.MlKem.X86_64.KemScrub.level v z) v.callee v.suffix z.name z.code
    verified := Proof.MlKem.X86_64.Shared.decaps1024ME_scrubbed v z
    publicOutOk := Proof.MlKem.X86_64.Shared.decaps1024ME_public v z
    spSafe := Proof.MlKem.X86_64.Shared.decaps1024ME_spSafe v z
    notWith := v.callee.keccak.notWith }]

end VG.Artifacts.MlKem.X86_64.MlKemSample4Zeroize

namespace VG.Artifacts.MlKem.X86_64

public def artifacts : List (Artifact X86_64.target) :=
  direct ++
  (VG.Proof.Variants.MlKemSample4.X86_64.variants.flatMap fun v => VG.Proof.Variants.Zeroize.X86_64.variants.flatMap fun v2 => MlKemSample4Zeroize.artifacts v v2) ++
  [
    Spec.MlKem1024.checkEkApi.artifact X86_64.target { code := Impl.MlKem.X86_64.Fn.checkEk1024, verified := Proof.MlKem.X86_64.Scrub.checkEk1024_scrubbed, spSafe := Proof.MlKem.X86_64.Scrub.checkEk1024_spSafe },
    Spec.MlKem1024.checkEkApi.artifact X86_64.target { suffix := "_avx2", code := Impl.MlKem.X86_64.Fn.checkEk1024Avx2, verified := Proof.MlKem.X86_64.Scrub.checkEk1024Avx2_scrubbed, spSafe := Proof.MlKem.X86_64.Scrub.checkEk1024Avx2_spSafe }]

spec_apis artifacts

end VG.Artifacts.MlKem.X86_64
