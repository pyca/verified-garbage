module

public import VerifiedGarbage.Proof.Sha256.Contract
public import VerifiedGarbage.Proof.Sha256.X86.Variants.Interface
meta import VerifiedGarbage.Proof.Sha256.X86.Variants.Interface
public import VerifiedGarbage.Proof.Sha256.X86.Stream.Digest
meta import VerifiedGarbage.Proof.Sha256.X86.Stream.Digest
public import VerifiedGarbage.Proof.Sha256.X86.ShaNi.Verified
public import VerifiedGarbage.Proof.Sha256.X86.Stream.Variant
meta import VerifiedGarbage.Proof.Sha256.X86.ShaNi.Verified
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.OmegaLit
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.Mmx
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.Sse
import VerifiedGarbage.Proof.Hmac.Common
import VerifiedGarbage.Proof.Md5.X86.Compress
public import VerifiedGarbage.Proof.MdStream.Prefix
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86.HmacFin
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Instances
import VerifiedGarbage.Proof.Pbkdf2.MdHmac
import VerifiedGarbage.Proof.Pbkdf2.Memory
public import VerifiedGarbage.Proof.Sha256.X86.ShaNi.Compress
import VerifiedGarbage.Proof.Sha512.Spec
import VerifiedGarbage.Proof.Sha512.X86.Stream.Init
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.OffsetBelow
meta import VerifiedGarbage.Proof.Framework.OmegaLit
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Mmx
meta import VerifiedGarbage.Proof.Framework.X86.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86.Sse
meta import VerifiedGarbage.Proof.Hmac.Common
meta import VerifiedGarbage.Proof.Md5.X86.Compress
meta import VerifiedGarbage.Proof.MdStream.Prefix
meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86.HmacFin
meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86.Instances
meta import VerifiedGarbage.Proof.Pbkdf2.MdHmac
meta import VerifiedGarbage.Proof.Pbkdf2.Memory
meta import VerifiedGarbage.Proof.Sha256.X86.ShaNi.Compress
meta import VerifiedGarbage.Proof.Sha256.X86.Stream.Variant
meta import VerifiedGarbage.Proof.Sha512.Spec
meta import VerifiedGarbage.Proof.Sha512.X86.Stream.Init
public import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.Framework.TaintBatch

public import VerifiedGarbage.Proof.Framework.X86.ScrubSel
meta import VerifiedGarbage.Proof.Framework.X86.ScrubSel
import VerifiedGarbage.Proof.Framework.TaintCTAll
meta import VerifiedGarbage.Proof.Framework.TaintCTAll
/-!
# SHA-256 on x86 with the SHA extensions: the variant's code and proofs

The variant `VG.Variants.Sha256.X86.ShaNi.variant`
(`Variants/Sha256/X86/ShaNi.lean`), with the proofs its interface asks for.
-/

@[expose] public section

namespace VG.Proof.Variants.Sha256.X86.ShaNi

open VG VG.X86
open VG.Proof.Sha256.X86.Stream (params dims)
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream VG.Proof.MdStream.X86
open VG.Proof.Pbkdf2.Stream.X86 (Sha256Stream)
open VG.Proof.Pbkdf2.Md.X86 (sha256M sha224M)
open VG.Proof.Sha256.X86.Variants (pbkdf2Fns pbkdf2Fns224)

abbrev cmpN := "vg_sha256_compress_shani"
abbrev cmpC := Impl.Sha256.X86.ShaNi.compress
/-- The compression function reads its round constants from this table, whose
address its callers pass in `edx` (`Impl.CallTbl.X86.callT`). -/
abbrev cmpT : Option String := some Impl.Sha256.X86.ShaNi.kName
/-- SHA-256's streaming parameters, with the compression function's table. -/
abbrev paramsT : Impl.MdStream.X86.Params := { params with tbl := cmpT }

abbrev sha256Update := Impl.MdStream.X86.update paramsT cmpN cmpC
materialize_code sha256Update
abbrev sha256Finalize := Impl.MdStream.X86.finalize paramsT cmpN cmpC
materialize_code sha256Finalize

theorem callee : CalleeOk (P := paramsT) md cmpC :=
  ⟨Proof.Sha256.X86.ShaNi.compress_verified.1, Proof.Sha256.X86.ShaNi.compress_nosp,
    Proof.Sha256.X86.ShaNi.compress_stack⟩

theorem update_ct : ConstantTime isa (updK (P := paramsT) md 160).pre
    (updK (P := paramsT) md 160).pub sha256Update :=
  VG.Taint.constantTime (A := sseTaint) (Proof.MdStream.X86.Update.τ₀ paramsT 160)
    (fun _ _ h₁ h₂ hp => Proof.MdStream.X86.Update.agree₀ (Proof.Sha256.X86.Stream.dimsT cmpT) h₁ h₂ hp) (by taint_decide)

theorem finalize_ct : ConstantTime isa (finK (P := paramsT) md 160).pre
    (finK (P := paramsT) md 160).pub sha256Finalize :=
  VG.Taint.constantTime (A := sseTaint) (Proof.MdStream.X86.Finalize.τ₀ paramsT 160)
    (fun _ _ h₁ h₂ hp => Proof.MdStream.X86.Finalize.agree₀ (Proof.Sha256.X86.Stream.dimsT cmpT) h₁ h₂ hp) (by taint_decide)

/-- The streaming functions made with the SHA-NI compression function. Its checks of the code are one kernel
evaluation (`taint_decide_all`). -/
def stream : Sha256Stream := by
  refine {
    suffix := "_shani",
    upd := sha256Update,
    fin := sha256Finalize,
    updOK := Proof.Sha256.X86.Stream.update_of callee update_ct,
    finOK := Proof.Sha256.X86.Stream.finalize_of callee finalize_ct,
    updSp := NoSp.of_all ?_,
    finSp := NoSp.of_all ?_,
    updSU := ?_,
    finSU := ?_ }
  taint_decide_all

materialize_code sha256HInit := (sha256M stream cmpN cmpC cmpT).hmacInit
materialize_code sha256HFinalize := (sha256M stream cmpN cmpC cmpT).hmacFin
materialize_code sha256HIterate := (sha256M stream cmpN cmpC cmpT).iterate
materialize_code sha256HPbkdf2 := (pbkdf2Fns stream cmpN cmpC cmpT).pbkdf2
materialize_code sha224HInit := (sha224M stream cmpN cmpC cmpT).hmacInit
materialize_code sha224HFinalize := (sha224M stream cmpN cmpC cmpT).hmacFin
materialize_code sha224HIterate := (sha224M stream cmpN cmpC cmpT).iterate
materialize_code sha224HPbkdf2 := (pbkdf2Fns224 stream cmpN cmpC cmpT).pbkdf2

abbrev sha224Finalize := Impl.Sha256.X86.Stream.finalize224 cmpN cmpC cmpT
materialize_code sha224Finalize

/-- What the cleanup needs of SHA-224's `finalize` with a stub of the compression
function that takes the table's address. -/
theorem finalize224_side :
    X86.Scrub.scrubFSide (Impl.StackScratch.X86.withStackScratch 184 4
      (Impl.Sha256.X86.Stream.finalize224 "" (.block []) cmpT)) [] (20 + 184) = true := by
  lit_decide

theorem finalize224_ct : ConstantTime isa
    (Proof.MdStream.X86.finKD (P := { Impl.Sha256.X86.Stream.params224 with tbl := cmpT }) Proof.Sha256.md 160 28).pre
    (Proof.MdStream.X86.finKD (P := { Impl.Sha256.X86.Stream.params224 with tbl := cmpT }) Proof.Sha256.md 160 28).pub sha224Finalize :=
  VG.Taint.constantTime (A := sseTaint) (Proof.MdStream.X86.Finalize.τ₀D { Impl.Sha256.X86.Stream.params224 with tbl := cmpT } 160 28)
    (fun _ _ h₁ h₂ hp => Proof.MdStream.X86.Finalize.agree₀D ⟨Proof.Sha256.X86.Stream.dims224.B, Proof.Sha256.X86.Stream.dims224.N,
      Proof.Sha256.X86.Stream.dims224.L, Proof.Sha256.X86.Stream.dims224.so, Proof.Sha256.X86.Stream.dims224.S⟩ (by decide) h₁ h₂ hp)
    (by taint_decide)

materialize_code digestCode := Impl.MdStream.X86.Digest.digest (Proof.Pbkdf2.Stream.X86.sha256H stream)

materialize_code digest224Code := Impl.MdStream.X86.Digest.digest (Proof.Pbkdf2.Stream.X86.sha224H stream)

materialize_code hmacInitCode := Impl.Hmac.X86.Fn.sha256InitBody (sha256M stream cmpN cmpC cmpT) (pbkdf2Fns stream cmpN cmpC cmpT)

materialize_code hmacInit224Code := Impl.Hmac.X86.Fn.sha256InitBody (sha224M stream cmpN cmpC cmpT) (pbkdf2Fns224 stream cmpN cmpC cmpT)

/-- What the cleanups of `vg_sha256_digest`, `vg_sha224_digest`,
`vg_hmac_sha256_init` and `vg_hmac_sha224_init` with this implementation need of
their code: the residue analyses, evaluated here once, together, as they
analyse the same compression function. -/
theorem sels :
    (VG.X86.Scrub.SelScrub (48 + Impl.MdStream.X86.Digest.dframe (Proof.Pbkdf2.Stream.X86.sha256H stream)) 0
      (48 + Impl.MdStream.X86.Digest.dframe (Proof.Pbkdf2.Stream.X86.sha256H stream)) Impl.MdStream.X86.Digest.selWords
      (Impl.MdStream.X86.Digest.digest (Proof.Pbkdf2.Stream.X86.sha256H stream))) ∧
    (VG.X86.Scrub.SelScrub (48 + Impl.MdStream.X86.Digest.dframe (Proof.Pbkdf2.Stream.X86.sha224H stream)) 0
      (48 + Impl.MdStream.X86.Digest.dframe (Proof.Pbkdf2.Stream.X86.sha224H stream)) Impl.MdStream.X86.Digest.selWords
      (Impl.MdStream.X86.Digest.digest (Proof.Pbkdf2.Stream.X86.sha224H stream))) ∧
    (VG.X86.Scrub.SelScrub 1700 0 1700 Impl.Hmac.X86.Fn.sha256InitWords
      (Impl.Hmac.X86.Fn.sha256InitBody (sha256M stream cmpN cmpC cmpT) (pbkdf2Fns stream cmpN cmpC cmpT))) ∧
    (VG.X86.Scrub.SelScrub 1700 0 1700 Impl.Hmac.X86.Fn.sha256InitWords
      (Impl.Hmac.X86.Fn.sha256InitBody (sha224M stream cmpN cmpC cmpT) (pbkdf2Fns224 stream cmpN cmpC cmpT))) := by
  taint_decide_ct_all

/-- The backend. Its checks of the code (`spSafe`, `NoSp`, the stack) are one kernel
evaluation (`taint_decide_all`), which evaluates the compression function they all
contain once. -/
def variant : Proof.Sha256.X86.Variants.Backend := by
  refine {
    cmpN := cmpN,
    cmpC := cmpC,
    tbl := cmpT,
    cmp := Proof.Sha256.X86.ShaNi.compress_verified,
    cmpSp := Proof.Sha256.X86.ShaNi.compress_nosp,
    cmpStack := Proof.Sha256.X86.ShaNi.compress_stack,
    stream := stream,
    features := ["sha", "ssse3"],
    update := show Proof.Sha256.X86.Variants.StreamFn Spec.Sha256.updateApi (Impl.StackScratch.X86.withStackScratch 188 5 sha256Update) (20 + 188) from
      { verified := Proof.Sha256.X86.Shared.update_frame stream.updOK ?_
          ?_
        spSafe := Code.all_of_allInstrs ?_
        post := Proof.Sha256.X86.Variants.updateOut _
        scrub := Proof.Sha256.X86.Variants.update_scrub stream.upd ?_ stream.updSU },
    finalize := show Proof.Sha256.X86.Variants.StreamFn Spec.Sha256.finalizeApi (Impl.StackScratch.X86.withStackScratch 184 4 sha256Finalize) (20 + 184) from
      { verified := Proof.Sha256.X86.Shared.finalize_frame stream.finOK ?_
          ?_
        spSafe := Code.all_of_allInstrs ?_
        post := Proof.Sha256.X86.Variants.finalizeOut _
        scrub := Proof.Sha256.X86.Variants.finalize_scrub stream.fin ?_ stream.finSU },
    finalize224 := show Proof.Sha256.X86.Variants.StreamFn Spec.Sha256.finalize224Api (Impl.StackScratch.X86.withStackScratch 184 4 sha224Finalize) (20 + 184) from
      { verified := Proof.Sha256.X86.Shared.finalize224_frame
          (Proof.Sha256.X86.Stream.finalize224_of callee finalize224_ct)
          ?_ ?_
        spSafe := Code.all_of_allInstrs ?_
        post := Proof.Sha256.X86.Variants.finalize224Out _
        scrub := Proof.Sha256.X86.Variants.finalize224_scrubT cmpN cmpC _ ?_ Proof.Sha256.X86.ShaNi.compress_stack
          finalize224_side },
    cmpScrub := ?_,
    updScrub := ?_,
    finScrub := ?_,
    initSp := Code.all_of_allInstrs ?_,
    finSp := Code.all_of_allInstrs ?_,
    iterSp := Code.all_of_allInstrs ?_,
    pbkdf2Sp := Code.all_of_allInstrs ?_,
    initNoSp := NoSp.of_all ?_,
    initStack := ?_,
    finalizeNoSp := NoSp.of_all ?_,
    finalizeStack := ?_,
    iterNoSp := NoSp.of_all ?_,
    iterStack := ?_,
    init224Sp := Code.all_of_allInstrs ?_,
    fin224Sp := Code.all_of_allInstrs ?_,
    iter224Sp := Code.all_of_allInstrs ?_,
    pbkdf2_224Sp := Code.all_of_allInstrs ?_,
    init224NoSp := NoSp.of_all ?_,
    init224Stack := ?_,
    finalize224NoSp := NoSp.of_all ?_,
    finalize224Stack := ?_,
    iter224NoSp := NoSp.of_all ?_,
    iter224Stack := ?_,
    digestSel := sels.1,
    digest224Sel := sels.2.1,
    hmacInitSel := sels.2.2.1,
    hmacInit224Sel := sels.2.2.2 }
  taint_decide_all

end VG.Proof.Variants.Sha256.X86.ShaNi
