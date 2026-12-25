module

public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Hashes.Sha256
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.StreamFramed
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Cold
import VerifiedGarbage.Proof.Framework.EntryBranch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.OmegaLit
import VerifiedGarbage.Proof.Framework.RegSetOrder
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TaintBatch
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Masked
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Registration
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
import VerifiedGarbage.Proof.Framework.X86_64.StackScratchWipe
import VerifiedGarbage.Proof.Hmac.AnyKey
import VerifiedGarbage.Proof.Hmac.Common
import VerifiedGarbage.Proof.Hmac.Generic.Implies
import VerifiedGarbage.Proof.MdStream.X86_64.Words
import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.AnyKeyEntry
import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.PadW
import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Words
import VerifiedGarbage.Proof.Pbkdf2.Scratch
import VerifiedGarbage.Proof.Sha256.StateMem
import VerifiedGarbage.Proof.Sha512.X86_64.Wide
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Hashes.Sha256Scrub
public meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Hashes.Sha256
public meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.StreamFramed
public meta import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Proof.Framework.AddrArith
public meta import VerifiedGarbage.Proof.Framework.Cold
public meta import VerifiedGarbage.Proof.Framework.EntryBranch
public meta import VerifiedGarbage.Proof.Framework.Offset
public meta import VerifiedGarbage.Proof.Framework.OffsetBelow
public meta import VerifiedGarbage.Proof.Framework.OmegaLit
public meta import VerifiedGarbage.Proof.Framework.RegSetOrder
public meta import VerifiedGarbage.Proof.Framework.RegionsSub
public meta import VerifiedGarbage.Proof.Framework.TaintBatch
public meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
public meta import VerifiedGarbage.Proof.Framework.X86_64.Frame
public meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public meta import VerifiedGarbage.Proof.Framework.X86_64.Masked
public meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
public meta import VerifiedGarbage.Proof.Framework.X86_64.Registration
public meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
public meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
public meta import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
public meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratchWipe
public meta import VerifiedGarbage.Proof.Hmac.AnyKey
public meta import VerifiedGarbage.Proof.Hmac.Common
public meta import VerifiedGarbage.Proof.Hmac.Generic.Implies
public meta import VerifiedGarbage.Proof.MdStream.X86_64.Words
public meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.AnyKeyEntry
public meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.PadW
public meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Words
public meta import VerifiedGarbage.Proof.Pbkdf2.Scratch
public meta import VerifiedGarbage.Proof.Sha256.StateMem
public meta import VerifiedGarbage.Proof.Sha512.X86_64.Wide
public meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Hashes.Sha256Scrub

/-!
# SHA-256 on x86-64 with the SHA extensions: the variant's code and proofs

The variant `VG.Variants.MdHash.X86_64.Sha256ShaNi.variant`
(`Variants/MdHash/X86_64/Sha256ShaNi.lean`), with the proofs its interface
asks for.
-/

@[expose] public section

namespace VG.Proof.Variants.MdHash.X86_64.Sha256ShaNi

/-- The compression function with the SHA extensions. -/
def compress : Proof.Sha256.X86_64.Compress where
  callee := .shani
  ok := Proof.Sha256.X86_64.Stream.shani_ok
  okS := Proof.Sha256.X86_64.Stream.calleeS Proof.Sha256.X86_64.Stream.shani_ok
    Proof.Sha256.X86_64.Stream.shani_verified0
  mxcsr := by decide +kernel
  spSafe := Code.all_of_spTest (by lit_decide)
  level := .sse
  side := by lit_decide
  suffix := "_shani"
  features := ["sha", "ssse3"]

section Scrub

open Proof.Pbkdf2.Md.X86_64 Proof.Pbkdf2.Md.X86_64.Sha256 VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64

/-! ## The functions with the working space this compression function uses

The compression function uses no scratch space: `update`, `finalize` and
`digest` give it none (`Sha256.updFnS`). -/

abbrev updF : StreamFn := updFnS compress (.inl rfl) Proof.Sha256.X86_64.Stream.shani_verified0
abbrev finF : StreamFn := finFnS compress (.inl rfl) Proof.Sha256.X86_64.Stream.shani_verified0
abbrev digF : StreamFn := digFnS compress (.inl rfl) Proof.Sha256.X86_64.Stream.shani_verified0
abbrev fin224F : StreamFn := Sha224.finFnS compress (.inl rfl) Proof.Sha256.X86_64.Stream.shani_verified0
abbrev dig224F : StreamFn := Sha224.digFnS compress (.inl rfl) Proof.Sha256.X86_64.Stream.shani_verified0

/-! ## Without secret residue

Each function, followed by its cleanup (`StreamFnS.scrubbed`): what the cleanup
needs of its code, evaluated here once, the runs of granules of its stack
that the residue analysis (`X86_64.RTaint`) finds may hold secrets, and its
other conditions (`X86_64.Scrub.SelScrub`). -/

theorem update_post0 : PostOut updF.contract updF.retBits := (updOutS compress (.inl rfl) Proof.Sha256.X86_64.Stream.shani_verified0)

/-- `update`'s code in a frame with a record. -/
abbrev updateFr : StreamFn := StreamFn.framed updF _ update_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem finalize_post0 : PostOut finF.contract finF.retBits := (finOutS compress (.inl rfl) Proof.Sha256.X86_64.Stream.shani_verified0)

/-- `finalize`'s code in a frame with a record. -/
abbrev finalizeFr : StreamFn := StreamFn.framed finF _ finalize_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem digest_post0 : PostOut digF.contract digF.retBits := (digOutS compress (.inl rfl) Proof.Sha256.X86_64.Stream.shani_verified0)

/-- `digest`'s code in a frame with a record. -/
abbrev digestFr : StreamFn := StreamFn.framed digF _ digest_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem finalize224_post0 : PostOut fin224F.contract fin224F.retBits := (Sha224.finOutS compress (.inl rfl) Proof.Sha256.X86_64.Stream.shani_verified0)

/-- `finalize224`'s code in a frame with a record. -/
abbrev finalize224Fr : StreamFn := StreamFn.framed fin224F _ finalize224_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem digest224_post0 : PostOut dig224F.contract dig224F.retBits := (Sha224.digOutS compress (.inl rfl) Proof.Sha256.X86_64.Stream.shani_verified0)

/-- `digest224`'s code in a frame with a record. -/
abbrev digest224Fr : StreamFn := StreamFn.framed dig224F _ digest224_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

/-- The functions' code without their records never writes `rbp`. -/
theorem stream_fp :
    VG.X86_64.noFp updF.code = true ∧
    VG.X86_64.noFp finF.code = true ∧
    VG.X86_64.noFp digF.code = true ∧
    VG.X86_64.noFp fin224F.code = true ∧
    VG.X86_64.noFp dig224F.code = true := by
  lit_decide

/-- The other conditions of the functions' cleanups: in one declaration, so that the kernel walks the
code they share once. -/
theorem stream_sides :
    VG.X86_64.Scrub.scrubSideF updateFr.code updateFr.stack updateFr.retBits .sse true
      (Impl.Scrub.X86_64.runKs []) (Impl.Scrub.X86_64.chunksA updateFr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF finalizeFr.code finalizeFr.stack finalizeFr.retBits .sse true
      (Impl.Scrub.X86_64.runKs []) (Impl.Scrub.X86_64.chunksA finalizeFr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF digestFr.code digestFr.stack digestFr.retBits .sse true
      (Impl.Scrub.X86_64.runKs []) (Impl.Scrub.X86_64.chunksA digestFr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF finalize224Fr.code finalize224Fr.stack finalize224Fr.retBits .sse true
      (Impl.Scrub.X86_64.runKs []) (Impl.Scrub.X86_64.chunksA finalize224Fr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF digest224Fr.code digest224Fr.stack digest224Fr.retBits .sse true
      (Impl.Scrub.X86_64.runKs []) (Impl.Scrub.X86_64.chunksA digest224Fr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [])) [] = true := by
  lit_decide

theorem update_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init updF.api.sig updF.stack []) updF.code h).any
      (VG.X86_64.RScrub.resOkB · updF.stack (Impl.Scrub.X86_64.runKs [])
        (Impl.Scrub.X86_64.chunksA updF.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [] (by taint_decide_lit)

def update : Proof.Pbkdf2.Md.X86_64.StreamFnS updateFr.api :=
  ⟨updateFr, StreamFn.framed_post updF _ update_post0 _ (hsat := _), ⟨.sse, [], stream_sides.1, framed_codeFpSafe stream_fp.1⟩,
  StreamFn.framed_res updF _ _ _ _ _ _ _ _ _ _ [] update_ok (by lit_decide), rfl, rfl⟩
theorem finalize_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init finF.api.sig finF.stack []) finF.code h).any
      (VG.X86_64.RScrub.resOkB · finF.stack (Impl.Scrub.X86_64.runKs [])
        (Impl.Scrub.X86_64.chunksA finF.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [] (by taint_decide_lit)

def finalize : Proof.Pbkdf2.Md.X86_64.StreamFnS finalizeFr.api :=
  ⟨finalizeFr, StreamFn.framed_post finF _ finalize_post0 _ (hsat := _), ⟨.sse, [], stream_sides.2.1, framed_codeFpSafe stream_fp.2.1⟩,
  StreamFn.framed_res finF _ _ _ _ _ _ _ _ _ _ [] finalize_ok (by lit_decide), rfl, rfl⟩
theorem digest_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init digF.api.sig digF.stack []) digF.code h).any
      (VG.X86_64.RScrub.resOkB · digF.stack (Impl.Scrub.X86_64.runKs [])
        (Impl.Scrub.X86_64.chunksA digF.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [] (by taint_decide_lit)

def digest : Proof.Pbkdf2.Md.X86_64.StreamFnS digestFr.api :=
  ⟨digestFr, StreamFn.framed_post digF _ digest_post0 _ (hsat := _), ⟨.sse, [], stream_sides.2.2.1, framed_codeFpSafe stream_fp.2.2.1⟩,
  StreamFn.framed_res digF _ _ _ _ _ _ _ _ _ _ [] digest_ok (by lit_decide), rfl, rfl⟩

/-! SHA-224's `finalize` and `digest`, with the same compression function. -/

theorem finalize224_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init fin224F.api.sig fin224F.stack []) fin224F.code h).any
      (VG.X86_64.RScrub.resOkB · fin224F.stack (Impl.Scrub.X86_64.runKs [])
        (Impl.Scrub.X86_64.chunksA fin224F.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [] (by taint_decide_lit)

def finalize224 : Proof.Pbkdf2.Md.X86_64.StreamFnS finalize224Fr.api :=
  ⟨finalize224Fr, StreamFn.framed_post fin224F _ finalize224_post0 _ (hsat := _), ⟨.sse, [], stream_sides.2.2.2.1, framed_codeFpSafe stream_fp.2.2.2.1⟩,
  StreamFn.framed_res fin224F _ _ _ _ _ _ _ _ _ _ [] finalize224_ok (by lit_decide), rfl, rfl⟩
theorem digest224_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init dig224F.api.sig dig224F.stack []) dig224F.code h).any
      (VG.X86_64.RScrub.resOkB · dig224F.stack (Impl.Scrub.X86_64.runKs [])
        (Impl.Scrub.X86_64.chunksA dig224F.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [] (by taint_decide_lit)

def digest224 : Proof.Pbkdf2.Md.X86_64.StreamFnS digest224Fr.api :=
  ⟨digest224Fr, StreamFn.framed_post dig224F _ digest224_post0 _ (hsat := _), ⟨.sse, [], stream_sides.2.2.2.2, framed_codeFpSafe stream_fp.2.2.2.2⟩,
  StreamFn.framed_res dig224F _ _ _ _ _ _ _ _ _ _ [] digest224_ok (by lit_decide), rfl, rfl⟩

end Scrub

def variant : Proof.Pbkdf2.Md.X86_64.MdHash :=
  Proof.Pbkdf2.Md.X86_64.Sha256.variant compress

/-- The streaming functions made with this compression function, with their
cleanup, for its registration file. -/
def streams : Proof.Pbkdf2.Md.X86_64.StreamFns Spec.Sha256.updateApi Spec.Sha256.finalizeApi Spec.Sha256.digest256Api :=
  ⟨variant.suffix, update, finalize, digest⟩

/-- SHA-224 with this compression function, its `finalize` and `digest`
without secret residue. -/
def variant224 : Proof.Pbkdf2.Md.X86_64.MdHash :=
  Proof.Pbkdf2.Md.X86_64.Sha224.variant compress

/-- SHA-224's `finalize` and one-shot `digest` with this compression function,
with their cleanup, for its registration file. -/
def streams224 : Proof.Pbkdf2.Md.X86_64.StreamFns2 Spec.Sha256.finalize224Api Spec.Sha256.digest224Api :=
  ⟨variant224.suffix, finalize224, digest224⟩

/-- The same of HMAC's `finalize`s. -/
theorem fin_sides :
    VG.X86_64.Scrub.scrubSideG
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H) .r8 variant.H.hmacFin)
      (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H) ((Spec.Hmac.finalizeSig variant.I.S).retBits 64) .sse true
      (Impl.Scrub.X86_64.runKs [(112, 3)]) (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H))
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(112, 3)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideG
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H) .r8 variant224.H.hmacFin)
      (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H) ((Spec.Hmac.finalizeSig variant224.I.S).retBits 64) .sse true
      (Impl.Scrub.X86_64.runKs [(112, 3)]) (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H))
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(112, 3)])) [] = true := by
  lit_decide

theorem fin_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init variant.I.finalizeApi.sig (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H) [])
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H) .r8 variant.H.hmacFin) h).any
      (VG.X86_64.RScrub.resOkB · (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H) (Impl.Scrub.X86_64.runKs [(112, 3)])
        (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H))) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(112, 3)] (by taint_decide_lit)

/-- HMAC's `finalize` over `variant`, with what its cleanup needs. -/
def fin : Proof.Pbkdf2.Md.X86_64.FinImpl := ⟨variant, by decide, ⟨.sse, [(112, 3)], fin_ok, fin_sides.1⟩,
    by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)), by decide⟩

theorem fin224_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init variant224.I.finalizeApi.sig (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H) [])
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H) .r8 variant224.H.hmacFin) h).any
      (VG.X86_64.RScrub.resOkB · (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H) (Impl.Scrub.X86_64.runKs [(112, 3)])
        (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H))) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(112, 3)] (by taint_decide_lit)

/-- HMAC's `finalize` over `variant224`, with what its cleanup needs. -/
def fin224 : Proof.Pbkdf2.Md.X86_64.FinImpl := ⟨variant224, by decide, ⟨.sse, [(112, 3)], fin224_ok, fin_sides.2⟩,
    by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)), by decide⟩

end VG.Proof.Variants.MdHash.X86_64.Sha256ShaNi
