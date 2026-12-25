module

public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Hashes.Sha256
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.StreamFramed
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Sha256.X86_64.Lit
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
public meta import VerifiedGarbage.Proof.Sha256.X86_64.Lit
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
# SHA-256 on x86-64: the scalar compression function: the variant's code and proofs

The variant `VG.Variants.MdHash.X86_64.Sha256.variant`
(`Variants/MdHash/X86_64/Sha256.lean`), with the proofs its interface asks
for.
-/

@[expose] public section

namespace VG.Proof.Variants.MdHash.X86_64.Sha256

/-- The scalar compression function. -/
def compress : Proof.Sha256.X86_64.Compress where
  callee := .scalar
  ok := Proof.Sha256.X86_64.Stream.scalar_ok
  okS := Proof.Sha256.X86_64.Stream.calleeS Proof.Sha256.X86_64.Stream.scalar_ok
    Proof.Sha256.X86_64.Stream.scalar_verified112
  mxcsr := by change Impl.Sha256.X86_64.compress.allInstrs _ = true; lit_decide
  spSafe := Code.all_of_spTest (by change Impl.Sha256.X86_64.compress.allInstrs _ = true; lit_decide)
  level := .sse
  side := by change X86_64.Scrub.calleeSide Impl.Sha256.X86_64.compress _ 0 = true; lit_decide
  suffix := ""
  features := []

section Scrub

open Proof.Pbkdf2.Md.X86_64 Proof.Pbkdf2.Md.X86_64.Sha256 VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64

/-! ## The functions with the working space this compression function uses

The compression function uses 112 bytes of scratch space: `update`,
`finalize` and `digest` give it only those (`Sha256.updFnS`). -/

abbrev updF0 : StreamFn := updFnS compress (.inr rfl) Proof.Sha256.X86_64.Stream.scalar_verified112
theorem updF0_post : PostOut updF0.contract updF0.retBits := updOutS compress (.inr rfl) Proof.Sha256.X86_64.Stream.scalar_verified112
/-- `updF0` in a frame with a record. -/
abbrev updF : StreamFn := updF0.framed (Spec.Sha256.updatePost 64) updF0_post (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))
abbrev finF0 : StreamFn := finFnS compress (.inr rfl) Proof.Sha256.X86_64.Stream.scalar_verified112
theorem finF0_post : PostOut finF0.contract finF0.retBits := finOutS compress (.inr rfl) Proof.Sha256.X86_64.Stream.scalar_verified112
/-- `finF0` in a frame with a record. -/
abbrev finF : StreamFn := finF0.framed (Spec.Sha256.finalizePost 64) finF0_post (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))
abbrev digF0 : StreamFn := digFnS compress (.inr rfl) Proof.Sha256.X86_64.Stream.scalar_verified112
theorem digF0_post : PostOut digF0.contract digF0.retBits := digOutS compress (.inr rfl) Proof.Sha256.X86_64.Stream.scalar_verified112
/-- `digF0` in a frame with a record. -/
abbrev digF : StreamFn := digF0.framed (Spec.Sha256.digestPost 32 Spec.Sha256.hash 64) digF0_post (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))
abbrev fin224F0 : StreamFn := Sha224.finFnS compress (.inr rfl) Proof.Sha256.X86_64.Stream.scalar_verified112
theorem fin224F0_post : PostOut fin224F0.contract fin224F0.retBits := Sha224.finOutS compress (.inr rfl) Proof.Sha256.X86_64.Stream.scalar_verified112
/-- `fin224F0` in a frame with a record. -/
abbrev fin224F : StreamFn := fin224F0.framed (Spec.Sha256.finalize224Post 64) fin224F0_post (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))
abbrev dig224F0 : StreamFn := Sha224.digFnS compress (.inr rfl) Proof.Sha256.X86_64.Stream.scalar_verified112
theorem dig224F0_post : PostOut dig224F0.contract dig224F0.retBits := Sha224.digOutS compress (.inr rfl) Proof.Sha256.X86_64.Stream.scalar_verified112
/-- `dig224F0` in a frame with a record. -/
abbrev dig224F : StreamFn := dig224F0.framed (Spec.Sha256.digestPost 28 Spec.Sha256.sha224 64) dig224F0_post (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

/-! ## Without secret residue

Each function, followed by its cleanup (`StreamFnS.scrubbed`): what the cleanup
needs of its code, evaluated here once, the runs of granules of its stack
that the residue analysis (`X86_64.RTaint`) finds may hold secrets, and its
other conditions (`X86_64.Scrub.SelScrub`). -/

/-- The functions' code without their records never writes `rbp`. -/
theorem stream_fp :
    VG.X86_64.noFp updF0.code = true ∧
    VG.X86_64.noFp finF0.code = true ∧
    VG.X86_64.noFp digF0.code = true ∧
    VG.X86_64.noFp fin224F0.code = true ∧
    VG.X86_64.noFp dig224F0.code = true := by
  lit_decide

/-- The other conditions of the functions' cleanups: in one declaration, so that the kernel walks the
code they share once. -/
theorem stream_sides :
    VG.X86_64.Scrub.scrubSideF updF.code updF.stack updF.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(8, 5)]) (Impl.Scrub.X86_64.chunksA updF.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(8, 5)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF finF.code finF.stack finF.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(16, 5)]) (Impl.Scrub.X86_64.chunksA finF.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(16, 5)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF digF.code digF.stack digF.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(104, 5)]) (Impl.Scrub.X86_64.chunksA digF.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(104, 5)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF fin224F.code fin224F.stack fin224F.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(8, 5)]) (Impl.Scrub.X86_64.chunksA fin224F.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(8, 5)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF dig224F.code dig224F.stack dig224F.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(104, 5)]) (Impl.Scrub.X86_64.chunksA dig224F.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(104, 5)])) [] = true := by
  lit_decide

theorem update_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init updF0.api.sig updF0.stack []) updF0.code h).any
      (VG.X86_64.RScrub.resOkB · updF0.stack (Impl.Scrub.X86_64.runKs [(8, 5)])
        (Impl.Scrub.X86_64.chunksA updF0.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(8, 5)] (by taint_decide_lit)

def update : Proof.Pbkdf2.Md.X86_64.StreamFnS updF.api := ⟨updF, (StreamFn.framed_post updF0 _ updF0_post _ (hsat := _)), ⟨.sse, [(8, 5)], stream_sides.1, framed_codeFpSafe stream_fp.1⟩,
  StreamFn.framed_res updF0 _ _ _ _ _ _ _ _ _ _ [(8, 5)] update_ok (by lit_decide), rfl, rfl⟩
theorem finalize_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init finF0.api.sig finF0.stack []) finF0.code h).any
      (VG.X86_64.RScrub.resOkB · finF0.stack (Impl.Scrub.X86_64.runKs [(16, 5)])
        (Impl.Scrub.X86_64.chunksA finF0.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(16, 5)] (by taint_decide_lit)

def finalize : Proof.Pbkdf2.Md.X86_64.StreamFnS finF.api := ⟨finF, (StreamFn.framed_post finF0 _ finF0_post _ (hsat := _)), ⟨.sse, [(16, 5)], stream_sides.2.1, framed_codeFpSafe stream_fp.2.1⟩,
  StreamFn.framed_res finF0 _ _ _ _ _ _ _ _ _ _ [(16, 5)] finalize_ok (by lit_decide), rfl, rfl⟩
theorem digest_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init digF0.api.sig digF0.stack []) digF0.code h).any
      (VG.X86_64.RScrub.resOkB · digF0.stack (Impl.Scrub.X86_64.runKs [(104, 5)])
        (Impl.Scrub.X86_64.chunksA digF0.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(104, 5)] (by taint_decide_lit)

def digest : Proof.Pbkdf2.Md.X86_64.StreamFnS digF.api := ⟨digF, (StreamFn.framed_post digF0 _ digF0_post _ (hsat := _)), ⟨.sse, [(104, 5)], stream_sides.2.2.1, framed_codeFpSafe stream_fp.2.2.1⟩,
  StreamFn.framed_res digF0 _ _ _ _ _ _ _ _ _ _ [(104, 5)] digest_ok (by lit_decide), rfl, rfl⟩

/-! SHA-224's `finalize` and `digest`, with the same compression function. -/

theorem finalize224_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init fin224F0.api.sig fin224F0.stack []) fin224F0.code h).any
      (VG.X86_64.RScrub.resOkB · fin224F0.stack (Impl.Scrub.X86_64.runKs [(8, 5)])
        (Impl.Scrub.X86_64.chunksA fin224F0.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(8, 5)] (by taint_decide_lit)

def finalize224 : Proof.Pbkdf2.Md.X86_64.StreamFnS fin224F.api := ⟨fin224F, (StreamFn.framed_post fin224F0 _ fin224F0_post _ (hsat := _)), ⟨.sse, [(8, 5)], stream_sides.2.2.2.1, framed_codeFpSafe stream_fp.2.2.2.1⟩,
  StreamFn.framed_res fin224F0 _ _ _ _ _ _ _ _ _ _ [(8, 5)] finalize224_ok (by lit_decide), rfl, rfl⟩
theorem digest224_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init dig224F0.api.sig dig224F0.stack []) dig224F0.code h).any
      (VG.X86_64.RScrub.resOkB · dig224F0.stack (Impl.Scrub.X86_64.runKs [(104, 5)])
        (Impl.Scrub.X86_64.chunksA dig224F0.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(104, 5)] (by taint_decide_lit)

def digest224 : Proof.Pbkdf2.Md.X86_64.StreamFnS dig224F.api := ⟨dig224F, (StreamFn.framed_post dig224F0 _ dig224F0_post _ (hsat := _)), ⟨.sse, [(104, 5)], stream_sides.2.2.2.2, framed_codeFpSafe stream_fp.2.2.2.2⟩,
  StreamFn.framed_res dig224F0 _ _ _ _ _ _ _ _ _ _ [(104, 5)] digest224_ok (by lit_decide), rfl, rfl⟩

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
    VG.X86_64.Scrub.scrubSideF
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H) .r8 variant.H.hmacFin)
      (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H) ((Spec.Hmac.finalizeSig variant.I.S).retBits 64) .sse true
      (Impl.Scrub.X86_64.runKs [(16, 5), (224, 3)]) (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H))
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(16, 5), (224, 3)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H) .r8 variant224.H.hmacFin)
      (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H) ((Spec.Hmac.finalizeSig variant224.I.S).retBits 64) .sse true
      (Impl.Scrub.X86_64.runKs [(16, 5), (224, 3)]) (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H))
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(16, 5), (224, 3)])) [] = true := by
  lit_decide

theorem fin_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init variant.I.finalizeApi.sig (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H) [])
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H) .r8 variant.H.hmacFin) h).any
      (VG.X86_64.RScrub.resOkB · (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H) (Impl.Scrub.X86_64.runKs [(16, 5), (224, 3)])
        (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant.H))) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(16, 5), (224, 3)] (by taint_decide_lit)

/-- HMAC's `finalize` over `variant`, with what its cleanup needs. -/
def fin : Proof.Pbkdf2.Md.X86_64.FinImpl := ⟨variant, by decide, ⟨.sse, [(16, 5), (224, 3)], fin_ok, fin_sides.1⟩,
    by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)), by decide⟩

theorem fin224_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init variant224.I.finalizeApi.sig (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H) [])
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H) .r8 variant224.H.hmacFin) h).any
      (VG.X86_64.RScrub.resOkB · (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H) (Impl.Scrub.X86_64.runKs [(16, 5), (224, 3)])
        (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant224.H))) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(16, 5), (224, 3)] (by taint_decide_lit)

/-- HMAC's `finalize` over `variant224`, with what its cleanup needs. -/
def fin224 : Proof.Pbkdf2.Md.X86_64.FinImpl := ⟨variant224, by decide, ⟨.sse, [(16, 5), (224, 3)], fin224_ok, fin_sides.2⟩,
    by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)), by decide⟩

end VG.Proof.Variants.MdHash.X86_64.Sha256
