module

public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Hashes.Sha512
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.StreamFramed
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Hashes.Sha512Scrub
import VerifiedGarbage.Proof.Sha512.X86_64.Rolled.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
public meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Hashes.Sha512
public meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.StreamFramed
public meta import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Hashes.Sha512Scrub
public meta import VerifiedGarbage.Proof.Sha512.X86_64.Rolled.Lit
public meta import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# SHA-384, SHA-512, SHA-512/224 and SHA-512/256 on x86-64 with the scalar compression function, without secret residue

Their streaming and one-shot functions with this compression function,
scrubbed: the variants `sha384`, `sha512`, `sha512_224` and `sha512_256` of
`Proof/Variants/MdHash/X86_64.lean` with it take their functions from here.
-/

@[expose] public section

namespace VG.Proof.Variants.MdHash.X86_64.Sha512

abbrev compress : Proof.Sha512.X86_64.Compress := Proof.Sha512.X86_64.Compress.scalar

section Scrub

open Proof.Pbkdf2.Md.X86_64 Proof.Pbkdf2.Md.X86_64.Sha512 VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64

/-! ## The functions with the working space this compression function uses

The compression function uses 192 bytes of scratch space: the streaming and
one-shot functions give it only those (`Sha512.updFnS`). -/

abbrev updF : StreamFn := updFnS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS
abbrev finF : StreamFn := finFnCallS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS
abbrev digF : StreamFn := digFnS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS
abbrev fin384F : StreamFn := fin384FnS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS
abbrev dig384F : StreamFn := dig384FnS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS
abbrev fin512_256F : StreamFn := fin512_256FnS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS
abbrev dig512_256F : StreamFn := dig512_256FnS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS
abbrev fin512_224F : StreamFn := fin512_224FnS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS
abbrev dig512_224F : StreamFn := dig512_224FnS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS

/-! ## Without secret residue

Each function, followed by its cleanup (`StreamFnS.scrubbed`): what the cleanup
needs of its code, evaluated here once, the runs of granules of its stack
that the residue analysis (`X86_64.RTaint`) finds may hold secrets, and its
other conditions (`X86_64.Scrub.SelScrub`). -/

theorem update_post0 : PostOut updF.contract updF.retBits := (updOutS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS)

/-- `update`'s code in a frame with a record. -/
abbrev updateFr : StreamFn := StreamFn.framed updF _ update_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem finalize_post0 : PostOut finF.contract finF.retBits := (finOutCallS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS)

/-- `finalize`'s code in a frame with a record. -/
abbrev finalizeFr : StreamFn := StreamFn.framed finF _ finalize_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem digest_post0 : PostOut digF.contract digF.retBits := (digOutS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS)

/-- `digest`'s code in a frame with a record. -/
abbrev digestFr : StreamFn := StreamFn.framed digF _ digest_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem finalize384_post0 : PostOut fin384F.contract fin384F.retBits := (fin384OutS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS)

/-- `finalize384`'s code in a frame with a record. -/
abbrev finalize384Fr : StreamFn := StreamFn.framed fin384F _ finalize384_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem digest384_post0 : PostOut dig384F.contract dig384F.retBits := (dig384OutS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS)

/-- `digest384`'s code in a frame with a record. -/
abbrev digest384Fr : StreamFn := StreamFn.framed dig384F _ digest384_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem finalize512_256_post0 : PostOut fin512_256F.contract fin512_256F.retBits := (fin512_256OutS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS)

/-- `finalize512_256`'s code in a frame with a record. -/
abbrev finalize512_256Fr : StreamFn := StreamFn.framed fin512_256F _ finalize512_256_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem digest512_256_post0 : PostOut dig512_256F.contract dig512_256F.retBits := (dig512_256OutS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS)

/-- `digest512_256`'s code in a frame with a record. -/
abbrev digest512_256Fr : StreamFn := StreamFn.framed dig512_256F _ digest512_256_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem finalize512_224_post0 : PostOut fin512_224F.contract fin512_224F.retBits := (fin512_224OutS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS)

/-- `finalize512_224`'s code in a frame with a record. -/
abbrev finalize512_224Fr : StreamFn := StreamFn.framed fin512_224F _ finalize512_224_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem digest512_224_post0 : PostOut dig512_224F.contract dig512_224F.retBits := (dig512_224OutS compress (.inr rfl) Proof.Sha512.X86_64.Stream.scalar_okS)

/-- `digest512_224`'s code in a frame with a record. -/
abbrev digest512_224Fr : StreamFn := StreamFn.framed dig512_224F _ digest512_224_post0 (by lit_decide)
  (hsat := by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

/-- The functions' code without their records never writes `rbp`. -/
theorem stream_fp :
    VG.X86_64.noFp updF.code = true ∧
    VG.X86_64.noFp finF.code = true ∧
    VG.X86_64.noFp digF.code = true ∧
    VG.X86_64.noFp fin384F.code = true ∧
    VG.X86_64.noFp dig384F.code = true ∧
    VG.X86_64.noFp fin512_256F.code = true ∧
    VG.X86_64.noFp dig512_256F.code = true ∧
    VG.X86_64.noFp fin512_224F.code = true ∧
    VG.X86_64.noFp dig512_224F.code = true := by
  lit_decide

/-- The other conditions of the functions' cleanups: in one declaration, so that the kernel walks the
code they share once. -/
theorem stream_sides :
    VG.X86_64.Scrub.scrubSideF updateFr.code updateFr.stack updateFr.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(8, 9)]) (Impl.Scrub.X86_64.chunksA updateFr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(8, 9)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF finalizeFr.code finalizeFr.stack finalizeFr.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(16, 9)]) (Impl.Scrub.X86_64.chunksA finalizeFr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(16, 9)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF digestFr.code digestFr.stack digestFr.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(200, 9)]) (Impl.Scrub.X86_64.chunksA digestFr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(200, 9)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF finalize384Fr.code finalize384Fr.stack finalize384Fr.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(8, 9)]) (Impl.Scrub.X86_64.chunksA finalize384Fr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(8, 9)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF digest384Fr.code digest384Fr.stack digest384Fr.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(200, 9)]) (Impl.Scrub.X86_64.chunksA digest384Fr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(200, 9)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF finalize512_256Fr.code finalize512_256Fr.stack finalize512_256Fr.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(8, 9)]) (Impl.Scrub.X86_64.chunksA finalize512_256Fr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(8, 9)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF digest512_256Fr.code digest512_256Fr.stack digest512_256Fr.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(200, 9)]) (Impl.Scrub.X86_64.chunksA digest512_256Fr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(200, 9)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF finalize512_224Fr.code finalize512_224Fr.stack finalize512_224Fr.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(8, 9)]) (Impl.Scrub.X86_64.chunksA finalize512_224Fr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(8, 9)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideF digest512_224Fr.code digest512_224Fr.stack digest512_224Fr.retBits .sse true
      (Impl.Scrub.X86_64.runKs [(200, 9)]) (Impl.Scrub.X86_64.chunksA digest512_224Fr.stack)
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(200, 9)])) [] = true := by
  lit_decide

theorem update_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init updF.api.sig updF.stack []) updF.code h).any
      (VG.X86_64.RScrub.resOkB · updF.stack (Impl.Scrub.X86_64.runKs [(8, 9)])
        (Impl.Scrub.X86_64.chunksA updF.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(8, 9)] (by taint_decide_lit)

def update : Proof.Pbkdf2.Md.X86_64.StreamFnS updateFr.api :=
  ⟨updateFr, StreamFn.framed_post updF _ update_post0 _ (hsat := _), ⟨.sse, [(8, 9)], stream_sides.1, framed_codeFpSafe stream_fp.1⟩,
  StreamFn.framed_res updF _ _ _ _ _ _ _ _ _ _ [(8, 9)] update_ok (by lit_decide), rfl, rfl⟩

theorem finalize_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init finF.api.sig finF.stack []) finF.code h).any
      (VG.X86_64.RScrub.resOkB · finF.stack (Impl.Scrub.X86_64.runKs [(16, 9)])
        (Impl.Scrub.X86_64.chunksA finF.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(16, 9)] (by taint_decide_lit)

def finalize : Proof.Pbkdf2.Md.X86_64.StreamFnS finalizeFr.api :=
  ⟨finalizeFr, StreamFn.framed_post finF _ finalize_post0 _ (hsat := _), ⟨.sse, [(16, 9)], stream_sides.2.1, framed_codeFpSafe stream_fp.2.1⟩,
  StreamFn.framed_res finF _ _ _ _ _ _ _ _ _ _ [(16, 9)] finalize_ok (by lit_decide), rfl, rfl⟩

theorem digest_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init digF.api.sig digF.stack []) digF.code h).any
      (VG.X86_64.RScrub.resOkB · digF.stack (Impl.Scrub.X86_64.runKs [(200, 9)])
        (Impl.Scrub.X86_64.chunksA digF.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(200, 9)] (by taint_decide_lit)

def digest : Proof.Pbkdf2.Md.X86_64.StreamFnS digestFr.api :=
  ⟨digestFr, StreamFn.framed_post digF _ digest_post0 _ (hsat := _), ⟨.sse, [(200, 9)], stream_sides.2.2.1, framed_codeFpSafe stream_fp.2.2.1⟩,
  StreamFn.framed_res digF _ _ _ _ _ _ _ _ _ _ [(200, 9)] digest_ok (by lit_decide), rfl, rfl⟩

theorem finalize384_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init fin384F.api.sig fin384F.stack []) fin384F.code h).any
      (VG.X86_64.RScrub.resOkB · fin384F.stack (Impl.Scrub.X86_64.runKs [(8, 9)])
        (Impl.Scrub.X86_64.chunksA fin384F.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(8, 9)] (by taint_decide_lit)

def finalize384 : Proof.Pbkdf2.Md.X86_64.StreamFnS finalize384Fr.api :=
  ⟨finalize384Fr, StreamFn.framed_post fin384F _ finalize384_post0 _ (hsat := _), ⟨.sse, [(8, 9)], stream_sides.2.2.2.1, framed_codeFpSafe stream_fp.2.2.2.1⟩,
  StreamFn.framed_res fin384F _ _ _ _ _ _ _ _ _ _ [(8, 9)] finalize384_ok (by lit_decide), rfl, rfl⟩

theorem digest384_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init dig384F.api.sig dig384F.stack []) dig384F.code h).any
      (VG.X86_64.RScrub.resOkB · dig384F.stack (Impl.Scrub.X86_64.runKs [(200, 9)])
        (Impl.Scrub.X86_64.chunksA dig384F.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(200, 9)] (by taint_decide_lit)

def digest384 : Proof.Pbkdf2.Md.X86_64.StreamFnS digest384Fr.api :=
  ⟨digest384Fr, StreamFn.framed_post dig384F _ digest384_post0 _ (hsat := _), ⟨.sse, [(200, 9)], stream_sides.2.2.2.2.1, framed_codeFpSafe stream_fp.2.2.2.2.1⟩,
  StreamFn.framed_res dig384F _ _ _ _ _ _ _ _ _ _ [(200, 9)] digest384_ok (by lit_decide), rfl, rfl⟩

theorem finalize512_256_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init fin512_256F.api.sig fin512_256F.stack []) fin512_256F.code h).any
      (VG.X86_64.RScrub.resOkB · fin512_256F.stack (Impl.Scrub.X86_64.runKs [(8, 9)])
        (Impl.Scrub.X86_64.chunksA fin512_256F.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(8, 9)] (by taint_decide_lit)

def finalize512_256 : Proof.Pbkdf2.Md.X86_64.StreamFnS finalize512_256Fr.api :=
  ⟨finalize512_256Fr, StreamFn.framed_post fin512_256F _ finalize512_256_post0 _ (hsat := _), ⟨.sse, [(8, 9)], stream_sides.2.2.2.2.2.1, framed_codeFpSafe stream_fp.2.2.2.2.2.1⟩,
  StreamFn.framed_res fin512_256F _ _ _ _ _ _ _ _ _ _ [(8, 9)] finalize512_256_ok (by lit_decide), rfl, rfl⟩

theorem digest512_256_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init dig512_256F.api.sig dig512_256F.stack []) dig512_256F.code h).any
      (VG.X86_64.RScrub.resOkB · dig512_256F.stack (Impl.Scrub.X86_64.runKs [(200, 9)])
        (Impl.Scrub.X86_64.chunksA dig512_256F.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(200, 9)] (by taint_decide_lit)

def digest512_256 : Proof.Pbkdf2.Md.X86_64.StreamFnS digest512_256Fr.api :=
  ⟨digest512_256Fr, StreamFn.framed_post dig512_256F _ digest512_256_post0 _ (hsat := _), ⟨.sse, [(200, 9)], stream_sides.2.2.2.2.2.2.1, framed_codeFpSafe stream_fp.2.2.2.2.2.2.1⟩,
  StreamFn.framed_res dig512_256F _ _ _ _ _ _ _ _ _ _ [(200, 9)] digest512_256_ok (by lit_decide), rfl, rfl⟩

theorem finalize512_224_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init fin512_224F.api.sig fin512_224F.stack []) fin512_224F.code h).any
      (VG.X86_64.RScrub.resOkB · fin512_224F.stack (Impl.Scrub.X86_64.runKs [(8, 9)])
        (Impl.Scrub.X86_64.chunksA fin512_224F.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(8, 9)] (by taint_decide_lit)

def finalize512_224 : Proof.Pbkdf2.Md.X86_64.StreamFnS finalize512_224Fr.api :=
  ⟨finalize512_224Fr, StreamFn.framed_post fin512_224F _ finalize512_224_post0 _ (hsat := _), ⟨.sse, [(8, 9)], stream_sides.2.2.2.2.2.2.2.1, framed_codeFpSafe stream_fp.2.2.2.2.2.2.2.1⟩,
  StreamFn.framed_res fin512_224F _ _ _ _ _ _ _ _ _ _ [(8, 9)] finalize512_224_ok (by lit_decide), rfl, rfl⟩

theorem digest512_224_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init dig512_224F.api.sig dig512_224F.stack []) dig512_224F.code h).any
      (VG.X86_64.RScrub.resOkB · dig512_224F.stack (Impl.Scrub.X86_64.runKs [(200, 9)])
        (Impl.Scrub.X86_64.chunksA dig512_224F.stack)) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(200, 9)] (by taint_decide_lit)

def digest512_224 : Proof.Pbkdf2.Md.X86_64.StreamFnS digest512_224Fr.api :=
  ⟨digest512_224Fr, StreamFn.framed_post dig512_224F _ digest512_224_post0 _ (hsat := _), ⟨.sse, [(200, 9)], stream_sides.2.2.2.2.2.2.2.2, framed_codeFpSafe stream_fp.2.2.2.2.2.2.2.2⟩,
  StreamFn.framed_res dig512_224F _ _ _ _ _ _ _ _ _ _ [(200, 9)] digest512_224_ok (by lit_decide), rfl, rfl⟩

end Scrub

/-- SHA-384 with this compression function. -/
def variant384 : Proof.Pbkdf2.Md.X86_64.MdHash :=
  Proof.Pbkdf2.Md.X86_64.Sha512.sha384 compress

/-- SHA-384's `finalize` and one-shot `digest` with this compression function,
with their cleanup, for its registration file. -/
def streams384 : Proof.Pbkdf2.Md.X86_64.StreamFns2 Spec.Sha512.finalize384Api Spec.Sha512.digest384Api :=
  ⟨variant384.suffix, finalize384, digest384⟩

/-- SHA-512 with this compression function. -/
def variant512 : Proof.Pbkdf2.Md.X86_64.MdHash :=
  Proof.Pbkdf2.Md.X86_64.Sha512.sha512 compress

/-- The streaming `update` and `finalize`, and SHA-512's one-shot `digest`, made
with this compression function, with their cleanup, for its registration file.
Ed25519's key-pair generation calls the digest's code as the internal
`vg_sha512_digest<suffix>_core`. -/
def streams512 : Proof.Pbkdf2.Md.X86_64.StreamFns Spec.Sha512.updateApi Spec.Sha512.finalizeApi Spec.Sha512.digest512Api :=
  ⟨variant512.suffix, update, finalize, digest⟩

/-- SHA-512/224 with this compression function. -/
def variant512_224 : Proof.Pbkdf2.Md.X86_64.MdHash :=
  Proof.Pbkdf2.Md.X86_64.Sha512.sha512_224 compress

/-- SHA-512/224's `finalize` and one-shot `digest` with this compression function,
with their cleanup, for its registration file. -/
def streams512_224 : Proof.Pbkdf2.Md.X86_64.StreamFns2 Spec.Sha512.finalize512_224Api Spec.Sha512.digest512_224Api :=
  ⟨variant512_224.suffix, finalize512_224, digest512_224⟩

/-- SHA-512/256 with this compression function. -/
def variant512_256 : Proof.Pbkdf2.Md.X86_64.MdHash :=
  Proof.Pbkdf2.Md.X86_64.Sha512.sha512_256 compress

/-- SHA-512/256's `finalize` and one-shot `digest` with this compression function,
with their cleanup, for its registration file. -/
def streams512_256 : Proof.Pbkdf2.Md.X86_64.StreamFns2 Spec.Sha512.finalize512_256Api Spec.Sha512.digest512_256Api :=
  ⟨variant512_256.suffix, finalize512_256, digest512_256⟩

/-- The same of HMAC's `finalize`s. -/
theorem fin_sides :
    VG.X86_64.Scrub.scrubSideG
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant384.H) .r8 variant384.H.hmacFin)
      (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant384.H) ((Spec.Hmac.finalizeSig variant384.I.S).retBits 64) .sse true
      (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)]) (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant384.H))
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideG
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant512.H) .r8 variant512.H.hmacFin)
      (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512.H) ((Spec.Hmac.finalizeSig variant512.I.S).retBits 64) .sse true
      (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)]) (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512.H))
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideG
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_224.H) .r8 variant512_224.H.hmacFin)
      (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_224.H) ((Spec.Hmac.finalizeSig variant512_224.I.S).retBits 64) .sse true
      (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)]) (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_224.H))
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)])) [] = true ∧
    VG.X86_64.Scrub.scrubSideG
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_256.H) .r8 variant512_256.H.hmacFin)
      (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_256.H) ((Spec.Hmac.finalizeSig variant512_256.I.S).retBits 64) .sse true
      (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)]) (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_256.H))
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)])) [] = true := by
  lit_decide

theorem fin384_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init variant384.I.finalizeApi.sig (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant384.H) [])
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant384.H) .r8 variant384.H.hmacFin) h).any
      (VG.X86_64.RScrub.resOkB · (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant384.H) (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)])
        (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant384.H))) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(16, 9), (304, 5)] (by taint_decide_lit)

/-- HMAC's `finalize` over `variant384`, with what its cleanup needs. -/
def fin384 : Proof.Pbkdf2.Md.X86_64.FinImpl := ⟨variant384, by decide, ⟨.sse, [(16, 9), (304, 5)], fin384_ok, fin_sides.1⟩,
    by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)), by decide⟩

theorem fin512_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init variant512.I.finalizeApi.sig (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512.H) [])
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant512.H) .r8 variant512.H.hmacFin) h).any
      (VG.X86_64.RScrub.resOkB · (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512.H) (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)])
        (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512.H))) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(16, 9), (304, 5)] (by taint_decide_lit)

/-- HMAC's `finalize` over `variant512`, with what its cleanup needs. -/
def fin512 : Proof.Pbkdf2.Md.X86_64.FinImpl := ⟨variant512, by decide, ⟨.sse, [(16, 9), (304, 5)], fin512_ok, fin_sides.2.1⟩,
    by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)), by decide⟩

theorem fin512_224_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init variant512_224.I.finalizeApi.sig (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_224.H) [])
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_224.H) .r8 variant512_224.H.hmacFin) h).any
      (VG.X86_64.RScrub.resOkB · (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_224.H) (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)])
        (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_224.H))) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(16, 9), (304, 5)] (by taint_decide_lit)

/-- HMAC's `finalize` over `variant512_224`, with what its cleanup needs. -/
def fin512_224 : Proof.Pbkdf2.Md.X86_64.FinImpl := ⟨variant512_224, by decide, ⟨.sse, [(16, 9), (304, 5)], fin512_224_ok, fin_sides.2.2.1⟩,
    by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)), by decide⟩

theorem fin512_256_ok : ∃ h : VG.Taint.Hint VG.X86_64.RTaint.FT,
    (VG.Taint.check VG.X86_64.RTaint.rtaint (VG.X86_64.RScrub.init variant512_256.I.finalizeApi.sig (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_256.H) [])
      (Impl.StackScratch.X86_64.withStackScratch (Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_256.H) .r8 variant512_256.H.hmacFin) h).any
      (VG.X86_64.RScrub.resOkB · (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_256.H) (Impl.Scrub.X86_64.runKs [(16, 9), (304, 5)])
        (Impl.Scrub.X86_64.chunksA (16 + Proof.Pbkdf2.Md.X86_64.hmacFrame variant512_256.H))) = true :=
  VG.X86_64.Scrub.SelScrub.ok_of [(16, 9), (304, 5)] (by taint_decide_lit)

/-- HMAC's `finalize` over `variant512_256`, with what its cleanup needs. -/
def fin512_256 : Proof.Pbkdf2.Md.X86_64.FinImpl := ⟨variant512_256, by decide, ⟨.sse, [(16, 9), (304, 5)], fin512_256_ok, fin_sides.2.2.2⟩,
    by exact VG.X86_64.sat_regs (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)), by decide⟩

end VG.Proof.Variants.MdHash.X86_64.Sha512
