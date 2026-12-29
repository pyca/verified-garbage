module

public import VerifiedGarbage.Proof.Ffdh.X86_64.ExpImpl
import VerifiedGarbage.Proof.Framework.X86_64.ScrubFillG
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Ffdh.X86_64.Ifma.CT
import VerifiedGarbage.Proof.Bignum.X86_64.Template
import VerifiedGarbage.Proof.Ffdh.X86_64.Ifma.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ExpImpl
meta import VerifiedGarbage.Proof.Ffdh.X86_64.Ifma.CT
meta import VerifiedGarbage.Proof.Bignum.X86_64.Template
meta import VerifiedGarbage.Proof.Ffdh.X86_64.Ifma.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ConvLit
meta import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ConvLit

/-!
# FFDH's exponentiation with AVX512_IFMA on x86-64

`Ifma.code` (`Proof/Ffdh/X86_64/Ifma/`): one lane of `CrtIfma`'s
exponentiation for the 2048-, 3072- and 4096-bit groups, else `Crt.expLoop`.
-/

@[expose] public section

namespace VG.Proof.Variants.FfdhExp.X86_64.Ifma

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Rsa.X86_64 VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum.X86_64 VG.Proof.Ffdh.X86_64
open VG.Proof.Bignum.X86_64 (inlineOk_seqs inline_seqs inline_of_noCalls map_inline_of_noCalls)

theorem ifma_ctX (M : Mont) : ExpCTL (Proof.Ffdh.X86_64.Ifma.expL M) sX sXl :=
  Proof.Ffdh.X86_64.Ifma.expL_ct M (by decide) ⟨_, by taint_decide⟩ ⟨_, by taint_decide⟩ (by taint_decide)
    (by taint_decide)

theorem ok_seq {a b : Prog isa} (ha : a.InlineOk = true) (hb : b.InlineOk = true) :
    (Code.seq a b).InlineOk = true := (k_seq a b).trans (by rw [ha, hb]; rfl)

theorem ok_ite {c : Cond} {a b : Prog isa} (ha : a.InlineOk = true) (hb : b.InlineOk = true) :
    (Code.ite c a b).InlineOk = true := (k_ite c a b).trans (by rw [ha, hb]; rfl)

theorem in_seq {p : Instr → Bool} {a b : Prog isa} (ha : a.allInstrs p = true) (hb : b.allInstrs p = true) :
    (Code.seq a b).allInstrs p = true := (i_seq p a b).trans (by rw [ha, hb]; rfl)

theorem in_ite {p : Instr → Bool} {c : Cond} {a b : Prog isa} (ha : a.allInstrs p = true)
    (hb : b.allInstrs p = true) : (Code.ite c a b).allInstrs p = true := (i_ite p c a b).trans (by rw [ha, hb]; rfl)

/-- What the callers' templates need of a layout's code, decided for its slots. -/
def LOk (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) (sp sl : Nat) : Prop :=
  (VG.Impl.Ffdh.X86_64.Ifma.exp l sp sl).all Code.noCalls = true ∧
    (Code.block (VG.Impl.Ffdh.X86_64.Ifma.fits l sl) : Prog isa).InlineOk = true ∧
    (seqs (VG.Impl.Ffdh.X86_64.Ifma.exp l sp sl)).InlineOk = true ∧
    (Code.block (VG.Impl.Ffdh.X86_64.Ifma.fits l sl) : Prog isa).allInstrs (fun i => !isa.writesSp i) = true ∧
    (seqs (VG.Impl.Ffdh.X86_64.Ifma.exp l sp sl)).allInstrs (fun i => !isa.writesSp i) = true ∧
    ctlOk (Code.block (VG.Impl.Ffdh.X86_64.Ifma.fits l sl) : Prog isa) = true ∧
    ctlOk (seqs (VG.Impl.Ffdh.X86_64.Ifma.exp l sp sl)) = true ∧
    (Code.block (VG.Impl.Ffdh.X86_64.Ifma.fits l sl) : Prog isa).allInstrs (fun i => !Taint.clobbers i .rbp) = true ∧
    (seqs (VG.Impl.Ffdh.X86_64.Ifma.exp l sp sl)).allInstrs (fun i => !Taint.clobbers i .rbp) = true

/-- `Ifma.exp l sp sl`, unfolded: a statement the kernel evaluates names the
vector code `vec l`, so that it is read from its literal
(`Proof/Ffdh/X86_64/Ifma/Lit.lean`). -/
local macro "expU% " l:term:max sp:term:max sl:term:max : term =>
  `((([Code.block (VG.Impl.Ffdh.X86_64.Ifma.head $l $sl)] : List (Prog isa)) ++ CrtIfma.region $l 0 $sp $sl ++
    ([Code.block (VG.Impl.Ffdh.X86_64.Ifma.bases $l), VG.Impl.Ffdh.X86_64.Ifma.vec $l] : List (Prog isa)) ++
    CrtIfma.result $l 0 ++ ([Code.block (VG.Impl.Ffdh.X86_64.Ifma.tail $l)] : List (Prog isa))))

/-- `LOk`, from what the kernel evaluates of a layout's code: the tests of its
instructions in one walk, with one match for each instruction
(`Proof/Framework/X86_64/InstrBits.lean`). -/
theorem LOk.of_bits {l : VG.Impl.Rsa.X86_64.CrtIfma.Lay} {sp sl : Nat}
    (h : (expU% l sp sl).all Code.noCalls = true ∧
      (Code.block (VG.Impl.Ffdh.X86_64.Ifma.fits l sl) : Prog isa).InlineOkB (bMx + bSp + bFp) = true ∧
      (seqs (expU% l sp sl)).InlineOkB (bMx + bSp + bFp) = true) : LOk l sp sl :=
  ⟨h.1, Code.inlineOk_of_B h.2.1, Code.inlineOk_of_B h.2.2,
    Code.sp_of_bits rfl (Code.allInstrs_of_inlineOkB h.2.1), Code.sp_of_bits rfl (Code.allInstrs_of_inlineOkB h.2.2),
    ctlOk_of_noLoad (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkB h.2.1)),
    ctlOk_of_noLoad (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkB h.2.2)),
    Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkB h.2.1), Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkB h.2.2)⟩

/-- The tests of the three layouts' code, in one declaration. -/
theorem loks :
    ((expU% PubIfma.pay2048 sX sXl).all Code.noCalls = true ∧
      (Code.block (VG.Impl.Ffdh.X86_64.Ifma.fits PubIfma.pay2048 sXl) : Prog isa).InlineOkB (bMx + bSp + bFp) = true ∧
      (seqs (expU% PubIfma.pay2048 sX sXl)).InlineOkB (bMx + bSp + bFp) = true) ∧
    ((expU% PubIfma.pay3072 sX sXl).all Code.noCalls = true ∧
      (Code.block (VG.Impl.Ffdh.X86_64.Ifma.fits PubIfma.pay3072 sXl) : Prog isa).InlineOkB (bMx + bSp + bFp) = true ∧
      (seqs (expU% PubIfma.pay3072 sX sXl)).InlineOkB (bMx + bSp + bFp) = true) ∧
    ((expU% PubIfma.pay4096 sX sXl).all Code.noCalls = true ∧
      (Code.block (VG.Impl.Ffdh.X86_64.Ifma.fits PubIfma.pay4096 sXl) : Prog isa).InlineOkB (bMx + bSp + bFp) = true ∧
      (seqs (expU% PubIfma.pay4096 sX sXl)).InlineOkB (bMx + bSp + bFp) = true) := by
  lit_decide

theorem lok2048X : LOk PubIfma.pay2048 sX sXl := .of_bits loks.1
theorem lok3072X : LOk PubIfma.pay3072 sX sXl := .of_bits loks.2.1
theorem lok4096X : LOk PubIfma.pay4096 sX sXl := .of_bits loks.2.2

theorem lok {sp sl : Nat} (hs : ExpSlots sp sl) :
    LOk PubIfma.pay2048 sp sl ∧ LOk PubIfma.pay3072 sp sl ∧ LOk PubIfma.pay4096 sp sl := by
  obtain ⟨rfl, rfl⟩ := hs
  exact ⟨lok2048X, lok3072X, lok4096X⟩

/-- The vector code of each layout, by the names that have literals. -/
def vec2048C : Prog isa := VG.Impl.Ffdh.X86_64.Ifma.vecC PubIfma.pay2048
def vec3072C : Prog isa := VG.Impl.Ffdh.X86_64.Ifma.vecC PubIfma.pay3072
def vec4096C : Prog isa := VG.Impl.Ffdh.X86_64.Ifma.vecC PubIfma.pay4096

materialize_code vec2048C
materialize_code vec3072C
materialize_code vec4096C

/-- Each layout's vector code calls only its multiplication, which can be
inlined (`Code.InlineOk`). -/
theorem vecs_ok : (VG.Impl.Ffdh.X86_64.Ifma.vecC PubIfma.pay2048).InlineOk = true ∧
    (VG.Impl.Ffdh.X86_64.Ifma.vecC PubIfma.pay3072).InlineOk = true ∧
    (VG.Impl.Ffdh.X86_64.Ifma.vecC PubIfma.pay4096).InlineOk = true := by
  change vec2048C.InlineOk = true ∧ vec3072C.InlineOk = true ∧ vec4096C.InlineOk = true
  lit_decide

/-- `vecC` inlines to `vec`. -/
theorem vecC_inline (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) :
    (VG.Impl.Ffdh.X86_64.Ifma.vecC l).inline = VG.Impl.Ffdh.X86_64.Ifma.vec l := by
  have hs : @List.map (Code Instr Cond) (Prog isa) (@Code.inline Instr Cond)
      ((List.range l.nl).flatMap (CrtIfma.select l)) = (List.range l.nl).flatMap (CrtIfma.select l) :=
    map_inline_of_noCalls (List.all_eq_true.mpr fun c hc => by
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.mp hc
      exact List.all_eq_true.mp (show (CrtIfma.select l p).all Code.noCalls = true from rfl) c hc)
  unfold VG.Impl.Ffdh.X86_64.Ifma.vecC VG.Impl.Ffdh.X86_64.Ifma.vec VG.Impl.Ffdh.X86_64.Ifma.withVzu
    CrtIfma.expLoop CrtIfma.convTab CrtIfma.convTabBody CrtIfma.window PubIfma.ammCall
  simp only [Code.inline, inline_seqs, List.map_append, List.map_cons, List.map_nil, hs]

/-- `arrLoop` with its conversion called inlines to `arrLoop`. -/
private theorem arrLoopC_inline (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) :
    (CrtIfma.arrLoop l 0 (CrtIfma.to52Call l)).inline = CrtIfma.arrLoop l 0 := by kernel_rfl

private theorem region_inline {l : VG.Impl.Rsa.X86_64.CrtIfma.Lay} {sp sl : Nat}
    (h : (CrtIfma.region l 0 sp sl).all Code.noCalls = true) :
    (CrtIfma.region l 0 sp sl (CrtIfma.to52Call l)).map Code.inline = CrtIfma.region l 0 sp sl := by
  unfold CrtIfma.region at h ⊢
  simp only [List.all_append, Bool.and_eq_true] at h
  simp only [List.map_append]
  rw [map_inline_of_noCalls h.1.1.1.1.1, map_inline_of_noCalls h.1.1.1.2, map_inline_of_noCalls h.1.1.2,
    map_inline_of_noCalls h.1.2, map_inline_of_noCalls h.2, List.map_cons, List.map_nil, arrLoopC_inline l]

private theorem callHead_inline {n : String} : ∀ {cs : List (Prog isa)}, cs.all Code.noCalls = true →
    (VG.Impl.Ffdh.X86_64.Ifma.callHead n cs).map Code.inline = cs
  | [], _ => rfl
  | c :: cs, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    exact congrArg (c :: ·) (map_inline_of_noCalls h.2)

private def ConversionsFree (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) : Prop :=
  (CrtIfma.arrLoop l 0 (CrtIfma.to52Call l)).InlineOk = true ∧
  ((CrtIfma.result l 0).headD (.block [])).allInstrs Instr.rspFree = true

private theorem conversions_free : ConversionsFree PubIfma.pay2048 ∧
    ConversionsFree PubIfma.pay3072 ∧ ConversionsFree PubIfma.pay4096 := by
  unfold ConversionsFree
  lit_decide

private theorem region_ok {l : VG.Impl.Rsa.X86_64.CrtIfma.Lay} (hf : ConversionsFree l) {sp sl : Nat}
    (hk : (CrtIfma.region l 0 sp sl).all Code.InlineOk = true) :
    (CrtIfma.region l 0 sp sl (CrtIfma.to52Call l)).all Code.InlineOk = true := by
  unfold CrtIfma.region at hk ⊢
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at hk ⊢
  exact ⟨⟨⟨⟨⟨hk.1.1.1.1.1, hf.1⟩, hk.1.1.1.2⟩, hk.1.1.2⟩, hk.1.2⟩, hk.2⟩

private theorem callHead_ok {n : String} : ∀ {cs : List (Prog isa)},
    (cs.headD (.block [])).allInstrs Instr.rspFree = true → cs.all Code.noCalls = true →
    cs.all Code.InlineOk = true → (VG.Impl.Ffdh.X86_64.Ifma.callHead n cs).all Code.InlineOk = true
  | [], _, _, _ => rfl
  | c :: cs, hr, hn, hk => by
    rw [List.all_cons, Bool.and_eq_true] at hn hk
    rw [VG.Impl.Ffdh.X86_64.Ifma.callHead, List.all_cons, Bool.and_eq_true]
    exact ⟨by change (c.noCalls && c.allInstrs Instr.rspFree) = true; rw [Bool.and_eq_true]; exact ⟨hn.1, hr⟩, hk.2⟩

/-- `expC` inlines to `exp`. -/
theorem expC_inline {l : VG.Impl.Rsa.X86_64.CrtIfma.Lay} {sp sl : Nat} 
    (h : (VG.Impl.Ffdh.X86_64.Ifma.exp l sp sl).all Code.noCalls = true) :
    @List.map (Code Instr Cond) (Prog isa) (@Code.inline Instr Cond) (VG.Impl.Ffdh.X86_64.Ifma.expC l sp sl) =
      VG.Impl.Ffdh.X86_64.Ifma.exp l sp sl := by
  unfold VG.Impl.Ffdh.X86_64.Ifma.exp at h ⊢
  unfold VG.Impl.Ffdh.X86_64.Ifma.expC
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at h
  simp only [List.map_append, List.map_cons, List.map_nil, Code.inline, region_inline h.1.1.1.2,
    callHead_inline h.1.2]
  rw [show @Code.inline Instr Cond (VG.Impl.Ffdh.X86_64.Ifma.vecC l) = _ from vecC_inline l]

/-- `expC` can be inlined where `exp` can and its vector code can. -/
private theorem expC_inlineOk {l : VG.Impl.Rsa.X86_64.CrtIfma.Lay} {sp sl : Nat} 
    (h : (VG.Impl.Ffdh.X86_64.Ifma.exp l sp sl).all Code.noCalls = true)
    (hk : (seqs (VG.Impl.Ffdh.X86_64.Ifma.exp l sp sl)).InlineOk = true)
    (hv : (VG.Impl.Ffdh.X86_64.Ifma.vecC l).InlineOk = true) (hf : ConversionsFree l) :
    (seqs (VG.Impl.Ffdh.X86_64.Ifma.expC l sp sl)).InlineOk = true := by
  rw [inlineOk_seqs] at hk ⊢
  unfold VG.Impl.Ffdh.X86_64.Ifma.exp at h hk
  unfold VG.Impl.Ffdh.X86_64.Ifma.expC
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at h hk ⊢
  refine ⟨⟨⟨⟨hk.1.1.1.1, region_ok hf hk.1.1.1.2⟩, hk.1.1.2.1, hv⟩,
    callHead_ok hf.2 h.1.2 hk.1.2⟩, hk.2⟩

theorem code_eq (mul : Nat → Nat → Nat → Prog isa) (sp sl : Nat) :
    VG.Impl.Ffdh.X86_64.Ifma.code mul sp sl =
      [.seq (.block (VG.Impl.Ffdh.X86_64.Ifma.fits PubIfma.pay2048 sl))
        (.ite .e (seqs (VG.Impl.Ffdh.X86_64.Ifma.exp PubIfma.pay2048 sp sl))
          (.seq (.block (VG.Impl.Ffdh.X86_64.Ifma.fits PubIfma.pay3072 sl))
            (.ite .e (seqs (VG.Impl.Ffdh.X86_64.Ifma.exp PubIfma.pay3072 sp sl))
              (.seq (.block (VG.Impl.Ffdh.X86_64.Ifma.fits PubIfma.pay4096 sl))
                (.ite .e (seqs (VG.Impl.Ffdh.X86_64.Ifma.exp PubIfma.pay4096 sp sl))
                  (seqs (Crt.expLoop mul Crt.tabSelect sp sl)))))))] := rfl

theorem codeC_eq (mul : Nat → Nat → Nat → Prog isa) (sp sl : Nat) :
    VG.Impl.Ffdh.X86_64.Ifma.codeC mul sp sl =
      [.seq (.block (VG.Impl.Ffdh.X86_64.Ifma.fits PubIfma.pay2048 sl))
        (.ite .e (seqs (VG.Impl.Ffdh.X86_64.Ifma.expC PubIfma.pay2048 sp sl))
          (.seq (.block (VG.Impl.Ffdh.X86_64.Ifma.fits PubIfma.pay3072 sl))
            (.ite .e (seqs (VG.Impl.Ffdh.X86_64.Ifma.expC PubIfma.pay3072 sp sl))
              (.seq (.block (VG.Impl.Ffdh.X86_64.Ifma.fits PubIfma.pay4096 sl))
                (.ite .e (seqs (VG.Impl.Ffdh.X86_64.Ifma.expC PubIfma.pay4096 sp sl))
                  (seqs (Crt.expLoop mul (Crt.tabSelectS .call) sp sl)))))))] := rfl

theorem ifma_inline (mul : Nat → Nat → Nat → Prog isa) (sp sl : Nat) (hs : ExpSlots sp sl) :
    @List.map (Code Instr Cond) (Prog isa) (@Code.inline Instr Cond) (VG.Impl.Ffdh.X86_64.Ifma.codeC mul sp sl) =
      VG.Impl.Ffdh.X86_64.Ifma.code (fun o a b => (mul o a b).inline) sp sl := by
  have hb := ExpImpl.base.inline mul sp sl hs
  simp only [ExpImpl.base] at hb
  obtain ⟨a, b, c⟩ := lok hs
  rw [codeC_eq, code_eq]
  simp only [List.map_cons, List.map_nil, Code.inline, inline_seqs, hb, expC_inline a.1,
    expC_inline b.1, expC_inline c.1]

theorem ifma_inlineOk (mul : Nat → Nat → Nat → Prog isa) (hm : ∀ o a b, (mul o a b).InlineOk = true)
    (sp sl : Nat) (hs : ExpSlots sp sl) : (VG.Impl.Ffdh.X86_64.Ifma.codeC mul sp sl).all Code.InlineOk = true := by
  have hb := ExpImpl.base.inlineOk mul hm sp sl hs
  simp only [ExpImpl.base] at hb
  obtain ⟨a, b, c⟩ := lok hs
  rw [codeC_eq, List.all_cons, List.all_nil, Bool.and_true]
  exact ok_seq a.2.1 (ok_ite (expC_inlineOk a.1 a.2.2.1 vecs_ok.1 conversions_free.1) (ok_seq b.2.1
    (ok_ite (expC_inlineOk b.1 b.2.2.1 vecs_ok.2.1 conversions_free.2.1) (ok_seq c.2.1
      (ok_ite (expC_inlineOk c.1 c.2.2.1 vecs_ok.2.2 conversions_free.2.2) ((inlineOk_seqs _).trans hb))))))

theorem ifma_spSafe (mul : Nat → Nat → Nat → Prog isa)
    (hm : ∀ o a b, (mul o a b).allInstrs (fun i => !isa.writesSp i) = true) (sp sl : Nat) (hs : ExpSlots sp sl) :
    (VG.Impl.Ffdh.X86_64.Ifma.code mul sp sl).all (fun c => c.allInstrs (fun i => !isa.writesSp i)) = true := by
  have hb := ExpImpl.base.spSafe mul hm sp sl hs
  simp only [ExpImpl.base] at hb
  obtain ⟨a, b, c⟩ := lok hs
  rw [code_eq, List.all_cons, List.all_nil, Bool.and_true]
  exact in_seq a.2.2.2.1 (in_ite a.2.2.2.2.1 (in_seq b.2.2.2.1 (in_ite b.2.2.2.2.1 (in_seq c.2.2.2.1
    (in_ite c.2.2.2.2.1 ((all_seqs _ _).trans hb))))))

theorem ifma_ctl (mul : Nat → Nat → Nat → Prog isa)
    (hm : ∀ o a b, (mul o a b).allInstrs (fun i => !loadsMxcsr i) = true) (sp sl : Nat) (hs : ExpSlots sp sl) :
    (VG.Impl.Ffdh.X86_64.Ifma.code mul sp sl).all ctlOk = true := by
  have hb := ExpImpl.base.ctl mul hm sp sl hs
  simp only [ExpImpl.base] at hb
  obtain ⟨a, b, c⟩ := lok hs
  rw [code_eq, List.all_cons, List.all_nil, Bool.and_true]
  exact ctlOk_seq_of a.2.2.2.2.2.1 (ctlOk_ite_of a.2.2.2.2.2.2.1 (ctlOk_seq_of b.2.2.2.2.2.1
    (ctlOk_ite_of b.2.2.2.2.2.2.1 (ctlOk_seq_of c.2.2.2.2.2.1 (ctlOk_ite_of c.2.2.2.2.2.2.1 (ctlOk_seqs_of hb))))))

theorem ifma_fp (mul : Nat → Nat → Nat → Prog isa)
    (hm : ∀ o a b, (mul o a b).allInstrs (fun i => !Taint.clobbers i .rbp) = true) (sp sl : Nat) (hs : ExpSlots sp sl) :
    (VG.Impl.Ffdh.X86_64.Ifma.code mul sp sl).all (fun c => c.allInstrs (fun i => !Taint.clobbers i .rbp)) = true := by
  have hb := ExpImpl.base.fp mul hm sp sl hs
  simp only [ExpImpl.base] at hb
  obtain ⟨a, b, c⟩ := lok hs
  rw [code_eq, List.all_cons, List.all_nil, Bool.and_true]
  exact in_seq a.2.2.2.2.2.2.2.1 (in_ite a.2.2.2.2.2.2.2.2 (in_seq b.2.2.2.2.2.2.2.1 (in_ite b.2.2.2.2.2.2.2.2
    (in_seq c.2.2.2.2.2.2.2.1 (in_ite c.2.2.2.2.2.2.2.2 ((all_seqs _ _).trans hb))))))

private theorem ifma_fill (mul : Nat → Nat → Nat → Prog isa) (k : Nat)
    (hm : ∀ o a b, X86_64.Scrub.calleeSide (mul o a b) k 8 = true) (sp sl : Nat) :
    List.Forall₂ (X86_64.Scrub.FillG k (fun _ => 8)) (VG.Impl.Ffdh.X86_64.Ifma.codeC stubMM sp sl)
      (VG.Impl.Ffdh.X86_64.Ifma.codeC mul sp sl) := by
  rw [codeC_eq, codeC_eq]
  unfold Crt.expLoop Crt.expLoopS Crt.expWin Crt.tabBuild Crt.tabBuildN
  fill_gen

private theorem ifma_stubX : (VG.Impl.Ffdh.X86_64.Ifma.codeC stubMM sX sXl).all
    (fun a => X86_64.Scrub.stubCalleeG a Impl.Scrub.X86_64.VecLevel.evex.level (fun _ => 8) 8) = true := by
  unfold VG.Impl.Ffdh.X86_64.Ifma.codeC VG.Impl.Ffdh.X86_64.Ifma.expC
  rw [show VG.Impl.Ffdh.X86_64.Ifma.vecC PubIfma.pay2048 = vec2048C from rfl,
    show VG.Impl.Ffdh.X86_64.Ifma.vecC PubIfma.pay3072 = vec3072C from rfl,
    show VG.Impl.Ffdh.X86_64.Ifma.vecC PubIfma.pay4096 = vec4096C from rfl]
  lit_decide

theorem ifma_side (mul : Nat → Nat → Nat → Prog isa) (k : Nat) (hk : Impl.Scrub.X86_64.VecLevel.evex.level ≤ k)
    (hm : ∀ o a b, X86_64.Scrub.calleeSide (mul o a b) k 8 = true) (sp sl : Nat) (hs : ExpSlots sp sl) :
    ∀ c ∈ VG.Impl.Ffdh.X86_64.Ifma.codeC mul sp sl, X86_64.Scrub.calleeSide c k 8 = true := by
  refine X86_64.Scrub.calleeSide_of_forall₂ (ifma_fill mul k hm sp sl) hk ?_
  obtain ⟨rfl, rfl⟩ := hs
  exact ifma_stubX

def variant : ExpImpl where
  code := VG.Impl.Ffdh.X86_64.Ifma.codeC
  codeI := VG.Impl.Ffdh.X86_64.Ifma.code
  E := Proof.Ffdh.X86_64.Ifma.expL
  code_eq _ := rfl
  inline := ifma_inline
  inlineOk := ifma_inlineOk
  spSafe := ifma_spSafe
  ctl := ifma_ctl
  fp := ifma_fp
  ctX := ifma_ctX
  level := .evex
  side := ifma_side
  suffix := "_ifma"
  features := ["avx", "avx512f", "avx512ifma", "avx512vl"]

end VG.Proof.Variants.FfdhExp.X86_64.Ifma
