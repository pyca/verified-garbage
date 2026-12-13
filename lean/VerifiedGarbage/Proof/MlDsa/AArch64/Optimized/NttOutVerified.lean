module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.NttTable
public import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InnerBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.OuterFrame
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TailBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Traversal
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.MlDsa.Contract
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Pro
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Layout
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MemoryBank
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MemoryOuterPass
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.SliceFrame
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TableWords
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TraversalCorrect
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlKem.AArch64.Common
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Ntt
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym

/-! ## MlDsa.AArch64.Optimized.NttTiming -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

/-- Only buffer and immutable-table addresses are public; all coefficients remain secret. -/
theorem staticNtt_ct : ConstantTime isa (fun _ => True)
    (Taint.AgreeS ["VG_MLDSA_NTT_EXPANDED"] (Taint.ofRegs [.x0])) staticNtt :=
  VG.Taint.constantTime (A := taintS ["VG_MLDSA_NTT_EXPANDED"]) (Taint.ofRegs [.x0])
    (fun _ _ _ _ h => h) (by taint_decide)

theorem outNtt_ct : ConstantTime isa (fun _ => True)
    (Taint.AgreeS ["VG_MLDSA_NTT_EXPANDED"] (Taint.ofRegs [.x0,.x1])) outNtt :=
  VG.Taint.constantTime (A := taintS ["VG_MLDSA_NTT_EXPANDED"]) (Taint.ofRegs [.x0,.x1])
    (fun _ _ _ _ h => h) (by taint_decide)

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ### `MlDsa.AArch64.Optimized.FiveLoop`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)

def fiveGprs : List Reg := [.x2,.x3,.x4,.x5,.x7,.x8,.x10]
def fiveAdvance : List Instr := [.addImm .x .x2 .x2 128,
  .addImm .x .x3 .x3 480,.addImm .x .x4 .x4 480,.addImm .x .x5 .x5 480,
  .addImm .x .x7 .x7 480,.addImm .x .x8 .x8 480,.subImm .x .x10 .x10 1]

structure FiveAdvancePost (s t : State) : Prop where
  out : t.gpr .x2=s.gpr .x2+128
  x3 : t.gpr .x3=s.gpr .x3+480
  x4 : t.gpr .x4=s.gpr .x4+480
  x5 : t.gpr .x5=s.gpr .x5+480
  x7 : t.gpr .x7=s.gpr .x7+480
  x8 : t.gpr .x8=s.gpr .x8+480
  counter : t.gpr .x10=s.gpr .x10-1
  mem : t.mem=s.mem

theorem fiveAdvance_ok (s : State) :
    WP isa (.block fiveAdvance) s fun t =>
      (FiveAdvancePost s t ∧ Keep fiveGprs s t) ∧ t.v=s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  unfold fiveAdvance
  arun
  constructor <;> rfl

private theorem root_inc (p : Addr) (u off : Nat) :
    (p+BitVec.ofNat 64 (480*u+off))+480=p+BitVec.ofNat 64 (480*(u+1)+off) := by
  rw [show 480*(u+1)+off=(480*u+off)+480 by omega_using []]
  rw [BitVec.ofNat_add (480*u+off) 480,BitVec.add_assoc]
  rfl

theorem FiveAdvancePost.pointers {s t : State} {p : Addr} {u : Nat}
    (h : FiveAdvancePost s t) (hp : FivePointers s p u) : FivePointers t p (u+1) := by
  constructor
  · intro gap
    have he : t.gpr (innerBase gap)=s.gpr (innerBase gap)+480 := by
      unfold innerBase
      split
      · exact h.x3
      · split
        · exact h.x4
        · exact h.x5
    rw [he,hp.inner,root_inc]
  · intro len
    have he : t.gpr (tailBase len)=s.gpr (tailBase len)+480 := by
      unfold tailBase
      split
      · exact h.x7
      · exact h.x8
    rw [he,hp.tail,root_inc]

def fivePassMem (m : Mem) (p : Addr) (zi zt : Nat → Nat → Nat → Nat → Int) : Nat → Mem
  | 0 => m
  | u+1 => let m' := fivePassMem m p zi zt u
      let p' := p+BitVec.ofNat 64 (128*u)
      writeBank (fiveValues (readBank m' p' 16) (zi u) (zt u)) p' 16 m'

theorem fiveLoop_ok {s : State} {p : Addr} {r : Region} {zi zt : Nat → Nat → Nat → Nat → Int}
    (hT : RootTable s.mem p zi zt) (hptr : FivePointers s p 0)
    (hq : ∀ e < 4, vword (s.v .v16) e = 8380417#32)
    (hc : s.gpr .x10=8) (htr : expandedRegion p ∈ s.rd++s.wr) (hr : r ∈ s.wr)
    (hsep : (expandedRegion p).Disjoint r)
    (hcontains : ∀ u < 8, ∀ i : Fin 8, r.Contains
      ((s.gpr .x2+BitVec.ofNat 64 (128*u))+BitVec.ofNat 64 (16*i.val)) 16) :
    WP isa (.loop (.block (fiveSliceCode ++ fiveAdvance)) (.nonzero .x .x10)) s fun t =>
      Keep fiveGprs s t ∧ Frame [r] s.mem t.mem ∧ FivePointers t p 8 ∧
      t.gpr .x2=s.gpr .x2+1024 ∧ (∀ e < 4, vword (t.v .v16) e = 8380417#32) ∧
      t.mem=fivePassMem s.mem (s.gpr .x2) zi zt 8 := by
  let I := fun u t => Keep fiveGprs s t ∧ Frame [r] s.mem t.mem ∧ FivePointers t p u ∧
    t.gpr .x2=s.gpr .x2+BitVec.ofNat 64 (128*u) ∧
    (∀ e < 4, vword (t.v .v16) e = 8380417#32) ∧ t.mem=fivePassMem s.mem (s.gpr .x2) zi zt u
  apply VG.Proof.MlDsa.AArch64.Arith.wp_countdown (N := 8) (by decide) (by decide) I ?_ ?_ hc
  · intro u hu t ht _
    rcases ht with ⟨hk,hf,hp,hout,hqt,hm⟩
    have hTt := hT.frame hf (by intro r' hr'; have he := List.mem_singleton.mp hr'; subst r'; exact hsep)
    have roots := hTt.roots hu hp (by simpa only [hk.rd,hk.wr] using htr) hqt
    have hlocal : ∀ i : Fin 8, r.Contains (t.gpr .x2+BitVec.ofNat 64 (16*i.val)) 16 := by
      intro i
      rw [hout]
      exact hcontains u hu i
    refine fiveSlice_ok roots.1 roots.2 ?_ ?_ fun t₁ ⟨v,hv,hv₁⟩ => ?_
    · intro i
      exact ⟨r,List.mem_append_right _ (by simpa only [hk.wr] using hr),hlocal i⟩
    · intro i
      exact ⟨r,by simpa only [hk.wr] using hr,hlocal i⟩
    · have hk₁ : Keep [] t t₁ := (hv.keep.trans hv₁.keep).mono
      have hp₁ : FivePointers t₁ p u := by
        refine ⟨?_,?_⟩
        · simpa only [hv₁.gpr,hv.gpr] using hp.inner
        · simpa only [hv₁.gpr,hv.gpr] using hp.tail
      have hf₁ : Frame [r] s.mem t₁.mem := by
        rw [hv₁.mem]
        exact writeBank_frame _ _ _ (by simp) hlocal hf
      have hq₁ : ∀ e < 4, vword (t₁.v .v16) e = 8380417#32 := by
        intro e he
        rw [hv₁.v,hv.get .v16 (by decide)]
        exact hqt e he
      refine WP.mono (fiveAdvance_ok t₁) fun t₂ ⟨⟨ha,hk₂⟩,hvec₂⟩ => ?_
      refine ⟨⟨((hk.trans hk₁).trans hk₂).mono,?_,?_,?_,?_,?_⟩,?_⟩
      · simpa only [ha.mem] using hf₁
      · exact ha.pointers hp₁
      · rw [ha.out,hk₁.get .x2,hout]
        rw [show 128*(u+1)=128*u+128 by omega_using [],BitVec.ofNat_add,BitVec.add_assoc]
        rfl
      · simpa only [hvec₂] using hq₁
      · rw [ha.mem,hv₁.mem]
        simp only [fiveSliceMem,hm,hout,fivePassMem]
      · rw [ha.counter,hk₁.get .x10]
        rfl
  · exact ⟨Keep.refl _ _,Frame.refl _ _,hptr,by simp,hq,rfl⟩

end VG.Proof.MlDsa.AArch64.Optimized

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlKem.AArch64 (mov)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

def fiveSetup : List Instr := [mov .x2 .x0,mov .x3 .x1,.addImm .x .x4 .x1 32,
  .addImm .x .x5 .x1 96,.addImm .x .x7 .x1 224,.addImm .x .x8 .x1 352,.movz .x .x10 8 0]

theorem fiveSetup_ok (s : State) : WP isa (.block fiveSetup) s fun t =>
    Keep fiveGprs s t ∧ t.mem=s.mem ∧ t.v=s.v ∧ t.gpr .x2=s.gpr .x0 ∧
      t.gpr .x10=8 ∧ FivePointers t (s.gpr .x1) 0 := by
  have run : WP isa (.block fiveSetup) s fun t =>
      ((t.gpr .x2=s.gpr .x0 ∧ t.gpr .x3=s.gpr .x1 ∧ t.gpr .x4=s.gpr .x1+32#64 ∧
        t.gpr .x5=s.gpr .x1+96#64 ∧ t.gpr .x7=s.gpr .x1+224#64 ∧ t.gpr .x8=s.gpr .x1+352#64 ∧
        t.gpr .x10=8 ∧ t.mem=s.mem) ∧ Keep fiveGprs s t) ∧ t.v=s.v := by
    apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
    refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
    unfold fiveSetup
    arun [mov]
  refine WP.mono run fun t ⟨⟨⟨h2,h3,h4,h5,h7,h8,h10,hm⟩,hk⟩,hv⟩ =>
    ⟨hk,hm,hv,h2,h10,?_,?_⟩
  · intro gap
    by_cases h4g : gap=4
    · subst gap
      change t.gpr .x3=s.gpr .x1+0#64
      simpa only [BitVec.add_zero] using h3
    · by_cases h2g : gap=2
      · subst gap
        change t.gpr .x4=s.gpr .x1+32#64
        exact h4
      · simpa only [innerBase,innerOffset,h4g,h2g,ite_false,Nat.mul_zero,Nat.zero_add] using h5
  · intro len
    by_cases h2l : len=2
    · subst len
      change t.gpr .x7=s.gpr .x1+224#64
      exact h7
    · simpa only [tailBase,tailOffset,h2l,ite_false,Nat.mul_zero,Nat.zero_add] using h8

theorem renFive_eq : renFive = .seq (.block fiveSetup)
    (.loop (.block (fiveSliceCode ++ fiveAdvance)) (.nonzero .x .x10)) := by
  rw [renFive,renFiveBody_eq]
  simp only [fiveAdvance,fiveSetup,List.append_assoc,List.cons_append,List.nil_append]

theorem renFive_ok {s : State} {r : Region} {zi zt : Nat → Nat → Nat → Nat → Int}
    (hT : RootTable s.mem (s.gpr .x1) zi zt)
    (hq : ∀ e < 4, vword (s.v .v16) e = 8380417#32)
    (htr : expandedRegion (s.gpr .x1) ∈ s.rd++s.wr) (hr : r ∈ s.wr)
    (hsep : (expandedRegion (s.gpr .x1)).Disjoint r)
    (hcontains : ∀ u < 8, ∀ i : Fin 8, r.Contains
      ((s.gpr .x0+BitVec.ofNat 64 (128*u))+BitVec.ofNat 64 (16*i.val)) 16) :
    WP isa renFive s fun t => Keep fiveGprs s t ∧ Frame [r] s.mem t.mem ∧
      t.gpr .x2=s.gpr .x0+1024 ∧ (∀ e < 4, vword (t.v .v16) e = 8380417#32) ∧
      t.mem=fivePassMem s.mem (s.gpr .x0) zi zt 8 := by
  rw [renFive_eq]
  refine WP.seq (WP.mono (fiveSetup_ok s) fun s₁ ⟨hk₁,hm₁,hv₁,hp₁,hc₁,hptr₁⟩ => ?_)
  refine WP.mono (fiveLoop_ok (zi := zi) (zt := zt) (by simpa only [hm₁] using hT) hptr₁
    (by simpa only [hv₁] using hq) hc₁
    (by simpa only [hk₁.rd,hk₁.wr] using htr) (by simpa only [hk₁.wr] using hr) hsep
    (by simpa only [hp₁] using hcontains)) fun t ⟨hk₂,hf₂,_,hp₂,hq₂,hm₂⟩ => ?_
  refine ⟨(hk₁.trans hk₂).mono,?_,?_,hq₂,?_⟩
  · simpa only [hm₁] using hf₂
  · simpa only [hp₁] using hp₂
  · simpa only [hm₁,hp₁] using hm₂

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `Constants.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep wp_vop wp_scalar)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

/-- Retain the measured constant initialization, including its unused legacy
reciprocal vector, while exposing only the modulus needed by this transform. -/
theorem fastConsts_ok (s : State) : WP isa (.block fastConsts) s fun t =>
    (∀ e < 4, vword (t.v .v16) e = 8380417#32) ∧ t.mem=s.mem ∧ Keep [.x9,.x10] s t := by
  unfold fastConsts
  rw [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (VG.Proof.MlDsa.AArch64.Arith.Neon.consts_ok s) fun s₁ ⟨hc,hm₁,hk₁⟩ => ?_
  refine wp_scalar (by rfl) (VG.Proof.MlDsa.AArch64.Arith.movW_ok .x9 2149582593 s₁)
    fun s₂ ⟨⟨_,hm₂⟩,hk₂⟩ hv₂ => ?_
  refine wp_vop (d := .v20) rfl fun s₃ h₃ => WP.block_nil_iff.mpr ⟨?_,?_,?_⟩
  · intro e he
    rw [h₃.get .v16,hv₂,hc.q,VG.AArch64.vword_ofVWords _ _ _ _ he]
    rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega_using [he]) with rfl | rfl | rfl | rfl <;> rfl
  · rw [h₃.mem,hm₂,hm₁]
  · exact ((hk₁.trans hk₂).trans h₃.keep).mono

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `Core.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

def nttGprs : List Reg := [.x2,.x3,.x4,.x5,.x7,.x8,.x9,.x10]

def nttMemory (m : Mem) (p : Addr) (z : Nat → Int) (zi zt : Nat → Nat → Nat → Nat → Int) : Mem :=
  fivePassMem (outerPassMem m p z 8) p zi zt 8

/-- Whole selected in-place machine program. This exact word-level contract is
separate from its field interpretation and permits arbitrary initial lane bits. -/
theorem renamedNtt_words_ok {s : State} {z : Nat → Int} {zi zt : Nat → Nat → Nat → Nat → Int}
    (ho : HoistedTable s.mem (s.gpr .x1) z) (ht : RootTable s.mem (s.gpr .x1) zi zt)
    (htr : expandedRegion (s.gpr .x1) ∈ s.rd++s.wr)
    (hw : outputRegion (s.gpr .x0) ∈ s.wr)
    (hsep : (expandedRegion (s.gpr .x1)).Disjoint (outputRegion (s.gpr .x0))) :
    WP isa renamedNtt s fun t => Keep nttGprs s t ∧ Frame [outputRegion (s.gpr .x0)] s.mem t.mem ∧
      t.mem=nttMemory s.mem (s.gpr .x0) z zi zt := by
  unfold renamedNtt
  refine WP.seq (WP.mono (fastConsts_ok s) fun s₁ ⟨hq₁,hm₁,hk₁⟩ => ?_)
  have ho₁ : HoistedMem s₁ z := HoistedTable.mem
    (by simpa only [hm₁,hk₁.get .x1] using ho)
    (by simpa only [hk₁.rd,hk₁.wr,hk₁.get .x1] using htr) hq₁
  refine WP.seq (WP.mono (outerRenamed_ok ho₁ ?_ ?_) fun s₂ ⟨hk₂,hc₂,_,hm₂⟩ => ?_)
  · intro u hu i
    exact ⟨_,List.mem_append_right _ (by simpa only [hk₁.wr,hk₁.get .x0] using hw),outer_contains _ hu i⟩
  · intro u hu i
    exact ⟨_,by simpa only [hk₁.wr,hk₁.get .x0] using hw,outer_contains _ hu i⟩
  · have hf₂ : Frame [outputRegion (s.gpr .x0)] s.mem s₂.mem := by
      rw [hm₂,hm₁,hk₁.get .x0]
      exact outerPass_frame (fun u hu i => outer_contains _ hu i)
    have ht₂ : RootTable s₂.mem (s₂.gpr .x1) zi zt := by
      rw [hk₂.get .x1,hk₁.get .x1]
      exact ht.frame hf₂ (by intro r hr; have he := List.mem_singleton.mp hr; subst r; exact hsep)
    refine WP.mono (renFive_ok (r := outputRegion (s.gpr .x0)) ht₂ hc₂.q ?_ ?_ ?_ ?_) fun t ⟨hk₃,hf₃,_,_,hm₃⟩ => ?_
    · simpa only [hk₂.rd,hk₂.wr,hk₂.get .x1,hk₁.rd,hk₁.wr,hk₁.get .x1] using htr
    · simpa only [hk₂.wr,hk₁.wr] using hw
    · simpa only [hk₂.get .x1,hk₁.get .x1] using hsep
    · intro u hu i
      rw [hk₂.get .x0,hk₁.get .x0]
      exact inner_output_contains _ hu i
    · refine ⟨((hk₁.trans hk₂).trans hk₃).mono,hf₂.trans hf₃,?_⟩
      simpa only [nttMemory,hm₂,hm₁,hk₂.get .x0,hk₁.get .x0] using hm₃

end VG.Proof.MlDsa.AArch64.Optimized

end

end

/-! ## MlDsa.AArch64.Optimized.TableMemory -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

/-- The expanded immutable table as 32-bit little-endian words. -/
def ExpandedWords (m : Mem) (p : Addr) : Prop :=
  ∀ k < 976, m.readW (p+BitVec.ofNat 64 (4*k)) 32 = BitVec.ofNat 32 expandedVals[k]!

def ordinaryRoot (k : Nat) : Int := (zetaTab k : Int)
def innerRoot (u gap g _e : Nat) : Int :=
  ordinaryRoot (if gap=4 then 8+u else if gap=2 then 16+2*u+g else 32+4*u+g)
def tailRoot (u g len e : Nat) : Int :=
  ordinaryRoot (if len=2 then 64+8*u+2*g+e/2 else 128+16*u+4*g+e)

theorem ordinaryRoot_range (k : Nat) : 0 ≤ ordinaryRoot k ∧ ordinaryRoot k < 8380417 := by
  have h : zetaTab k < 8380417 := Nat.mod_lt _ (by decide)
  unfold ordinaryRoot
  omega_using [h]

theorem reciprocal_nat_word (n : Nat) :
    BitVec.ofNat 32 (n*2^31/8380417) = BitVec.ofInt 32 (reciprocal (n : Int)) := by
  rw [←BitVec.ofInt_natCast,Int.natCast_ediv,Int.natCast_mul]
  rfl

theorem ExpandedWords.vector {m : Mem} {p : Addr} (h : ExpandedWords m p)
    {k e : Nat} (hk : k+4≤976) (he : e<4) :
    vword (m.read (p+BitVec.ofNat 64 (4*k)) 16) e = BitVec.ofNat 32 expandedVals[k+e]! := by
  rw [VG.Proof.MlDsa.AArch64.Arith.Neon.vword_read16 _ _ he,
    BitVec.add_assoc,←BitVec.ofNat_add,←Nat.mul_add]
  exact h _ (by omega_using [hk, he])

theorem ExpandedWords.root_vector {m : Mem} {p : Addr} (h : ExpandedWords m p)
    {u off g b e : Nat} (ho : off%4=0) (hb : b%4=0)
    (hbound : 480*u+off+32*g+b+16≤3904) (he : e<4) :
    vword (m.read (rootAddress p u off g b) 16) e =
      BitVec.ofNat 32 expandedVals[120*u+off/4+8*g+b/4+e]! := by
  have hi : 480*u+off+32*g+b = 4*(120*u+off/4+8*g+b/4) := by omega_using [ho, hb]
  rw [rootAddress,hi]
  exact h.vector (by omega_using [hbound]) he

theorem ExpandedWords.hoisted {m : Mem} {p : Addr} (h : ExpandedWords m p) :
    HoistedTable m p ordinaryRoot := by
  refine ⟨fun i _ => ordinaryRoot_range (i+1),?_⟩
  intro g hg e he
  have haddr : 3840+16*g=4*(960+4*g) := by omega_using []
  rw [haddr,h.vector (by omega_using [hg]) he]
  have hi : 2*g+e/2 < 8 := by omega_using [hg, he]
  have hv := TableConstants.hoisted_values hi
  by_cases hm : e%2=0
  · rw [ite_eq_left hm]
    have idx : 960+4*g+e=960+2*(2*g+e/2) := by omega_using [hm]
    rw [idx,hv.1]
    rfl
  · rw [ite_eq_right hm]
    have idx : 960+4*g+e=960+2*(2*g+e/2)+1 := by omega_using [hm]
    rw [idx,hv.2,reciprocal_nat_word]
    rfl

theorem ExpandedWords.row {m : Mem} {p : Addr} (h : ExpandedWords m p)
    {u off g e root : Nat} (ho : off%4=0) (he : e<4)
    (hbound : 480*u+off+32*g+32≤3904)
    (hv : expandedVals[120*u+off/4+8*g+e]! =zetaTab root ∧
      expandedVals[120*u+off/4+8*g+e+4]! =zetaTab root*2^31/8380417) :
    vword (m.read (rootAddress p u off g 0) 16) e=BitVec.ofInt 32 (ordinaryRoot root) ∧
    vword (m.read (rootAddress p u off g 16) 16) e=BitVec.ofInt 32 (reciprocal (ordinaryRoot root)) := by
  constructor
  · rw [h.root_vector ho (by decide) (by omega_using [hbound]) he]
    simp only [Nat.zero_div,Nat.add_zero]
    rw [hv.1]
    rfl
  · rw [h.root_vector ho (by decide) (by omega_using [hbound]) he]
    rw [show 16/4=4 by decide,show 120*u+off/4+8*g+4+e=120*u+off/4+8*g+e+4 by omega_using [],
      hv.2,reciprocal_nat_word]
    rfl

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## MlDsa.AArch64.Optimized.TableDecode -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

theorem ExpandedWords.inner_values {m : Mem} {p : Addr} (h : ExpandedWords m p)
    {u gap g e : Nat} (hu : u<8) (hg : ValidGroup gap g) (he : e<4) :
    vword (m.read (rootAddress p u (innerOffset gap) g 0) 16) e=BitVec.ofInt 32 (innerRoot u gap g e) ∧
    vword (m.read (rootAddress p u (innerOffset gap) g 16) 16) e=
      BitVec.ofInt 32 (reciprocal (innerRoot u gap g e)) := by
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · exact h.row (by decide) he (by change 480*u+0+32*0+32≤3904; omega_using [hu]) (by
      simpa only [innerOffset,innerRoot,ite_true,Nat.zero_div,Nat.mul_zero,Nat.add_zero] using TableConstants.inner4_values hu he)
  · have hg' : g<2 := by omega_using [hg]
    exact h.row (by decide) he (by change 480*u+32+32*g+32≤3904; omega_using [hu, hg]) (TableConstants.inner2_values hu hg' he)
  · exact h.row (by decide) he (by change 480*u+96+32*g+32≤3904; omega_using [hu, hg]) (TableConstants.inner1_values hu hg he)

theorem ExpandedWords.tail_values {m : Mem} {p : Addr} (h : ExpandedWords m p)
    {u len g e : Nat} (hu : u<8) (hg : g<4) (hl : len=1 ∨ len=2) (he : e<4) :
    vword (m.read (rootAddress p u (tailOffset len) g 0) 16) e=BitVec.ofInt 32 (tailRoot u g len e) ∧
    vword (m.read (rootAddress p u (tailOffset len) g 16) 16) e=
      BitVec.ofInt 32 (reciprocal (tailRoot u g len e)) := by
  rcases hl with rfl | rfl
  · exact h.row (by decide) he (by change 480*u+352+32*g+32≤3904; omega_using [hu, hg]) (TableConstants.tail1_values hu hg he)
  · exact h.row (by decide) he (by change 480*u+224+32*g+32≤3904; omega_using [hu, hg]) (TableConstants.tail2_values hu hg he)

theorem ExpandedWords.roots {m : Mem} {p : Addr} (h : ExpandedWords m p) :
    RootTable m p innerRoot tailRoot := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro u _ gap g _ e _
    exact ordinaryRoot_range _
  · intro u _ g _ len _ e _
    exact ordinaryRoot_range _
  · intro u hu gap g hg e he
    exact (h.inner_values hu hg he).1
  · intro u hu gap g hg e he
    exact (h.inner_values hu hg he).2
  · intro u hu g hg len hl e he
    exact (h.tail_values hu hg hl he).1
  · intro u hu g hg len hl e he
    exact (h.tail_values hu hg hl he).2

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ### `MlDsa.AArch64.Optimized.TableArtifact`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

/-- Exact immutable 64-bit artifact contents, before splitting into SIMD lanes. -/
def ExpandedArtifact (m : Mem) (p : Addr) : Prop :=
  ∀ i<488, m.readW (p+BitVec.ofNat 64 (8*i)) 64=staticNttWords[i]!

theorem ExpandedArtifact.words {m : Mem} {p : Addr} (h : ExpandedArtifact m p) :
    ExpandedWords m p := by
  intro k hk
  have hi : k/2<488 := by omega_using [hk]
  have hv := h (k/2) hi
  have hr : k%2=0 ∨ k%2=1 := by omega_using []
  rcases hr with hr | hr
  · have he : k=2*(k/2) := by omega_using [hr]
    have hx := congrArg (fun v : BitVec 64 => v.extractLsb' 0 32) hv
    rw [readW64_lo,TableConstants.staticNttWords_low hi] at hx
    simpa only [show 8*(k/2)=4*k by omega_using [hr],← he] using hx
  · have he : k=2*(k/2)+1 := by omega_using [hr]
    have hx := congrArg (fun v : BitVec 64 => v.extractLsb' 32 32) hv
    rw [readW64_hi,TableConstants.staticNttWords_high hi,BitVec.add_assoc,
      ← BitVec.ofNat_add (8*(k/2)) 4] at hx
    simpa only [show 8*(k/2)+4=4*k by omega_using [hr],← he] using hx

theorem ExpandedArtifact.roots {m : Mem} {p : Addr} (h : ExpandedArtifact m p) :
    HoistedTable m p ordinaryRoot ∧ RootTable m p innerRoot tailRoot :=
  ⟨h.words.hoisted,h.words.roots⟩

end VG.Proof.MlDsa.AArch64.Optimized

end

end

/-! ### `MlDsa.AArch64.Optimized.OutCore`, which this module and modules that import it used -/

section

/-! ## From `OuterOutLoop.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Impl.MlKem.AArch64 (mov)
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

def outerOutMemStep (m : Mem) (p src : Addr) (z : Nat → Int) : Mem :=
  writeBank (outerValues (readBank m src 128) z outerSteps) p 128 m

def outerOutPassMem (m : Mem) (p src : Addr) (z : Nat → Int) : Nat → Mem
  | 0 => m
  | u+1 => outerOutMemStep (outerOutPassMem m p src z u) (p+BitVec.ofNat 64 (16*u)) (src+BitVec.ofNat 64 (16*u)) z

def outerOutAdvance : List Instr := [.addImm .x .x2 .x2 16,.addImm .x .x11 .x11 16,.subImm .x .x5 .x5 1]

theorem outerOutAdvance_ok (s : State) :
    WP isa (.block outerOutAdvance) s fun t =>
      ((t.gpr .x2 = s.gpr .x2+16 ∧ t.gpr .x5 = s.gpr .x5-1 ∧ t.gpr .x11=s.gpr .x11+16 ∧ t.mem = s.mem) ∧
        Keep [.x2,.x5,.x11] s t) ∧ t.v = s.v := by
  apply VG.Proof.MlKem.AArch64.WP.keepV (by rfl)
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  unfold outerOutAdvance
  arun
  exact ⟨rfl,rfl,rfl⟩

/-- All eight strided slices, with an exact memory result. The array need not
contain canonical words; only the reciprocal table and access bounds matter. -/
theorem outerOutLoop_ok {s : State} {z : Nat → Int} (hconst : Hoisted s z)
    (hc : s.gpr .x5 = 8)
    (hr : ∀ u < 8, ∀ i : Fin 8, InRegions (s.rd++s.wr)
      ((s.gpr .x11+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16)
    (hw : ∀ u < 8, ∀ i : Fin 8, InRegions s.wr
      ((s.gpr .x2+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16) :
    WP isa (.loop (.block (outerSliceCode .x11 ++ outerOutAdvance)) (.nonzero .x .x5)) s fun t =>
      Keep [.x2,.x5,.x11] s t ∧ Hoisted t z ∧ t.gpr .x2 = s.gpr .x2+128 ∧ t.gpr .x11=s.gpr .x11+128 ∧
        t.mem = outerOutPassMem s.mem (s.gpr .x2) (s.gpr .x11) z 8 := by
  let I := fun u t => Keep [.x2,.x5,.x11] s t ∧ Hoisted t z ∧
    t.gpr .x2 = s.gpr .x2+BitVec.ofNat 64 (16*u) ∧
    t.gpr .x11 = s.gpr .x11+BitVec.ofNat 64 (16*u) ∧
    t.mem = outerOutPassMem s.mem (s.gpr .x2) (s.gpr .x11) z u
  apply VG.Proof.MlDsa.AArch64.Arith.wp_countdown (N := 8) (by decide) (by decide) I ?_ ?_ hc
  · intro u hu t ht _
    rcases ht with ⟨hk,ht,hp,hsr,hm⟩
    refine outerSlice_ok .x11 ht ?_ ?_ fun t₁ ⟨v,hv,hv₁⟩ ht₁ => ?_
    · intro i
      simpa only [hk.rd,hk.wr,hsr] using hr u hu i
    · intro i
      simpa only [hk.wr,hp] using hw u hu i
    · have hk₁ : Keep [] t t₁ := (hv.keep.trans hv₁.keep).mono
      refine WP.mono (outerOutAdvance_ok t₁) fun t₂ ⟨⟨⟨hp₂,hc₂,hs₂,hm₂⟩,hk₂⟩,hvec₂⟩ => ?_
      refine ⟨⟨((hk.trans hk₁).trans hk₂).mono, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact ⟨ht₁.range,by simpa only [hvec₂] using ht₁.q,
          by simpa only [hvec₂] using ht₁.roots⟩
      · rw [hp₂,hk₁.get .x2,hp]
        rw [show 16*(u+1)=16*u+16 by omega_using [],BitVec.ofNat_add,BitVec.add_assoc]
        rfl
      · rw [hs₂,hk₁.get .x11,hsr]
        rw [show 16*(u+1)=16*u+16 by omega_using [],BitVec.ofNat_add,BitVec.add_assoc]
        rfl
      · rw [hm₂,hv₁.mem]
        simp only [outerSliceMem,hm,hp,hsr,outerOutPassMem,outerOutMemStep]
      · rw [hc₂,hk₁.get .x5]
        rfl
  · exact ⟨Keep.refl _ _,hconst,by simp,by simp,rfl⟩

/-- The abstract slice loop is exactly the selected emitter's loop body. -/
theorem outerOut_eq : outerOut =
    .seq (.block ([mov .x2 .x0,.movz .x .x5 8 0] ++ hoistedInit))
      (.loop (.block (outerSliceCode .x11 ++ outerOutAdvance)) (.nonzero .x .x5)) := by
  have hl : (bankLoads ({} : Ren).data 128).map (fun p => Instr.ldrq p.1 .x11 p.2) =
      dataRegs.zipIdx.flatMap (fun (v,i) => [Instr.ldrq v .x11 (128*i)]) := by rfl
  have hs : (bankLoads (renThree true).data 128).map (fun p => Instr.strq p.1 .x2 p.2) =
      (renThree true).data.toList.zipIdx.flatMap (fun (v,i) => [Instr.strq v .x2 (128*i)]) := by
    rw [renThree_data]
    rfl
  simp only [outerOut,outerSliceCode,outerOutAdvance,hl,hs,List.append_assoc]

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `OuterOutInit.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg Keep)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

theorem outerOut_ok {s : State} {z : Nat → Int} (h : HoistedMem s z)
    (hr : ∀ u < 8, ∀ i : Fin 8, InRegions (s.rd++s.wr)
      ((s.gpr .x11+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16)
    (hw : ∀ u < 8, ∀ i : Fin 8, InRegions s.wr
      ((s.gpr .x0+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16) :
    WP isa outerOut s fun t => Keep [.x2,.x5,.x11] s t ∧ Hoisted t z ∧
      t.gpr .x2=s.gpr .x0+128 ∧ t.gpr .x11=s.gpr .x11+128 ∧ t.mem=outerOutPassMem s.mem (s.gpr .x0) (s.gpr .x11) z 8 := by
  rw [outerOut_eq]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (outerSetup_ok s) fun s₁ ⟨⟨⟨hp₁,hc₁,hm₁⟩,hk₁⟩,hv₁⟩ => ?_
  have ht₁ : HoistedMem s₁ z := by
    refine ⟨h.range,?_,?_,?_⟩
    · simpa only [hv₁] using h.q
    · simpa only [hk₁.rd,hk₁.wr,hk₁.get .x1] using h.read
    · simpa only [hm₁,hk₁.get .x1] using h.roots
  refine hoistedInit_ok ht₁ (rest := []) fun s₂ hk₂ ht₂ => ?_
  apply WP.block_nil_iff.mpr
  refine WP.mono (outerOutLoop_ok ht₂ ?_ ?_ ?_) fun t ⟨hk₃,ht₃,hp₃,hs₃,hm₃⟩ => ?_
  · simpa only [hk₂.gpr] using hc₁
  · simpa only [hk₂.rd,hk₂.wr,hk₂.gpr,hk₁.rd,hk₁.wr,hk₁.get .x11] using hr
  · simpa only [hk₂.wr,hk₂.gpr,hk₁.wr,hp₁] using hw
  · refine ⟨((hk₁.trans hk₂.keep).trans hk₃).mono,ht₃,?_,?_,?_⟩
    · simpa only [hk₂.gpr,hp₁] using hp₃
    · simpa only [hk₂.gpr,hk₁.get .x11] using hs₃
    · simpa only [hk₂.mem,hm₁,hk₂.gpr,hp₁,hk₁.get .x11] using hm₃

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `OutCore.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

theorem outerOutPass_frame {m : Mem} {p src : Addr} {r : Region} {z : Nat → Int} {N : Nat}
    (hc : ∀ u<N, ∀ i : Fin 8, r.Contains
      ((p+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16) :
    Frame [r] m (outerOutPassMem m p src z N) := by
  induction N with
  | zero => exact Frame.refl _ _
  | succ N ih =>
    have hf := ih (fun u hu i => hc u (by omega_using [hu]) i)
    simp only [outerOutPassMem,outerOutMemStep]
    exact writeBank_frame _ _ _ (by simp) (hc N (by omega_using [])) hf

def outGprs : List Reg := .x11::nttGprs

def outMemory (m : Mem) (p src : Addr) (z : Nat → Int) (zi zt : Nat → Nat → Nat → Nat → Int) : Mem :=
  fivePassMem (outerOutPassMem m p src z 8) p zi zt 8

/-- Whole selected in-place machine program. This exact word-level contract is
separate from its field interpretation and permits arbitrary initial lane bits. -/
theorem outBody_words_ok {s : State} {z : Nat → Int} {zi zt : Nat → Nat → Nat → Nat → Int}
    (ho : HoistedTable s.mem (s.gpr .x1) z) (ht : RootTable s.mem (s.gpr .x1) zi zt)
    (htr : expandedRegion (s.gpr .x1) ∈ s.rd++s.wr)
    (hr : outputRegion (s.gpr .x11) ∈ s.rd++s.wr)
    (hw : outputRegion (s.gpr .x0) ∈ s.wr)
    (hsep : (expandedRegion (s.gpr .x1)).Disjoint (outputRegion (s.gpr .x0))) :
    WP isa (.seq (.block fastConsts) (.seq outerOut renFive)) s fun t => Keep outGprs s t ∧ Frame [outputRegion (s.gpr .x0)] s.mem t.mem ∧
      t.mem=outMemory s.mem (s.gpr .x0) (s.gpr .x11) z zi zt := by
  refine WP.seq (WP.mono (fastConsts_ok s) fun s₁ ⟨hq₁,hm₁,hk₁⟩ => ?_)
  have ho₁ : HoistedMem s₁ z := HoistedTable.mem
    (by simpa only [hm₁,hk₁.get .x1] using ho)
    (by simpa only [hk₁.rd,hk₁.wr,hk₁.get .x1] using htr) hq₁
  refine WP.seq (WP.mono (outerOut_ok ho₁ ?_ ?_) fun s₂ ⟨hk₂,hc₂,_,_,hm₂⟩ => ?_)
  · intro u hu i
    exact ⟨_,by simpa only [hk₁.rd,hk₁.wr,hk₁.get .x11] using hr,outer_contains _ hu i⟩
  · intro u hu i
    exact ⟨_,by simpa only [hk₁.wr,hk₁.get .x0] using hw,outer_contains _ hu i⟩
  · have hf₂ : Frame [outputRegion (s.gpr .x0)] s.mem s₂.mem := by
      rw [hm₂,hm₁,hk₁.get .x0,hk₁.get .x11]
      exact outerOutPass_frame (fun u hu i => outer_contains _ hu i)
    have ht₂ : RootTable s₂.mem (s₂.gpr .x1) zi zt := by
      rw [hk₂.get .x1,hk₁.get .x1]
      exact ht.frame hf₂ (by intro r hr; have he := List.mem_singleton.mp hr; subst r; exact hsep)
    refine WP.mono (renFive_ok (r := outputRegion (s.gpr .x0)) ht₂ hc₂.q ?_ ?_ ?_ ?_) fun t ⟨hk₃,hf₃,_,_,hm₃⟩ => ?_
    · simpa only [hk₂.rd,hk₂.wr,hk₂.get .x1,hk₁.rd,hk₁.wr,hk₁.get .x1] using htr
    · simpa only [hk₂.wr,hk₁.wr] using hw
    · simpa only [hk₂.get .x1,hk₁.get .x1] using hsep
    · intro u hu i
      rw [hk₂.get .x0,hk₁.get .x0]
      exact inner_output_contains _ hu i
    · refine ⟨((hk₁.trans hk₂).trans hk₃).mono,hf₂.trans hf₃,?_⟩
      simpa only [outMemory,hm₂,hm₁,hk₂.get .x0,hk₁.get .x0,hk₁.get .x11] using hm₃

end VG.Proof.MlDsa.AArch64.Optimized

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Keep)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

theorem staticInit_ok (s : State) :
    WP isa (.block [.adrSym .x1 "VG_MLDSA_NTT_EXPANDED"]) s fun t =>
      (t.gpr .x1=s.syms "VG_MLDSA_NTT_EXPANDED" ∧ t.mem=s.mem) ∧ Keep [.x1] s t := by
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  arun [exec_adrSym]

theorem outInit_ok (s : State) :
    WP isa (.block [.addImm .x .x11 .x1 0,.adrSym .x1 "VG_MLDSA_NTT_EXPANDED"]) s fun t =>
      (t.gpr .x1=s.syms "VG_MLDSA_NTT_EXPANDED" ∧ t.gpr .x11=s.gpr .x1 ∧ t.mem=s.mem) ∧
      Keep [.x1,.x11] s t := by
  refine VG.Proof.MlDsa.AArch64.Arith.WP.keep _ ?_ (by rfl) (hv := rfl)
  arun [exec_adrSym]
  rfl

theorem staticNtt_words_ok {s : State}
    (ht : ExpandedArtifact s.mem (s.syms "VG_MLDSA_NTT_EXPANDED"))
    (htr : expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED") ∈ s.rd++s.wr)
    (hw : outputRegion (s.gpr .x0) ∈ s.wr)
    (hsep : (expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")).Disjoint (outputRegion (s.gpr .x0))) :
    WP isa staticNtt s fun t => Keep (.x1::nttGprs) s t ∧ Frame [outputRegion (s.gpr .x0)] s.mem t.mem ∧
      t.mem=nttMemory s.mem (s.gpr .x0) ordinaryRoot innerRoot tailRoot := by
  unfold staticNtt
  refine WP.seq (WP.mono (staticInit_ok s) fun s₁ ⟨⟨ha,hm⟩,hk⟩ => ?_)
  have hr : ExpandedArtifact s₁.mem (s₁.gpr .x1) := by simpa only [hm,ha] using ht
  refine WP.mono (renamedNtt_words_ok hr.roots.1 hr.roots.2 ?_ ?_ ?_) fun t ⟨hk₁,hf₁,hm₁⟩ => ?_
  · simpa only [ha,hk.rd,hk.wr] using htr
  · simpa only [hk.get .x0,hk.wr] using hw
  · simpa only [ha,hk.get .x0] using hsep
  · exact ⟨(hk.trans hk₁).mono,by simpa only [hm,hk.get .x0] using hf₁,
      by simpa only [hm,hk.get .x0] using hm₁⟩

theorem outNtt_words_ok {s : State}
    (ht : ExpandedArtifact s.mem (s.syms "VG_MLDSA_NTT_EXPANDED"))
    (htr : expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED") ∈ s.rd++s.wr)
    (hr : outputRegion (s.gpr .x1) ∈ s.rd++s.wr)
    (hw : outputRegion (s.gpr .x0) ∈ s.wr)
    (hsep : (expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")).Disjoint (outputRegion (s.gpr .x0))) :
    WP isa outNtt s fun t => Keep (.x1::outGprs) s t ∧ Frame [outputRegion (s.gpr .x0)] s.mem t.mem ∧
      t.mem=outMemory s.mem (s.gpr .x0) (s.gpr .x1) ordinaryRoot innerRoot tailRoot := by
  unfold outNtt
  refine WP.seq (WP.mono (outInit_ok s) fun s₁ ⟨⟨ha,hs,hm⟩,hk⟩ => ?_)
  have hrt : ExpandedArtifact s₁.mem (s₁.gpr .x1) := by simpa only [hm,ha] using ht
  refine WP.mono (outBody_words_ok hrt.roots.1 hrt.roots.2 ?_ ?_ ?_ ?_) fun t ⟨hk₁,hf₁,hm₁⟩ => ?_
  · simpa only [ha,hk.rd,hk.wr] using htr
  · simpa only [hs,hk.rd,hk.wr] using hr
  · simpa only [hk.get .x0,hk.wr] using hw
  · simpa only [ha,hk.get .x0] using hsep
  · exact ⟨(hk.trans hk₁).mono,by simpa only [hm,hk.get .x0] using hf₁,
      by simpa only [hm,hk.get .x0,hs] using hm₁⟩

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `Mem.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith

theorem positiveWord_field (x : BitVec 32) :
    ofNat (positiveWord x).toNat = ofInt x.toInt := by
  have hp := positive_bounds (BitVec.le_toInt x) (BitVec.toInt_lt (x := x))
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [val_ofNat, Int.natCast_emod, positiveWord_nat,
    Int.toNat_of_nonneg (by omega_using [hp]), VG.Proof.MlDsa.KeyGen.ofInt_val]
  exact positive_mod _

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `TailValues.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

def tailGroupSchedule (u : Nat) (root : Nat → Nat → Nat → Nat) (p : Fin 4 × Nat) : List Traversal.Op :=
  Traversal.packedSchedule (32*u+8*p.1.val) p.2 (root p.1.val p.2)

theorem tailValues_field (v : Vector (BitVec 128) 8) (w : Poly) (ps : List (Fin 4 × Nat))
    (hps : ∀ p∈ps,p.2=1 ∨ p.2=2) (root : Nat → Nat → Nat → Nat) {u : Nat} (hu : u<8) {b : Int}
    (hb : 0≤b) (hs : b+16760834*(ps.length : Int)<2147483648)
    (hv : BankBound v b) (hf : InnerBankField u v w) :
    BankBound (tailValues v (fun g len e => (zetaNat (root g len e) : Int)) ps)
      (b+16760834*(ps.length : Int)) ∧
    InnerBankField u (tailValues v (fun g len e => (zetaNat (root g len e) : Int)) ps)
      (Traversal.run (ps.flatMap (tailGroupSchedule u root)) w) := by
  induction ps generalizing v w b with
  | nil => simpa only [tailValues,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero,
      List.flatMap_nil,Traversal.run,List.foldl_nil] using And.intro hv hf
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hs' : b+16760834<2147483648 := by
      simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at hs; omega_using [hs]
    have hb' := packedValues_bound v p.1.isLt hp (fun e => (zetaNat (root p.1.val p.2 e) : Int)) hb hs' hv
    have hf' := packedValues_field v w p.1.isLt hp hu (root p.1.val p.2) hb hs' hv hf
    have hh := ih _ (Traversal.run (tailGroupSchedule u root p) w)
      (fun a ha => hps a (by simp [ha])) (b := b+16760834) (by omega_using [hb]) (by
        simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at hs
        omega_using [hs]) hb' hf'
    simpa only [tailValues,List.length_cons,Int.natCast_add,Int.natCast_one,List.flatMap_cons,
      Traversal.run_append,show b+16760834*((ps.length : Int)+1)=
        (b+16760834)+16760834*(ps.length : Int) by omega_using []] using hh

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `FiveTraversal.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

def innerRootIndex (u gap g : Nat) : Nat :=
  if gap=4 then 8+u else if gap=2 then 16+2*u+g else 32+4*u+g

def tailRootIndex (u g len e : Nat) : Nat :=
  if len=2 then 64+8*u+2*g+e/2 else 128+16*u+4*g+e

theorem inner_schedule (u : Nat) :
    outerSteps.flatMap (innerGroupSchedule u (innerRootIndex u)) ++
      tailSteps.flatMap (tailGroupSchedule u (tailRootIndex u))=Traversal.innerSlice u := by
  simp [outerSteps,tailSteps,innerGroupSchedule,tailGroupSchedule,innerRootIndex,tailRootIndex,
    Traversal.innerRegGroupSchedule,Traversal.packedSchedule,Traversal.innerSlice,Traversal.innerLoc,
    show (3:Fin 4).val=3 from rfl,List.range_succ,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  omega_using []

theorem fiveValues_field (v : Vector (BitVec 128) 8) (w : Poly) {u : Nat} (hu : u<8)
    (hv : BankBound v (15*8380417)) (hf : InnerBankField u v w) :
    (∀ i : Fin 8, ∀ e<4, (vword (fiveValues v (innerRoot u) (tailRoot u))[i.val] e).toNat<3*8380417) ∧
    (∀ i : Fin 8, ∀ e<4, ofNat (vword (fiveValues v (innerRoot u) (tailRoot u))[i.val] e).toNat=
      (Traversal.run (Traversal.innerSlice u) w)[Traversal.innerLoc u i.val e]!) := by
  have hi := innerValues_field v w outerSteps outerSteps_valid (innerRootIndex u) hu
    (by decide) (by decide) hv hf
  have ht := tailValues_field _ _ tailSteps tailSteps_valid (tailRootIndex u) hu
    (by decide) (by decide) hi.1 hi.2
  have hei : (fun gap g _ => (zetaNat (innerRootIndex u gap g) : Int))=innerRoot u := rfl
  have het : (fun g len e => (zetaNat (tailRootIndex u g len e) : Int))=tailRoot u := rfl
  rw [hei,het,← Traversal.run_append,inner_schedule] at ht
  constructor
  · intro i e he
    simp only [fiveValues,Vector.getElem_map,positiveVector_word _ he,positiveWord_nat]
    have hb := positive_lt_three_q
      (BitVec.le_toInt (vword (tailValues (innerValues v (innerRoot u) outerSteps) (tailRoot u) tailSteps)[i.val] e))
      (BitVec.toInt_lt (x := vword (tailValues (innerValues v (innerRoot u) outerSteps) (tailRoot u) tailSteps)[i.val] e))
    simp only [q] at hb
    omega
  · intro i e he
    simp only [fiveValues,Vector.getElem_map,positiveVector_word _ he,positiveWord_field]
    exact ht.2 i e he

end VG.Proof.MlDsa.AArch64.Optimized

end

end

/-! ## From `MemoryInner.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

private theorem positive_toInt {x : BitVec 32} (h : x.toNat<3*8380417) :
    x.toInt=(x.toNat : Int) := by
  have ht := BitVec.toInt_eq_toNat_cond x
  split at ht <;> omega_arith

private theorem ofInt_nat (n : Nat) : ofInt (n : Int)=ofNat n := by
  apply Fin.ext
  simp only [ofInt,ofNat,Fin.val_ofNat,← Int.natCast_emod,Int.toNat_natCast,Nat.mod_mod]

def fiveMemStep (m : Mem) (p : Addr) (u : Nat) : Mem :=
  writeBank (fiveValues (readBank m (coeffAddr p (32*u)) 16) (innerRoot u) (tailRoot u))
    (coeffAddr p (32*u)) 16 m

theorem readInner_bank {m : Mem} {p : Addr} {w : Poly} {u : Nat} (hu : u<8)
    (h : SignedPolyIs m p w (-15*8380417) (15*8380417)) :
    BankBound (readBank m (coeffAddr p (32*u)) 16) (15*8380417) ∧
      InnerBankField u (readBank m (coeffAddr p (32*u)) 16) w := by
  constructor
  · intro i e he
    rw [readBank_coeff m p (32*u) 4 i he]
    exact h.bound _ (by unfold n; omega_using [hu, he])
  · intro i e he
    rw [readBank_coeff m p (32*u) 4 i he]
    exact h.value _ (by unfold n; omega_using [hu, he])

theorem fiveMemStep_at (m : Mem) (p : Addr) {u : Nat} (hu : u<8) (i : Fin 8)
    {e : Nat} (he : e<4) :
    coeffAt (fiveMemStep m p u) p (32*u+4*i.val+e)=
      vword (fiveValues (readBank m (coeffAddr p (32*u)) 16) (innerRoot u) (tailRoot u))[i.val] e := by
  unfold fiveMemStep
  exact writeBank_coeff_at _ m p (start := 32*u) (step := 4) (by decide) (by omega_using [hu]) i he

theorem fiveMemStep_outside (m : Mem) (p : Addr) {u k : Nat} (hu : u<8) (hk : k<256)
    (ho : k/32≠u) : coeffAt (fiveMemStep m p u) p k=coeffAt m p k := by
  unfold fiveMemStep
  exact writeBank_coeff_outside _ m p (start := 32*u) (step := 4) (by omega_using [hu]) hk (fun i => by omega_using [ho])

/-- One contiguous slice preserves the signed representation globally and
normalizes its own 32 coefficients into the positive range. -/
theorem fiveMemStep_field {m : Mem} {p : Addr} {w : Poly} {u : Nat} (hu : u<8)
    (h : SignedPolyIs m p w (-15*8380417) (15*8380417)) :
    SignedPolyIs (fiveMemStep m p u) p (Traversal.run (Traversal.innerSlice u) w)
      (-15*8380417) (15*8380417) ∧
    (∀ k<256, k/32=u → (coeffAt (fiveMemStep m p u) p k).toNat<3*8380417) := by
  have hb := readInner_bank hu h
  have hv := fiveValues_field _ w hu hb.1 hb.2
  have hAt (k : Nat) (hk : k<256) (he : k/32=u) :
      (coeffAt (fiveMemStep m p u) p k).toNat<3*8380417 ∧
      ofNat (coeffAt (fiveMemStep m p u) p k).toNat=
        (Traversal.run (Traversal.innerSlice u) w)[k]! := by
    let i : Fin 8 := ⟨k%32/4,by omega_using []⟩
    have heq : k=32*u+4*i.val+k%4 := by dsimp only [i]; omega_using [he]
    rw [heq,fiveMemStep_at m p hu i (by omega_using [])]
    exact ⟨hv.1 i _ (by omega_using []),hv.2 i _ (by omega_using [])⟩
  constructor
  · constructor
    · intro k hk
      by_cases he : k/32=u
      · have hv := (hAt k hk he).1
        rw [positive_toInt hv]
        omega_using [hv]
      · rw [fiveMemStep_outside m p hu hk he]
        exact h.bound k hk
    · intro k hk
      by_cases he : k/32=u
      · have hv := hAt k hk he
        rw [positive_toInt hv.1,ofInt_nat]
        exact hv.2
      · rw [fiveMemStep_outside m p hu hk he,
          Traversal.run_outside _ _ _ (Traversal.inner_supported ⟨u,hu⟩) w hk he]
        exact h.value k hk
  · intro k hk he
    exact (hAt k hk he).1

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `MemoryInnerPass.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

def innerFieldPass (w : Poly) : Nat → Poly
  | 0 => w
  | u+1 => Traversal.run (Traversal.innerSlice u) (innerFieldPass w u)

theorem innerFieldPass_eq (w : Poly) (N : Nat) :
    innerFieldPass w N=Traversal.run ((List.range N).flatMap Traversal.innerSlice) w := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [innerFieldPass,ih,List.range_succ,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,Traversal.run_append]

theorem fivePassMem_step (m : Mem) (p : Addr) (u : Nat) :
    fivePassMem m p innerRoot tailRoot (u+1)=
      fiveMemStep (fivePassMem m p innerRoot tailRoot u) p u := by
  simp only [fivePassMem,fiveMemStep,coeffAddr,show 128*u=4*(32*u) by omega_using []]

theorem fivePassMem_field_prefix {m : Mem} {p : Addr} {w : Poly}
    (h : SignedPolyIs m p w (-15*8380417) (15*8380417)) {N : Nat} (hn : N≤8) :
    SignedPolyIs (fivePassMem m p innerRoot tailRoot N) p (innerFieldPass w N)
      (-15*8380417) (15*8380417) ∧
    (∀ k<32*N, (coeffAt (fivePassMem m p innerRoot tailRoot N) p k).toNat<3*8380417) := by
  induction N with
  | zero => exact ⟨h,fun k hk => by omega⟩
  | succ N ih =>
    have hi := ih (by omega_using [hn])
    have hs := fiveMemStep_field (u := N) (by omega_using [hn]) hi.1
    rw [fivePassMem_step]
    refine ⟨hs.1,?_⟩
    intro k hk
    by_cases he : k/32=N
    · exact hs.2 k (by omega_using [hn, hk]) he
    · rw [fiveMemStep_outside _ _ (by omega_using [hn]) (by omega_using [hn, hk]) he]
      exact hi.2 k (by omega_using [hk, he])

/-- All eight slices finish in the positive internal representation, with the
same field polynomial as the exact inner NTT traversal. -/
theorem fivePassMem_field {m : Mem} {p : Addr} {w : Poly}
    (h : SignedPolyIs m p w (-15*8380417) (15*8380417)) :
    PosPolyIs (fivePassMem m p innerRoot tailRoot 8) p
      (Traversal.run Traversal.innerSchedule w) := by
  have hp := fivePassMem_field_prefix h (N := 8) (by decide)
  rw [innerFieldPass_eq] at hp
  constructor
  · intro k hk
    exact hp.2 k hk
  · apply ext_getElem!
    intro k hk
    rw [polyAt_get _ _ hk]
    have hb := hp.2 k hk
    have hv := hp.1.value k hk
    have ht := BitVec.toInt_eq_toNat_cond
      (coeffAt (fivePassMem m p innerRoot tailRoot 8) p k)
    have he : (coeffAt (fivePassMem m p innerRoot tailRoot 8) p k).toInt=
        ((coeffAt (fivePassMem m p innerRoot tailRoot 8) p k).toNat : Int) := by
      split at ht <;> omega_arith
    rw [he] at hv
    have hc (j : Nat) : ofInt (j : Int)=ofNat j := by
      apply Fin.ext
      simp only [ofInt,ofNat,Fin.val_ofNat,← Int.natCast_emod,Int.toNat_natCast,Nat.mod_mod]
    rw [hc] at hv
    exact hv

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `MemoryTraversal.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- The exact stored result of the complete selected machine schedule is the
standard forward NTT, represented by positive words below three times q. -/
theorem nttMemory_field {m : Mem} {p : Addr} {w : Poly} (h : PolyIs m p w) :
    PosPolyIs (nttMemory m p ordinaryRoot innerRoot tailRoot) p (ntt w) := by
  have ho := outerPass_all h
  have hi := fivePassMem_field (by
    simpa only [Int.neg_mul] using ho)
  have hz : ordinaryRoot=(fun k => (zetaNat k : Int)) := rfl
  simpa only [nttMemory,hz,Traversal.traversal_ntt] using hi

end VG.Proof.MlDsa.AArch64.Optimized

end

end

/-! ### `MlDsa.AArch64.Optimized.NttVerified`, which this module and modules that import it used -/

section

/-! ### `MlDsa.PositiveNttContract`, which this module and modules that import it used -/

section

/-!
# ML-DSA: the contract of NTTs with positive representatives

Not trusted: the contracts that the proofs of internal functions (`Rust.Internal`),
which only verified code calls, are of, and that the proofs of their callers
compose. Only the callers' contracts, in `Spec/`, are trusted.

Separate internal transform contracts. They retain the standard NTT field
value while explicitly allowing positive representatives below three times q.
The canonical `nttContract`, `Reduced`, and `PolyIs` contracts are unchanged.
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa

/-- Internal positive representatives, not canonical residues. -/
def PositivePolyIs (m : Mem) (p : Addr) (f : Poly) : Prop :=
  (∀ i<n, (coeffAt m p i).toNat<3*q) ∧ polyAt m p=f

def positiveNttSig : Sig where
  params := [("f",.array true .u32 256)]

def positiveNttContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  positiveNttSig.contract A
    (pre := fun f m => Reduced m f)
    (post := fun f m m' _ => PositivePolyIs m' f (ntt (polyAt m f)))
    (writeArgs := true) (stack := stack)

def positiveNttOutSig : Sig where
  params := [("out",.array true .u32 256),("f",.array false .u32 256)]

/-- Separate source and destination; callers needing exact aliasing use the
in-place helper. No initial destination contents are required. -/
def positiveNttOutContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  positiveNttOutSig.contract A
    (pre := fun _out f m => Reduced m f)
    (post := fun out f m m' _ => PositivePolyIs m' out (ntt (polyAt m f)))
    (writeArgs := true) (stack := stack)

end VG.Proof.MlDsa

end

end

/-! ## From `NttContract.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

def positiveNttK : Contract isa where
  pre s := expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED") ∈ s.rd++s.wr ∧
    outputRegion (s.gpr .x0) ∈ s.wr ∧
    (expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")).Disjoint (outputRegion (s.gpr .x0)) ∧
    ExpandedArtifact s.mem (s.syms "VG_MLDSA_NTT_EXPANDED") ∧ Reduced s.mem (s.gpr .x0)
  post s t := PositivePolyIs t.mem (s.gpr .x0) (ntt (polyAt s.mem (s.gpr .x0)))
  pub s t := s.gpr .x0=t.gpr .x0 ∧ s.sp=t.sp ∧
    s.syms "VG_MLDSA_NTT_EXPANDED"=t.syms "VG_MLDSA_NTT_EXPANDED"

theorem positiveNtt_correct (s : State) (hp : positiveNttK.pre s) :
    ∃ trace t, Exec isa staticNtt s trace t ∧ abiPreserved s t ∧ positiveNttK.post s t := by
  obtain ⟨htr,hw,hsep,ht,hred⟩ := hp
  obtain ⟨tr,t,he,hk,hf,hm⟩ := staticNtt_words_ok ht htr hw hsep
  have hv := nttMemory_field (m := s.mem) (p := s.gpr .x0) ⟨hred,rfl⟩
  rw [← hm] at hv
  refine ⟨tr,t,he,⟨?_,hk.sp,hk.vcs⟩,hv.bound,hv.value⟩
  intro r hr
  apply hk.gpr r
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem positiveNtt_ct : ConstantTime isa positiveNttK.pre positiveNttK.pub staticNtt := by
  intro s t tr₁ tr₂ s' t' _ _ hp he₁ he₂
  apply staticNtt_ct s t tr₁ tr₂ s' t' trivial trivial ?_ he₁ he₂
  refine ⟨VG.Proof.MlKem.AArch64.agree_of hp.2.1 ?_,?_⟩
  · intro r hr
    have he : r=.x0 := by simpa only [List.mem_singleton] using hr
    subst r; exact hp.1
  · intro name hn
    have he : name="VG_MLDSA_NTT_EXPANDED" := by simpa only [List.mem_singleton] using hn
    subst name; exact hp.2.2

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `NttSat.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

def nttSat : State where
  gpr r := if r=.x0 then 4096 else 0
  sp := 131072
  syms _ := 65536
  mem := constMem 65536 staticNttWords
  rd := [⟨65536,3904⟩]
  wr := [⟨4096,1024⟩]

theorem nttSat_held : ∀ i<488,
    nttSat.mem.readW (65536+BitVec.ofNat 64 (8*i)) 64=staticNttWords.getD i 0 := by
  intro i hi
  dsimp only [nttSat]
  exact constMem_held 65536 staticNttWords (by rw [TableConstants.staticNttWords_length]; decide)
    i (by rw [TableConstants.staticNttWords_length]; exact hi)

theorem nttSat_reduced : Reduced nttSat.mem 4096 := by
  intro i hi
  simp only [nttSat,coeffAt,Mem.readW,BitVec.setWidth_eq]
  rw [Mem.read_eq_of_bytes (v := (0#32)) ?_]
  · decide
  · intro j hj
    have ha : ¬ ((4096+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j)-65536).toNat<8*staticNttWords.length := by
      rw [TableConstants.staticNttWords_length]
      have hi' : i<256 := hi
      simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,show (4096:BitVec 64).toNat=4096 by decide,
        show (65536:BitVec 64).toNat=65536 by decide]
      omega_using [hj, hi']
    simp only [constMem,ha,ite_false]
    simp

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `NttVerified.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

theorem nttConsts_eq : nttConsts=[("VG_MLDSA_NTT_EXPANDED",staticNttWords)] := rfl

theorem positiveNtt_pre {s : State}
    (h : (positiveNttContract (abi.withConsts nttConsts)).pre s) : positiveNttK.pre s := by
  sig_pre [positiveNttContract,positiveNttSig,abi,argRegs,nttConsts_eq,Abi.withConsts,
    Abi.constRegions,Abi.constsHeld,TableConstants.staticNttWords_length,stackBelow] at h
  obtain ⟨hd,held,_,hsep,_,ht,hw,_,hred⟩ := h
  have hrd : s.rd=[expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")] := by
    rw [← List.take_append_drop (s.rd.length-1) s.rd,ht,hd]
    rfl
  refine ⟨by rw [hrd]; simp,by rw [hw]; simp [outputRegion],?_,?_,hred⟩
  · exact hsep _ (by rw [hw]; simp [outputRegion])
  · intro i hi
    have hh := held i hi
    have eq (xs : List (BitVec 64)) (j : Nat) (hj : j<xs.length) : xs.getD j 0=xs[j]! := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,getElem!_pos xs j hj]
    exact hh.trans (eq _ _ (by rw [TableConstants.staticNttWords_length]; exact hi))

 theorem positiveNtt_spec_pre {s : State}
    (hrd : s.rd=[expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")])
    (hwr : s.wr=[outputRegion (s.gpr .x0)])
    (held : ∀ i<488,s.mem.readW (s.syms "VG_MLDSA_NTT_EXPANDED"+BitVec.ofNat 64 (8*i)) 64=
      staticNttWords.getD i 0)
    (hfit : (s.syms "VG_MLDSA_NTT_EXPANDED").toNat+3904≤2^64)
    (hsep : (expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")).Disjoint (outputRegion (s.gpr .x0)))
    (hal : (s.syms "VG_MLDSA_NTT_EXPANDED").toNat%64=0)
    (hpfit : (s.gpr .x0).toNat+1024≤2^64) (hred : Reduced s.mem (s.gpr .x0)) :
    (positiveNttContract (abi.withConsts nttConsts)).pre s := by
  sig_pre [positiveNttContract,positiveNttSig,abi,argRegs,nttConsts_eq,Abi.withConsts,
    Abi.constRegions,Abi.constsHeld,TableConstants.staticNttWords_length,stackBelow]
  refine ⟨by rw [hrd]; rfl,held,hfit,?_,hal,by rw [hrd]; rfl,hwr,hpfit,hred⟩
  intro r hr
  rw [hwr] at hr
  have he := List.mem_singleton.mp hr
  subst r
  exact hsep

theorem positiveNtt_sat : (positiveNttContract (abi.withConsts nttConsts)).pre nttSat := by
  exact positiveNtt_spec_pre rfl rfl nttSat_held (by decide)
    (Region.disjoint_of_sep (by decide)) (by decide) (by decide) nttSat_reduced

/-- A separate positive-output contract: no canonical-output claim is used. -/
theorem positiveNtt_verified : Verified target staticNtt
    (positiveNttContract (abi.withConsts nttConsts)) := by
  refine Verified.of_correct positiveNtt_correct positiveNtt_ct
    { pre := fun _ h => positiveNtt_pre h,post := ?_,pub := ?_,sat := ⟨nttSat,positiveNtt_sat⟩ }
  · intro s t _ h
    sig_post [positiveNttContract,positiveNttSig,abi,argRegs,Abi.withConsts,nttConsts_eq]
    exact h
  · intro s t _ _ h
    sig_pub [positiveNttContract,positiveNttSig,abi,argRegs,Abi.withConsts,nttConsts_eq] at h
    exact ⟨h.2.2,h.1,h.2.1⟩

end VG.Proof.MlDsa.AArch64.Optimized

end

end

end

/-! ## From `MemoryOut.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- A disjoint source polynomial is unchanged throughout the outer pass. -/
theorem outerOutPass_source {m : Mem} {p src : Addr} {z : Nat → Int} {u : Nat}
    (hu : u≤8) (hd : (polyRegion src).Disjoint (polyRegion p))
    {k : Nat} (hk : k<n) :
    coeffAt (outerOutPassMem m p src z u) src k=coeffAt m src k := by
  have hf : Frame [outputRegion p] m (outerOutPassMem m p src z u) :=
    outerOutPass_frame (fun v hv i => outer_contains p (by omega_using [hu, hv]) i)
  exact coeffAt_frame hf (by intro r hr; have he := List.mem_singleton.mp hr; subst r; exact hd) hk

/-- The next source bank equals the corresponding in-place input bank. -/
theorem outerOutPass_bank {m : Mem} {p src : Addr} {z : Nat → Int} {u : Nat}
    (hu : u<8) (hd : (polyRegion src).Disjoint (polyRegion p)) :
    readBank (outerOutPassMem m p src z u) (coeffAddr src (4*u)) 128 =
      readBank (outerPassMem m src z u) (coeffAddr src (4*u)) 128 := by
  apply Vector.ext
  intro i hi
  apply vec_ext
  intro e he
  rw [readBank_coeff _ src (4*u) 32 ⟨i,hi⟩ he,
    readBank_coeff _ src (4*u) 32 ⟨i,hi⟩ he]
  have hk : 4*u+32*i+e<n := by change 4*u+32*i+e<256; omega_using [hu, hi, he]
  rw [outerOutPass_source (by omega_using [hu]) hd hk,
    outerPass_untouched m src z (by omega_using [hu]) hk (by omega_using [hu, he])]

/-- Every completed slice agrees word-for-word with the in-place reference. -/
theorem outerOutPass_processed {m : Mem} {p src : Addr} {z : Nat → Int}
    (hd : (polyRegion src).Disjoint (polyRegion p)) {u k : Nat}
    (hu : u≤8) (hk : k<n) (hprocessed : k%32/4<u) :
    coeffAt (outerOutPassMem m p src z u) p k=
      coeffAt (outerPassMem m src z u) src k := by
  induction u with
  | zero => omega
  | succ u ih =>
    have hp (a : Addr) : a+BitVec.ofNat 64 (16*u)=coeffAddr a (4*u) := by
      simp only [coeffAddr,show 4*(4*u)=16*u by omega_using []]
    simp only [outerOutPassMem,outerPassMem,outerOutMemStep,outerMemStep,hp]
    rw [outerOutPass_bank (by omega_using [hu]) hd]
    by_cases he : k%32/4=u
    · have ki : k/32<8 := by change k<256 at hk; omega_using [hk]
      have ke : k=4*u+32*(k/32)+k%4 := by omega_using [he]
      rw [ke,writeBank_coeff_at (start := 4*u) (step := 32) (e := k%4) _ _ p (by decide) (by omega_using [hu]) ⟨k/32,ki⟩ (by omega_using []),
        writeBank_coeff_at (start := 4*u) (step := 32) (e := k%4) _ _ src (by decide) (by omega_using [hu]) ⟨k/32,ki⟩ (by omega_using [])]
    · have hout : ∀ i : Fin 8, ¬(4*u+32*i.val≤k ∧ k<4*u+32*i.val+4) := by
        intro i; omega_using [hu, he]
      rw [writeBank_coeff_outside (step := 32) _ _ p (by omega_using [hu]) hk hout,
        writeBank_coeff_outside (step := 32) _ _ src (by omega_using [hu]) hk hout]
      exact ih (by omega_using [hu]) (by omega_using [hprocessed, he])

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `MemoryOutTraversal.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- The separate-source outer pass stores exactly the reference field result. -/
theorem outerOutPass_field {m : Mem} {p src : Addr} {w : Poly}
    (h : PolyIs m src w) (hd : (polyRegion src).Disjoint (polyRegion p)) :
    SignedPolyIs (outerOutPassMem m p src ordinaryRoot 8) p
      (Traversal.run Traversal.outerSchedule w) (-(15*8380417)) (15*8380417) := by
  apply (outerPass_all h).congr
  intro k hk
  exact outerOutPass_processed hd (by decide) hk (by omega_using [])

/-- A disjoint-source optimized transform implements the standard NTT. -/
theorem outMemory_field_disjoint {m : Mem} {p src : Addr} {w : Poly}
    (h : PolyIs m src w) (hd : (polyRegion src).Disjoint (polyRegion p)) :
    PosPolyIs (outMemory m p src ordinaryRoot innerRoot tailRoot) p (ntt w) := by
  have ho := outerOutPass_field h hd
  have hi := fivePassMem_field (by simpa only [Int.neg_mul] using ho)
  simpa only [outMemory,Traversal.traversal_ntt] using hi

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `NttOutContract.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

def positiveNttOutK : Contract isa where
  pre s := expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED") ∈ s.rd++s.wr ∧
    outputRegion (s.gpr .x0) ∈ s.wr ∧
    outputRegion (s.gpr .x1) ∈ s.rd++s.wr ∧
    (outputRegion (s.gpr .x1)).Disjoint (outputRegion (s.gpr .x0)) ∧
    (expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")).Disjoint (outputRegion (s.gpr .x0)) ∧
    ExpandedArtifact s.mem (s.syms "VG_MLDSA_NTT_EXPANDED") ∧ Reduced s.mem (s.gpr .x1)
  post s t := PositivePolyIs t.mem (s.gpr .x0) (ntt (polyAt s.mem (s.gpr .x1)))
  pub s t := s.gpr .x0=t.gpr .x0 ∧ s.gpr .x1=t.gpr .x1 ∧ s.sp=t.sp ∧
    s.syms "VG_MLDSA_NTT_EXPANDED"=t.syms "VG_MLDSA_NTT_EXPANDED"

theorem positiveNttOut_correct (s : State) (hp : positiveNttOutK.pre s) :
    ∃ trace t, Exec isa outNtt s trace t ∧ abiPreserved s t ∧ positiveNttOutK.post s t := by
  obtain ⟨htr,hw,hr,hio,hsep,ht,hred⟩ := hp
  obtain ⟨tr,t,he,hk,hf,hm⟩ := outNtt_words_ok ht htr hr hw hsep
  have hv := outMemory_field_disjoint (m := s.mem) (p := s.gpr .x0) ⟨hred,rfl⟩ hio
  rw [← hm] at hv
  refine ⟨tr,t,he,⟨?_,hk.sp,hk.vcs⟩,hv.bound,hv.value⟩
  intro r hr
  apply hk.gpr r
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem positiveNttOut_ct : ConstantTime isa positiveNttOutK.pre positiveNttOutK.pub outNtt := by
  intro s t tr₁ tr₂ s' t' _ _ hp he₁ he₂
  apply outNtt_ct s t tr₁ tr₂ s' t' trivial trivial ?_ he₁ he₂
  refine ⟨VG.Proof.MlKem.AArch64.agree_of hp.2.2.1 ?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.1
    · exact hp.2.1
  · intro name hn
    have he : name="VG_MLDSA_NTT_EXPANDED" := by simpa only [List.mem_singleton] using hn
    subst name; exact hp.2.2.2

end VG.Proof.MlDsa.AArch64.Optimized

end

/-! ## From `NttOutVerified.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

theorem positiveNttOut_pre {s : State}
    (h : (positiveNttOutContract (abi.withConsts nttConsts)).pre s) : positiveNttOutK.pre s := by
  sig_pre [positiveNttOutContract,positiveNttOutSig,abi,argRegs,nttConsts_eq,Abi.withConsts,
    Abi.constRegions,Abi.constsHeld,TableConstants.staticNttWords_length,stackBelow] at h
  obtain ⟨hd,held,_,hsep,_,ht,hw,hio,_,_,hred⟩ := h
  have hrd : s.rd=[outputRegion (s.gpr .x1),expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")] := by
    rw [← List.take_append_drop (s.rd.length-1) s.rd,ht,hd]
    rfl
  refine ⟨by rw [hrd]; simp,by rw [hw]; simp [outputRegion],by rw [hrd]; simp,
    hio.symm,?_,?_,hred⟩
  · exact hsep _ (by rw [hw]; simp [outputRegion])
  · intro i hi
    have eq (xs : List (BitVec 64)) (j : Nat) (hj : j<xs.length) : xs.getD j 0=xs[j]! := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,getElem!_pos xs j hj]
    exact (held i hi).trans (eq _ _ (by rw [TableConstants.staticNttWords_length]; exact hi))

theorem positiveNttOut_spec_pre {s : State}
    (hrd : s.rd=[outputRegion (s.gpr .x1),expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")])
    (hwr : s.wr=[outputRegion (s.gpr .x0)])
    (held : ∀ i<488,s.mem.readW (s.syms "VG_MLDSA_NTT_EXPANDED"+BitVec.ofNat 64 (8*i)) 64=
      staticNttWords.getD i 0)
    (hfit : (s.syms "VG_MLDSA_NTT_EXPANDED").toNat+3904≤2^64)
    (hsep : (expandedRegion (s.syms "VG_MLDSA_NTT_EXPANDED")).Disjoint (outputRegion (s.gpr .x0)))
    (hal : (s.syms "VG_MLDSA_NTT_EXPANDED").toNat%64=0)
    (hio : (outputRegion (s.gpr .x0)).Disjoint (outputRegion (s.gpr .x1)))
    (hpfit : (s.gpr .x0).toNat+1024≤2^64) (hsfit : (s.gpr .x1).toNat+1024≤2^64)
    (hred : Reduced s.mem (s.gpr .x1)) :
    (positiveNttOutContract (abi.withConsts nttConsts)).pre s := by
  sig_pre [positiveNttOutContract,positiveNttOutSig,abi,argRegs,nttConsts_eq,Abi.withConsts,
    Abi.constRegions,Abi.constsHeld,TableConstants.staticNttWords_length,stackBelow]
  refine ⟨by rw [hrd]; rfl,held,hfit,?_,hal,by rw [hrd]; rfl,hwr,hio,hpfit,hsfit,hred⟩
  intro r hr
  rw [hwr] at hr
  have he := List.mem_singleton.mp hr
  subst r
  exact hsep

def nttOutSat : State := { nttSat with
  gpr := fun r => if r=.x0 then 8192 else if r=.x1 then 4096 else 0
  rd := [⟨4096,1024⟩,⟨65536,3904⟩]
  wr := [⟨8192,1024⟩] }

theorem positiveNttOut_sat : (positiveNttOutContract (abi.withConsts nttConsts)).pre nttOutSat := by
  apply positiveNttOut_spec_pre (s:=nttOutSat) rfl rfl
  · simpa only [nttOutSat,show nttSat.syms "VG_MLDSA_NTT_EXPANDED"=65536 from rfl] using nttSat_held
  · decide
  · exact Region.disjoint_of_sep (by decide)
  · decide
  · exact Region.disjoint_of_sep (by decide)
  · decide
  · decide
  · simpa only [nttOutSat,nttSat,show (Reg.x1=Reg.x0)=False from propext (by decide),ite_false,ite_true] using nttSat_reduced

theorem positiveNttOut_verified : Verified target outNtt
    (positiveNttOutContract (abi.withConsts nttConsts)) := by
  refine Verified.of_correct positiveNttOut_correct positiveNttOut_ct
    { pre := fun _ h => positiveNttOut_pre h,post := ?_,pub := ?_,sat := ⟨nttOutSat,positiveNttOut_sat⟩ }
  · intro s t _ h
    sig_post [positiveNttOutContract,positiveNttOutSig,abi,argRegs,Abi.withConsts,nttConsts_eq]
    exact h
  · intro s t _ _ h
    sig_pub [positiveNttOutContract,positiveNttOutSig,abi,argRegs,Abi.withConsts,nttConsts_eq] at h
    exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

end VG.Proof.MlDsa.AArch64.Optimized

end
