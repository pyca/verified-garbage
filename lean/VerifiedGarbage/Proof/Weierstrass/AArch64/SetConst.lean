module

public import VerifiedGarbage.Impl.Weierstrass.AArch64
import VerifiedGarbage.Proof.Mont.AArch64.Blocks
public import VerifiedGarbage.Proof.Mont.AArch64.Words
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Ed25519.AArch64.Step
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TacticTemplate

/-!
# Short Weierstrass curves on AArch64: constants

`setConst n o x` writes `x` to `[o]` (`setConst_ok`), changing only `[o]`
and `x1`, and keeping the regions; the Montgomery products' functions
(`MontFnG.lean`) write their modulus with it.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-- `[o] = t`, as `Outside` and the word written. -/
theorem st_out {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {o : Nat}
    (ho : o + 8 ≤ size) (ho8 : o % 8 = 0) (t : Reg) :
    WP isa (.block [st t o]) s fun s' => s'.mem = s.mem.writeW (off base o) (s.gpr t) ∧
      KeepRegs [] s s' ∧ s'.gpr = s.gpr :=
  WP.mono (st_ok hs ho ho8 t) fun s' e => by subst e; exact ⟨rfl, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, rfl⟩

/-! ## Constants -/

theorem setConst_eq (n o x : Nat) : setConst n o x = (List.range n).flatMap (constStep o x) := rfl

theorem constSteps_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {o x : Nat}
    (ho8 : o % 8 = 0) : ∀ k, o + 8 * k ≤ size →
    WP isa (.block ((List.range k).flatMap (constStep o x))) s fun s' =>
      (∀ j < k, word s'.mem base (o + 8 * j) = BitVec.ofNat 64 (x >>> (64 * j))) ∧
      (k ≠ 0 → s'.gpr .x1 = constWord x (k - 1)) ∧ KeepRegs [.x1] s s' ∧ Outside base o (8 * k) s.mem s'.mem
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd rfl h, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩,
      Outside.refl _ _ _ _⟩
  | k + 1, hk => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (constSteps_ok hs ho8 k (by omega_using [hk])) fun s₁ ⟨e₁, l₁, k₁, O₁⟩ => ?_
    have hs₁ := hs.of_keepRegs k₁ (by decide)
    rw [constStep, WP.block_append_iff]
    have hw : WP isa (.block (if k ≠ 0 ∧ constWord x k = constWord x (k - 1) then []
        else const64 .x1 (constWord x k))) s₁ fun t => t.gpr .x1 = constWord x k ∧ Keeps [.x1] s₁ t := by
      split
      · next h => exact WP.block_nil ⟨(l₁ h.1).trans h.2.symm, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      · exact const64_ok s₁ .x1 _
    refine WP.mono hw fun s₂ ⟨v₂, k₂⟩ => ?_
    have hs₂ := hs₁.of_keeps k₂ (by decide)
    refine WP.mono (st_out hs₂ (o := o + 8 * k) (by omega_using [hk]) (by omega_using [ho8]) .x1) fun s₃ ⟨m₃, k₃, g₃⟩ => ?_
    rw [v₂, k₂.mem] at m₃
    have O₂ : Outside base (o + 8 * k) 8 s₁.mem s₃.mem := by
      rw [m₃]; exact writeW_outside _ _ _ (by omega_using [hk, hn])
    refine ⟨fun j hj => ?_, fun _ => by rw [g₃, v₂]; rfl, (k₁.trans ((Keeps.regs k₂).trans (k₃.mono (by simp)))),
      (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₂.mono (by omega_using []) (by omega_using []))⟩
    rcases Nat.lt_or_ge j k with h | h
    · rw [O₂.word (by omega_using [h]) (by omega_using [hk, hn, hj]), e₁ j h]
    · obtain rfl : j = k := by omega_using [hj, h]
      rw [m₃, word_writeW_self]; rfl

/-- `[o] = x`. -/
theorem setConst_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {n o x : Nat}
    (ho : o + 8 * n ≤ size) (ho8 : o % 8 = 0) (hx : x < 2 ^ (64 * n)) :
    WP isa (.block (setConst n o x)) s fun s' =>
      wordsVal s'.mem base o n = x ∧ KeepRegs [.x1] s s' ∧ Outside base o (8 * n) s.mem s'.mem := by
  rw [setConst_eq]
  exact WP.mono (constSteps_ok hs ho8 n ho) fun s' ⟨e, _, k, O⟩ =>
    ⟨wordsVal_of_shifts _ _ o n x hx e, k, O⟩

/-! ## Constants by their parts that are not zero -/

private theorem part_bit (v : BitVec 64) (k : Nat) (hk : k < 4) (j : Nat) (hj : j < 64) :
    ((v.extractLsb' (16 * k) 16).setWidth 64 <<< (16 * k)).getLsbD j = (decide (j / 16 = k) && v.getLsbD j) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h : j / 16 = k
  · simp [show 16 * k + (j - 16 * k) = j by omega_arith, h, hj, show ¬ j < 16 * k by omega_arith,
      show j - 16 * k < 64 by omega_arith, show j - 16 * k < 16 by omega_arith]
  · rw [decide_eq_false h]
    by_cases h' : j < 16 * k
    · simp [h']
    · simp [show ¬ j - 16 * k < 16 by omega_arith]

private theorem mask_bit (k j : Nat) (hj : j < 64) :
    (~~~((0xFFFF : BitVec 64) <<< (16 * k))).getLsbD j = !decide (j / 16 = k) := by
  rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, show (0xFFFF : BitVec 64) = (BitVec.allOnes 16).setWidth 64 from rfl,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : j / 16 = k
  · simp [h, hj, show ¬ j < 16 * k by omega_arith, show j - 16 * k < 64 by omega_arith, show j - 16 * k < 16 by omega_arith]
  · by_cases h' : j < 16 * k
    · simp [h, hj, h']
    · simp [h, hj, show ¬ j - 16 * k < 16 by omega_arith]

/-- The `movk`s of the parts `is`, in order. -/
private theorem movks_ok (r : Reg) (v : BitVec 64) : ∀ (is : List Nat) (s : State), (∀ i ∈ is, i < 4) →
    WP isa (.block (is.map fun i => .movk .x r (v.extractLsb' (16 * i) 16) i)) s fun t =>
      (∀ j < 64, (t.gpr r).getLsbD j = if j / 16 ∈ is then v.getLsbD j else (s.gpr r).getLsbD j) ∧ Keeps [r] s t
  | [], s, _ => WP.block_nil ⟨fun _ _ => by simp, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | i :: is, s, h => by
    have hi := h i (by simp)
    rw [List.map_cons, ← List.singleton_append, WP.block_append_iff]
    have h₁ : WP isa (.block [.movk .x r (v.extractLsb' (16 * i) 16) i]) s fun t =>
        t.gpr r = (s.gpr r &&& ~~~((0xFFFF : BitVec 64) <<< (16 * i))) |||
          ((v.extractLsb' (16 * i) 16).setWidth 64 <<< (16 * i)) ∧ Keeps [r] s t := by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
        show 16 * i < Size.x.bits from (by change 16 * i < 64; omega_arith), ite_true, RegUpd.gpr_write_self,
        BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
      refine ⟨trivial, ⟨fun r' hr => ?_, rfl, rfl, rfl, rfl⟩⟩
      exact RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hr)
    refine WP.mono h₁ fun s₁ ⟨e₁, k₁⟩ => WP.mono (movks_ok r v is s₁ fun i hi => h i (List.mem_cons_of_mem _ hi))
      fun t ⟨e, k⟩ => ⟨fun j hj => ?_, k₁.trans k⟩
    rw [e j hj, e₁, BitVec.getLsbD_or, BitVec.getLsbD_and, mask_bit i j hj, part_bit v i hi j hj]
    by_cases hm : j / 16 ∈ is
    · simp [hm]
    · by_cases hji : j / 16 = i <;> simp [hm, hji]

theorem tight64_ok (s : State) (r : Reg) (v : BitVec 64) :
    WP isa (.block (tight64 r v)) s fun t => t.gpr r = v ∧ Keeps [r] s t := by
  have hz : ∀ j < 64, j / 16 ∉ parts64 v → v.getLsbD j = false := fun j hj hm => by
    have h0 : v.extractLsb' (16 * (j / 16)) 16 = 0 := by
      apply Decidable.byContradiction
      intro h
      exact hm (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega_arith), by simpa using h⟩)
    have := congrArg (fun x => x.getLsbD (j % 16)) h0
    simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt, Nat.div_add_mod] using this
  have hlt : ∀ i ∈ parts64 v, i < 4 := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
  unfold tight64
  split
  · rename_i e
    have hv : v = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [hz j hj (by rw [e]; simp)]; simp
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide,
      ite_true, RegUpd.gpr_write_self, Option.some.injEq, exists_eq_left']
    refine ⟨by rw [hv]; rfl, ⟨fun r' hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    exact RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hr)
  · rename_i i is e
    rw [e] at hlt hz
    have hi := hlt i (by simp)
    rw [← List.singleton_append, WP.block_append_iff]
    have h₁ : WP isa (.block [.movz .x r (v.extractLsb' (16 * i) 16) i]) s fun t =>
        t.gpr r = (v.extractLsb' (16 * i) 16).setWidth 64 <<< (16 * i) ∧ Keeps [r] s t := by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec,
        show 16 * i < Size.x.bits from (by change 16 * i < 64; omega_arith), ite_true, RegUpd.gpr_write_self,
        BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
      refine ⟨trivial, ⟨fun r' hr => ?_, rfl, rfl, rfl, rfl⟩⟩
      exact RegUpd.gpr_write_of_ne _ _ _ (by simpa only [List.mem_singleton] using hr)
    refine WP.mono h₁ fun s₁ ⟨e₁, k₁⟩ => WP.mono (movks_ok r v is s₁ fun i hi => hlt i (List.mem_cons_of_mem _ hi))
      fun t ⟨et, k⟩ => ⟨?_, k₁.trans k⟩
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [et j hj, e₁, part_bit v i hi j hj]
    by_cases hm : j / 16 ∈ is
    · simp [hm]
    · by_cases hji : j / 16 = i
      · simp [hji]
      · rw [hz j hj (by simp [hm, hji])]; simp [hm, hji]

/-- What `setConst` does, of any code `set`. -/
def SetOk (set : Nat → Nat → Nat → List Instr) : Prop :=
  ∀ {s : State} {base : Addr} {size : Nat}, Scr s base size → ∀ {n o x : Nat}, o + 8 * n ≤ size → o % 8 = 0 →
    x < 2 ^ (64 * n) → WP isa (.block (set n o x)) s fun s' =>
      wordsVal s'.mem base o n = x ∧ KeepRegs [.x1] s s' ∧ Outside base o (8 * n) s.mem s'.mem

theorem setConst_setOk : SetOk setConst := fun hs _ _ _ ho ho8 hx => setConst_ok hs ho ho8 hx

private theorem tightSteps_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {o x : Nat}
    (ho8 : o % 8 = 0) : ∀ k, o + 8 * k ≤ size →
    WP isa (.block (setTight k o x)) s fun s' =>
      (∀ j < k, word s'.mem base (o + 8 * j) = BitVec.ofNat 64 (x >>> (64 * j))) ∧
      KeepRegs [.x1] s s' ∧ Outside base o (8 * k) s.mem s'.mem
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), ⟨fun _ _ => rfl, rfl, rfl, rfl⟩,
      Outside.refl _ _ _ _⟩
  | k + 1, hk => by
    have hn := hs.nowrap
    rw [setTight, List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (tightSteps_ok hs ho8 k (by omega_using [hk])) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
    have hs₁ := hs.of_keepRegs k₁ (by decide)
    rw [WP.block_append_iff]
    refine WP.mono (tight64_ok s₁ .x1 _) fun s₂ ⟨v₂, k₂⟩ => ?_
    have hs₂ := hs₁.of_keeps k₂ (by decide)
    refine WP.mono (st_out hs₂ (o := o + 8 * k) (by omega_using [hk]) (by omega_using [ho8]) .x1) fun s₃ ⟨m₃, k₃, _⟩ => ?_
    rw [v₂, k₂.mem] at m₃
    have O₂ : Outside base (o + 8 * k) 8 s₁.mem s₃.mem := by
      rw [m₃]; exact writeW_outside _ _ _ (by omega_using [hk, hn])
    refine ⟨fun j hj => ?_, (k₁.trans ((Keeps.regs k₂).trans (k₃.mono (by simp)))),
      (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₂.mono (by omega_using []) (by omega_using []))⟩
    rcases Nat.lt_or_ge j k with h | h
    · rw [O₂.word (by omega_using [h]) (by omega_using [hk, hn, hj]), e₁ j h]
    · obtain rfl : j = k := by omega_using [hj, h]
      rw [m₃, word_writeW_self]

theorem setTight_setOk : SetOk setTight := fun hs _ o x ho ho8 hx =>
  WP.mono (tightSteps_ok hs ho8 _ ho) fun _ ⟨e, k, O⟩ => ⟨wordsVal_of_shifts _ _ o _ x hx e, k, O⟩

end VG.Proof.Weierstrass.AArch64
