module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Piece
public import VerifiedGarbage.Proof.X25519.X86_64.Step
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# The P-384 AVX2 inversion on x86-64: the limbs into words, run

`d`'s limbs at the frame, added into seven words in `r8 … r14`
(`Impl.Weierstrass.X86_64.Inv30.limbToWord`): each block adds `wpiece` of
its limb's word into its word (`ltw_ok`), and all of them leave the words
`wordUpTo` (`ltws_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv30
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans)

theorem load64_fr {s : State} (h : FrameOk s) {o : Nat} (hk : o + 8 ≤ FRAME) :
    s.load64 (s.ea (fr o)) = some (sl s.mem (s.gpr .rsp) o 64) := by
  have hr := fr_rw h hk
  rw [ea_fr] at hr ⊢
  simp only [State.load64, hr, ite_true, sl]

/-- Closes `Keeps [rax, r] s s'` after a run that writes registers and flags only. -/
macro "keeps2" : tactic => `(tactic| (
  refine ⟨fun q hq => ?_, by simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags],
    by simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, RegUpd.rd_arithFlags],
    by simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, RegUpd.wr_arithFlags]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hq.1, hq.2, ↓reduceIte]))

/-- A limb shifted, added into `r`. -/
theorem ltw1_ok {s : State} (hF : FrameOk s) {o : Nat} (ho : o + 8 ≤ FRAME) {r : Reg} (hr : r ≠ .rax)
    (op : ShiftOp) (hop : op = .shl ∨ op = .shr) {n : Nat} (hn : 1 ≤ n ∧ n ≤ 63) :
    WP isa (.block [.mov .rax (.mem (fr o)), .shift op .rax n, .alu .add r (.reg .rax)]) s fun s' =>
      s'.gpr r = s.gpr r + (if op = .shl then sl s.mem (s.gpr .rsp) o 64 <<< n else sl s.mem (s.gpr .rsp) o 64 >>> n) ∧
      Keeps [.rax, r] s s' := by
  rcases hop with rfl | rfl
  · irun [load64_fr hF ho, hn, hr]
    keeps2
  · irun [load64_fr hF ho, hn, hr]
    keeps2

/-- A limb added into `r`. -/
theorem ltw0_ok {s : State} (hF : FrameOk s) {o : Nat} (ho : o + 8 ≤ FRAME) {r : Reg} (hr : r ≠ .rax) :
    WP isa (.block [.mov .rax (.mem (fr o)), .alu .add r (.reg .rax)]) s fun s' =>
      s'.gpr r = s.gpr r + sl s.mem (s.gpr .rsp) o 64 ∧ Keeps [.rax, r] s s' := by
  irun [load64_fr hF ho, hr]
  keeps2

/-- The top limb sign-extended from its low 32 bits, shifted, added into `r`. -/
theorem ltwT_ok {s : State} (hF : FrameOk s) {o : Nat} (ho : o + 8 ≤ FRAME) {r : Reg} (hr : r ≠ .rax)
    (op : ShiftOp) (hop : op = .shl ∨ op = .sar) {n : Nat} (hn : 1 ≤ n ∧ n ≤ 63) :
    WP isa (.block [.mov .rax (.mem (fr o)), .shift .shl .rax 32, .shift .sar .rax 32, .shift op .rax n,
      .alu .add r (.reg .rax)]) s fun s' =>
      s'.gpr r = s.gpr r + (if op = .shl then (sl s.mem (s.gpr .rsp) o 64 <<< 32).sshiftRight 32 <<< n
        else ((sl s.mem (s.gpr .rsp) o 64 <<< 32).sshiftRight 32).sshiftRight n) ∧
      Keeps [.rax, r] s s' := by
  have h32 : 1 ≤ 32 ∧ 32 ≤ 63 := by decide
  rcases hop with rfl | rfl
  · irun [load64_fr hF ho, hn, h32, hr]
    keeps2
  · irun [load64_fr hF ho, hn, h32, hr]
    keeps2

theorem FrameOk.of_rsp {s t : State} (h : FrameOk s) (hg : t.gpr .rsp = s.gpr .rsp) (hw : t.wr = s.wr) :
    FrameOk t := by
  unfold FrameOk; rw [hw, hg]; exact h

theorem w_ne_rax : ∀ i, i < 7 → w i ≠ .rax := by decide

set_option linter.unusedSimpArgs false in
/-- One block of the limbs into words: `wpiece` of limb `j` (its lane-2 word at the frame) added into word `i`. -/
theorem ltw_ok {s : State} (hF : FrameOk s) {j i : Nat} (hj : j < 13) (hi : i < 7) :
    WP isa (.block (limbToWord j i)) s fun s' =>
      s'.gpr (w i) = s.gpr (w i) + wpiece (sl s.mem (s.gpr .rsp) (XV + 32 * j + 8 * 2) 64) j i ∧
      Keeps [.rax, w i] s s' := by
  have hr := w_ne_rax i hi
  have ho : XV + 32 * j + 8 * 2 + 8 ≤ FRAME := by simp only [XV, FRAME]; omega
  unfold limbToWord wpiece xl
  dsimp only
  split_ifs <;> (try simp only [sext, List.cons_append, List.singleton_append, List.nil_append, List.append_nil])
  all_goals first
    | exact WP.block_nil ⟨(BitVec.add_zero _).symm, fun _ _ => rfl, rfl, rfl, rfl⟩
    | (exfalso; omega)
    | exact ltwT_ok hF ho hr .shl (.inl rfl) (by omega)
    | exact (ltwT_ok hF ho hr .sar (.inr rfl) (by omega)).mono fun s' h => ⟨by rw [h.1]; rfl, h.2⟩
    | exact ltw1_ok hF ho hr .shl (.inl rfl) (by omega)
    | exact (ltw1_ok hF ho hr .shr (.inr rfl) (by omega)).mono fun s' h => ⟨by rw [h.1]; rfl, h.2⟩
    | exact ltw0_ok (o := XV + 32 * j + 8 * 2) hF ho hr

/-- The registers the limbs into words write. -/
def ltwRegs : List Reg := [.rax, .r8, .r9, .r10, .r11, .r12, .r13, .r14]

theorem w_mem : ∀ i, i < 7 → w i ∈ ltwRegs := by decide
theorem w_inj : ∀ i, i < 7 → ∀ i', i' < 7 → w i' = w i → i' = i := by decide

/-- Limb `j`'s blocks for words `0 … k - 1`. -/
theorem ltwRow_ok {s : State} (hF : FrameOk s) {j : Nat} (hj : j < 13) (a : Nat → BitVec 64)
    (ha : ∀ j', sl s.mem (s.gpr .rsp) (XV + 32 * j' + 8 * 2) 64 = a j') :
    ∀ k, k ≤ 7 → WP isa (.block ((List.range k).flatMap (limbToWord j))) s fun s' =>
      (∀ i, i < 7 → s'.gpr (w i) = if i < k then s.gpr (w i) + wpiece (a j) j i else s.gpr (w i)) ∧
      Keeps ltwRegs s s'
  | 0, _ => WP.block_nil ⟨fun _ _ => by rw [ite_eq_right (Nat.not_lt_zero _)], fun _ _ => rfl, rfl, rfl, rfl⟩
  | k + 1, hk => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    apply WP.block_append
    refine (ltwRow_ok hF hj a ha k (by omega)).mono fun s1 ⟨h1, k1⟩ => ?_
    have hF1 : FrameOk s1 := hF.of_rsp (k1.1 .rsp (by decide)) k1.2.2.2
    refine (ltw_ok hF1 hj (i := k) (by omega)).mono fun s2 ⟨h2, k2⟩ => ⟨fun i hi => ?_, ?_⟩
    · rw [show s1.mem = s.mem from k1.2.1, show s1.gpr .rsp = s.gpr .rsp from k1.1 .rsp (by decide), ha] at h2
      by_cases e : i = k
      · subst e; rw [h2, h1 i hi, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
      · have hne : w i ∉ [Reg.rax, w k] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨w_ne_rax i hi, fun h' => e (w_inj k (by omega) i hi h')⟩
        rw [k2.1 _ hne, h1 i hi]
        by_cases h3 : i < k
        · rw [ite_eq_left h3, ite_eq_left (by omega)]
        · rw [ite_eq_right h3, ite_eq_right (by omega)]
    · exact k1.trans (k2.mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · decide
        · exact w_mem k (by omega))

/-- Limbs `0 … n - 1` into the words. -/
theorem ltws_ok {s : State} (hF : FrameOk s) (a : Nat → BitVec 64)
    (ha : ∀ j', sl s.mem (s.gpr .rsp) (XV + 32 * j' + 8 * 2) 64 = a j') :
    ∀ n, n ≤ 13 → WP isa (.block ((List.range n).flatMap fun j => (List.range 7).flatMap (limbToWord j))) s
      fun s' => (∀ i, i < 7 → s'.gpr (w i) = s.gpr (w i) + wordUpTo a i n) ∧ Keeps ltwRegs s s'
  | 0, _ => WP.block_nil ⟨fun _ _ => (BitVec.add_zero _).symm, fun _ _ => rfl, rfl, rfl, rfl⟩
  | n + 1, hn => by
    rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    apply WP.block_append
    refine (ltws_ok hF a ha n (by omega)).mono fun s1 ⟨h1, k1⟩ => ?_
    have hF1 : FrameOk s1 := hF.of_rsp (k1.1 .rsp (by decide)) k1.2.2.2
    have ha1 : ∀ j', sl s1.mem (s1.gpr .rsp) (XV + 32 * j' + 8 * 2) 64 = a j' := fun j' => by
      rw [k1.2.1, k1.1 .rsp (by decide)]; exact ha j'
    refine (ltwRow_ok hF1 (j := n) (by omega) a ha1 7 (le_refl _)).mono fun s2 ⟨h2, k2⟩ =>
      ⟨fun i hi => ?_, k1.trans k2⟩
    rw [h2 i hi, ite_eq_left hi, h1 i hi, wordUpTo, BitVec.add_assoc]

end VG.Proof.Weierstrass.X86_64.Inv30
