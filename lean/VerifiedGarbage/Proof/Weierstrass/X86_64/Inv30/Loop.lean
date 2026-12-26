module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Math
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# The P-384 AVX2 inversion on x86-64: the loop of passes

The loop's body is the second half of a pass (`secondHalf_ok`), the count's decrement, and but in
its last turn the first half of the next pass (`firstHalf_ok`) and the count's test. Before each
turn the state is `Head`: the update's inputs before the second group (`T2`), the second group's
words, and as integers the lanes' invariant (`LInv`) and the divsteps' state.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv30
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr Rot group cntDec K60 CNT G0 FH GH FI GAM64 GAM128 G0B FIB U1 Q1 V1
  R1 AOLD BOLD)
open VG.Proof.Divstep52 (Regs Word run mat halfDelta Mat)

local notation "DS" => VG.Proof.Divstep52.State
local notation "word" => VG.Proof.Divstep52.word

/-! ## The count -/

theorem zf_setMem (t : State) (m : Mem) : (setMem t m).zf = t.zf := rfl
theorem zf_setReg (t : State) (r : Reg) (v : BitVec 64) : (t.setReg r v).zf = t.zf := rfl
theorem zf_arithFlags (t : State) (x : BitVec 64) (c o : Bool) : (arithFlags t x c o).zf = some (x == 0) := rfl

theorem ne_eval {m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 ^ 64) :
    (some (!(BitVec.ofNat 64 m - 1 == 0)) : Option Bool) = some (decide (m ≠ 1)) := by
  rw [Inv52.ofNat_sub_one h1 h2]
  by_cases hm : m = 1
  · subst hm; decide
  · have : BitVec.ofNat 64 (m - 1) ≠ 0 := by
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hb : (BitVec.ofNat 64 (m - 1) == 0) = false := by
      cases hb : (BitVec.ofNat 64 (m - 1) == 0)
      · rfl
      · exact absurd (beq_iff_eq.mp hb) this
    simp only [hb, Bool.not_false, ne_eq, hm, not_false_eq_true, decide_true]

/-- The count's decrement. -/
theorem dec30_ok {s : State} (hF : FrameOk s) {m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 ^ 64)
    (hc : sl s.mem (s.gpr .rdi) CNT 64 = BitVec.ofNat 64 m) :
    WP isa (.block cntDec) s fun s' =>
      SFr [.rax] s s' ∧ isa.eval .ne s' = some (decide (m ≠ 1)) ∧
        s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 CNT) (BitVec.ofNat 64 (m - 1)) := by
  have hw := fr_wr hF (o := CNT) (k := 8) (by decide)
  rw [ea_fr] at hw
  have hl : s.load64 (s.gpr .rdi + BitVec.ofNat 64 CNT) = some (sl s.mem (s.gpr .rdi) CNT 64) := by
    rw [← ea_fr]; exact load64_fr hF (by decide)
  irun [cntDec, hl, store64_eq, ea_fr, ne_eq, reduceCtorEq, not_false_eq_true,
    RegUpd.wr_setReg, RegUpd.wr_arithFlags, RegUpd.wr_setFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hw,
    RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  refine ⟨?_, ?_, ?_⟩
  · sfr
  · simp only [eval]
    rw [zf_setMem, zf_setReg, zf_arithFlags, hc]
    exact ne_eval h1 h2
  · simp only [mem_setMem, hc, Inv52.ofNat_sub_one h1 h2]

/-- The count's test. -/
theorem cmp30_ok {s : State} (hF : FrameOk s) {m : Nat} (h2 : m < 2 ^ 64)
    (hc : sl s.mem (s.gpr .rdi) CNT 64 = BitVec.ofNat 64 m) :
    WP isa (.block [.cmpMemImm (fr CNT) 0]) s fun s' =>
      SFr [] s s' ∧ s'.mem = s.mem ∧ isa.eval .ne s' = some (decide (m ≠ 0)) := by
  have hl : s.load64 (s.gpr .rdi + BitVec.ofNat 64 CNT) = some (sl s.mem (s.gpr .rdi) CNT 64) := by
    rw [← ea_fr]; exact load64_fr hF (by decide)
  irun [hl, ea_fr]
  refine ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  simp only [eval, cmpFlags]
  rw [zf_arithFlags, hc, show BitVec.signExtend 64 (0 : BitVec 32) = 0 from rfl, show ∀ x : BitVec 64, x - 0 = x from BitVec.sub_zero]
  by_cases hm : m = 0
  · subst hm; decide
  · have : BitVec.ofNat 64 m ≠ 0 := by
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt h2] at this
      omega
    have hb : (BitVec.ofNat 64 m == 0) = false := by
      cases hb : (BitVec.ofNat 64 m == 0)
      · rfl
      · exact absurd (beq_iff_eq.mp hb) this
    simp only [Option.map_some, hb, Bool.not_false, ne_eq, hm, not_false_eq_true, decide_true]

/-! ## Through the count's instructions -/

/-- Memory but the count's slot as before. -/
def MemC (sp : Addr) (s s' : State) : Prop :=
  ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ CNT ∨ CNT + 8 ≤ o) → sl s'.mem sp o n = sl s.mem sp o n

theorem T_reset {U : UIn} {f g0 fh gh : BitVec 64} {sp : Addr} {m0 : Mem} {p i : Nat} {s s' : State}
    (h : T U f g0 fh gh sp m0 p i s) (g : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r) (xm : s'.xmm = s.xmm)
    (yh : s'.ymmHi = s.ymmHi) (hw : s'.wr = s.wr) (hm : MemC sp s s') : T U f g0 fh gh sp s'.mem p i s' := by
  obtain ⟨hB, hP, hS, -⟩ := h
  have hsp : s.gpr .rdi = sp := hS.2.1
  have sk : SKeep s s' := ⟨xm, yh, fun o k h1 h2 => by
      simp only [fq, g .rdi (by decide), hsp]
      rw [hm _ _ (by decide) (by omega) (.inr (by simp only [CNT, BIASV] at h1 ⊢; omega))],
    g .rdi (by decide), hw⟩
  exact ⟨hB.of_skeep sk, hP.of_skeep sk, Inv52.Sc1.of hS (hB.of_skeep sk).frame.ifma (g _ (by decide))
    (g _ (by decide)) (g _ (by decide)) (g _ (by decide)) (g _ (by decide)) fun o h1 h2 =>
      hm o 64 (by decide) (by simp only [GAM128] at h2; omega) (.inr (by simp only [G0, CNT] at h1 ⊢; omega)),
    fun _ _ _ _ => rfl⟩

set_option linter.unusedSimpArgs false in
theorem slots2_ge (v : V2) (i : Nat) : ∀ q ∈ slots2 v i, CNT + 8 ≤ q.1 := by
  simp only [slots2, List.forall_mem_append]
  and_intros <;> (try split) <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true,
      G0, AOLD, BOLD, FI, G0B, FH, GH, V1, R1, U1, Q1, CA, CAS, CB, CBS, FIB, LL, J64, J128, CNT] <;> decide

set_option linter.unusedSimpArgs false in
theorem regs2_ne (v : V2) (i : Nat) : ∀ q ∈ regs2 v i, q.1 ≠ .rax := by
  simp only [regs2, List.forall_mem_append]
  and_intros <;> (try split) <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, implies_true, and_true,
      ne_eq, reduceCtorEq, not_false_eq_true]

theorem T2_reset {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p i : Nat} {s s' : State}
    (h : T2 U v sp m0 p i s) (g : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r) (xm : s'.xmm = s.xmm)
    (yh : s'.ymmHi = s.ymmHi) (hw : s'.wr = s.wr) (hm : MemC sp s s') : T2 U v sp s'.mem p i s' := by
  obtain ⟨hB, hP, hsp, hsl, hrg, -⟩ := h
  have sk : SKeep s s' := ⟨xm, yh, fun o k h1 h2 => by
      simp only [fq, g .rdi (by decide), hsp]
      rw [hm _ _ (by decide) (by omega) (.inr (by simp only [CNT, BIASV] at h1 ⊢; omega))],
    g .rdi (by decide), hw⟩
  refine ⟨hB.of_skeep sk, hP.of_skeep sk, (g _ (by decide)).trans hsp, fun q hq => ?_, fun q hq => ?_,
    fun _ _ _ _ _ _ _ => rfl⟩
  · have a := slots2_ge v i q hq
    have b := slots2_lt v i q hq
    rw [hm _ _ (by decide) (by simp only [CBS] at b; omega) (.inr a)]
    exact hsl q hq
  · rw [g _ (regs2_ne v i q hq)]; exact hrg q hq

end VG.Proof.Weierstrass.X86_64.Inv30
