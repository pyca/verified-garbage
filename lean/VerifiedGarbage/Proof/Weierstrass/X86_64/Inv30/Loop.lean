module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Math
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.X86_64.Inline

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
open VG.Proof.Poly1305.X86_64.Avx2 (qw)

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
      SFr [.rax] s s' ∧ isa.eval .ne s' = some (decide (m ≠ 1)) ∧ isa.eval .e s' = some (decide (m = 1)) ∧
        s'.mem = s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 CNT) (BitVec.ofNat 64 (m - 1)) := by
  have hw := fr_wr hF (o := CNT) (k := 8) (by decide)
  rw [ea_fr] at hw
  have hl : s.load64 (s.gpr .rdi + BitVec.ofNat 64 CNT) = some (sl s.mem (s.gpr .rdi) CNT 64) := by
    rw [← ea_fr]; exact load64_fr hF (by decide)
  irun [cntDec, hl, store64_eq, ea_fr, ne_eq, reduceCtorEq, not_false_eq_true,
    RegUpd.wr_setReg, RegUpd.wr_arithFlags, RegUpd.wr_setFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hw,
    RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  refine ⟨?_, ?_, ?_, ?_⟩
  · sfr
  · simp only [eval]
    rw [zf_setMem, zf_setReg, zf_arithFlags, hc]
    exact ne_eval h1 h2
  · simp only [eval]
    rw [zf_setMem, zf_setReg, zf_arithFlags, hc, Inv52.ofNat_sub_one h1 h2]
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
      simp only [hb, hm, decide_false]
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

/-! ## Words of the next pass -/

/-- `f_h` from the limbs of `R`: bits 26 to 89. -/
theorem fh_rep {l : Nat → BitVec 64} {R : Int} (h : Rep30 l R) : fhW (l 0) (l 1) (l 2) = word (R / 2 ^ 26) := by
  apply BitVec.eq_of_toNat_eq
  rw [fh_val (h.low 0 (by decide)) (h.low 1 (by decide))]
  have hR : R = (((l 0).toNat + (l 1).toNat * 2 ^ 30 + (l 2).toNat * 2 ^ 60 : Nat) : Int) +
      2 ^ 26 * (2 ^ 64 * ∑ j ∈ Finset.range 10, limbI l (3 + j) * (2 ^ 30) ^ j) := by
    rw [← h.val]; unfold val
    rw [show (13 : Nat) = 3 + 10 from rfl, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, limbI_lt l (show 0 < 12 by decide),
        limbI_lt l (show 1 < 12 by decide), limbI_lt l (show 2 < 12 by decide)]
      push_cast; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
  have e := VG.Proof.Divstep52.word_toNat (R / 2 ^ 26)
  have e2 : R / 2 ^ 26 % 2 ^ 64 = (((l 0).toNat + (l 1).toNat * 2 ^ 30 + (l 2).toNat * 2 ^ 60 : Nat) : Int) /
      2 ^ 26 % 2 ^ 64 := by
    rw [hR, Int.add_mul_ediv_left _ _ (by norm_num), Int.add_mul_emod_self_left]
  have : (((((l 0).toNat + (l 1).toNat * 2 ^ 30 + (l 2).toNat * 2 ^ 60) / 2 ^ 26 % 2 ^ 64 : Nat)) : Int) =
      (((l 0).toNat + (l 1).toNat * 2 ^ 30 + (l 2).toNat * 2 ^ 60 : Nat) : Int) / 2 ^ 26 % 2 ^ 64 := by
    push_cast; rfl
  omega

theorem limU_outL (U : UIn) {j : Nat} (hj : j < 12) (k : Nat) : limU U j k = outL U k j := by
  simp only [limU, outL, hj, ↓reduceIte]

theorem fhU_rep {U : UIn} {k : Nat} {R : Int} (h : Rep30 (outL U k) R) : fhU U k = word (R / 2 ^ 26) := by
  rw [fhU, limU_outL U (by decide), limU_outL U (by decide), limU_outL U (by decide)]
  exact fh_rep h

theorem shr6w {Y : Int} (h0 : 0 ≤ Y) (h1 : Y < 2 ^ 26) : word (64 * Y) >>> 6 = word Y := by
  rw [VG.Proof.Divstep52.word_shr]; congr 1; omega

theorem bG0_word {Y : Int} (h0 : 0 ≤ Y) (h1 : Y < 2 ^ 26) : bG0 (word (128 * Y + 2 ^ 60)) = word Y := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < 2 ^ 26 := by omega
  apply BitVec.eq_of_toNat_eq
  have hw : (word (128 * (n : Int) + 2 ^ 60)).toNat = 128 * n + 2 ^ 60 := by
    have := VG.Proof.Divstep52.word_toNat (128 * (n : Int) + 2 ^ 60); omega
  have hy : (word (n : Int)).toNat = n := by
    have := VG.Proof.Divstep52.word_toNat (n : Int); omega
  rw [hy, bG0, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hw,
    Nat.shiftRight_eq_div_pow, show (0x3ffffff : BitVec 32).toNat = 2 ^ 26 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ## The loop's states -/

/-- The words a group starts from, from `s`: the low `k` bits of `f` and `g`. -/
def wk (k : Nat) (s : DS) : Regs Word :=
  ⟨word (64 * (s.f % 2 ^ k)), word (128 * (s.g % 2 ^ k) + 2 ^ 60), word s.y⟩

/-- `51 j` steps from `(m, x)`: where the second group of pass `j + 1` starts. -/
def sj (M x : Int) (j : Nat) : DS := run halfDelta (VG.Proof.Divstep52.start M x) (51 * j)

/-- The slots the loop keeps. -/
def keepL' : List Nat := [K60, MASK33, SAV, SAV + 8, SAV + 16, SAV + 24]

theorem keepL'_sub {o : Nat} (h : o ∈ keepL') : o ∈ keepL ∧ (o + 8 ≤ CNT ∨ CNT + 8 ≤ o) := by
  simp only [keepL', keepL, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- What the second group's side work starts from, as integers: `s₁` its state, `σ` the pass's,
`Tw` the first group's matrix. -/
def VF (x : Int) (v : V2) (s1 : DS) (Tw : Mat) (σ : DS) : Prop :=
  v.f = word (s1.f % 2 ^ 25) ∧ v.g0b = word (s1.g % 2 ^ 25) ∧
  v.ka + v.u1 * v.fh + v.v1 * v.gh = word s1.f ∧ v.kd + v.q1 * v.fh + v.r1 * v.gh = word s1.g ∧
  v.u1 = word Tw.u ∧ v.v1 = word Tw.v ∧ v.q1 = word Tw.q ∧ v.r1 = word Tw.r ∧ Tw.RowsLe (2 ^ 26) ∧
  2 ^ 26 * s1.f = Tw.u * σ.f + Tw.v * σ.g ∧ 2 ^ 26 * s1.g = Tw.q * σ.f + Tw.r * σ.g ∧
  (x = 0 → s1.g = 0 ∧ Tw.v = 0 ∧ Tw.q = 0)

/-- The loop's common facts: `rdi`, the slots it keeps, the registers outside `PRegs`. -/
def LK (sp : Addr) (m1 : Mem) (s0 s : State) : Prop :=
  s.gpr .rdi = sp ∧ (∀ o ∈ keepL', sl s.mem sp o 64 = sl m1 sp o 64) ∧ Inv52.GKeep Inv52.PRegs s0 s

/-- Before a turn, `n` passes left (`n0 - n` done). -/
def Head (M x c : Int) (n0 : Nat) (sp : Addr) (m1 : Mem) (s0 : State) (n : Nat) (s : State) : Prop :=
  1 ≤ n ∧ n ≤ n0 ∧ LK sp m1 s0 s ∧ sl s.mem sp CNT 64 = BitVec.ofNat 64 n ∧
  ∃ (U : UIn) (v : V2) (T Tw : Mat) (σ : DS), T2 U v sp s.mem 8 0 s ∧
    Inv52.Chain (wk 25 (sj M x (n0 - n))) 0 firstHalf.2 s ∧ LInv M x c (M + (n0 - n : Nat) * M) U T σ ∧
    VF x v (sj M x (n0 - n)) Tw σ

/-- After the second half and the count's decrement. -/
def Mid (M x c : Int) (n0 : Nat) (sp : Addr) (m1 : Mem) (s0 : State) (n : Nat) (s : State) : Prop :=
  1 ≤ n ∧ n ≤ n0 ∧ LK sp m1 s0 s ∧ sl s.mem sp CNT 64 = BitVec.ofNat 64 (n - 1) ∧
  isa.eval .e s = some (decide (n = 1)) ∧ isa.eval .ne s = some (decide (n ≠ 1)) ∧
  ∃ (U : UIn) (Tm : Mat) (fh gh : BitVec 64), T U (word ((run halfDelta (sj M x (n0 - n)) 25).f % 2 ^ 26))
      (word ((run halfDelta (sj M x (n0 - n)) 25).g % 2 ^ 26)) fh gh sp s.mem 0 0 s ∧
    Inv52.Chain (wk 26 (run halfDelta (sj M x (n0 - n)) 25)) 0 Rot.init s ∧
    LInv M x c (M + (n0 - n + 1 : Nat) * M) U Tm (run halfDelta (sj M x (n0 - n)) 25)

/-- `k M` below the lanes' bound, for `M < 2^384` and `k ≤ 31`. -/
theorem bnd_lt {M k : Int} (hM : 0 ≤ M) (hMb : M < 2 ^ 384) (hk : k ≤ 31) :
    k * M < 2 ^ 389 - 2 ^ 361 := by
  have e1 : (2 : Int) ^ 384 = 2 ^ 361 * 2 ^ 23 := by rw [← pow_add]
  have e2 : (2 : Int) ^ 389 = 2 ^ 361 * 2 ^ 28 := by rw [← pow_add]
  rw [e1] at hMb
  rw [e2]
  clear e1 e2
  generalize (2 : Int) ^ 361 = P at *
  have hP : 0 < P := by
    by_contra hc
    have : P * 2 ^ 23 ≤ 0 := by nlinarith
    linarith
  have h1 : k * M ≤ 31 * M := mul_le_mul_of_nonneg_right hk hM
  have h2 : 31 * M < 31 * (P * 2 ^ 23) := by linarith
  linarith

theorem sj_odd {M x : Int} (hMo : M % 2 = 1) (j : Nat) : (sj M x j).f % 2 = 1 :=
  VG.Proof.Divstep52.run_odd _ _ hMo _

theorem sj_y {M x : Int} (j : Nat) : |(sj M x j).y| ≤ 51 * j := by
  have := VG.Proof.Divstep52.run_y_abs_le halfDelta (VG.Proof.Divstep52.start M x) (51 * j)
  simpa [VG.Proof.Divstep52.start, sj] using this

theorem mod_bounds (a : Int) (k : Nat) : 0 ≤ a % 2 ^ k ∧ a % 2 ^ k < 2 ^ k :=
  ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

theorem pregs_rax : Reg.rax ∈ Inv52.PRegs := by decide

/-- The second half of a pass and the count's decrement. -/
theorem second_ok {M x c : Int} {n0 : Nat} {sp : Addr} {m1 : Mem} {s0 : State} (hM : 0 ≤ M) (hMo : M % 2 = 1)
    (hMb : M < 2 ^ 384) (hn0 : n0 ≤ 28) (hk60 : sl m1 sp K60 64 = word (2 ^ 60))
    (hm33 : sl m1 sp MASK33 64 = word (2 ^ 33 - 1)) {n : Nat} {s : State} (h : Head M x c n0 sp m1 s0 n s) :
    WP isa (.block (secondHalf ++ cntDec)) s (Mid M x c n0 sp m1 s0 n) := by
  obtain ⟨n1, n2, ⟨hsp, hkp, hgk⟩, hcnt, U, v, Tm, Tw, σ, hT2, hC, hL, hv⟩ := h
  set s1 := sj M x (n0 - n) with hs1
  obtain ⟨vf, vg, vka, vkd, vu, vv, vq, vr, rw1, e1, e2, z⟩ := hv
  have ho1 : s1.f % 2 = 1 := sj_odd hMo _
  have hy1 : |s1.y| + 25 ≤ 2 ^ 62 := by
    have := sj_y (M := M) (x := x) (n0 - n)
    have hn : ((n0 - n : Nat) : Int) ≤ 28 := by omega
    linarith
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := half2_words s1 ho1 hy1 v vf vg vka vkd
  set s2 := run halfDelta s1 25 with hs2
  set T' := mat halfDelta s1 25 with hT'
  rw [WP.block_append_iff]
  rw [← hsp] at hT2
  refine (secondHalf_ok U v (wk 25 s1) hT2 hC).mono fun t ⟨hT, hC2, hg2, hks2⟩ => ?_
  have k33 : sl s.mem (s.gpr .rdi) MASK33 64 = word (2 ^ 33 - 1) := by
    rw [hsp, hkp MASK33 (by decide), hm33]
  have k60 : sl s.mem (s.gpr .rdi) K60 64 = word (2 ^ 60) := by
    rw [hsp, hkp K60 (by decide), hk60]
  have ew : wk 25 s1 = ⟨word (64 * (s1.f % 2 ^ 25)), word (128 * (s1.g % 2 ^ 25) + 2 ^ 60), word s1.y⟩ := rfl
  rw [k33, k60, ew, b1, b2, b3, b4, b5, b6] at hT
  rw [k33, k60, ew, b5, b6, b7] at hC2
  obtain ⟨f0, f1⟩ := mod_bounds s2.f 26
  obtain ⟨g0, g1⟩ := mod_bounds s2.g 26
  rw [shr6w f0 f1, bG0_word g0 g1] at hT
  have gdi : t.gpr .rdi = s.gpr .rdi := hg2 .rdi Inv52.pregs_rdi
  have hc2 : sl t.mem (t.gpr .rdi) CNT 64 = BitVec.ofNat 64 n := by
    rw [gdi, hks2 CNT (by decide), hsp]; exact hcnt
  refine (dec30_ok hT.1.frame n1 (by omega) hc2).mono fun s3 ⟨hf3, ne3, e3, hm3⟩ => ?_
  have g3 : ∀ r, r ≠ .rax → s3.gpr r = t.gpr r := fun r hr => hf3.1 r (by simpa using hr)
  have di3 : s3.gpr .rdi = sp := by rw [g3 _ (by decide), gdi, hsp]
  have mc : MemC (s.gpr .rdi) t s3 := fun o k a b c => by
    rw [hm3, gdi]; exact sl_write _ _ _ a (by omega) (by decide) (by simp only [CNT] at c ⊢; omega)
  -- the integers
  obtain ⟨m1', m2'⟩ := VG.Proof.Divstep52.mat_spec halfDelta s1 ho1 25
  have rT' : T'.RowsLe (2 ^ 25) := VG.Proof.Divstep52.mat_rowsLe halfDelta s1 25
  have rP : (T'.mul Tw).RowsLe (2 ^ 51) := by
    have := rowsLe_mul rw1 rT'
    rwa [← pow_add] at this
  obtain ⟨w0, w1, w2, w3⟩ := mat_words v rw1 (VG.Proof.Divstep52.Mat.RowsLe.mono rT' (by norm_num)) vu vv vq vr
  have hjb : ((n0 - n : Nat) : Int) ≤ 27 := by omega
  have hL' := hL.next hM hMo (lt_of_eq_of_lt (by ring) (bnd_lt hM hMb (k := (n0 - n : Nat) + 2) (by omega)))
    (lt_of_eq_of_lt (by ring) (bnd_lt hM hMb (k := 2) (by norm_num))) rP
    (s' := s2) (by simp only [Mat.mul]; linear_combination (2 : Int) ^ 26 * m1' + T'.u * e1 + T'.v * e2)
    (by simp only [Mat.mul]; linear_combination (2 : Int) ^ 26 * m2' + T'.q * e1 + T'.r * e2)
    (fun hx _ => by
      obtain ⟨zg, zv, zq⟩ := z hx
      have hm0 := (Inv52.run_g_zero s1 zg 25).2
      rw [← hT'] at hm0
      simp only [Mat.mul, hm0, zv, zq]; constructor <;> ring)
    v _ _ _ _ ⟨w0, w1, w2, w3⟩
  have eB : M + ((n0 - n : Nat) : Int) * M + M = M + ((n0 - n + 1 : Nat) : Int) * M := by push_cast; ring
  rw [eB] at hL'
  refine ⟨n1, n2, ⟨di3, fun o ho => ?_, fun r hr => ?_⟩, ?_, e3, ne3, U.nxt v (word T'.u) (word T'.q) (word T'.v)
    (word T'.r), T'.mul Tw, v.fh, v.gh, ?_, ?_, hL'⟩
  · obtain ⟨a, b⟩ := keepL'_sub ho
    have hm := mc o 64 (by decide) (by have := (keepL_of a).1; omega) b
    rw [← hsp, hm, hks2 o a, hsp]
    exact hkp o ho
  · rw [g3 r (fun e => hr (e ▸ pregs_rax)), hg2 r hr]; exact hgk r hr
  · rw [hm3, gdi, hsp, sl_wself]
  · have := T_reset hT g3 hf3.2.1 hf3.2.2.1 hf3.2.2.2.2 mc
    rw [hsp] at this; exact this
  · exact Inv52.Chain.of hC2 (g3 _ (by decide)) (g3 _ (by decide)) (g3 _ (by decide)) (g3 _ (by decide))

theorem sj_next {M x : Int} {n0 n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ n0) :
    run halfDelta (run halfDelta (sj M x (n0 - n)) 25) 26 = sj M x (n0 - (n - 1)) := by
  simp only [sj]
  rw [show 51 * (n0 - (n - 1)) = 51 * (n0 - n) + 25 + 26 by omega, VG.Proof.Divstep52.run_add,
    VG.Proof.Divstep52.run_add]
  rfl

/-- The first half of the next pass and the count's test. -/
theorem first_ok {M x c : Int} {n0 : Nat} {sp : Addr} {m1 : Mem} {s0 : State} (hM : 0 ≤ M) (hMo : M % 2 = 1)
    (hMb : M < 2 ^ 384) (hn0 : n0 ≤ 28) (hk60 : sl m1 sp K60 64 = word (2 ^ 60)) {n : Nat} {s : State}
    (h : Mid M x c n0 sp m1 s0 n s) (hn : n ≠ 1) :
    WP isa (.block (firstHalf.1 ++ [.cmpMemImm (fr CNT) 0])) s fun s' =>
      isa.eval .ne s' = some true ∧ Head M x c n0 sp m1 s0 (n - 1) s' := by
  obtain ⟨n1, n2, ⟨hsp, hkp, hgk⟩, hcnt, -, -, U, Tm, fh, gh, hT, hC, hL⟩ := h
  set σ := run halfDelta (sj M x (n0 - n)) 25 with hσ
  have hjb : ((n0 - n + 1 : Nat) : Int) ≤ 28 := by omega
  obtain ⟨D, E, h0, h1, -, -, -, -, -, -, -, -, hz⟩ := hL.lanes hM hMo
    (lt_of_eq_of_lt (by ring) (bnd_lt hM hMb (k := (n0 - n + 1 : Nat) + 2) (by omega)))
    (lt_of_eq_of_lt (by ring) (bnd_lt hM hMb (k := 2) (by norm_num)))
  have ho : σ.f % 2 = 1 := VG.Proof.Divstep52.run_odd _ _ (sj_odd hMo _) _
  have hy : |σ.y| + 51 ≤ 2 ^ 62 := by
    have a := sj_y (M := M) (x := x) (n0 - n)
    have b := VG.Proof.Divstep52.run_y_abs_le halfDelta (sj M x (n0 - n)) 25
    have hn' : ((n0 - n : Nat) : Int) ≤ 28 := by omega
    rw [← hσ] at b
    push_cast at b
    linarith
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := half1_words σ ho hy U (fhU_rep h0) (fhU_rep h1)
  have hs1 : run halfDelta σ 26 = sj M x (n0 - (n - 1)) := sj_next n1 n2
  rw [WP.block_append_iff]
  rw [← hsp] at hT
  refine (firstHalf_ok U _ _ fh gh (wk 26 σ) hT hC).mono fun t ⟨hT2, hC2, hg2, hks2⟩ => ?_
  have ew : wk 26 σ = ⟨word (64 * (σ.f % 2 ^ 26)), word (128 * (σ.g % 2 ^ 26) + 2 ^ 60), word σ.y⟩ := rfl
  have k60 : sl s.mem (s.gpr .rdi) K60 64 = word (2 ^ 60) := by
    rw [hsp, hkp K60 (by decide), hk60]
  rw [ew] at hT2 hC2
  rw [k60, a1, a2, a3, hs1] at hC2
  have gdi : t.gpr .rdi = s.gpr .rdi := hg2 .rdi Inv52.pregs_rdi
  have hc : sl t.mem (t.gpr .rdi) CNT 64 = BitVec.ofNat 64 (n - 1) := by
    rw [gdi, hks2 CNT (by decide), hsp]; exact hcnt
  refine (cmp30_ok hT2.1.frame (m := n - 1) (by omega) hc).mono fun s5 ⟨hf5, hm5, ne5⟩ => ?_
  have g5 : ∀ r, s5.gpr r = t.gpr r := fun r => hf5.1 r (by simp)
  have mc : MemC (s.gpr .rdi) t s5 := fun o k _ _ _ => by rw [hm5]
  have e : n0 - n + 1 = n0 - (n - 1) := by omega
  rw [e] at hL
  refine ⟨by rw [ne5]; simp only [Option.some.injEq, decide_eq_true_eq]; omega, by omega, by omega,
    ⟨by rw [g5, gdi, hsp], fun o ho => ?_, fun r hr => ?_⟩, ?_, U,
    v2Of U (wN ⟨word (64 * (σ.f % 2 ^ 26)), word (128 * (σ.g % 2 ^ 26) + 2 ^ 60), word σ.y⟩ 26).a
      (wN ⟨word (64 * (σ.f % 2 ^ 26)), word (128 * (σ.g % 2 ^ 26) + 2 ^ 60), word σ.y⟩ 26).g
      (word (σ.f % 2 ^ 26)) (word (σ.g % 2 ^ 26))
      (Inv52.gamW (word (σ.f % 2 ^ 26)) (word (σ.g % 2 ^ 26)) (fhU U 0) (fhU U 1) <<< 6),
    Tm, mat halfDelta σ 26, σ, ?_, ?_, hL, ?_⟩
  · obtain ⟨a, -⟩ := keepL'_sub ho
    rw [hm5, ← hsp, hks2 o a, hsp]
    exact hkp o ho
  · rw [g5, hg2 r hr]; exact hgk r hr
  · rw [hm5, ← hsp, ← gdi]; exact hc
  · have := T2_reset hT2 (fun r _ => g5 r) hf5.2.1 hf5.2.2.1 hf5.2.2.2.2 mc
    rw [hsp] at this; exact this
  · exact Inv52.Chain.of hC2 (g5 _) (g5 _) (g5 _) (g5 _)
  · rw [← hs1]
    obtain ⟨m1', m2'⟩ := VG.Proof.Divstep52.mat_spec halfDelta σ ho 26
    refine ⟨a4, a5, a10, a11, a6, a7, a8, a9, VG.Proof.Divstep52.mat_rowsLe halfDelta σ 26, m1', m2', fun hx => ?_⟩
    obtain ⟨zg, -⟩ := hz hx
    obtain ⟨r1, r2⟩ := Inv52.run_g_zero σ zg 26
    rw [r1, r2]
    exact ⟨rfl, rfl, rfl⟩

/-- The loop's body. -/
abbrev body30 : VG.Prog isa :=
  .seq (.block (secondHalf ++ cntDec)) (.ite .e (.block []) (.block (firstHalf.1 ++ [.cmpMemImm (fr CNT) 0])))

/-- The loop: `n0` turns, from the count `n0` down. -/
theorem loop30_ok {M x c : Int} {n0 : Nat} {sp : Addr} {m1 : Mem} {s0 : State} (hM : 0 ≤ M) (hMo : M % 2 = 1)
    (hMb : M < 2 ^ 384) (hn0 : n0 ≤ 28) (hk60 : sl m1 sp K60 64 = word (2 ^ 60))
    (hm33 : sl m1 sp MASK33 64 = word (2 ^ 33 - 1)) {s : State} (h : Head M x c n0 sp m1 s0 n0 s) :
    WP isa (.loop body30 .ne) s (Mid M x c n0 sp m1 s0 1) := by
  refine WP.loop (M := isa) (fun n t => Head M x c n0 sp m1 s0 n t) ?_ n0 s h
  intro n t ht
  have n1 := ht.1
  refine WP.seq ((second_ok hM hMo hMb hn0 hk60 hm33 ht).mono fun t1 h1 => ?_)
  have he := h1.2.2.2.2.1
  have hne := h1.2.2.2.2.2.1
  by_cases hn : n = 1
  · subst hn
    exact WP.ite true (by rw [he]; rfl) (fun _ => WP.block_nil (Or.inl ⟨by rw [hne]; rfl, h1⟩))
      (fun h => absurd h (by decide))
  · refine WP.ite false (by rw [he]; simp [hn]) (fun h => absurd h (by decide)) (fun _ => ?_)
    exact (first_ok hM hMo hMb hn0 hk60 h1 hn).mono fun t2 ⟨a, b⟩ => Or.inr ⟨a, n - 1, by omega, b⟩

/-! ## The loop's frame -/

/-- Two states alike but in their regions and flags. -/
def Same (s s' : State) : Prop := s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi

section Same
variable {s s' : State}

theorem qw_same (hs : Same s s') (r : XReg) (k : Nat) : qw s' r k = qw s r k := by
  simp only [qw, State.lane, hs.2.2.1, hs.2.2.2]
theorem fq_same (hs : Same s s') (o k : Nat) : fq s' o k = fq s o k := by simp only [fq, hs.1, hs.2.1]

theorem Base.same (hs : Same s s') {U : UIn} (hB : Base U s) (hF : FrameOk s') : Base U s' :=
  ⟨hF, fun k hk => by
    simp only [qw_same hs, fq_same hs]
    exact hB.lanes k hk⟩

theorem Prog.same (hs : Same s s') {U : UIn} {p : Nat} (hP : Prog U p s) : Prog U p s' := by
  intro k hk
  simp only [qw_same hs, fq_same hs]
  exact hP k hk

theorem T.same (hs : Same s s') {U : UIn} {f g0 fh gh : BitVec 64} {sp : Addr} {m0 : Mem} {p i : Nat}
    (h : T U f g0 fh gh sp m0 p i s) (hF : FrameOk s') : T U f g0 fh gh sp m0 p i s' := by
  obtain ⟨hB, hP, hS, hK⟩ := h
  refine ⟨hB.same hs hF, hP.same hs,
    Inv52.Sc1.of hS hF.ifma (by rw [hs.1]) (by rw [hs.1]) (by rw [hs.1]) (by rw [hs.1]) (by rw [hs.1]) fun o _ _ => by rw [hs.2.1],
    fun o a b c => by rw [hs.2.1]; exact hK o a b c⟩

theorem T2.same (hs : Same s s') {U : UIn} {v : V2} {sp : Addr} {m0 : Mem} {p i : Nat} (h : T2 U v sp m0 p i s)
    (hF : FrameOk s') : T2 U v sp m0 p i s' := by
  obtain ⟨hB, hP, hsp, hsl, hrg, hK⟩ := h
  exact ⟨hB.same hs hF, hP.same hs, by rw [hs.1]; exact hsp, fun q hq => by rw [hs.2.1]; exact hsl q hq,
    fun q hq => by rw [hs.1]; exact hrg q hq, fun o a b c d e f => by rw [hs.2.1]; exact hK o a b c d e f⟩

theorem LK.same (hs : Same s s') {sp : Addr} {m1 : Mem} {s0 : State} (h : LK sp m1 s0 s) : LK sp m1 s0 s' :=
  ⟨by rw [hs.1]; exact h.1, fun o ho => by rw [hs.2.1]; exact h.2.1 o ho, fun r hr => by rw [hs.1]; exact h.2.2 r hr⟩

theorem Head.same (hs : Same s s') {M x c : Int} {n0 : Nat} {sp : Addr} {m1 : Mem} {s0 : State} {n : Nat}
    (h : Head M x c n0 sp m1 s0 n s) (hF : FrameOk s') : Head M x c n0 sp m1 s0 n s' := by
  obtain ⟨n1, n2, hk, hc, U, v, Tm, Tw, σ, hT, hC, hL, hv⟩ := h
  refine ⟨n1, n2, hk.same hs, by rw [hs.2.1]; exact hc, U, v, Tm, Tw, σ, ?_, ?_, hL, hv⟩
  · rw [hs.2.1]; exact hT.same hs hF
  · exact Inv52.Chain.of hC (by rw [hs.1]) (by rw [hs.1]) (by rw [hs.1]) (by rw [hs.1])

theorem Mid.same (hs : Same s s') {M x c : Int} {n0 : Nat} {sp : Addr} {m1 : Mem} {s0 : State} {n : Nat}
    (h : Mid M x c n0 sp m1 s0 n s) (hF : FrameOk s') (hev : ∀ c, isa.eval c s' = isa.eval c s) :
    Mid M x c n0 sp m1 s0 n s' := by
  obtain ⟨n1, n2, hk, hc, he, hne, U, Tm, fh, gh, hT, hC, hL⟩ := h
  refine ⟨n1, n2, hk.same hs, by rw [hs.2.1]; exact hc, by rw [hev]; exact he, by rw [hev]; exact hne,
    U, Tm, fh, gh, ?_, ?_, hL⟩
  · rw [hs.2.1]; exact hT.same hs hF
  · exact Inv52.Chain.of hC (by rw [hs.1]) (by rw [hs.1]) (by rw [hs.1]) (by rw [hs.1])

end Same

/-- The working area at `rdi`. -/
def area30 (s : State) : Region := ⟨s.gpr .rdi, FRAME⟩

theorem FrameOk.covers {s : State} (h : FrameOk s) : Covers [area30 s] s.wr := by
  obtain ⟨r, hr, hc, -⟩ := h
  exact Covers.one ⟨r, hr, hc⟩

/-- The loop, which writes only the working area. -/
theorem loop_frame30 {M x c : Int} {n0 : Nat} {sp : Addr} {m1 : Mem} {s0 : State} (hM : 0 ≤ M) (hMo : M % 2 = 1)
    (hMb : M < 2 ^ 384) (hn0 : n0 ≤ 28) (hk60 : sl m1 sp K60 64 = word (2 ^ 60))
    (hm33 : sl m1 sp MASK33 64 = word (2 ^ 33 - 1)) {s : State} (h : Head M x c n0 sp m1 s0 n0 s) :
    WP isa (.loop body30 .ne) s fun s' =>
      Mid M x c n0 sp m1 s0 1 s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Frame [area30 s] s.mem s'.mem := by
  obtain ⟨-, -, ⟨hsp, -⟩, -, U, v, Tm, Tw, σ, hT, -⟩ := id h
  have hF : FrameOk s := hT.1.frame
  have hF' : FrameOk (s.withRegions (s.rd ++ s.wr) [area30 s]) :=
    ⟨area30 s, List.mem_singleton_self _, by simp only [Region.Contains, State.withRegions_gpr, area30,
      BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl], by simp only [area30, FRAME]; omega⟩
  refine regionModel.wp_narrow (r := s.rd ++ s.wr) (w := [area30 s])
    (loop30_ok hM hMo hMb hn0 hk60 hm33 (Head.same (s := s) (s' := s.withRegions (s.rd ++ s.wr) [area30 s]) ⟨rfl, rfl, rfl, rfl⟩ h hF'))
    (Covers.append_left (Covers.refl _) (Covers.right hF.covers)) hF.covers rfl (.inl rfl)
    fun t s' _ hr hw hf hP => ⟨?_, hr, hw, hf⟩
  have hw' : s'.wr = s.wr := hw
  have e : s'.gpr .rdi = s.gpr .rdi := by rw [show s'.gpr .rdi = sp from hP.2.2.1.1, hsp]
  exact Mid.same (s := regionModel.withRegions s' (s.rd ++ s.wr) [area30 s]) (s' := s') ⟨rfl, rfl, rfl, rfl⟩ hP (hF.of_rdi e hw') fun c => by cases c <;> rfl

end VG.Proof.Weierstrass.X86_64.Inv30
