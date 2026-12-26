module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Slots
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52
public import VerifiedGarbage.Proof.Divstep52.Asm

/-!
# The P-384 IFMA inversion on x86-64: the scalar side work of a pass

`f_0⁻¹` by Newton's steps (`newton_ok`), and `γ` (`gam_ok`).
-/

@[expose] public section

/-!
# The P-384 IFMA inversion on x86-64: one step

`doitStep` is crypto-notes' `tenStep` (`Proof/Divstep52`) with `bzhi` replaced
by `test` and `cmovz`, whose timing does not depend on their operands (both
are on Intel's DOIT list). Under the representation of a step's registers
(`ScaledRep`) the two are equal (`doitStep_eq`), and the code of a step
computes `doitStep` (`stepCode_ok`).
-/

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Divstep52 (Regs Word sar cmov carryCmp tenStep)
local notation "word" => VG.Proof.Divstep52.word
open VG.Proof.X25519.X86_64 (Keeps)

/-- The step with `t` chosen by bit 7 of `g` (`test g, 128; cmovz t, 0`). -/
def doitStep (w : Regs Word) : Regs Word :=
  let t := if w.g &&& 128 == 0 then 0 else w.a
  let n := sar w.c 63
  let h := sar w.g 1
  let swap := carryCmp n t
  ⟨cmov swap h w.a, h - (t ^^^ n), cmov swap (-w.c) (w.c + 1)⟩

theorem nat_and128 (n : Nat) : n &&& 128 = 0 ↔ n / 128 % 2 = 0 := by
  have t := @Nat.testBit_eq_decide_div_mod_eq 7 n
  constructor
  · intro h
    have := congrArg (Nat.testBit · 7) h
    simp only [Nat.testBit_and, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow, decide_true,
      Bool.and_true, Nat.zero_testBit, t, decide_eq_false_iff_not] at this
    omega
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : 7 = i
    · subst hi; rw [t]; simp only [decide_true, Bool.and_true, decide_eq_false_iff_not]; omega
    · simp only [hi, decide_false, Bool.and_false]

theorem and128_word (x : Int) : (word x &&& 128 == 0) = decide (x % 256 < 128) := by
  have hw := VG.Proof.Divstep52.word_toNat x
  have e : ((word x &&& 128) == 0) = decide ((word x).toNat &&& 128 = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_and]
    rfl
  rw [e, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, nat_and128]
  omega

/-- Under `ScaledRep`, `test g, 128; cmovz t, 0` gives what `bzhi t, g` gives. -/
theorem bzhi_doit {f g : Int} {G : Word} (hg : G = word (128 * g) ∨ G = word (128 * g + 1)) :
    VG.Proof.Divstep52.bzhi (word (64 * f)) G = if G &&& 128 == 0 then 0 else word (64 * f) := by
  rcases Int.emod_two_eq_zero_or_one g with h2 | h2 <;> rcases hg with rfl | rfl
  · rw [VG.Proof.Divstep52.bzhi_word_zero _ (by omega), and128_word,
      ite_eq_left (by simp only [decide_eq_true_iff]; omega)]; rfl
  · rw [VG.Proof.Divstep52.bzhi_word_one _ (by omega), and128_word,
      ite_eq_left (by simp only [decide_eq_true_iff]; omega), show 64 * f % 2 = 0 by omega]; rfl
  · rw [VG.Proof.Divstep52.bzhi_high le_rfl _ (by omega), and128_word,
      ite_eq_right (by simp only [decide_eq_true_iff]; omega)]
  · rw [VG.Proof.Divstep52.bzhi_high le_rfl _ (by omega), and128_word,
      ite_eq_right (by simp only [decide_eq_true_iff]; omega)]

/-- Under `ScaledRep`, the step is crypto-notes' `tenStep`. -/
theorem doitStep_eq {w : Regs Word} {s : VG.Proof.Divstep52.State} (h : VG.Proof.Divstep52.ScaledRep w s) :
    doitStep w = tenStep w := by
  obtain ⟨ha, hg⟩ := h
  unfold doitStep tenStep
  rw [ha, bzhi_doit hg]

/-- What the steps leave alone: everything but the general-purpose registers and the flags. -/
def rest (s : State) :=
  (s.xmm, s.ymmHi, s.zmmHi, s.ymmH, s.zmmHiH, s.mxcsr, s.kreg, s.mem, s.rd, s.wr, s.unknowns, s.syms)

theorem rest_setReg (s : State) (r : Reg) (v : BitVec 64) : rest (s.setReg r v) = rest s := rfl
theorem rest_setFlags (s : State) (a b c d : Option Bool) : rest (s.setFlags a b c d) = rest s := rfl
theorem rest_arithFlags (s : State) {w : Nat} (x : BitVec w) (c o : Bool) : rest (arithFlags s x c o) = rest s :=
  rfl

/-- `s'` is `s` but for the registers `rs` and the flags. -/
def GFrame (rs : List Reg) (s s' : State) : Prop :=
  rest s' = rest s ∧ ∀ r, r ∉ rs → s'.gpr r = s.gpr r

theorem stepCode_ok (s : State) {B c T H z i m : Reg}
    (hd : [Reg.r9, .r10, B, c, T, H, z, i, m].Nodup) (h10 : s.gpr .r10 = 0) :
    WP isa (.block (stepCode B c T H z i m)) s fun s' =>
      (⟨s'.gpr .r9, s'.gpr H, s'.gpr i⟩ : Regs Word) = doitStep ⟨s.gpr .r9, s.gpr B, s.gpr c⟩ ∧
      GFrame [.r9, T, H, z, i, m] s s' := by
  have n1 : ¬ Reg.r9 = B := by intro h; simp [h] at hd
  have m1 : ¬ B = Reg.r9 := fun h => n1 h.symm
  have n2 : ¬ Reg.r9 = c := by intro h; simp [h] at hd
  have m2 : ¬ c = Reg.r9 := fun h => n2 h.symm
  have n3 : ¬ Reg.r9 = T := by intro h; simp [h] at hd
  have m3 : ¬ T = Reg.r9 := fun h => n3 h.symm
  have n4 : ¬ Reg.r9 = H := by intro h; simp [h] at hd
  have m4 : ¬ H = Reg.r9 := fun h => n4 h.symm
  have n5 : ¬ Reg.r9 = z := by intro h; simp [h] at hd
  have m5 : ¬ z = Reg.r9 := fun h => n5 h.symm
  have n6 : ¬ Reg.r9 = i := by intro h; simp [h] at hd
  have m6 : ¬ i = Reg.r9 := fun h => n6 h.symm
  have n7 : ¬ Reg.r9 = m := by intro h; simp [h] at hd
  have m7 : ¬ m = Reg.r9 := fun h => n7 h.symm
  have n8 : ¬ Reg.r10 = B := by intro h; simp [h] at hd
  have m8 : ¬ B = Reg.r10 := fun h => n8 h.symm
  have n9 : ¬ Reg.r10 = c := by intro h; simp [h] at hd
  have m9 : ¬ c = Reg.r10 := fun h => n9 h.symm
  have n10 : ¬ Reg.r10 = T := by intro h; simp [h] at hd
  have m10 : ¬ T = Reg.r10 := fun h => n10 h.symm
  have n11 : ¬ Reg.r10 = H := by intro h; simp [h] at hd
  have m11 : ¬ H = Reg.r10 := fun h => n11 h.symm
  have n12 : ¬ Reg.r10 = z := by intro h; simp [h] at hd
  have m12 : ¬ z = Reg.r10 := fun h => n12 h.symm
  have n13 : ¬ Reg.r10 = i := by intro h; simp [h] at hd
  have m13 : ¬ i = Reg.r10 := fun h => n13 h.symm
  have n14 : ¬ Reg.r10 = m := by intro h; simp [h] at hd
  have m14 : ¬ m = Reg.r10 := fun h => n14 h.symm
  have n15 : ¬ B = c := by intro h; simp [h] at hd
  have m15 : ¬ c = B := fun h => n15 h.symm
  have n16 : ¬ B = T := by intro h; simp [h] at hd
  have m16 : ¬ T = B := fun h => n16 h.symm
  have n17 : ¬ B = H := by intro h; simp [h] at hd
  have m17 : ¬ H = B := fun h => n17 h.symm
  have n18 : ¬ B = z := by intro h; simp [h] at hd
  have m18 : ¬ z = B := fun h => n18 h.symm
  have n19 : ¬ B = i := by intro h; simp [h] at hd
  have m19 : ¬ i = B := fun h => n19 h.symm
  have n20 : ¬ B = m := by intro h; simp [h] at hd
  have m20 : ¬ m = B := fun h => n20 h.symm
  have n21 : ¬ c = T := by intro h; simp [h] at hd
  have m21 : ¬ T = c := fun h => n21 h.symm
  have n22 : ¬ c = H := by intro h; simp [h] at hd
  have m22 : ¬ H = c := fun h => n22 h.symm
  have n23 : ¬ c = z := by intro h; simp [h] at hd
  have m23 : ¬ z = c := fun h => n23 h.symm
  have n24 : ¬ c = i := by intro h; simp [h] at hd
  have m24 : ¬ i = c := fun h => n24 h.symm
  have n25 : ¬ c = m := by intro h; simp [h] at hd
  have m25 : ¬ m = c := fun h => n25 h.symm
  have n26 : ¬ T = H := by intro h; simp [h] at hd
  have m26 : ¬ H = T := fun h => n26 h.symm
  have n27 : ¬ T = z := by intro h; simp [h] at hd
  have m27 : ¬ z = T := fun h => n27 h.symm
  have n28 : ¬ T = i := by intro h; simp [h] at hd
  have m28 : ¬ i = T := fun h => n28 h.symm
  have n29 : ¬ T = m := by intro h; simp [h] at hd
  have m29 : ¬ m = T := fun h => n29 h.symm
  have n30 : ¬ H = z := by intro h; simp [h] at hd
  have m30 : ¬ z = H := fun h => n30 h.symm
  have n31 : ¬ H = i := by intro h; simp [h] at hd
  have m31 : ¬ i = H := fun h => n31 h.symm
  have n32 : ¬ H = m := by intro h; simp [h] at hd
  have m32 : ¬ m = H := fun h => n32 h.symm
  have n33 : ¬ z = i := by intro h; simp [h] at hd
  have m33 : ¬ i = z := fun h => n33 h.symm
  have n34 : ¬ z = m := by intro h; simp [h] at hd
  have m34 : ¬ m = z := fun h => n34 h.symm
  have n35 : ¬ i = m := by intro h; simp [h] at hd
  have m35 : ¬ m = i := fun h => n35 h.symm
  obtain ⟨A, hA⟩ : ∃ A, s.gpr .r9 = A := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, s.gpr B = G := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, s.gpr c = C := ⟨_, rfl⟩
  have sx : BitVec.signExtend 64 (128 : BitVec 32) = 128 := by decide
  have ofInt1 : BitVec.ofInt 64 1 = 1 := by decide
  unfold doitStep cmov carryCmp
  rw [hA, hG, hC]
  by_cases hz : (G &&& 128 == 0) = true
  · have hc : ((C.sshiftRight 63).toNat < (0 : BitVec 64).toNat) = False := by simp
    irun [stepCode, execCmov, eval, execNeg, RegUpd.zf_setReg, RegUpd.zf_arithFlags, RegUpd.cf_setReg, RegUpd.cf_arithFlags, RegUpd.cf_setFlags, hA, hG, hC, h10, sx, hz, hc, BitVec.ult, decide_true, decide_false, State.ea, ofInt1, VG.Proof.Divstep52.sar, GFrame, rest_setReg, rest_setFlags, rest_arithFlags, n1, m1, n2, m2, n3, m3, n4, m4, n5, m5, n6, m6, n7, m7, n8, m8, n9, m9, n10, m10, n11, m11, n12, m12, n13, m13, n14, m14, n15, m15, n16, m16, n17, m17, n18, m18, n19, m19, n20, m20, n21, m21, n22, m22, n23, m23, n24, m24, n25, m25, n26, m26, n27, m27, n28, m28, n29, m29, n30, m30, n31, m31, n32, m32, n33, m33, n34, m34, n35, m35]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hr
    simp only [q2, q3, q4, q5, q6, ↓reduceIte]
  · by_cases hc : (C.sshiftRight 63).toNat < A.toNat
    · irun [stepCode, execCmov, eval, execNeg, RegUpd.zf_setReg, RegUpd.zf_arithFlags, RegUpd.cf_setReg, RegUpd.cf_arithFlags, RegUpd.cf_setFlags, hA, hG, hC, h10, sx, hz, hc, BitVec.ult, decide_true, decide_false, State.ea, ofInt1, VG.Proof.Divstep52.sar, GFrame, rest_setReg, rest_setFlags, rest_arithFlags, n1, m1, n2, m2, n3, m3, n4, m4, n5, m5, n6, m6, n7, m7, n8, m8, n9, m9, n10, m10, n11, m11, n12, m12, n13, m13, n14, m14, n15, m15, n16, m16, n17, m17, n18, m18, n19, m19, n20, m20, n21, m21, n22, m22, n23, m23, n24, m24, n25, m25, n26, m26, n27, m27, n28, m28, n29, m29, n30, m30, n31, m31, n32, m32, n33, m33, n34, m34, n35, m35]
      refine ⟨by rw [show (0 : BitVec 64) - C = -C from BitVec.zero_sub C], ?_⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hr
      simp only [q1, q2, q3, q4, q5, q6, ↓reduceIte]
    · irun [stepCode, execCmov, eval, execNeg, RegUpd.zf_setReg, RegUpd.zf_arithFlags, RegUpd.cf_setReg, RegUpd.cf_arithFlags, RegUpd.cf_setFlags, hA, hG, hC, h10, sx, hz, hc, BitVec.ult, decide_true, decide_false, State.ea, ofInt1, VG.Proof.Divstep52.sar, GFrame, rest_setReg, rest_setFlags, rest_arithFlags, n1, m1, n2, m2, n3, m3, n4, m4, n5, m5, n6, m6, n7, m7, n8, m8, n9, m9, n10, m10, n11, m11, n12, m12, n13, m13, n14, m14, n15, m15, n16, m16, n17, m17, n18, m18, n19, m19, n20, m20, n21, m21, n22, m22, n23, m23, n24, m24, n25, m25, n26, m26, n27, m27, n28, m28, n29, m29, n30, m30, n31, m31, n32, m32, n33, m33, n34, m34, n35, m35]
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hr
      simp only [q2, q3, q4, q5, q6, ↓reduceIte]

/-! ## Steps in a row -/

/-- The registers of the rotation: `B`, `c` and the five free ones, all apart, apart from `r9` and `r10`. -/
def RotOk (r : Rot) : Prop :=
  r.F.length = 5 ∧ (Reg.r9 :: .r10 :: r.B :: r.c :: r.F).Nodup

theorem RotOk.step {r : Rot} (h : RotOk r) : RotOk r.step.2 ∧ ∃ T H z i m, r.F = [T, H, z, i, m] := by
  obtain ⟨hl, hd⟩ := h
  match hF : r.F, hl with
  | [T, H, z, i, m], _ =>
    rw [hF] at hd
    refine ⟨⟨by simp [Rot.step, hF], ?_⟩, T, H, z, i, m, rfl⟩
    simp only [Rot.step, hF]
    exact hd.perm (by
      refine List.Perm.cons _ (List.Perm.cons _ ?_)
      exact List.perm_iff_count.mpr fun x => by
        simp only [List.count_cons, List.count_nil, beq_iff_eq]; omega)

/-- The chain of `a` steps from `w`: `r9`, `B` and `c` hold `doitStep` applied `a` times, `r10 = 0`. -/
def Chain (w : Regs Word) (a : Nat) (r : Rot) (s : State) : Prop :=
  RotOk r ∧ s.gpr .r10 = 0 ∧ (⟨s.gpr .r9, s.gpr r.B, s.gpr r.c⟩ : Regs Word) = Nat.repeat doitStep a w

theorem step_ok {w : Regs Word} {a : Nat} {r : Rot} {s : State} (h : Chain w a r s) :
    WP isa (.block r.step.1) s fun s' =>
      Chain w (a + 1) r.step.2 s' ∧ GFrame (.r9 :: r.F) s s' := by
  obtain ⟨hr, h10, hw⟩ := h
  obtain ⟨hr', T, H, z, i, m, hF⟩ := RotOk.step hr
  have hd := hr.2
  rw [hF] at hd
  have e : r.step = (stepCode r.B r.c T H z i m, ⟨H, i, [r.B, r.c, T, z, m]⟩) := by simp [Rot.step, hF]
  rw [e] at hr' ⊢
  refine (stepCode_ok s hd h10).mono fun s' ⟨h1, h2⟩ => ⟨⟨hr', ?_, ?_⟩, by rw [hF]; exact h2⟩
  · have n10 := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1
    rw [h2.2 .r10 fun h => by
      rcases List.mem_cons.mp h with h | h
      · exact Reg.noConfusion h
      · exact n10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))]
    exact h10
  · rw [Nat.repeat, ← hw]; exact h1

end VG.Proof.Weierstrass.X86_64.Inv52

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

/-- What a scalar block keeps: the vector and mask registers, the regions. -/
def VFr (s s' : State) : Prop :=
  s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi ∧ s'.ymmH = s.ymmH ∧ s'.kreg = s.kreg ∧ s'.rd = s.rd ∧ s'.wr = s.wr

theorem VFr.vy {s s' : State} (h : VFr s s') (r : VReg) : s'.vy r = s.vy r := by
  obtain ⟨h1, h2, h3, -⟩ := h
  cases r <;> simp only [State.vy, State.ymm, h1, h2, h3]

/-- One Newton step: `x (2 - f x)`. -/
def nstep (f x : BitVec 64) : BitVec 64 := x * (0 - f * x + 2)

/-- The registers but `rs` keep their values. -/
def GKeep (rs : List Reg) (s s' : State) : Prop := ∀ r, r ∉ rs → s'.gpr r = s.gpr r

/-- The slots outside `[lo, hi)` keep their values. -/
def SlFr (lo hi : Nat) (s s' : State) : Prop :=
  ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 63 → (o + n / 8 ≤ lo ∨ hi ≤ o) →
    sl s'.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n

/-- The first Newton value, `3 f ⊕ 2`. -/
def x0 (f : BitVec 64) : BitVec 64 := (f + f * BitVec.ofNat 64 2) ^^^ 2
def xi (f : BitVec 64) : Nat → BitVec 64
  | 0 => x0 f
  | n + 1 => nstep f (xi f n)
/-- `f_0⁻¹`. -/
def fiW (f : BitVec 64) : BitVec 64 := xi f 3
/-- `γ = (g_h - g_0 f_0⁻¹ f_h) mod 2^25`. -/
def gamW (f g0 fh gh : BitVec 64) : BitVec 64 := (gh - g0 * fiW f * fh) &&& 0x1ffffff

/-- The scalar side work of the first group, item by item. -/
def nw0 : List Instr := [.lea .r13 { base := .r12, index := some .r12, scale := 2 }, .alu .xor .r13 (.imm 2)]
def nw1 : List Instr := [.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14]
def sc1 : List (List Instr) :=
  [nw0, nw1, nw1, nw1, [.store (fr FI) .r13],
   [.mov .r14 (.mem (fr G0)), .imul .r14 .r13, .mov .r15 (.mem (fr FH)), .imul .r14 .r15],
   [.mov .r15 (.mem (fr GH)), .alu .sub .r15 (.reg .r14), .alu32 .and .r15 (.imm 0x1ffffff)],
   [.shift .shl .r15 6, .store (fr GAM64) .r15, .alu .add .r15 (.reg .r15), .store (fr GAM128) .r15]]

theorem sc1_eq : sc1 = newton .r12 .r13 .r14 ++
    [[.store (fr FI) .r13],
     [.mov .r14 (.mem (fr G0)), .imul .r14 .r13, .mov .r15 (.mem (fr FH)), .imul .r14 .r15],
     [.mov .r15 (.mem (fr GH)), .alu .sub .r15 (.reg .r14), .alu32 .and .r15 (.imm 0x1ffffff)],
     [.shift .shl .r15 6, .store (fr GAM64) .r15, .alu .add .r15 (.reg .r15), .store (fr GAM128) .r15]] := rfl

/-- Where the first group's scalar side work is after `i` items. -/
def Sc1 (f g0 fh gh : BitVec 64) (sp : Addr) (i : Nat) (s : State) : Prop :=
  FrameOk s ∧ s.gpr .rdi = sp ∧ s.gpr .r12 = f ∧ sl s.mem sp G0 64 = g0 ∧ sl s.mem sp FH 64 = fh ∧
    sl s.mem sp GH 64 = gh ∧
    match i with
    | 0 => True
    | 1 => s.gpr .r13 = xi f 0
    | 2 => s.gpr .r13 = xi f 1
    | 3 => s.gpr .r13 = xi f 2
    | 4 => s.gpr .r13 = fiW f
    | 5 => s.gpr .r13 = fiW f ∧ sl s.mem sp FI 64 = fiW f
    | 6 => s.gpr .r13 = fiW f ∧ sl s.mem sp FI 64 = fiW f ∧ s.gpr .r14 = g0 * fiW f * fh
    | 7 => sl s.mem sp FI 64 = fiW f ∧ s.gpr .r15 = gamW f g0 fh gh
    | _ => sl s.mem sp FI 64 = fiW f ∧ sl s.mem sp GAM64 64 = gamW f g0 fh gh <<< 6 ∧
      sl s.mem sp GAM128 64 = (gamW f g0 fh gh <<< 6) + (gamW f g0 fh gh <<< 6)

theorem ymmH_setReg (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).ymmH = s.ymmH := rfl
theorem kreg_setReg (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).kreg = s.kreg := rfl
theorem ymmH_setFlags (s : State) (a b c d : Option Bool) : (s.setFlags a b c d).ymmH = s.ymmH := rfl
theorem kreg_setFlags (s : State) (a b c d : Option Bool) : (s.setFlags a b c d).kreg = s.kreg := rfl
theorem ymmH_arithFlags (s : State) {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).ymmH = s.ymmH := rfl
theorem kreg_arithFlags (s : State) {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).kreg = s.kreg := rfl

theorem ofInt0 : BitVec.ofInt 64 0 = 0 := rfl
theorem ea_idx (t : State) (b i : Reg) (k : Nat) :
    t.ea { base := b, index := some i, scale := k } = t.gpr b + t.gpr i * BitVec.ofNat 64 k := by
  show _ + _ + BitVec.ofInt 64 0 = _
  rw [ofInt0]; exact BitVec.add_zero _

theorem imul_eq (a b : BitVec 64) : BitVec.ofInt 64 (a.toInt * b.toInt) = a * b := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_mul]

theorem load64_at {t : State} {o : Nat} (hF : FrameOk t) (hk : o + 8 ≤ FRAME) :
    t.load64 (t.ea (fr o)) = some (sl t.mem (t.gpr .rdi) o 64) := load64_fr hF hk

theorem store64_at {t : State} {o : Nat} (hF : FrameOk t) (hk : o + 8 ≤ FRAME)
    (v : BitVec 64) :
    t.store64 (t.ea (fr o)) v = some { t with mem := t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 o) v } :=
  store64_fr hF hk v

/-- A read of an 8-byte slot after a store to another. -/
theorem sl_w (m : Mem) (sp : Addr) (v : BitVec 64) {d e : Nat} (h : d + 8 ≤ e ∨ e + 8 ≤ d) (hd : d < 2 ^ 62)
    (he : e < 2 ^ 62) : sl (m.writeW (sp + BitVec.ofNat 64 e) v) sp d 64 = sl m sp d 64 :=
  sl_write m sp v (by decide) (by omega) (by omega) (by omega)

theorem readW_sl (m : Mem) (sp : Addr) (o n : Nat) : m.readW (sp + BitVec.ofNat 64 o) n = sl m sp o n := rfl

theorem SlFr.of_mem {lo hi : Nat} {s s' : State} (h : s'.mem = s.mem) : SlFr lo hi s s' := by
  intro o n _ _ _; rw [h]

theorem SlFr.write {lo hi : Nat} {s : State} {m : Mem} {e : Nat} {w : Nat} {v : BitVec w}
    (h : SlFr lo hi s { s with mem := m }) (he : lo ≤ e) (he' : e + w / 8 ≤ hi) (hh : hi < 2 ^ 63) :
    SlFr lo hi s { s with mem := m.writeW (s.gpr .rdi + BitVec.ofNat 64 e) v } := by
  intro o n h1 h2 h3
  rw [show ({ s with mem := m.writeW (s.gpr .rdi + BitVec.ofNat 64 e) v } : State).mem =
    m.writeW (s.gpr .rdi + BitVec.ofNat 64 e) v from rfl, sl_write _ _ _ h1 h2 (by omega) (by omega)]
  exact h o n h1 h2 h3

theorem and32_zext (x : BitVec 64) :
    ((x.setWidth 32 &&& (0x1ffffff : BitVec 32)).setWidth 64) = x &&& 0x1ffffff := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  have e1 : (0x1ffffff : BitVec 32).toNat = 2 ^ 25 - 1 := rfl
  have e2 : (0x1ffffff : BitVec 64).toNat = 2 ^ 25 - 1 := rfl
  rw [e1, e2, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The bookkeeping after a scalar item run by `irun`. -/
macro "sc_fin" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (set_option linter.unusedSimpArgs false in
    simp (config := { contextual := true }) only [Sc1, VFr, GKeep, FrameOk, SlFr, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags,
      RegUpd.mem_setReg, RegUpd.mem_arithFlags, RegUpd.mem_setFlags, RegUpd.rd_setReg, RegUpd.rd_arithFlags,
      RegUpd.rd_setFlags, RegUpd.wr_setReg, RegUpd.wr_arithFlags, RegUpd.wr_setFlags, RegUpd.xmm_setReg,
      RegUpd.xmm_arithFlags, RegUpd.xmm_setFlags, RegUpd.ymmHi_setReg, RegUpd.ymmHi_arithFlags,
      RegUpd.ymmHi_setFlags, ymmH_setReg, ymmH_setFlags, ymmH_arithFlags, kreg_setReg, kreg_setFlags,
      kreg_arithFlags, reduceCtorEq, ↓reduceIte, true_and, and_true, and_self, ne_eq, List.mem_cons,
      List.not_mem_nil, or_false, not_or, implies_true, $ls,*]))

theorem sc1_ok0 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 0 s) :
    WP isa (.block (sc1.getD 0 [])) s fun s' => Sc1 f g0 fh gh sp (0 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_zero, nw0]
  irun [ea_idx]
  sc_fin [hF, h12, hg0, hfh, hgh, xi, x0]

theorem sc1_ok1 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 1 s) :
    WP isa (.block (sc1.getD 1 [])) s fun s' => Sc1 f g0 fh gh sp (1 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero, nw1] at hi ⊢
  irun [execImul, execNeg, imul_eq]
  sc_fin [hF, h12, hg0, hfh, hgh, xi, hi, nstep]

theorem sc1_ok2 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 2 s) :
    WP isa (.block (sc1.getD 2 [])) s fun s' => Sc1 f g0 fh gh sp (2 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero, nw1] at hi ⊢
  irun [execImul, execNeg, imul_eq]
  sc_fin [hF, h12, hg0, hfh, hgh, xi, hi, nstep]

theorem sc1_ok3 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 3 s) :
    WP isa (.block (sc1.getD 3 [])) s fun s' => Sc1 f g0 fh gh sp (3 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero, nw1] at hi ⊢
  irun [execImul, execNeg, imul_eq]
  sc_fin [hF, h12, hg0, hfh, hgh, fiW, xi, hi, nstep]

theorem sc1_ok4 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 4 s) :
    WP isa (.block (sc1.getD 4 [])) s fun s' => Sc1 f g0 fh gh sp (4 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero] at hi ⊢
  have w1 := fr_wr hF (o := FI) (k := 8) (by decide)
  irun [State.store64, ea_fr, w1]
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, ?_⟩
  · sc_fin [hF, h12, hi, sl_write_self, sl_w _ _ _ (d := G0) (e := FI) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := FH) (e := FI) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := GH) (e := FI) (by decide) (by decide) (by decide), hg0, hfh, hgh]
  · intro o n h1 h2 h3
    exact sl_write _ _ _ h1 h2 (by decide) (by simp only [FI, GAM128] at h3 ⊢; omega)

theorem sc1_ok5 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 5 s) :
    WP isa (.block (sc1.getD 5 [])) s fun s' => Sc1 f g0 fh gh sp (5 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero] at hi ⊢
  have r1 := fr_rw hF (o := G0) (k := 8) (by decide)
  have r2 := fr_rw hF (o := FH) (k := 8) (by decide)
  irun [execImul, imul_eq, State.load64, ea_fr, r1, r2]
  sc_fin [hF, h12, hi, readW_sl, hg0, hfh, hgh]

theorem sc1_ok6 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 6 s) :
    WP isa (.block (sc1.getD 6 [])) s fun s' => Sc1 f g0 fh gh sp (6 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero] at hi ⊢
  have r1 := fr_rw hF (o := GH) (k := 8) (by decide)
  irun [State.load64, ea_fr, r1, execAlu32, readSrc32, State.setReg32, and32_zext]
  sc_fin [hF, h12, hi, readW_sl, hg0, hfh, hgh, gamW]

theorem sc1_ok7 {f g0 fh gh : BitVec 64} {sp : Addr} {s : State} (h : Sc1 f g0 fh gh sp 7 s) :
    WP isa (.block (sc1.getD 7 [])) s fun s' => Sc1 f g0 fh gh sp (7 + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' := by
  obtain ⟨hF, hsp, h12, hg0, hfh, hgh, hi⟩ := h
  unfold FrameOk at hF
  subst hsp
  simp only [sc1, List.getD_cons_succ, List.getD_cons_zero] at hi ⊢
  have w1 := fr_wr hF (o := GAM64) (k := 8) (by decide)
  have w2 := fr_wr hF (o := GAM128) (k := 8) (by decide)
  irun [State.store64, ea_fr, w1, w2]
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · sc_fin [hF, h12, hi, sl_write_self, sl_w _ _ _ (d := G0) (e := GAM64) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := FH) (e := GAM64) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := GH) (e := GAM64) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := FI) (e := GAM64) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := G0) (e := GAM128) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := FH) (e := GAM128) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := GH) (e := GAM128) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := FI) (e := GAM128) (by decide) (by decide) (by decide),
      sl_w _ _ _ (d := GAM64) (e := GAM128) (by decide) (by decide) (by decide), hg0, hfh, hgh]
  · sc_fin []
  · intro o n h1 h2 h3
    rw [sl_write _ _ _ h1 h2 (by decide) (by simp only [FI, GAM128] at h3 ⊢; omega),
      sl_write _ _ _ h1 h2 (by decide) (by simp only [FI, GAM64, GAM128] at h3 ⊢; omega)]

theorem sc1_ok {f g0 fh gh : BitVec 64} {sp : Addr} {i : Nat} (hi : i < 8) {s : State}
    (h : Sc1 f g0 fh gh sp i s) :
    WP isa (.block (sc1.getD i [])) s fun s' => Sc1 f g0 fh gh sp (i + 1) s' ∧ VFr s s' ∧
      GKeep [.r13, .r14, .r15] s s' ∧ SlFr FI (GAM128 + 8) s s' :=
  match i, hi with
  | 0, _ => sc1_ok0 h
  | 1, _ => sc1_ok1 h
  | 2, _ => sc1_ok2 h
  | 3, _ => sc1_ok3 h
  | 4, _ => sc1_ok4 h
  | 5, _ => sc1_ok5 h
  | 6, _ => sc1_ok6 h
  | 7, _ => sc1_ok7 h

/-! ## The steps' invariant, which the inversions' groups share -/

open VG.Proof.Divstep52 (Regs Word)

/-- The rotation's registers are among the seven the steps use. -/
def RotIn (r : Rot) : Prop :=
  ∀ x, x ∈ r.B :: r.c :: r.F → x ∈ [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8]

theorem RotIn.step {r : Rot} (h : RotIn r) (ho : RotOk r) : RotIn r.step.2 := by
  obtain ⟨-, T, H, z, i, m, hF⟩ := RotOk.step ho
  intro x hx
  have e : r.step.2 = ⟨H, i, [r.B, r.c, T, z, m]⟩ := by simp [Rot.step, hF]
  rw [e] at hx
  apply h
  rw [hF]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with h | h | h | h | h | h | h <;> simp [h]

theorem RotIn.not {r : Rot} (h : RotIn r) {x : Reg} (hx : x ∈ r.B :: r.c :: r.F)
    {y : Reg} (hy : y ∉ [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8]) : x ≠ y := by
  rintro rfl; exact hy (h x hx)

theorem Chain.of {w : Regs Word} {a : Nat} {r : Rot} {s s' : State} (h : Chain w a r s)
    (h9 : s'.gpr .r9 = s.gpr .r9) (h10 : s'.gpr .r10 = s.gpr .r10) (hB : s'.gpr r.B = s.gpr r.B)
    (hc : s'.gpr r.c = s.gpr r.c) : Chain w a r s' := by
  obtain ⟨ho, z, e⟩ := h
  exact ⟨ho, by rw [h10]; exact z, by rw [h9, hB, hc]; exact e⟩

/-- The registers a pass writes. -/
def PRegs : List Reg := [.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8, .r9, .r10, .r12, .r13, .r14, .r15]

theorem notP {y : Reg} (h : y ∉ PRegs) : y ∉ [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8] ∧ y ≠ .r9 ∧
    y ≠ .r10 ∧ y ≠ .r12 ∧ y ≠ .r13 ∧ y ≠ .r14 ∧ y ≠ .r15 := by
  simp only [PRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
  obtain ⟨a, b, c, d, e, f, g, h9, i, j, k, l, m⟩ := h
  exact ⟨⟨a, b, c, d, e, f, g⟩, h9, i, j, k, l, m⟩

/-- The steps' invariant, from `s0`. -/
def C1 (s0 : State) (w : Regs Word) (a : Nat) (r : Rot) (s : State) : Prop :=
  Chain w a r s ∧ RotIn r ∧ GKeep PRegs s0 s

theorem not7 {x : Reg} (h : x ∈ [Reg.rax, .rbx, .rcx, .rdx, .rsi, .r11, .r8]) :
    x ≠ .r9 ∧ x ≠ .r10 ∧ x ≠ .r12 ∧ x ≠ .r13 ∧ x ≠ .r14 ∧ x ≠ .r15 ∧ x ≠ .rdi := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Sc1.of {f g0 fh gh : BitVec 64} {sp : Addr} {i : Nat} {s s' : State} (h : Sc1 f g0 fh gh sp i s)
    (hF : FrameOk s') (hsp : s'.gpr .rdi = s.gpr .rdi) (g12 : s'.gpr .r12 = s.gpr .r12)
    (g13 : s'.gpr .r13 = s.gpr .r13) (g14 : s'.gpr .r14 = s.gpr .r14) (g15 : s'.gpr .r15 = s.gpr .r15)
    (hm : ∀ o, G0 ≤ o → o ≤ GAM128 → sl s'.mem sp o 64 = sl s.mem sp o 64) : Sc1 f g0 fh gh sp i s' := by
  unfold Sc1 at h ⊢
  obtain ⟨-, hsp0, h12, hg0, hfh, hgh, hi⟩ := h
  refine ⟨hF, hsp.trans hsp0, g12.trans h12, by rw [hm G0 (by decide) (by decide)]; exact hg0,
    by rw [hm FH (by decide) (by decide)]; exact hfh, by rw [hm GH (by decide) (by decide)]; exact hgh, ?_⟩
  rw [g13, g14, g15, hm FI (by decide) (by decide), hm GAM64 (by decide) (by decide),
    hm GAM128 (by decide) (by decide)]
  exact hi

end VG.Proof.Weierstrass.X86_64.Inv52
