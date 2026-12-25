module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.InvIfma
public import VerifiedGarbage.Proof.Mont.X86_64.Words
public import VerifiedGarbage.Proof.X25519.X86_64.Step
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaLane
import Mathlib.Tactic.Ring

-- separate module: the chunks' low words, which only the batch uses, kept apart so the step proofs rebuild alone

/-!
# The IFMA inversion on x86-64: the next batch's low words

`lowWords` gives the next batch's divsteps the low words of `f` and `g`
after the update, from the update's low limbs (`CW`) and the matrix: two
words of each number (`lwWords`), then `-(a F + b G) >> 51` (`lwOut`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma VG.Impl.Mont.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.X25519.X86_64 (Keeps)

/-- A load through `rdi` in a state with `s`'s pointer and memory. -/
theorem ld_at {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat} (hd : d + 8 ≤ size) :
    ∀ t : State, t.gpr .rdi = s.gpr .rdi → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr →
      t.load64 (t.ea (sc d)) = some (word s.mem base d) := by
  intro t ht hm hrd hwr
  have e : t.ea (sc d) = s.ea (sc d) := by simp only [State.ea, sc, ht]
  rw [e]
  have h := load_sc hs hd
  unfold State.load64 at h ⊢
  simp only [hm, hrd, hwr]
  exact h

theorem ea_setReg_sc {s : State} (r : Reg) (v : BitVec 64) (d : Nat) (hr : r ≠ .rdi) :
    (s.setReg r v).ea (sc d) = s.ea (sc d) := by
  simp only [State.ea, sc, RegUpd.gpr_setReg, Ne.symm hr, ite_false]

theorem ea_setFlags_sc {s : State} (a b c e : Option Bool) (d : Nat) :
    (s.setFlags a b c e).ea (sc d) = s.ea (sc d) := rfl

theorem ea_arithFlags_sc {s : State} {w : Nat} (x : BitVec w) (c o : Bool) (d : Nat) :
    (arithFlags s x c o).ea (sc d) = s.ea (sc d) := rfl

theorem load64_setReg {s : State} (r : Reg) (v : BitVec 64) (a : Addr) :
    (s.setReg r v).load64 a = s.load64 a := rfl

theorem load64_setFlags {s : State} (a b c e : Option Bool) (x : Addr) :
    (s.setFlags a b c e).load64 x = s.load64 x := rfl

theorem load64_arithFlags {s : State} {w : Nat} (y : BitVec w) (c o : Bool) (x : Addr) :
    (arithFlags s y c o).load64 x = s.load64 x := rfl

/-- The 128-bit accumulator `r8:rsi`. -/
abbrev VI (t : State) : Int := ((t.gpr .rsi).toNat : Int) + 2 ^ 64 * ((t.gpr .r8).toNat : Int)

/-- Registers apart from those `lwOut` writes. -/
structure Free (a : Reg) : Prop where
  ax : a ≠ .rax
  cx : a ≠ .rcx
  dx : a ≠ .rdx
  si : a ≠ .rsi
  r8 : a ≠ .r8
  di : a ≠ .rdi

theorem Free.nmem {a : Reg} (ha : Free a) : a ∉ [.rax, .rcx, .rdx, .rsi, .r8] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨ha.ax, ha.cx, ha.dx, ha.si, ha.r8⟩

theorem p1_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {a : Reg} (ha : Free a) {d : Nat}
    (hd : d + 8 ≤ size) :
    WP isa (.block [.mov .rcx (.mem (sc d)), .mov .rax (.reg a), .mul .rcx, .mov .rsi (.reg .rax),
      .mov .r8 (.reg .rdx)]) s fun t =>
      VI t = (s.gpr a).toNat * (word s.mem base d).toNat ∧ t.gpr .rcx = word s.mem base d ∧
        Keeps [.rax, .rcx, .rdx, .rsi, .r8] s t := by
  irun [load_sc hs hd, ha.cx]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · have hp := Nat.mul_lt_mul'' (s.gpr a).isLt (word s.mem base d).isLt
    simp only [VI, RegUpd.gpr_setReg, RegUpd.gpr_setFlags, reduceCtorEq, ite_true, ite_false, BitVec.toNat_ofNat]
    rw [← Int.natCast_mul]
    generalize (s.gpr a).toNat * (word s.mem base d).toNat = p at hp ⊢
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, ite_false]

theorem imul_eq (x y : BitVec 64) : BitVec.ofInt 64 (x.toInt * y.toInt) = x * y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_mul]

theorem shld_val (x y : BitVec 64) : (x <<< 13 ||| y >>> 51).toNat = x.toNat * 2 ^ 13 % 2 ^ 64 + y.toNat / 2 ^ 51 := by
  obtain h : x <<< 13 &&& y >>> 51 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases h : j < 13
    · simp [h]
    · rw [BitVec.getLsbD_of_ge y (51 + j) (by omega)]
      simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := y.isLt
  omega

theorem ofb (P : Prop) [Decidable P] : ((BitVec.ofBool (decide P)).setWidth 64).toNat = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

theorem p2_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {a : Reg} (ha : Free a) {d : Nat}
    (hd : d + 8 ≤ size) :
    WP isa (.block [.mov .rax (.mem (sc d)), .imul .rax a, .alu .add .r8 (.reg .rax)]) s fun t =>
      VI t % 2 ^ 128 = (VI s + 2 ^ 64 * ((s.gpr a).toNat * (word s.mem base d).toNat : Nat)) % 2 ^ 128 ∧
        Keeps [.rax, .r8] s t := by
  irun [load_sc hs hd, ha.ax, execImul]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · simp only [VI, RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, reduceCtorEq, ite_true,
      ite_false, imul_eq, BitVec.toNat_add, BitVec.toNat_mul]
    rw [Nat.mul_comm (word s.mem base d).toNat]
    generalize (s.gpr a).toNat * (word s.mem base d).toNat = p
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

theorem p3_ok (s : State) (a : Reg) :
    WP isa (.block [.mov .rax (.reg a), .shift .sar .rax 63, .alu .and .rax (.reg .rcx), .alu .sub .r8 (.reg .rax)])
      s fun t =>
      VI t % 2 ^ 128 = (VI s - 2 ^ 64 * (if (s.gpr a).toInt < 0 then ((s.gpr .rcx).toNat : Int) else 0)) % 2 ^ 128 ∧
        Keeps [.rax, .r8] s t := by
  irun []
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · simp only [VI, RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, reduceCtorEq, ite_true,
      ite_false, sar63, BitVec.toNat_sub]
    split
    · rw [show (-1 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.allOnes_and]
      omega
    · rw [show ((0 : BitVec 64) &&& s.gpr .rcx).toNat = 0 by simp]
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

theorem p4_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {a : Reg} (ha : Free a) {d : Nat}
    (hd : d + 8 ≤ size) :
    WP isa (.block [.mov .rcx (.mem (sc d)), .mov .rax (.reg a), .mul .rcx, .alu .add .rsi (.reg .rax),
      .alu .adc .r8 (.reg .rdx)]) s fun t =>
      VI t % 2 ^ 128 = (VI s + ((s.gpr a).toNat * (word s.mem base d).toNat : Nat)) % 2 ^ 128 ∧
        t.gpr .rcx = word s.mem base d ∧ Keeps [.rax, .rcx, .rdx, .rsi, .r8] s t := by
  irun [load_sc hs hd, ha.cx, RegUpd.cf_setReg]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · have hp := Nat.mul_lt_mul'' (s.gpr a).isLt (word s.mem base d).isLt
    simp only [VI, RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, reduceCtorEq, ite_true,
      ite_false, BitVec.toNat_add, BitVec.toNat_ofNat, ofb]
    generalize (s.gpr a).toNat * (word s.mem base d).toNat = p at hp ⊢
    split <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
      hr.2.2.2.2, ite_false]

theorem p7_ok (s : State) (dst : Reg) :
    WP isa (.block [.shld .r8 .rsi 13, .neg .r8, .mov dst (.reg .r8)]) s fun t =>
      ((t.gpr dst).toNat : Int) = (-(VI s / 2 ^ 51)) % 2 ^ 64 ∧ Keeps [.r8, dst] s t := by
  irun [execShld, execNeg]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rw [BitVec.toNat_sub, shld_val]
    have := (s.gpr .rsi).isLt
    simp only [VI, show (0 : BitVec 64).toNat = 0 from rfl]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

/-- The accumulator's arithmetic: `a F + b G` modulo `2^128`, from unsigned products and sign corrections. -/
theorem acc128 (a b F0 F1 G0 G1 : BitVec 64) (V1 V2 V3 V4 V5 V6 : Int)
    (h1 : V1 = (a.toNat * F0.toNat : Nat))
    (h2 : V2 % 2 ^ 128 = (V1 + 2 ^ 64 * (a.toNat * F1.toNat : Nat)) % 2 ^ 128)
    (h3 : V3 % 2 ^ 128 = (V2 - 2 ^ 64 * (if a.toInt < 0 then (F0.toNat : Int) else 0)) % 2 ^ 128)
    (h4 : V4 % 2 ^ 128 = (V3 + (b.toNat * G0.toNat : Nat)) % 2 ^ 128)
    (h5 : V5 % 2 ^ 128 = (V4 + 2 ^ 64 * (b.toNat * G1.toNat : Nat)) % 2 ^ 128)
    (h6 : V6 % 2 ^ 128 = (V5 - 2 ^ 64 * (if b.toInt < 0 then (G0.toNat : Int) else 0)) % 2 ^ 128) :
    V6 % 2 ^ 128 = (a.toInt * (F0.toNat + 2 ^ 64 * F1.toNat) + b.toInt * (G0.toNat + 2 ^ 64 * G1.toNat)) % 2 ^ 128 := by
  have ea : a.toInt = (a.toNat : Int) - (if a.toInt < 0 then 2 ^ 64 else 0) := by
    rw [BitVec.toInt_eq_toNat_cond]; have := a.isLt; split <;> split <;> omega
  have eb : b.toInt = (b.toNat : Int) - (if b.toInt < 0 then 2 ^ 64 else 0) := by
    rw [BitVec.toInt_eq_toNat_cond]; have := b.isLt; split <;> split <;> omega
  push_cast at h1 h2 h4 h5
  have ka : a.toInt * (F0.toNat + 2 ^ 64 * F1.toNat) = (a.toNat : Int) * F0.toNat + 2 ^ 64 * (a.toNat * F1.toNat)
      - 2 ^ 64 * (if a.toInt < 0 then (F0.toNat : Int) else 0)
      - 2 ^ 128 * (if a.toInt < 0 then (F1.toNat : Int) else 0) := by
    by_cases h : a.toInt < 0 <;> simp only [h, ↓reduceIte] at ea ⊢ <;> rw [ea] <;> ring
  have kb : b.toInt * (G0.toNat + 2 ^ 64 * G1.toNat) = (b.toNat : Int) * G0.toNat + 2 ^ 64 * (b.toNat * G1.toNat)
      - 2 ^ 64 * (if b.toInt < 0 then (G0.toNat : Int) else 0)
      - 2 ^ 128 * (if b.toInt < 0 then (G1.toNat : Int) else 0) := by
    by_cases h : b.toInt < 0 <;> simp only [h, ↓reduceIte] at eb ⊢ <;> rw [eb] <;> ring
  rw [ka, kb]
  generalize (a.toNat : Int) * F0.toNat = x1 at *
  generalize (a.toNat : Int) * F1.toNat = x2 at *
  generalize (b.toNat : Int) * G0.toNat = x3 at *
  generalize (b.toNat : Int) * G1.toNat = x4 at *
  generalize (if a.toInt < 0 then (F0.toNat : Int) else 0) = c1 at *
  generalize (if a.toInt < 0 then (F1.toNat : Int) else 0) = c2 at *
  generalize (if b.toInt < 0 then (G0.toNat : Int) else 0) = c3 at *
  generalize (if b.toInt < 0 then (G1.toNat : Int) else 0) = c4 at *
  omega

/-- The shift of an exact multiple of `2^51`, from its residue modulo `2^128`. -/
theorem shr51 (V X : Int) (hX : X % 2 ^ 128 = V % 2 ^ 128) (h51 : X % 2 ^ 51 = 0) :
    (-(V / 2 ^ 51)) % 2 ^ 64 = (-(X / 2 ^ 51)) % 2 ^ 64 := by
  omega

/-- `lwOut`: `dst = -((a F + b G) >> 51)` modulo `2^64`, from `F`'s and `G`'s two low words at `ST`. -/
theorem lwOut_ok (S : Shape) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (D : Nat) (hD : oST S D + 32 ≤ size)
    {a b : Reg} (ha : Free a) (hb : Free b) (dst : Reg) :
    WP isa (.block (lwOut S D a b dst)) s fun t =>
      (∀ X : Int, X % 2 ^ 128 = ((s.gpr a).toInt * ((word s.mem base (oST S D)).toNat +
          2 ^ 64 * (word s.mem base (oST S D + 8)).toNat) + (s.gpr b).toInt * ((word s.mem base (oST S D + 16)).toNat +
          2 ^ 64 * (word s.mem base (oST S D + 24)).toNat)) % 2 ^ 128 → X % 2 ^ 51 = 0 →
        ((t.gpr dst).toNat : Int) = (-(X / 2 ^ 51)) % 2 ^ 64) ∧
      Keeps [.rax, .rcx, .rdx, .rsi, .r8, dst] s t := by
  rw [show lwOut S D a b dst = [.mov .rcx (.mem (sc (oST S D))), .mov .rax (.reg a), .mul .rcx, .mov .rsi (.reg .rax),
      .mov .r8 (.reg .rdx)] ++ ([.mov .rax (.mem (sc (oST S D + 8))), .imul .rax a, .alu .add .r8 (.reg .rax)] ++
      ([.mov .rax (.reg a), .shift .sar .rax 63, .alu .and .rax (.reg .rcx), .alu .sub .r8 (.reg .rax)] ++
      ([.mov .rcx (.mem (sc (oST S D + 16))), .mov .rax (.reg b), .mul .rcx, .alu .add .rsi (.reg .rax),
      .alu .adc .r8 (.reg .rdx)] ++ ([.mov .rax (.mem (sc (oST S D + 24))), .imul .rax b, .alu .add .r8 (.reg .rax)] ++
      ([.mov .rax (.reg b), .shift .sar .rax 63, .alu .and .rax (.reg .rcx), .alu .sub .r8 (.reg .rax)] ++
      [.shld .r8 .rsi 13, .neg .r8, .mov dst (.reg .r8)]))))) from rfl]
  rw [WP.block_append_iff]
  refine WP.mono (p1_ok hs ha (by omega)) fun s₁ ⟨v1, c1, k1⟩ => ?_
  have hs₁ := hs.of_keeps k1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (p2_ok hs₁ ha (d := oST S D + 8) (by omega)) fun s₂ ⟨v2, k2⟩ => ?_
  have hs₂ := hs₁.of_keeps k2 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (p3_ok s₂ a) fun s₃ ⟨v3, k3⟩ => ?_
  have hs₃ := hs₂.of_keeps k3 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (p4_ok hs₃ hb (d := oST S D + 16) (by omega)) fun s₄ ⟨v4, c4, k4⟩ => ?_
  have hs₄ := hs₃.of_keeps k4 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (p2_ok hs₄ hb (d := oST S D + 24) (by omega)) fun s₅ ⟨v5, k5⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (p3_ok s₅ b) fun s₆ ⟨v6, k6⟩ => ?_
  refine WP.mono (p7_ok s₆ dst) fun t ⟨v7, k7⟩ => ?_
  have hn : ∀ r, r ∉ [Reg.rax, .rcx, .rdx, .rsi, .r8] → r ∉ [Reg.rax, .r8] := by
    intro r h; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢; exact ⟨h.1, h.2.2.2.2⟩
  have ga2 : s₂.gpr a = s.gpr a := (k2.1 a (hn a ha.nmem)).trans (k1.1 a ha.nmem)
  have g3 : s₃.gpr b = s.gpr b := (k3.1 b (hn b hb.nmem)).trans ((k2.1 b (hn b hb.nmem)).trans (k1.1 b hb.nmem))
  have gb : s₄.gpr b = s.gpr b := (k4.1 b hb.nmem).trans g3
  have gb5 : s₅.gpr b = s.gpr b := (k5.1 b (hn b hb.nmem)).trans gb
  have rc3 : s₂.gpr .rcx = word s.mem base (oST S D) := (k2.1 .rcx (by decide)).trans c1
  have m1 : s₁.mem = s.mem := k1.2.1
  have m3 : s₃.mem = s.mem := k3.2.1.trans (k2.2.1.trans m1)
  have rc5 : s₅.gpr .rcx = word s.mem base (oST S D + 16) := (k5.1 .rcx (by decide)).trans (m3 ▸ c4)
  have m4 : s₄.mem = s.mem := k4.2.1.trans m3
  rw [m1] at v2
  rw [ga2, rc3] at v3
  rw [m3, g3] at v4
  rw [m4, gb] at v5
  rw [gb5, rc5] at v6
  rw [k1.1 a ha.nmem] at v2
  refine ⟨fun X hX h51 => ?_, ?_⟩
  · have e := acc128 (s.gpr a) (s.gpr b) _ _ _ _ _ _ _ _ _ _ v1 v2 v3 v4 v5 v6
    rw [v7, shr51 (VI s₆) X (hX.trans e.symm) h51]
  · have w : ∀ r ∈ [Reg.rax, .rcx, .rdx, .rsi, .r8], r ∈ [Reg.rax, .rcx, .rdx, .rsi, .r8, dst] := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h | h | h | h <;> simp only [h, true_or, or_true]
    have w2 : ∀ r ∈ [Reg.rax, .r8], r ∈ [Reg.rax, .rcx, .rdx, .rsi, .r8, dst] := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h <;> simp only [h, true_or, or_true]
    have w7 : ∀ r ∈ [Reg.r8, dst], r ∈ [Reg.rax, .rcx, .rdx, .rsi, .r8, dst] := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h | h <;> simp only [h, true_or, or_true]
    exact (k1.mono w).trans ((k2.mono w2).trans ((k3.mono w2).trans ((k4.mono w).trans ((k5.mono w2).trans
      ((k6.mono w2).trans (k7.mono w7))))))

/-! ## The two words of a lane -/

theorem or_add_lo (l0 l1 : BitVec 64) (h0 : l0.toNat < 2 ^ 52) :
    (l0 ||| l1 <<< 52).toNat = l0.toNat + l1.toNat * 2 ^ 52 % 2 ^ 64 := by
  obtain h : l0 &&& l1 <<< 52 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases hj' : j < 52
    · simp [hj']
    · rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide)
        (by omega)))]
      simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem or_add_hi (l1 l2 : BitVec 64) (h1 : l1.toNat < 2 ^ 52) :
    (l1 >>> 12 ||| l2 <<< 40).toNat = l1.toNat / 2 ^ 12 + l2.toNat * 2 ^ 40 % 2 ^ 64 := by
  obtain h : l1 >>> 12 &&& l2 <<< 40 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases hj' : j < 40
    · simp [hj']
    · rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide)
        (by omega)))]
      simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- The two words: the lane's three low limbs modulo `2^128`. -/
theorem words_val (l0 l1 l2 : BitVec 64) (h0 : l0.toNat < 2 ^ 52) (h1 : l1.toNat < 2 ^ 52) :
    ((l0 ||| l1 <<< 52).toNat + 2 ^ 64 * (l1 >>> 12 ||| l2 <<< 40).toNat) % 2 ^ 128 =
      (l0.toNat + 2 ^ 52 * l1.toNat + 2 ^ 104 * l2.toNat) % 2 ^ 128 := by
  rw [or_add_lo _ _ h0, or_add_hi _ _ h1]
  omega

/-- A lane's three low limbs of `CW`. -/
abbrev cwL (S : Shape) (m : Mem) (base : Addr) (D lane j : Nat) : BitVec 64 := word m base (oCW S D + 32 * j + lane)

/-- `lwWords`: the lane's two words, `l0 | l1 << 52` and `l1 >> 12 | l2 << 40`, at `w0`, `w0 + 8`. -/
theorem lwWords_ok (S : Shape) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (D lane w0 : Nat)
    (hr : oCW S D + 64 + lane + 8 ≤ w0) (hw : w0 + 16 ≤ size) :
    WP isa (.block (lwWords S D lane w0 (w0 + 8))) s fun t =>
      t.mem = (s.mem.writeW (off base w0) (cwL S s.mem base D lane 0 ||| cwL S s.mem base D lane 1 <<< 52)).writeW
        (off base (w0 + 8)) (cwL S s.mem base D lane 1 >>> 12 ||| cwL S s.mem base D lane 2 <<< 40) ∧
      (∀ r, r ∉ [Reg.rax, .rcx, .rdx] → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  rw [show lwWords S D lane w0 (w0 + 8) = [.mov .rcx (.mem (sc (oCW S D + lane))), .mov .rax (.mem (sc (oCW S D + 32 + lane))),
      .mov .rdx (.reg .rax), .shift .shl .rax 52, .alu .or .rcx (.reg .rax)] ++ ([.store (sc w0) .rcx] ++
      ([.shift .shr .rdx 12, .mov .rax (.mem (sc (oCW S D + 64 + lane))), .shift .shl .rax 40, .alu .or .rdx (.reg .rax)] ++
      [.store (sc (w0 + 8)) .rdx])) from rfl, WP.block_append_iff]
  have hA : WP isa (.block [.mov .rcx (.mem (sc (oCW S D + lane))), .mov .rax (.mem (sc (oCW S D + 32 + lane))),
      .mov .rdx (.reg .rax), .shift .shl .rax 52, .alu .or .rcx (.reg .rax)]) s fun t =>
      t.gpr .rcx = (cwL S s.mem base D lane 0 ||| cwL S s.mem base D lane 1 <<< 52) ∧
        t.gpr .rdx = cwL S s.mem base D lane 1 ∧ Keeps [.rax, .rcx, .rdx] s t := by
    irun [load_sc hs (d := oCW S D + lane) (by omega), load_sc hs (d := oCW S D + 32 + lane) (by omega),
      ea_setReg_sc _ _ _ (by decide : Reg.rcx ≠ .rdi), load64_setReg]
    refine ⟨by simp only [cwL, Nat.mul_zero, Nat.add_zero, Nat.mul_one], fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2.1, hr.2.2, ite_false]
  refine WP.mono hA fun s₁ ⟨c1, d1, k1⟩ => ?_
  have hs₁ := hs.of_keeps k1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₁ .rcx (d := w0) (by omega)) fun s₂ ⟨m2, g2, _, kr2⟩ => ?_
  have hs₂ : Scr s₂ base size := ⟨by rw [g2]; exact hs₁.rdi, kr2.wr ▸ hs₁.wr, hs₁.nowrap⟩
  rw [WP.block_append_iff]
  have l2 : word s₂.mem base (oCW S D + 64 + lane) = cwL S s.mem base D lane 2 := by
    rw [m2, (writeW_outside _ _ _ (by have := hs.nowrap; omega)).word (by omega) (by have := hs.nowrap; omega), k1.2.1]
  have hB : WP isa (.block [.shift .shr .rdx 12, .mov .rax (.mem (sc (oCW S D + 64 + lane))), .shift .shl .rax 40,
      .alu .or .rdx (.reg .rax)]) s₂ fun t =>
      t.gpr .rdx = (cwL S s.mem base D lane 1 >>> 12 ||| cwL S s.mem base D lane 2 <<< 40) ∧ Keeps [.rax, .rdx] s₂ t := by
    irun [load_sc hs₂ (d := oCW S D + 64 + lane) (by omega), ea_setReg_sc _ _ _ (by decide : Reg.rdx ≠ .rdi),
      ea_setFlags_sc, load64_setReg, load64_setFlags]
    refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
    · rw [← l2, g2, d1]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]
  refine WP.mono hB fun s₃ ⟨d3, k3⟩ => ?_
  have hs₃ := hs₂.of_keeps k3 (by decide)
  refine WP.mono (storeReg_ok hs₃ .rdx (d := w0 + 8) (by omega)) fun t ⟨m4, g4, _, kr4⟩ => ?_
  refine ⟨?_, fun r hr => ?_, ?_, ?_⟩
  · rw [m4, k3.2.1, m2, d3, c1, k1.2.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g4, k3.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.1, hr.2.2⟩), g2,
      k1.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hr)]
  · rw [kr4.rd, k3.2.2.1, kr2.rd, k1.2.2.1]
  · rw [kr4.wr, k3.2.2.2, kr2.wr, k1.2.2.2]

/-! ## Both low words -/

theorem words_int (l0 l1 l2 : BitVec 64) (h0 : l0.toNat < 2 ^ 52) (h1 : l1.toNat < 2 ^ 52) :
    (((l0 ||| l1 <<< 52).toNat : Int) + 2 ^ 64 * ((l1 >>> 12 ||| l2 <<< 40).toNat : Int)) % 2 ^ 128 =
      ((l0.toNat : Int) + 2 ^ 52 * l1.toNat + 2 ^ 104 * l2.toNat) % 2 ^ 128 := by
  exact_mod_cast words_val l0 l1 l2 h0 h1

theorem word_wr_ne (m : Mem) (base : Addr) {d e : Nat} (v : BitVec 64) (h : d + 8 ≤ e ∨ e + 8 ≤ d)
    (he : e + 8 ≤ 2 ^ 64) (hd : d + 8 ≤ 2 ^ 64) : word (m.writeW (off base e) v) base d = word m base d :=
  (writeW_outside m base v he).word h hd

theorem mod_lin {M u v F G F' G' : Int} (hF : F % M = F' % M) (hG : G % M = G' % M) :
    (u * F + v * G) % M = (u * F' + v * G') % M := by
  rw [Int.add_emod, Int.mul_emod, hF, Int.mul_emod v, hG, ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]

/-- A lane's value modulo `2^128` from its three low limbs. -/
abbrev L3 (S : Shape) (m : Mem) (base : Addr) (D lane : Nat) : Int :=
  (cwL S m base D lane 0).toNat + 2 ^ 52 * (cwL S m base D lane 1).toNat + 2 ^ 104 * (cwL S m base D lane 2).toNat

/-- `lowWords`: `r14`, `r15` are `-(u F + v G) / 2^51` and `-(q F + r G) / 2^51` modulo `2^64`, for any `F`, `G`
that the low limbs of `CW`'s lanes `f`, `g` give modulo `2^128`. -/
theorem lowWords_ok (S : Shape) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (D : Nat) (hD : oST S D + 32 ≤ size)
    (hf0 : (cwL S s.mem base D 0 0).toNat < 2 ^ 52) (hf1 : (cwL S s.mem base D 0 1).toNat < 2 ^ 52)
    (hg0 : (cwL S s.mem base D 8 0).toNat < 2 ^ 52) (hg1 : (cwL S s.mem base D 8 1).toNat < 2 ^ 52) :
    WP isa (.block (lowWords S D)) s fun t =>
      (∀ F G : Int, F % 2 ^ 128 = L3 S s.mem base D 0 % 2 ^ 128 → G % 2 ^ 128 = L3 S s.mem base D 8 % 2 ^ 128 →
        ((s.gpr .r9).toInt * F + (s.gpr .r10).toInt * G) % 2 ^ 51 = 0 →
        ((s.gpr .r11).toInt * F + (s.gpr .r12).toInt * G) % 2 ^ 51 = 0 →
        ((t.gpr .r14).toNat : Int) = (-(((s.gpr .r9).toInt * F + (s.gpr .r10).toInt * G) / 2 ^ 51)) % 2 ^ 64 ∧
        ((t.gpr .r15).toNat : Int) = (-(((s.gpr .r11).toInt * F + (s.gpr .r12).toInt * G) / 2 ^ 51)) % 2 ^ 64) ∧
      (∀ r, r ∉ [Reg.rax, .rcx, .rdx, .rsi, .r8, .r14, .r15] → t.gpr r = s.gpr r) ∧
      Outside base (oST S D) 32 s.mem t.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := hs.nowrap
  have hD' : D + 32 * S.L + 160 ≤ size := by simp only [oST] at hD; omega
  rw [lowWords, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (lwWords_ok S hs D 0 (oST S D) (by simp only [oST, oCW]; omega) (by simp only [oST]; omega))
    fun s₁ ⟨m1, g1, rd1, wr1⟩ => ?_
  have hs₁ : Scr s₁ base size := ⟨by rw [g1 .rdi (by decide)]; exact hs.rdi, wr1 ▸ hs.wr, hs.nowrap⟩
  rw [WP.block_append_iff]
  refine WP.mono (lwWords_ok S hs₁ D 8 (oST S D + 16) (by simp only [oST, oCW]; omega) (by simp only [oST]; omega))
    fun s₂ ⟨m2, g2, rd2, wr2⟩ => ?_
  have hs₂ : Scr s₂ base size := ⟨by rw [g2 .rdi (by decide)]; exact hs₁.rdi, wr2 ▸ hs₁.wr, hs.nowrap⟩
  rw [WP.block_append_iff]
  have fr : Free .r9 := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have fr10 : Free .r10 := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have fr11 : Free .r11 := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have fr12 : Free .r12 := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine WP.mono (lwOut_ok S hs₂ D hD fr fr10 .r14) fun s₃ ⟨o3, k3⟩ => ?_
  have hs₃ := hs₂.of_keeps k3 (by decide)
  refine WP.mono (lwOut_ok S hs₃ D hD fr11 fr12 .r15) fun t ⟨o4, k4⟩ => ?_
  have nm : ∀ r : Reg, r ∈ [Reg.r9, .r10, .r11, .r12] → r ∉ [Reg.rax, .rcx, .rdx] := by decide
  have e2 : ∀ r : Reg, r ∈ [Reg.r9, .r10, .r11, .r12] → s₂.gpr r = s.gpr r := fun r h =>
    (g2 r (nm r h)).trans (g1 r (nm r h))
  have k3m : s₃.mem = s₂.mem := k3.2.1
  have c8 : ∀ j, j < 3 → cwL S s₁.mem base D 8 j = cwL S s.mem base D 8 j := by
    intro j hj
    simp only [cwL, m1]
    rw [word_wr_ne _ _ _ (by simp only [oST, oCW]; omega) (by simp only [oST]; omega)
        (by simp only [oCW]; omega),
      word_wr_ne _ _ _ (by simp only [oST, oCW]; omega) (by simp only [oST]; omega) (by simp only [oCW]; omega)]
  have w0 : word s₂.mem base (oST S D) = (cwL S s.mem base D 0 0 ||| cwL S s.mem base D 0 1 <<< 52) := by
    rw [m2, word_wr_ne _ _ _ (by omega) (by simp only [oST]; omega) (by simp only [oST]; omega),
      word_wr_ne _ _ _ (by omega) (by simp only [oST]; omega) (by simp only [oST]; omega), m1,
      word_wr_ne _ _ _ (by omega) (by simp only [oST]; omega) (by simp only [oST]; omega), word_writeW_self]
  have w1 : word s₂.mem base (oST S D + 8) = (cwL S s.mem base D 0 1 >>> 12 ||| cwL S s.mem base D 0 2 <<< 40) := by
    rw [m2, word_wr_ne _ _ _ (by omega) (by simp only [oST]; omega) (by simp only [oST]; omega),
      word_wr_ne _ _ _ (by omega) (by simp only [oST]; omega) (by simp only [oST]; omega), m1, word_writeW_self]
  have w2 : word s₂.mem base (oST S D + 16) = (cwL S s.mem base D 8 0 ||| cwL S s.mem base D 8 1 <<< 52) := by
    rw [m2, word_wr_ne _ _ _ (by omega) (by simp only [oST]; omega) (by simp only [oST]; omega), word_writeW_self,
      c8 0 (by decide), c8 1 (by decide)]
  have w3 : word s₂.mem base (oST S D + 24) = (cwL S s.mem base D 8 1 >>> 12 ||| cwL S s.mem base D 8 2 <<< 40) := by
    rw [m2, show oST S D + 24 = oST S D + 16 + 8 by omega, word_writeW_self, c8 1 (by decide), c8 2 (by decide)]
  have hW : ∀ F G : Int, F % 2 ^ 128 = L3 S s.mem base D 0 % 2 ^ 128 → G % 2 ^ 128 = L3 S s.mem base D 8 % 2 ^ 128 →
      ∀ u v : Int, (u * F + v * G) % 2 ^ 128 = (u * ((word s₂.mem base (oST S D)).toNat +
        2 ^ 64 * (word s₂.mem base (oST S D + 8)).toNat) + v * ((word s₂.mem base (oST S D + 16)).toNat +
        2 ^ 64 * (word s₂.mem base (oST S D + 24)).toNat)) % 2 ^ 128 := by
    intro F G hF hG u v
    rw [w0, w1, w2, w3]
    exact mod_lin (hF.trans (words_int _ _ _ hf0 hf1).symm) (hG.trans (words_int _ _ _ hg0 hg1).symm)
  refine ⟨fun F G hF hG h1 h2 => ⟨?_, ?_⟩, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [k4.1 .r14 (by decide)]
    rw [e2 .r9 (by decide), e2 .r10 (by decide)] at o3
    exact o3 _ (hW F G hF hG _ _) h1
  · rw [k3m, k3.1 .r11 (by decide), k3.1 .r12 (by decide), e2 .r11 (by decide), e2 .r12 (by decide)] at o4
    exact o4 _ (hW F G hF hG _ _) h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    have a1 : r ∉ [Reg.rax, .rcx, .rdx] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
    have a4 : r ∉ [Reg.rax, .rcx, .rdx, .rsi, .r8, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩
    have a3 : r ∉ [Reg.rax, .rcx, .rdx, .rsi, .r8, .r14] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1⟩
    rw [k4.1 r a4, k3.1 r a3, g2 r a1, g1 r a1]
  · intro x hx
    rw [k4.2.1, k3m, m2, m1, writeW_outside _ _ _ (by omega) x (by omega),
      writeW_outside _ _ _ (by omega) x (by omega), writeW_outside _ _ _ (by omega) x (by omega),
      writeW_outside _ _ _ (by omega) x (by omega)]
  · rw [k4.2.2.1, k3.2.2.1, rd2, rd1]
  · rw [k4.2.2.2, k3.2.2.2, wr2, wr1]

end VG.Proof.Weierstrass.X86_64.IV
