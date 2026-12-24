module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaBatch
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- separate module: the setup up to the loop's entry state, a long block proof kept apart from the end's

/-!
# The IFMA inversion on x86-64: the start

The limbs of `m`, `x` and the seed into lanes (`stage`), then the first
batch's matrix `2^51 I`, low words and count (`start`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma VG.Impl.Mont.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.Divstep

/-- Limb `j` of a number below `2^384` in lanes: `52` bits, the top one biased by `2^51`. -/
def limbN (V j : Nat) : Nat := if j = 7 then V / 2 ^ 364 + 2 ^ 51 else V / 2 ^ (52 * j) % 2 ^ 52

theorem shld_gen (x y : BitVec 64) {n : Nat} (hn : n ≤ 64) :
    (x <<< n ||| y >>> (64 - n)).toNat = x.toNat * 2 ^ n % 2 ^ 64 + y.toNat / 2 ^ (64 - n) := by
  obtain h : x <<< n &&& y >>> (64 - n) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases h : j < n
    · simp [h]
    · rw [BitVec.getLsbD_of_ge y (64 - n + j) (by omega)]
      simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := y.isLt
  have : y.toNat / 2 ^ (64 - n) < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show n + (64 - n) = 64 by omega]; exact this
  have : x.toNat * 2 ^ n % 2 ^ 64 + y.toNat / 2 ^ (64 - n) < 2 ^ 64 := by
    have e : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e] at *
    have : x.toNat * 2 ^ n % (2 ^ n * 2 ^ (64 - n)) = 2 ^ n * (x.toNat % 2 ^ (64 - n)) := by
      rw [Nat.mul_comm x.toNat, Nat.mul_mod_mul_left]
    rw [this]
    have := Nat.mod_lt x.toNat (Nat.two_pow_pos (64 - n))
    have : 2 ^ n * (x.toNat % 2 ^ (64 - n)) + 2 ^ n ≤ 2 ^ n * 2 ^ (64 - n) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
    omega
  rw [Nat.mod_eq_of_lt this]

theorem and_m52 (x : BitVec 64) : (x &&& (2 ^ 52 - 1 : BitVec 64)).toNat = x.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_and, show (2 ^ 52 - 1 : BitVec 64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem limb_arith (w0 w1 w2 w3 w4 w5 : Nat) (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64) (h2 : w2 < 2 ^ 64)
    (h3 : w3 < 2 ^ 64) (h4 : w4 < 2 ^ 64) (h5 : w5 < 2 ^ 64) :
    let V := w0 + 2 ^ 64 * (w1 + 2 ^ 64 * (w2 + 2 ^ 64 * (w3 + 2 ^ 64 * (w4 + 2 ^ 64 * (w5 + 2 ^ 64 * 0)))))
    limbN V 0 = w0 % 2 ^ 52 ∧
    limbN V 1 = (w1 * 2 ^ 12 % 2 ^ 64 + w0 / 2 ^ 52) % 2 ^ 52 ∧
    limbN V 2 = (w2 * 2 ^ 24 % 2 ^ 64 + w1 / 2 ^ 40) % 2 ^ 52 ∧
    limbN V 3 = (w3 * 2 ^ 36 % 2 ^ 64 + w2 / 2 ^ 28) % 2 ^ 52 ∧
    limbN V 4 = (w4 * 2 ^ 48 % 2 ^ 64 + w3 / 2 ^ 16) % 2 ^ 52 ∧
    limbN V 5 = w4 / 2 ^ 4 % 2 ^ 52 ∧
    limbN V 6 = (w5 * 2 ^ 8 % 2 ^ 64 + w4 / 2 ^ 56) % 2 ^ 52 ∧
    limbN V 7 = (w5 / 2 ^ 44 + 2 ^ 51) % 2 ^ 64 := by
  intro V
  simp only [limbN, V]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [↓reduceIte, Nat.reduceMul, Nat.reduceEqDiff] <;> omega

theorem limbN_lt {V : Nat} (hV : V < 2 ^ 384) (j : Nat) : limbN V j < 2 ^ 52 := by
  unfold limbN; split <;> omega

/-- `limbOf src j`: limb `j` of the six words at `src` into `rax`. -/
theorem limbOf_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {src : Nat} (hsrc : src + 48 ≤ size)
    {j : Nat} (hj : j < 8) (hc : s.gpr .rcx = (2 ^ 52 - 1 : BitVec 64)) (h8 : s.gpr .r8 = (2 ^ 51 : BitVec 64)) :
    WP isa (.block (limbOf src j)) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (limbN (wordsVal s.mem base src 6) j) ∧ Keeps [.rax, .rdx] s t := by
  have A := limb_arith (word s.mem base src).toNat (word s.mem base (src + 8)).toNat
    (word s.mem base (src + 8 + 8)).toNat (word s.mem base (src + 8 + 8 + 8)).toNat
    (word s.mem base (src + 8 + 8 + 8 + 8)).toNat (word s.mem base (src + 8 + 8 + 8 + 8 + 8)).toNat
    (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _)
  simp only [show src + 8 + 8 = src + 16 by omega, show src + 16 + 8 = src + 24 by omega,
    show src + 24 + 8 = src + 32 by omega, show src + 32 + 8 = src + 40 by omega] at A
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := A
  have ev : wordsVal s.mem base src 6 = (word s.mem base src).toNat + 2 ^ 64 * ((word s.mem base (src + 8)).toNat +
      2 ^ 64 * ((word s.mem base (src + 16)).toNat + 2 ^ 64 * ((word s.mem base (src + 24)).toNat +
      2 ^ 64 * ((word s.mem base (src + 32)).toNat + 2 ^ 64 * ((word s.mem base (src + 40)).toNat + 2 ^ 64 * 0))))) := by
    simp only [wordsVal, show src + 8 + 8 = src + 16 by omega, show src + 16 + 8 = src + 24 by omega,
      show src + 24 + 8 = src + 32 by omega, show src + 32 + 8 = src + 40 by omega]
  rw [ev]
  have kp : ∀ {t : State}, t.mem = s.mem → t.rd = s.rd → t.wr = s.wr →
      (∀ r, r ≠ .rax → r ≠ .rdx → t.gpr r = s.gpr r) → Keeps [.rax, .rdx] s t := fun hm hr hw hg =>
    ⟨fun r hr' => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'; exact hg r hr'.1 hr'.2,
      hm, hr, hw⟩
  have L : ∀ d, d + 8 ≤ src + 48 → s.load64 (s.ea (sc d)) = some (word s.mem base d) :=
    fun d hd => load_sc hs (by omega)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · irun [limbOf, L src (by omega), hc]
    refine ⟨?_, kp rfl rfl rfl fun r h1 _ => by simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, h1, ite_false]⟩
    apply BitVec.eq_of_toNat_eq
    rw [and_m52, BitVec.toNat_ofNat, a0]
    omega
  all_goals try (
    simp only [limbOf, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.add_zero]
    irun [L src (by omega), L (src + 8) (by omega), L (src + 16) (by omega), L (src + 24) (by omega),
      L (src + 32) (by omega), L (src + 40) (by omega), hc, execShld, ea_setReg_sc _ _ _ (by decide : Reg.rax ≠ .rdi),
      ea_setReg_sc _ _ _ (by decide : Reg.rdx ≠ .rdi), load64_setReg]
    refine ⟨?_, kp rfl rfl rfl fun r h1 h2 => by
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h1, h2, ite_false]⟩
    apply BitVec.eq_of_toNat_eq
    rw [and_m52, BitVec.toNat_ofNat]
    first
      | rw [shld_gen _ _ (by decide)]; simp only [Nat.reduceSub]; omega
      | omega)
  all_goals (
    irun [limbOf, L (src + 32) (by omega), L (src + 40) (by omega), hc, h8, execShift,
      ea_setReg_sc _ _ _ (by decide : Reg.rax ≠ .rdi), load64_setReg]
    refine ⟨?_, kp rfl rfl rfl fun r h1 _ => by
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, h1, ite_false]⟩
    apply BitVec.eq_of_toNat_eq
    first
      | rw [and_m52, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, a5]; omega
      | rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, a7]
        rw [show (2 ^ 51 : BitVec 64).toNat = 2 ^ 51 from rfl]; omega)

/-- Lane `l` of limb `j` in the staging area: `m`'s, `x`'s, `0` (biased at the top), the seed's. -/
def laneV (Vm Vx Vc j : Nat) : Nat → Nat
  | 0 => limbN Vm j | 1 => limbN Vx j | 2 => if j = 7 then 2 ^ 51 else 0 | _ => limbN Vc j

/-- A limb and its store, the limb's source untouched by the store. -/
theorem limbSt_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {src d : Nat} (hsrc : src + 48 ≤ size)
    (hd : d + 8 ≤ size) {j : Nat} (hj : j < 8) (hc : s.gpr .rcx = (2 ^ 52 - 1 : BitVec 64))
    (h8 : s.gpr .r8 = (2 ^ 51 : BitVec 64)) :
    WP isa (.block (limbOf src j ++ ([.store (sc d) .rax] : List Instr))) s fun t =>
      t.mem = s.mem.writeW (off base d) (BitVec.ofNat 64 (limbN (wordsVal s.mem base src 6) j)) ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  rw [WP.block_append_iff]
  refine WP.mono (limbOf_ok hs hsrc hj hc h8) fun s₁ ⟨e1, k1⟩ => ?_
  have hs₁ := hs.of_keeps k1 (by decide)
  refine WP.mono (storeReg_ok hs₁ .rax hd) fun t ⟨m2, g2, _, kr2⟩ => ⟨by rw [m2, e1, k1.2.1], fun r h1 h2 => ?_,
    by rw [kr2.rd, k1.2.2.1], by rw [kr2.wr, k1.2.2.2]⟩
  rw [g2, k1.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h1, h2⟩)]

/-- Limb `j` of `m`, `x`, `0` and the seed into the staging area's `32` bytes at `D + 32 j`. -/
abbrev stBody (D mo bs sd j : Nat) : List Instr :=
  limbOf mo j ++ [.store (sc (D + 32 * j)) .rax] ++ limbOf bs j ++
      [.store (sc (D + 32 * j + 8)) .rax] ++ limbOf sd j ++ [.store (sc (D + 32 * j + 24)) .rax] ++
      (if j = 7 then [.store (sc (D + 32 * j + 16)) .r8]
        else [.alu32 .xor .rax (.reg .rax), .store (sc (D + 32 * j + 16)) .rax])

theorem stBody_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D mo bs sd : Nat} {j : Nat}
    (hj : j < 8) (hD : D + 256 ≤ size) (hmo : mo + 48 ≤ size) (hbs : bs + 48 ≤ size) (hsd : sd + 48 ≤ size)
    (amo : mo + 48 ≤ D ∨ D + 256 ≤ mo) (abs : bs + 48 ≤ D ∨ D + 256 ≤ bs) (asd : sd + 48 ≤ D ∨ D + 256 ≤ sd)
    (hc : s.gpr .rcx = (2 ^ 52 - 1 : BitVec 64)) (h8 : s.gpr .r8 = (2 ^ 51 : BitVec 64)) :
    WP isa (.block (stBody D mo bs sd j)) s fun t =>
      (∀ l < 4, word t.mem base (D + 32 * j + 8 * l) = BitVec.ofNat 64 (laneV (wordsVal s.mem base mo 6)
        (wordsVal s.mem base bs 6) (wordsVal s.mem base sd 6) j l)) ∧
      Outside base (D + 32 * j) 32 s.mem t.mem ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := hs.nowrap
  have hj32 : D + 32 * j + 32 ≤ D + 256 := by omega
  simp only [stBody, List.append_assoc]
  rw [← List.append_assoc (limbOf mo j), WP.block_append_iff]
  refine WP.mono (limbSt_ok hs hmo (by omega) hj hc h8) fun s₁ ⟨m1, g1, rd1, wr1⟩ => ?_
  have hs₁ : Scr s₁ base size := ⟨by rw [g1 _ (by decide) (by decide)]; exact hs.rdi, wr1 ▸ hs.wr, nw⟩
  have O1 : Outside base (D + 32 * j) 32 s.mem s₁.mem := by
    rw [m1]; exact (writeW_outside _ _ _ (by omega)).mono le_rfl (by omega)
  rw [← List.append_assoc (limbOf bs j), WP.block_append_iff]
  refine WP.mono (limbSt_ok hs₁ hbs (by omega) hj (by rw [g1 _ (by decide) (by decide)]; exact hc)
    (by rw [g1 _ (by decide) (by decide)]; exact h8)) fun s₂ ⟨m2, g2, rd2, wr2⟩ => ?_
  have hs₂ : Scr s₂ base size := ⟨by rw [g2 _ (by decide) (by decide)]; exact hs₁.rdi, wr2 ▸ hs₁.wr, nw⟩
  have O2 : Outside base (D + 32 * j) 32 s₁.mem s₂.mem := by
    rw [m2]; exact (writeW_outside _ _ _ (by omega)).mono (by omega) (by omega)
  rw [← List.append_assoc (limbOf sd j), WP.block_append_iff]
  refine WP.mono (limbSt_ok hs₂ hsd (by omega) hj
    (by rw [g2 _ (by decide) (by decide), g1 _ (by decide) (by decide)]; exact hc)
    (by rw [g2 _ (by decide) (by decide), g1 _ (by decide) (by decide)]; exact h8)) fun s₃ ⟨m3, g3, rd3, wr3⟩ => ?_
  have hs₃ : Scr s₃ base size := ⟨by rw [g3 _ (by decide) (by decide)]; exact hs₂.rdi, wr3 ▸ hs₂.wr, nw⟩
  have O3 : Outside base (D + 32 * j) 32 s₂.mem s₃.mem := by
    rw [m3]; exact (writeW_outside _ _ _ (by omega)).mono (by omega) (by omega)
  have v2 : wordsVal s₁.mem base bs 6 = wordsVal s.mem base bs 6 := O1.wordsVal (by omega) (by omega)
  have v3 : wordsVal s₂.mem base sd 6 = wordsVal s.mem base sd 6 := by
    rw [O2.wordsVal (by omega) (by omega), O1.wordsVal (by omega) (by omega)]
  have last : WP isa (.block (if j = 7 then [.store (sc (D + 32 * j + 16)) .r8]
      else [.alu32 .xor .rax (.reg .rax), .store (sc (D + 32 * j + 16)) .rax])) s₃ fun t =>
      t.mem = s₃.mem.writeW (off base (D + 32 * j + 16)) (BitVec.ofNat 64 (if j = 7 then 2 ^ 51 else 0)) ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t.gpr r = s₃.gpr r) ∧ t.rd = s₃.rd ∧ t.wr = s₃.wr := by
    by_cases h7 : j = 7
    · simp only [h7, ↓reduceIte]
      refine WP.mono (storeReg_ok hs₃ .r8 (by omega)) fun t ⟨m4, g4, _, kr4⟩ =>
        ⟨by rw [m4, g3 _ (by decide) (by decide), g2 _ (by decide) (by decide), g1 _ (by decide) (by decide), h8]; rfl,
          fun r _ _ => by rw [g4], kr4.rd, kr4.wr⟩
    · simp only [h7, ↓reduceIte]
      rw [show [Instr.alu32 .xor .rax (.reg .rax), .store (sc (D + 32 * j + 16)) .rax] =
        [Instr.alu32 .xor .rax (.reg .rax)] ++ [.store (sc (D + 32 * j + 16)) .rax] from rfl, WP.block_append_iff]
      have hx : WP isa (.block [Instr.alu32 .xor .rax (.reg .rax)]) s₃ fun t =>
          t.gpr .rax = 0 ∧ Keeps [.rax] s₃ t := by
        irun [execAlu32_xor_self]
        refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]
      refine WP.mono hx fun s₄ ⟨e4, k4⟩ => ?_
      refine WP.mono (storeReg_ok (hs₃.of_keeps k4 (by decide)) .rax (by omega)) fun t ⟨m5, g5, _, kr5⟩ =>
        ⟨by rw [m5, e4, k4.2.1]; rfl, fun r h1 _ => by
          rw [g5, k4.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h1)],
          by rw [kr5.rd, k4.2.2.1], by rw [kr5.wr, k4.2.2.2]⟩
  refine WP.mono last fun t ⟨m4, g4, rd4, wr4⟩ => ⟨fun l hl => ?_, ?_, fun r h1 h2 => by
    rw [g4 r h1 h2, g3 r h1 h2, g2 r h1 h2, g1 r h1 h2], by rw [rd4, rd3, rd2, rd1], by rw [wr4, wr3, wr2, wr1]⟩
  · rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [m4, word_wr_ne _ _ _ (Or.inl (by omega)) (by omega) (by omega), m3,
        word_wr_ne _ _ _ (Or.inl (by omega)) (by omega) (by omega), m2,
        word_wr_ne _ _ _ (Or.inl (by omega)) (by omega) (by omega), m1, Nat.mul_zero, Nat.add_zero, word_writeW_self]
      rfl
    · rw [m4, word_wr_ne _ _ _ (Or.inl (by omega)) (by omega) (by omega), m3,
        word_wr_ne _ _ _ (Or.inl (by omega)) (by omega) (by omega), m2, Nat.mul_one, word_writeW_self, v2]
      rfl
    · rw [m4, show D + 32 * j + 8 * 2 = D + 32 * j + 16 by omega, word_writeW_self]
      simp only [laneV]
    · rw [m4, word_wr_ne _ _ _ (Or.inr (by omega)) (by omega) (by omega), m3,
        show D + 32 * j + 8 * 3 = D + 32 * j + 24 by omega, word_writeW_self, v3]
      rfl
  · rw [m4]
    exact O1.trans (O2.trans (O3.trans ((writeW_outside _ _ _ (by omega)).mono (by omega) (by omega))))

/-- The first `k` limbs of `m`, `x`, `0` and the seed into the staging area. -/
theorem stLoop_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D mo bs sd : Nat}
    (hD : D + 256 ≤ size) (hmo : mo + 48 ≤ size) (hbs : bs + 48 ≤ size) (hsd : sd + 48 ≤ size)
    (amo : mo + 48 ≤ D ∨ D + 256 ≤ mo) (abs : bs + 48 ≤ D ∨ D + 256 ≤ bs) (asd : sd + 48 ≤ D ∨ D + 256 ≤ sd)
    (hc : s.gpr .rcx = (2 ^ 52 - 1 : BitVec 64)) (h8 : s.gpr .r8 = (2 ^ 51 : BitVec 64)) :
    ∀ k ≤ 8, WP isa (.block ((List.range k).flatMap (stBody D mo bs sd))) s fun t =>
      (∀ i < k, ∀ l < 4, word t.mem base (D + 32 * i + 8 * l) = BitVec.ofNat 64 (laneV (wordsVal s.mem base mo 6)
        (wordsVal s.mem base bs 6) (wordsVal s.mem base sd 6) i l)) ∧
      Outside base D (32 * k) s.mem t.mem ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _, fun _ _ _ => rfl, rfl, rfl⟩
  | k + 1, hk => by
    have nw := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (stLoop_ok hs hD hmo hbs hsd amo abs asd hc h8 k (by omega))
      fun t ⟨w, O, g, rd, wr⟩ => ?_
    have ht : Scr t base size := ⟨by rw [g _ (by decide) (by decide)]; exact hs.rdi, wr ▸ hs.wr, nw⟩
    have vk : ∀ src, src + 48 ≤ size → src + 48 ≤ D ∨ D + 256 ≤ src →
        wordsVal t.mem base src 6 = wordsVal s.mem base src 6 :=
      fun src h0 h => O.wordsVal (by omega) (by omega)
    refine WP.mono (stBody_ok ht (j := k) (by omega) hD hmo hbs hsd amo abs asd
      (by rw [g _ (by decide) (by decide)]; exact hc) (by rw [g _ (by decide) (by decide)]; exact h8))
      fun u ⟨w', O', g', rd', wr'⟩ => ⟨fun i hi l hl => ?_, ?_, fun r h1 h2 => by rw [g' r h1 h2, g r h1 h2],
        by rw [rd', rd], by rw [wr', wr]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [O'.word (Or.inl (by omega)) (by omega)]; exact w i hi l hl
      · rw [w' l hl, vk mo hmo amo, vk bs hbs abs, vk sd hsd asd]
    · exact (O.mono le_rfl (by omega)).trans (O'.mono (by omega) (by omega))

theorem q_read (m : Mem) (base : Addr) (d : Nat) {k : Nat} (hk : k < 4) :
    qword256 (m.readW (off base d) 256) k = word m base (d + 8 * k) := by
  rw [qword256, show 64 * k = 8 * (8 * k) by omega]
  refine (readW_extract _ _ (k := 8 * k) (n := 8) (by omega)).trans ?_
  simp only [Mont.word, off, BitVec.ofNat_add, BitVec.add_assoc]

theorem X_inj {i j : Nat} (hi : i < 8) (hj : j < 8) (h : X i = X j) : i = j := by
  have : ∀ i < 8, ∀ j < 8, X i = X j → i = j := by decide
  exact this i hi j hj h

/-- The staged limbs into `X`. -/
theorem evLoads_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D : Nat} (hD : D + 256 ≤ size) :
    ∀ k ≤ 8, WP isa (.block ((List.range k).map fun j => .evLoad (X j) (sc (D + 32 * j)))) s fun t =>
      (∀ j < k, ∀ i < 4, qword256 (t.vy (X j)) i = word s.mem base (D + 32 * j + 8 * i)) ∧
      (∀ r, (∀ j < k, r ≠ X j) → t.vy r = s.vy r) ∧ t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | k + 1, hk => by
    rw [List.range_succ, List.map_append, List.map_singleton, WP.block_append_iff]
    refine WP.mono (evLoads_ok hs hD k (by omega)) fun t ⟨q, v, g, m, rd, wr⟩ => ?_
    have ht : Scr t base size := ⟨by rw [g]; exact hs.rdi, wr ▸ hs.wr, hs.nowrap⟩
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, State.load256, in32 ht (by omega : D + 32 * k + 32 ≤ size),
      ↓reduceIte, Option.map_some, Option.some.injEq, exists_eq_left', setVy_gpr, setVy_mem, setVy_rd, setVy_wr]
    refine ⟨fun j hj i hi => ?_, fun r hr => ?_, g, m, rd, wr⟩
    · rw [vy_setVy]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have hne : X j ≠ X k := fun h => by have := X_inj (by omega) (by omega) h; omega
        simp only [hne, ↓reduceIte]; exact q j hj i hi
      · simp only [↓reduceIte]; rw [ea_sc, ht.rdi, q_read _ _ _ hi, m]
    · simp only [vy_setVy, hr k (by omega), ↓reduceIte]; exact v r fun j hj => hr j (by omega)

abbrev mtBody (D j : Nat) : List Instr :=
  [.mov .rax (.mem (sc (D + 32 * j)))] ++ (if j = 7 then [.alu .sub .rax (.reg .r8)] else []) ++
    [.store (sc (oMT D + 32 * j + 16)) .rax, .store (sc (oMT D + 32 * j + 24)) .rax, .alu32 .xor .rax (.reg .rax),
      .store (sc (oMT D + 32 * j)) .rax, .store (sc (oMT D + 32 * j + 8)) .rax]

/-- `m`'s limb `j` from the staging area into lanes `2`, `3` of the table, `0` into lanes `0`, `1`. -/
theorem mtBody_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D j v : Nat} (hD : D + 256 ≤ size)
    (hj : j < 8) (hv : word s.mem base (D + 32 * j) = BitVec.ofNat 64 (if j = 7 then v + 2 ^ 51 else v))
    (hv' : v < 2 ^ 52) (h8 : s.gpr .r8 = (2 ^ 51 : BitVec 64)) :
    WP isa (.block (mtBody D j)) s fun t =>
      (∀ l < 4, word t.mem base (D + 32 * j + 8 * l) = if l < 2 then 0 else BitVec.ofNat 64 v) ∧
      Outside base (D + 32 * j) 32 s.mem t.mem ∧ (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := hs.nowrap
  have hA : WP isa (.block ([.mov .rax (.mem (sc (D + 32 * j)))] ++ (if j = 7 then [.alu .sub .rax (.reg .r8)] else [])))
      s fun t => t.gpr .rax = BitVec.ofNat 64 v ∧ Keeps [.rax] s t := by
    by_cases h7 : j = 7
    · subst h7
      have L := load_sc hs (d := D + 32 * 7) (by omega)
      simp only [↓reduceIte, List.cons_append, List.nil_append] at hv ⊢
      irun [L, h8]
      refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
      · rw [hv]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (2 ^ 51 : BitVec 64).toNat = 2 ^ 51 from rfl]
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]
    · have L := load_sc hs (d := D + 32 * j) (by omega)
      simp only [h7, ↓reduceIte, List.append_nil] at hv ⊢
      irun [L]
      refine ⟨hv, fun r hr => ?_, rfl, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [RegUpd.gpr_setReg, hr, ite_false]
  rw [mtBody, WP.block_append_iff]
  refine WP.mono hA fun s₁ ⟨e1, k1⟩ => ?_
  have hs₁ := hs.of_keeps k1 (by decide)
  rw [show [Instr.store (sc (oMT D + 32 * j + 16)) .rax, .store (sc (oMT D + 32 * j + 24)) .rax,
      .alu32 .xor .rax (.reg .rax), .store (sc (oMT D + 32 * j)) .rax, .store (sc (oMT D + 32 * j + 8)) .rax] =
      [.store (sc (oMT D + 32 * j + 16)) .rax] ++ ([.store (sc (oMT D + 32 * j + 24)) .rax] ++
      ([.alu32 .xor .rax (.reg .rax)] ++ ([.store (sc (oMT D + 32 * j)) .rax] ++
      [.store (sc (oMT D + 32 * j + 8)) .rax]))) from rfl]
  simp only [oMT]
  rw [WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₁ .rax (d := D + 32 * j + 16) (by omega)) fun s₂ ⟨m2, g2, _, kr2⟩ => ?_
  have hs₂ : Scr s₂ base size := ⟨by rw [g2]; exact hs₁.rdi, kr2.wr ▸ hs₁.wr, nw⟩
  rw [WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₂ .rax (d := D + 32 * j + 24) (by omega)) fun s₃ ⟨m3, g3, _, kr3⟩ => ?_
  have hs₃ : Scr s₃ base size := ⟨by rw [g3]; exact hs₂.rdi, kr3.wr ▸ hs₂.wr, nw⟩
  rw [WP.block_append_iff]
  have hx : WP isa (.block [Instr.alu32 .xor .rax (.reg .rax)]) s₃ fun t => t.gpr .rax = 0 ∧ Keeps [.rax] s₃ t := by
    irun [execAlu32_xor_self]
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]
  refine WP.mono hx fun s₄ ⟨e4, k4⟩ => ?_
  have hs₄ := hs₃.of_keeps k4 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₄ .rax (d := D + 32 * j) (by omega)) fun s₅ ⟨m5, g5, _, kr5⟩ => ?_
  have hs₅ : Scr s₅ base size := ⟨by rw [g5]; exact hs₄.rdi, kr5.wr ▸ hs₄.wr, nw⟩
  refine WP.mono (storeReg_ok hs₅ .rax (d := D + 32 * j + 8) (by omega)) fun t ⟨m6, g6, _, kr6⟩ =>
    ⟨fun l hl => ?_, ?_, fun r hr => ?_, by rw [kr6.rd, kr5.rd, k4.2.2.1, kr3.rd, kr2.rd, k1.2.2.1],
      by rw [kr6.wr, kr5.wr, k4.2.2.2, kr3.wr, kr2.wr, k1.2.2.2]⟩
  · have r5 : s₅.gpr .rax = 0 := by rw [g5, e4]
    have r2 : s₂.gpr .rax = BitVec.ofNat 64 v := by rw [g2, e1]
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [m6, word_wr_ne _ _ _ (Or.inl (by omega)) (by omega) (by omega), m5, Nat.mul_zero, Nat.add_zero,
        word_writeW_self, e4]; rfl
    · rw [m6, Nat.mul_one, word_writeW_self, r5]; rfl
    · rw [m6, word_wr_ne _ _ _ (Or.inr (by omega)) (by omega) (by omega), m5,
        word_wr_ne _ _ _ (Or.inr (by omega)) (by omega) (by omega), k4.2.1, m3,
        word_wr_ne _ _ _ (Or.inl (by omega)) (by omega) (by omega), m2,
        show D + 32 * j + 8 * 2 = D + 32 * j + 16 by omega, word_writeW_self, e1]; rfl
    · rw [m6, word_wr_ne _ _ _ (Or.inr (by omega)) (by omega) (by omega), m5,
        word_wr_ne _ _ _ (Or.inr (by omega)) (by omega) (by omega), k4.2.1, m3,
        show D + 32 * j + 8 * 3 = D + 32 * j + 24 by omega, word_writeW_self, r2]; rfl
  · rw [m6, m5, k4.2.1, m3, m2, k1.2.1]
    exact ((writeW_outside _ _ _ (by omega)).mono (by omega) (by omega)).trans
      (((writeW_outside _ _ _ (by omega)).mono (by omega) (by omega)).trans
      (((writeW_outside _ _ _ (by omega)).mono (by omega) (by omega)).trans
      ((writeW_outside _ _ _ (by omega)).mono (by omega) (by omega))))
  · rw [g6, g5, k4.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr), g3, g2,
      k1.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr)]

/-- The first `k` limbs of `m` into the table. -/
theorem mtLoop_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D : Nat} (hD : D + 256 ≤ size)
    {v : Nat → Nat} (hv : ∀ i < 8, word s.mem base (D + 32 * i) = BitVec.ofNat 64 (if i = 7 then v i + 2 ^ 51 else v i))
    (hv' : ∀ i < 8, v i < 2 ^ 52) (h8 : s.gpr .r8 = (2 ^ 51 : BitVec 64)) :
    ∀ k ≤ 8, WP isa (.block ((List.range k).flatMap (mtBody D))) s fun t =>
      (∀ i < k, ∀ l < 4, word t.mem base (D + 32 * i + 8 * l) = if l < 2 then 0 else BitVec.ofNat 64 (v i)) ∧
      Outside base D (32 * k) s.mem t.mem ∧ (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _, fun _ _ => rfl, rfl, rfl⟩
  | k + 1, hk => by
    have nw := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (mtLoop_ok hs hD hv hv' h8 k (by omega)) fun t ⟨w, O, g, rd, wr⟩ => ?_
    have ht : Scr t base size := ⟨by rw [g _ (by decide)]; exact hs.rdi, wr ▸ hs.wr, nw⟩
    refine WP.mono (mtBody_ok ht (j := k) hD (by omega)
      (by rw [O.word (Or.inr (by omega)) (by omega)]; exact hv k (by omega)) (hv' k (by omega))
      (by rw [g _ (by decide)]; exact h8))
      fun u ⟨w', O', g', rd', wr'⟩ => ⟨fun i hi l hl => ?_, ?_, fun r h1 => by rw [g' r h1, g r h1],
        by rw [rd', rd], by rw [wr', wr]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [O'.word (Or.inl (by omega)) (by omega)]; exact w i hi l hl
      · exact w' l hl
    · exact (O.mono le_rfl (by omega)).trans (O'.mono (by omega) (by omega))

/-- `m'` into lanes `2`, `3` of its table, `0` into lanes `0`, `1`. -/
theorem miBody_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D md : Nat} (hD : oMI D + 32 ≤ size)
    (hmd : md + 8 ≤ size) :
    WP isa (.block [.mov .rax (.mem (sc md)), .store (sc (oMI D + 16)) .rax, .store (sc (oMI D + 24)) .rax,
      .alu32 .xor .rax (.reg .rax), .store (sc (oMI D)) .rax, .store (sc (oMI D + 8)) .rax]) s fun t =>
      (∀ l < 4, word t.mem base (oMI D + 8 * l) = if l < 2 then 0 else word s.mem base md) ∧
      Outside base (oMI D) 32 s.mem t.mem ∧ (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := hs.nowrap
  have hA : WP isa (.block [.mov .rax (.mem (sc md))]) s fun t => t.gpr .rax = word s.mem base md ∧ Keeps [.rax] s t := by
    irun [load_sc hs hmd]
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]
  rw [show [Instr.mov .rax (.mem (sc md)), .store (sc (oMI D + 16)) .rax, .store (sc (oMI D + 24)) .rax,
      .alu32 .xor .rax (.reg .rax), .store (sc (oMI D)) .rax, .store (sc (oMI D + 8)) .rax] =
      [.mov .rax (.mem (sc md))] ++ ([.store (sc (oMI D + 16)) .rax] ++ ([.store (sc (oMI D + 24)) .rax] ++
      ([.alu32 .xor .rax (.reg .rax)] ++ ([.store (sc (oMI D)) .rax] ++ [.store (sc (oMI D + 8)) .rax])))) from rfl,
    WP.block_append_iff]
  refine WP.mono hA fun s₁ ⟨e1, k1⟩ => ?_
  have hs₁ := hs.of_keeps k1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₁ .rax (d := oMI D + 16) (by omega)) fun s₂ ⟨m2, g2, _, kr2⟩ => ?_
  have hs₂ : Scr s₂ base size := ⟨by rw [g2]; exact hs₁.rdi, kr2.wr ▸ hs₁.wr, nw⟩
  rw [WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₂ .rax (d := oMI D + 24) (by omega)) fun s₃ ⟨m3, g3, _, kr3⟩ => ?_
  have hs₃ : Scr s₃ base size := ⟨by rw [g3]; exact hs₂.rdi, kr3.wr ▸ hs₂.wr, nw⟩
  rw [WP.block_append_iff]
  have hx : WP isa (.block [Instr.alu32 .xor .rax (.reg .rax)]) s₃ fun t => t.gpr .rax = 0 ∧ Keeps [.rax] s₃ t := by
    irun [execAlu32_xor_self]
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]
  refine WP.mono hx fun s₄ ⟨e4, k4⟩ => ?_
  have hs₄ := hs₃.of_keeps k4 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₄ .rax (d := oMI D) (by omega)) fun s₅ ⟨m5, g5, _, kr5⟩ => ?_
  have hs₅ : Scr s₅ base size := ⟨by rw [g5]; exact hs₄.rdi, kr5.wr ▸ hs₄.wr, nw⟩
  refine WP.mono (storeReg_ok hs₅ .rax (d := oMI D + 8) (by omega)) fun t ⟨m6, g6, _, kr6⟩ =>
    ⟨fun l hl => ?_, ?_, fun r hr => ?_, by rw [kr6.rd, kr5.rd, k4.2.2.1, kr3.rd, kr2.rd, k1.2.2.1],
      by rw [kr6.wr, kr5.wr, k4.2.2.2, kr3.wr, kr2.wr, k1.2.2.2]⟩
  · have r5 : s₅.gpr .rax = 0 := by rw [g5, e4]
    have r2 : s₂.gpr .rax = word s.mem base md := by rw [g2, e1]
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [m6, word_wr_ne _ _ _ (Or.inl (by omega)) (by omega) (by omega), m5, Nat.mul_zero, Nat.add_zero,
        word_writeW_self, e4]; rfl
    · rw [m6, Nat.mul_one, word_writeW_self, r5]; rfl
    · rw [m6, word_wr_ne _ _ _ (Or.inr (by omega)) (by omega) (by omega), m5,
        word_wr_ne _ _ _ (Or.inr (by omega)) (by omega) (by omega), k4.2.1, m3,
        word_wr_ne _ _ _ (Or.inl (by omega)) (by omega) (by omega), m2,
        show oMI D + 8 * 2 = oMI D + 16 by omega, word_writeW_self, e1]; rfl
    · rw [m6, word_wr_ne _ _ _ (Or.inr (by omega)) (by omega) (by omega), m5,
        word_wr_ne _ _ _ (Or.inr (by omega)) (by omega) (by omega), k4.2.1, m3,
        show oMI D + 8 * 3 = oMI D + 24 by omega, word_writeW_self, r2]; rfl
  · rw [m6, m5, k4.2.1, m3, m2, k1.2.1]
    exact ((writeW_outside _ _ _ (by omega)).mono (by omega) (by omega)).trans
      (((writeW_outside _ _ _ (by omega)).mono (by omega) (by omega)).trans
      (((writeW_outside _ _ _ (by omega)).mono (by omega) (by omega)).trans
      ((writeW_outside _ _ _ (by omega)).mono (by omega) (by omega))))
  · rw [g6, g5, k4.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr), g3, g2,
      k1.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr)]

/-- The constants: `2^51` and the mask in memory, the mask in lanes, `rcx`, `r8`. -/
theorem pre_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {D : Nat} (hD : oMS D + 8 ≤ size) :
    WP isa (.block [.movImm64 .rax (2 ^ 51), .store (sc (oBS D)) .rax, .movImm64 .rax (2 ^ 52 - 1),
      .store (sc (oMS D)) .rax, .evBroadcastLoad rMask (sc (oMS D)), .movImm64 .rcx (2 ^ 52 - 1),
      .movImm64 .r8 (2 ^ 51)]) s fun t =>
      word t.mem base (oBS D) = 2 ^ 51 ∧ (∀ k < 4, qword256 (t.vy rMask) k = 0xFFFFFFFFFFFFF) ∧
      t.gpr .rcx = (2 ^ 52 - 1 : BitVec 64) ∧ t.gpr .r8 = (2 ^ 51 : BitVec 64) ∧
      Outside base (oBS D) 16 s.mem t.mem ∧ (∀ r, r ∉ [Reg.rax, .rcx, .r8] → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := hs.nowrap
  rw [show [Instr.movImm64 .rax (2 ^ 51), .store (sc (oBS D)) .rax, .movImm64 .rax (2 ^ 52 - 1),
      .store (sc (oMS D)) .rax, .evBroadcastLoad rMask (sc (oMS D)), .movImm64 .rcx (2 ^ 52 - 1),
      .movImm64 .r8 (2 ^ 51)] = [.movImm64 .rax (2 ^ 51)] ++ ([.store (sc (oBS D)) .rax] ++
      ([.movImm64 .rax (2 ^ 52 - 1)] ++ ([.store (sc (oMS D)) .rax] ++ ([.evBroadcastLoad rMask (sc (oMS D))] ++
      [.movImm64 .rcx (2 ^ 52 - 1), .movImm64 .r8 (2 ^ 51)])))) from rfl, WP.block_append_iff]
  have mv : ∀ (u : State) (v : BitVec 64), WP isa (.block [.movImm64 .rax v]) u fun t =>
      t.gpr .rax = v ∧ Keeps [.rax] u t := fun u v => by
    irun
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg, hr, ite_false]
  refine WP.mono (mv s _) fun s₁ ⟨e1, k1⟩ => ?_
  have hs₁ := hs.of_keeps k1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₁ .rax (d := oBS D) (by simp only [oBS, oMS] at *; omega)) fun s₂ ⟨m2, g2, _, kr2⟩ => ?_
  have hs₂ : Scr s₂ base size := ⟨by rw [g2]; exact hs₁.rdi, kr2.wr ▸ hs₁.wr, nw⟩
  rw [WP.block_append_iff]
  refine WP.mono (mv s₂ _) fun s₃ ⟨e3, k3⟩ => ?_
  have hs₃ := hs₂.of_keeps k3 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (storeReg_ok hs₃ .rax (d := oMS D) hD) fun s₄ ⟨m4, g4, _, kr4⟩ => ?_
  have hs₄ : Scr s₄ base size := ⟨by rw [g4]; exact hs₃.rdi, kr4.wr ▸ hs₃.wr, nw⟩
  rw [WP.block_append_iff]
  have hb : WP isa (.block [.evBroadcastLoad rMask (sc (oMS D))]) s₄ fun t =>
      t = s₄.setVy rMask (word s₄.mem base (oMS D) ++ word s₄.mem base (oMS D) ++ word s₄.mem base (oMS D) ++
        word s₄.mem base (oMS D)) := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, load_sc hs₄ hD, Option.map_some,
      Option.some.injEq, exists_eq_left']
  refine WP.mono hb fun s₅ e5 => ?_
  subst e5
  have hs₅ : Scr (s₄.setVy rMask (word s₄.mem base (oMS D) ++ word s₄.mem base (oMS D) ++ word s₄.mem base (oMS D) ++
      word s₄.mem base (oMS D))) base size := ⟨by rw [setVy_gpr]; exact hs₄.rdi, by rw [setVy_wr]; exact hs₄.wr, nw⟩
  have h6 : WP isa (.block [.movImm64 .rcx (2 ^ 52 - 1), .movImm64 .r8 (2 ^ 51)])
      (s₄.setVy rMask (word s₄.mem base (oMS D) ++ word s₄.mem base (oMS D) ++ word s₄.mem base (oMS D) ++
        word s₄.mem base (oMS D))) fun t => t.gpr .rcx = (2 ^ 52 - 1 : BitVec 64) ∧ t.gpr .r8 = (2 ^ 51 : BitVec 64) ∧
        Keeps [.rcx, .r8] (s₄.setVy rMask (word s₄.mem base (oMS D) ++ word s₄.mem base (oMS D) ++
          word s₄.mem base (oMS D) ++ word s₄.mem base (oMS D))) t := by
    irun
    refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, hr.1, hr.2, ite_false]
  refine WP.mono (vk_keep _ rfl h6) fun t ⟨⟨c6, r6, k6⟩, v6⟩ => ?_
  have wMS : word s₄.mem base (oMS D) = 0xFFFFFFFFFFFFF := by rw [m4, word_writeW_self, e3]; rfl
  have O : Outside base (oBS D) 16 s.mem t.mem := by
    rw [k6.2.1, setVy_mem, m4, k3.2.1, m2, k1.2.1]
    exact ((writeW_outside _ _ _ (by simp only [oBS, oMS] at *; omega)).mono le_rfl (by omega)).trans
      ((writeW_outside _ _ _ (by omega)).mono (by simp only [oBS, oMS]; omega) (by simp only [oBS, oMS]; omega))
  refine ⟨?_, fun k hk => ?_, c6, r6, O, fun r hr => ?_, ?_, ?_⟩
  · rw [k6.2.1, setVy_mem, m4, word_wr_ne _ _ _ (Or.inl (by simp only [oBS, oMS]; omega))
      (by simp only [oBS, oMS] at *; omega) (by simp only [oBS, oMS] at *; omega), k3.2.1, m2, word_writeW_self, e1]
  · rw [v6, vy_setVy]; simp only [↓reduceIte]; rw [wMS]; exact q_bcast (hk := hk) _
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [k6.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.2.1, hr.2.2⟩),
      setVy_gpr, g4, k3.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.1), g2,
      k1.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hr.1)]
  · rw [k6.2.2.1, setVy_rd, kr4.rd, k3.2.2.1, kr2.rd, k1.2.2.1]
  · rw [k6.2.2.2, setVy_wr, kr4.wr, k3.2.2.2, kr2.wr, k1.2.2.2]

theorem top_limb {V : Nat} (h : V < 2 ^ 384) : V / 2 ^ (52 * 7) % 2 ^ 52 = V / 2 ^ 364 := by
  rw [show 52 * 7 = 364 from rfl]; omega

/-- What `stage` leaves, for `m`, `x`, the seed and `m'` read from `mo`, `bs`, `sd` and `md`. -/
structure SOut (base : Addr) (size D : Nat) (Vm Vx Vc mi : Nat) (t : State) : Prop where
  scr : Scr t base size
  x : ∀ j < 8, ∀ k < 4, qword256 (t.vy (X j)) k = BitVec.ofNat 64 (laneV Vm Vx Vc j k)
  mask : ∀ k < 4, qword256 (t.vy rMask) k = 0xFFFFFFFFFFFFF
  cw : ∀ j < 3, ∀ k < 4, word t.mem base (oCW D + 32 * j + 8 * k) = qword256 (t.vy (X j)) k
  tb : TblOk t D Vm mi
  bs : word t.mem base (oBS D) = 2 ^ 51

theorem stage_eq (P : InvCfg) (sd md : Nat) : stage P sd md =
    ([.movImm64 .rax (2 ^ 51), .store (sc (oBS P.tbl)) .rax, .movImm64 .rax (2 ^ 52 - 1),
      .store (sc (oMS P.tbl)) .rax, .evBroadcastLoad rMask (sc (oMS P.tbl)), .movImm64 .rcx (2 ^ 52 - 1),
      .movImm64 .r8 (2 ^ 51)] : List Instr) ++ (List.range 8).flatMap (stBody P.tbl P.M.mo P.base sd) ++
    (List.range 8).map (fun j => .evLoad (X j) (sc (P.tbl + 32 * j))) ++ cwStores P.tbl ++
    (List.range 8).flatMap (mtBody P.tbl) ++
    ([.mov .rax (.mem (sc md)), .store (sc (oMI P.tbl + 16)) .rax, .store (sc (oMI P.tbl + 24)) .rax,
      .alu32 .xor .rax (.reg .rax), .store (sc (oMI P.tbl)) .rax, .store (sc (oMI P.tbl + 8)) .rax] : List Instr) := rfl

/-- `stage`: `m`, `x` and the seed in lanes, `CW`, `m`'s table and `m'`. -/
theorem stage_ok (P : InvCfg) {sd md : Nat} {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hD : oCnt P.tbl + 8 ≤ size) (hmo : P.M.mo + 48 ≤ size) (hbs : P.base + 48 ≤ size) (hsd : sd + 48 ≤ size)
    (hmd : md + 8 ≤ size) (amo : P.M.mo + 48 ≤ P.tbl ∨ P.tbl + 448 ≤ P.M.mo)
    (abs : P.base + 48 ≤ P.tbl ∨ P.tbl + 448 ≤ P.base) (asd : sd + 48 ≤ P.tbl ∨ P.tbl + 448 ≤ sd)
    (amd : md + 8 ≤ P.tbl ∨ P.tbl + 448 ≤ md) :
    WP isa (.block (stage P sd md)) s fun t =>
      SOut base size P.tbl (wordsVal s.mem base P.M.mo 6) (wordsVal s.mem base P.base 6) (wordsVal s.mem base sd 6)
        (word s.mem base md).toNat t ∧
      Outside base P.tbl 440 s.mem t.mem ∧ (∀ r, r ∉ [Reg.rax, .rcx, .rdx, .r8] → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := hs.nowrap
  set D := P.tbl with hDdef
  simp only [oCnt] at hD
  set Vm := wordsVal s.mem base P.M.mo 6
  set Vx := wordsVal s.mem base P.base 6
  set Vc := wordsVal s.mem base sd 6
  have hVm : Vm < 2 ^ 384 := by have := wordsVal_lt s.mem base P.M.mo 6; omega
  rw [stage_eq]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (pre_ok hs (D := D) (by simp only [oMS]; omega)) fun s₁ ⟨bs1, mk1, c1, r1, O1, g1, rd1, wr1⟩ => ?_
  have hs₁ : Scr s₁ base size := ⟨by rw [g1 _ (by decide)]; exact hs.rdi, wr1 ▸ hs.wr, nw⟩
  have v1 : ∀ src, src + 48 ≤ size → src + 48 ≤ D ∨ D + 448 ≤ src →
      wordsVal s₁.mem base src 6 = wordsVal s.mem base src 6 :=
    fun src h0 h => O1.wordsVal (by simp only [oBS]; omega) (by omega)
  rw [WP.block_append_iff]
  refine WP.mono (vk_keep _ rfl (stLoop_ok hs₁ (D := D) (mo := P.M.mo) (bs := P.base) (sd := sd) (by omega) hmo hbs
    hsd (by omega) (by omega) (by omega) c1 r1 8 le_rfl)) fun s₂ ⟨⟨w2, O2, g2, rd2, wr2⟩, vy2⟩ => ?_
  rw [v1 _ hmo amo, v1 _ hbs abs, v1 _ hsd asd] at w2
  have hs₂ : Scr s₂ base size := ⟨by rw [g2 _ (by decide) (by decide)]; exact hs₁.rdi, wr2 ▸ hs₁.wr, nw⟩
  rw [WP.block_append_iff]
  refine WP.mono (evLoads_ok hs₂ (D := D) (by omega) 8 le_rfl) fun s₃ ⟨q3, v3, g3, m3, rd3, wr3⟩ => ?_
  have hs₃ : Scr s₃ base size := ⟨by rw [g3]; exact hs₂.rdi, wr3 ▸ hs₂.wr, nw⟩
  have x3 : ∀ j < 8, ∀ k < 4, qword256 (s₃.vy (X j)) k = BitVec.ofNat 64 (laneV Vm Vx Vc j k) :=
    fun j hj k hk => by rw [q3 j hj k hk, w2 j hj k hk]
  rw [WP.block_append_iff]
  refine WP.mono (cwStores_ok hs₃ D (by simp only [oCW]; omega)) fun s₄ ⟨e4, cw4, O4⟩ => ?_
  have hs₄ : Scr s₄ base size := by rw [e4]; exact ⟨hs₃.rdi, hs₃.wr, nw⟩
  have vy4 : ∀ r, s₄.vy r = s₃.vy r := fun r => by rw [e4]; rfl
  have hv : ∀ i < 8, word s₄.mem base (D + 32 * i) = BitVec.ofNat 64
      (if i = 7 then (fun j => if j = 7 then Vm / 2 ^ 364 else limbN Vm j) i + 2 ^ 51
        else (fun j => if j = 7 then Vm / 2 ^ 364 else limbN Vm j) i) := fun i hi => by
    rw [O4.word (Or.inl (by simp only [oCW]; omega)) (by omega), m3]
    have := w2 i hi 0 (by decide)
    rw [Nat.mul_zero, Nat.add_zero] at this
    rw [this]; simp only [laneV]
    by_cases h7 : i = 7
    · subst h7; simp only [limbN, ↓reduceIte]; rfl
    · simp only [h7, ↓reduceIte]; rfl
  have hv' : ∀ i < 8, (fun j => if j = 7 then Vm / 2 ^ 364 else limbN Vm j) i < 2 ^ 52 := fun i hi => by
    by_cases h7 : i = 7
    · subst h7; simp only [↓reduceIte]; omega
    · simp only [h7, ↓reduceIte]; exact limbN_lt (by omega) i
  rw [WP.block_append_iff]
  refine WP.mono (vk_keep _ rfl (mtLoop_ok hs₄ (D := D) (by omega) hv hv'
    (by rw [e4, g3, g2 _ (by decide) (by decide), r1]) 8 le_rfl)) fun s₅ ⟨⟨w5, O5, g5, rd5, wr5⟩, vy5⟩ => ?_
  have hs₅ : Scr s₅ base size := ⟨by rw [g5 _ (by decide)]; exact hs₄.rdi, wr5 ▸ hs₄.wr, nw⟩
  refine WP.mono (vk_keep _ rfl (miBody_ok hs₅ (D := D) (md := md) (by simp only [oMI]; omega) hmd))
    fun t ⟨⟨w6, O6, g6, rd6, wr6⟩, vy6⟩ => ?_
  have md6 : word s₅.mem base md = word s.mem base md := by
    rw [O5.word (by omega) (by omega), O4.word (by simp only [oCW]; omega) (by omega), m3,
      O2.word (by omega) (by omega),
      O1.word (by simp only [oBS]; omega) (by omega)]
  have vyt : ∀ r, t.vy r = s₃.vy r := fun r => by rw [vy6, vy5, vy4]
  refine ⟨⟨⟨by rw [g6 _ (by decide)]; exact hs₅.rdi, wr6 ▸ hs₅.wr, nw⟩, fun j hj k hk => by rw [vyt]; exact x3 j hj k hk,
    fun k hk => ?_, fun j hj k hk => ?_, ⟨fun j hj k hk => ?_, fun k hk => ?_⟩, ?_⟩, ?_, fun r hr => ?_, ?_, ?_⟩
  · rw [vyt, v3 _ (fun j hj => by
      have : ∀ j < 8, rMask ≠ X j := by decide
      exact this j hj), vy2]; exact mk1 k hk
  · rw [O6.word (Or.inr (by simp only [oMI, oCW]; omega)) (by simp only [oCW] at *; omega),
      O5.word (Or.inr (by simp only [oCW]; omega)) (by simp only [oCW] at *; omega), cw4 j hj k hk, vyt]
  · rw [ea_sc, show t.gpr .rdi = base by rw [g6 _ (by decide)]; exact hs₅.rdi, q_read _ _ _ hk,
      O6.word (Or.inl (by simp only [oMI, oMT]; omega)) (by simp only [oMT]; omega)]
    simp only [oMT] at w5 ⊢
    rw [w5 j hj k hk]
    by_cases h7 : j = 7
    · subst h7; simp only [↓reduceIte]
      split
      · rfl
      · congr 1; omega
    · simp only [h7, ↓reduceIte, limbN]
  · rw [ea_sc, show t.gpr .rdi = base by rw [g6 _ (by decide)]; exact hs₅.rdi, q_read _ _ _ hk, w6 k hk, md6]
    split <;> simp
  · rw [O6.word (Or.inr (by simp only [oMI, oBS]; omega)) (by simp only [oBS]; omega),
      O5.word (Or.inr (by simp only [oBS]; omega)) (by simp only [oBS]; omega), e4,
      O4.word (Or.inr (by simp only [oCW, oBS]; omega)) (by simp only [oBS]; omega), m3,
      O2.word (Or.inr (by simp only [oBS]; omega)) (by simp only [oBS]; omega), bs1]
  · have O4' : Outside base D 440 s₂.mem s₄.mem := by
      rw [← m3]; exact O4.mono (by simp only [oCW]; omega) (by simp only [oCW]; omega)
    have O56 : Outside base D 440 s₄.mem t.mem :=
      (O5.mono le_rfl (by omega)).trans (O6.mono (by simp only [oMI]; omega) (by simp only [oMI]; omega))
    exact (O1.mono (by simp only [oBS]; omega) (by simp only [oBS]; omega)).trans
      ((O2.mono le_rfl (by omega)).trans (O4'.trans O56))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g6 r hr.1, g5 r hr.1, e4, g3, g2 r hr.1 hr.2.2.1, g1 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.1, hr.2.1, hr.2.2.2⟩)]
  · rw [rd6, rd5, e4]; exact (show s₃.rd = s.rd by rw [rd3, rd2, rd1])
  · rw [wr6, wr5, e4]; exact (show s₃.wr = s.wr by rw [wr3, wr2, wr1])

theorem limbs_val {V : Nat} : V8 (fun j => ((limbN V j : Nat) : Int)) - 2 ^ 51 * (2 ^ 52) ^ 7 = V := by
  have e : ∀ j, ((V / 2 ^ (52 * j) : Nat) : Int) =
      ((V / 2 ^ (52 * j) % 2 ^ 52 : Nat) : Int) + 2 ^ 52 * ((V / 2 ^ (52 * (j + 1)) : Nat) : Int) := fun j => by
    rw [show 52 * (j + 1) = 52 * j + 52 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    exact_mod_cast (Nat.mod_add_div _ _).symm
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  have e6 := e 6
  simp only [Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at e0 e1 e2 e3 e4 e5 e6
  simp only [V8, limbN, Nat.reduceEqDiff, ↓reduceIte, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rw [show (364 : Nat) = 52 * 7 from rfl, Nat.cast_add]
  generalize (2 : Int) ^ 52 = B at e0 e1 e2 e3 e4 e5 e6 ⊢
  linear_combination -(e0 + B * e1 + B ^ 2 * e2 + B ^ 3 * e3 + B ^ 4 * e4 + B ^ 5 * e5 + B ^ 6 * e6)

theorem zero_val : V8 (fun j => (((if j = 7 then 2 ^ 51 else 0 : Nat) : Nat) : Int)) - 2 ^ 51 * (2 ^ 52) ^ 7 = 0 := by
  simp only [V8, Nat.reduceEqDiff, ↓reduceIte, Nat.cast_zero, Nat.cast_pow, Nat.cast_ofNat]
  generalize (2 : Int) ^ 52 = B
  ring

theorem xrep_of {t : State} {Vm Vx Vc : Nat} (hm : Vm < 2 ^ 384) (hx : Vx < 2 ^ 384) (hc : Vc < 2 ^ 384)
    (h : ∀ j < 8, ∀ k < 4, qword256 (t.vy (X j)) k = BitVec.ofNat 64 (laneV Vm Vx Vc j k)) :
    XRep t (w4 Vm Vx 0 Vc) := by
  have lt : ∀ j < 8, ∀ k < 4, laneV Vm Vx Vc j k < 2 ^ 52 := fun j _ k hk => by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · exact limbN_lt hm j
    · exact limbN_lt hx j
    · simp only [laneV]; split <;> omega
    · exact limbN_lt hc j
  have tn : ∀ j < 8, ∀ k < 4, (qword256 (t.vy (X j)) k).toNat = laneV Vm Vx Vc j k := fun j hj k hk => by
    rw [h j hj k hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := lt j hj k hk; omega)]
  refine ⟨fun j hj k hk => by rw [tn j hj k hk]; exact lt j hj k hk, fun k hk => ?_⟩
  rw [V8_congr (g := fun j => ((laneV Vm Vx Vc j k : Nat) : Int)) fun j hj => by rw [tn j hj k hk]]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · exact limbs_val
  · exact limbs_val
  · exact zero_val
  · exact limbs_val

theorem init4_ok (s : State) :
    WP isa (.block [.movImm64 .r9 (2 ^ 51), .mov .r12 (.reg .r9), .alu32 .xor .r10 (.reg .r10),
      .alu32 .xor .r11 (.reg .r11)]) s fun t => t.gpr .r9 = (2 ^ 51 : BitVec 64) ∧ t.gpr .r10 = 0 ∧
      t.gpr .r11 = 0 ∧ t.gpr .r12 = (2 ^ 51 : BitVec 64) ∧ Keeps [.r9, .r10, .r11, .r12] s t := by
  irun [execAlu32_xor_self]
  refine ⟨fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h9, h10, h11, h12⟩ := hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, h9, h10, h11, h12, ite_false]

theorem tail3_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat} (hd : d + 8 ≤ size) :
    WP isa (.block [.mov32 .rbx (.imm 1), .mov32 .rax (.imm 17), .store (sc d) .rax]) s fun t =>
      t.gpr .rbx = 1 ∧ t.mem = s.mem.writeW (off base d) (BitVec.ofNat 64 17) ∧ Keeps [.rax, .rbx] s { t with mem := s.mem } := by
  rw [show [Instr.mov32 .rbx (.imm 1), .mov32 .rax (.imm 17), .store (sc d) .rax] =
    [.mov32 .rbx (.imm 1), .mov32 .rax (.imm 17)] ++ [.store (sc d) .rax] from rfl, WP.block_append_iff]
  have h2 : WP isa (.block [Instr.mov32 .rbx (.imm 1), .mov32 .rax (.imm 17)]) s fun t =>
      t.gpr .rbx = 1 ∧ t.gpr .rax = BitVec.ofNat 64 17 ∧ Keeps [.rax, .rbx] s t := by
    irun
    refine ⟨rfl, rfl, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, hr.1, hr.2, ite_false]
  refine WP.mono h2 fun s₁ ⟨b1, a1, k1⟩ => ?_
  refine WP.mono (storeReg_ok (hs.of_keeps k1 (by decide)) .rax hd) fun t ⟨m2, g2, _, kr2⟩ =>
    ⟨by rw [g2, b1], by rw [m2, a1, k1.2.1], fun r hr => by rw [g2]; exact k1.1 r hr, rfl, by rw [kr2.rd, k1.2.2.1],
      by rw [kr2.wr, k1.2.2.2]⟩

/-- The start: the staging, the first matrix `2^51 I`, the first low words, `d = 1`, the count `17`: the loop's
invariant with `17` full batches left, `f = m`, `g = x`, `a = 0`, `b` the seed. -/
theorem start_ok (P : InvCfg) {sd md : Nat} {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hD : oCnt P.tbl + 8 ≤ size) (hmo : P.M.mo + 48 ≤ size) (hbs : P.base + 48 ≤ size) (hsd : sd + 48 ≤ size)
    (hmd : md + 8 ≤ size) (amo : P.M.mo + 48 ≤ P.tbl ∨ P.tbl + 448 ≤ P.M.mo)
    (abs : P.base + 48 ≤ P.tbl ∨ P.tbl + 448 ≤ P.base) (asd : sd + 48 ≤ P.tbl ∨ P.tbl + 448 ≤ sd)
    (amd : md + 8 ≤ P.tbl ∨ P.tbl + 448 ≤ md)
    (hcm : wordsVal s.mem base sd 6 < wordsVal s.mem base P.M.mo 6) :
    WP isa (.block (start P sd md)) s fun t =>
      LInv base size P.tbl (wordsVal s.mem base P.M.mo 6) (word s.mem base md).toNat (wordsVal s.mem base P.base 6)
        (wordsVal s.mem base sd 6) t 17 t ∧
      Outside base P.tbl 440 s.mem t.mem ∧ (∀ r, r ∉ chunkRegsR → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have nw := hs.nowrap
  set D := P.tbl with hDdef
  have hD' := hD
  simp only [oCnt] at hD'
  set Vm := wordsVal s.mem base P.M.mo 6
  set Vx := wordsVal s.mem base P.base 6
  set Vc := wordsVal s.mem base sd 6
  have hVm : Vm < 2 ^ 384 := by have := wordsVal_lt s.mem base P.M.mo 6; omega
  have hVx : Vx < 2 ^ 384 := by have := wordsVal_lt s.mem base P.base 6; omega
  have hVc : Vc < 2 ^ 384 := by have := wordsVal_lt s.mem base sd 6; omega
  rw [start]
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (stage_ok P hs hD hmo hbs hsd hmd amo abs asd amd) fun s₁ ⟨S, O1, g1, rd1, wr1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (vk_keep _ rfl (init4_ok s₁)) fun s₂ ⟨⟨r9, r10, r11, r12, k2⟩, v2⟩ => ?_
  have hs₂ := S.scr.of_keeps k2 (by decide)
  have xt : XRep s₂ (w4 Vm Vx 0 Vc) := xrep_of hVm hVx hVc fun j hj k hk => by rw [v2]; exact S.x j hj k hk
  have hcw : ∀ j < 3, ∀ k < 2, cwL s₂.mem base D (8 * k) j = qword256 (s₂.vy (X j)) k := fun j hj k hk => by
    rw [cwL, k2.2.1, v2]; exact S.cw j hj k (by omega)
  have c00 := hcw 0 (by decide) 0 (by decide)
  have c10 := hcw 1 (by decide) 0 (by decide)
  have c01 := hcw 0 (by decide) 1 (by decide)
  have c11 := hcw 1 (by decide) 1 (by decide)
  simp only [Nat.mul_zero, Nat.mul_one] at c00 c10 c01 c11
  rw [WP.block_append_iff]
  refine WP.mono (vk_keep _ (lowWords_vk D) (lowWords_ok hs₂ D (by simp only [oST]; omega)
      (by rw [c00]; exact xt.lt 0 (by decide) 0 (by decide)) (by rw [c10]; exact xt.lt 1 (by decide) 0 (by decide))
      (by rw [c01]; exact xt.lt 0 (by decide) 1 (by decide)) (by rw [c11]; exact xt.lt 1 (by decide) 1 (by decide))))
    fun s₃ ⟨⟨lw, kg3, o3, rd3, wr3⟩, v3⟩ => ?_
  have l0 := l3_of (D := D) xt hcw (k := 0) (by decide)
  have l1 := l3_of (D := D) xt hcw (k := 1) (by decide)
  simp only [w4, Nat.mul_zero, Nat.mul_one] at l0 l1
  have t51 : (2 ^ 51 : BitVec 64).toInt = 2 ^ 51 := by decide
  have t0 : (0 : BitVec 64).toInt = 0 := by decide
  obtain ⟨e14, e15⟩ := lw Vm Vx l0 l1 (by rw [r9, r10, t51, t0]; omega) (by rw [r11, r12, t51, t0]; omega)
  rw [r9, r10, t51, t0] at e14
  rw [r11, r12, t51, t0] at e15
  have hs₃ : Scr s₃ base size := ⟨by rw [kg3 .rdi (by decide)]; exact hs₂.rdi, wr3 ▸ hs₂.wr, nw⟩
  rw [WP.block_append_iff]
  refine WP.mono (negs_ok s₃) fun s₄ ⟨n9, n10, n11, n12, k4, v4⟩ => ?_
  have hs₄ := hs₃.of_keeps k4 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (build_ok s₄ D (matOk_of 1 Vm Vx (N := 0) (by decide))
      (by rw [n9, kg3 .r9 (by decide), r9]; simp only [msteps, MSt.init]; decide)
      (by rw [n10, kg3 .r10 (by decide), r10]; simp only [msteps, MSt.init]; decide)
      (by rw [n11, kg3 .r11 (by decide), r11]; simp only [msteps, MSt.init]; decide)
      (by rw [n12, kg3 .r12 (by decide), r12]; simp only [msteps, MSt.init]; decide)
      (fun k hk => by rw [v4, v3, v2]; exact S.mask k hk)
      (by rw [ea_sc, hs₄.rdi]; exact ld_sc hs₄ (by simp only [oBS]; omega))
      (by
        rw [ea_sc, hs₄.rdi]
        show word s₄.mem base (oBS D) = _
        rw [k4.2.1, o3.word (Or.inr (by simp only [oST, oBS]; omega)) (by simp only [oBS]; omega), k2.2.1]
        exact S.bs))
    fun s₅ ⟨bo5, x5, gp5, m5, rd5, wr5⟩ => ?_
  have g5 : s₅.gpr = s₄.gpr := congrArg GV.GP.gpr gp5
  have hs₅ : Scr s₅ base size := ⟨by rw [g5]; exact hs₄.rdi, wr5 ▸ hs₄.wr, nw⟩
  refine WP.mono (vk_keep _ rfl (tail3_ok hs₅ (d := oCnt D) hD)) fun t ⟨⟨rbx, mt, k6⟩, v6⟩ => ?_
  have g6 : ∀ r, r ≠ .rax → r ≠ .rbx → t.gpr r = s₄.gpr r := fun r h1 h2 => by
    rw [← g5]; exact k6.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h1, h2⟩)
  have hst : Scr t base size := ⟨by rw [g6 _ (by decide) (by decide)]; exact hs₄.rdi, k6.2.2.2 ▸ hs₅.wr, nw⟩
  have O6 : Outside base (oCnt D) 8 s₅.mem t.mem := by rw [mt]; exact writeW_outside _ _ _ (by omega)
  have M35 : Outside base (oST D) 32 s₂.mem s₄.mem := by rw [k4.2.1]; exact o3
  have vx : ∀ j < 8, t.vy (X j) = s₂.vy (X j) := fun j hj => by rw [v6, x5 j hj, v4, v3]
  refine ⟨⟨0, 0, 0, 1, Vm, Vx, 0, Vc, ⟨hst, xt.congr vx fun _ _ => rfl, bo5.congr v6, ?_, ?_, ?_, by omega, by omega,
    ?_, ?_, ?_⟩, rfl, rfl, by rw [mt, word_writeW_self], fun _ _ => rfl, Outside.refl _ _ _ _, rfl, rfl⟩,
    ?_, fun r hr => ?_, ?_, ?_⟩
  · have T2 : TblOk s₂ D Vm (word s.mem base md).toNat := S.tb.congr k2.2.1 (k2.1 .rdi (by decide))
    have T4 : TblOk s₄ D Vm (word s.mem base md).toNat :=
      TblOk.of_outside T2 M35 (by simp only [oMI, oST]; omega) (by unfold oST; omega) hs₂.rdi hs₄.rdi
    have O6' : Outside base (oCnt D) 8 s₄.mem t.mem := by rw [← m5]; exact O6
    exact TblOk.of_outside T4 O6' (by simp only [oMI, oCnt]; omega) (by unfold oCnt; omega) hs₄.rdi hst.rdi
  · rw [mt, word_wr_ne _ _ _ (Or.inl (by simp only [oBS, oCnt]; omega)) (by simp only [oCnt]; omega)
      (by simp only [oBS]; omega), m5, k4.2.1, o3.word (Or.inr (by simp only [oST, oBS]; omega))
      (by simp only [oBS]; omega), k2.2.1]
    exact S.bs
  · refine ⟨⟨1, Or.inl rfl, by simp [divsteps]⟩, ?_, ?_, by omega, by omega, by omega, by omega, fun _ => rfl⟩
    · simp only [pow_zero, one_mul, mul_zero, sub_zero]; exact Int.mul_emod_left _ _
    · simp only [pow_zero, one_mul]; rw [Int.mul_comm, sub_self]; exact Int.zero_emod _
  · rw [rbx]; simp only [pend, msteps, MSt.init]; decide
  · rw [g6 _ (by decide) (by decide), k4.1 .r14 (by decide), e14]
    simp only [pend, msteps, MSt.init]
    rw [show (2 : Int) ^ 51 * Vm + 0 * Vx = Vm * 2 ^ 51 by ring, Int.mul_ediv_cancel _ (by decide),
      Int.emod_emod_of_dvd _ (dvd_refl _)]
  · rw [g6 _ (by decide) (by decide), k4.1 .r15 (by decide), e15]
    simp only [pend, msteps, MSt.init]
    rw [show 0 * (Vm : Int) + 2 ^ 51 * Vx = Vx * 2 ^ 51 by ring, Int.mul_ediv_cancel _ (by decide),
      Int.emod_emod_of_dvd _ (dvd_refl _)]
  · have O3 : Outside base D 440 s₁.mem s₄.mem := by
      rw [← k2.2.1]; exact M35.mono (by simp only [oST]; omega) (by simp only [oST]; omega)
    have O6' : Outside base D 440 s₄.mem t.mem := by
      rw [← m5]; exact O6.mono (by simp only [oCnt]; omega) (by simp only [oCnt]; omega)
    exact O1.trans (O3.trans O6')
  · have hr' : r ∉ [Reg.rax, .rcx, .rdx, .r8] := fun h => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp)
    have n9 : r ∉ [Reg.r9, .r10, .r11, .r12] := fun h => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp)
    have nl : r ∉ [Reg.rax, .rcx, .rdx, .rsi, .r8, .r14, .r15] := fun h => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    rw [g6 r (fun h => hr (by subst h; simp)) (fun h => hr (by subst h; simp)), k4.1 r n9, kg3 r nl, k2.1 r n9,
      g1 r hr']
  · rw [k6.2.2.1, rd5, k4.2.2.1, rd3, k2.2.2.1, rd1]
  · rw [k6.2.2.2, wr5, k4.2.2.2, wr3, k2.2.2.2, wr1]

end VG.Proof.Weierstrass.X86_64.IV
