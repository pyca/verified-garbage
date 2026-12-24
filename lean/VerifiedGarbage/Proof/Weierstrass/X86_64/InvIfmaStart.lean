module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaBatch
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Omega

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

end VG.Proof.Weierstrass.X86_64.IV
