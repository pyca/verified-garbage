module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvNeonEntry
public import VerifiedGarbage.Proof.Mont.AArch64.Rounds
public import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Block
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity

/-! # The NEON inversion's exit, in pieces

`d`'s 30-bit limbs from the core's entries into words (`dWords_ok`), the sign
of `f` (`sign_ok`) into its slot (`fill_ok`, `wordsVal_fill`), `d + 32 m`
(`plus32_ok`), and its reductions by `2^k`, each a Montgomery step of `k`
bits (`redStep_ok`, `redSteps_ok`). -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.Neon

theorem lt_div_pow {S a b : Nat} (hS : S < 2 ^ (a + b)) : S / 2 ^ a < 2 ^ b := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_comm]; exact hS

theorem step_lsl {S D s : Nat} (hS : S < 2 ^ s) (hs : s < 64) :
    S ||| D * 2 ^ s % 2 ^ 64 = (S + D * 2 ^ s) % 2 ^ 64 := by
  have e : D * 2 ^ s % 2 ^ 64 = D % 2 ^ (64 - s) * 2 ^ s := by
    rw [show (2 : Nat) ^ 64 = 2 ^ (64 - s) * 2 ^ s by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_right]
  rw [e, ← Nat.shiftLeft_eq, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hS, Nat.shiftLeft_eq,
    show (2 : Nat) ^ 64 = 2 ^ s * 2 ^ (64 - s) by rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hS, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hS, Nat.zero_add]
  ring

/-- A limb that overlaps word `i`, ORed into what the limbs below give. -/
theorem step_in {S D K i : Nat} (hS : S < 2 ^ (30 * K)) (hD : D < 2 ^ 30) (h1 : 30 * K < 64 * i + 64)
    (h2 : 64 * i < 30 * K + 30) :
    S / 2 ^ (64 * i) % 2 ^ 64 |||
      (if 64 * i ≤ 30 * K then D * 2 ^ (30 * K - 64 * i) % 2 ^ 64 else D / 2 ^ (64 * i - 30 * K)) =
    (S + D * 2 ^ (30 * K)) / 2 ^ (64 * i) % 2 ^ 64 := by
  split
  · rename_i h
    have hlt : S / 2 ^ (64 * i) < 2 ^ (30 * K - 64 * i) := lt_div_pow (by rw [show 64 * i + (30 * K - 64 * i) = 30 * K by omega]; exact hS)
    have e : (S + D * 2 ^ (30 * K)) / 2 ^ (64 * i) = S / 2 ^ (64 * i) + D * 2 ^ (30 * K - 64 * i) := by
      rw [show 2 ^ (30 * K) = 2 ^ (64 * i) * 2 ^ (30 * K - 64 * i) by rw [← Nat.pow_add]; congr 1; omega,
        show D * (2 ^ (64 * i) * 2 ^ (30 * K - 64 * i)) = D * 2 ^ (30 * K - 64 * i) * 2 ^ (64 * i) by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))), step_lsl hlt (by omega), e]
  · rename_i h
    have h0 : S / 2 ^ (64 * i) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h0, Nat.zero_mod, Nat.zero_or,
      show 2 ^ (64 * i) = 2 ^ (30 * K) * 2 ^ (64 * i - 30 * K) by rw [← Nat.pow_add]; congr 1; omega,
      ← Nat.div_div_eq_div_mul, Nat.mul_comm D, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hS,
      Nat.zero_add, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]

/-- A limb outside word `i` leaves it. -/
theorem step_out {S D K i : Nat} (hS : S < 2 ^ (30 * K)) (hD : D < 2 ^ 30)
    (h : ¬ (30 * K < 64 * i + 64 ∧ 64 * i < 30 * K + 30)) :
    S / 2 ^ (64 * i) % 2 ^ 64 = (S + D * 2 ^ (30 * K)) / 2 ^ (64 * i) % 2 ^ 64 := by
  rcases Decidable.not_and_iff_or_not.mp h with h | h
  · rw [show 2 ^ (30 * K) = 2 ^ (64 * i) * (2 ^ 64 * 2 ^ (30 * K - 64 * i - 64)) by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega,
      show D * (2 ^ (64 * i) * (2 ^ 64 * 2 ^ (30 * K - 64 * i - 64))) =
        2 ^ (64 * i) * (2 ^ 64 * (D * 2 ^ (30 * K - 64 * i - 64))) by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
  · have hlt : S + D * 2 ^ (30 * K) < 2 ^ (64 * i) := by
      calc S + D * 2 ^ (30 * K) < 2 ^ (30 * K) + (2 ^ 30 - 1) * 2 ^ (30 * K) := by
            have : D * 2 ^ (30 * K) ≤ (2 ^ 30 - 1) * 2 ^ (30 * K) := Nat.mul_le_mul_right _ (by omega)
            omega
        _ = 2 ^ (30 * K + 30) := by rw [Nat.pow_add]; have : 1 ≤ 2 ^ 30 := by decide
                                    rw [Nat.sub_mul, Nat.one_mul]; ring_nf; omega
        _ ≤ 2 ^ (64 * i) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)]

theorem int_emod_mul {x a b : Int} (ha : 0 < a) (hb : 0 < b) : x % (a * b) = x % a + a * (x / a % b) := by
  have h := (Int.ediv_emod_unique (a := x) (b := a * b) (q := x / a / b) (r := x % a + a * (x / a % b))
    (Int.mul_pos ha hb)).mpr
  refine (h ⟨?_, ?_, ?_⟩).2
  · have e1 := Int.mul_ediv_add_emod x a
    have e2 := Int.mul_ediv_add_emod (x / a) b
    calc x % a + a * (x / a % b) + a * b * (x / a / b) = a * (b * (x / a / b) + x / a % b) + x % a := by ring
      _ = x := by rw [e2, e1]
  · have := Int.emod_nonneg x (Int.ne_of_gt ha); have := Int.emod_nonneg (x / a) (Int.ne_of_gt hb)
    have := Int.mul_nonneg ha.le this; omega
  · have h1 := Int.emod_lt_of_pos x ha
    have h2 : x / a % b ≤ b - 1 := by have := Int.emod_lt_of_pos (x / a) hb; omega
    have h3 : a * (x / a % b) ≤ a * (b - 1) := Int.mul_le_mul_of_nonneg_left h2 ha.le
    have : a * (b - 1) = a * b - a := by ring
    omega

theorem word_toNat (A : Int) : (word A).toNat = (A % 2 ^ 64).toNat := by
  rw [word, BitVec.toNat_ofInt]; rfl

theorem word_shlN {A : Int} {s : Nat} : word A <<< s = word (A * 2 ^ s) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, word, word, BitVec.ofInt_mul]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofInt]
  push_cast
  rw [Int.toNat_emod (by positivity) (by decide), show ((2 : Int) ^ s) = ((2 ^ s : Nat) : Int) by push_cast; rfl,
    Int.toNat_natCast]
  rfl

theorem word_asr {A : Int} {s : Nat} (h1 : -2 ^ 63 ≤ A) (h2 : A < 2 ^ 63) :
    (word A).sshiftRight s = word (A / 2 ^ s) := by
  apply BitVec.eq_of_toInt_eq
  have hp : (0 : Int) < 2 ^ s := by positivity
  have h1s : (1 : Int) ≤ 2 ^ s := by have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; exact_mod_cast this
  rw [BitVec.toInt_sshiftRight, word_toInt h1 h2, Int.shiftRight_eq_div_pow]
  push_cast
  refine (word_toInt ?_ ?_).symm
  · rw [Int.le_ediv_iff_mul_le hp]
    have : (-2 ^ 63 : Int) * 2 ^ s ≤ -2 ^ 63 * 1 := Int.mul_le_mul_of_nonpos_left (by decide) h1s
    omega
  · rw [Int.ediv_lt_iff_lt_mul hp]
    have : (2 ^ 63 : Int) * 1 ≤ 2 ^ 63 * 2 ^ s := Int.mul_le_mul_of_nonneg_left h1s (by decide)
    omega

theorem toNat_emod64 (X : Nat) : ((X : Int) % 2 ^ 64).toNat = X % 2 ^ 64 := by omega

/-- `(S + T 2^p) / 2^q` for `q ≤ p`. -/
theorem top_div {S : Nat} {T : Int} {p q : Nat} (h : q ≤ p) :
    ((S : Int) + T * 2 ^ p) / 2 ^ q = ((S / 2 ^ q : Nat) : Int) + T * 2 ^ (p - q) := by
  rw [show (2 : Int) ^ p = 2 ^ (p - q) * 2 ^ q by rw [← Int.pow_add]; congr 1; omega, ← Int.mul_assoc,
    Int.add_mul_ediv_right _ _ (by positivity)]
  push_cast; rfl

/-- The top limb is in no word below word `i`. -/
theorem top_a {S : Nat} {T : Int} {p i : Nat} (h : 64 * i + 64 ≤ p) :
    BitVec.ofNat 64 (S / 2 ^ (64 * i) % 2 ^ 64) = word (((S : Int) + T * 2 ^ p) / 2 ^ (64 * i)) := by
  rw [top_div (by omega), show (2 : Int) ^ (p - 64 * i) = 2 ^ 64 * 2 ^ (p - 64 * i - 64) by
    rw [← Int.pow_add]; congr 1; omega]
  apply BitVec.eq_of_toNat_eq
  rw [word_toNat, BitVec.toNat_ofNat, Nat.mod_mod,
    show T * (2 ^ 64 * 2 ^ (p - 64 * i - 64)) = 2 ^ 64 * (T * 2 ^ (p - 64 * i - 64)) by ring,
    Int.add_mul_emod_self_left, toNat_emod64]

/-- The top limb overlaps word `i`. -/
theorem top_b {S : Nat} {T : Int} {p i : Nat} (hS : S < 2 ^ p) (h : 64 * i ≤ p) (h' : p < 64 * i + 64) :
    BitVec.ofNat 64 (S / 2 ^ (64 * i) % 2 ^ 64) ||| word T <<< (p - 64 * i) =
      word (((S : Int) + T * 2 ^ p) / 2 ^ (64 * i)) := by
  rw [top_div h, word_shlN]
  generalize hs : p - 64 * i = s
  have hs64 : s < 64 := by omega
  have ha : S / 2 ^ (64 * i) < 2 ^ s := lt_div_pow (by rw [show 64 * i + s = p by omega]; exact hS)
  generalize S / 2 ^ (64 * i) = a at ha ⊢
  have hsp : (0 : Int) < 2 ^ s := by positivity
  have hrp : (0 : Int) < 2 ^ (64 - s) := by positivity
  have e64 : (2 : Int) ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← Int.pow_add]; congr 1; omega
  have eT : (T * 2 ^ s) % 2 ^ 64 = T % 2 ^ (64 - s) * 2 ^ s := by
    rw [e64, Int.mul_comm T, Int.mul_emod_mul_of_pos _ _ hsp, Int.mul_comm]
  have hT0 := Int.emod_nonneg T (Int.ne_of_gt hrp)
  have eS : ((a : Int) + T * 2 ^ s) % 2 ^ 64 = a + T % 2 ^ (64 - s) * 2 ^ s := by
    rw [e64, int_emod_mul hsp hrp, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ (Int.ne_of_gt hsp),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ha),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ha), Int.zero_add]
    ring
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_mod, word_toNat, word_toNat, eT, eS,
    Nat.mod_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hs64.le)),
    Int.toNat_mul hT0 hsp.le, show ((2 : Int) ^ s).toNat = 2 ^ s by rw [show ((2 : Int) ^ s) = ((2 ^ s : Nat) : Int) by
      push_cast; rfl, Int.toNat_natCast], ← Nat.shiftLeft_eq, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha]
  obtain ⟨c, hc⟩ : ∃ c : Nat, T % 2 ^ (64 - s) = c := ⟨_, (Int.toNat_of_nonneg hT0).symm⟩
  rw [hc, Int.toNat_natCast, Nat.shiftLeft_eq, show ((2 : Int) ^ s) = ((2 ^ s : Nat) : Int) by push_cast; rfl,
    ← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast, Nat.add_comm]

theorem div_big {T : Int} {k : Nat} (h1 : -2 ^ 31 ≤ T) (h2 : T < 2 ^ 31) (hk : 31 ≤ k) :
    T / 2 ^ k = if T < 0 then -1 else 0 := by
  have hp : (2 : Int) ^ 31 ≤ 2 ^ k := pow_le_pow_right₀ (by decide) hk
  have hp0 : (0 : Int) < 2 ^ k := by positivity
  split
  · exact ((Int.ediv_emod_unique (a := T) (r := T + 2 ^ k) (q := -1) hp0).mpr ⟨by ring, by omega, by omega⟩).1
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- Word `i` lies above the low limbs. -/
theorem top_c {S : Nat} {T : Int} {p i : Nat} (hS : S < 2 ^ p) (h : p < 64 * i)
    (h1 : -2 ^ 31 ≤ T) (h2 : T < 2 ^ 31) :
    BitVec.ofNat 64 (S / 2 ^ (64 * i) % 2 ^ 64) ||| (word T).sshiftRight (min 63 (64 * i - p)) =
      word (((S : Int) + T * 2 ^ p) / 2 ^ (64 * i)) := by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by decide) h.le)), Nat.zero_mod,
    BitVec.zero_or, word_asr (by omega) (by omega),
    show (2 : Int) ^ (64 * i) = 2 ^ p * 2 ^ (64 * i - p) by rw [← Int.pow_add]; congr 1; omega,
    ← Int.ediv_ediv_of_nonneg (by positivity), Int.add_mul_ediv_right _ _ (by positivity),
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hS), Int.zero_add]
  congr 1
  rcases Nat.lt_or_ge (64 * i - p) 64 with hl | hl
  · rw [Nat.min_eq_right (by omega)]
  · rw [Nat.min_eq_left (by omega), div_big h1 h2 (by omega), div_big h1 h2 (by omega)]

open VG VG.AArch64 VG.Impl.Weierstrass.AArch64.Neon VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Impl.Mont.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps)

/-- The `d` lane of a slot, from its high word. -/
theorem hi_slot {m : Mem} {base : Addr} {d : Nat} {F G D E : Int}
    (h : m.read (off base d) 16 = ofLimb F G D E ^^^ V128) :
    (VG.Proof.Mont.word m base (d + 8) ^^^ 0x5555555555555555#64).setWidth 32 = BitVec.ofInt 32 D := by
  have e : vdword (m.read (off base d) 16) 1 = VG.Proof.Mont.word m base (d + 8) := by
    rw [vdword_read16 _ _ (by decide)]
    simp only [VG.Proof.Mont.word, off, VG.Offset.add_add]
  rw [← e, h, show V128 = 0x5555555555555555#64 ++ 0x5555555555555555#64 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vdword, ofLimb, ofVWords, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  simp only [show i < 64 by omega, show ¬ (64 * 1 + i < 32) by omega,
    show ¬ (64 * 1 + i - 32 < 32) by omega, show ¬ (64 * 1 + i < 64) by omega, decide_true, Bool.true_and, ↓reduceIte,
    show 64 * 1 + i - 32 - 32 = i by omega, show 64 * 1 + i - 64 = i by omega]
  simp only [hi, ↓reduceIte]
  cases (0x5555555555555555#64).getLsbD i <;> cases (BitVec.ofInt 32 D).getLsbD i <;> rfl

theorem dLimb_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg) (k : Nat) (ho : loOf P + 16 * (k + 1) + 16 ≤ size)
    (ho8 : loOf P % 8 = 0) :
    WP isa (.block (dLimb P k)) s fun s' =>
      s'.gpr .x2 = ((VG.Proof.Mont.word s.mem base (loOf P + 16 * (k + 1) + 8) ^^^ 0x5555555555555555#64).setWidth 32).setWidth 64 ∧
      Keeps [.x2] s s' := by
  apply WP.of_runBlock
  simp only [dLimb, runBlock_cons, exec_ld hs (by omega) (by omega), runStep_some]
  simp only [veilX, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, veil_valid, veil_mask,
    ↓reduceIte, RegUpd.gpr_write_self, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, fun q hq => ?_, rfl, rfl, rfl, rfl⟩
  have : q ≠ .x2 := by rintro rfl; simp at hq
  simp only [RegUpd.gpr_write, this, ↓reduceIte]

theorem lane_digit {D : Int} (h0 : 0 ≤ D) (h1 : D < 2 ^ 30) :
    (BitVec.ofInt 32 D).setWidth 64 = BitVec.ofNat 64 D.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

theorem lane_top {T : Int} (h0 : -2 ^ 31 ≤ T) (h1 : T < 2 ^ 31) :
    ((BitVec.ofInt 32 T).setWidth 64 <<< 32).sshiftRight 32 = word T := by
  have e : (BitVec.ofInt 32 T).setWidth 64 <<< 32 = word (T * 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofInt, word_toNat, Nat.shiftLeft_eq,
      show (2 : Int) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Int.mul_comm T, Int.mul_emod_mul_of_pos _ _ (by decide)]
    have := Int.emod_nonneg T (show (2 : Int) ^ 32 ≠ 0 by decide)
    have := Int.emod_lt_of_pos T (show (0 : Int) < 2 ^ 32 by decide)
    omega
  rw [e, word_asr (by omega) (by omega), Int.mul_ediv_cancel _ (by decide)]

theorem filter_flatMap {β : Type} (c : Nat → Bool) (f : Nat → List β) : ∀ N,
    ((List.range N).filter c).flatMap f = (List.range N).flatMap (fun k => if c k then f k else [])
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.filter_append, List.flatMap_append, List.flatMap_append, filter_flatMap c f N]
    congr 1
    simp only [List.filter_cons, List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split <;> simp [*]

/-- A low limb into word `i`: shifted, ORed into `r`. -/
theorem piece_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg) (k i : Nat) {r : Reg} (hr : r ≠ .x2) {R : Nat} {D : Int}
    (hR : s.gpr r = BitVec.ofNat 64 R) (hD : (VG.Proof.Mont.word s.mem base (loOf P + 16 * (k + 1) + 8) ^^^
      0x5555555555555555#64).setWidth 32 = BitVec.ofInt 32 D) (h0 : 0 ≤ D) (h1 : D < 2 ^ 30)
    (ho : loOf P + 16 * (k + 1) + 16 ≤ size) (ho8 : loOf P % 8 = 0) (hR64 : R < 2 ^ 64)
    (hlo : 30 * k < 64 * i + 64) (hhi : 64 * i < 30 * k + 30) :
    WP isa (.block (dLimb P k ++ (if 64 * i ≤ 30 * k then [.lsl .x .x2 .x2 (30 * k - 64 * i)]
        else [.lsr .x .x2 .x2 (64 * i - 30 * k)]) ++ ([.logic .orr .x r r .x2] : List Instr))) s fun s' =>
      s'.gpr r = BitVec.ofNat 64 (R ||| (if 64 * i ≤ 30 * k then D.toNat * 2 ^ (30 * k - 64 * i) % 2 ^ 64
        else D.toNat / 2 ^ (64 * i - 30 * k))) ∧ Keeps [.x2, r] s s' := by
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (dLimb_ok hs P k ho ho8) fun u ⟨v, ku⟩ => ?_
  rw [hD, lane_digit h0 h1] at v
  have hRu : u.gpr r = BitVec.ofNat 64 R := by rw [ku.gpr _ (by simp only [List.mem_singleton]; exact hr), hR]
  apply WP.of_runBlock
  split
  · rename_i hle
    simp only [List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
      Size.bits, show 30 * k - 64 * i < 64 by omega, ↓reduceIte, v, BitVec.setWidth_eq, RegUpd.gpr_write_self,
      RegUpd.gpr_write_of_ne (s := u) .x _ hr, hRu, Option.some.injEq, exists_eq_left']
    refine ⟨?_, fun q hq => ?_, ku.mem, ku.rd, ku.wr, ku.sp⟩
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hR64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : D.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (Nat.or_lt_two_pow hR64 (Nat.mod_lt _ (by decide)))]
    · have h2 : q ≠ .x2 := by rintro rfl; simp at hq
      have hq' : q ≠ r := by rintro rfl; simp at hq
      simp only [RegUpd.gpr_write, hq', h2, ↓reduceIte]
      exact ku.gpr q (by simp [h2])
  · rename_i hle
    simp only [List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
      Size.bits, show 64 * i - 30 * k < 64 by omega, ↓reduceIte, v, BitVec.setWidth_eq, RegUpd.gpr_write_self,
      RegUpd.gpr_write_of_ne (s := u) .x _ hr, hRu, Option.some.injEq, exists_eq_left']
    refine ⟨?_, fun q hq => ?_, ku.mem, ku.rd, ku.wr, ku.sp⟩
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hR64, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : D.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (Nat.or_lt_two_pow hR64 (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)))]
    · have h2 : q ≠ .x2 := by rintro rfl; simp at hq
      have hq' : q ≠ r := by rintro rfl; simp at hq
      simp only [RegUpd.gpr_write, hq', h2, ↓reduceIte]
      exact ku.gpr q (by simp [h2])

/-- The low limbs into word `i` of `d`. -/
theorem lows_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg) (i : Nat) {r : Reg} (hr : r ≠ .x2) (hr0 : r ≠ .x0) {D : Nat → Int}
    (hD : ∀ k < limbsOf P, (VG.Proof.Mont.word s.mem base (loOf P + 16 * (k + 1) + 8) ^^^
      0x5555555555555555#64).setWidth 32 = BitVec.ofInt 32 (D k))
    (hdig : ∀ k, k + 1 < limbsOf P → 0 ≤ D k ∧ D k < 2 ^ 30)
    (ho : loOf P + 16 * limbsOf P + 16 ≤ size) (ho8 : loOf P % 8 = 0) (h0 : s.gpr r = 0) :
    WP isa (.block (((List.range (limbsOf P - 1)).filter fun k => 30 * k < 64 * i + 64 ∧ 64 * i < 30 * k + 30).flatMap
      fun k => dLimb P k ++ (if 64 * i ≤ 30 * k then [.lsl .x .x2 .x2 (30 * k - 64 * i)]
        else [.lsr .x .x2 .x2 (64 * i - 30 * k)]) ++ ([.logic .orr .x r r .x2] : List Instr))) s fun s' =>
      s'.gpr r = BitVec.ofNat 64 ((lsum D (limbsOf P - 1)).toNat / 2 ^ (64 * i) % 2 ^ 64) ∧ Keeps [.x2, r] s s' := by
  have hL : limbsOf P = 12 := rfl
  rw [filter_flatMap]
  refine wp_range_flatMap (M := isa) (N := limbsOf P - 1)
    (fun K u => u.gpr r = BitVec.ofNat 64 ((lsum D K).toNat / 2 ^ (64 * i) % 2 ^ 64) ∧ Keeps [.x2, r] s u)
    (fun K u hK ⟨hu, ku⟩ => ?_) _ (le_refl _) s ⟨by rw [h0]; simp [lsum], ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  have hsu : Scr u base size := ⟨(ku.gpr _ (by simp [Ne.symm hr0])).trans hs.x0, ku.wr ▸ hs.wr, hs.nowrap, hs.enc⟩
  have hS := lsum_range (f := D) (n := K) fun t ht => hdig t (by omega)
  have hDK := hdig K (by omega)
  have eS : (lsum D (K + 1)).toNat = (lsum D K).toNat + (D K).toNat * 2 ^ (30 * K) := by
    have hp : (0 : Int) ≤ 2 ^ (30 * K) := by positivity
    rw [lsum, Int.toNat_add hS.1 (Int.mul_nonneg hDK.1 hp), Int.toNat_mul hDK.1 hp,
      show ((2 : Int) ^ (30 * K)) = ((2 ^ (30 * K) : Nat) : Int) by push_cast; rfl, Int.toNat_natCast]
  have hSlt : (lsum D K).toNat < 2 ^ (30 * K) := by
    have := hS.2; have : ((2 ^ (30 * K) : Nat) : Int) = 2 ^ (30 * K) := by push_cast; rfl
    omega
  split
  · rename_i hc
    simp only [decide_eq_true_eq] at hc
    refine WP.mono (piece_ok hsu P K i hr hu (by rw [ku.mem]; exact hD K (by omega)) hDK.1 hDK.2 (by omega) ho8
      (Nat.mod_lt _ (by decide)) hc.1 hc.2) fun u' ⟨v, k'⟩ => ⟨?_, ku.trans k'⟩
    rw [v, step_in hSlt (by omega) hc.1 hc.2, eS]
  · rename_i hc
    simp only [decide_eq_true_eq] at hc
    refine WP.block_nil ⟨?_, ku⟩
    rw [hu, eS, ← step_out hSlt (by omega) hc]

/-- The top limb, sign-extended, shifted and ORed into word `i`. -/
theorem topW_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg) (i : Nat) {r : Reg} (hr : r ≠ .x2) {S : Nat} {T : Int}
    (hR : s.gpr r = BitVec.ofNat 64 (S / 2 ^ (64 * i) % 2 ^ 64)) (hS : S < 2 ^ (30 * (limbsOf P - 1)))
    (hD : (VG.Proof.Mont.word s.mem base (loOf P + 16 * (limbsOf P - 1 + 1) + 8) ^^^
      0x5555555555555555#64).setWidth 32 = BitVec.ofInt 32 T) (h0 : -2 ^ 31 ≤ T) (h1 : T < 2 ^ 31)
    (ho : loOf P + 16 * limbsOf P + 16 ≤ size) (ho8 : loOf P % 8 = 0)
    (hlo : ¬ 64 * i + 64 ≤ 30 * (limbsOf P - 1)) :
    WP isa (.block (dLimb P (limbsOf P - 1) ++ ([.lsl .x .x2 .x2 32, .asr .x .x2 .x2 32] : List Instr) ++
      (if 64 * i ≤ 30 * (limbsOf P - 1) then [.lsl .x .x2 .x2 (30 * (limbsOf P - 1) - 64 * i)]
        else [.asr .x .x2 .x2 (min 63 (64 * i - 30 * (limbsOf P - 1)))]) ++ ([.logic .orr .x r r .x2] : List Instr))) s fun s' =>
      s'.gpr r = word (((S : Int) + T * 2 ^ (30 * (limbsOf P - 1))) / 2 ^ (64 * i)) ∧ Keeps [.x2, r] s s' := by
  have hL : limbsOf P = 12 := rfl
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (dLimb_ok hs P _ (by omega) ho8) fun u ⟨v, ku⟩ => ?_
  rw [hD] at v
  have hRu := (ku.gpr _ (by simp only [List.mem_singleton]; exact hr)).trans hR
  apply WP.of_runBlock
  split
  · rename_i hle
    simp only [List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
      Size.bits, show 30 * (limbsOf P - 1) - 64 * i < 64 by omega, show (32 : Nat) < 64 by decide, ↓reduceIte, v,
      BitVec.setWidth_eq, RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne (s := _) .x _ hr, hRu, Option.some.injEq,
      exists_eq_left', lane_top h0 h1]
    refine ⟨top_b hS hle (by omega), fun q hq => ?_, ku.mem, ku.rd, ku.wr, ku.sp⟩
    have h2 : q ≠ .x2 := by rintro rfl; simp at hq
    have hq' : q ≠ r := by rintro rfl; simp at hq
    simp only [RegUpd.gpr_write, hq', h2, ↓reduceIte]
    exact ku.gpr q (by simp [h2])
  · rename_i hle
    simp only [List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
      Size.bits, show min 63 (64 * i - 30 * (limbsOf P - 1)) < 64 by omega, show (32 : Nat) < 64 by decide,
      ↓reduceIte, v, BitVec.setWidth_eq, RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne (s := _) .x _ hr, hRu,
      Option.some.injEq, exists_eq_left', lane_top h0 h1]
    refine ⟨top_c hS (by omega) h0 h1, fun q hq => ?_, ku.mem, ku.rd, ku.wr, ku.sp⟩
    have h2 : q ≠ .x2 := by rintro rfl; simp at hq
    have hq' : q ≠ r := by rintro rfl; simp at hq
    simp only [RegUpd.gpr_write, hq', h2, ↓reduceIte]
    exact ku.gpr q (by simp [h2])

/-- Word `i` of `d` (its limbs `D`, the top one signed) into `r`. -/
theorem dWord_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg) (i : Nat) {r : Reg} (hr : r ≠ .x2) (hr0 : r ≠ .x0) {D : Nat → Int}
    (hD : ∀ k < limbsOf P, (VG.Proof.Mont.word s.mem base (loOf P + 16 * (k + 1) + 8) ^^^
      0x5555555555555555#64).setWidth 32 = BitVec.ofInt 32 (D k))
    (hdig : Limbs (limbsOf P) D) (ho : loOf P + 16 * limbsOf P + 16 ≤ size) (ho8 : loOf P % 8 = 0) :
    WP isa (.block (dWord P r i)) s fun s' =>
      s'.gpr r = word (lsum D (limbsOf P) / 2 ^ (64 * i)) ∧ Keeps [.x2, r] s s' := by
  have hL : limbsOf P = 12 := rfl
  obtain ⟨hdig, ht0, ht1⟩ := hdig
  have hS := lsum_range (f := D) (n := limbsOf P - 1) fun t ht => hdig t (by omega)
  have eL : lsum D (limbsOf P) = ((lsum D (limbsOf P - 1)).toNat : Int) + D (limbsOf P - 1) * 2 ^ (30 * (limbsOf P - 1)) := by
    rw [Int.toNat_of_nonneg hS.1, show limbsOf P = limbsOf P - 1 + 1 by omega, lsum]; rfl
  have hSlt : (lsum D (limbsOf P - 1)).toNat < 2 ^ (30 * (limbsOf P - 1)) := by
    have := hS.2; have : ((2 ^ (30 * (limbsOf P - 1)) : Nat) : Int) = 2 ^ (30 * (limbsOf P - 1)) := by push_cast; rfl
    omega
  dsimp only [dWord]
  rw [List.append_assoc, WP.block_append_iff]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left']
  have hs1 := scr_write hs hr0 0
  rw [WP.block_append_iff]
  refine WP.mono (lows_ok hs1 P i hr hr0 (fun k hk => by rw [RegUpd.mem_write]; exact hD k hk) hdig ho ho8
    (by rw [RegUpd.gpr_write_self]; rfl)) fun u ⟨v, ku⟩ => ?_
  have hsu := scr_keeps hs1 ku (by simp [Ne.symm hr0])
  have keep0 : Keeps [.x2, r] s (s.write .x r 0) := ⟨fun q hq => by
    rw [RegUpd.gpr_write_of_ne (s := _) .x _ (by rintro rfl; simp at hq)], rfl, rfl, rfl, rfl⟩
  split
  · rename_i hle
    refine WP.block_nil ⟨?_, keep0.trans ku⟩
    rw [v, eL, top_a hle]
  · rename_i hle
    refine WP.mono (topW_ok hsu P i hr v hSlt (by rw [ku.mem, RegUpd.mem_write]; exact hD _ (by omega)) ht0 ht1 ho ho8
      hle) fun u' ⟨v', k'⟩ => ⟨?_, (keep0.trans ku).trans k'⟩
    rw [v', eL]

theorem regsVal_words (s : State) : ∀ (rs : List Reg) (d : Int),
    (∀ i < rs.length, s.gpr (rs.getD i .x8) = word (d / 2 ^ (64 * i))) →
    (regsVal s rs : Int) = d % 2 ^ (64 * rs.length)
  | [], d, _ => by simp [regsVal]
  | r :: rs, d, h => by
    have h0 : s.gpr r = word d := by
      have := h 0 (by simp)
      rwa [List.getD_cons_zero, Nat.mul_zero, Int.pow_zero, Int.ediv_one] at this
    have hp : (0 : Int) < 2 ^ 64 := by decide
    have ih := regsVal_words s rs (d / 2 ^ 64) fun i hi => by
      have := h (i + 1) (by simp only [List.length_cons]; omega)
      rw [List.getD_cons_succ] at this
      rw [this, Int.ediv_ediv_of_nonneg hp.le, ← Int.pow_add, show 64 + 64 * i = 64 * (i + 1) by omega]
    have e : 64 * (r :: rs).length = 64 + 64 * rs.length := by simp only [List.length_cons]; omega
    rw [e, Int.pow_add, int_emod_mul hp (by positivity), ← ih, regsVal, h0, word_toNat]
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

/-- The words of `d` modulo `2^(64 (n + 1))` into `acc n`'s first `n + 1` registers. -/
theorem dWords_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg) {D : Nat → Int}
    (hreg : ∀ i ≤ P.M.n, (VG.Impl.Mont.AArch64.acc P.M.n).getD i .x8 ≠ .x2 ∧ (VG.Impl.Mont.AArch64.acc P.M.n).getD i .x8 ≠ .x0)
    (hdist : ∀ i j, i ≤ P.M.n → j ≤ P.M.n → i ≠ j → (VG.Impl.Mont.AArch64.acc P.M.n).getD i .x8 ≠ (VG.Impl.Mont.AArch64.acc P.M.n).getD j .x8)
    (hD : ∀ k < limbsOf P, (VG.Proof.Mont.word s.mem base (loOf P + 16 * (k + 1) + 8) ^^^
      0x5555555555555555#64).setWidth 32 = BitVec.ofInt 32 (D k))
    (hdig : Limbs (limbsOf P) D) (ho : loOf P + 16 * limbsOf P + 16 ≤ size) (ho8 : loOf P % 8 = 0) :
    WP isa (.block ((List.range (P.M.n + 1)).flatMap fun i => dWord P ((VG.Impl.Mont.AArch64.acc P.M.n).getD i .x8) i)) s fun u =>
      (∀ i ≤ P.M.n, u.gpr ((VG.Impl.Mont.AArch64.acc P.M.n).getD i .x8) = word (lsum D (limbsOf P) / 2 ^ (64 * i))) ∧
      Keeps (.x2 :: (List.range (P.M.n + 1)).map fun i => (VG.Impl.Mont.AArch64.acc P.M.n).getD i .x8) s u := by
  refine WP.mono (wp_range_flatMap (M := isa) (N := P.M.n + 1)
    (fun j u => (∀ i < j, u.gpr ((VG.Impl.Mont.AArch64.acc P.M.n).getD i .x8) = word (lsum D (limbsOf P) / 2 ^ (64 * i))) ∧
      Keeps (.x2 :: (List.range (P.M.n + 1)).map fun i => (VG.Impl.Mont.AArch64.acc P.M.n).getD i .x8) s u)
    (fun j u hj ⟨hu, ku⟩ => ?_) _ (le_refl _) s ⟨fun _ h => absurd h (Nat.not_lt_zero _),
      ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩) fun u ⟨hu, ku⟩ => ⟨fun i hi => hu i (by omega), ku⟩
  have hsu := scr_keeps hs ku (by
    simp only [List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists, not_and]
    exact ⟨by decide, fun i hi e => (hreg i (by omega)).2 e⟩)
  refine WP.mono (dWord_ok hsu P j (hreg j (by omega)).1 (hreg j (by omega)).2 (by rw [ku.mem]; exact hD) hdig ho ho8)
    fun u' ⟨v, k'⟩ => ⟨fun i hi => ?_, ⟨fun q hq => ?_, k'.mem.trans ku.mem, k'.rd.trans ku.rd,
      k'.wr.trans ku.wr, k'.sp.trans ku.sp⟩⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [k'.gpr _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(hreg i (by omega)).1, hdist i j (by omega) (by omega) (by omega)⟩), hu i hi]
    · exact v
  · simp only [List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists, not_and] at hq
    rw [k'.gpr q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hq.1, fun e => hq.2 j (by omega) e.symm⟩), ku.gpr q (by
      simp only [List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists, not_and]; exact hq)]

/-- The right shift by `k` of the words in `rs`, low to high. -/
def shrCode (k : Nat) : List Reg → List Instr
  | [] => []
  | [r] => [.lsr .x r r k]
  | r :: r' :: rest => .extr .x r r' r k :: shrCode k (r' :: rest)

theorem shr_arith {r r' X k : Nat} (hr : r < 2 ^ 64) (hk : 0 < k) (hk' : k < 64) :
    (r + 2 ^ 64 * r') / 2 ^ k % 2 ^ 64 + 2 ^ 64 * ((r' + 2 ^ 64 * X) / 2 ^ k) =
      (r + 2 ^ 64 * (r' + 2 ^ 64 * X)) / 2 ^ k := by
  have e64 : (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add]; congr 1; omega
  have hk0 : 0 < 2 ^ k := Nat.two_pow_pos _
  have hq : r / 2 ^ k < 2 ^ (64 - k) := lt_div_pow (by rw [show k + (64 - k) = 64 by omega]; exact hr)
  have d1 : ∀ y, (r + 2 ^ 64 * y) / 2 ^ k = r / 2 ^ k + 2 ^ (64 - k) * y := fun y => by
    rw [e64, show 2 ^ k * 2 ^ (64 - k) * y = 2 ^ (64 - k) * y * 2 ^ k by ring, Nat.add_mul_div_right _ _ hk0]
  have d2 : (r' + 2 ^ 64 * X) / 2 ^ k = r' / 2 ^ k + 2 ^ (64 - k) * X := by
    rw [e64, show 2 ^ k * 2 ^ (64 - k) * X = 2 ^ (64 - k) * X * 2 ^ k by ring, Nat.add_mul_div_right _ _ hk0]
  rw [d1, d1, d2]
  have m1 : (r / 2 ^ k + 2 ^ (64 - k) * r') % 2 ^ 64 = r / 2 ^ k + 2 ^ (64 - k) * (r' % 2 ^ k) := by
    rw [show (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k by rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hq, Nat.zero_add]
  rw [m1]
  have e3 := Nat.mod_add_div r' (2 ^ k)
  generalize r' % 2 ^ k = a at e3 ⊢
  generalize r' / 2 ^ k = b at e3 ⊢
  subst e3
  rw [e64]; ring

theorem shr_ok (k : Nat) (hk : 0 < k) (hk' : k < 64) : ∀ (rs : List Reg) (s : State), rs.Nodup →
    WP isa (.block (shrCode k rs)) s fun s' => regsVal s' rs = regsVal s rs / 2 ^ k ∧ Keeps rs s s'
  | [], s, _ => WP.block_nil ⟨by simp [regsVal], ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  | [r], s, _ => by
    apply WP.of_runBlock
    simp only [shrCode, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, hk', ↓reduceIte,
      BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    refine ⟨?_, fun q hq => ?_, rfl, rfl, rfl, rfl⟩
    · simp only [regsVal, Nat.mul_zero, Nat.add_zero, RegUpd.gpr_write_self, BitVec.setWidth_eq,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    · rw [RegUpd.gpr_write_of_ne (s := _) .x _ (by rintro rfl; simp at hq)]
  | r :: r' :: rest, s, hnd => by
    have hr : r ∉ r' :: rest := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    rw [shrCode, show (Instr.extr .x r r' r k :: shrCode k (r' :: rest)) =
      [Instr.extr .x r r' r k] ++ shrCode k (r' :: rest) from rfl, WP.block_append_iff]
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, hk', ↓reduceIte,
      BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    refine WP.mono (shr_ok k hk hk' (r' :: rest) _ hnd') fun u ⟨v, ku⟩ => ⟨?_, ?_⟩
    · have hrest : regsVal (s.write .x r ((s.gpr r' ++ s.gpr r).extractLsb' k Size.x.bits)) (r' :: rest) =
          regsVal s (r' :: rest) := regsVal_congr fun q hq => RegUpd.gpr_write_of_ne (s := _) .x _
            (by rintro rfl; exact hr hq)
      have hru : u.gpr r = (s.gpr r' ++ s.gpr r).extractLsb' k Size.x.bits := by
        rw [ku.gpr r hr, RegUpd.gpr_write_self, BitVec.setWidth_eq]
      rw [hrest] at v
      simp only [regsVal] at v ⊢
      rw [v, hru, extr_val]
      obtain ⟨X, hX⟩ : ∃ X, regsVal s rest = X := ⟨_, rfl⟩
      rw [hX]
      exact shr_arith (s.gpr r).isLt hk hk'
    · refine ⟨fun q hq => ?_, ku.mem, ku.rd, ku.wr, ku.sp⟩
      rw [ku.gpr q (fun h => hq (List.mem_cons_of_mem _ h)),
        RegUpd.gpr_write_of_ne (s := _) .x _ (by rintro rfl; exact hq (List.mem_cons_self ..))]

theorem rowOkX16 {size n mo : Nat} {ts : List Reg} (hnd : ts.Nodup)
    (hregs : ∀ t ∈ ts, t ≠ .x0 ∧ t ≠ .x2 ∧ t ≠ .x3 ∧ t ≠ .x7 ∧ t ≠ .x16) (hmo : mo + 8 * n ≤ size)
    (hmo8 : mo % 8 = 0) : RowOk size .x16 ts (mWords mo 0 n) where
  nodup := hnd
  regs t ht := hregs t ht
  ok w hw := by
    obtain ⟨j, -, hj, rfl⟩ := mem_mWords hw
    exact ⟨by omega, by omega⟩
  reads w hw r hr := by
    obtain ⟨j, -, hj, rfl⟩ := mem_mWords hw
    simp [RWord.reads, Src.reads] at hr
  x2 := by decide
  x3 := by decide

theorem shr_eq (k : Nat) : ∀ (n : Nat) (ts : List Reg), ts.length = n + 1 →
    (List.range n).map (fun i => Instr.extr .x (ts.getD i .x8) (ts.getD (i + 1) .x8) (ts.getD i .x8) k) ++
      ([.lsr .x (ts.getD n .x8) (ts.getD n .x8) k] : List Instr) = shrCode k ts
  | 0, [r], _ => rfl
  | n + 1, r :: r' :: rest, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append, shrCode]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    exact shr_eq k n (r' :: rest) (by simp at h ⊢; omega)
  | 0, [], h | 0, _ :: _ :: _, h | _ + 1, [], h | _ + 1, [_], h => by simp at h

/-- The low `k` bits of `j m` cancel `V`'s, when `j = V (-m⁻¹) mod 2^k`. -/
theorem red_dvd {V w0 minv m k : Nat} (hk : k ≤ 64) (hw : V % 2 ^ 64 = w0) (hm : (m * minv + 1) % 2 ^ 64 = 0) :
    2 ^ k ∣ V + minv * w0 % 2 ^ 64 % 2 ^ k * m := by
  have h64 : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  have hV : V ≡ w0 [MOD 2 ^ 64] := by rw [← hw]; exact (Nat.mod_modEq _ _).symm
  have hj : minv * w0 % 2 ^ 64 % 2 ^ k ≡ minv * w0 [MOD 2 ^ k] := by
    rw [Nat.mod_mod_of_dvd _ h64]; exact Nat.mod_modEq _ _
  have hz : w0 + minv * w0 * m ≡ 0 [MOD 2 ^ 64] := by
    unfold Nat.ModEq
    rw [show w0 + minv * w0 * m = w0 * (m * minv + 1) by ring, Nat.mul_mod, hm, Nat.mul_zero, Nat.zero_mod]
  exact (Nat.modEq_zero_iff_dvd).mp (((hV.of_dvd h64).add (hj.mul_right m)).trans (hz.of_dvd h64))

/-- One reduction step: `ts = (ts + j m) / 2^k`, `j = ts₀ (-m⁻¹) mod 2^k`. -/
theorem redStep_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg) (md k : Nat) {m : Nat}
    (hk : 0 < k) (hk' : k < 64) (hmd : md + 8 ≤ size) (hmd8 : md % 8 = 0)
    (hmo : P.M.mo + 8 * P.M.n ≤ size) (hmo8 : P.M.mo % 8 = 0)
    (hm : wordsVal s.mem base P.M.mo P.M.n = m)
    (hinv : (m * (VG.Proof.Mont.word s.mem base md).toNat + 1) % 2 ^ 64 = 0)
    (h7 : s.gpr .x7 = 0) (hnd : ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)).Nodup)
    (hregs : ∀ t ∈ (VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1),
      t ≠ .x0 ∧ t ≠ .x2 ∧ t ≠ .x3 ∧ t ≠ .x7 ∧ t ≠ .x16)
    (hlen : ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)).length = P.M.n + 1)
    (hV : regsVal s ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) + 2 ^ k * m <
      2 ^ (64 * (P.M.n + 1))) :
    WP isa (.block (redStep P md k)) s fun s' => ∃ j, j < 2 ^ k ∧
      regsVal s' ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) * 2 ^ k =
        regsVal s ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) + j * m ∧
      Keeps (.x2 :: .x3 :: .x16 :: (VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) s s' := by
  generalize hts : (VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1) = ts at hnd hregs hlen hV ⊢
  unfold redStep
  dsimp only
  rw [hts, List.append_assoc, shr_eq k P.M.n ts hlen, WP.block_append_iff]
  have hts0 : ts.getD 0 .x8 ∈ ts := by
    obtain ⟨r, rs, rfl⟩ : ∃ r rs, ts = r :: rs := by
      cases ts with | nil => simp at hlen | cons r rs => exact ⟨r, rs, rfl⟩
    simp
  have r0 := hregs _ hts0
  rw [WP.block_append_iff]
  apply WP.of_runBlock
  simp only [runBlock_cons, exec_ld hs hmd hmd8, runStep_some]
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, BitVec.setWidth_eq,
    RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne (s := _) .x _ r0.2.2.2.2, show 1 ≤ k ∧ 0 + k ≤ 64 by omega,
    and_self, ↓reduceIte, Option.some.injEq, exists_eq_left']
  generalize hs1d : ((s.write Size.x Reg.x16 (VG.Proof.Mont.word s.mem base md)).write Size.x Reg.x16
    (VG.Proof.Mont.word s.mem base md * s.gpr (ts.getD 0 Reg.x8))).write Size.x Reg.x16
    (BitVec.setWidth 64 (BitVec.extractLsb' 0 k (VG.Proof.Mont.word s.mem base md * s.gpr (ts.getD 0 Reg.x8)))) = s1
  have k1 : Keeps [.x16] s s1 := by
    subst hs1d
    exact ⟨fun q hq => by simp only [RegUpd.gpr_write, show q ≠ .x16 by rintro rfl; simp at hq, ↓reduceIte],
      rfl, rfl, rfl, rfl⟩
  have hj1 : (s1.gpr .x16).toNat =
      (VG.Proof.Mont.word s.mem base md).toNat * (s.gpr (ts.getD 0 .x8)).toNat % 2 ^ 64 % 2 ^ k := by
    subst hs1d
    rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero, BitVec.toNat_mul, Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) hk'.le))]
  have hs1 := scr_keeps hs k1 (by decide)
  have x16ts : Reg.x16 ∉ ts := fun h => (hregs _ h).2.2.2.2 rfl
  have hV1 : regsVal s1 ts = regsVal s ts := regsVal_congr fun q hq => k1.gpr q (by
    simp only [List.mem_singleton]; rintro rfl; exact x16ts hq)
  have hm1 : rwVal s1 base (mWords P.M.mo 0 P.M.n) = m := by
    rw [rwVal_mWords, Nat.mul_zero, Nat.add_zero, k1.mem, hm]
  have hjlt : (s1.gpr .x16).toNat < 2 ^ k := by rw [hj1]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb : regsVal s1 ts + (s1.gpr .x16).toNat * rwVal s1 base (mWords P.M.mo 0 P.M.n) < 2 ^ (64 * ts.length) := by
    rw [hV1, hm1, hlen]
    have : (s1.gpr .x16).toNat * m ≤ 2 ^ k * m := Nat.mul_le_mul_right _ hjlt.le
    omega
  refine WP.mono (row_ok hs1.ptr (by rw [k1.gpr _ (by decide), h7]) (rowOkX16 hnd hregs hmo hmo8) (by decide) (by decide)
    (fun h => (hregs _ h).1 rfl) (by rw [mWords_length, hlen]; omega) hb) fun s2 ⟨v2, k2⟩ => ?_
  refine WP.mono (shr_ok k hk hk' ts s2 hnd) fun s3 ⟨v3, k3⟩ => ⟨(s1.gpr .x16).toNat, hjlt, ?_, ?_⟩
  · rw [v3, v2, hV1, hm1]
    apply Nat.div_mul_cancel
    obtain ⟨r, rs, rfl⟩ : ∃ r rs, ts = r :: rs := by
      cases ts with | nil => simp at hlen | cons r rs => exact ⟨r, rs, rfl⟩
    rw [hj1]
    refine red_dvd hk'.le ?_ hinv
    simp only [regsVal, List.getD_cons_zero]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s.gpr r).isLt]
  · refine ⟨fun q hq => ?_, k3.mem.trans (k2.mem.trans k1.mem), k3.rd.trans (k2.rd.trans k1.rd),
      k3.wr.trans (k2.wr.trans k1.wr), k3.sp.trans (k2.sp.trans k1.sp)⟩
    simp only [List.mem_cons, not_or] at hq
    rw [k3.gpr q hq.2.2.2, k2.gpr q (by simp only [List.mem_cons, not_or]; exact ⟨hq.1, hq.2.1, hq.2.2.2⟩),
      k1.gpr q (by simp only [List.mem_singleton]; exact hq.2.2.1)]

theorem red_bound {R j m k : Nat} (hR : R < 64 * m) (hj : j < 2 ^ k) (hk : 6 ≤ k) {R' : Nat}
    (h : R' * 2 ^ k = R + j * m) : R' < 2 * m := by
  have h64 : 64 * m ≤ 2 ^ k * m := Nat.mul_le_mul_right _ (by
    calc 64 = 2 ^ 6 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk)
  have : j * m ≤ 2 ^ k * m := Nat.mul_le_mul_right _ hj.le
  have hlt : R' * 2 ^ k < 2 * m * 2 ^ k := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · omega
    · have : j * m < 2 ^ k * m := Nat.mul_lt_mul_of_pos_right hj hm
      calc R' * 2 ^ k = R + j * m := h
        _ < 2 ^ k * m + 2 ^ k * m := by omega
        _ = 2 * m * 2 ^ k := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- The reduction steps: `ts * 2^(Σ k) = V + J m`, below `2 m`. -/
theorem redSteps_ok {base : Addr} {size : Nat} (P : VG.Impl.Weierstrass.AArch64.InvCfg) (md : Nat) {m : Nat}
    (hmd : md + 8 ≤ size) (hmd8 : md % 8 = 0) (hmo : P.M.mo + 8 * P.M.n ≤ size) (hmo8 : P.M.mo % 8 = 0)
    (hnd : ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)).Nodup)
    (hregs : ∀ t ∈ (VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1),
      t ≠ .x0 ∧ t ≠ .x2 ∧ t ≠ .x3 ∧ t ≠ .x7 ∧ t ≠ .x16)
    (hlen : ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)).length = P.M.n + 1)
    (hmP : m < 2 ^ (64 * P.M.n)) :
    ∀ (ks : List Nat) (s : State), (∀ k ∈ ks, 6 ≤ k ∧ k < 64) → Scr s base size →
      wordsVal s.mem base P.M.mo P.M.n = m →
      (m * (VG.Proof.Mont.word s.mem base md).toNat + 1) % 2 ^ 64 = 0 → s.gpr .x7 = 0 →
      regsVal s ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) < 64 * m →
      WP isa (.block (ks.flatMap (redStep P md))) s fun s' =>
        regsVal s' ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) < 64 * m ∧
        (ks = [] → regsVal s' ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) =
          regsVal s ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1))) ∧
        (ks ≠ [] → regsVal s' ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) < 2 * m) ∧
        (∃ J, regsVal s' ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) * 2 ^ ks.sum =
          regsVal s ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) + J * m) ∧
        Keeps (.x2 :: .x3 :: .x16 :: (VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) s s'
  | [], s, _, _, _, _, _, hV => WP.block_nil ⟨hV, fun _ => rfl, fun h => absurd rfl h, ⟨0, by simp⟩,
      ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  | k :: ks, s, hks, hs, hm, hinv, h7, hV => by
    obtain ⟨hk6, hk64⟩ := hks k (List.mem_cons_self ..)
    rw [List.flatMap_cons, WP.block_append_iff]
    have hb : regsVal s ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) + 2 ^ k * m < 2 ^ (64 * (P.M.n + 1)) := by
      have h1 : 2 ^ k * m ≤ 2 ^ 63 * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : 64 * m + 2 ^ 63 * m ≤ 2 ^ 64 * m := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
      have h3 : 2 ^ 64 * m < 2 ^ 64 * 2 ^ (64 * P.M.n) := Nat.mul_lt_mul_of_pos_left hmP (by decide)
      rw [show 64 * (P.M.n + 1) = 64 + 64 * P.M.n by ring, Nat.pow_add]
      omega
    refine WP.mono (redStep_ok hs P md k (by omega) hk64 hmd hmd8 hmo hmo8 hm hinv h7 hnd hregs hlen hb)
      fun u ⟨j, hj, e, ku⟩ => ?_
    have hR2 := red_bound hV hj hk6 e
    have x7u : u.gpr .x7 = 0 := by
      rw [ku.gpr _ (by
        simp only [List.mem_cons, not_or]
        exact ⟨by decide, by decide, by decide, fun h => (hregs _ h).2.2.2.1 rfl⟩), h7]
    refine WP.mono (redSteps_ok P md hmd hmd8 hmo hmo8 hnd hregs hlen hmP ks u
      (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk'))
      (scr_keeps hs ku (by simp only [List.mem_cons, not_or]; exact ⟨by decide, by decide, by decide,
        fun h => (hregs _ h).1 rfl⟩)) (by rw [ku.mem]; exact hm) (by rw [ku.mem]; exact hinv) x7u (by omega))
      fun u' ⟨b1, b0, b2, ⟨J, eJ⟩, ku'⟩ => ⟨b1, fun h => absurd h (List.cons_ne_nil _ _), fun _ => ?_,
        ⟨j + J * 2 ^ k, ?_⟩, ku.trans ku'⟩
    · rcases ks with _ | ⟨k', ks'⟩
      · rw [b0 rfl]; exact hR2
      · exact b2 (List.cons_ne_nil _ _)
    · rw [List.sum_cons, Nat.pow_add]
      calc regsVal u' ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) * (2 ^ k * 2 ^ ks.sum)
          = (regsVal u' ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) * 2 ^ ks.sum) * 2 ^ k := by ring
        _ = regsVal u ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) * 2 ^ k + J * m * 2 ^ k := by
          rw [eJ]; ring
        _ = _ := by rw [e]; ring

/-- The `f` lane of a slot, from its low word. -/
theorem lo_slot {m : Mem} {base : Addr} {d : Nat} {F G D E : Int}
    (h : m.read (off base d) 16 = ofLimb F G D E ^^^ V128) :
    (VG.Proof.Mont.word m base d ^^^ 0x5555555555555555#64).setWidth 32 = BitVec.ofInt 32 F := by
  have e : vdword (m.read (off base d) 16) 0 = VG.Proof.Mont.word m base d := by
    rw [vdword_read16 _ _ (by decide)]
    simp only [VG.Proof.Mont.word, off, Nat.mul_zero, VG.Offset.add_add, Nat.add_zero]
  rw [← e, h, show V128 = 0x5555555555555555#64 ++ 0x5555555555555555#64 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vdword, ofLimb, ofVWords, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  simp only [show i < 64 by omega, Nat.mul_zero, Nat.zero_add, hi, decide_true, Bool.true_and, ↓reduceIte,
    ]
  cases (0x5555555555555555#64).getLsbD i <;> cases (BitVec.ofInt 32 F).getLsbD i <;> rfl

/-- The sign of `f` from bit 1 of its low limb: `x3 = 0` or all ones. -/
theorem sign_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg) {F0 : Int}
    (hF : (VG.Proof.Mont.word s.mem base (loOf P + 16) ^^^ 0x5555555555555555#64).setWidth 32 = BitVec.ofInt 32 F0)
    (h0 : 0 ≤ F0) (h1 : F0 < 2 ^ 30) (ho : loOf P + 32 ≤ size) (ho8 : loOf P % 8 = 0) :
    WP isa (.block [ld .x3 (loOf P + 16), veilX .x3 .x3, .ubfx .x3 .x3 1 1, .neg .x3 .x3]) s fun s' =>
      s'.gpr .x3 = word (-((F0.toNat / 2 % 2 : Nat) : Int)) ∧ Keeps [.x3] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, exec_ld hs (d := loOf P + 16) (by omega) (by omega), runStep_some]
  simp only [veilX, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits, veil_valid, veil_mask,
    show 1 ≤ 1 ∧ 1 + 1 ≤ 64 by decide, and_self, ↓reduceIte, RegUpd.gpr_write_self, BitVec.setWidth_eq,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun q hq => ?_, rfl, rfl, rfl, rfl⟩
  · have hb : ((VG.Proof.Mont.word s.mem base (loOf P + 16) ^^^ 0x5555555555555555#64).extractLsb' 1 1).toNat =
        F0.toNat / 2 % 2 := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have := congrArg BitVec.toNat hF
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt] at this
      have e : (VG.Proof.Mont.word s.mem base (loOf P + 16) ^^^ 0x5555555555555555#64).toNat / 2 ^ 1 % 2 ^ 1 =
          (VG.Proof.Mont.word s.mem base (loOf P + 16) ^^^ 0x5555555555555555#64).toNat % 2 ^ 32 / 2 % 2 := by
        omega
      rw [e, this]; omega
    rw [← word_neg, ← ofNat_word]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]
  · have : q ≠ .x3 := by rintro rfl; simp at hq
    simp only [RegUpd.gpr_write, this, ↓reduceIte]

theorem word_negBit {b : Nat} (hb : b < 2) : (word (-(b : Int))).toNat = b * (2 ^ 64 - 1) := by
  rw [word_toNat]; rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

theorem wordsVal_fill (mem : Mem) (base : Addr) {b : Nat} (hb : b < 2) : ∀ (N o : Nat),
    (∀ i < N, VG.Proof.Mont.word mem base (o + 8 * i) = word (-(b : Int))) →
    wordsVal mem base o N = b * (2 ^ (64 * N) - 1)
  | 0, _, _ => by simp [wordsVal]
  | N + 1, o, h => by
    have h0 := h 0 (by omega)
    rw [Nat.mul_zero, Nat.add_zero] at h0
    rw [wordsVal, h0, word_negBit hb, wordsVal_fill mem base hb N (o + 8) fun i hi => by
      rw [show o + 8 + 8 * i = o + 8 * (i + 1) by ring]; exact h (i + 1) (by omega)]
    have : 1 ≤ 2 ^ (64 * N) := Nat.one_le_two_pow
    rw [show 64 * (N + 1) = 64 + 64 * N by ring, Nat.pow_add]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · simp
    · omega

/-- `x3` into the `N` words at `o`. -/
theorem fill_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {o N : Nat}
    (ho : o + 8 * N ≤ size) (ho8 : o % 8 = 0) :
    WP isa (.block ((List.range N).map fun i => st .x3 (o + 8 * i))) s fun s' =>
      (∀ i < N, VG.Proof.Mont.word s'.mem base (o + 8 * i) = s.gpr .x3) ∧
      Outside base o (8 * N) s.mem s'.mem ∧ s' = { s with mem := s'.mem } := by
  have nw := hs.nowrap
  rw [show (List.range N).map (fun i => st .x3 (o + 8 * i)) = (List.range N).flatMap (fun i => [st .x3 (o + 8 * i)])
    by clear ho; induction N with
      | zero => rfl
      | succ N ih => rw [List.range_succ, List.map_append, List.flatMap_append, ih]; rfl]
  refine wp_range_flatMap (M := isa) (N := N)
    (fun j u => (∀ i < j, VG.Proof.Mont.word u.mem base (o + 8 * i) = s.gpr .x3) ∧
      Outside base o (8 * j) s.mem u.mem ∧ u = { s with mem := u.mem }) (fun j u hj ⟨hw, out, hu⟩ => ?_) _
    (le_refl _) s ⟨fun _ h => absurd h (Nat.not_lt_zero _), VG.Proof.Mont.Outside.refl _ _ _ _, rfl⟩
  have hsu : Scr u base size := by rw [hu]; exact ⟨hs.x0, hs.wr, hs.nowrap, hs.enc⟩
  refine WP.mono (st_ok hsu (by omega) (by omega) .x3) fun u' e => ?_
  have hx3 : u.gpr .x3 = s.gpr .x3 := by rw [hu]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [(writeW_outside _ _ _ (by omega)).word (by omega) (by omega)]; exact hw i hi
    · rw [word_writeW_self, hx3]
  · rw [e]
    exact (VG.Proof.Mont.Outside.mono out (le_refl _) (by omega)).trans
      (VG.Proof.Mont.Outside.mono (writeW_outside _ _ _ (by omega)) (by omega) (by omega))
  · rw [e, hu]

theorem acc_split {n : Nat} (hn : n = 4 ∨ n = 5) :
    VG.Impl.Mont.AArch64.acc n = (VG.Impl.Mont.AArch64.acc n).take (n + 1) ++
      [(VG.Impl.Mont.AArch64.acc n).getD (n + 1) .x8] := by
  rcases hn with rfl | rfl <;> rfl

/-- `d + 32 m`, the top register cleared. -/
theorem plus32_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (P : VG.Impl.Weierstrass.AArch64.InvCfg) {m : Nat} (hmo : P.M.mo + 8 * P.M.n ≤ size) (hmo8 : P.M.mo % 8 = 0)
    (hm : wordsVal s.mem base P.M.mo P.M.n = m) (hmP : m < 2 ^ (64 * P.M.n))
    (hn : P.M.n = 4 ∨ P.M.n = 5) (hnd : (VG.Impl.Mont.AArch64.acc P.M.n).Nodup)
    (hregs : ∀ t ∈ VG.Impl.Mont.AArch64.acc P.M.n, t ≠ .x0 ∧ t ≠ .x2 ∧ t ≠ .x3 ∧ t ≠ .x7 ∧ t ≠ .x16) :
    WP isa (.block (([.movZr ((VG.Impl.Mont.AArch64.acc P.M.n).getD (P.M.n + 1) .x8), .movz .x .x7 0 0,
      .movz .x .x16 32 0] : List Instr) ++ row .x0 .x16 (VG.Impl.Mont.AArch64.acc P.M.n) (mWords P.M.mo 0 P.M.n))) s fun s' =>
      regsVal s' ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) =
        (regsVal s ((VG.Impl.Mont.AArch64.acc P.M.n).take (P.M.n + 1)) + 32 * m) % 2 ^ (64 * (P.M.n + 1)) ∧
      s'.gpr .x7 = 0 ∧ Keeps (.x2 :: .x3 :: .x7 :: .x16 :: VG.Impl.Mont.AArch64.acc P.M.n) s s' := by
  have hsplit := acc_split hn
  have hL : (VG.Impl.Mont.AArch64.acc P.M.n).length = P.M.n + 2 := by rcases hn with h | h <;> rw [h] <;> rfl
  generalize hts : VG.Impl.Mont.AArch64.acc P.M.n = ts at hsplit hnd hregs hL ⊢
  generalize htop : ts.getD (P.M.n + 1) .x8 = top at hsplit ⊢
  have htopm : top ∈ ts := by rw [hsplit]; simp
  have htl : top ∉ ts.take (P.M.n + 1) := by
    have := hnd; rw [hsplit, List.nodup_append] at this
    exact fun h => this.2.2 _ h _ (List.mem_singleton_self _) rfl
  rw [WP.block_append_iff]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits by decide, ↓reduceIte,
    Option.some.injEq, exists_eq_left']
  generalize hs1d : ((s.write Size.x top 0).write Size.x Reg.x7 (BitVec.setWidth Size.x.bits 0 <<< (16 * 0))).write
    Size.x Reg.x16 (BitVec.setWidth Size.x.bits 32 <<< (16 * 0)) = s1
  have g16 : s1.gpr .x16 = 32#64 := by subst hs1d; rw [RegUpd.gpr_write_self]; decide
  have g7 : s1.gpr .x7 = 0 := by
    subst hs1d; rw [RegUpd.gpr_write_of_ne (s := _) .x _ (by decide), RegUpd.gpr_write_self]; decide
  have htop1 : s1.gpr top = 0 := by
    subst hs1d
    have h7 : top ≠ .x7 := (hregs _ htopm).2.2.2.1
    have h16 : top ≠ .x16 := (hregs _ htopm).2.2.2.2
    rw [RegUpd.gpr_write_of_ne (s := _) .x _ h16, RegUpd.gpr_write_of_ne (s := _) .x _ h7, RegUpd.gpr_write_self]; rfl
  have k1 : Keeps [top, .x7, .x16] s s1 := by
    subst hs1d
    refine ⟨fun q hq => ?_, rfl, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp only [RegUpd.gpr_write, hq.1, hq.2.1, hq.2.2, ↓reduceIte]
  have hlow : regsVal s1 (ts.take (P.M.n + 1)) = regsVal s (ts.take (P.M.n + 1)) := regsVal_congr fun q hq =>
    k1.gpr q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      have := hregs q (List.mem_of_mem_take hq)
      exact ⟨fun e => htl (e ▸ hq), this.2.2.2.1, this.2.2.2.2⟩)
  have hs1 := scr_keeps hs k1 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => (hregs _ htopm).1 e.symm, by decide, by decide⟩)
  have hm1 : rwVal s1 base (mWords P.M.mo 0 P.M.n) = m := by
    rw [rwVal_mWords, Nat.mul_zero, Nat.add_zero, k1.mem, hm]
  have hlenT : (ts.take (P.M.n + 1)).length = P.M.n + 1 := by
    simp only [List.length_take, hL]; omega
  have hV1 : regsVal s1 ts = regsVal s (ts.take (P.M.n + 1)) := by
    conv_lhs => rw [hsplit]
    rw [regsVal_append, hlenT, hlow]; simp [regsVal, htop1]
  have hlts : regsVal s (ts.take (P.M.n + 1)) < 2 ^ (64 * (P.M.n + 1)) := by
    have := regsVal_lt s (ts.take (P.M.n + 1)); rwa [hlenT] at this
  have hb : regsVal s1 ts + (s1.gpr .x16).toNat * rwVal s1 base (mWords P.M.mo 0 P.M.n) < 2 ^ (64 * ts.length) := by
    rw [hV1, hm1, g16, hL]
    have : 2 ^ (64 * (P.M.n + 2)) = 2 ^ 64 * 2 ^ (64 * (P.M.n + 1)) := by
      rw [← Nat.pow_add]; congr 1; ring
    have : m < 2 ^ (64 * (P.M.n + 1)) := lt_of_lt_of_le hmP (Nat.pow_le_pow_right (by decide) (by omega))
    show _ + 32 * m < _
    omega
  refine WP.mono (row_ok hs1.ptr g7 (rowOkX16 hnd hregs hmo hmo8) (by decide) (by decide)
    (fun h => (hregs _ h).1 rfl) (by rw [mWords_length, hL]; omega) hb)
    fun s2 ⟨v2, k2⟩ => ⟨?_, ?_, ?_⟩
  · rw [hV1, hm1, g16] at v2
    have e := regsVal_append s2 (ts.take (P.M.n + 1)) [top]
    rw [← hsplit, hlenT, v2] at e
    rw [show (32 : Nat) = (32#64).toNat from rfl, e, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by have := regsVal_lt s2 (ts.take (P.M.n + 1)); rwa [hlenT] at this)]
  · rw [k2.gpr _ (by
      simp only [List.mem_cons, not_or]
      exact ⟨by decide, by decide, fun h => (hregs _ h).2.2.2.1 rfl⟩), g7]
  · refine ⟨fun q hq => ?_, k2.mem.trans k1.mem, k2.rd.trans k1.rd, k2.wr.trans k1.wr, k2.sp.trans k1.sp⟩
    simp only [List.mem_cons, not_or] at hq
    rw [k2.gpr q (by simp only [List.mem_cons, not_or]; exact ⟨hq.1, hq.2.1, hq.2.2.2.2⟩),
      k1.gpr q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hq.2.2.2.2 (e ▸ htopm), hq.2.2.1, hq.2.2.2.1⟩)]

theorem regs45 {n : Nat} (hn : n = 4 ∨ n = 5) :
    (∀ i ≤ n, (VG.Impl.Mont.AArch64.acc n).getD i .x8 ≠ .x2 ∧ (VG.Impl.Mont.AArch64.acc n).getD i .x8 ≠ .x0) ∧
    (∀ i ≤ n, ∀ j ≤ n, i ≠ j → (VG.Impl.Mont.AArch64.acc n).getD i .x8 ≠ (VG.Impl.Mont.AArch64.acc n).getD j .x8) ∧
    (VG.Impl.Mont.AArch64.acc n).Nodup ∧ (∀ t ∈ VG.Impl.Mont.AArch64.acc n, t ≠ .x0 ∧ t ≠ .x2 ∧ t ≠ .x3 ∧ t ≠ .x7 ∧ t ≠ .x16) ∧
    ((VG.Impl.Mont.AArch64.acc n).take (n + 1)).length = n + 1 ∧
    (VG.Impl.Mont.AArch64.acc n).take (n + 1) = VG.Impl.Mont.AArch64.low n ++ [VG.Impl.Mont.AArch64.top n] ∧ (VG.Impl.Mont.AArch64.low n).length = n ∧ Fresh (VG.Impl.Mont.AArch64.top n :: VG.Impl.Mont.AArch64.low n) ∧
    ((List.range (n + 1)).map fun i => (VG.Impl.Mont.AArch64.acc n).getD i .x8) = (VG.Impl.Mont.AArch64.acc n).take (n + 1) := by
  rcases hn with rfl | rfl <;> unfold Fresh <;> decide

theorem redSteps_facts {P : VG.Impl.Weierstrass.AArch64.InvCfg} (hB : 2 ≤ P.B ∧ P.B ≤ 19) :
    (∀ k ∈ redSteps P, 6 ≤ k ∧ k < 64) ∧ redSteps P ≠ [] ∧ (redSteps P).sum = 5 * P.B := by
  unfold redSteps
  split_ifs with h
  · refine ⟨fun k hk => ?_, List.cons_ne_nil _ _, by simp⟩
    rw [List.mem_singleton] at hk; omega
  · refine ⟨fun k hk => ?_, List.cons_ne_nil _ _, by simp; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega

end VG.Proof.Weierstrass.AArch64.Neon
