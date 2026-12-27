module

public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
import VerifiedGarbage.Proof.Weierstrass.InvArith
import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Code
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.PassInt
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Pass
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Boundary

/-!
# The P-384 AVX2 inversion on x86-64: the start, the finish and the whole code

The start (`start_ok`) leaves the loop's first state (`Head`): the frame's constants, the lanes
`m`, `x`, `0`, `st` as limbs, the identity as the first update's matrix, and the second group of
the first pass's words, as if its first group had run no steps (`T = 2^26 I`).
-/

@[expose] public section

/-!
## The P-384 AVX2 inversion on x86-64: a pass's words as integers

The words a pass's halves leave (`firstHalf_ok`, `secondHalf_ok`) are those of the half-delta
divsteps (`Proof/Divstep52`) on the integers `f`, `g`: the second half from the state `s₁` its
group starts from and the first group's matrix `T` (`half2_words`), the first half from the state
the pass starts from (`half1_words`). `vg_inv6_ifma`'s facts about its hand-over and second group
(`Inv52.group_words`, `col_word`, `v_field`) are those of this code too; the next low words are
`next_low`'s (`Inv30/Boundary.lean`).
-/



namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv30
open VG.Proof.Divstep52 (Regs Word run mat halfDelta Mat word_add word_mul word_sub word_neg word_shl word_shr
  word_toNat word_of_toNat word_congr word_and_low sx32)

local notation "DS" => VG.Proof.Divstep52.State
local notation "word" => VG.Proof.Divstep52.word

/-! ## Words -/

theorem wd_word : wd = word := rfl

/-- A word's low 32 bits, zero-extended. -/
theorem sw32 (a : Int) : ((word a).setWidth 32).setWidth 64 = word (a % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have h1 := word_toNat a
  have h2 := word_toNat (a % 2 ^ 32)
  have h3 : ((word a).toNat % 2 ^ 32 : Nat) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h3]
  zify; omega

/-- An arithmetic shift of a word: the shift of a number congruent modulo `2^64`. -/
theorem sar_mod (a : Int) (n : Nat) (hn : n ≤ 64) :
    ∃ H : Int, (word a).sshiftRight n = word H ∧ (2 : Int) ^ (64 - n) ∣ H - a / 2 ^ n := by
  refine ⟨(word a).toInt / 2 ^ n, ?_, ?_⟩
  · rw [← @BitVec.ofInt_toInt 64 ((word a).sshiftRight n), BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  · obtain ⟨k, hk⟩ : (2 : Int) ^ 64 ∣ (word a).toInt - a := by
      rw [BitVec.toInt_eq_toNat_cond]
      have := word_toNat a
      split
      · exact ⟨-(a / 2 ^ 64), by omega⟩
      · exact ⟨-(a / 2 ^ 64) - 1, by push_cast; omega⟩
    have pn : (2 : Int) ^ 64 = 2 ^ n * 2 ^ (64 - n) := by rw [← pow_add]; congr 1; omega
    refine ⟨k, ?_⟩
    rw [show (word a).toInt = a + 2 ^ n * (2 ^ (64 - n) * k) by rw [← mul_assoc, ← pn]; linarith,
      Int.add_mul_ediv_left _ _ (by positivity)]
    ring

theorem or60' {Y : Int} (h0 : 0 ≤ Y) (h1 : Y < 2 ^ 26) : word (128 * Y) ||| word (2 ^ 60) = word (128 * Y + 2 ^ 60) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, show (word (2 ^ 60)).toNat = 2 ^ 60 from rfl]
  have h := word_toNat (128 * Y)
  have h' := word_toNat (128 * Y + 2 ^ 60)
  have lt : (word (128 * Y)).toNat < 2 ^ 60 := by omega
  rw [Nat.or_comm, show (2 : Nat) ^ 60 = 2 ^ 60 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt lt 1]
  omega

theorem bV2_eq (A : BitVec 64) : bV2 A = (A + word (2 ^ 33)).sshiftRight 34 := by
  unfold bV2; rw [BitVec.add_assoc]; rfl

theorem bR2_eq (B : BitVec 64) : bR2 B = (B + word (2 ^ 34)).sshiftRight 35 := by
  unfold bR2; rw [BitVec.add_assoc]; rfl

theorem m64 : BitVec.ofInt 64 (-64) = 0xffffffffffffffc0 := by decide
theorem m128 : BitVec.ofInt 64 (-128) = 0xffffffffffffff80 := by decide

theorem sx_sx32 (x : Word) : sx x = sx32 x := rfl

/-! ## The second half -/

/-- The second group and the boundary, as integers: from the state `s₁` its group starts from,
the side work's values (`f₀`, `g₀`, and the
high parts of `f`, `g` in the sums `K` is made from), the boundary leaves the matrix `T'` of the
25 steps, and the next pass's words from the state `s₂` after them. -/
theorem half2_words (s1 : DS) (ho : s1.f % 2 = 1) (hy : |s1.y| + 25 ≤ 2 ^ 62) (v : V2)
    (hf : v.f = word (s1.f % 2 ^ 25)) (hg0b : v.g0b = word (s1.g % 2 ^ 25))
    (hka : v.ka + v.u1 * v.fh + v.v1 * v.gh = word s1.f) (hkd : v.kd + v.q1 * v.fh + v.r1 * v.gh = word s1.g) :
    let w3 := wN ⟨word (64 * (s1.f % 2 ^ 25)), word (128 * (s1.g % 2 ^ 25) + 2 ^ 60), word s1.y⟩ 25
    let T' := mat halfDelta s1 25
    let s2 := run halfDelta s1 25
    bV2 w3.a = word T'.v ∧ bR2 w3.g = word T'.r ∧ bU2 v w3.a = word T'.u ∧ bQ2 v w3.g = word T'.q ∧
      bA v w3.a = word (64 * (s2.f % 2 ^ 26)) ∧
      bB v w3.g (word (2 ^ 33 - 1)) (word (2 ^ 60)) = word (128 * (s2.g % 2 ^ 26) + 2 ^ 60) ∧
      w3.c = word s2.y := by
  intro w3 T' s2
  obtain ⟨e', he', G2⟩ := Inv52.group_words (N := 25) (by norm_num) (by norm_num) s1 ho hy
  simp only [show 59 - 25 = 34 from rfl, show 60 - 25 = 35 from rfl] at G2
  have hw3 : w3 = _ := G2
  have o1 : (s1.low 25).f % 2 = 1 := by
    simp only [VG.Proof.Divstep52.State.low]
    exact (VG.Proof.Divstep52.low_facts (N := 25) (by norm_num) _).2.2.trans ho
  obtain ⟨cf, cg⟩ := VG.Proof.Divstep52.run_low_abs_lt halfDelta s1 ho (N := 25) (by norm_num) 25
  obtain ⟨k1, k2⟩ := VG.Proof.Divstep52.mat_rowsLe halfDelta s1 25
  obtain ⟨ml, -⟩ := VG.Proof.Divstep52.mat_low halfDelta s1 ho 25
  obtain ⟨m1, m2⟩ := VG.Proof.Divstep52.mat_spec halfDelta (s1.low 25) o1 25
  rw [ml] at m1 m2
  have rs := VG.Proof.Divstep52.run_split halfDelta (s1.low 25) o1 25 (s1.f / 2 ^ 25) (s1.g / 2 ^ 25)
  rw [← Inv52.PIn.s_eq, ml] at rs
  have hs2f : s2.f = (run halfDelta (s1.low 25) 25).f +
      (T'.u * (s1.f / 2 ^ 25) + T'.v * (s1.g / 2 ^ 25)) := by rw [show s2 = _ from rs]
  have hs2g : s2.g = (run halfDelta (s1.low 25) 25).g +
      (T'.q * (s1.f / 2 ^ 25) + T'.r * (s1.g / 2 ^ 25)) := by rw [show s2 = _ from rs]
  have p25 : (0 : Int) < 2 ^ 25 := by norm_num
  have f0 := Int.emod_nonneg s1.f p25.ne'
  have f1 := Int.emod_lt_of_pos s1.f p25
  have g0 := Int.emod_nonneg s1.g p25.ne'
  have g1 := Int.emod_lt_of_pos s1.g p25
  obtain ⟨i', hi', hid'⟩ := Inv52.fi_word (a := s1.f % 2 ^ 25) (by omega)
  obtain ⟨H, hH, dH⟩ := sar_mod s1.f 25 (by norm_num)
  obtain ⟨H2, hH2, dH2⟩ := sar_mod s1.g 25 (by norm_num)
  simp only [show 64 - 25 = 39 from rfl] at dH dH2
  have vh : v.h = word H := by unfold V2.h; rw [hka, hH]
  have vh2 : v.h2 = word H2 := by unfold V2.h2; rw [hkd, hH2]
  have vfib : v.fib = word i' := by unfold V2.fib; rw [hf, hi']
  have vK : v.K = word (H * i') := by unfold V2.K; rw [vh, vfib, word_mul]
  have vJ : v.J = word ((H2 - s1.g % 2 ^ 25 * (H * i')) * 2 ^ 6) := by
    unfold V2.J; rw [vh2, hg0b, vK, word_mul, word_sub, word_shl]
  have vL : v.K <<< 25 + 1 = word (H * i' * 2 ^ 25 + 1) := by rw [vK, word_shl, ← word_add]; rfl
  generalize run halfDelta (s1.low 25) 25 = t1 at *
  generalize hT' : mat halfDelta s1 25 = T'' at *
  have eT : T' = T'' := hT'
  have au' := abs_nonneg T''.u; have av' := abs_nonneg T''.v; have aq' := abs_nonneg T''.q
  have ar' := abs_nonneg T''.r
  rw [abs_lt] at cf cg
  simp only [VG.Proof.Divstep52.State.low] at m1 m2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := Inv52.PIn.rows_bounds (B := 2 ^ 25) ⟨k1, k2⟩
  have hA : w3.a = word (64 * (t1.f + 2 ^ 28 * T''.v)) := by rw [hw3]; exact congrArg word (by ring)
  have hB : w3.g = word (128 * (t1.g + 2 ^ 28 * T''.r) + e') := by rw [hw3]; exact congrArg word (by ring)
  have v2 : bV2 w3.a = word T''.v := by
    rw [bV2_eq, hA, show 64 * (t1.f + 2 ^ 28 * T''.v) = 64 * t1.f + 2 ^ 34 * T''.v by ring]
    exact Inv52.v_field 34 (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega) (by omega)
  have r2 : bR2 w3.g = word T''.r := by
    rw [bR2_eq, hB, show 128 * (t1.g + 2 ^ 28 * T''.r) + e' = (128 * t1.g + e') + 2 ^ 35 * T''.r by ring]
    exact Inv52.v_field 35 (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega) (by omega)
  -- the low words modulo `2^26`
  have hi26 : i' * (s1.f % 2 ^ 25) ≡ 1 [ZMOD 2 ^ 26] := by
    obtain ⟨c, hc⟩ := hid'
    rw [Int.ModEq, show i' * (s1.f % 2 ^ 25) = 1 + 2 ^ 26 * (2 ^ 14 * c) by linear_combination hc,
      Int.add_mul_emod_self_left]
  have nlF := next_low (F := t1.f + 2 ^ 28 * T''.v) (v₂ := T''.v) (u₂ := T''.u) (f₀ := s1.f % 2 ^ 25)
    (g₀ := s1.g % 2 ^ 25) (fi := i') (fh := H) (gh := H2) hi26 (by linear_combination -1 * m1)
  have nlG := next_low (F := t1.g + 2 ^ 28 * T''.r) (v₂ := T''.r) (u₂ := T''.q) (f₀ := s1.f % 2 ^ 25)
    (g₀ := s1.g % 2 ^ 25) (fi := i') (fh := H) (gh := H2) hi26 (by linear_combination -1 * m2)
  have mF : (t1.f + 2 ^ 28 * T''.v - 2 ^ 28 * T''.v + T''.u * H + T''.v * H2) % 2 ^ 26 = s2.f % 2 ^ 26 := by
    rw [hs2f, eT]
    obtain ⟨a, ha⟩ := dH; obtain ⟨b, hb⟩ := dH2
    rw [show t1.f + 2 ^ 28 * T''.v - 2 ^ 28 * T''.v + T''.u * H + T''.v * H2 =
      t1.f + (T''.u * (s1.f / 2 ^ 25) + T''.v * (s1.g / 2 ^ 25)) + 2 ^ 26 * (2 ^ 13 * (T''.u * a + T''.v * b)) by
        linear_combination T''.u * ha + T''.v * hb, Int.add_mul_emod_self_left]
  have mG : (t1.g + 2 ^ 28 * T''.r - 2 ^ 28 * T''.r + T''.q * H + T''.r * H2) % 2 ^ 26 = s2.g % 2 ^ 26 := by
    rw [hs2g, eT]
    obtain ⟨a, ha⟩ := dH; obtain ⟨b, hb⟩ := dH2
    rw [show t1.g + 2 ^ 28 * T''.r - 2 ^ 28 * T''.r + T''.q * H + T''.r * H2 =
      t1.g + (T''.q * (s1.f / 2 ^ 25) + T''.r * (s1.g / 2 ^ 25)) + 2 ^ 26 * (2 ^ 13 * (T''.q * a + T''.r * b)) by
        linear_combination T''.q * ha + T''.r * hb, Int.add_mul_emod_self_left]
  rw [eT]
  refine ⟨v2, r2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bU2
    rw [v2, hA, hg0b, vfib, m64, Inv52.and_c0', word_shl, BitVec.mul_comm (word (s1.g % 2 ^ 25))]
    exact Inv52.col_word (Z := 2 ^ 21 * T''.v) (by linear_combination m1) hid' (by omega) (by omega)
  · unfold bQ2
    rw [r2, hB, hg0b, vfib, m128, Inv52.and_80' _ _ (by omega) (by omega), word_shl,
      BitVec.mul_comm (word (s1.g % 2 ^ 25))]
    exact Inv52.col_word (Z := 2 ^ 21 * T''.r) (by linear_combination m2) hid' (by omega) (by omega)
  · unfold bA
    have eX : word (64 * (t1.f + 2 ^ 28 * T''.v)) * word (H * i' * 2 ^ 25 + 1) +
        word ((H2 - s1.g % 2 ^ 25 * (H * i')) * 2 ^ 6) * word T''.v =
        word (64 * ((t1.f + 2 ^ 28 * T''.v) * (1 + 2 ^ 25 * (i' * H)) +
          T''.v * (H2 - s1.g % 2 ^ 25 * (i' * H)))) := by
      rw [word_mul, word_mul, word_add]; congr 1; ring
    rw [v2, hA, m64, Inv52.and_c0', vL, vJ, eX, sw32, ← low_mul64, nlF, mF]
  · unfold bB
    have eY : word (128 * (t1.g + 2 ^ 28 * T''.r)) * word (H * i' * 2 ^ 25 + 1) +
        (word ((H2 - s1.g % 2 ^ 25 * (H * i')) * 2 ^ 6) + word ((H2 - s1.g % 2 ^ 25 * (H * i')) * 2 ^ 6)) *
          word T''.r =
        word (128 * ((t1.g + 2 ^ 28 * T''.r) * (1 + 2 ^ 25 * (i' * H)) +
          T''.r * (H2 - s1.g % 2 ^ 25 * (i' * H)))) := by
      rw [word_add, word_mul, word_mul, word_add]; congr 1; ring
    have p26 : (0 : Int) < 2 ^ 26 := by norm_num
    rw [r2, hB, m128, Inv52.and_80' _ _ (by omega) (by omega), vL, vJ, eY, word_and_low _ (by norm_num),
      ← low_mul128, nlG, mG]
    exact or60' (Int.emod_nonneg _ p26.ne') (Int.emod_lt_of_pos _ p26)
  · rw [hw3]

/-! ## The pass's matrix -/

theorem mulS_word {a b : Int} (ha : -2 ^ 31 ≤ a ∧ a < 2 ^ 31) (hb : -2 ^ 31 ≤ b ∧ b < 2 ^ 31) :
    mulS (word a) (word b) = word (a * b) :=
  mulS_of (lo32_wd a) (lo32_wd b) ha hb

/-- The entries the boundary makes from the two groups' matrices `T` and `T'`: those of `T' T`. -/
theorem mat_words (v : V2) {T T' : Mat} (hT : T.RowsLe (2 ^ 26)) (hT' : T'.RowsLe (2 ^ 26))
    (hu1 : v.u1 = word T.u) (hv1 : v.v1 = word T.v) (hq1 : v.q1 = word T.q) (hr1 : v.r1 = word T.r) :
    mDiag v (word T'.u) (word T'.q) (word T'.v) (word T'.r) 0 = word (T'.mul T).u ∧
      mAcr v (word T'.u) (word T'.q) (word T'.v) (word T'.r) 0 = word (T'.mul T).v ∧
      mDiag v (word T'.u) (word T'.q) (word T'.v) (word T'.r) 1 = word (T'.mul T).r ∧
      mAcr v (word T'.u) (word T'.q) (word T'.v) (word T'.r) 1 = word (T'.mul T).q := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := Inv52.PIn.rows_bounds hT
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := Inv52.PIn.rows_bounds hT'
  have s : ∀ a : Int, -2 ^ 26 ≤ a → a ≤ 2 ^ 26 → -2 ^ 31 ≤ a ∧ a < 2 ^ 31 := fun a h1 h2 => ⟨by omega, by omega⟩
  simp only [mDiag, mAcr, ↓reduceIte, Nat.one_ne_zero, hu1, hv1, hq1, hr1, Mat.mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [mulS_word (s _ (by assumption) (by assumption)) (s _ (by assumption) (by assumption)),
      mulS_word (s _ (by assumption) (by assumption)) (s _ (by assumption) (by assumption)), word_add]

/-! ## The first half -/

/-- `vg_inv6_ifma`'s pass input of the words, its update aside. -/
def pin (f g0 fh gh : BitVec 64) (w : Regs Word) : Inv52.PIn :=
  ⟨⟨8, by decide, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false, fun _ => 0,
    fun _ => 0, fun _ => 0⟩, f, g0, fh, gh, w⟩

theorem v1W_eq (A : BitVec 64) : hoV1 A = Inv52.v1W A := by
  unfold hoV1 Inv52.v1W; rw [BitVec.add_assoc]; rfl
theorem r1W_eq (B : BitVec 64) : hoR1 B = Inv52.r1W B := by
  unfold hoR1 Inv52.r1W; rw [BitVec.add_assoc]; rfl

theorem hoA_eq (A g : BitVec 64) : hoA A g = Inv52.a2W A (Inv52.v1W A) g := by
  unfold hoA Inv52.a2W; rw [Inv52.and32_zext', v1W_eq, BitVec.mul_comm]; rfl
theorem hoB_eq (B g : BitVec 64) : hoB B g = Inv52.b2W B (Inv52.r1W B) (g + g) := by
  unfold hoB Inv52.b2W; rw [Inv52.and32_zext', r1W_eq, BitVec.mul_comm]; rfl

/-- `γ` reads `f_h`, `g_h` modulo `2^25`. -/
theorem gam_congr (f g0 : BitVec 64) {F G F' G' : Int} (hF : (2 : Int) ^ 25 ∣ F - F') (hG : (2 : Int) ^ 25 ∣ G - G') :
    Inv52.gamW f g0 (word F) (word G) = Inv52.gamW f g0 (word F') (word G') := by
  unfold Inv52.gamW
  rw [← word_of_toNat (g0 * Inv52.fiW f), word_mul, word_sub, word_mul, word_sub, Inv52.and_25, Inv52.and_25]
  congr 1
  obtain ⟨a, ha⟩ := hF; obtain ⟨b, hb⟩ := hG
  rw [show G - ((g0 * Inv52.fiW f).toNat : Int) * F = G' - ((g0 * Inv52.fiW f).toNat : Int) * F' +
    2 ^ 25 * (b - ((g0 * Inv52.fiW f).toNat : Int) * a) by linear_combination hb - ((g0 * Inv52.fiW f).toNat : Int) * ha,
    Int.add_mul_emod_self_left]

/-- The first group and the hand-over, as integers: from the state `s` a pass starts from (its
low words, and `f_h`, `g_h` above bit 26), the words of the second group's start from the state
`s₁` after 26 steps, and the side work's values the second half reads (`half2_words`), with the
first group's matrix `T`. -/
theorem half1_words (s : DS) (ho : s.f % 2 = 1) (hy : |s.y| + 51 ≤ 2 ^ 62) (U : UIn)
    (hfh : fhU U 0 = word (s.f / 2 ^ 26)) (hgh : fhU U 1 = word (s.g / 2 ^ 26)) :
    let w := (⟨word (64 * (s.f % 2 ^ 26)), word (128 * (s.g % 2 ^ 26) + 2 ^ 60), word s.y⟩ : Regs Word)
    let f := word (s.f % 2 ^ 26)
    let g0 := word (s.g % 2 ^ 26)
    let γ := Inv52.gamW f g0 (fhU U 0) (fhU U 1) <<< 6
    let v := v2Of U (wN w 26).a (wN w 26).g f g0 γ
    let s1 := run halfDelta s 26
    let T := mat halfDelta s 26
    hoA (wN w 26).a γ = word (64 * (s1.f % 2 ^ 25)) ∧
      hoB (wN w 26).g γ ||| word (2 ^ 60) = word (128 * (s1.g % 2 ^ 25) + 2 ^ 60) ∧
      (wN w 26).c = word s1.y ∧ v.f = word (s1.f % 2 ^ 25) ∧ v.g0b = word (s1.g % 2 ^ 25) ∧
      v.u1 = word T.u ∧ v.v1 = word T.v ∧ v.q1 = word T.q ∧ v.r1 = word T.r ∧
      v.ka + v.u1 * v.fh + v.v1 * v.gh = word s1.f ∧ v.kd + v.q1 * v.fh + v.r1 * v.gh = word s1.g := by
  intro w f g0 γ v s1 T
  have hs : (pin f g0 (word s.f >>> 26) (word s.g >>> 26) w).OfState s := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e, he, w1, v1, r1, a2, b2⟩ := Inv52.PIn.hand_words _ hs ho hy
  have eγ : γ = (pin f g0 (word s.f >>> 26) (word s.g >>> 26) w).gam <<< 6 := by
    show Inv52.gamW f g0 (fhU U 0) (fhU U 1) <<< 6 = Inv52.gamW f g0 (word s.f >>> 26) (word s.g >>> 26) <<< 6
    rw [hfh, hgh, word_shr, word_shr,
      gam_congr f g0 (F' := s.f % 2 ^ 64 / 2 ^ 26) (G' := s.g % 2 ^ 64 / 2 ^ 26)
        ⟨2 ^ 13 * (s.f / 2 ^ 64), by omega⟩ ⟨2 ^ 13 * (s.g / 2 ^ 64), by omega⟩]
  have hw1 : wN w 26 = ⟨word (64 * (run halfDelta (s.low 26) 26).f + 2 ^ 33 * T.v),
      word (128 * (run halfDelta (s.low 26) 26).g + e + 2 ^ 34 * T.r), word s1.y⟩ := w1
  have o0 : (s.low 26).f % 2 = 1 := by
    simp only [VG.Proof.Divstep52.State.low]
    exact (VG.Proof.Divstep52.low_facts (N := 26) (by norm_num) s.f).2.2.trans ho
  obtain ⟨bf, bg⟩ := VG.Proof.Divstep52.run_low_abs_lt halfDelta s ho (N := 26) (by norm_num) 26
  obtain ⟨n1, n2⟩ := VG.Proof.Divstep52.mat_rowsLe halfDelta s 26
  obtain ⟨ml, -⟩ := VG.Proof.Divstep52.mat_low halfDelta s ho 26
  obtain ⟨m1, m2⟩ := VG.Proof.Divstep52.mat_spec halfDelta (s.low 26) o0 26
  rw [ml] at m1 m2
  have rs := VG.Proof.Divstep52.run_split halfDelta (s.low 26) o0 26 (s.f / 2 ^ 26) (s.g / 2 ^ 26)
  rw [← Inv52.PIn.s_eq, ml] at rs
  have hs1f : s1.f = (run halfDelta (s.low 26) 26).f + (T.u * (s.f / 2 ^ 26) + T.v * (s.g / 2 ^ 26)) := by
    rw [show s1 = _ from rs]
  have hs1g : s1.g = (run halfDelta (s.low 26) 26).g + (T.q * (s.f / 2 ^ 26) + T.r * (s.g / 2 ^ 26)) := by
    rw [show s1 = _ from rs]
  obtain ⟨i, hi, hid⟩ := Inv52.fi_word (a := s.f % 2 ^ 26) (by omega)
  have a2' : hoA (wN w 26).a γ = word (64 * (s1.f % 2 ^ 25)) := by rw [eγ, hoA_eq]; exact a2
  have b2' : hoB (wN w 26).g γ = word (128 * (s1.g % 2 ^ 25)) := by rw [eγ, hoB_eq]; exact b2
  have p25 : (0 : Int) < 2 ^ 25 := by norm_num
  have f1 := Int.emod_nonneg s1.f p25.ne'
  have f2 := Int.emod_lt_of_pos s1.f p25
  have g1 := Int.emod_nonneg s1.g p25.ne'
  have g2 := Int.emod_lt_of_pos s1.g p25
  have vA : v.A = word (64 * ((run halfDelta (s.low 26) 26).f + 2 ^ 27 * T.v)) := by
    show (wN w 26).a = _; rw [hw1]; exact congrArg word (by ring)
  have vB : v.B = word (128 * ((run halfDelta (s.low 26) 26).g + 2 ^ 27 * T.r) + e) := by
    show (wN w 26).g = _; rw [hw1]; exact congrArg word (by ring)
  have vv1 : v.v1 = word T.v := by show hoV1 (wN w 26).a = _; rw [v1W_eq]; exact v1
  have vr1 : v.r1 = word T.r := by show hoR1 (wN w 26).g = _; rw [r1W_eq]; exact r1
  have vfi : v.fi = word i := hi
  have vg0 : v.g0 = word (s.g % 2 ^ 26) := rfl
  have vfh : v.fh = word (s.f / 2 ^ 26) := hfh
  have vgh : v.gh = word (s.g / 2 ^ 26) := hgh
  generalize run halfDelta (s.low 26) 26 = t0 at *
  generalize hT : mat halfDelta s 26 = T0 at *
  have eT : T = T0 := hT
  rw [eT]
  rw [eT] at vA vB vv1 vr1 hs1f hs1g
  rw [abs_lt] at bf bg
  simp only [VG.Proof.Divstep52.State.low] at m1 m2
  obtain ⟨b1, c2, b3, b4, b5, b6, b7, b8⟩ := Inv52.PIn.rows_bounds (B := 2 ^ 26) ⟨n1, n2⟩
  have vu1 : v.u1 = word T0.u := by
    unfold V2.u1 V2.u1p
    rw [vA, vv1, vg0, vfi, m64, Inv52.and_c0', word_shl]
    exact Inv52.col_word (Z := 2 ^ 21 * T0.v) (by linear_combination m1) hid (by omega) (by omega)
  have vq1 : v.q1 = word T0.q := by
    unfold V2.q1 V2.q1p
    rw [vB, vr1, vg0, vfi, m128, Inv52.and_80' _ _ (by omega) (by omega), word_shl]
    exact Inv52.col_word (Z := 2 ^ 21 * T0.r) (by linear_combination m2) hid (by omega) (by omega)
  refine ⟨a2', by rw [b2']; exact or60' g1 (by omega), by rw [hw1], ?_, ?_, vu1, vv1, vq1, vr1, ?_, ?_⟩
  · show hoA (wN w 26).a γ >>> 6 = _; rw [a2']; exact Inv52.PIn.shr6 f1 f2
  · show hoB (wN w 26).g γ >>> 7 = _; rw [b2']; exact Inv52.PIn.shr7 g1 g2
  · unfold V2.ka
    rw [vA, vv1, vu1, vfh, vgh, show ∀ x : Word, x.sshiftRight 6 = VG.Proof.Divstep52.sar x 6 from fun _ => rfl,
      VG.Proof.Divstep52.sar_word (by omega) (by omega), word_shl, word_sub, word_mul, word_mul, word_add, word_add,
      hs1f]
    congr 1
    rw [show 64 * (t0.f + 2 ^ 27 * T0.v) = 2 ^ 6 * (t0.f + 2 ^ 27 * T0.v) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  · unfold V2.kd
    rw [vB, vr1, vq1, vfh, vgh, show ∀ x : Word, x.sshiftRight 7 = VG.Proof.Divstep52.sar x 7 from fun _ => rfl,
      VG.Proof.Divstep52.sar_word (by omega) (by omega), word_shl, word_sub, word_mul, word_mul, word_add, word_add,
      hs1g]
    congr 1
    rw [show (128 * (t0.g + 2 ^ 27 * T0.r) + e) / 2 ^ 7 = t0.g + 2 ^ 27 * T0.r by omega]
    ring

/-! ## The lanes as integers -/

/-- Limb `j`'s number as the code reads it: limbs 0–11 whole, the top by its low 32 bits, signed. -/
def limbI (l : Nat → BitVec 64) (j : Nat) : Int := if j < 12 then ((l j).toNat : Int) else (lo32 (l 12)).toInt

/-- Thirteen limbs representing `X`: limbs 0–11 below `2^30`, the top signed below `2^29`. -/
structure Rep30 (l : Nat → BitVec 64) (X : Int) : Prop where
  low : ∀ j < 12, (l j).toNat < 2 ^ 30
  top : -2 ^ 29 < limbI l 12 ∧ limbI l 12 < 2 ^ 29
  val : val (limbI l) = X

/-- The modulus's limbs: its top nonnegative below `2^24`. -/
structure RepM (l : Nat → BitVec 64) (M : Int) : Prop where
  low : ∀ j < 12, (l j).toNat < 2 ^ 30
  top : 0 ≤ limbI l 12 ∧ limbI l 12 < 2 ^ 24
  val : val (limbI l) = M

theorem lo32_small {x : BitVec 64} (_h : x.toNat < 2 ^ 30) : lo32 x = BitVec.ofInt 32 (x.toNat : Int) := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo32, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  omega

theorem lo32_limbI {l : Nat → BitVec 64} (hl : ∀ j < 12, (l j).toNat < 2 ^ 30) {j : Nat} (hj : j < 13) :
    lo32 (l j) = BitVec.ofInt 32 (limbI l j) := by
  unfold limbI
  split
  next h => exact lo32_small (hl j h)
  · rw [show j = 12 by omega, BitVec.ofInt_toInt]

theorem ofInt32_congr {a b : Int} (h : (a - b) % 2 ^ 32 = 0) : BitVec.ofInt 32 a = BitVec.ofInt 32 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  congr 1
  omega

/-- The high half of an entry `N` scaled to `2^60`: `N / 2^21`, read by its low 32 bits. -/
theorem lo32_hi (N : Int) : lo32 (word N >>> 21) = BitVec.ofInt 32 (N / 2 ^ 21) := by
  rw [word_shr, show word (N % 2 ^ 64 / 2 ^ 21) = wd (N % 2 ^ 64 / 2 ^ 21) from rfl, lo32_wd]
  exact ofInt32_congr (by omega)

theorem lo_wd (N : Int) : word N <<< 9 &&& wd (2 ^ 30 - 1) = wd (N * 2 ^ 9 % 2 ^ 30) := by
  rw [word_shl]; exact mask_wd _

/-- The bits of thirteen limbs below the top. -/
theorem low_bound (a : Nat → Int) (h : ∀ j < 12, 0 ≤ a j ∧ a j < 2 ^ 30) :
    ∀ n, n ≤ 12 → 0 ≤ ∑ j ∈ Finset.range n, a j * (2 ^ 30) ^ j ∧
      ∑ j ∈ Finset.range n, a j * (2 ^ 30) ^ j < (2 ^ 30) ^ n
  | 0, _ => by simp
  | n + 1, hn => by
    obtain ⟨i1, i2⟩ := low_bound a h n (by omega)
    obtain ⟨a1, a2⟩ := h n (by omega)
    rw [Finset.sum_range_succ, pow_succ ((2 : Int) ^ 30) n]
    have hp : (0 : Int) < (2 ^ 30) ^ n := by positivity
    have m0 : 0 ≤ a n * (2 ^ 30) ^ n := mul_nonneg a1 hp.le
    have m1 : a n * (2 ^ 30) ^ n ≤ (2 ^ 30 - 1) * (2 ^ 30) ^ n := mul_le_mul_of_nonneg_right (by omega) hp.le
    constructor <;> nlinarith

/-- The top limb of a number below `2^389 - 2^361` in size, with its low limbs of 30 bits. -/
theorem top_bound (a : Nat → Int) (h : ∀ j < 12, 0 ≤ a j ∧ a j < 2 ^ 30) (hb : |val a| < 2 ^ 389 - 2 ^ 361) :
    -2 ^ 29 < a 12 ∧ a 12 < 2 ^ 29 := by
  obtain ⟨l0, l1⟩ := low_bound a h 12 (le_refl _)
  have e : val a = ∑ j ∈ Finset.range 12, a j * (2 ^ 30) ^ j + a 12 * (2 ^ 30) ^ 12 := by
    unfold val; rw [Finset.sum_range_succ]
  have hP : ((2 : Int) ^ 30) ^ 12 = 2 ^ 360 := by rw [← pow_mul]
  have e1 : (2 : Int) ^ 389 = 2 ^ 29 * 2 ^ 360 := by rw [← pow_add]
  have e2 : (2 : Int) ^ 361 = 2 * 2 ^ 360 := by rw [← pow_succ']
  rw [hP] at l1 e
  rw [e1, e2] at hb
  rw [abs_lt] at hb
  generalize ∑ j ∈ Finset.range 12, a j * (2 ^ 30) ^ j = S at *
  generalize (2 : Int) ^ 360 = P at *
  have hP0 : 0 < P := by linarith
  constructor
  · by_contra hc
    have : a 12 * P ≤ -2 ^ 29 * P := mul_le_mul_of_nonneg_right (by omega) hP0.le
    nlinarith
  · by_contra hc
    have : 2 ^ 29 * P ≤ a 12 * P := mul_le_mul_of_nonneg_right (by omega) hP0.le
    nlinarith

/-- Two low columns are divisible by `2^30` when the products' value is by `2^60`. -/
theorem cols_exact (L : LIn) (h : (2 : Int) ^ 60 ∣ ∑ p ∈ Finset.range 14, L.prod p * (2 ^ 30) ^ p) :
    L.col 0 % 2 ^ 30 = 0 ∧ L.col 1 % 2 ^ 30 = 0 := by
  have c := L.carry 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one] at c
  have hs : ∑ p ∈ Finset.range 14, L.prod p * (2 ^ 30) ^ p =
      L.prod 0 + L.prod 1 * 2 ^ 30 + 2 ^ 60 * ∑ p ∈ Finset.range 12, L.prod (2 + p) * (2 ^ 30) ^ p := by
    rw [show (14 : Nat) = 2 + 12 from rfl, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [pow_add]; ring
  rw [hs] at h
  have h' : (2 : Int) ^ 60 ∣ L.col 0 % 2 ^ 30 + L.col 1 % 2 ^ 30 * 2 ^ 30 := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k - ∑ p ∈ Finset.range 12, L.prod (2 + p) * (2 ^ 30) ^ p - L.col 1 / 2 ^ 30,
      by linear_combination hk + c⟩
  have a0 := Int.emod_nonneg (L.col 0) (by norm_num : (2 : Int) ^ 30 ≠ 0)
  have a1 := Int.emod_lt_of_pos (L.col 0) (by norm_num : (0 : Int) < 2 ^ 30)
  have b0 := Int.emod_nonneg (L.col 1) (by norm_num : (2 : Int) ^ 30 ≠ 0)
  have b1 := Int.emod_lt_of_pos (L.col 1) (by norm_num : (0 : Int) < 2 ^ 30)
  obtain ⟨k, hk⟩ := h'
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl <;> nlinarith
  subst hk0
  omega

/-- The limbs the update leaves in lane `k` (`UIn.nxt`'s inputs). -/
def outL (U : UIn) (k j : Nat) : BitVec 64 :=
  if j < 12 then (U.W k).sum (j + 2) &&& wd (2 ^ 30 - 1) else (U.W k).sum 13 >>> 30

theorem nxt_X (U : UIn) (v : V2) (u2 q2 v2 r2 : BitVec 64) (j k : Nat) :
    (U.nxt v u2 q2 v2 r2).X j k = outL U k j := rfl

theorem t_lt {x m : BitVec 64} (hm : m = wd 0 ∨ m = wd (2 ^ 30 - 1)) : (x &&& m).toNat < 2 ^ 30 := by
  rw [BitVec.toNat_and]
  refine Nat.lt_of_le_of_lt Nat.and_le_right ?_
  rcases hm with rfl | rfl <;> decide

theorem wd_toNat {c : Int} (h0 : 0 ≤ c) (h1 : c < 2 ^ 64) : ((wd c).toNat : Int) = c := by
  rw [wd, BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  push_cast
  exact Int.emod_eq_of_lt h0 h1

theorem limbI_lt (l : Nat → BitVec 64) {j : Nat} (hj : j < 12) : limbI l j = ((l j).toNat : Int) := ite_eq_left hj

/-- One lane of the update, as integers: from its limbs (`X`), its partner's (`X'`), the modulus's,
and the entries `N`, `N'` scaled to `2^60` and split as the boundary makes them, the limbs it leaves
are those of `R` with `2^60 R = 2^9 (N X + N' X') + t m`, `t` below `2^60` (zero in the lanes of
`f` and `g`, where `N X + N' X'` is divisible by `2^51`). -/
theorem lane_ok (U : UIn) {k : Nat} (hk : k < 4) {X X' M N N' B : Int}
    (hX : Rep30 (fun j => U.X j k) X) (hX' : Rep30 (fun j => U.X j (k ^^^ 1)) X')
    (hM : RepM (fun j => U.M j k) M) (hN : |N| ≤ 2 ^ 51) (hN' : |N'| ≤ 2 ^ 51)
    (hLO : U.LO k = word N <<< 9 &&& wd (2 ^ 30 - 1)) (hLO' : U.LO' k = word N' <<< 9 &&& wd (2 ^ 30 - 1))
    (hHI : U.HI k = word N >>> 21) (hHI' : U.HI' k = word N' >>> 21)
    (hmde : (U.mde k = wd 0 ∧ (2 : Int) ^ 51 ∣ N * X + N' * X') ∨
      (U.mde k = wd (2 ^ 30 - 1) ∧ ∃ inv, U.inv k = wd inv ∧ 0 ≤ inv ∧ inv < 2 ^ 30 ∧
        inv * limbI (fun j => U.M j k) 0 % 2 ^ 30 = 2 ^ 30 - 1))
    (hB : |N * X + N' * X'| ≤ 2 ^ 51 * B) (hBM : B + M < 2 ^ 389 - 2 ^ 361) (hM0 : 0 ≤ M) :
    ∃ R t, Rep30 (outL U k) R ∧ 2 ^ 60 * R = 2 ^ 9 * (N * X + N' * X') + t * M ∧ 0 ≤ t ∧ t < 2 ^ 60 ∧
      (U.mde k = wd 0 → t = 0) ∧ |R| ≤ B + M := by
  have hmd : U.mde k = wd 0 ∨ U.mde k = wd (2 ^ 30 - 1) := by
    rcases hmde with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have ht0 : (U.t0 k).toNat < 2 ^ 30 := t_lt hmd
  have ht1 : (U.t1 k).toNat < 2 ^ 30 := t_lt hmd
  let L : LIn := ⟨limbI (fun j => U.X j k), limbI (fun j => U.X j (k ^^^ 1)), limbI (fun j => U.M j k),
    N * 2 ^ 9 % 2 ^ 30, N' * 2 ^ 9 % 2 ^ 30, N / 2 ^ 21, N' / 2 ^ 21, ((U.t0 k).toNat : Int),
    ((U.t1 k).toNat : Int)⟩
  have hO : (U.W k).Of L := {
    x := fun j hj => lo32_limbI hX.low hj
    y := fun j hj => lo32_limbI hX'.low hj
    m := fun j hj => lo32_limbI hM.low hj
    lo := by show lo32 (U.LO k) = _; rw [hLO, lo_wd, lo32_wd]
    lo' := by show lo32 (U.LO' k) = _; rw [hLO', lo_wd, lo32_wd]
    hi := by show lo32 (U.HI k) = _; rw [hHI, lo32_hi]
    hi' := by show lo32 (U.HI' k) = _; rw [hHI', lo32_hi]
    t₀ := lo32_small ht0
    t₁ := lo32_small ht1 }
  have lim : ∀ (l : Nat → BitVec 64), (∀ j < 12, (l j).toNat < 2 ^ 30) →
      ∀ j < 12, 0 ≤ limbI l j ∧ limbI l j < 2 ^ 30 := fun _ hl j hj => by
    rw [limbI_lt _ hj]; have := hl j hj; omega
  have aN := abs_le.mp hN
  have aN' := abs_le.mp hN'
  have l0 : 0 ≤ N * 2 ^ 9 % 2 ^ 30 ∧ N * 2 ^ 9 % 2 ^ 30 < 2 ^ 30 := by omega
  have l1 : 0 ≤ N' * 2 ^ 9 % 2 ^ 30 ∧ N' * 2 ^ 9 % 2 ^ 30 < 2 ^ 30 := by omega
  have h0 : -2 ^ 30 ≤ N / 2 ^ 21 ∧ N / 2 ^ 21 ≤ 2 ^ 30 := by omega
  have h1 : -2 ^ 30 ≤ N' / 2 ^ 21 ∧ N' / 2 ^ 21 ≤ 2 ^ 30 := by omega
  have u0 : 0 ≤ ((U.t0 k).toNat : Int) ∧ ((U.t0 k).toNat : Int) < 2 ^ 30 := by omega
  have u1 : 0 ≤ ((U.t1 k).toNat : Int) ∧ ((U.t1 k).toNat : Int) < 2 ^ 30 := by omega
  have hs : L.Small := ⟨lim (fun j => U.X j k) hX.low, lim (fun j => U.X j (k ^^^ 1)) hX'.low,
    lim (fun j => U.M j k) hM.low, hX.top, hX'.top, hM.top, l0, l1, h0, h1, u0, u1⟩
  have hf := LIn.fits_of hs
  have eN : N * 2 ^ 9 % 2 ^ 30 + 2 ^ 30 * (N / 2 ^ 21) = 2 ^ 9 * N := by omega
  have eN' : N' * 2 ^ 9 % 2 ^ 30 + 2 ^ 30 * (N' / 2 ^ 21) = 2 ^ 9 * N' := by omega
  have vX : val L.x = X := hX.val
  have vX' : val L.y = X' := hX'.val
  have vM : val L.m = M := hM.val
  have core : (2 ^ 30) ^ 2 * val L.out =
      (L.lo + 2 ^ 30 * L.hi) * val L.x + (L.lo' + 2 ^ 30 * L.hi') * val L.y + (L.t₀ + 2 ^ 30 * L.t₁) * val L.m ∧
      (U.mde k = wd 0 → L.t₀ = 0 ∧ L.t₁ = 0) := by
    rcases hmde with ⟨hm0, hd⟩ | ⟨hm1, inv, hinv, i0, i1, hm⟩
    · have z0 : U.t0 k = 0 := by
        show _ &&& U.mde k = 0; rw [hm0]; show _ &&& (0 : BitVec 64) = 0; exact BitVec.and_zero
      have z1 : U.t1 k = 0 := by
        show _ &&& U.mde k = 0; rw [hm0]; show _ &&& (0 : BitVec 64) = 0; exact BitVec.and_zero
      have tz0 : L.t₀ = 0 := by show ((U.t0 k).toNat : Int) = 0; rw [z0]; rfl
      have tz1 : L.t₁ = 0 := by show ((U.t1 k).toNat : Int) = 0; rw [z1]; rfl
      refine ⟨?_, fun _ => ⟨tz0, tz1⟩⟩
      obtain ⟨c, hc⟩ := hd
      have hdv : (2 : Int) ^ 60 ∣ ∑ p ∈ Finset.range 14, L.prod p * (2 ^ 30) ^ p := by
        refine ⟨c, ?_⟩
        rw [L.prods, tz0, tz1, vX, vX']
        show (N * 2 ^ 9 % 2 ^ 30 + 2 ^ 30 * (N / 2 ^ 21)) * X +
          (N' * 2 ^ 9 % 2 ^ 30 + 2 ^ 30 * (N' / 2 ^ 21)) * X' + (0 + 2 ^ 30 * 0) * val L.m = _
        rw [eN, eN']
        linear_combination (2 : Int) ^ 9 * hc
      obtain ⟨c0, c1⟩ := cols_exact L hdv
      exact L.value c0 c1
    · refine ⟨de_value U hO hs ⟨i0, i1⟩ hm hinv hm1, fun h => ?_⟩
      rw [hm1] at h
      have e := congrArg (fun x : BitVec 64 => (x.toNat : Int)) h
      rw [wd_toNat (by norm_num) (by norm_num), wd_toNat (le_refl _) (by norm_num)] at e
      norm_num at e
  obtain ⟨hv, htz⟩ := core
  have hlo : ∀ j < 12, outL U k j = wd (L.out j) := fun j hj => by
    rw [outL, ite_eq_left hj]; exact LW.out_eq hO hf hj
  have hoj : ∀ j < 12, 0 ≤ L.out j ∧ L.out j < 2 ^ 30 := fun j hj => by
    show 0 ≤ (if j < 12 then L.col (j + 2) % 2 ^ 30 else _) ∧ (if j < 12 then L.col (j + 2) % 2 ^ 30 else _) < _
    rw [ite_eq_left hj]
    exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hl : ∀ j < 13, limbI (outL U k) j = L.out j := fun j hj => by
    rcases Nat.lt_or_ge j 12 with h | h
    · obtain ⟨a, b⟩ := hoj j h
      rw [limbI_lt _ h, hlo j h, wd_toNat a (by linarith)]
    · obtain rfl : j = 12 := by omega
      have e : outL U k 12 = (U.W k).sum 13 >>> 30 := by rw [outL, ite_eq_right (by omega)]
      have ht := hf.top
      have e12 : L.out 12 = L.col 13 / 2 ^ 30 := by show (if 12 < 12 then _ else _) = _; rw [ite_eq_right (by omega)]
      rw [limbI, ite_eq_right (by omega), e, LW.top_eq hO hf, BitVec.toInt_ofInt, e12]
      unfold S32 at ht
      exact Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)
  have hval : val (limbI (outL U k)) = val L.out :=
    Finset.sum_congr rfl fun j hj => by rw [hl j (Finset.mem_range.mp hj)]
  have lowO : ∀ j < 12, ((outL U k) j).toNat < 2 ^ 30 := fun j hj => by
    have := hl j (by omega); rw [limbI_lt _ hj] at this; have := (hoj j hj).2; omega
  set t := L.t₀ + 2 ^ 30 * L.t₁ with eT
  have t0 : 0 ≤ t := by have := hs.t₀.1; have := hs.t₁.1; positivity
  have t1 : t < 2 ^ 60 := by have := hs.t₀.2; have := hs.t₁.2; omega
  have eq : 2 ^ 60 * val L.out = 2 ^ 9 * (N * X + N' * X') + t * M := by
    rw [← vX, ← vX', ← vM]
    linear_combination hv + val L.x * eN + val L.y * eN'
  have tm0 : 0 ≤ t * M := mul_nonneg t0 hM0
  have tm1 : t * M ≤ 2 ^ 60 * M := mul_le_mul_of_nonneg_right t1.le hM0
  have aB := abs_le.mp hB
  have rb : |val L.out| ≤ B + M := by
    rw [abs_le]
    constructor
    · exact le_of_mul_le_mul_left (show 2 ^ 60 * (-(B + M)) ≤ 2 ^ 60 * val L.out by linarith) (by norm_num)
    · exact le_of_mul_le_mul_left (show 2 ^ 60 * val L.out ≤ 2 ^ 60 * (B + M) by linarith) (by norm_num)
  have top := top_bound (limbI (outL U k)) (lim _ lowO) (by rw [hval]; exact lt_of_le_of_lt rb hBM)
  refine ⟨val L.out, t, ⟨lowO, top, hval⟩, eq, t0, t1, fun h => ?_, rb⟩
  obtain ⟨a, b⟩ := htz h
  rw [eT, a, b]; ring

/-! ## The lanes before an update -/

/-- The update's constants: the modulus's limbs in every lane, and in the lanes of `d`, `e`
`-1/m mod 2^30` with its mask (none in those of `f`, `g`). -/
def Consts (M : Int) (U : UIn) : Prop :=
  ∀ k < 4, RepM (fun j => U.M j k) M ∧
    ((k < 2 ∧ U.mde k = wd 0) ∨ (2 ≤ k ∧ U.mde k = wd (2 ^ 30 - 1) ∧ ∃ inv, U.inv k = wd inv ∧ 0 ≤ inv ∧
      inv < 2 ^ 30 ∧ inv * limbI (fun j => U.M j k) 0 % 2 ^ 30 = 2 ^ 30 - 1))

/-- The update's matrix words: `T`'s entries (scale `2^51`) scaled to `2^60` and split. -/
def Mtx (U : UIn) (T : Mat) : Prop :=
  T.RowsLe (2 ^ 51) ∧ ∀ k < 4,
    U.LO k = word (Inv52.own T k) <<< 9 &&& wd (2 ^ 30 - 1) ∧
    U.LO' k = word (Inv52.across T k) <<< 9 &&& wd (2 ^ 30 - 1) ∧
    U.HI k = word (Inv52.own T k) >>> 21 ∧ U.HI' k = word (Inv52.across T k) >>> 21

/-- Before an update: it takes the lanes `X` (`f`, `g`, `d`, `e`) by `T` to `s`'s `f`, `g`, and to
`d`, `e` that track them (`d x ≡ c f` modulo `M`). -/
def LInv (M x c B : Int) (U : UIn) (T : Mat) (s : DS) : Prop :=
  ∃ X : Nat → Int, Consts M U ∧ Mtx U T ∧ (∀ k < 4, Rep30 (fun j => U.X j k) (X k)) ∧
    |X 0| ≤ M ∧ |X 1| ≤ M ∧ |X 2| ≤ B ∧ |X 3| ≤ B ∧
    2 ^ 51 * s.f = T.u * X 0 + T.v * X 1 ∧ 2 ^ 51 * s.g = T.q * X 0 + T.r * X 1 ∧
    VG.Proof.Divstep52.Tracks M x c (X 0) (X 2) ∧ VG.Proof.Divstep52.Tracks M x c (X 1) (X 3) ∧
    (x = 0 → X 1 = 0 ∧ M ∣ X 2 ∧ T.v = 0 ∧ T.q = 0)

theorem xor1_0 : (0 : Nat) ^^^ 1 = 1 := by decide
theorem xor1_1 : (1 : Nat) ^^^ 1 = 0 := by decide
theorem xor1_2 : (2 : Nat) ^^^ 1 = 3 := by decide
theorem xor1_3 : (3 : Nat) ^^^ 1 = 2 := by decide

theorem row_abs {u v a b M F : Int} (h : |u| + |v| ≤ 2 ^ 51) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hF : 2 ^ 51 * F = u * a + v * b) : |F| ≤ M := by
  have := VG.Proof.Divstep52.abs_row_le h ha hb
  rw [← hF, abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2 ^ 51)] at this
  nlinarith

/-- The lanes after the update: `s`'s `f`, `g`, and `d`, `e` that track them, at most `M` larger. -/
theorem LInv.lanes {M x c B : Int} {U : UIn} {T : Mat} {s : DS} (h : LInv M x c B U T s) (hM : 0 ≤ M)
    (hMo : M % 2 = 1) (hBM : B + M < 2 ^ 389 - 2 ^ 361) (hMM : M + M < 2 ^ 389 - 2 ^ 361) :
    ∃ D E, Rep30 (outL U 0) s.f ∧ Rep30 (outL U 1) s.g ∧ Rep30 (outL U 2) D ∧ Rep30 (outL U 3) E ∧
      |s.f| ≤ M ∧ |s.g| ≤ M ∧ |D| ≤ B + M ∧ |E| ≤ B + M ∧ VG.Proof.Divstep52.Tracks M x c s.f D ∧
      VG.Proof.Divstep52.Tracks M x c s.g E ∧ (x = 0 → s.g = 0 ∧ M ∣ D) := by
  obtain ⟨X, hC, ⟨rows, hT⟩, hX, b0, b1, b2, b3, hf, hg, td, te, hz⟩ := h
  have p0 : 0 < (2 : Int) ^ 60 := by norm_num
  have sb : ∀ {a b : Int}, |a| + |b| ≤ 2 ^ 51 → |a| ≤ 2 ^ 51 ∧ |b| ≤ 2 ^ 51 := fun {a b} h =>
    ⟨by linarith [abs_nonneg a, abs_nonneg b], by linarith [abs_nonneg a, abs_nonneg b]⟩
  have ln : ∀ k, k < 4 → ∀ {Bk : Int}, |X k| ≤ Bk → |X (k ^^^ 1)| ≤ Bk → Bk + M < 2 ^ 389 - 2 ^ 361 →
      ((k < 2 ∧ U.mde k = wd 0) → (2 : Int) ^ 51 ∣ Inv52.own T k * X k + Inv52.across T k * X (k ^^^ 1)) →
      ∃ R t, Rep30 (outL U k) R ∧
        2 ^ 60 * R = 2 ^ 9 * (Inv52.own T k * X k + Inv52.across T k * X (k ^^^ 1)) + t * M ∧
        0 ≤ t ∧ (U.mde k = wd 0 → t = 0) ∧ |R| ≤ Bk + M := by
    intro k hk Bk e1 e2 e3 e4
    obtain ⟨hm, hmd⟩ := hC k hk
    obtain ⟨l0, l1, h0, h1⟩ := hT k hk
    have rk : |Inv52.own T k| + |Inv52.across T k| ≤ 2 ^ 51 := by
      unfold Inv52.own Inv52.across; split_ifs
      · exact rows.1
      · exact rows.2.trans_eq' (add_comm _ _)
    obtain ⟨n1, n2⟩ := sb rk
    have hx' : Rep30 (fun j => U.X j (k ^^^ 1)) (X (k ^^^ 1)) := hX _ (by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide)
    obtain ⟨R, t, r1, r2, r3, -, r5, r6⟩ := lane_ok U hk (hX k hk) hx' hm n1 n2 l0 l1 h0 h1
      (by
        rcases hmd with ⟨a, b⟩ | ⟨_, b, rest⟩
        · exact Or.inl ⟨b, e4 ⟨a, b⟩⟩
        · exact Or.inr ⟨b, rest⟩)
      (by
        have := VG.Proof.Divstep52.abs_row_le rk e1 e2
        linarith) e3 hM
    exact ⟨R, t, r1, r2, r3, r5, r6⟩
  have q0 : (2 : Int) ^ 51 ∣ Inv52.own T 0 * X 0 + Inv52.across T 0 * X (0 ^^^ 1) := by
    refine ⟨s.f, ?_⟩
    rw [xor1_0]; simp only [Inv52.own, Inv52.across, Nat.zero_mod, ↓reduceIte]; linarith
  have q1 : (2 : Int) ^ 51 ∣ Inv52.own T 1 * X 1 + Inv52.across T 1 * X (1 ^^^ 1) := by
    refine ⟨s.g, ?_⟩
    rw [xor1_1]; simp only [Inv52.own, Inv52.across, Nat.one_mod, one_ne_zero, ↓reduceIte]; linarith
  obtain ⟨R0, t0, h0, e0, -, z0, -⟩ := ln 0 (by decide) (Bk := M) b0 (by rw [xor1_0]; exact b1) hMM
    (fun _ => q0)
  obtain ⟨R1, t1, h1, e1, -, z1, -⟩ := ln 1 (by decide) (Bk := M) b1 (by rw [xor1_1]; exact b0) hMM
    (fun _ => q1)
  have m0 : ∀ k, k < 2 → U.mde k = wd 0 := fun k hk => by
    rcases (hC k (by omega)).2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · omega
  obtain ⟨D, t2, h2, e2, t2p, -, d2⟩ := ln 2 (by decide) (Bk := B) b2 (by rw [xor1_2]; exact b3) hBM
    (fun h => absurd h.1 (by decide))
  obtain ⟨E, t3, h3, e3, t3p, -, d3⟩ := ln 3 (by decide) (Bk := B) b3 (by rw [xor1_3]; exact b2) hBM
    (fun h => absurd h.1 (by decide))
  rw [z0 (m0 0 (by decide)), xor1_0] at e0
  rw [z1 (m0 1 (by decide)), xor1_1] at e1
  rw [xor1_2] at e2
  rw [xor1_3] at e3
  simp only [Inv52.own, Inv52.across, one_ne_zero, ↓reduceIte,
    show (2 : Nat) % 2 = 0 from rfl, show (3 : Nat) % 2 = 1 from rfl] at e0 e1 e2 e3
  have r0 : R0 = s.f := mul_left_cancel₀ p0.ne' (by linear_combination e0 - (2 : Int) ^ 9 * hf)
  have r1 : R1 = s.g := mul_left_cancel₀ p0.ne' (by linear_combination e1 - (2 : Int) ^ 9 * hg)
  subst r0 r1
  refine ⟨D, E, h0, h1, h2, h3, row_abs rows.1 b0 b1 hf, row_abs rows.2 b0 b1 hg, d2, d3, ?_, ?_, fun hx => ?_⟩
  · exact VG.Proof.Divstep52.Tracks.update (N := 51) (k := 60) (a := 2 ^ 9) hMo td te hf
      ⟨t2, by linear_combination e2⟩ ⟨0, by ring⟩
  · exact VG.Proof.Divstep52.Tracks.update (N := 51) (k := 60) (a := 2 ^ 9) hMo td te hg
      ⟨t3, by linear_combination e3⟩ ⟨0, by ring⟩
  · obtain ⟨z1, ⟨k2, hk2⟩, z3, z4⟩ := hz hx
    rw [z1, z4] at hg; rw [z3, hk2] at e2
    refine ⟨mul_left_cancel₀ (show (2 : Int) ^ 51 ≠ 0 by norm_num) (by linear_combination hg), ?_⟩
    exact VG.Proof.Divstep52.odd_dvd_of_dvd_pow_mul hMo 60 ⟨2 ^ 9 * T.u * k2 + t2, by rw [e2]; ring⟩

/-- An update keeps the invariant, the lanes of `d` and `e` growing by at most `M`: the next update
takes `s`'s lanes by the next pass's matrix `T₂` to `s'`. -/
theorem LInv.next {M x c B : Int} {U : UIn} {T : Mat} {s : DS} (h : LInv M x c B U T s) (hM : 0 ≤ M)
    (hMo : M % 2 = 1) (hBM : B + M < 2 ^ 389 - 2 ^ 361) (hMM : M + M < 2 ^ 389 - 2 ^ 361)
    {T₂ : Mat} {s' : DS} (hr : T₂.RowsLe (2 ^ 51)) (hf : 2 ^ 51 * s'.f = T₂.u * s.f + T₂.v * s.g)
    (hg : 2 ^ 51 * s'.g = T₂.q * s.f + T₂.r * s.g) (hz : x = 0 → s.g = 0 → T₂.v = 0 ∧ T₂.q = 0)
    (v : V2) (u2 q2 v2 r2 : BitVec 64)
    (hw : mDiag v u2 q2 v2 r2 0 = word T₂.u ∧ mAcr v u2 q2 v2 r2 0 = word T₂.v ∧
      mDiag v u2 q2 v2 r2 1 = word T₂.r ∧ mAcr v u2 q2 v2 r2 1 = word T₂.q) :
    LInv M x c (B + M) (U.nxt v u2 q2 v2 r2) T₂ s' := by
  obtain ⟨D, E, h0, h1, h2, h3, bf, bg, bd, be, td, te, hz0⟩ := h.lanes hM hMo hBM hMM
  obtain ⟨X, hC, -⟩ := h
  obtain ⟨w0, w1, w2, w3⟩ := hw
  refine ⟨fun k => [s.f, s.g, D, E].getD k 0, hC, ⟨hr, fun k hk => ?_⟩, fun k hk => ?_, bf, bg, bd, be,
    hf, hg, td, te, fun hx => ?_⟩
  · show mDiag v u2 q2 v2 r2 (k % 2) <<< 9 &&& _ = _ ∧ mAcr v u2 q2 v2 r2 (k % 2) <<< 9 &&& _ = _ ∧
      mDiag v u2 q2 v2 r2 (k % 2) >>> 21 = _ ∧ mAcr v u2 q2 v2 r2 (k % 2) >>> 21 = _
    unfold Inv52.own Inv52.across
    rcases Nat.mod_two_eq_zero_or_one k with e | e <;> rw [e]
    · simp only [↓reduceIte, w0, w1, and_self]
    · simp only [one_ne_zero, ↓reduceIte, w2, w3, and_self]
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · obtain ⟨g0, dd⟩ := hz0 hx
    obtain ⟨z1, z2⟩ := hz hx g0
    exact ⟨g0, dd, z1, z2⟩

/-- A product's rows. -/
theorem rowsLe_mul {A B : Mat} {a b : Int} (hA : A.RowsLe a) (hB : B.RowsLe b) : (B.mul A).RowsLe (b * a) := by
  obtain ⟨a1, a2⟩ := hA
  obtain ⟨b1, b2⟩ := hB
  have key : ∀ (p q : Int), |p| + |q| ≤ b → ∀ (x y z w : Int), |x| + |y| ≤ a → |z| + |w| ≤ a →
      |p * x + q * z| + |p * y + q * w| ≤ b * a := by
    intro p q hpq x y z w hxy hzw
    have e1 := abs_add_le (p * x) (q * z)
    have e2 := abs_add_le (p * y) (q * w)
    rw [abs_mul, abs_mul] at e1 e2
    have hp := abs_nonneg p
    have hq := abs_nonneg q
    have ha : 0 ≤ a := le_trans (add_nonneg (abs_nonneg x) (abs_nonneg y)) hxy
    nlinarith [mul_le_mul_of_nonneg_left hxy hp, mul_le_mul_of_nonneg_left hzw hq,
      mul_le_mul_of_nonneg_right hpq ha]
  exact ⟨key _ _ b1 _ _ _ _ a1 a2, key _ _ b2 _ _ _ _ a1 a2⟩

end VG.Proof.Weierstrass.X86_64.Inv30

/-!
## The P-384 AVX2 inversion on x86-64: the loop of passes

The loop's body is the second half of a pass (`secondHalf_ok`), the count's decrement, and but in
its last turn the first half of the next pass (`firstHalf_ok`) and the count's test. Before each
turn the state is `Head`: the update's inputs before the second group (`T2`), the second group's
words, and as integers the lanes' invariant (`LInv`) and the divsteps' state.
-/



namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv30
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr Rot group K60 CNT G0 FH GH FI GAM64 GAM128 G0B FIB U1 Q1 V1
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
    WP isa (.block (firstHalf.1 ++ ([.cmpMemImm (fr CNT) 0] : List Instr))) s fun s' =>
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

/-!
## The P-384 AVX2 inversion on x86-64: the finish and the whole code

The finish (`fin30_ok`): the last update (`pcs_ok`, writing only the working area), `d`'s limbs
into seven words (`ltws_ok`, `words_val`), and the end `vg_inv6_ifma` shares (`wtail_ok`).
-/



namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv30
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr wsm Rot group w K60 CNT G0 FH GH FI GAM64 GAM128 G0B FIB U1
  Q1 V1 R1 AOLD BOLD)
open VG.Proof.Divstep52 (Regs Word run mat halfDelta Mat)
open VG.Proof.Poly1305.X86_64.Avx2 (qw)
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans)

local notation "DS" => VG.Proof.Divstep52.State
local notation "word" => VG.Proof.Divstep52.word

/-! ## The working space -/

/-- The working space with its working area: `WSB` with `FRAME` bytes at `fb`. -/
structure WS30 (C : Cfg) (s : State) (base : Addr) (Z : Nat) : Prop extends WSB C s base Z where
  fbZ : C.fb + FRAME ≤ Z

theorem WS30.of {C : Cfg} {s t : State} {base : Addr} {Z : Nat} (hs : WS30 C s base Z)
    (hg : t.gpr .rdi = s.gpr .rdi) (hw : t.wr = s.wr) : WS30 C t base Z := ⟨hs.toWSB.of hg hw, hs.fbZ⟩

theorem WS30.frame {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS30 C s base Z) : FrameOk s := by
  have hn := hs.nowrap
  have hf := hs.fbZ
  simp only [FRAME] at hf
  refine ⟨_, hs.wr, ?_, by simp only; omega⟩
  simp only [Region.Contains]
  rw [hs.rdi, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), FRAME]
  omega

/-- Word `d` of the working space is apart from the working area at `sp`. -/
def Dj30 (sp base : Addr) (d : Nat) : Prop := Region.Disjoint ⟨base + BitVec.ofNat 64 d, 8⟩ ⟨sp, FRAME⟩

theorem dj30_of {C : Cfg} {s : State} {base : Addr} {Z : Nat} (hs : WS30 C s base Z) {d : Nat} (hd : d + 8 ≤ Z)
    (h : d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) : Dj30 (s.gpr .rdi) base d := by
  have hn := hs.nowrap
  have hf := hs.fbZ
  simp only [FRAME] at h hf
  rw [hs.rdi]
  have e1 : (base + BitVec.ofNat 64 d).toNat = base.toNat + d := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega), Nat.mod_eq_of_lt (by omega)]
  have e2 : (base + BitVec.ofNat 64 C.fb).toNat = base.toNat + C.fb := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := C.fb) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rcases h with h | h
  · exact Offset.disjoint_of_le (by simp only [e1, e2]; omega) (by simp only [e2, FRAME]; omega)
  · exact (Offset.disjoint_of_le (by simp only [e1, e2, FRAME]; omega) (by simp only [e1]; omega)).symm

theorem wd_frame30 {s : State} {m m' : Mem} (h : Frame [area30 s] m m') {base : Addr} {d : Nat}
    (hd : Dj30 (s.gpr .rdi) base d) : wsw m' base d = wsw m base d := by
  unfold wsw VG.Proof.Mont.word VG.Proof.Mont.off
  refine h.readW (r := ⟨base + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _) ?_ (by decide)
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact hd

/-! ## The last update -/

/-- Pieces `0 … n - 1` of the update. -/
theorem pcs_ok (U : UIn) : ∀ n, n ≤ 14 → ∀ {s : State}, Base U s → Prog U 0 s →
    WP isa (.block ((List.range n).flatMap piece)) s fun t => Base U t ∧ Prog U n t ∧ t.gpr = s.gpr ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧
      ∀ o k, k < 4 → (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → o < 2 ^ 32 → fq t o k = fq s o k
  | 0, _, s, hB, hP => WP.block_nil ⟨hB, hP, rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩
  | n + 1, hn, s, hB, hP => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    apply WP.block_append
    refine (pcs_ok U n (by omega) hB hP).mono fun t ⟨hB1, hP1, g, r, w', f⟩ => ?_
    refine (upd_step U hB1 (p := n) (by omega) hP1).mono fun t' ⟨hB2, hP2, hv⟩ =>
      ⟨hB2, hP2, hv.1.gpr.trans g, hv.1.rd.trans r, hv.1.wr.trans w', fun o k hk a b => ?_⟩
    rw [hv.2.1 o k hk a b, f o k hk a b]

/-- The last update, writing only the working area. -/
theorem fp_ok (U : UIn) {s : State} (hB : Base U s) (hP : Prog U 0 s) :
    WP isa (.block ((List.range 14).flatMap piece)) s fun t => Base U t ∧ Prog U 14 t ∧ t.gpr = s.gpr ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ Frame [area30 s] s.mem t.mem ∧
      ∀ o k, k < 4 → (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → o < 2 ^ 32 → fq t o k = fq s o k := by
  have hF : FrameOk s := hB.frame
  have hF' : FrameOk (s.withRegions (s.rd ++ s.wr) [area30 s]) :=
    ⟨area30 s, List.mem_singleton_self _, by simp only [Region.Contains, State.withRegions_gpr, area30,
      BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl], by simp only [area30, FRAME]; omega⟩
  have hs : Same s (s.withRegions (s.rd ++ s.wr) [area30 s]) := ⟨rfl, rfl, rfl, rfl⟩
  refine regionModel.wp_narrow (r := s.rd ++ s.wr) (w := [area30 s])
    (pcs_ok U 14 (le_refl _) (hB.same hs hF') (hP.same hs))
    (Covers.append_left (Covers.refl _) (Covers.right hF.covers)) hF.covers rfl (.inl rfl)
    fun t s' _ hr hw hf ⟨hB', hP', g, _, _, fqk⟩ => ?_
  have hs' : Same (regionModel.withRegions s' (s.rd ++ s.wr) [area30 s]) s' := ⟨rfl, rfl, rfl, rfl⟩
  have hw' : s'.wr = s.wr := hw
  have g' : s'.gpr = s.gpr := g
  exact ⟨hB'.same hs' (hF.of g' hw'), hP'.same hs', g', hr, hw, hf, fqk⟩

/-! ## `d`'s words -/

theorem zw_eq : ((List.range 7).map fun i => (.alu32 .xor (w i) (.reg (w i)) : Instr)) =
    [.alu32 .xor .r8 (.reg .r8), .alu32 .xor .r9 (.reg .r9), .alu32 .xor .r10 (.reg .r10),
      .alu32 .xor .r11 (.reg .r11), .alu32 .xor .r12 (.reg .r12), .alu32 .xor .r13 (.reg .r13),
      .alu32 .xor .r14 (.reg .r14)] := rfl

/-- The seven words zeroed. -/
theorem zw_ok (s : State) :
    WP isa (.block ((List.range 7).map fun i => (.alu32 .xor (w i) (.reg (w i)) : Instr))) s fun t =>
      (∀ i, i < 7 → t.gpr (w i) = 0) ∧ Keeps ltwRegs s t := by
  rw [zw_eq]
  irun [execAlu32]
  refine ⟨fun i hi => ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [w, VG.Impl.Weierstrass.X86_64.Inv52.W8]
  · simp only [ltwRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨-, h8, h9, h10, h11, h12, h13, h14⟩ := hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, h8, h9, h10, h11, h12, h13, h14,
      ↓reduceIte]

theorem val7_sum (g : Nat → Nat) :
    ((val7 g : Nat) : Int) = ∑ i ∈ Finset.range 7, (g i : Int) * 2 ^ (64 * i) := by
  have key : ∀ B : Nat, (((g 0 + B * (g 1 + B * (g 2 + B * (g 3 + B * (g 4 + B * (g 5 + B * g 6)))))) : Nat) : Int) =
      ∑ i ∈ Finset.range 7, (g i : Int) * (B : Int) ^ i := by
    intro B; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  have h := key (2 ^ 64)
  simp only [pow_mul]
  rw [val7]
  exact_mod_cast h

/-- A number's thirteen limbs, as `words_val` reads them. -/
theorem rep_sum {l : Nat → BitVec 64} {D : Int} (h : Rep30 l D) :
    ∑ j ∈ Finset.range 12, (((l j).toNat : Nat) : Int) * 2 ^ (30 * j) + limbI l 12 * 2 ^ 360 = D := by
  rw [← h.val]
  unfold val
  rw [Finset.sum_range_succ (fun j => limbI l j * (2 ^ 30) ^ j) 12,
    show (2 : Int) ^ 360 = (2 ^ 30) ^ 12 by rw [← pow_mul]]
  have e : ∀ j ∈ Finset.range 12, (((l j).toNat : Nat) : Int) * 2 ^ (30 * j) = limbI l j * (2 ^ 30) ^ j :=
    fun j hj => by rw [limbI_lt l (Finset.mem_range.mp hj), pow_mul]
  rw [Finset.sum_congr rfl e]

theorem lo32_toInt_mod (a : BitVec 64) : ((a.toNat : Nat) : Int) % 2 ^ 32 = (lo32 a).toInt % 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_bmod]
  have hb : ((((lo32 a).toNat : Nat) : Int).bmod (2 ^ 32)) % ((2 ^ 32 : Nat) : Int) =
      (((lo32 a).toNat : Nat) : Int) % ((2 ^ 32 : Nat) : Int) := Int.bmod_emod
  push_cast at hb
  rw [show (2 : Int) ^ 32 = 4294967296 by norm_num, hb]
  simp only [lo32, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  omega

/-- The words of `d`: from its limbs, modulo `2^448`. -/
theorem words_D {l : Nat → BitVec 64} {D : Int} (h : Rep30 l D) :
    (∑ i ∈ Finset.range 7, ((wordUpTo l i 13).toNat : Int) * 2 ^ (64 * i)) % 2 ^ 448 = D % 2 ^ 448 := by
  have e := words_val (a := l) (n := fun j => (l j).toNat) (X := limbI l 12)
    (fun j hj => ⟨by apply BitVec.eq_of_toNat_eq; simp, h.low j hj⟩) (by rw [limbI]; exact lo32_toInt_mod _)
    ⟨by have := h.top.1; omega, by have := h.top.2; omega⟩
  rw [rep_sum h] at e
  exact e

/-- The low limb of `F` is `F mod 2^30`. -/
theorem rep_low {l : Nat → BitVec 64} {F : Int} (h : Rep30 l F) : ((l 0).toNat : Int) = F % 2 ^ 30 := by
  rw [← h.val]
  unfold val
  rw [Finset.sum_range_succ', show ∀ x : Int, ∑ j ∈ Finset.range 12, limbI l (j + 1) * (2 ^ 30) ^ (j + 1) + x =
      x + 2 ^ 30 * ∑ j ∈ Finset.range 12, limbI l (j + 1) * (2 ^ 30) ^ j from fun x => by
    rw [Finset.mul_sum, add_comm]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring]
  rw [Int.add_mul_emod_self_left, limbI_lt l (by decide), pow_zero, mul_one]
  have := h.low 0 (by decide)
  omega

/-- `f = ±1` has its sign in bit 1 of its low limb. -/
theorem rep_sign {l : Nat → BitVec 64} {F : Int} (h : Rep30 l F) (hf : F = 1 ∨ F = -1) :
    ((l 0).toNat / 2 % 2 = 1 ↔ F = -1) := by
  have e := rep_low h
  rcases hf with rfl | rfl
  · have : (l 0).toNat = 1 := by omega
    simp [this]
  · have : (l 0).toNat = 2 ^ 30 - 1 := by omega
    simp [this]

theorem wordUpTo_congr {a b : Nat → BitVec 64} (i : Nat) : ∀ n, (∀ j < n, a j = b j) →
    wordUpTo a i n = wordUpTo b i n
  | 0, _ => rfl
  | n + 1, h => by
    rw [wordUpTo, wordUpTo, wordUpTo_congr i n fun j hj => h j (by omega), h n (by omega)]

/-- After the last update, the lanes' limbs at the frame are those `outL` gives. -/
theorem out_fq {U : UIn} {s : State} (hP : Prog U 14 s) {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 13) :
    fq s (XV + 32 * j) k = outL U k j := by
  obtain ⟨-, -, -, -, -, h1, h2⟩ := hP k hk
  unfold outL
  split
  · exact h1 j (by omega) (by omega)
  · rw [show j = 12 by omega]; exact h2 rfl

theorem val6_frame30 {s : State} {m m' : Mem} (h : Frame [area30 s] m m') {base : Addr} {C : Cfg} {Z : Nat}
    (hs : WS30 C s base Z) (hmo : C.mo + 48 ≤ Z) (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) :
    val6 (fun i => (Wb m' base C.mo i).toNat) = val6 (fun i => (Wb m base C.mo i).toNat) := by
  have e : ∀ i, i < 6 → Wb m' base C.mo i = Wb m base C.mo i := fun i hi =>
    wd_frame30 h (dj30_of hs (by omega) (by omega))
  simp only [val6, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
    e 5 (by decide)]

/-- The finish: from the last update's inputs, `±d / 2^19 mod m` to `[out]`. -/
theorem fin30_ok (C : Cfg) {U : UIn} {f g0 fh gh : BitVec 64} {sp : Addr} {m0 : Mem} {s : State} {base : Addr}
    {Z : Nat} (hs : WS30 C s base Z) (hT : T U f g0 fh gh sp m0 0 0 s) {F D : Int} (hf : Rep30 (outL U 0) F)
    (hD : Rep30 (outL U 2) D) {M : Nat} (hMv : val6 (fun i => (Wb s.mem base C.mo i).toNat) = M)
    (hDb : |D| < 31 * M) (hM0 : 0 < M) (hMo : M % 2 = 1) (hM : M < (2 ^ 64) ^ 6)
    (hmi : (wsw s.mem base C.minv).toNat * (wsw s.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z) (hout : C.out + 48 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (aout : C.out + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.out) :
    WP isa (.block (finish C)) s fun t =>
      t.gpr .rbp = s.gpr .rbp ∧ t.gpr .rbx = sl s.mem (s.gpr .rdi) SAV 64 ∧
      t.gpr .r12 = sl s.mem (s.gpr .rdi) (SAV + 8) 64 ∧ t.gpr .r13 = sl s.mem (s.gpr .rdi) (SAV + 16) 64 ∧
      t.gpr .r15 = sl s.mem (s.gpr .rdi) (SAV + 24) 64 ∧ t.gpr .rdi = s.gpr .rdi - BitVec.ofNat 64 C.fb ∧
      t.gpr .rsp = s.gpr .rsp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ x, (∀ r ∈ [area30 s], ¬ r.Contains x 1) →
        (VG.Proof.Mont.ofs base x < C.out ∨ C.out + 48 ≤ VG.Proof.Mont.ofs base x) → t.mem x = s.mem x) ∧
      VG.Proof.Mont.wordsVal t.mem base C.out 6 < M ∧
      ((F = 1 ∨ F = -1) → (M : Int) ∣ (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * 2 ^ 19 - F * D) ∧
      ((M : Int) ∣ D → VG.Proof.Mont.wordsVal t.mem base C.out 6 = 0) := by
  have hF : FrameOk s := hs.frame
  rw [finish_eq, WP.block_append_iff, WP.block_append_iff]
  refine (fp_ok U hT.1 hT.2.1).mono fun t1 ⟨_, hP1, g1, rd1, wr1, fr1, fq1⟩ => ?_
  have hs1 := hs.of (by rw [g1]) wr1
  rw [WP.block_append_iff]
  refine (zw_ok t1).mono fun t2 ⟨z2, k2⟩ => ?_
  have di2 : t2.gpr .rdi = t1.gpr .rdi := k2.1 .rdi (by decide)
  have hs2 := hs1.of di2 k2.2.2.2
  refine (ltws_ok hs2.frame (fun j => sl t2.mem (t2.gpr .rdi) (XV + 32 * j + 8 * 2) 64) (fun _ => rfl) 13
    (by decide)).mono fun t3 ⟨w3, k3⟩ => ?_
  have di3 : t3.gpr .rdi = s.gpr .rdi := by rw [k3.1 .rdi (by decide), di2, g1]
  have hs3 := hs2.of (k3.1 .rdi (by decide)) k3.2.2.2
  have m3 : t3.mem = t1.mem := by rw [k3.2.1, k2.2.1]
  have hl2 : ∀ j < 13, sl t2.mem (t2.gpr .rdi) (XV + 32 * j + 8 * 2) 64 = outL U 2 j := fun j hj => by
    rw [k2.2.1, di2, ← fq_sl t1 _ (by decide), out_fq hP1 (by decide) hj]
  rw [WP.block_append_iff]
  have hl : t3.load64 (t3.ea (fr XV)) = some (outL U 0 0) := by
    rw [load64_fr hs3.frame (by decide), m3, show t3.gpr .rdi = t1.gpr .rdi by rw [di3, g1],
      show XV = XV + 32 * 0 + 8 * 0 from rfl, ← fq_sl t1 _ (by decide), out_fq hP1 (by decide) (by decide)]
  have hW3 : (W7 t3 : Int) % (2 ^ 64) ^ 7 = D % (2 ^ 64) ^ 7 := by
    have e : ∀ i, i < 7 → (t3.gpr (w i)).toNat = (wordUpTo (outL U 2) i 13).toNat := fun i hi => by
      rw [w3 i hi, z2 i hi, wordUpTo_congr i 13 hl2]; simp
    rw [W7, val7_sum, show ((2 : Int) ^ 64) ^ 7 = 2 ^ 448 by rw [← pow_mul],
      Finset.sum_congr rfl fun i hi => by rw [e i (Finset.mem_range.mp hi)]]
    exact words_D hD
  have eM : val6 (fun i => (Wb t3.mem base C.mo i).toNat) = M := by
    rw [m3, val6_frame30 fr1 hs hmo amo, hMv]
  have eMi : wsw t3.mem base C.minv = wsw s.mem base C.minv := by
    rw [m3]; exact wd_frame30 fr1 (dj30_of hs hmi8 ami)
  have eM0 : wsw t3.mem base C.mo = wsw s.mem base C.mo := by
    rw [m3]; exact wd_frame30 fr1 (dj30_of hs (by omega) (by omega))
  refine (wtail_ok C hs3.toWSB hl hW3 eM hDb hM0 hMo hM (by rw [eMi, eM0]; exact hmi) hmo hmi8 hout).mono
    fun t6 ⟨hR, hRv, hR0, o6, g6, r6⟩ => ?_
  have hs6 := hs3.of (g6 .rdi (by decide)) (restM_wr r6)
  refine (endc_ok C hs6.frame hfb).mono fun t ⟨b2, b3, b4, b5, b7, g7, m7, rd7, wr7⟩ => ?_
  have rr : ∀ {a b : State}, restM a = restM b → a.rd = b.rd :=
    fun h => congrArg (fun x => x.2.2.2.2.2.2.2.1) h
  have di6 : t6.gpr .rdi = s.gpr .rdi := by rw [g6 .rdi (by decide), di3]
  have hz := hs.nowrap
  have hfZ := hs.fbZ
  have slk : ∀ o, XV + 32 * 13 ≤ o → o + 8 ≤ FRAME →
      sl t6.mem (t6.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64 := fun o h1 h2 => by
    have ew : ∀ m : Mem, sl m (s.gpr .rdi) o 64 = VG.Proof.Mont.word m base (C.fb + o) := fun m => by
      rw [sl, hs.rdi, Offset.add_add]
    simp only [XV, FRAME] at h1 h2
    rw [di6, ew, o6.word (d := C.fb + o) (by simp only [FRAME] at aout ⊢; omega)
      (by simp only [FRAME] at hfZ ⊢; omega), m3, ← ew]
    have q := fq1 o 0 (by decide) (.inr (by simp only [XV]; omega)) (by omega)
    rw [fq_sl _ _ (by decide), fq_sl _ _ (by decide), g1] at q
    simpa using q
  refine ⟨by rw [g7 .rbp (by decide), g6 .rbp (by decide), k3.1 .rbp (by decide), k2.1 .rbp (by decide), g1],
    by rw [b2, slk SAV (by decide) (by decide)], by rw [b3, slk (SAV + 8) (by decide) (by decide)],
    by rw [b4, slk (SAV + 16) (by decide) (by decide)], by rw [b5, slk (SAV + 24) (by decide) (by decide)],
    by rw [b7, di6], ?_, ?_, ?_, fun x hx ho => ?_, by rw [m7]; exact hR, fun h1 => ?_,
    fun hd => by rw [m7]; exact hR0 hd⟩
  · rw [g7 .rsp (by decide), g6 .rsp (by decide), k3.1 .rsp (by decide), k2.1 .rsp (by decide), g1]
  · rw [rd7, rr r6, k3.2.2.1, k2.2.2.1, rd1]
  · rw [wr7, restM_wr r6, k3.2.2.2, k2.2.2.2, wr1]
  · rw [m7, o6 x ho, m3]
    exact fr1 x hx
  · rw [m7]
    have hb' := rep_sign hf h1
    rcases h1 with rfl | rfl
    · have : ¬ (outL U 0 0).toNat / 2 % 2 = 1 := fun h => by have := hb'.mp h; omega
      simp only [this, ↓reduceIte] at hRv
      simpa using hRv
    · have : (outL U 0 0).toNat / 2 % 2 = 1 := hb'.mpr rfl
      simp only [this, ↓reduceIte] at hRv
      simpa using hRv

end VG.Proof.Weierstrass.X86_64.Inv30

namespace VG.Proof.Weierstrass.X86_64.Inv30

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv30
open VG.Impl.Weierstrass.X86_64.Inv52 (Cfg fr wsm Rot group newton w K60 CNT G0 FH GH FI GAM64 GAM128 G0B FIB U1
  Q1 V1 R1 AOLD BOLD)
open VG.Proof.Divstep52 (Regs Word run mat halfDelta Mat)
open VG.Proof.Poly1305.X86_64.Avx2 (qw)

local notation "DS" => VG.Proof.Divstep52.State
local notation "word" => VG.Proof.Divstep52.word

/-! ## The header -/

/-- The callee-saved registers, the count and two constants to the frame. -/
def hdrL (C : Cfg) : List Instr :=
  [.store (fr SAV) .rbx, .store (fr (SAV + 8)) .r12, .store (fr (SAV + 16)) .r13, .store (fr (SAV + 24)) .r15,
   .storeImm (fr CNT) (BitVec.ofNat 32 C.passes), .movImm64 .rax 0x1ffffffff, .store (fr MASK33) .rax,
   .movImm64 .rax 0x1000000000000000, .store (fr K60) .rax, .movImm64 .rax 0x4000000000000000]

theorem hdr_ok (C : Cfg) {t : State} (hF : FrameOk t) :
    WP isa (.block (hdrL C)) t fun t' => SFr [.rax] t t' ∧ t'.gpr .rax = 0x4000000000000000 ∧
      t'.mem = ((((((t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 SAV) (t.gpr .rbx)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 8)) (t.gpr .r12)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 16)) (t.gpr .r13)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 24)) (t.gpr .r15)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 CNT) ((BitVec.ofNat 32 C.passes).signExtend 64)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 MASK33) (0x1ffffffff : BitVec 64)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 K60) (0x1000000000000000 : BitVec 64) := by
  have w0 := fr_wr hF (o := SAV) (k := 8) (by decide)
  have w1 := fr_wr hF (o := SAV + 8) (k := 8) (by decide)
  have w2 := fr_wr hF (o := SAV + 16) (k := 8) (by decide)
  have w3 := fr_wr hF (o := SAV + 24) (k := 8) (by decide)
  have w4 := fr_wr hF (o := CNT) (k := 8) (by decide)
  have w5 := fr_wr hF (o := MASK33) (k := 8) (by decide)
  have w6 := fr_wr hF (o := K60) (k := 8) (by decide)
  rw [ea_fr] at w0 w1 w2 w3 w4 w5 w6
  irun [hdrL, store64_eq, ea_fr, w0, w1, w2, w3, w4, w5, w6, gpr_setMem, wr_setMem, RegUpd.wr_setReg,
    RegUpd.gpr_setReg, ne_eq, reduceCtorEq, not_false_eq_true, mem_setMem, RegUpd.mem_setReg]
  sfr

/-! ## The frame's constants -/

theorem mi64_ok (t : State) (r : Reg) (v : BitVec 64) :
    WP isa (.block [.movImm64 r v]) t fun t' => t'.gpr r = v ∧ SFr [r] t t' ∧ t'.mem = t.mem := by
  irun [RegUpd.mem_setReg]
  sfr

theorem mi32_ok (t : State) (r : Reg) (v : BitVec 32) :
    WP isa (.block [.mov32 r (.imm v)]) t fun t' => t'.gpr r = v.setWidth 64 ∧ SFr [r] t t' ∧ t'.mem = t.mem := by
  irun [RegUpd.mem_setReg]
  sfr

theorem minv_ok (C : Cfg) {t : State} {base : Addr} (hrdi : t.gpr .rdi = base + BitVec.ofNat 64 C.fb)
    (l : InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofInt 64 ((C.minv : Int) - (C.fb : Int))) 8) :
    WP isa (.block [.mov .rax (.mem (wsm C C.minv)), .alu .and .rax (.reg .rdx)]) t fun t' =>
      t'.gpr .rax = wsw t.mem base C.minv &&& t.gpr .rdx ∧ SFr [.rax] t t' ∧ t'.mem = t.mem := by
  have v : t.mem.readW (t.gpr .rdi + BitVec.ofInt 64 ((C.minv : Int) - (C.fb : Int))) 64 =
      wsw t.mem base C.minv := by rw [hrdi, wsa]
  irun [State.load64, ea_wsm, l, v, RegUpd.mem_setReg, RegUpd.mem_arithFlags]
  sfr

/-- Code that writes only the working area, run with only it to write. -/
theorem narrow30 {c : List Instr} (hn : ((.block c : VG.Prog isa)).noFrames = true) {s : State} (hF : FrameOk s)
    {P Q : State → Prop} (h : WP isa (.block c) (s.withRegions (s.rd ++ s.wr) [area30 s]) P)
    (hPQ : ∀ s', P (regionModel.withRegions s' (s.rd ++ s.wr) [area30 s]) → Q s') :
    WP isa (.block c) s fun s' => Q s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ Frame [area30 s] s.mem s'.mem :=
  regionModel.wp_narrow (r := s.rd ++ s.wr) (w := [area30 s]) h
    (Covers.append_left (Covers.refl _) (Covers.right hF.covers)) hF.covers hn (.inl rfl)
    fun _ s' _ hr hw hf hP => ⟨hPQ s' hP, hr, hw, hf⟩

theorem frameOk_narrow (s : State) : FrameOk (s.withRegions (s.rd ++ s.wr) [area30 s]) :=
  ⟨area30 s, List.mem_singleton_self _, by simp only [Region.Contains, State.withRegions_gpr, area30,
    BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl], by simp only [area30, FRAME]; omega⟩

theorem fq_keep {t t' : State} (hm : t'.mem = t.mem) (hd : t'.gpr .rdi = t.gpr .rdi) (o k : Nat) :
    fq t' o k = fq t o k := by simp only [fq, hm, hd]

/-- The first constants: `2^62`, `2^62 - 2^32`, the mask (and in lanes 2, 3 only). -/
def cstA : List Instr :=
  bcast .rax BIASV false ++ ([.movImm64 .rax 0x3fffffff00000000] ++ (bcast .rax NEXTB false ++
    ([.mov32 .rdx (.imm 0x3fffffff)] ++ (bcast .rdx MASKV false ++ bcast .rdx MASKDE true))))

theorem cstA_ok {t : State} (hF : FrameOk t) (hrax : t.gpr .rax = 0x4000000000000000) :
    WP isa (.block cstA) t fun t' => (∀ k, k < 4 → fq t' BIASV k = 0x4000000000000000 ∧
      fq t' NEXTB k = 0x3fffffff00000000 ∧ fq t' MASKV k = 0x3fffffff ∧
      fq t' MASKDE k = (if k < 2 then 0 else 0x3fffffff)) ∧ t'.gpr .rdx = 0x3fffffff ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t'.gpr r = t.gpr r) ∧ t'.wr = t.wr ∧
      ∀ o k, k < 4 → (o + 32 ≤ BIASV ∨ MASKDE + 32 ≤ o) → o < 2 ^ 32 → fq t' o k = fq t o k := by
  unfold cstA
  rw [WP.block_append_iff]
  refine (bcast_ok t hF .rax (d := BIASV) (by decide) false).mono fun t1 ⟨k1, h1⟩ => ?_
  have hF1 : FrameOk t1 := hF.of k1.gpr k1.wr
  rw [WP.block_append_iff]
  refine (mi64_ok t1 .rax 0x3fffffff00000000).mono fun t2 ⟨a2, k2, m2⟩ => ?_
  have hF2 : FrameOk t2 := hF1.of_rdi (k2.1 _ (by decide)) k2.2.2.2.2
  rw [WP.block_append_iff]
  refine (bcast_ok t2 hF2 .rax (d := NEXTB) (by decide) false).mono fun t3 ⟨k3, h3⟩ => ?_
  have hF3 : FrameOk t3 := hF2.of k3.gpr k3.wr
  rw [WP.block_append_iff]
  refine (mi32_ok t3 .rdx 0x3fffffff).mono fun t4 ⟨a4, k4, m4⟩ => ?_
  have hF4 : FrameOk t4 := hF3.of_rdi (k4.1 _ (by decide)) k4.2.2.2.2
  rw [WP.block_append_iff]
  refine (bcast_ok t4 hF4 .rdx (d := MASKV) (by decide) false).mono fun t5 ⟨k5, h5⟩ => ?_
  have hF5 : FrameOk t5 := hF4.of k5.gpr k5.wr
  refine (bcast_ok t5 hF5 .rdx (d := MASKDE) (by decide) true).mono fun t6 ⟨k6, h6⟩ => ?_
  have f2 : ∀ o k, fq t2 o k = fq t1 o k := fq_keep m2 (k2.1 _ (by decide))
  have f4 : ∀ o k, fq t4 o k = fq t3 o k := fq_keep m4 (k4.1 _ (by decide))
  have r4 : t4.gpr .rdx = 0x3fffffff := by rw [a4]; rfl
  refine ⟨fun k hk => ⟨?_, ?_, ?_, ?_⟩, by rw [k6.gpr, k5.gpr, r4], fun r a b => ?_, ?_, fun o k hk p q => ?_⟩
  · rw [(h6 k hk).2.1 _ (by decide) (by decide), (h5 k hk).2.1 _ (by decide) (by decide), f4,
      (h3 k hk).2.1 _ (by decide) (by decide), f2, (h1 k hk).1, hrax]; rfl
  · rw [(h6 k hk).2.1 _ (by decide) (by decide), (h5 k hk).2.1 _ (by decide) (by decide), f4,
      (h3 k hk).1, a2]; rfl
  · rw [(h6 k hk).2.1 _ (by decide) (by decide), (h5 k hk).1, r4]; rfl
  · rw [(h6 k hk).1, k5.gpr, r4]
    by_cases h2 : k < 2 <;> simp [h2]
  · rw [k6.gpr, k5.gpr, k4.1 r (by simpa using b), k3.gpr, k2.1 r (by simpa using a), k1.gpr]
  · rw [k6.wr, k5.wr, k4.2.2.2.2, k3.wr, k2.2.2.2.2, k1.wr]
  · simp only [BIASV, MASKDE] at p
    rw [(h6 k hk).2.1 _ (by simp only [MASKDE]; omega) q, (h5 k hk).2.1 _ (by simp only [MASKV]; omega) q, f4,
      (h3 k hk).2.1 _ (by simp only [NEXTB]; omega) q, f2, (h1 k hk).2.1 _ (by simp only [BIASV]; omega) q]

/-- `-1/m mod 2^30` in lanes 2 and 3, and the mask into `MASK`. -/
def cstB (C : Cfg) : List Instr :=
  [.mov .rax (.mem (wsm C C.minv)), .alu .and .rax (.reg .rdx)] ++ (bcast .rax INVDE true ++ [vload MASK (fr MASKV)])

theorem fq_vload {t : State} (o k : Nat) : qword256 (t.mem.readW (t.ea (fr o)) 256) k = fq t o k := by
  rw [ea_fr]; rfl

theorem cstB_ok (C : Cfg) {t : State} {base : Addr} (hrdi : t.gpr .rdi = base + BitVec.ofNat 64 C.fb)
    (hin : InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofInt 64 ((C.minv : Int) - (C.fb : Int))) 8) (hF : FrameOk t)
    (hrdx : t.gpr .rdx = 0x3fffffff) (hmv : ∀ k, k < 4 → fq t MASKV k = 0x3fffffff) :
    WP isa (.block (cstB C)) t fun t' => (∀ k, k < 4 →
      fq t' INVDE k = (if k < 2 then 0 else wsw t.mem base C.minv &&& 0x3fffffff) ∧
      qw t' MASK k = 0x3fffffff) ∧ (∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧ t'.wr = t.wr ∧
      ∀ o k, k < 4 → (o + 32 ≤ INVDE ∨ INVDE + 32 ≤ o) → o < 2 ^ 32 → fq t' o k = fq t o k := by
  unfold cstB
  rw [WP.block_append_iff]
  refine (minv_ok C hrdi hin).mono fun t1 ⟨a1, k1, m1⟩ => ?_
  have hF1 : FrameOk t1 := hF.of_rdi (k1.1 _ (by decide)) k1.2.2.2.2
  have f1 : ∀ o k, fq t1 o k = fq t o k := fq_keep m1 (k1.1 _ (by decide))
  rw [WP.block_append_iff]
  refine (bcast_ok t1 hF1 .rax (d := INVDE) (by decide) true).mono fun t2 ⟨k2, h2⟩ => ?_
  have hF2 : FrameOk t2 := hF1.of k2.gpr k2.wr
  refine wp_ex (ex_load t2 MASK (fr MASKV) (fr_rw hF2 (by decide))) fun t3 v3 => WP.block_nil ?_
  refine ⟨fun k hk => ⟨?_, ?_⟩, fun r hr => ?_, ?_, fun o k hk p q => ?_⟩
  · rw [fq_keep v3.keep.mem (by rw [v3.keep.gpr]) .., (h2 k hk).1, a1, hrdx]
    by_cases h : k < 2 <;> simp [h]
  · rw [v3.qw_eq _ hk, ite_eq_left rfl, fq_vload, (h2 k hk).2.1 _ (by decide) (by decide), f1, hmv k hk]
  · rw [v3.keep.gpr, k2.gpr, k1.1 r (by simpa using hr)]
  · rw [v3.keep.wr, k2.wr, k1.2.2.2.2]
  · rw [fq_keep v3.keep.mem (by rw [v3.keep.gpr]) .., (h2 k hk).2.1 _ p q, f1]

/-- The identity, scaled to `2^60`: `lo = 0`, `hi = 2^30` (and `hi' = 0`). -/
def idL : List Instr :=
  [vbin .vpxor LO0 LO0 LO0, vbin .vpxor LO1 LO1 LO1, vbin .vpxor HI1 HI1 HI1] ++
    ([.mov32 .rax (.imm 0x40000000)] ++ [.vop (.vmovq HI0 .rax), .vop (.vpbroadcastq .l256 HI0 HI0)])

set_option linter.unusedSimpArgs false in
theorem id_ok (t : State) :
    WP isa (.block idL) t fun t' => (∀ k, k < 4 → qw t' LO0 k = 0 ∧ qw t' LO1 k = 0 ∧ qw t' HI0 k = 0x40000000 ∧
      qw t' HI1 k = 0) ∧ (∀ r k, k < 4 → r ≠ LO0 → r ≠ LO1 → r ≠ HI0 → r ≠ HI1 → qw t' r k = qw t r k) ∧
      (∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧ t'.mem = t.mem ∧ t'.wr = t.wr ∧ t'.rd = t.rd := by
  unfold idL
  rw [WP.block_append_iff]
  refine wp_vs (vs_xor_self t LO0 LO0) fun t1 v1 => ?_
  refine wp_vs (vs_xor_self t1 LO1 LO1) fun t2 v2 => ?_
  refine wp_vs (vs_xor_self t2 HI1 HI1) fun t3 v3 => WP.block_nil ?_
  rw [WP.block_append_iff]
  refine (mi32_ok t3 .rax 0x40000000).mono fun t4 ⟨a4, k4, m4⟩ => ?_
  refine wp_vs128 (vs128_movq t4 HI0 .rax) fun t5 v5 => ?_
  refine wp_vs (vs_bcq t5 HI0 HI0) fun t6 v6 => WP.block_nil ?_
  have q4 : ∀ r k, qw t4 r k = qw t3 r k := fun r k => by simp only [qw, State.lane, k4.2.1, k4.2.2.1]
  refine ⟨fun k hk => ⟨?_, ?_, ?_, ?_⟩, fun r k hk a b c d => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · simp only [v6.qw_eq _ hk, v5.qw_eq _ hk, q4, v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, LO0, HI0, HI1, LO1]
    simp
  · simp only [v6.qw_eq _ hk, v5.qw_eq _ hk, q4, v3.qw_eq _ hk, v2.qw_eq _ hk, LO0, HI0, HI1, LO1]
    simp
  · rw [v6.qw_eq _ hk, ite_eq_left rfl, v5.qw_eq _ (by decide), ite_eq_left rfl, ite_eq_left (by decide), a4]
    rfl
  · simp only [v6.qw_eq _ hk, v5.qw_eq _ hk, q4, v3.qw_eq _ hk, LO0, HI0, HI1, LO1]
    simp
  · rw [v6.qw_eq _ hk, ite_eq_right c, v5.qw_eq _ hk, ite_eq_right c, q4, v3.qw_eq _ hk, ite_eq_right d,
      v2.qw_eq _ hk, ite_eq_right b, v1.qw_eq _ hk, ite_eq_right a]
  · rw [v6.keep.gpr, v5.keep.gpr, k4.1 r (by simpa using hr), v3.keep.gpr, v2.keep.gpr, v1.keep.gpr]
  · rw [v6.keep.mem, v5.keep.mem, m4, v3.keep.mem, v2.keep.mem, v1.keep.mem]
  · rw [v6.keep.wr, v5.keep.wr, k4.2.2.2.2, v3.keep.wr, v2.keep.wr, v1.keep.wr]
  · rw [v6.keep.rd, v5.keep.rd, k4.2.2.2.1, v3.keep.rd, v2.keep.rd, v1.keep.rd]

/-! ## The second group's start -/

/-- The low 32 bits' low `k` bits, as `and r32, imm` leaves them. -/
abbrev lo32m (x : BitVec 64) (c : BitVec 32) : BitVec 64 := (x.setWidth 32 &&& c).setWidth 64

def gA1 (C : Cfg) : List Instr :=
  [.mov .rax (.mem (wsm C C.mo)), .mov .rdx (.mem (wsm C C.x)), .mov .r12 (.reg .rax),
    .alu32 .and .r12 (.imm 0x3ffffff)]

theorem gA1_ok (C : Cfg) {t : State} {base : Addr} {Z : Nat} (hs : WSB C t base Z)
    (hmo : C.mo + 8 ≤ Z) (hx : C.x + 8 ≤ Z) :
    WP isa (.block (gA1 C)) t fun t' => t'.gpr .rax = wsw t.mem base C.mo ∧
      t'.gpr .rdx = wsw t.mem base C.x ∧ t'.gpr .r12 = lo32m (wsw t.mem base C.mo) 0x3ffffff ∧
      t'.mem = t.mem ∧ SFr [.rax, .rdx, .r12] t t' := by
  have l0 := ws_rw hs hmo
  have l1 := ws_rw hs hx
  have v0 := wsv hs t.mem C.mo
  have v1 := wsv hs t.mem C.x
  irun [gA1, State.load64, ea_wsm, l0, l1, v0, v1, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, execAlu32,
    RegUpd.mem_setReg, RegUpd.mem_arithFlags]
  sfr

/-- The first Newton value, `f` in `r12`. -/
theorem nwA0_ok (s : State) :
    WP isa (.block [.lea .r13 { base := .r12, index := some .r12, scale := 2 }, .alu .xor .r13 (.imm 2)]) s
      fun s' => s'.gpr .r13 = Inv52.xi (s.gpr .r12) 0 ∧ s'.mem = s.mem ∧ SFr [.r13] s s' := by
  irun [Inv52.ea_idx, Inv52.xi, Inv52.x0, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

/-- A Newton step, `f` in `r12`. -/
theorem nwA1_ok (s : State) :
    WP isa (.block [.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14]) s
      fun s' => s'.gpr .r13 = Inv52.nstep (s.gpr .r12) (s.gpr .r13) ∧ s'.mem = s.mem ∧ SFr [.r13, .r14] s s' := by
  irun [execImul, execNeg, imul_lo, Inv52.nstep, RegUpd.mem_setReg, RegUpd.mem_setFlags, RegUpd.mem_arithFlags]
  sfr

theorem newton_flat : (newton .r12 .r13 .r14).flatten =
    ([.lea .r13 { base := .r12, index := some .r12, scale := 2 }, .alu .xor .r13 (.imm 2)] : List Instr) ++
    (([.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14] : List Instr) ++
    (([.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14] : List Instr) ++
    [.mov .r14 (.reg .r12), .imul .r14 .r13, .neg .r14, .alu .add .r14 (.imm 2), .imul .r13 .r14])) := rfl

/-- `f₀⁻¹` from `r12` into `r13`. -/
theorem newtonA_ok (s : State) :
    WP isa (.block (newton .r12 .r13 .r14).flatten) s
      fun s' => s'.gpr .r13 = Inv52.fiW (s.gpr .r12) ∧ s'.mem = s.mem ∧ SFr [.r13, .r14] s s' := by
  rw [newton_flat, WP.block_append_iff]
  refine (nwA0_ok s).mono fun s1 ⟨a1, m1, k1⟩ => ?_
  rw [WP.block_append_iff]
  refine (nwA1_ok s1).mono fun s2 ⟨a2, m2, k2⟩ => ?_
  rw [WP.block_append_iff]
  refine (nwA1_ok s2).mono fun s3 ⟨a3, m3, k3⟩ => ?_
  refine (nwA1_ok s3).mono fun s4 ⟨a4, m4, k4⟩ => ?_
  have g12 : ∀ u v : State, SFr [.r13, .r14] u v → v.gpr .r12 = u.gpr .r12 := fun u v h => h.1 _ (by decide)
  refine ⟨?_, by rw [m4, m3, m2, m1], ?_⟩
  · rw [a4, a3, a2, a1, g12 _ _ k3, g12 _ _ k2, k1.1 _ (by decide)]; rfl
  · exact ⟨fun r hr => by
      have h1 : r ∉ [Reg.r13] := fun h => hr (by simp at h; simp [h])
      rw [k4.1 r hr, k3.1 r hr, k2.1 r hr, k1.1 r h1],
      by rw [k4.2.1, k3.2.1, k2.2.1, k1.2.1], by rw [k4.2.2.1, k3.2.2.1, k2.2.2.1, k1.2.2.1],
      by rw [k4.2.2.2.1, k3.2.2.2.1, k2.2.2.2.1, k1.2.2.2.1], by rw [k4.2.2.2.2, k3.2.2.2.2, k2.2.2.2.2, k1.2.2.2.2]⟩

def gA2 : List Instr :=
  [.store (fr FI) .r13, .mov .r14 (.reg .r12), .shift .shl .r14 6, .store (fr AOLD) .r14,
    .mov .r14 (.reg .rdx), .alu32 .and .r14 (.imm 0x3ffffff), .store (fr G0) .r14, .shift .shl .r14 7]

theorem gA2_ok {t : State} (hF : FrameOk t) :
    WP isa (.block gA2) t fun t' => t'.gpr .r14 = lo32m (t.gpr .rdx) 0x3ffffff <<< 7 ∧
      t'.mem = ((t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 FI) (t.gpr .r13)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 AOLD) (t.gpr .r12 <<< 6)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 G0) (lo32m (t.gpr .rdx) 0x3ffffff) ∧ SFr [.r14] t t' := by
  have w0 := fr_wr hF (o := FI) (k := 8) (by decide)
  have w1 := fr_wr hF (o := AOLD) (k := 8) (by decide)
  have w2 := fr_wr hF (o := G0) (k := 8) (by decide)
  have h6 : 1 ≤ 6 ∧ 6 ≤ 63 := by decide
  have h7 : 1 ≤ 7 ∧ 7 ≤ 63 := by decide
  rw [ea_fr] at w0 w1 w2
  irun [gA2, store64_eq, ea_fr, w0, w1, w2, h6, h7, gpr_setMem, wr_setMem, RegUpd.wr_setReg, RegUpd.wr_arithFlags,
    RegUpd.wr_setFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, execAlu32, mem_setMem,
    RegUpd.mem_setReg, RegUpd.mem_arithFlags, RegUpd.mem_setFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  sfr

/-- `B`: `128 g₀ ∨ 2^60` to its slot. -/
theorem gB_ok {t : State} (hF : FrameOk t) :
    WP isa (.block [.alu .or .r14 (.mem (fr K60)), .store (fr BOLD) .r14]) t fun t' =>
      t'.gpr .r14 = t.gpr .r14 ||| sl t.mem (t.gpr .rdi) K60 64 ∧
      t'.mem = t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 BOLD) (t.gpr .r14 ||| sl t.mem (t.gpr .rdi) K60 64) ∧
      SFr [.r14] t t' := by
  have w0 := fr_wr hF (o := BOLD) (k := 8) (by decide)
  rw [ea_fr] at w0
  have hl : t.load64 (t.gpr .rdi + BitVec.ofNat 64 K60) = some (sl t.mem (t.gpr .rdi) K60 64) := by
    rw [← ea_fr]; exact load64_fr hF (by decide)
  irun [hl, store64_eq, ea_fr, w0, gpr_setMem, wr_setMem, RegUpd.wr_setReg,
    RegUpd.wr_arithFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, mem_setMem, RegUpd.mem_setReg,
    RegUpd.mem_arithFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  sfr

/-- Bits 26 to 89 of a number from its words `d`, `d + 8`, the low one in `r`, to slot `o`. -/
theorem gC_ok (C : Cfg) {t : State} {base : Addr} {Z : Nat} (hs : WSB C t base Z) (hF : FrameOk t)
    {d : Nat} (hd : d + 16 ≤ Z) (r : Reg) (hr : r ≠ .r14) {o : Nat} (ho : o + 8 ≤ FRAME) :
    WP isa (.block [.mov .r14 (.mem (wsm C (d + 8))), .shld .r14 r 38, .store (fr o) .r14]) t fun t' =>
      t'.mem = t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 o)
        (wsw t.mem base (d + 8) <<< 38 ||| t.gpr r >>> 26) ∧ SFr [.r14] t t' := by
  have w0 := fr_wr hF ho
  rw [ea_fr] at w0
  have l0 := ws_rw hs (o := d + 8) (by omega)
  have v0 := wsv hs t.mem (d + 8)
  irun [State.load64, ea_wsm, l0, v0, store64_eq, ea_fr, w0, gpr_setMem, wr_setMem, RegUpd.wr_setReg,
    RegUpd.wr_arithFlags, RegUpd.wr_setFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags,
    mem_setMem, RegUpd.mem_setReg, RegUpd.mem_arithFlags, RegUpd.mem_setFlags, ne_eq, reduceCtorEq,
    not_false_eq_true, execShld, hr]
  sfr

def gE : List Instr :=
  [.mov .r15 (.reg .rax), .alu32 .and .r15 (.imm 0x1ffffff), .mov .r9 (.reg .r15), .shift .shl .r9 6,
    .mov .r14 (.reg .rdx), .alu32 .and .r14 (.imm 0x1ffffff), .store (fr G0B) .r14, .shift .shl .r14 7]

theorem gE_ok {t : State} (hF : FrameOk t) :
    WP isa (.block gE) t fun t' => t'.gpr .r15 = lo32m (t.gpr .rax) 0x1ffffff ∧
      t'.gpr .r9 = lo32m (t.gpr .rax) 0x1ffffff <<< 6 ∧ t'.gpr .r14 = lo32m (t.gpr .rdx) 0x1ffffff <<< 7 ∧
      t'.mem = t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 G0B) (lo32m (t.gpr .rdx) 0x1ffffff) ∧
      SFr [.r15, .r9, .r14] t t' := by
  have w0 := fr_wr hF (o := G0B) (k := 8) (by decide)
  have h6 : 1 ≤ 6 ∧ 6 ≤ 63 := by decide
  have h7 : 1 ≤ 7 ∧ 7 ≤ 63 := by decide
  rw [ea_fr] at w0
  irun [gE, store64_eq, ea_fr, w0, h6, h7, gpr_setMem, wr_setMem, RegUpd.wr_setReg, RegUpd.wr_arithFlags,
    RegUpd.wr_setFlags, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, execAlu32, mem_setMem,
    RegUpd.mem_setReg, RegUpd.mem_arithFlags, RegUpd.mem_setFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  sfr

def gF : List Instr :=
  [.alu .or .r14 (.mem (fr K60)), .mov .rcx (.reg .r14), .alu32 .xor .rdx (.reg .rdx), .alu32 .xor .r13 (.reg .r13),
    .mov32 .r14 (.imm 0x4000000), .alu32 .xor .r10 (.reg .r10)]

theorem gF_ok {t : State} (hF : FrameOk t) :
    WP isa (.block gF) t fun t' => t'.gpr .rcx = t.gpr .r14 ||| sl t.mem (t.gpr .rdi) K60 64 ∧
      t'.gpr .rdx = 0 ∧ t'.gpr .r13 = 0 ∧ t'.gpr .r14 = 0x4000000 ∧ t'.gpr .r10 = 0 ∧ t'.mem = t.mem ∧
      SFr [.r14, .rcx, .rdx, .r13, .r10] t t' := by
  have hl : t.load64 (t.gpr .rdi + BitVec.ofNat 64 K60) = some (sl t.mem (t.gpr .rdi) K60 64) := by
    rw [← ea_fr]; exact load64_fr hF (by decide)
  irun [gF, hl, ea_fr, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, execAlu32, RegUpd.mem_setReg,
    RegUpd.mem_arithFlags, ne_eq, reduceCtorEq, not_false_eq_true]
  refine ⟨by simp, by simp, rfl, by simp, ?_⟩
  sfr

/-! ## The update's state, as if its first pieces had run under the identity -/

def vL : List Instr :=
  [vbin .vpxor T0 T0 T0, vbin .vpxor T1 T1 T1,
    vload PP (fr (XV + 32 * (KF - 2))), vshift .psllq PP PP 30, vbinM .vpaddq PP PP (fr (XV + 32 * (KF - 3))),
    vbinM .vpaddq SUM PP (fr BIASV),
    vload PP (fr (XV + 32 * (KF - 1))), vshift .psllq PP PP 30, vbinM .vpaddq NXT PP (fr NEXTB)]

set_option linter.unusedSimpArgs false in
theorem v_ok {t : State} (hF : FrameOk t) :
    WP isa (.block vL) t fun t' => (∀ k, k < 4 → qw t' T0 k = 0 ∧ qw t' T1 k = 0 ∧
      qw t' SUM k = (fq t (XV + 32 * 6) k <<< 30 + fq t (XV + 32 * 5) k) + fq t BIASV k ∧
      qw t' NXT k = fq t (XV + 32 * 7) k <<< 30 + fq t NEXTB k) ∧
      (∀ r k, k < 4 → r ≠ T0 → r ≠ T1 → r ≠ PP → r ≠ SUM → r ≠ NXT → qw t' r k = qw t r k) ∧ VKeep t t' := by
  unfold vL
  refine wp_vs (vs_xor_self t T0 T0) fun t1 v1 => ?_
  refine wp_vs (vs_xor_self t1 T1 T1) fun t2 v2 => ?_
  have k2 := v1.keep.trans v2.keep
  have hF2 : FrameOk t2 := hF.of k2.gpr k2.wr
  refine wp_ex (ex_load t2 PP _ (fr_rw hF2 (by decide))) fun t3 v3 => ?_
  have hF3 : FrameOk t3 := hF2.of v3.keep.gpr v3.keep.wr
  refine wp_vs (vs_sllq t3 PP PP (n := 30) (by decide)) fun t4 v4 => ?_
  have hF4 : FrameOk t4 := hF3.of v4.keep.gpr v4.keep.wr
  refine wp_ex (ex_binM t4 .vpaddq PP PP _ add_lane (fr_rw hF4 (by decide))) fun t5 v5 => ?_
  have hF5 : FrameOk t5 := hF4.of v5.keep.gpr v5.keep.wr
  refine wp_ex (ex_binM t5 .vpaddq SUM PP _ add_lane (fr_rw hF5 (by decide))) fun t6 v6 => ?_
  have hF6 : FrameOk t6 := hF5.of v6.keep.gpr v6.keep.wr
  refine wp_ex (ex_load t6 PP _ (fr_rw hF6 (by decide))) fun t7 v7 => ?_
  have hF7 : FrameOk t7 := hF6.of v7.keep.gpr v7.keep.wr
  refine wp_vs (vs_sllq t7 PP PP (n := 30) (by decide)) fun t8 v8 => ?_
  have hF8 : FrameOk t8 := hF7.of v8.keep.gpr v8.keep.wr
  refine wp_ex (ex_binM t8 .vpaddq NXT PP _ add_lane (fr_rw hF8 (by decide))) fun t9 v9 => WP.block_nil ?_
  have kk := k2.trans (v3.keep.trans (v4.keep.trans (v5.keep.trans (v6.keep.trans (v7.keep.trans
    (v8.keep.trans v9.keep))))))
  have fqs : ∀ (u : State), VKeep t u → ∀ o k, qword256 (u.mem.readW (u.ea (fr o)) 256) k = fq t o k :=
    fun u h o k => by rw [fq_vload, fq_keep h.mem (by rw [h.gpr])]
  have q4 := k2.trans (v3.keep.trans v4.keep)
  have q5 := q4.trans v5.keep
  have q8 := q5.trans (v6.keep.trans (v7.keep.trans v8.keep))
  have q6 := q5.trans v6.keep
  refine ⟨fun k hk => ?_, fun r k hk a b c d e => ?_, kk⟩
  · simp only [v9.qw_eq _ hk, v8.qw_eq _ hk, v7.qw_eq _ hk, v6.qw_eq _ hk, v5.qw_eq _ hk, v4.qw_eq _ hk,
      v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, T0, T1, PP, SUM, NXT, reduceCtorEq, ↓reduceIte, fqs t2 k2,
      fqs t4 q4, fqs t5 q5, fqs t6 q6, fqs t8 q8, KF, Nat.reduceSub, true_and]
    exact ⟨rfl, rfl⟩
  · simp only [v9.qw_eq _ hk, v8.qw_eq _ hk, v7.qw_eq _ hk, v6.qw_eq _ hk, v5.qw_eq _ hk, v4.qw_eq _ hk,
      v3.qw_eq _ hk, v2.qw_eq _ hk, v1.qw_eq _ hk, ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right d,
      ite_eq_right e]

/-! ## The first update, the identity -/

theorem lo32_zero : lo32 (0 : BitVec 64) = BitVec.ofInt 32 0 := by decide
theorem lo32_hi30 : lo32 (0x40000000 : BitVec 64) = BitVec.ofInt 32 (2 ^ 30) := by decide

theorem rep_s32 {l : Nat → BitVec 64} {X : Int} (h : Rep30 l X) {j : Nat} (hj : j < 13) :
    -2 ^ 31 ≤ limbI l j ∧ limbI l j < 2 ^ 31 := by
  rcases Nat.lt_or_ge j 12 with h' | h'
  · rw [limbI_lt l h']; have := h.low j h'; omega
  · obtain rfl : j = 12 := by omega
    have := h.top; omega

/-- A lane under the identity: no factors `t`, columns `2^30 x_{q+1} + x_q`, its limbs kept. -/
theorem ident_lane (U : UIn) {k : Nat} {X X' Mv : Int} (hX : Rep30 (fun j => U.X j k) X)
    (hX' : Rep30 (fun j => U.X j (k ^^^ 1)) X') (hM : RepM (fun j => U.M j k) Mv) (hLO : U.LO k = 0)
    (hLO' : U.LO' k = 0) (hHI : U.HI k = 0x40000000) (hHI' : U.HI' k = 0)
    {inv : Int} (hinv : U.inv k = wd inv) (hi : 0 ≤ inv ∧ inv < 2 ^ 30)
    (hmde : U.mde k = wd 0 ∨ U.mde k = wd (2 ^ 30 - 1)) :
    U.t0 k = 0 ∧ U.t1 k = 0 ∧
      (∀ j, j < 11 → (U.W k).sum (j + 2) = wd (2 ^ 30 * limbI (fun j => U.X j k) (j + 1) +
        limbI (fun j => U.X j k) j + 2 ^ 62)) ∧
      (∀ p, p < 13 → (U.W k).nxt p = wd (2 ^ 30 * limbI (fun j => U.X j k) p + (2 ^ 62 - 2 ^ 32))) ∧
      (∀ j, j < 11 → (U.W k).sum (j + 2) &&& wd (2 ^ 30 - 1) = U.X j k) := by
  set x := limbI (fun j => U.X j k) with hx
  have s32 : ∀ j, j < 13 → -2 ^ 31 ≤ x j ∧ x j < 2 ^ 31 := fun j hj => rep_s32 hX hj
  have s32' : ∀ j, j < 13 → -2 ^ 31 ≤ limbI (fun j => U.X j (k ^^^ 1)) j ∧
      limbI (fun j => U.X j (k ^^^ 1)) j < 2 ^ 31 := fun j hj => rep_s32 hX' hj
  have z0 : ∀ j, j < 13 → mulS (U.X j k) (U.LO k) = 0 := fun j hj => by
    rw [hLO, mulS_of (lo32_limbI hX.low hj) lo32_zero (s32 j hj) (by norm_num), mul_zero]; rfl
  have z1 : ∀ j, j < 13 → mulS (U.X j (k ^^^ 1)) (U.LO' k) = 0 := fun j hj => by
    rw [hLO', mulS_of (lo32_limbI hX'.low hj) lo32_zero (s32' j hj) (by norm_num), mul_zero]; rfl
  have nx : ∀ p, p < 13 → (U.W k).nxt p = wd (2 ^ 30 * x p + (2 ^ 62 - 2 ^ 32)) := fun p hp => by
    rw [W_nxt, hHI, hHI', mulS_of (lo32_limbI hX.low hp) lo32_hi30 (s32 p hp) (by norm_num),
      mulS_of (lo32_limbI hX'.low hp) lo32_zero (s32' p hp) (by norm_num), add_wd, add_wd]
    congr 1; ring
  have mz : ∀ y, mulS 0 y = 0 := fun y => by simp [mulS, lo32]
  have tw : ∀ q : Int, (2 : Int) ^ 30 ∣ q → mulU (wd (q + 2 ^ 62)) (U.inv k) &&& U.mde k = 0 := by
    intro q hq
    rw [hinv]
    rcases hmde with h | h <;> rw [h]
    · exact t_word0
    · rw [t_word hi]
      have d1 : (2 : Int) ^ 30 ∣ (q + 2 ^ 62) % 2 ^ 32 := by
        rw [Int.emod_def]
        exact dvd_sub (dvd_add hq ⟨2 ^ 32, by norm_num⟩) (dvd_mul_of_dvd_left ⟨4, by norm_num⟩ _)
      rw [Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left d1 _)]; rfl
  have t0 : U.t0 k = 0 := by
    show mulU ((U.W0 k).pp 0 + wd (2 ^ 62)) (U.inv k) &&& U.mde k = 0
    rw [W_pp0', z0 0 (by decide), z1 0 (by decide)]
    simp only [show (0 : BitVec 64) = wd 0 from rfl, add_wd]
    rw [show (0 : Int) + 0 + 2 ^ 62 = 0 + 2 ^ 62 by ring]
    exact tw 0 (dvd_zero _)
  have t1 : U.t1 k = 0 := by
    rw [t1_eq, W_sum0, W_pp0, W_pp1, z0 0 (by decide), z1 0 (by decide), z0 1 (by decide), z1 1 (by decide), t0,
      mz, mz, nx 0 (by decide)]
    simp only [show (0 : BitVec 64) = wd 0 from rfl, add_wd]
    rw [shr_wd (by norm_num) (by norm_num), add_wd,
      show (0 + 0 + 2 ^ 62 + 0 : Int) / 2 ^ 30 + (0 + 0 + 0 + (2 ^ 30 * x 0 + (2 ^ 62 - 2 ^ 32))) =
        2 ^ 30 * x 0 + 2 ^ 62 by norm_num; ring]
    exact tw _ ⟨x 0, rfl⟩
  have lim : ∀ (l : Nat → BitVec 64), (∀ j < 12, (l j).toNat < 2 ^ 30) →
      ∀ j < 12, 0 ≤ limbI l j ∧ limbI l j < 2 ^ 30 := fun l hl j hj => by
    rw [limbI_lt _ hj]; have := hl j hj; omega
  have hl0 : lo32 (U.LO k) = BitVec.ofInt 32 0 := by rw [hLO]; exact lo32_zero
  have hl1 : lo32 (U.LO' k) = BitVec.ofInt 32 0 := by rw [hLO']; exact lo32_zero
  have hh0 : lo32 (U.HI k) = BitVec.ofInt 32 (2 ^ 30) := by rw [hHI]; exact lo32_hi30
  have hh1 : lo32 (U.HI' k) = BitVec.ofInt 32 0 := by rw [hHI']; exact lo32_zero
  have ht0 : lo32 (U.t0 k) = BitVec.ofInt 32 0 := by rw [t0]; exact lo32_zero
  have ht1 : lo32 (U.t1 k) = BitVec.ofInt 32 0 := by rw [t1]; exact lo32_zero
  let L : LIn := ⟨x, limbI (fun j => U.X j (k ^^^ 1)), limbI (fun j => U.M j k), 0, 0, 2 ^ 30, 0, 0, 0⟩
  have hO : (U.W k).Of L := ⟨fun j hj => lo32_limbI hX.low hj, fun j hj => lo32_limbI hX'.low hj,
    fun j hj => lo32_limbI hM.low hj, hl0, hl1, hh0, hh1, ht0, ht1⟩
  have hs : L.Small := ⟨lim (fun j => U.X j k) hX.low, lim (fun j => U.X j (k ^^^ 1)) hX'.low,
    lim (fun j => U.M j k) hM.low, hX.top, hX'.top, hM.top,
    ⟨le_refl _, by norm_num⟩, ⟨le_refl _, by norm_num⟩, ⟨by norm_num, le_refl _⟩, ⟨by norm_num, by norm_num⟩,
    ⟨le_refl _, by norm_num⟩, ⟨le_refl _, by norm_num⟩⟩
  have hf := LIn.fits_of hs
  have xl : ∀ j, j < 12 → 0 ≤ x j ∧ x j < 2 ^ 30 := lim (fun j => U.X j k) hX.low
  have pr : ∀ q, q < 13 → L.prod (q + 1) = 2 ^ 30 * x q := fun q hq => by
    simp only [LIn.prod, LIn.tm, LIn.xs, LIn.ys, LIn.ms, Nat.add_one_sub_one, show q + 1 ≠ 0 by omega, hq,
      ↓reduceIte]
    show 0 * _ + 0 * _ + (0 * _ + 0 * _) + (2 ^ 30 * x q + 0 * _) = _
    ring
  have c0 : L.col 0 = 0 := by
    show L.prod 0 = 0
    simp only [LIn.prod, LIn.tm, ↓reduceIte]
    show 0 * _ + 0 * _ + (0 * _ + 0) + 0 = _
    ring
  have cs : ∀ q, q < 12 → L.col (q + 1) = 2 ^ 30 * x q + (if q = 0 then 0 else x (q - 1)) := by
    intro q
    induction q with
    | zero =>
      intro _
      show L.prod 1 + L.col 0 / 2 ^ 30 = _
      rw [pr 0 (by decide), c0]; simp
    | succ q ih =>
      intro hq
      show L.prod (q + 2) + L.col (q + 1) / 2 ^ 30 = _
      rw [pr (q + 1) (by omega), ih (by omega)]
      have hc : 0 ≤ (if q = 0 then 0 else x (q - 1)) ∧ (if q = 0 then 0 else x (q - 1)) < 2 ^ 30 := by
        split
        · norm_num
        · exact xl (q - 1) (by omega)
      have e : (2 ^ 30 * x q + (if q = 0 then 0 else x (q - 1))) / 2 ^ 30 = x q := by
        rw [add_comm, Int.add_mul_ediv_left _ _ (by norm_num), Int.ediv_eq_zero_of_lt hc.1 hc.2, zero_add]
      rw [e, ite_eq_right (by omega), Nat.add_one_sub_one]
  have sm : ∀ j, j < 11 → (U.W k).sum (j + 2) = wd (2 ^ 30 * x (j + 1) + x j + 2 ^ 62) := fun j hj => by
    rw [LW.sum_eq hO hf (j + 2) (by omega), cs (j + 1) (by omega), ite_eq_right (by omega), Nat.add_one_sub_one]
  refine ⟨t0, t1, sm, nx, fun j hj => ?_⟩
  rw [sm j hj, mask_wd]
  obtain ⟨a0, a1⟩ := xl j (by omega)
  obtain ⟨b0, b1⟩ := xl (j + 1) (by omega)
  have e : (2 ^ 30 * x (j + 1) + x j + 2 ^ 62) % 2 ^ 30 = x j := by omega
  rw [e, hx, limbI_lt _ (by omega)]
  exact VG.Proof.Divstep52.word_of_toNat _

/-! ## The start's lanes as integers -/

theorem digits_sum (V B : Nat) : ∀ n, ∑ j ∈ Finset.range n, V / B ^ j % B * B ^ j = V % B ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, digits_sum V B n, Nat.mod_pow_succ]
    ring

theorem lo32_toInt_small {x : BitVec 64} (h : x.toNat < 2 ^ 30) : (lo32 x).toInt = (x.toNat : Int) := by
  rw [lo32_small h, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The start's limbs of six words of value `V < 2^384`. -/
theorem limbs_rep (w : Nat → BitVec 64) {V : Nat}
    (hV : ∑ k ∈ Finset.range 6, (w k).toNat * (2 ^ 64) ^ k = V) (hlt : V < 2 ^ 384) :
    Rep30 (limbOf w) V ∧ RepM (limbOf w) V := by
  have lv : ∀ j, j < 13 → (limbOf w j).toNat = V / 2 ^ (30 * j) % 2 ^ 30 := fun j hj => by
    rw [limb_val w hj, hV]
  have low : ∀ j < 12, (limbOf w j).toNat < 2 ^ 30 := fun j hj => by
    rw [lv j (by omega)]; exact Nat.mod_lt _ (by norm_num)
  have t12 : (limbOf w 12).toNat < 2 ^ 24 := by
    rw [lv 12 (by decide)]
    have : V / 2 ^ (30 * 12) < 2 ^ 24 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 24 + 30 * 12 = 384 from rfl]; exact hlt
    exact lt_of_le_of_lt (Nat.mod_le _ _) this
  have li : ∀ j, j < 13 → limbI (limbOf w) j = ((V / (2 ^ 30) ^ j % 2 ^ 30 : Nat) : Int) := fun j hj => by
    rcases Nat.lt_or_ge j 12 with h | h
    · rw [limbI_lt _ h, lv j hj, pow_mul]
    · obtain rfl : j = 12 := by omega
      rw [limbI, ite_eq_right (by decide), lo32_toInt_small (by omega), lv 12 (by decide), pow_mul]
  have hval : val (limbI (limbOf w)) = V := by
    unfold val
    rw [Finset.sum_congr rfl fun j hj => by rw [li j (Finset.mem_range.mp hj)]]
    have := digits_sum V (2 ^ 30) 13
    have h390 : (2 : Nat) ^ 384 ≤ 2 ^ (30 * 13) := pow_le_pow_right₀ (by norm_num) (show 384 ≤ 30 * 13 by decide)
    rw [← pow_mul, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt h390)] at this
    exact_mod_cast this
  have l12 : limbI (limbOf w) 12 = ((limbOf w 12).toNat : Int) := by
    rw [limbI, ite_eq_right (by decide), lo32_toInt_small (by omega)]
  exact ⟨⟨low, by rw [l12]; omega, hval⟩, ⟨low, by rw [l12]; omega, hval⟩⟩

/-! ## The first pass's second group's words -/

open VG.Proof.Divstep52 (word_toNat word_of_toNat word_add word_mul word_sub word_shl word_shr sar_word sx32_word)

theorem lo32m_26 (w : BitVec 64) : lo32m w 0x3ffffff = word ((w.toNat : Int) % 2 ^ 26) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth,
    show (0x3ffffff : BitVec 32).toNat = 2 ^ 26 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := word_toNat ((w.toNat : Int) % 2 ^ 26)
  omega

theorem lo32m_25 (w : BitVec 64) : lo32m w 0x1ffffff = word ((w.toNat : Int) % 2 ^ 25) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth,
    show (0x1ffffff : BitVec 32).toNat = 2 ^ 25 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := word_toNat ((w.toNat : Int) % 2 ^ 25)
  omega

theorem shld38 (a b : BitVec 64) :
    (a <<< 38 ||| b >>> 26).toNat = 2 ^ 38 * (a.toNat % 2 ^ 26) + b.toNat / 2 ^ 26 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have hb : b.toNat / 2 ^ 26 < 2 ^ 38 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact b.isLt
  have ha : a.toNat * 2 ^ 38 % 2 ^ 64 = 2 ^ 38 * (a.toNat % 2 ^ 26) := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 38 * 2 ^ 26 by norm_num, Nat.mul_comm, Nat.mul_mod_mul_left]
  rw [ha, ← Nat.two_pow_add_eq_or_of_lt hb]

/-- The first pass's second group's side work's start (`v₁ = 0`, `r₁ = 2^26`, the first group's
matrix `2^26 I`), from the low words of `m` and `x`. -/
def v0 (M0 M1 X0 X1 : BitVec 64) : V2 :=
  ⟨0, 0x4000000, lo32m M0 0x1ffffff, lo32m M0 0x3ffffff <<< 6, lo32m X0 0x3ffffff <<< 7 ||| 0x1000000000000000,
    lo32m X0 0x3ffffff, Inv52.fiW (lo32m M0 0x3ffffff), lo32m X0 0x1ffffff, M1 <<< 38 ||| M0 >>> 26,
    X1 <<< 38 ||| X0 >>> 26⟩

/-- Bits 26 to 89 of `M` from its two low words. -/
theorem hi26 {M : Int} {M0 M1 : BitVec 64} (e0 : (M0.toNat : Int) = M % 2 ^ 64)
    (e1 : (M1.toNat : Int) = M / 2 ^ 64 % 2 ^ 64) : M1 <<< 38 ||| M0 >>> 26 = word (M / 2 ^ 26) := by
  rw [← word_of_toNat (M1 <<< 38 ||| M0 >>> 26)]
  apply VG.Proof.Divstep52.word_congr
  rw [shld38]
  push_cast
  rw [e0, e1]
  omega

theorem sar_eq (x : Word) (n : Nat) : x.sshiftRight n = VG.Proof.Divstep52.sar x n := rfl

theorem v0_VF {M x : Int} (hMo : M % 2 = 1) {M0 M1 X0 X1 : BitVec 64}
    (e0 : (M0.toNat : Int) = M % 2 ^ 64) (e1 : (M1.toNat : Int) = M / 2 ^ 64 % 2 ^ 64)
    (f0 : (X0.toNat : Int) = x % 2 ^ 64) (f1 : (X1.toNat : Int) = x / 2 ^ 64 % 2 ^ 64) :
    VF x (v0 M0 M1 X0 X1) (VG.Proof.Divstep52.start M x) ⟨2 ^ 26, 0, 0, 2 ^ 26⟩
      (VG.Proof.Divstep52.start M x) := by
  have m26 : lo32m M0 0x3ffffff = word (M % 2 ^ 26) := by rw [lo32m_26, e0]; congr 1; omega
  have m25 : lo32m M0 0x1ffffff = word (M % 2 ^ 25) := by rw [lo32m_25, e0]; congr 1; omega
  have x26 : lo32m X0 0x3ffffff = word (x % 2 ^ 26) := by rw [lo32m_26, f0]; congr 1; omega
  have x25 : lo32m X0 0x1ffffff = word (x % 2 ^ 25) := by rw [lo32m_25, f0]; congr 1; omega
  have fh := hi26 e0 e1
  have gh := hi26 f0 f1
  obtain ⟨i, hi, hd⟩ := Inv52.fi_word (a := M % 2 ^ 26) (by omega)
  obtain ⟨c, hc⟩ := hd
  have y0 : 0 ≤ M % 2 ^ 26 ∧ M % 2 ^ 26 < 2 ^ 26 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have g0 : 0 ≤ x % 2 ^ 26 ∧ x % 2 ^ 26 < 2 ^ 26 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hA : (v0 M0 M1 X0 X1).A = word (64 * (M % 2 ^ 26)) := by
    show lo32m M0 0x3ffffff <<< 6 = _; rw [m26, word_shl]; congr 1; ring
  have hB : (v0 M0 M1 X0 X1).B = word (128 * (x % 2 ^ 26) + 2 ^ 60) := by
    show lo32m X0 0x3ffffff <<< 7 ||| (0x1000000000000000 : BitVec 64) = _
    rw [x26, word_shl, mul_comm, show (2 : Int) ^ 7 * (x % 2 ^ 26) = 128 * (x % 2 ^ 26) by norm_num,
      show (0x1000000000000000 : BitVec 64) = word (2 ^ 60) from rfl, or60' g0.1 g0.2]
  have u1 : (v0 M0 M1 X0 X1).u1 = word (2 ^ 26) := by
    unfold V2.u1 V2.u1p
    rw [hA, m64, Inv52.and_c0', word_shl, show (v0 M0 M1 X0 X1).v1 = word 0 from rfl,
      show (v0 M0 M1 X0 X1).g0 = lo32m X0 0x3ffffff from rfl, x26, word_mul, word_sub,
      show (v0 M0 M1 X0 X1).fi = Inv52.fiW (lo32m M0 0x3ffffff) from rfl, m26, hi, word_mul, sx_sx32]
    refine sx32_word ⟨2 ^ 34 * c, ?_⟩ (by norm_num) (by norm_num)
    linear_combination (2 : Int) ^ 26 * hc
  have q1 : (v0 M0 M1 X0 X1).q1 = word 0 := by
    unfold V2.q1 V2.q1p
    rw [hB, m128, show 128 * (x % 2 ^ 26) + 2 ^ 60 = 128 * (x % 2 ^ 26 + 2 ^ 53) + 0 by ring,
      Inv52.and_80' _ _ (le_refl _) (by norm_num), word_shl,
      show (v0 M0 M1 X0 X1).r1 = word (2 ^ 26) from rfl, show (v0 M0 M1 X0 X1).g0 = lo32m X0 0x3ffffff from rfl,
      x26, word_mul, word_sub, show (v0 M0 M1 X0 X1).fi = Inv52.fiW (lo32m M0 0x3ffffff) from rfl, m26, hi,
      word_mul, sx_sx32]
    refine sx32_word ⟨2 ^ 47 * i, ?_⟩ (by norm_num) (by norm_num)
    ring
  have ev1 : (v0 M0 M1 X0 X1).v1 = word 0 := rfl
  have er1 : (v0 M0 M1 X0 X1).r1 = word (2 ^ 26) := rfl
  have efh : (v0 M0 M1 X0 X1).fh = word (M / 2 ^ 26) := fh
  have egh : (v0 M0 M1 X0 X1).gh = word (x / 2 ^ 26) := gh
  refine ⟨m25, x25, ?_, ?_, u1, ev1, q1, er1, ⟨by norm_num, by norm_num⟩, by simp [VG.Proof.Divstep52.start],
    by simp [VG.Proof.Divstep52.start], fun hx0 => ⟨by simp [VG.Proof.Divstep52.start, hx0], rfl, rfl⟩⟩
  · unfold V2.ka
    rw [hA, sar_eq, sar_word (by omega) (by omega), ev1, word_shl, word_sub, u1, efh, egh, word_mul, word_mul,
      word_add, word_add]
    congr 1
    show 64 * (M % 2 ^ 26) / 2 ^ 6 - 0 * 2 ^ 27 + 2 ^ 26 * (M / 2 ^ 26) + 0 * (x / 2 ^ 26) = M
    omega
  · unfold V2.kd
    rw [hB, sar_eq, sar_word (by omega) (by omega), er1, word_shl, word_sub, q1, efh, egh, word_mul, word_mul,
      word_add, word_add]
    congr 1
    show (128 * (x % 2 ^ 26) + 2 ^ 60) / 2 ^ 7 - 2 ^ 26 * 2 ^ 27 + 0 * (M / 2 ^ 26) + 2 ^ 26 * (x / 2 ^ 26) = x
    omega

/-! ## The chunks that write the frame, writing only the working area -/

theorem cstA_n {t : State} (hF : FrameOk t) (hrax : t.gpr .rax = 0x4000000000000000) :
    WP isa (.block cstA) t fun t' => ((∀ k, k < 4 → fq t' BIASV k = 0x4000000000000000 ∧
      fq t' NEXTB k = 0x3fffffff00000000 ∧ fq t' MASKV k = 0x3fffffff ∧
      fq t' MASKDE k = (if k < 2 then 0 else 0x3fffffff)) ∧ t'.gpr .rdx = 0x3fffffff ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t'.gpr r = t.gpr r) ∧
      ∀ o k, k < 4 → (o + 32 ≤ BIASV ∨ MASKDE + 32 ≤ o) → o < 2 ^ 32 → fq t' o k = fq t o k) ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ Frame [area30 t] t.mem t'.mem :=
  narrow30 rfl hF (cstA_ok (frameOk_narrow t) hrax) fun _ ⟨a, b, c, _, d⟩ => ⟨a, b, c, d⟩

theorem cstB_n (C : Cfg) {t : State} {base : Addr} {Z : Nat} (hs : WSB C t base Z) (hF : FrameOk t)
    (hmi : C.minv + 8 ≤ Z) (hrdx : t.gpr .rdx = 0x3fffffff) (hmv : ∀ k, k < 4 → fq t MASKV k = 0x3fffffff) :
    WP isa (.block (cstB C)) t fun t' => ((∀ k, k < 4 →
      fq t' INVDE k = (if k < 2 then 0 else wsw t.mem base C.minv &&& 0x3fffffff) ∧
      qw t' MASK k = 0x3fffffff) ∧ (∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧
      ∀ o k, k < 4 → (o + 32 ≤ INVDE ∨ INVDE + 32 ≤ o) → o < 2 ^ 32 → fq t' o k = fq t o k) ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ Frame [area30 t] t.mem t'.mem := by
  obtain ⟨r, hr, hc⟩ := ws_rw hs hmi
  exact narrow30 rfl hF (cstB_ok C hs.rdi ⟨r, List.mem_append_left _ hr, hc⟩ (frameOk_narrow t) hrdx hmv)
    fun _ ⟨a, b, _, d⟩ => ⟨a, b, d⟩

theorem inr_narrow {t : State} {a : Addr} {n : Nat} (h : InRegions (t.rd ++ t.wr) a n) :
    InRegions ((t.withRegions (t.rd ++ t.wr) [area30 t]).rd ++ (t.withRegions (t.rd ++ t.wr) [area30 t]).wr) a n := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, List.mem_append_left _ hr, hc⟩

def lanesL (C : Cfg) : List Instr := (List.range 6).flatMap (wordLanes C) ++ (List.range 13).flatMap limbLanes

theorem lanes_n (C : Cfg) {t : State} (hF : FrameOk t) (hM : ∀ k, k < 4 → qw t MASK k = 0x3fffffff)
    (hrd : ∀ i, i < 6 → InRegions (t.rd ++ t.wr) (t.ea (wsm C (C.mo + 8 * i))) 8 ∧
      InRegions (t.rd ++ t.wr) (t.ea (wsm C (C.x + 8 * i))) 8 ∧ InRegions (t.rd ++ t.wr) (t.ea (wsm C (C.st + 8 * i))) 8) :
    WP isa (.block (lanesL C)) t fun t' => (t'.gpr = t.gpr ∧ ∀ k, k < 4 →
        (∀ j, j < 13 → fq t' (XV + 32 * j) k = limbOf (fun i => startW C t i k) j ∧
          fq t' (MV + 32 * j) k = limbOf (fun i => startW C t i 0) j) ∧
        (∀ o, (o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o) → (o + 32 ≤ MV ∨ MV + 32 * 13 ≤ o) → o < 2 ^ 32 →
          fq t' o k = fq t o k) ∧
        ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → r ≠ .xmm8 → (∀ i, i < 6 → r ≠ vr (2 + i)) → qw t' r k = qw t r k) ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ Frame [area30 t] t.mem t'.mem :=
  narrow30 rfl hF (startLanes_ok C _ (frameOk_narrow t) hM fun i hi =>
    ⟨inr_narrow (hrd i hi).1, inr_narrow (hrd i hi).2.1, inr_narrow (hrd i hi).2.2⟩) fun _ ⟨mk, h⟩ => ⟨mk.gpr, h⟩

theorem hdr_n (C : Cfg) {t : State} (hF : FrameOk t) :
    WP isa (.block (hdrL C)) t fun t' => ((∀ r, r ≠ .rax → t'.gpr r = t.gpr r) ∧ t'.xmm = t.xmm ∧
      t'.ymmHi = t.ymmHi ∧ t'.gpr .rax = 0x4000000000000000 ∧
      t'.mem = ((((((t.mem.writeW (t.gpr .rdi + BitVec.ofNat 64 SAV) (t.gpr .rbx)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 8)) (t.gpr .r12)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 16)) (t.gpr .r13)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 (SAV + 24)) (t.gpr .r15)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 CNT) ((BitVec.ofNat 32 C.passes).signExtend 64)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 MASK33) (0x1ffffffff : BitVec 64)).writeW
        (t.gpr .rdi + BitVec.ofNat 64 K60) (0x1000000000000000 : BitVec 64)) ∧
      t'.rd = t.rd ∧ t'.wr = t.wr ∧ Frame [area30 t] t.mem t'.mem :=
  narrow30 rfl hF (hdr_ok C (frameOk_narrow t)) fun _ ⟨k, a, m⟩ =>
    ⟨fun r hr => k.1 r (by simpa using hr), k.2.1, k.2.2.1, a, m⟩

/-! ## The start, chunk by chunk -/

def adiL (C : Cfg) : List Instr := [.alu .add .rdi (.imm (BitVec.ofNat 32 C.fb))]

def gCL (C : Cfg) (d : Nat) (r : Reg) (o : Nat) : List Instr :=
  [.mov .r14 (.mem (wsm C (d + 8))), .shld .r14 r 38, .store (fr o) .r14]

theorem start_eq (C : Cfg) : start C = adiL C ++ (hdrL C ++ (cstA ++ (cstB C ++ (lanesL C ++ (idL ++
    (gA1 C ++ ((newton .r12 .r13 .r14).flatten ++ (gA2 ++ (([.alu .or .r14 (.mem (fr K60)), .store (fr BOLD) .r14] :
      List Instr) ++ (gCL C C.mo .rax FH ++ (gCL C C.x .rdx GH ++ (gE ++ (gF ++ vL))))))))))))) := by
  simp only [start, adiL, hdrL, cstA, cstB, lanesL, idL, gA1, gA2, gCL, gE, gF, vL, List.append_assoc,
    List.cons_append, List.nil_append, fh_B, fh_c]

/-! ## The first update -/

/-- The first update: lane `k`'s words `lw k`, the identity, `-1/m mod 2^30` from the word `mi`. -/
def U0 (lw : Nat → Nat → BitVec 64) (mi : BitVec 64) : UIn where
  X j k := limbOf (lw k) j
  M j _ := limbOf (lw 0) j
  LO _ := 0
  LO' _ := 0
  HI _ := 0x40000000
  HI' _ := 0
  inv k := if k < 2 then 0 else mi &&& 0x3fffffff
  mde k := if k < 2 then 0 else 0x3fffffff

/-- The identity scaled to `2^51`. -/
def T0m : Mat := ⟨2 ^ 51, 0, 0, 2 ^ 51⟩

theorem U0_mtx (lw : Nat → Nat → BitVec 64) (mi : BitVec 64) : Mtx (U0 lw mi) T0m := by
  refine ⟨⟨by norm_num [T0m], by norm_num [T0m]⟩, fun k hk => ?_⟩
  unfold Inv52.own Inv52.across
  rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp only [e, ↓reduceIte, one_ne_zero] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [U0, T0m] <;> decide

theorem inv_low {mi m0 : BitVec 64} (h : mi.toNat * m0.toNat % 2 ^ 64 = 2 ^ 64 - 1) :
    ((mi &&& 0x3fffffff).toNat : Int) * ((m0.toNat % 2 ^ 30 : Nat) : Int) % 2 ^ 30 = 2 ^ 30 - 1 := by
  rw [BitVec.toNat_and, show (0x3fffffff : BitVec 64).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : mi.toNat * m0.toNat % 2 ^ 30 = 2 ^ 30 - 1 := by
    have := Nat.mod_mod_of_dvd (mi.toNat * m0.toNat) (show 2 ^ 30 ∣ 2 ^ 64 by norm_num)
    rw [← this, h]; norm_num
  have : mi.toNat % 2 ^ 30 * (m0.toNat % 2 ^ 30) % 2 ^ 30 = 2 ^ 30 - 1 := by
    rw [← Nat.mul_mod, h2]
  have h3 : ((mi.toNat % 2 ^ 30 * (m0.toNat % 2 ^ 30) % 2 ^ 30 : Nat) : Int) = 2 ^ 30 - 1 := by
    rw [this]; norm_num
  push_cast at h3
  exact h3

theorem U0_consts (lw : Nat → Nat → BitVec 64) (mi : BitVec 64) {M : Nat} (hM : RepM (limbOf (lw 0)) M)
    (hmi : mi.toNat * (lw 0 0).toNat % 2 ^ 64 = 2 ^ 64 - 1) : Consts M (U0 lw mi) := by
  intro k hk
  refine ⟨hM, ?_⟩
  rcases Nat.lt_or_ge k 2 with h | h
  · exact Or.inl ⟨h, by simp only [U0, h, ↓reduceIte]; rfl⟩
  · refine Or.inr ⟨h, by simp only [U0, show ¬k < 2 by omega, ↓reduceIte]; rfl, ((mi &&& 0x3fffffff).toNat : Int),
      by simp only [U0, show ¬k < 2 by omega, ↓reduceIte]; exact (VG.Proof.Divstep52.word_of_toNat _).symm,
      by positivity, ?_, ?_⟩
    · have := (mi &&& 0x3fffffff).isLt
      rw [BitVec.toNat_and, show (0x3fffffff : BitVec 64).toNat = 2 ^ 30 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      exact_mod_cast Nat.mod_lt _ (by norm_num)
    · rw [limbI_lt _ (by decide)]
      show _ * (((limbOf (lw 0) 0).toNat : Nat) : Int) % _ = _
      have e : (limbOf (lw 0) 0).toNat = (lw 0 0).toNat % 2 ^ 30 := by
        unfold limbOf; simp only [Nat.mul_zero, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
        rw [BitVec.toNat_and, show (0x3fffffff : BitVec 64).toNat = 2 ^ 30 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      rw [e]
      exact inv_low hmi

theorem U0_LInv (lw : Nat → Nat → BitVec 64) (mi : BitVec 64) {M x st : Nat}
    (h0 : ∑ i ∈ Finset.range 6, (lw 0 i).toNat * (2 ^ 64) ^ i = M)
    (h1 : ∑ i ∈ Finset.range 6, (lw 1 i).toNat * (2 ^ 64) ^ i = x)
    (h2 : ∑ i ∈ Finset.range 6, (lw 2 i).toNat * (2 ^ 64) ^ i = 0)
    (h3 : ∑ i ∈ Finset.range 6, (lw 3 i).toNat * (2 ^ 64) ^ i = st)
    (hMb : M < 2 ^ 384) (hxM : x < M) (hstM : st < M) (hmi : mi.toNat * (lw 0 0).toNat % 2 ^ 64 = 2 ^ 64 - 1) :
    LInv M x st M (U0 lw mi) T0m (VG.Proof.Divstep52.start M x) := by
  obtain ⟨r0, m0⟩ := limbs_rep (lw 0) h0 hMb
  obtain ⟨r1, -⟩ := limbs_rep (lw 1) h1 (by omega)
  obtain ⟨r2, -⟩ := limbs_rep (lw 2) h2 (by positivity)
  obtain ⟨r3, -⟩ := limbs_rep (lw 3) h3 (by omega)
  refine ⟨fun k => [(M : Int), x, 0, st].getD k 0, U0_consts lw mi m0 hmi, U0_mtx lw mi, fun k hk => ?_,
    by simp, by simp; omega, by simp, by simp; omega, by simp [T0m, VG.Proof.Divstep52.start],
    by simp [T0m, VG.Proof.Divstep52.start], ⟨-(st : Int), by simp; ring⟩, ⟨0, by simp⟩, fun hx => ⟨by simp [hx], by simp, rfl, rfl⟩⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact r0
  · exact r1
  · exact r2
  · exact r3

theorem adi30_ok (C : Cfg) {base : Addr} {Z : Nat} {s : State} (hdi : s.gpr .rdi = base)
    (hw : (⟨base, Z⟩ : Region) ∈ s.wr) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) :
    WP isa (.block (adiL C)) s fun t => WS30 C t base Z ∧ (∀ r, r ≠ .rdi → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧
      t.xmm = s.xmm ∧ t.ymmHi = s.ymmHi ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  unfold adiL
  irun
  refine ⟨⟨⟨?_, ?_, hn⟩, hZ⟩, fun r hr => by simp only [hr, ↓reduceIte], by and_intros <;> rfl⟩
  · simp only [RegUpd.gpr_setReg, ↓reduceIte, hdi, sx_fb hfb]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_arithFlags]; exact hw

/-! ## The start's first part: the header, the constants and the lanes -/

/-- Lane `k`'s word `i` of the start: of `m`, `x`, `0`, `st`. -/
def lw (C : Cfg) (m : Mem) (base : Addr) (k i : Nat) : BitVec 64 :=
  if k = 0 then Wb m base C.mo i else if k = 1 then Wb m base C.x i else if k = 2 then 0
  else Wb m base C.st i

theorem area_contains (t : State) {o : Nat} (ho : o + 8 ≤ FRAME) :
    (area30 t).Contains (t.gpr .rdi + BitVec.ofNat 64 o) 8 :=
  Offset.contains_base _ ho (by simp only [FRAME] at ho; omega)

theorem frame_w {t : State} {m m' : Mem} (h : Frame [area30 t] m m') {o : Nat} (ho : o + 8 ≤ FRAME)
    (v : BitVec 64) : Frame [area30 t] m (m'.writeW (t.gpr .rdi + BitVec.ofNat 64 o) v) :=
  h.writeW (List.mem_singleton_self _) v (area_contains t ho)

/-- What the start's first part leaves, from `t1`. -/
structure PA (C : Cfg) (base : Addr) (t1 t : State) : Prop where
  rdi : t.gpr .rdi = t1.gpr .rdi
  gpr : ∀ r, r ≠ .rax → r ≠ .rdx → t.gpr r = t1.gpr r
  rd : t.rd = t1.rd
  wr : t.wr = t1.wr
  fr : Frame [area30 t1] t1.mem t.mem
  sav : sl t.mem (t1.gpr .rdi) SAV 64 = t1.gpr .rbx ∧ sl t.mem (t1.gpr .rdi) (SAV + 8) 64 = t1.gpr .r12 ∧
    sl t.mem (t1.gpr .rdi) (SAV + 16) 64 = t1.gpr .r13 ∧ sl t.mem (t1.gpr .rdi) (SAV + 24) 64 = t1.gpr .r15
  cnt : sl t.mem (t1.gpr .rdi) CNT 64 = (BitVec.ofNat 32 C.passes).signExtend 64
  m33 : sl t.mem (t1.gpr .rdi) MASK33 64 = 0x1ffffffff
  k60 : sl t.mem (t1.gpr .rdi) K60 64 = 0x1000000000000000
  cv : ∀ k, k < 4 → fq t BIASV k = 0x4000000000000000 ∧ fq t NEXTB k = 0x3fffffff00000000 ∧
    fq t MASKDE k = (if k < 2 then 0 else 0x3fffffff) ∧
    fq t INVDE k = (if k < 2 then 0 else wsw t1.mem base C.minv &&& 0x3fffffff) ∧ qw t MASK k = 0x3fffffff
  lanes : ∀ k, k < 4 → ∀ j, j < 13 → fq t (XV + 32 * j) k = limbOf (lw C t1.mem base k) j ∧
    fq t (MV + 32 * j) k = limbOf (lw C t1.mem base 0) j

/-- A word of the working space apart from the working area, through code writing only it. -/
theorem wd_fr {C : Cfg} {t1 : State} {base : Addr} {Z : Nat} (hs : WS30 C t1 base Z) {m : Mem}
    (h : Frame [area30 t1] t1.mem m) {d : Nat} (hd : d + 8 ≤ Z) (a : d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) :
    wsw m base d = wsw t1.mem base d := wd_frame30 h (dj30_of hs hd a)

set_option linter.unusedSimpArgs false in
theorem preA_ok (C : Cfg) {t1 : State} {base : Addr} {Z : Nat} (hs : WS30 C t1 base Z) (hmo : C.mo + 48 ≤ Z)
    (hx : C.x + 48 ≤ Z) (hst : C.st + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.x)
    (ast : C.st + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.st) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv) :
    WP isa (.block (hdrL C ++ (cstA ++ (cstB C ++ lanesL C)))) t1 (PA C base t1) := by
  have hF1 := hs.frame
  rw [WP.block_append_iff]
  refine (hdr_n C hF1).mono fun t2 ⟨⟨g2, x2, y2, a2, m2⟩, rd2, wr2, fr2⟩ => ?_
  have di2 : t2.gpr .rdi = t1.gpr .rdi := g2 _ (by decide)
  have hs2 : WS30 C t2 base Z := hs.of di2 wr2
  rw [WP.block_append_iff]
  refine (cstA_n hs2.frame a2).mono fun t3 ⟨⟨v3, d3, g3, f3⟩, rd3, wr3, fr3⟩ => ?_
  have di3 : t3.gpr .rdi = t1.gpr .rdi := by rw [g3 _ (by decide) (by decide), di2]
  have hs3 : WS30 C t3 base Z := hs.of di3 (wr3.trans wr2)
  have ar2 : area30 t2 = area30 t1 := by unfold area30; rw [di2]
  have ar3 : area30 t3 = area30 t1 := by unfold area30; rw [di3]
  rw [ar2] at fr3
  have fr23 := fr2.trans fr3
  rw [WP.block_append_iff]
  refine (cstB_n C hs3.toWSB hs3.frame hmi8 d3 fun k hk => (v3 k hk).2.2.1).mono
    fun t4 ⟨⟨v4, g4, f4⟩, rd4, wr4, fr4⟩ => ?_
  have di4 : t4.gpr .rdi = t1.gpr .rdi := by rw [g4 _ (by decide), di3]
  have hs4 : WS30 C t4 base Z := hs.of di4 (wr4.trans (wr3.trans wr2))
  rw [ar3] at fr4
  have fr24 := fr23.trans fr4
  have hmv : wsw t3.mem base C.minv = wsw t1.mem base C.minv := wd_fr hs fr23 hmi8 ami
  have rdw : ∀ o, o + 8 ≤ Z → InRegions (t4.rd ++ t4.wr) (t4.ea (wsm C o)) 8 := fun o ho => by
    rw [ea_wsm]; exact ws_rw hs4.toWSB ho
  refine (lanes_n C hs4.frame (fun k hk => (v4 k hk).2)
    fun i hi => ⟨rdw _ (by omega), rdw _ (by omega), rdw _ (by omega)⟩).mono
    fun t5 ⟨⟨g5, h5⟩, rd5, wr5, fr5⟩ => ?_
  have ar4 : area30 t4 = area30 t1 := by unfold area30; rw [di4]
  rw [ar4] at fr5
  have di5 : t5.gpr .rdi = t1.gpr .rdi := by rw [g5, di4]
  -- 8-byte slots below the constants, kept since the header
  have keep : ∀ o k, k < 4 → (o = 0 ∨ o = 160 ∨ o = 1248) → fq t5 o k = fq t2 o k := fun o k hk ho => by
    have o1 : o + 32 ≤ XV ∨ XV + 32 * 13 ≤ o := by simp only [XV]; omega
    have o2 : o + 32 ≤ MV ∨ MV + 32 * 13 ≤ o := by simp only [MV]; omega
    rw [(h5 k hk).2.1 o o1 o2 (by omega), f4 o k hk (by simp only [INVDE]; omega) (by omega),
      f3 o k hk (by simp only [BIASV, MASKDE]; omega) (by omega)]
  have sl5 : ∀ o k, k < 4 → (o = 0 ∨ o = 160 ∨ o = 1248) →
      sl t5.mem (t1.gpr .rdi) (o + 8 * k) 64 = sl t2.mem (t1.gpr .rdi) (o + 8 * k) 64 := fun o k hk ho => by
    have e := keep o k hk ho
    rw [fq_sl _ _ hk, fq_sl _ _ hk, di5, di2] at e
    exact e
  have ew : ∀ i, i < 6 → ∀ b, b + 48 ≤ Z → (b + 48 ≤ C.fb ∨ C.fb + FRAME ≤ b) →
      t4.mem.readW (t4.ea (wsm C (b + 8 * i))) 64 = Wb t1.mem base b i := fun i hi b hb ab => by
    rw [ea_wsm, wsv hs4.toWSB, wd_fr hs fr24 (by omega) (by omega)]; rfl
  refine ⟨di5, fun r a b => ?_, by rw [rd5, rd4, rd3, rd2], by rw [wr5, wr4, wr3, wr2], fr24.trans fr5,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun k hk => ?_, fun k hk j hj => ?_⟩
  · rw [g5, g4 r a, g3 r a b, g2 r a]
  · rw [show SAV = 1248 + 8 * 0 from rfl, sl5 1248 0 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show SAV + 8 = 1248 + 8 * 1 from rfl, sl5 1248 1 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show SAV + 16 = 1248 + 8 * 2 from rfl, sl5 1248 2 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show SAV + 24 = 1248 + 8 * 3 from rfl, sl5 1248 3 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show CNT = 0 + 8 * 1 from rfl, sl5 0 1 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show MASK33 = 160 + 8 * 0 from rfl, sl5 160 0 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · rw [show K60 = 0 + 8 * 0 from rfl, sl5 0 0 (by decide) (by decide), m2]
    simp (disch := decide) only [SAV, CNT, MASK33, K60, Nat.reduceAdd, Nat.reduceMul, sl_wself, sl_write64]
  · have q1 : ∀ o, (o + 32 ≤ INVDE ∨ INVDE + 32 ≤ o) → o + 32 ≤ XV → fq t5 o k = fq t3 o k := fun o a b => by
      rw [(h5 k hk).2.1 o (.inl b) (.inl (by simp only [MV, XV] at b ⊢; omega)) (by simp only [XV] at b; omega),
        f4 o k hk a (by simp only [XV] at b; omega)]
    obtain ⟨b1, b2, -, b4⟩ := v3 k hk
    refine ⟨by rw [q1 _ (by decide) (by decide), b1], by rw [q1 _ (by decide) (by decide), b2],
      by rw [q1 _ (by decide) (by decide), b4], ?_, ?_⟩
    · rw [(h5 k hk).2.1 _ (by decide) (by decide) (by decide), (v4 k hk).1, hmv]
    · rw [(h5 k hk).2.2 _ (by decide) (by decide) (by decide) fun i hi => ((vr_ne i hi).2.2.2.1).symm]
      exact (v4 k hk).2
  · obtain ⟨l1, l2⟩ := (h5 k hk).1 j hj
    have e : ∀ k', k' < 4 → ∀ i, i < 6 → startW C t4 i k' = lw C t1.mem base k' i := fun k' hk' i hi => by
      unfold startW lw
      rcases (by omega : k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3) with rfl | rfl | rfl | rfl
      · simp only [↓reduceIte]; exact ew i hi _ hmo amo
      · simp only [↓reduceIte, one_ne_zero]; exact ew i hi _ hx ax
      · simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      · simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, show (3 : Nat) ≠ 2 by decide]
        exact ew i hi _ hst ast
    rw [l1, l2, limbOf_congr (fun i hi => e k hk i hi) hj, limbOf_congr (fun i hi => e 0 (by decide) i hi) hj]
    exact ⟨rfl, rfl⟩

/-! ## The start's second part: the identity and the second group's start -/

/-- What the start's second part leaves, from `t5`. -/
structure PB (C : Cfg) (base : Addr) (t5 t : State) : Prop where
  rdi : t.gpr .rdi = t5.gpr .rdi
  keep : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r12 → r ≠ .r13 → r ≠ .r14 → r ≠ .r15 → r ≠ .r9 → r ≠ .rcx → r ≠ .r10 →
    t.gpr r = t5.gpr r
  rd : t.rd = t5.rd
  wr : t.wr = t5.wr
  fr : Frame [area30 t5] t5.mem t.mem
  lo : ∀ k, k < 4 → qw t LO0 k = 0 ∧ qw t LO1 k = 0 ∧ qw t HI0 k = 0x40000000 ∧ qw t HI1 k = 0
  qv : ∀ r k, k < 4 → r ≠ LO0 → r ≠ LO1 → r ≠ HI0 → r ≠ HI1 → qw t r k = qw t5 r k
  fqk : ∀ o k, k < 4 → BIASV ≤ o → o < 2 ^ 32 → fq t o k = fq t5 o k
  mem : t.mem = ((((((t5.mem.writeW (t5.gpr .rdi + BitVec.ofNat 64 FI)
      (Inv52.fiW (lo32m (wsw t5.mem base C.mo) 0x3ffffff))).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 AOLD) (lo32m (wsw t5.mem base C.mo) 0x3ffffff <<< 6)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 G0) (lo32m (wsw t5.mem base C.x) 0x3ffffff)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 BOLD)
        (lo32m (wsw t5.mem base C.x) 0x3ffffff <<< 7 ||| sl t5.mem (t5.gpr .rdi) K60 64)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 FH)
        (wsw t5.mem base (C.mo + 8) <<< 38 ||| wsw t5.mem base C.mo >>> 26)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 GH)
        (wsw t5.mem base (C.x + 8) <<< 38 ||| wsw t5.mem base C.x >>> 26)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 G0B) (lo32m (wsw t5.mem base C.x) 0x1ffffff)
  r9 : t.gpr .r9 = lo32m (wsw t5.mem base C.mo) 0x1ffffff <<< 6
  rcx : t.gpr .rcx = lo32m (wsw t5.mem base C.x) 0x1ffffff <<< 7 ||| sl t5.mem (t5.gpr .rdi) K60 64
  rdx : t.gpr .rdx = 0
  r13 : t.gpr .r13 = 0
  r14 : t.gpr .r14 = 0x4000000
  r10 : t.gpr .r10 = 0
  r15 : t.gpr .r15 = lo32m (wsw t5.mem base C.mo) 0x1ffffff

theorem fq_w (m : Mem) (sp : Addr) (v : BitVec 64) {e o : Nat} (he : e + 8 ≤ BIASV) (ho : BIASV ≤ o)
    (ho' : o < 2 ^ 32) (k : Nat) : qword256 (sl (m.writeW (sp + BitVec.ofNat 64 e) v) sp o 256) k =
      qword256 (sl m sp o 256) k := by
  rw [sl_write _ _ _ (by decide) (by omega) (by simp only [BIASV] at he; omega) (.inr (by omega))]

theorem sfr_rdi {rs : List Reg} {t t' : State} (h : SFr rs t t') (hr : Reg.rdi ∉ rs) : t'.gpr .rdi = t.gpr .rdi :=
  h.1 _ hr

theorem qw_sfr {rs : List Reg} {t t' : State} (h : SFr rs t t') (r : XReg) (k : Nat) : qw t' r k = qw t r k := by
  simp only [qw, State.lane, h.2.1, h.2.2.1]

set_option linter.unusedSimpArgs false in
theorem preB_ok (C : Cfg) {t5 : State} {base : Addr} {Z : Nat} (hs : WS30 C t5 base Z) (hmo : C.mo + 48 ≤ Z)
    (hx : C.x + 48 ≤ Z) (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.x) :
    WP isa (.block (idL ++ (gA1 C ++ ((newton .r12 .r13 .r14).flatten ++ (gA2 ++
      (([.alu .or .r14 (.mem (fr K60)), .store (fr BOLD) .r14] : List Instr) ++ (gCL C C.mo .rax FH ++
      (gCL C C.x .rdx GH ++ (gE ++ gF))))))))) t5 (PB C base t5) := by
  rw [WP.block_append_iff]
  refine (id_ok t5).mono fun t6 ⟨lo6, qv6, g6, m6, w6, rd6⟩ => ?_
  have di6 : t6.gpr .rdi = t5.gpr .rdi := g6 _ (by decide)
  have hs6 : WS30 C t6 base Z := hs.of di6 w6
  rw [WP.block_append_iff]
  refine (gA1_ok C hs6.toWSB (by omega) (by omega)).mono fun t7 ⟨a7, d7, r7, m7, k7⟩ => ?_
  rw [m6] at a7 d7 r7
  rw [WP.block_append_iff]
  refine (newtonA_ok t7).mono fun t8 ⟨n8, m8, k8⟩ => ?_
  have hF8 : FrameOk t8 := hs6.frame.of_rdi (by rw [sfr_rdi k8 (by decide), sfr_rdi k7 (by decide)])
    (by rw [k8.2.2.2.2, k7.2.2.2.2])
  have di8 : t8.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k8 (by decide), sfr_rdi k7 (by decide), di6]
  rw [WP.block_append_iff]
  refine (gA2_ok hF8).mono fun t9 ⟨r9, m9, k9⟩ => ?_
  have hF9 : FrameOk t9 := hF8.of_rdi (sfr_rdi k9 (by decide)) k9.2.2.2.2
  have di9 : t9.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k9 (by decide), di8]
  rw [WP.block_append_iff]
  refine (gB_ok hF9).mono fun t10 ⟨r10, m10, k10⟩ => ?_
  have hF10 : FrameOk t10 := hF9.of_rdi (sfr_rdi k10 (by decide)) k10.2.2.2.2
  have di10 : t10.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k10 (by decide), di9]
  have w10 : t10.wr = t5.wr := by rw [k10.2.2.2.2, k9.2.2.2.2, k8.2.2.2.2, k7.2.2.2.2, w6]
  have hs10 : WS30 C t10 base Z := hs.of di10 w10
  -- the memory so far, apart from the working area
  have e8 : t8.mem = t5.mem := by rw [m8, m7, m6]
  have fr10 : Frame [area30 t5] t5.mem t10.mem := by
    rw [m10, di9, m9, e8, di8]
    exact frame_w (t := t5) (frame_w (t := t5) (frame_w (t := t5) (frame_w (t := t5) (Frame.refl _ _)
      (by decide) _) (by decide) _) (by decide) _) (by decide) _
  rw [WP.block_append_iff]
  refine (gC_ok C hs10.toWSB hF10 (d := C.mo) (by omega) .rax (by decide) (o := FH) (by decide)).mono
    fun t11 ⟨m11, k11⟩ => ?_
  have hF11 : FrameOk t11 := hF10.of_rdi (sfr_rdi k11 (by decide)) k11.2.2.2.2
  have hs11 : WS30 C t11 base Z := hs10.of (sfr_rdi k11 (by decide)) k11.2.2.2.2
  have fr11 : Frame [area30 t5] t5.mem t11.mem := by rw [m11, di10]; exact frame_w fr10 (by decide) _
  rw [WP.block_append_iff]
  refine (gC_ok C hs11.toWSB hF11 (d := C.x) (by omega) .rdx (by decide) (o := GH) (by decide)).mono
    fun t12 ⟨m12, k12⟩ => ?_
  have hF12 : FrameOk t12 := hF11.of_rdi (sfr_rdi k12 (by decide)) k12.2.2.2.2
  rw [WP.block_append_iff]
  refine (gE_ok hF12).mono fun t13 ⟨r15, r9', r14', m13, k13⟩ => ?_
  have hF13 : FrameOk t13 := hF12.of_rdi (sfr_rdi k13 (by decide)) k13.2.2.2.2
  refine (gF_ok hF13).mono fun t14 ⟨rcx, rdx, r13, r14, r10', m14, k14⟩ => ?_
  have di11 : t11.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k11 (by decide), di10]
  have di12 : t12.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k12 (by decide), di11]
  have di13 : t13.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k13 (by decide), di12]
  have di14 : t14.gpr .rdi = t5.gpr .rdi := by rw [sfr_rdi k14 (by decide), di13]
  -- registers through the chunks
  have ax12 : t12.gpr .rax = wsw t5.mem base C.mo := by
    rw [k12.1 _ (by decide), k11.1 _ (by decide), k10.1 _ (by decide), k9.1 _ (by decide), k8.1 _ (by decide), a7]
  have dx12 : t12.gpr .rdx = wsw t5.mem base C.x := by
    rw [k12.1 _ (by decide), k11.1 _ (by decide), k10.1 _ (by decide), k9.1 _ (by decide), k8.1 _ (by decide), d7]
  have ax10 : t10.gpr .rax = wsw t5.mem base C.mo := by
    rw [k10.1 _ (by decide), k9.1 _ (by decide), k8.1 _ (by decide), a7]
  have dx11 : t11.gpr .rdx = wsw t5.mem base C.x := by
    rw [k11.1 _ (by decide), k10.1 _ (by decide), k9.1 _ (by decide), k8.1 _ (by decide), d7]
  have r12_8 : t8.gpr .r12 = lo32m (wsw t5.mem base C.mo) 0x3ffffff := by rw [k8.1 _ (by decide), r7]
  have dx8 : t8.gpr .rdx = wsw t5.mem base C.x := by rw [k8.1 _ (by decide), d7]
  have r13_8 : t8.gpr .r13 = Inv52.fiW (lo32m (wsw t5.mem base C.mo) 0x3ffffff) := by rw [n8, r7]
  have k60_9 : sl t9.mem (t9.gpr .rdi) K60 64 = sl t5.mem (t5.gpr .rdi) K60 64 := by
    rw [m9, e8, di9, di8]
    simp (disch := decide) only [K60, FI, AOLD, G0, sl_write64]
  have wd10 : wsw t10.mem base (C.mo + 8) = wsw t5.mem base (C.mo + 8) :=
    wd_frame30 fr10 (dj30_of hs (by omega) (by omega))
  have wd11 : wsw t11.mem base (C.x + 8) = wsw t5.mem base (C.x + 8) :=
    wd_frame30 fr11 (dj30_of hs (by omega) (by omega))
  have hm : t14.mem = ((((((t5.mem.writeW (t5.gpr .rdi + BitVec.ofNat 64 FI)
      (Inv52.fiW (lo32m (wsw t5.mem base C.mo) 0x3ffffff))).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 AOLD) (lo32m (wsw t5.mem base C.mo) 0x3ffffff <<< 6)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 G0) (lo32m (wsw t5.mem base C.x) 0x3ffffff)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 BOLD)
        (lo32m (wsw t5.mem base C.x) 0x3ffffff <<< 7 ||| sl t5.mem (t5.gpr .rdi) K60 64)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 FH)
        (wsw t5.mem base (C.mo + 8) <<< 38 ||| wsw t5.mem base C.mo >>> 26)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 GH)
        (wsw t5.mem base (C.x + 8) <<< 38 ||| wsw t5.mem base C.x >>> 26)).writeW
      (t5.gpr .rdi + BitVec.ofNat 64 G0B) (lo32m (wsw t5.mem base C.x) 0x1ffffff) := by
    rw [m14, m13, di12, dx12, m12, di11, wd11, dx11, m11, di10, wd10, ax10, m10, k60_9, di9, r9, dx8, m9, di8, e8,
      r13_8, r12_8, dx8]
  have k60_13 : sl t13.mem (t13.gpr .rdi) K60 64 = sl t5.mem (t5.gpr .rdi) K60 64 := by
    rw [← m14, hm, di13]
    simp (disch := decide) only [K60, FI, AOLD, G0, BOLD, FH, GH, G0B, sl_write64]
  have qq : ∀ r k, qw t14 r k = qw t6 r k := fun r k => by
    rw [qw_sfr k14, qw_sfr k13, qw_sfr k12, qw_sfr k11, qw_sfr k10, qw_sfr k9, qw_sfr k8, qw_sfr k7]
  refine ⟨di14, fun r a b c d e f g h i => ?_, ?_, ?_, ?_, fun k hk => by simp only [qq]; exact lo6 k hk,
    fun r k hk a b c d => by rw [qq]; exact qv6 r k hk a b c d, fun o k hk h1 h2 => ?_, hm, ?_, ?_, rdx, r13, r14,
    r10', ?_⟩
  · have n14 : r ∉ [Reg.r14, .rcx, .rdx, .r13, .r10] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨e, h, b, d, i⟩
    have n13 : r ∉ [Reg.r15, .r9, .r14] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨f, g, e⟩
    have n1 : r ∉ [Reg.r14] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact e
    have n8 : r ∉ [Reg.r13, .r14] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨d, e⟩
    have n7 : r ∉ [Reg.rax, .rdx, .r12] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨a, b, c⟩
    rw [k14.1 r n14, k13.1 r n13, k12.1 r n1, k11.1 r n1, k10.1 r n1, k9.1 r n1, k8.1 r n8, k7.1 r n7, g6 r a]
  · rw [k14.2.2.2.1, k13.2.2.2.1, k12.2.2.2.1, k11.2.2.2.1, k10.2.2.2.1, k9.2.2.2.1, k8.2.2.2.1, k7.2.2.2.1, rd6]
  · rw [k14.2.2.2.2, k13.2.2.2.2, k12.2.2.2.2, k11.2.2.2.2, w10]
  · rw [hm]
    exact frame_w (t := t5) (frame_w (t := t5) (frame_w (t := t5) (frame_w (t := t5) (frame_w (t := t5)
      (frame_w (t := t5) (frame_w (t := t5) (Frame.refl _ _) (by decide) _) (by decide) _) (by decide) _)
      (by decide) _) (by decide) _) (by decide) _) (by decide) _
  · simp only [fq, hm, di14]
    rw [fq_w _ _ _ (by decide) h1 h2, fq_w _ _ _ (by decide) h1 h2, fq_w _ _ _ (by decide) h1 h2,
      fq_w _ _ _ (by decide) h1 h2, fq_w _ _ _ (by decide) h1 h2, fq_w _ _ _ (by decide) h1 h2,
      fq_w _ _ _ (by decide) h1 h2]
  · rw [k14.1 _ (by decide), r9', ax12]
  · rw [rcx, r14', dx12, k60_13]
  · rw [k14.1 _ (by decide), r15, ax12]

/-! ## The start -/

theorem val6_sum (w : Nat → Nat) : val6 w = ∑ i ∈ Finset.range 6, w i * (2 ^ 64) ^ i := by
  simp only [val6, Finset.sum_range_succ, Finset.sum_range_zero]
  generalize (2 : Nat) ^ 64 = B
  ring

theorem val6_digits (w : Nat → BitVec 64) {M : Nat} (h : val6 (fun i => (w i).toNat) = M) :
    ((w 0).toNat : Int) = M % 2 ^ 64 ∧ ((w 1).toNat : Int) = M / 2 ^ 64 % 2 ^ 64 := by
  have a0 := (w 0).isLt; have a1 := (w 1).isLt; have a2 := (w 2).isLt; have a3 := (w 3).isLt
  have a4 := (w 4).isLt; have a5 := (w 5).isLt
  simp only [val6] at h
  omega

theorem lw_sum (C : Cfg) (m : Mem) (base : Addr) (k : Nat) :
    ∑ i ∈ Finset.range 6, (lw C m base k i).toNat * (2 ^ 64) ^ i =
      if k = 0 then val6 (fun i => (Wb m base C.mo i).toNat)
      else if k = 1 then val6 (fun i => (Wb m base C.x i).toNat)
      else if k = 2 then 0 else val6 (fun i => (Wb m base C.st i).toNat) := by
  rw [val6_sum, val6_sum, val6_sum]
  unfold lw
  split_ifs <;> simp

theorem wb0 (m : Mem) (base : Addr) (b : Nat) : Wb m base b 0 = wsw m base b := by
  simp only [Wb, Nat.mul_zero, Nat.add_zero]

theorem wb1 (m : Mem) (base : Addr) (b : Nat) : Wb m base b 1 = wsw m base (b + 8) := by
  simp only [Wb, Nat.mul_one]

theorem start_eq' (C : Cfg) : start C = adiL C ++ ((hdrL C ++ (cstA ++ (cstB C ++ lanesL C))) ++
    ((idL ++ (gA1 C ++ ((newton .r12 .r13 .r14).flatten ++ (gA2 ++ (([.alu .or .r14 (.mem (fr K60)),
      .store (fr BOLD) .r14] : List Instr) ++ (gCL C C.mo .rax FH ++ (gCL C C.x .rdx GH ++ (gE ++ gF)))))))) ++ vL)) := by
  rw [start_eq]; simp only [List.append_assoc]

/-- The first update, lane by lane: no factors `t`, the identity's columns. -/
theorem U0_id (lw : Nat → Nat → BitVec 64) (mi : BitVec 64) {V : Nat → Int}
    (hr : ∀ k, k < 4 → Rep30 (limbOf (lw k)) (V k)) {M : Int} (hM : RepM (limbOf (lw 0)) M) {k : Nat}
    (hk : k < 4) : (U0 lw mi).t0 k = 0 ∧ (U0 lw mi).t1 k = 0 ∧
      (∀ j, j < 11 → ((U0 lw mi).W k).sum (j + 2) = wd (2 ^ 30 * limbI (fun j => (U0 lw mi).X j k) (j + 1) +
        limbI (fun j => (U0 lw mi).X j k) j + 2 ^ 62)) ∧
      (∀ p, p < 13 → ((U0 lw mi).W k).nxt p =
        wd (2 ^ 30 * limbI (fun j => (U0 lw mi).X j k) p + (2 ^ 62 - 2 ^ 32))) ∧
      (∀ j, j < 11 → ((U0 lw mi).W k).sum (j + 2) &&& wd (2 ^ 30 - 1) = (U0 lw mi).X j k) := by
  have hk' : k ^^^ 1 < 4 := xor1_lt hk
  rcases Nat.lt_or_ge k 2 with h | h
  · exact ident_lane (U0 lw mi) (hr k hk) (hr _ hk') hM rfl rfl rfl rfl (inv := 0)
      (by simp only [U0, h, ↓reduceIte]; rfl) ⟨le_refl _, by norm_num⟩
      (.inl (by simp only [U0, h, ↓reduceIte]; rfl))
  · refine ident_lane (U0 lw mi) (hr k hk) (hr _ hk') hM rfl rfl rfl rfl (inv := ((mi &&& 0x3fffffff).toNat : Int))
      (by simp only [U0, show ¬k < 2 by omega, ↓reduceIte]; exact (VG.Proof.Divstep52.word_of_toNat _).symm)
      ⟨by positivity, ?_⟩ (.inr (by simp only [U0, show ¬k < 2 by omega, ↓reduceIte]; rfl))
    rw [BitVec.toNat_and, show (0x3fffffff : BitVec 64).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact_mod_cast Nat.mod_lt _ (by norm_num)

set_option linter.unusedSimpArgs false in
/-- The start: from `rdi` at the working space, the loop's first state. -/
theorem start_ok (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hdi : s0.gpr .rdi = base)
    (hw : (⟨base, Z⟩ : Region) ∈ s0.wr) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 48 ≤ Z) (hx : C.x + 48 ≤ Z) (hst : C.st + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.x)
    (ast : C.st + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.st) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (hp1 : 1 ≤ C.passes) (hp2 : C.passes ≤ 28)
    {M x st : Nat} (hM : val6 (fun i => (Wb s0.mem base C.mo i).toNat) = M)
    (hxv : val6 (fun i => (Wb s0.mem base C.x i).toNat) = x)
    (hstv : val6 (fun i => (Wb s0.mem base C.st i).toNat) = st) (hxM : x < M) (hstM : st < M)
    (hMo : M % 2 = 1) (hMb : M < 2 ^ 384)
    (hmi : (wsw s0.mem base C.minv).toNat * (wsw s0.mem base C.mo).toNat % 2 ^ 64 = 2 ^ 64 - 1) :
    WP isa (.block (start C)) s0 fun t => WS30 C t base Z ∧
      Head M x st C.passes (t.gpr .rdi) t.mem t C.passes t ∧
      sl t.mem (t.gpr .rdi) K60 64 = word (2 ^ 60) ∧ sl t.mem (t.gpr .rdi) MASK33 64 = word (2 ^ 33 - 1) ∧
      sl t.mem (t.gpr .rdi) SAV 64 = s0.gpr .rbx ∧ sl t.mem (t.gpr .rdi) (SAV + 8) 64 = s0.gpr .r12 ∧
      sl t.mem (t.gpr .rdi) (SAV + 16) 64 = s0.gpr .r13 ∧ sl t.mem (t.gpr .rdi) (SAV + 24) 64 = s0.gpr .r15 ∧
      t.gpr .rbp = s0.gpr .rbp ∧ t.gpr .rsp = s0.gpr .rsp ∧ t.rd = s0.rd ∧ t.wr = s0.wr ∧
      Frame [area30 t] s0.mem t.mem := by
  rw [start_eq', WP.block_append_iff]
  refine (adi30_ok C hdi hw hn hZ hfb).mono fun t1 ⟨hs1, g1, m1, x1, y1, rd1, wr1⟩ => ?_
  rw [WP.block_append_iff]
  refine (preA_ok C hs1 hmo hx hst hmi8 amo ax ast ami).mono fun t5 pa => ?_
  have hs5 : WS30 C t5 base Z := hs1.of pa.rdi pa.wr
  rw [WP.block_append_iff]
  refine (preB_ok C hs5 hmo hx amo ax).mono fun t14 pb => ?_
  have hs14 : WS30 C t14 base Z := hs5.of pb.rdi pb.wr
  refine (v_ok hs14.frame).mono fun tf ⟨vv, vq, vk⟩ => ?_
  have hsf : WS30 C tf base Z := hs14.of (by rw [vk.gpr]) vk.wr
  have dif : tf.gpr .rdi = t1.gpr .rdi := by rw [vk.gpr, pb.rdi, pa.rdi]
  have wsd : ∀ d, d + 8 ≤ Z → (d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) →
      wsw t5.mem base d = wsw s0.mem base d := fun d hd a => by rw [wd_fr hs1 pa.fr hd a, m1]
  have k60 : sl t5.mem (t5.gpr .rdi) K60 64 = 0x1000000000000000 := by rw [pa.rdi]; exact pa.k60
  -- the memory at the end, from the start's words
  have hm : tf.mem = ((((((t5.mem.writeW (t1.gpr .rdi + BitVec.ofNat 64 FI)
      (Inv52.fiW (lo32m (wsw s0.mem base C.mo) 0x3ffffff))).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 AOLD) (lo32m (wsw s0.mem base C.mo) 0x3ffffff <<< 6)).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 G0) (lo32m (wsw s0.mem base C.x) 0x3ffffff)).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 BOLD)
        (lo32m (wsw s0.mem base C.x) 0x3ffffff <<< 7 ||| 0x1000000000000000)).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 FH)
        (wsw s0.mem base (C.mo + 8) <<< 38 ||| wsw s0.mem base C.mo >>> 26)).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 GH)
        (wsw s0.mem base (C.x + 8) <<< 38 ||| wsw s0.mem base C.x >>> 26)).writeW
      (t1.gpr .rdi + BitVec.ofNat 64 G0B) (lo32m (wsw s0.mem base C.x) 0x1ffffff) := by
    rw [vk.mem, pb.mem, k60, wsd (C.mo + 8) (by omega) (by omega), wsd (C.x + 8) (by omega) (by omega),
      wsd C.mo (by omega) (by omega), wsd C.x (by omega) (by omega), pa.rdi]
  have slf : ∀ o, o ∈ [K60, CNT, MASK33, SAV, SAV + 8, SAV + 16, SAV + 24] →
      sl tf.mem (tf.gpr .rdi) o 64 = sl t5.mem (t1.gpr .rdi) o 64 := fun o ho => by
    rw [hm, dif]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [K60, CNT, MASK33, SAV, FI, AOLD, G0, BOLD, FH, GH, G0B, Nat.reduceAdd,
        sl_write64]
  have fqf : ∀ o k, k < 4 → BIASV ≤ o → o < 2 ^ 32 → fq tf o k = fq t5 o k := fun o k hk a b => by
    rw [fq_keep vk.mem (by rw [vk.gpr]), pb.fqk o k hk a b]
  have qf : ∀ r k, k < 4 → r ≠ T0 → r ≠ T1 → r ≠ PP → r ≠ SUM → r ≠ NXT → r ≠ LO0 → r ≠ LO1 → r ≠ HI0 →
      r ≠ HI1 → qw tf r k = qw t5 r k := fun r k hk a b c d e f g h i => by
    rw [vq r k hk a b c d e, pb.qv r k hk f g h i]
  have g15 : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r12 → r ≠ .r13 → r ≠ .r14 → r ≠ .r15 → r ≠ .r9 → r ≠ .rcx →
      r ≠ .r10 → r ≠ .rdi → tf.gpr r = s0.gpr r := fun r a b c d e f g h i j => by
    rw [vk.gpr, pb.keep r a b c d e f g h i, pa.gpr r a b, g1 r j]
  have far : area30 tf = area30 t1 := by unfold area30; rw [dif]
  have far5 : area30 t5 = area30 t1 := by unfold area30; rw [pa.rdi]
  refine ⟨hsf, ?_, by rw [slf K60 (by simp), pa.k60]; rfl, by rw [slf MASK33 (by simp), pa.m33]; rfl,
    by rw [slf SAV (by simp), pa.sav.1, g1 _ (by decide)], by rw [slf (SAV + 8) (by simp), pa.sav.2.1, g1 _ (by decide)],
    by rw [slf (SAV + 16) (by simp), pa.sav.2.2.1, g1 _ (by decide)],
    by rw [slf (SAV + 24) (by simp), pa.sav.2.2.2, g1 _ (by decide)],
    g15 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
    g15 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),
    by rw [vk.rd, pb.rd, pa.rd, rd1], by rw [vk.wr, pb.wr, pa.wr, wr1], ?_⟩
  · -- the integers
    have hV : ∀ k, k < 4 → ∑ i ∈ Finset.range 6, (lw C s0.mem base k i).toNat * (2 ^ 64) ^ i =
        [M, x, 0, st].getD k 0 := fun k hk => by
      rw [lw_sum]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp [hM, hxv, hstv]
    have hVb : ∀ k, k < 4 → [M, x, 0, st].getD k 0 < 2 ^ 384 := fun k hk => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega
    have hr : ∀ k, k < 4 → Rep30 (limbOf (lw C s0.mem base k)) (([M, x, 0, st].getD k 0 : Nat) : Int) :=
      fun k hk => (limbs_rep _ (hV k hk) (hVb k hk)).1
    have hRM : RepM (limbOf (lw C s0.mem base 0)) (M : Int) := (limbs_rep _ (hV 0 (by decide)) hMb).2
    set U := U0 (lw C s0.mem base) (wsw s0.mem base C.minv) with hU
    have idk := fun k (hk : k < 4) => U0_id (lw C s0.mem base) (wsw s0.mem base C.minv) hr hRM hk
    have f14 : ∀ o k, k < 4 → BIASV ≤ o → o < 2 ^ 32 → fq t14 o k = fq t5 o k := pb.fqk
    have lanes5 : ∀ k, k < 4 → ∀ j, j < 13 → fq t5 (XV + 32 * j) k = U.X j k ∧ fq t5 (MV + 32 * j) k = U.M j k :=
      fun k hk j hj => by have := pa.lanes k hk j hj; rw [m1] at this; exact this
    have lanes : ∀ k, k < 4 → ∀ j, j < 13 → fq tf (XV + 32 * j) k = U.X j k ∧ fq tf (MV + 32 * j) k = U.M j k :=
      fun k hk j hj => by
        rw [fqf _ k hk (by simp only [XV, BIASV]; omega) (by simp only [XV]; omega),
          fqf _ k hk (by simp only [MV, BIASV]; omega) (by simp only [MV]; omega)]
        exact lanes5 k hk j hj
    have x14 : ∀ k, k < 4 → ∀ j, j < 13 → fq t14 (XV + 32 * j) k = U.X j k := fun k hk j hj => by
      rw [f14 _ k hk (by simp only [XV, BIASV]; omega) (by simp only [XV]; omega)]; exact (lanes5 k hk j hj).1
    have toW : ∀ k j, j < 12 → U.X j k = wd (limbI (fun j => U.X j k) j) := fun k j hj => by
      rw [limbI_lt _ hj]; exact (VG.Proof.Divstep52.word_of_toNat _).symm
    have base_ok : Base U tf := ⟨hsf.frame, fun k hk => by
      obtain ⟨b1, b2, b3, b4, b5⟩ := pa.cv k hk
      rw [m1] at b4
      obtain ⟨l0, l1, l2, l3⟩ := pb.lo k hk
      refine ⟨by rw [vq _ k hk (by decide) (by decide) (by decide) (by decide) (by decide), l0]; rfl,
        by rw [vq _ k hk (by decide) (by decide) (by decide) (by decide) (by decide), l1]; rfl,
        by rw [vq _ k hk (by decide) (by decide) (by decide) (by decide) (by decide), l2]; rfl,
        by rw [vq _ k hk (by decide) (by decide) (by decide) (by decide) (by decide), l3]; rfl,
        by rw [qf _ k hk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), b5]; decide,
        by rw [fqf _ k hk (by decide) (by decide), b1]; decide,
        by rw [fqf _ k hk (by decide) (by decide), b2]; decide,
        by rw [fqf _ k hk (by decide) (by decide), b4]; rfl,
        by rw [fqf _ k hk (by decide) (by decide), b3]; rfl, fun j hj => (lanes k hk j hj).2⟩⟩
    have prog_ok : Prog U 8 tf := fun k hk => by
      obtain ⟨t0, t1, sm, nx, mk⟩ := idk k hk
      obtain ⟨v0', v1', vs, vn⟩ := vv k hk
      refine ⟨fun _ => by rw [v0', t0], fun _ => by rw [v1', t1], fun _ => ?_, fun _ _ => ?_,
        fun j h1 h2 => (lanes k hk j h2).1, fun j h1 h2 => by rw [(lanes k hk j (by omega)).1, mk j (by omega)],
        fun h => absurd h (by decide)⟩
      · show qw tf SUM k = (U.W k).sum (5 + 2)
        rw [vs, sm 5 (by decide), x14 k hk 6 (by decide), x14 k hk 5 (by decide),
          f14 _ k hk (by decide) (by decide), (pa.cv k hk).1, toW k 6 (by decide), toW k 5 (by decide), ← hU,
          wd_word, VG.Proof.Divstep52.word_shl,
          show (0x4000000000000000 : BitVec 64) = word (2 ^ 62) by decide, VG.Proof.Divstep52.word_add,
          VG.Proof.Divstep52.word_add]
        congr 1; simp only [Nat.reduceAdd]; ring
      · show qw tf NXT k = (U.W k).nxt 7
        rw [vn, nx 7 (by decide), x14 k hk 7 (by decide), f14 _ k hk (by decide) (by decide), (pa.cv k hk).2.1,
          toW k 7 (by decide), ← hU, wd_word, VG.Proof.Divstep52.word_shl,
          show (0x3fffffff00000000 : BitVec 64) = word (2 ^ 62 - 2 ^ 32) by decide, VG.Proof.Divstep52.word_add]
        congr 1; ring
    obtain ⟨e0, e1⟩ := val6_digits _ hM
    obtain ⟨f0, f1⟩ := val6_digits _ hxv
    rw [wb0] at e0 f0
    rw [wb1] at e1 f1
    set v := v0 (wsw s0.mem base C.mo) (wsw s0.mem base (C.mo + 8)) (wsw s0.mem base C.x)
      (wsw s0.mem base (C.x + 8)) with hv
    have sl_ok : ∀ q ∈ slots2 v 0, sl tf.mem (tf.gpr .rdi) q.1 64 = q.2 := by
      intro q hq
      rw [show slots2 v 0 = [(G0, v.g0), (AOLD, v.A), (BOLD, v.B), (FI, v.fi), (G0B, v.g0b), (FH, v.fh),
        (GH, v.gh)] from rfl] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hm, dif]
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [FI, AOLD, G0, BOLD, FH, GH, G0B, sl_wself, sl_write64] <;> rfl
    have rg_ok : ∀ q ∈ regs2 v 0, tf.gpr q.1 = q.2 := by
      intro q hq
      rw [show regs2 v 0 = [(.r13, v.v1), (.r14, v.r1), (.r15, v.f)] from rfl] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [vk.gpr]; exact pb.r13
      · rw [vk.gpr]; exact pb.r14
      · rw [vk.gpr, pb.r15, wsd C.mo (by omega) (by omega)]; rfl
    have ch : Inv52.Chain (wk 25 (sj M x 0)) 0 firstHalf.2 tf := by
      refine ⟨rotOk_fh, by rw [vk.gpr]; exact pb.r10, ?_⟩
      rw [fh_B, fh_c, vk.gpr, pb.r9, pb.rcx, pb.rdx, k60, wsd C.mo (by omega) (by omega),
        wsd C.x (by omega) (by omega), lo32m_25, lo32m_25, e0, f0, VG.Proof.Divstep52.word_shl,
        VG.Proof.Divstep52.word_shl, show (0x1000000000000000 : BitVec 64) = word (2 ^ 60) by decide]
      have y0 : 0 ≤ (x : Int) % 2 ^ 64 % 2 ^ 25 ∧ (x : Int) % 2 ^ 64 % 2 ^ 25 < 2 ^ 26 := by omega
      rw [show (x : Int) % 2 ^ 64 % 2 ^ 25 * 2 ^ 7 = 128 * ((x : Int) % 2 ^ 64 % 2 ^ 25) by ring, or60' y0.1 y0.2]
      show (⟨_, _, _⟩ : Regs Word) = ⟨word (64 * ((M : Int) % 2 ^ 25)), word (128 * ((x : Int) % 2 ^ 25) + 2 ^ 60),
        word 0⟩
      congr 2 <;> omega
    have hmi' : (wsw s0.mem base C.minv).toNat * (lw C s0.mem base 0 0).toNat % 2 ^ 64 = 2 ^ 64 - 1 := by
      have e : lw C s0.mem base 0 0 = wsw s0.mem base C.mo := wb0 _ _ _
      rw [e]; exact hmi
    have hL := U0_LInv (lw C s0.mem base) (wsw s0.mem base C.minv) (hV 0 (by decide)) (hV 1 (by decide))
      (hV 2 (by decide)) (hV 3 (by decide)) hMb hxM hstM hmi'
    have hvf := v0_VF (M := M) (x := x) (by exact_mod_cast hMo) e0 e1 f0 f1
    refine ⟨hp1, le_refl _, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_, U, v, T0m, ⟨2 ^ 26, 0, 0, 2 ^ 26⟩,
      VG.Proof.Divstep52.start M x, ⟨base_ok, prog_ok, rfl, sl_ok, rg_ok, fun _ _ _ _ _ _ _ => rfl⟩, ?_, ?_, ?_⟩
    · rw [slf CNT (by simp), pa.cnt, sx_fb (by omega)]
    · rw [Nat.sub_self]; exact ch
    · rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]; exact hL
    · rw [Nat.sub_self]; exact hvf
  · rw [far, ← m1, vk.mem]
    have pf := pb.fr
    rw [far5] at pf
    exact pa.fr.trans pf

/-! ## The whole code -/

/-- A byte apart from `[fb, fb + FRAME)` of the working space is apart from the working area. -/
theorem not_area30 {x base : Addr} {fb : Nat} (h : (x - base).toNat < fb ∨ fb + FRAME ≤ (x - base).toNat)
    (hfb : fb + FRAME ≤ 2 ^ 64) : ¬ (⟨base + BitVec.ofNat 64 fb, FRAME⟩ : Region).Contains x 1 := by
  simp only [Region.Contains, FRAME] at h hfb ⊢
  have := base.isLt
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

theorem sj_end {M x : Int} {n0 : Nat} :
    run halfDelta (sj M x (n0 - 1)) 25 = run halfDelta (VG.Proof.Divstep52.start M x) (51 * (n0 - 1) + 25) := by
  simp only [sj]
  rw [VG.Proof.Divstep52.run_add]
  rfl

/-- The code from `rdi` at the working space: `[out] = st / (x 2^19) mod m`, `0` for `x = 0`. -/
theorem code30_ws (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hdi : s0.gpr .rdi = base)
    (hw : (⟨base, Z⟩ : Region) ∈ s0.wr) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 48 ≤ Z) (hx : C.x + 48 ≤ Z) (hst : C.st + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z)
    (hout : C.out + 48 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.x)
    (ast : C.st + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.st) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (aout : C.out + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.out) (hp1 : 18 ≤ C.passes) (hp2 : C.passes ≤ 28)
    {M x st : Nat} (hM : val6 (fun i => (Wb s0.mem base C.mo i).toNat) = M)
    (hxv : val6 (fun i => (Wb s0.mem base C.x i).toNat) = x)
    (hstv : val6 (fun i => (Wb s0.mem base C.st i).toNat) = st) (hxM : x < M) (hstM : st < M)
    (hMo : M % 2 = 1) (hMb : M < 2 ^ 384)
    (hmi : (wsw s0.mem base C.minv).toNat * (wsw s0.mem base C.mo).toNat % 2 ^ 64 = 2 ^ 64 - 1) :
    WP isa (code C) s0 fun t =>
      t.gpr .rbp = s0.gpr .rbp ∧ t.gpr .rbx = s0.gpr .rbx ∧ t.gpr .r12 = s0.gpr .r12 ∧
      t.gpr .r13 = s0.gpr .r13 ∧ t.gpr .r15 = s0.gpr .r15 ∧ t.gpr .rdi = s0.gpr .rdi ∧
      t.gpr .rsp = s0.gpr .rsp ∧ t.rd = s0.rd ∧ t.wr = s0.wr ∧
      Unch base [(C.fb, FRAME), (C.out, 48)] s0.mem t.mem ∧
      VG.Proof.Mont.wordsVal t.mem base C.out 6 < M ∧
      (x = 0 → VG.Proof.Mont.wordsVal t.mem base C.out 6 = 0) ∧
      (Nat.gcd M x = 1 → (M : Int) ∣ (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * 2 ^ 19 * x - st) := by
  refine WP.seq ((start_ok C hdi hw hn hZ hfb hmo hx hst hmi8 amo ax ast ami (by omega) hp2 hM hxv hstv hxM hstM
    hMo hMb hmi).mono fun t1 ⟨hs1, hH, k60, m33, sv0, sv1, sv2, sv3, bp1, sp1, rd1, wr1, fr1⟩ => ?_)
  have hM0' : (0 : Int) ≤ M := by positivity
  have hMo' : (M : Int) % 2 = 1 := by exact_mod_cast hMo
  have hMb' : (M : Int) < 2 ^ 384 := by exact_mod_cast hMb
  refine WP.seq ((loop_frame30 hM0' hMo' hMb' hp2 (by rw [k60]) (by rw [m33]) hH).mono
    fun t2 ⟨hMid, rd2, wr2, fr2⟩ => ?_)
  obtain ⟨-, -, ⟨di2, kp2, gk2⟩, -, -, -, U, Tm, fh, gh, hT, -, hL⟩ := hMid
  have di21 : t2.gpr .rdi = t1.gpr .rdi := di2
  have hs2 : WS30 C t2 base Z := hs1.of di21 wr2
  have tw : ∀ d, d + 8 ≤ Z → (d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) →
      wsw t2.mem base d = wsw s0.mem base d := fun d hd h => by
    rw [wd_frame30 fr2 (dj30_of hs1 hd h), wd_frame30 fr1 (dj30_of hs1 hd h)]
  have hMv : val6 (fun i => (Wb t2.mem base C.mo i).toNat) = M := by
    rw [val6_frame30 fr2 hs1 hmo amo, val6_frame30 fr1 hs1 hmo amo, hM]
  have hmi2 : (wsw t2.mem base C.minv).toNat * (wsw t2.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1 := by
    rw [tw _ hmi8 ami, tw _ (by omega) (by omega),
      ← Nat.mod_mod_of_dvd _ (show 2 ^ 52 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)), hmi]
    rfl
  -- the integers
  set σ := run halfDelta (sj M x (C.passes - 1)) 25 with hσ
  have hM0 : 0 < M := by omega
  have hb30 : ((M : Int) + ((C.passes - 1 + 1 : Nat) : Int) * M) + M ≤ 30 * M := by
    have : ((C.passes - 1 + 1 : Nat) : Int) ≤ 28 := by omega
    nlinarith
  have hB := bnd_lt (k := 30) hM0' hMb' (by norm_num)
  have hBB := bnd_lt (k := 2) hM0' hMb' (by norm_num)
  obtain ⟨D, E, hf, -, hD, -, -, -, hDb, -, td, -, hz⟩ := hL.lanes hM0' hMo' (lt_of_le_of_lt hb30 hB) (lt_of_eq_of_lt (by ring) hBB)
  obtain ⟨-, hfa⟩ := VG.Proof.Divstep52.halfDelta_384 (f := (M : Int)) (g := (x : Int)) hMo' (by positivity)
    (by exact_mod_cast hxM.le) (n := 51 * (C.passes - 1) + 25) (.inl ⟨hMb'.le, by omega⟩)
  rw [← sj_end] at hfa
  have hM6 : M < (2 ^ 64) ^ 6 := by rw [← pow_mul, show 64 * 6 = 384 from rfl]; exact hMb
  have hMp : (0 : Int) < M := by exact_mod_cast hM0
  refine (fin30_ok C hs2 hT hf hD hMv (by linarith) hM0 hMo hM6 hmi2 hfb hmo hmi8 hout amo ami aout).mono
    fun t ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, v1, v2, v3⟩ => ?_
  have slt : ∀ o ∈ keepL', sl t2.mem (t2.gpr .rdi) o 64 = sl t1.mem (t1.gpr .rdi) o 64 := fun o ho => by
    rw [di21]; exact kp2 o ho
  have m1 : SAV ∈ keepL' := by decide
  have m2 : SAV + 8 ∈ keepL' := by decide
  have m3 : SAV + 16 ∈ keepL' := by decide
  have m4 : SAV + 24 ∈ keepL' := by decide
  refine ⟨by rw [b1, gk2 .rbp (by decide), bp1], by rw [b2, slt _ m1, sv0], by rw [b3, slt _ m2, sv1],
    by rw [b4, slt _ m3, sv2], by rw [b5, slt _ m4, sv3], ?_, by rw [b7, gk2 .rsp (by decide), sp1],
    by rw [b8, rd2, rd1], by rw [b9, wr2, wr1], fun y hy => ?_, v1, fun h0 => v3 ?_, fun hg => ?_⟩
  · rw [b6, di21, hs1.rdi, BitVec.add_sub_cancel, hdi]
  · have hA : ∀ r ∈ [area30 t1], ¬ r.Contains y 1 := by
      intro r hr
      rw [List.mem_singleton.mp hr]
      unfold area30
      rw [hs1.rdi]
      exact not_area30 (hy _ (List.mem_cons_self ..)) (by simp only [FRAME]; omega)
    have hA2 : ∀ r ∈ [area30 t2], ¬ r.Contains y 1 := by unfold area30; rw [di21]; exact hA
    rw [b10 y hA2 (hy _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fr2 y hA]
    exact fr1 y hA
  · obtain ⟨-, hd⟩ := hz (by exact_mod_cast h0)
    exact hd
  · have hf1 : σ.f = 1 ∨ σ.f = -1 := by
      have : σ.f.natAbs = 1 := by rw [hfa, Int.gcd_natCast_natCast, hg]
      omega
    have h1 := v2 hf1
    generalize σ.f = f at hf1 h1 td
    have hff : f * f = 1 := by rcases hf1 with rfl | rfl <;> rfl
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := td
    refine ⟨x * a + f * b, ?_⟩
    linear_combination (x : Int) * ha + f * hb + (st : Int) * hff

/-! ## The contract -/

/-- The AVX2 inversion is sound for every prime modulus. -/
theorem invSoundsA : InvSoundsA := by
  intro m _ hpr C base size hL h364 hR s hs hmo hx hst hmi
  have hm2 : 2 < m := by omega
  have hodd : m % 2 = 1 := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩) (by omega)
    · omega
  have hMb : m < 2 ^ 384 := by
    have key : ∀ k, VG.Proof.Mont.wordsVal s.mem base C.mo k < (2 ^ 64) ^ k := fun k =>
      (VG.Proof.Mont.wordsVal_lt _ _ _ k).trans_eq (Nat.pow_mul 2 64 k)
    have := hmo ▸ key 6
    rwa [← pow_mul, show 64 * 6 = 384 from rfl] at this
  have hsm : VG.Impl.Weierstrass.X86_64.Inv30.seed m < m := by unfold VG.Impl.Weierstrass.X86_64.Inv30.seed; exact Nat.mod_lt _ (by omega)
  refine (code30_ws C hs.rdi hs.wr hs.nowrap hL.fb hL.fb31 hL.mo hL.x hL.st hL.minv hL.out hL.amo hL.ax hL.ast
    hL.ami hL.aout hL.p1 hL.p2 (M := m) (x := VG.Proof.Mont.wordsVal s.mem base C.x 6) (st := VG.Impl.Weierstrass.X86_64.Inv30.seed m)
    (by rw [val6_wordsVal]; exact hmo) (val6_wordsVal _ _ _) (by rw [val6_wordsVal]; exact hst)
    hx hsm hodd hMb hmi).mono fun t ⟨b1, _, _, _, _, b6, b7, b8, b9, U, lt, z, g⟩ => ⟨⟨fun r hr => ?_, b8, b9⟩, U, lt, ?_⟩
  · cases r <;> first | exact b1 | exact b6 | exact b7 | exact absurd (by decide) hr
  · refine Inv52.toM_of_dvd (invToM_of_prime hpr) hm2 hR hx z
      (fun h0 => (hpr.coprime_of_lt h0 hx).symm) fun h0 => ?_
    have hg := g (hpr.coprime_of_lt h0 hx)
    have hs' : (m : Int) ∣ 2 ^ 19 * (VG.Impl.Weierstrass.X86_64.Inv30.R384 : Int) ^ 2 - VG.Impl.Weierstrass.X86_64.Inv30.seed m := by
      refine ⟨(2 ^ 19 * VG.Impl.Weierstrass.X86_64.Inv30.R384 ^ 2 / m : Nat), ?_⟩
      have := Nat.mod_add_div (2 ^ 19 * VG.Impl.Weierstrass.X86_64.Inv30.R384 ^ 2) m
      unfold VG.Impl.Weierstrass.X86_64.Inv30.seed
      generalize VG.Impl.Weierstrass.X86_64.Inv30.R384 = R at this ⊢
      generalize 2 ^ 19 * R ^ 2 % m = r at this ⊢
      generalize 2 ^ 19 * R ^ 2 / m = q at this ⊢
      have h' : ((2 ^ 19 * R ^ 2 : Nat) : Int) = ((r + m * q : Nat) : Int) := by rw [this]
      push_cast at h' ⊢
      linear_combination h'
    have h2 : (m : Int) ∣ 2 ^ 19 * (((VG.Impl.Weierstrass.X86_64.Inv30.R384 : Nat) : Int) ^ 2 -
        (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * (VG.Proof.Mont.wordsVal s.mem base C.x 6 : Int)) := by
      obtain ⟨a, ha⟩ := hg
      obtain ⟨b, hb⟩ := hs'
      exact ⟨b - a, by push_cast; linear_combination hb - ha⟩
    have h3 := Inv52.cancel_pow2' hpr hm2 h2
    rw [VG.Impl.Weierstrass.X86_64.Inv30.R384] at h3
    exact_mod_cast h3

end VG.Proof.Weierstrass.X86_64.Inv30