module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Pass
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Boundary
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.PassInt
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.X86_64.Inline

/-!
# The P-384 AVX2 inversion on x86-64: a pass's words as integers

The words a pass's halves leave (`firstHalf_ok`, `secondHalf_ok`) are those of the half-delta
divsteps (`Proof/Divstep52`) on the integers `f`, `g`: the second half from the state `s₁` its
group starts from and the first group's matrix `T` (`half2_words`), the first half from the state
the pass starts from (`half1_words`). `vg_inv6_ifma`'s facts about its hand-over and second group
(`Inv52.group_words`, `col_word`, `v_field`) are those of this code too; the next low words are
`next_low`'s (`Inv30/Boundary.lean`).
-/

-- separate module: the update's lane arithmetic and the loop, apart from the start (`Main`), which rebuilds without them.

@[expose] public section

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
