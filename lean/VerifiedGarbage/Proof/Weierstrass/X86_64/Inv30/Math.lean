module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Pass
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv30.Boundary
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.PassInt

/-!
# The P-384 AVX2 inversion on x86-64: a pass's words as integers

The words a pass's halves leave (`firstHalf_ok`, `secondHalf_ok`) are those of the half-delta
divsteps (`Proof/Divstep52`) on the integers `f`, `g`: the second half from the state `s₁` its
group starts from and the first group's matrix `T` (`half2_words`), the first half from the state
the pass starts from (`half1_words`). `vg_inv6_ifma`'s facts about its hand-over and second group
(`Inv52.group_words`, `col_word`, `v_field`) are those of this code too; the next low words are
`next_low`'s (`Inv30/Boundary.lean`).
-/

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
  ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false, fun _ => 0, fun _ => 0,
    fun _ => 0⟩, f, g0, fh, gh, w⟩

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

end VG.Proof.Weierstrass.X86_64.Inv30
