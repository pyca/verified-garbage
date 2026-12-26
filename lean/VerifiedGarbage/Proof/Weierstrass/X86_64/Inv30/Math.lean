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
