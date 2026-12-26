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

end VG.Proof.Weierstrass.X86_64.Inv30
