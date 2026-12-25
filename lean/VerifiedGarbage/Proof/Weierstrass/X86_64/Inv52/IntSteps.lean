module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Pass

/-!
# The P-384 IFMA inversion on x86-64: a pass's steps, as integers

The words a pass starts from are those of an integer state `(y, f, g)` (`PIn.OfState`): the low
words of `f` and `g` and the counter. The pass's steps and the scalar work between them then
give the words of `-2` times the matrix of the 51 half-delta divsteps from that state, and the
counter after them (`steps_mat`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Divstep52 (Regs Word sar run mat halfDelta Mat TenRep ScaledRep)
local notation "word" => VG.Proof.Divstep52.word
local notation "DS" => VG.Proof.Divstep52.State

/-! ## Words -/

theorem nat_and_mask (x j k : Nat) : x &&& ((2 ^ k - 1) * 2 ^ j) = x / 2 ^ j % 2 ^ k * 2 ^ j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : j ≤ i
  · simp only [h, decide_true, Bool.true_and, Nat.sub_add_cancel h]
    cases x.testBit i <;> simp
  · simp [h]

theorem and_c0 (X : Int) : word X &&& 0x7fffffc0 = word (X / 64 % 2 ^ 25 * 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x7fffffc0 : BitVec 64).toNat = (2 ^ 25 - 1) * 2 ^ 6 from rfl, nat_and_mask]
  zify
  rw [VG.Proof.Divstep52.word_toNat, VG.Proof.Divstep52.word_toNat]
  push_cast
  omega

theorem and_80 (X : Int) : word X &&& 0xffffff80 = word (X / 128 % 2 ^ 25 * 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xffffff80 : BitVec 64).toNat = (2 ^ 25 - 1) * 2 ^ 7 from rfl, nat_and_mask]
  zify
  rw [VG.Proof.Divstep52.word_toNat, VG.Proof.Divstep52.word_toNat]
  push_cast
  omega

theorem and_26 (X : Int) : word X &&& 0x3ffffff = word (X % 2 ^ 26) := by
  rw [show (0x3ffffff : BitVec 64) = word (2 ^ 26 - 1) from rfl]
  exact VG.Proof.Divstep52.word_and_low X (by norm_num)

theorem and_25 (X : Int) : word X &&& 0x1ffffff = word (X % 2 ^ 25) := by
  rw [show (0x1ffffff : BitVec 64) = word (2 ^ 25 - 1) from rfl]
  exact VG.Proof.Divstep52.word_and_low X (by norm_num)

theorem low_a (F : Int) : (word F <<< 38) >>> 32 = word (64 * (F % 2 ^ 26)) := by
  rw [VG.Proof.Divstep52.word_shl, VG.Proof.Divstep52.word_shr]; congr 1; omega

theorem low_b (G : Int) :
    ((word G <<< 38) >>> 31) ||| (1 : BitVec 64) <<< (60 : Nat) = word (128 * (G % 2 ^ 26) + 2 ^ 60) := by
  rw [VG.Proof.Divstep52.word_shl, VG.Proof.Divstep52.word_shr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, show ((1 : BitVec 64) <<< (60 : Nat)).toNat = 2 ^ 60 from rfl]
  have h := VG.Proof.Divstep52.word_toNat (G * 2 ^ 38 % 2 ^ 64 / 2 ^ 31)
  have h' := VG.Proof.Divstep52.word_toNat (128 * (G % 2 ^ 26) + 2 ^ 60)
  have lt : (word (G * 2 ^ 38 % 2 ^ 64 / 2 ^ 31)).toNat < 2 ^ 60 := by omega
  rw [Nat.or_comm, show (2 : Nat) ^ 60 = 2 ^ 60 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt lt 1]
  omega

/-! ## A group of steps -/

theorem doit_run {w : Regs Word} {s : DS} (h : TenRep w s) (hs : s.Fits (2 ^ 56)) (n : Nat)
    (hy : |s.y| + n ≤ 2 ^ 62) : TenRep (Nat.repeat doitStep n w) (run halfDelta s n) :=
  VG.Proof.Divstep52.repeat_rep (R := fun _ => TenRep) (by norm_num)
    (fun _ _ _ h hs hy => by rw [doitStep_eq h.1]; exact VG.Proof.Divstep52.ten_step h hs hy) h hs n hy

theorem pow_mul_pow {a b c : Nat} (h : a + b = c) : (2 : Int) ^ a * 2 ^ b = 2 ^ c := by rw [← pow_add, h]

/-- `N` steps from the low `N` bits of `f` and `g`, the mark at `2^53` above `g`: the registers
hold the state after the steps from the low bits, and above it the second column of the steps'
matrix. -/
theorem group_words {N : Nat} (hN : 1 ≤ N) (h26 : N ≤ 26) (s : DS) (ho : s.f % 2 = 1)
    (hy : |s.y| + N ≤ 2 ^ 62) :
    ∃ e : Int, (e = 0 ∨ e = 1) ∧
      Nat.repeat doitStep N ⟨word (64 * (s.f % 2 ^ N)), word (128 * (s.g % 2 ^ N) + 2 ^ 60), word s.y⟩ =
        ⟨word (64 * (run halfDelta (s.low N) N).f + 2 ^ (59 - N) * (mat halfDelta s N).v),
          word (128 * (run halfDelta (s.low N) N).g + e + 2 ^ (60 - N) * (mat halfDelta s N).r),
          word (run halfDelta s N).y⟩ := by
  have hp : (0 : Int) < 2 ^ N := by positivity
  have hp26 : (2 : Int) ^ N ≤ 2 ^ 26 := pow_le_pow_right₀ (by norm_num) h26
  obtain ⟨ml, my⟩ := VG.Proof.Divstep52.mat_low halfDelta s ho N
  have o0 : (s.low N).f % 2 = 1 := by
    simp only [VG.Proof.Divstep52.State.low]
    exact (VG.Proof.Divstep52.low_facts hN s.f).2.2.trans ho
  have ep := VG.Proof.Divstep52.run_packed halfDelta (s.low N) o0 N (2 ^ (53 - N))
  have m53 : (2 : Int) ^ (53 - N) * 2 ^ N = 2 ^ 53 := pow_mul_pow (by omega)
  have f0 := Int.emod_nonneg s.f hp.ne'
  have f1 := Int.emod_lt_of_pos s.f hp
  have g0 := Int.emod_nonneg s.g hp.ne'
  have g1 := Int.emod_lt_of_pos s.g hp
  have rep : TenRep ⟨word (64 * (s.f % 2 ^ N)), word (128 * (s.g % 2 ^ N) + 2 ^ 60), word s.y⟩
      ⟨(s.low N).y, (s.low N).f, (s.low N).g + 2 ^ (53 - N) * 2 ^ N⟩ := by
    refine ⟨⟨rfl, .inl ?_⟩, rfl⟩
    simp only [VG.Proof.Divstep52.State.low]
    rw [m53]; congr 1; ring
  have fits : (⟨(s.low N).y, (s.low N).f, (s.low N).g + 2 ^ (53 - N) * 2 ^ N⟩ : DS).Fits (2 ^ 56) := by
    refine ⟨o0, ?_, ?_, ?_, ?_⟩ <;> simp only [VG.Proof.Divstep52.State.low, m53] <;> omega
  have R := doit_run rep fits N (by simpa [VG.Proof.Divstep52.State.low] using hy)
  rw [ep] at R
  obtain ⟨⟨ra, rg⟩, rc⟩ := R
  simp only at ra rg rc
  rw [ml] at ra rg
  have e1 : (64 : Int) * 2 ^ (53 - N) = 2 ^ (59 - N) := by
    rw [show (64 : Int) = 2 ^ 6 by norm_num]; exact pow_mul_pow (by omega)
  have e2 : (128 : Int) * 2 ^ (53 - N) = 2 ^ (60 - N) := by
    rw [show (128 : Int) = 2 ^ 7 by norm_num]; exact pow_mul_pow (by omega)
  obtain ⟨e, he, hg⟩ : ∃ e : Int, (e = 0 ∨ e = 1) ∧ (Nat.repeat doitStep N
      ⟨word (64 * (s.f % 2 ^ N)), word (128 * (s.g % 2 ^ N) + 2 ^ 60), word s.y⟩).g =
      word (128 * (run halfDelta (s.low N) N).g + e + 2 ^ (60 - N) * (mat halfDelta s N).r) := by
    rcases rg with h | h
    · exact ⟨0, .inl rfl, by rw [h, ← e2]; congr 1; ring⟩
    · exact ⟨1, .inr rfl, by rw [h, ← e2]; congr 1; ring⟩
  refine ⟨e, he, ?_⟩
  cases hr : Nat.repeat doitStep N ⟨word (64 * (s.f % 2 ^ N)), word (128 * (s.g % 2 ^ N) + 2 ^ 60), word s.y⟩
  rw [hr] at ra hg rc
  simp only at ra hg rc
  rw [ra, hg, rc, my, ← e1]
  congr 2; ring

/-! ## Between the groups -/

section
open VG.Proof.Divstep52 (word_add word_mul word_sub word_neg word_two word_three word_zero word_of_toNat
  word_shl word_toNat word_congr sar_word field_high sx32 sx32_word)

theorem fiW_inv40 (f : Word) : fiW f = VG.Proof.Divstep52.inv40 f := by
  have e1 : f + f * BitVec.ofNat 64 2 = 3 * f := by
    rw [← word_of_toNat f, show BitVec.ofNat 64 2 = word 2 from rfl, word_three, word_mul, word_mul,
      word_add]
    congr 1; ring
  have e2 : ∀ x : Word, x * (0 - f * x + 2) = x * (2 - f * x) := by
    intro x
    rw [← word_of_toNat f, ← word_of_toNat x, word_two, ← word_zero, word_mul, word_sub, word_add,
      word_sub, word_mul, word_mul]
    congr 1; ring
  simp only [fiW, xi, x0, VG.Proof.Divstep52.inv40, nstep, e1, e2]

theorem fi_word {a : Int} (ha : a % 2 = 1) : ∃ i : Int, fiW (word a) = word i ∧ (2 : Int) ^ 40 ∣ i * a - 1 := by
  rw [fiW_inv40]; exact VG.Proof.Divstep52.inv40_word ha

/-- A column of a group's matrix from the other: `u = (X - v g) / f` modulo `2^32`. -/
theorem col_word {X u v g f i Z : Int} (hX : X - v * g = u * f + 2 ^ 32 * Z) (hi : (2 : Int) ^ 40 ∣ i * f - 1)
    (h1 : -2 ^ 31 ≤ u) (h2 : u < 2 ^ 31) : sx32 ((word X - word v * word g) * word i) = word u := by
  rw [word_mul, word_sub, word_mul]
  apply sx32_word _ h1 h2
  rw [hX]
  have k : (2 : Int) ^ 32 ∣ 2 ^ 40 := by norm_num
  convert ((k.trans hi).mul_left u).add (Dvd.intro (Z * i) rfl : (2 : Int) ^ 32 ∣ 2 ^ 32 * (Z * i)) using 1
  ring

theorem and_c0' (Y : Int) : word (64 * Y) &&& 0xffffffffffffffc0 = word (64 * Y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xffffffffffffffc0 : BitVec 64).toNat = (2 ^ 58 - 1) * 2 ^ 6 from rfl,
    nat_and_mask]
  zify
  rw [word_toNat]
  push_cast
  omega

theorem and_80' (Y e : Int) (h0 : 0 ≤ e) (h1 : e < 128) :
    word (128 * Y + e) &&& 0xffffffffffffff80 = word (128 * Y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xffffffffffffff80 : BitVec 64).toNat = (2 ^ 57 - 1) * 2 ^ 7 from rfl,
    nat_and_mask]
  zify
  rw [word_toNat, word_toNat]
  push_cast
  omega

theorem sx_eq (x : Word) : sxW x = sx32 x := rfl

theorem v_field {x v : Int} (k : Nat) (hk : 1 ≤ k) (hk' : k ≤ 36) (h1 : -2 ^ (k - 1) ≤ x) (h2 : x < 2 ^ (k - 1))
    (hv : |v| ≤ 2 ^ 26) : (word (x + 2 ^ k * v) + word (2 ^ (k - 1))).sshiftRight k = word v := by
  have pk : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have p36 : (2 : Int) ^ k ≤ 2 ^ 36 := pow_le_pow_right₀ (by norm_num) hk'
  have p0 : (0 : Int) < 2 ^ (k - 1) := by positivity
  rw [abs_le] at hv
  have b1 : -2 ^ 62 ≤ 2 ^ k * v := by nlinarith
  have b2 : 2 ^ k * v ≤ 2 ^ 62 := by nlinarith
  rw [word_add]
  change sar _ k = _
  rw [sar_word (by omega) (by omega), show x + 2 ^ k * v + 2 ^ (k - 1) = x + 2 ^ k * v + 2 ^ (k - 1) from rfl,
    field_high (by omega) (by omega)]

end

/-! ## The entries' bounds

A column `(a, b)` of the half-delta steps' matrix stays in a polygon scaled by `2^n` that each kind
of step (`a, b ↦ 2a, b`; `2a, b + a`; `2b, b - a`) maps into its double: its entries are at least
`-2^(n-1)`, so `-2` times them is below `2^52` after `51` steps, and the lanes' encoding of an
entry by its low `52` bits and its sign is exact. -/

/-- The polygon. -/
def ColOk (N a b : Int) : Prop :=
  -N ≤ 2 * a ∧ -N ≤ 2 * b ∧ a ≤ N ∧ b ≤ N ∧ a - 2 * b ≤ N ∧ a - b ≤ N ∧ b - a ≤ N

theorem ColOk.step {N a b : Int} (h : ColOk N a b) (k : VG.Proof.Divstep52.Kind) (hk : k = VG.Proof.Divstep52.halfKind)
    (t : DS) :
    ColOk (2 * N) ((VG.Proof.Divstep52.stepMat k t).u * a + (VG.Proof.Divstep52.stepMat k t).v * b)
      ((VG.Proof.Divstep52.stepMat k t).q * a + (VG.Proof.Divstep52.stepMat k t).r * b) := by
  subst hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold VG.Proof.Divstep52.stepMat
  split_ifs <;>
    simp only [VG.Proof.Divstep52.halfKind, VG.Proof.Divstep52.sign, Bool.false_eq_true, ite_false, ite_true] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mat_cols (s : DS) (n : Nat) :
    ColOk (2 ^ n) (mat halfDelta s n).u (mat halfDelta s n).q ∧
      ColOk (2 ^ n) (mat halfDelta s n).v (mat halfDelta s n).r := by
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> simp only [mat, Mat.one, ColOk] <;> norm_num
  | succ n ih =>
    rw [VG.Proof.Divstep52.mat_succ, pow_succ, mul_comm _ (2 : Int)]
    exact ⟨ih.1.step _ rfl _, ih.2.step _ rfl _⟩

/-- `-2` times an entry after `51` steps is in `[-2^52, 2^52)`. -/
theorem mat51_entries (s : DS) :
    let T := mat halfDelta s 51
    (-2 ^ 52 ≤ -2 * T.u ∧ -2 * T.u < 2 ^ 52) ∧ (-2 ^ 52 ≤ -2 * T.v ∧ -2 * T.v < 2 ^ 52) ∧
      (-2 ^ 52 ≤ -2 * T.q ∧ -2 * T.q < 2 ^ 52) ∧ (-2 ^ 52 ≤ -2 * T.r ∧ -2 * T.r < 2 ^ 52) := by
  obtain ⟨⟨a1, a2, a3, a4, -⟩, ⟨b1, b2, b3, b4, -⟩⟩ := mat_cols s 51
  norm_num at *
  omega

/-! ## The pass's matrix -/

section
open VG.Proof.Divstep52 (word_add word_mul word_sub word_neg word_zero word_of_toNat word_shl word_shr
  word_toNat word_dvd shr_dvd mat_spec mat_low mat_rowsLe run_low_abs_lt run_odd run_y_abs_le run_split
  low_facts sx32)

theorem or_60 {Y : Int} (h0 : 0 ≤ Y) (h1 : Y < 2 ^ 25) :
    word (128 * Y) ||| (1 : BitVec 64) <<< (60 : Nat) = word (128 * Y + 2 ^ 60) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, show ((1 : BitVec 64) <<< (60 : Nat)).toNat = 2 ^ 60 from rfl]
  have h := word_toNat (128 * Y)
  have h' := word_toNat (128 * Y + 2 ^ 60)
  have lt : (word (128 * Y)).toNat < 2 ^ 60 := by omega
  rw [Nat.or_comm, show (2 : Nat) ^ 60 = 2 ^ 60 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt lt 1]
  omega

namespace PIn

/-- The words of a pass's start from the integer state `s`: the low bits of `f` and `g` and the
counter. -/
def OfState (P : PIn) (s : DS) : Prop :=
  P.f = word (s.f % 2 ^ 26) ∧ P.g0 = word (s.g % 2 ^ 26) ∧ P.fh = word s.f >>> 26 ∧ P.gh = word s.g >>> 26 ∧
    P.w = ⟨word (64 * (s.f % 2 ^ 26)), word (128 * (s.g % 2 ^ 26) + 2 ^ 60), word s.y⟩

/-- The high bits of a number above its low `26`, modulo `2^38`. -/
theorem hi_dvd (F : Int) : (2 : Int) ^ 38 ∣ ((word F >>> 26).toNat : Int) - F / 2 ^ 26 :=
  shr_dvd (n := 26) (k := 38) (word_dvd F)

/-- The low `25` bits of the numbers after the first group from the words of the hand-over: the
first column of the group's matrix from the second (`γ`). -/
theorem mid_dvd {f g f' u v FH FHn GH GHn i : Int} (hm : 2 ^ 26 * f' = u * (f % 2 ^ 26) + v * (g % 2 ^ 26))
    (hi : (2 : Int) ^ 40 ∣ i * (f % 2 ^ 26) - 1) (hF : (2 : Int) ^ 38 ∣ FHn - FH) (hG : (2 : Int) ^ 38 ∣ GHn - GH) :
    (2 : Int) ^ 25 ∣ (f' + (u * FH + v * GH)) - (f' + v * ((GHn - g % 2 ^ 26 * i * FHn) % 2 ^ 25)) := by
  generalize f % 2 ^ 26 = f0 at *
  generalize g % 2 ^ 26 = g0 at *
  have d1 : (2 : Int) ^ 26 ∣ u + v * g0 * i := by
    have : (2 : Int) ^ 26 ∣ 2 ^ 40 := by norm_num
    convert (Dvd.intro (f' * i) rfl : (2 : Int) ^ 26 ∣ 2 ^ 26 * (f' * i)).sub ((this.trans hi).mul_left u) using 1
    linear_combination (-i) * hm
  have e : (GHn - g0 * i * FHn) % 2 ^ 25 = (GHn - g0 * i * FHn) - 2 ^ 25 * ((GHn - g0 * i * FHn) / 2 ^ 25) := by
    omega
  rw [e]
  have k1 : (2 : Int) ^ 25 ∣ 2 ^ 26 := by norm_num
  have k2 : (2 : Int) ^ 25 ∣ 2 ^ 38 := by norm_num
  convert ((((k1.trans d1).mul_right FH).add ((k2.trans hF).mul_left (v * g0 * i))).sub
    ((k2.trans hG).mul_left v)).add (Dvd.intro (v * ((GHn - g0 * i * FHn) / 2 ^ 25)) rfl) using 1
  ring

theorem s_eq (s : DS) (N : Nat) :
    s = ⟨(s.low N).y, (s.low N).f + s.f / 2 ^ N * 2 ^ N, (s.low N).g + s.g / 2 ^ N * 2 ^ N⟩ := by
  obtain ⟨y, f, g⟩ := s
  simp only [VG.Proof.Divstep52.State.low, VG.Proof.Divstep52.State.mk.injEq, true_and]
  constructor
  · linarith [Int.mul_ediv_add_emod f (2 ^ N)]
  · linarith [Int.mul_ediv_add_emod g (2 ^ N)]

/-- The first group and the hand-over, as integers: after them the words are the second
group's start from the state after `26` steps. -/
theorem hand_words (P : PIn) {s : DS} (h : P.OfState s) (ho : s.f % 2 = 1) (hy : |s.y| + 51 ≤ 2 ^ 62) :
    ∃ e : Int, (e = 0 ∨ e = 1) ∧
      P.w1 = ⟨word (64 * (run halfDelta (s.low 26) 26).f + 2 ^ 33 * (mat halfDelta s 26).v),
        word (128 * (run halfDelta (s.low 26) 26).g + e + 2 ^ 34 * (mat halfDelta s 26).r),
        word (run halfDelta s 26).y⟩ ∧
      P.v1 = word (mat halfDelta s 26).v ∧ P.r1 = word (mat halfDelta s 26).r ∧
      P.a2 = word (64 * ((run halfDelta s 26).f % 2 ^ 25)) ∧
      P.b2 = word (128 * ((run halfDelta s 26).g % 2 ^ 25)) := by
  obtain ⟨hf, hg0, hfh, hgh, hw⟩ := h
  obtain ⟨e, he, G1⟩ := group_words (N := 26) (by norm_num) (by norm_num) s ho (by omega)
  simp only [show 59 - 26 = 33 from rfl, show 60 - 26 = 34 from rfl] at G1
  have w1 : P.w1 = ⟨word (64 * (run halfDelta (s.low 26) 26).f + 2 ^ 33 * (mat halfDelta s 26).v),
      word (128 * (run halfDelta (s.low 26) 26).g + e + 2 ^ 34 * (mat halfDelta s 26).r),
      word (run halfDelta s 26).y⟩ := by unfold w1; rw [hw]; exact G1
  have o0 : (s.low 26).f % 2 = 1 := by
    simp only [VG.Proof.Divstep52.State.low]; exact (low_facts (N := 26) (by norm_num) s.f).2.2.trans ho
  obtain ⟨bf, bg⟩ := run_low_abs_lt halfDelta s ho (N := 26) (by norm_num) 26
  obtain ⟨n1, n2⟩ := mat_rowsLe halfDelta s 26
  obtain ⟨ml, my⟩ := mat_low halfDelta s ho 26
  obtain ⟨m1, m2⟩ := mat_spec halfDelta (s.low 26) o0 26
  rw [ml] at m1 m2
  have rs := run_split halfDelta (s.low 26) o0 26 (s.f / 2 ^ 26) (s.g / 2 ^ 26)
  rw [← s_eq, ml] at rs
  generalize run halfDelta (s.low 26) 26 = t0 at *
  generalize mat halfDelta s 26 = T at *
  have au := abs_nonneg T.u; have av := abs_nonneg T.v; have aq := abs_nonneg T.q; have ar := abs_nonneg T.r
  have v1 : P.v1 = word T.v := by
    unfold v1 v1W; rw [w1]
    exact v_field 33 (by norm_num) (by norm_num) (by rw [abs_lt] at bf; norm_num; omega)
      (by rw [abs_lt] at bf; norm_num; omega) (by omega)
  have r1 : P.r1 = word T.r := by
    unfold r1 r1W; rw [w1]
    exact v_field 34 (by norm_num) (by norm_num) (by rw [abs_lt] at bg; norm_num; omega)
      (by rw [abs_lt] at bg; norm_num; omega) (by omega)
  obtain ⟨i, hi, hid⟩ := fi_word (a := s.f % 2 ^ 26) (by omega)
  have gam : P.gam = word ((((word s.g >>> 26).toNat : Int) - s.g % 2 ^ 26 * i *
      ((word s.f >>> 26).toNat : Int)) % 2 ^ 25) := by
    unfold gam gamW
    rw [hf, hg0, hfh, hgh, hi, ← word_of_toNat (word s.f >>> 26), ← word_of_toNat (word s.g >>> 26), word_mul,
      word_mul, word_sub, and_25, word_of_toNat, word_of_toNat]
    simp only [Nat.cast_ofNat]
  have dF := mid_dvd m1 hid (hi_dvd s.f) (hi_dvd s.g)
  have dG := mid_dvd (u := T.q) (v := T.r) (f' := t0.g) m2 hid (hi_dvd s.f) (hi_dvd s.g)
  generalize (((word s.g >>> 26).toNat : Int) - s.g % 2 ^ 26 * i * ((word s.f >>> 26).toNat : Int)) % 2 ^ 25 = γ
    at gam dF dG
  have hF1 : (run halfDelta s 26).f = t0.f + (T.u * (s.f / 2 ^ 26) + T.v * (s.g / 2 ^ 26)) := by rw [rs]
  have hG1 : (run halfDelta s 26).g = t0.g + (T.q * (s.f / 2 ^ 26) + T.r * (s.g / 2 ^ 26)) := by rw [rs]
  rw [← hF1] at dF; rw [← hG1] at dG
  refine ⟨e, he, w1, v1, r1, ?_, ?_⟩
  · unfold a2 a2W
    rw [w1, v1, gam, word_shl, word_mul, word_add, and_c0]
    congr 1
    rw [show T.v * (γ * 2 ^ 6) + (64 * t0.f + 2 ^ 33 * T.v) = 64 * (T.v * γ + t0.f + 2 ^ 27 * T.v) by ring]
    generalize T.v * γ = X at *
    omega
  · unfold b2 b2W
    rw [w1, r1, gam, word_shl, word_add, word_mul, word_add, and_80]
    congr 1
    rw [show T.r * (γ * 2 ^ 6 + γ * 2 ^ 6) + (128 * t0.g + e + 2 ^ 34 * T.r) =
      128 * (T.r * γ + t0.g + 2 ^ 27 * T.r) + e by ring]
    generalize T.r * γ = X at *
    omega

theorem shr7 {Y : Int} (h0 : 0 ≤ Y) (h1 : Y < 2 ^ 25) : word (128 * Y) >>> 7 = word Y := by
  rw [word_shr]; congr 1; omega

theorem shr6 {Y : Int} (h0 : 0 ≤ Y) (h1 : Y < 2 ^ 25) : word (64 * Y) >>> 6 = word Y := by
  rw [word_shr]; congr 1; omega

theorem nd2_word (v : Int) : nd2 (word v) = word (-2 * v) := by
  unfold nd2; rw [word_add, ← word_zero, word_sub]; congr 1; ring

theorem uW_eq (p fi : Word) : uW p fi = nd2 (sx32 (p * fi)) := rfl

theorem I_A (P : PIn) : P.I.A = P.w3.a := by unfold PIn.I; rfl
theorem I_B (P : PIn) : P.I.B = P.w3.g := by unfold PIn.I; rfl
theorem I_c (P : PIn) : P.I.c = P.w3.c := by unfold PIn.I; rfl
theorem I_g0b (P : PIn) : P.I.g0b = P.b2 >>> 7 := by unfold PIn.I; rfl
theorem I_fib (P : PIn) : P.I.fib = fiW (P.a2 >>> 6) := by unfold PIn.I; rfl
theorem I_u1 (P : PIn) : P.I.u1 = uW (pW P.v1 P.g0 P.w1.a 0xffffffffffffffc0 20) (fiW P.f) := by
  unfold PIn.I; rfl
theorem I_q1 (P : PIn) : P.I.q1 = uW (pW P.r1 P.g0 P.w1.g 0xffffffffffffff80 19) (fiW P.f) := by
  unfold PIn.I; rfl
theorem I_v1 (P : PIn) : P.I.v1 = nd2 P.v1 := by unfold PIn.I; rfl
theorem I_r1 (P : PIn) : P.I.r1 = nd2 P.r1 := by unfold PIn.I; rfl

/-- The bounds of a matrix's entries from those of its rows. -/
theorem rows_bounds {T : Mat} {B : Int} (h : T.RowsLe B) :
    -B ≤ T.u ∧ T.u ≤ B ∧ -B ≤ T.v ∧ T.v ≤ B ∧ -B ≤ T.q ∧ T.q ≤ B ∧ -B ≤ T.r ∧ T.r ≤ B := by
  obtain ⟨h1, h2⟩ := h
  have := abs_nonneg T.u; have := abs_nonneg T.v; have := abs_nonneg T.q; have := abs_nonneg T.r
  have := le_abs_self T.u; have := neg_abs_le T.u; have := le_abs_self T.v; have := neg_abs_le T.v
  have := le_abs_self T.q; have := neg_abs_le T.q; have := le_abs_self T.r; have := neg_abs_le T.r
  omega

/-- The pass's steps, as integers: the words of `-2` times the matrix of `51` steps from the
state, and the counter after them. -/
theorem steps_mat (P : PIn) {s : DS} (h : P.OfState s) (ho : s.f % 2 = 1) (hy : |s.y| + 51 ≤ 2 ^ 62) :
    P.I.a1 = word (-2 * (mat halfDelta s 51).u) ∧ P.I.a2 = word (-2 * (mat halfDelta s 51).v) ∧
      P.I.a3 = word (-2 * (mat halfDelta s 51).q) ∧ P.I.a4 = word (-2 * (mat halfDelta s 51).r) ∧
      P.I.c = word (run halfDelta s 51).y := by
  obtain ⟨e, he, w1, v1, r1, a2, b2⟩ := hand_words P h ho hy
  obtain ⟨hf, hg0, -, -, hw⟩ := h
  have o0 : (s.low 26).f % 2 = 1 := by
    simp only [VG.Proof.Divstep52.State.low]; exact (low_facts (N := 26) (by norm_num) s.f).2.2.trans ho
  obtain ⟨bf, bg⟩ := run_low_abs_lt halfDelta s ho (N := 26) (by norm_num) 26
  obtain ⟨n1, n2⟩ := mat_rowsLe halfDelta s 26
  obtain ⟨ml, -⟩ := mat_low halfDelta s ho 26
  obtain ⟨m1, m2⟩ := mat_spec halfDelta (s.low 26) o0 26
  rewrite [ml] at m1 m2
  -- the second group
  have o1 := run_odd halfDelta s ho 26
  have hy1 := run_y_abs_le halfDelta s 26
  obtain ⟨e', he', G2⟩ := group_words (N := 25) (by norm_num) (by norm_num) (run halfDelta s 26) o1
    (by omega)
  simp only [show 59 - 25 = 34 from rfl, show 60 - 25 = 35 from rfl] at G2
  have p25 : (0 : Int) < 2 ^ 25 := by norm_num
  have f1 := Int.emod_nonneg (run halfDelta s 26).f p25.ne'
  have f2 := Int.emod_lt_of_pos (run halfDelta s 26).f p25
  have g1 := Int.emod_nonneg (run halfDelta s 26).g p25.ne'
  have g2 := Int.emod_lt_of_pos (run halfDelta s 26).g p25
  have w3 : P.w3 = ⟨word (64 * (run halfDelta ((run halfDelta s 26).low 25) 25).f +
        2 ^ 34 * (mat halfDelta (run halfDelta s 26) 25).v),
      word (128 * (run halfDelta ((run halfDelta s 26).low 25) 25).g + e' +
        2 ^ 35 * (mat halfDelta (run halfDelta s 26) 25).r),
      word (run halfDelta (run halfDelta s 26) 25).y⟩ := by
    unfold w3 w2; rewrite [a2, b2, or_60 g1 g2, w1]; exact G2
  have o1' : ((run halfDelta s 26).low 25).f % 2 = 1 := by
    simp only [VG.Proof.Divstep52.State.low]; exact (low_facts (N := 25) (by norm_num) _).2.2.trans o1
  obtain ⟨cf, cg⟩ := run_low_abs_lt halfDelta (run halfDelta s 26) o1 (N := 25) (by norm_num) 25
  obtain ⟨k1, k2⟩ := mat_rowsLe halfDelta (run halfDelta s 26) 25
  obtain ⟨ml', my'⟩ := mat_low halfDelta (run halfDelta s 26) o1 25
  obtain ⟨m1', m2'⟩ := mat_spec halfDelta ((run halfDelta s 26).low 25) o1' 25
  rewrite [ml'] at m1' m2'
  have e51 : mat halfDelta s 51 = (mat halfDelta (run halfDelta s 26) 25).mul (mat halfDelta s 26) := by
    rw [show 51 = 26 + 25 from rfl, VG.Proof.Divstep52.mat_add, VG.Proof.Divstep52.halfDelta_drop]
  have y51 : run halfDelta s 51 = run halfDelta (run halfDelta s 26) 25 := by
    rw [show 51 = 26 + 25 from rfl, VG.Proof.Divstep52.run_add, VG.Proof.Divstep52.halfDelta_drop]
  obtain ⟨i, hi, hid⟩ := fi_word (a := s.f % 2 ^ 26) (by omega)
  obtain ⟨i', hi', hid'⟩ := fi_word (a := (run halfDelta s 26).f % 2 ^ 25) (by omega)
  rewrite [e51, y51]
  generalize run halfDelta (s.low 26) 26 = t0 at *
  generalize mat halfDelta s 26 = T at *
  generalize run halfDelta ((run halfDelta s 26).low 25) 25 = t1 at *
  generalize mat halfDelta (run halfDelta s 26) 25 = T' at *
  have au := abs_nonneg T.u; have av := abs_nonneg T.v; have aq := abs_nonneg T.q; have ar := abs_nonneg T.r
  have au' := abs_nonneg T'.u; have av' := abs_nonneg T'.v; have aq' := abs_nonneg T'.q
  have ar' := abs_nonneg T'.r
  rewrite [abs_lt] at bf bg cf cg
  simp only [VG.Proof.Divstep52.State.low] at m1 m2 m1' m2'
  -- the boundary's words
  obtain ⟨b1, b2', b3, b4, b5, b6, b7, b8⟩ := rows_bounds (B := 2 ^ 26) ⟨n1, n2⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := rows_bounds (B := 2 ^ 25) ⟨k1, k2⟩
  have hA : P.I.A = word (64 * (t1.f + 2 ^ 28 * T'.v)) :=
    (I_A P).trans ((congrArg Regs.a w3).trans (congrArg word (by ring)))
  have hB : P.I.B = word (128 * (t1.g + 2 ^ 28 * T'.r) + e') :=
    (I_B P).trans ((congrArg Regs.g w3).trans (congrArg word (by ring)))
  have hg0b : P.I.g0b = word ((run halfDelta s 26).g % 2 ^ 25) := by
    rw [I_g0b, b2, shr7 g1 g2]
  have hfib : P.I.fib = word i' := by
    rw [I_fib, a2, shr6 f1 f2, hi']
  have v2 : P.I.v2 = word T'.v := by
    unfold BIn.v2; rewrite [I_A, w3]
    exact v_field 34 (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega) (by omega)
  have r2 : P.I.r2 = word T'.r := by
    unfold BIn.r2; rewrite [I_B, w3]
    exact v_field 35 (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega) (by omega)
  have u2 : P.I.u2 = word T'.u := by
    unfold BIn.u2 pW
    rewrite [v2, hA, hg0b, hfib, and_c0', word_shl, sx_eq]
    exact col_word (Z := 2 ^ 21 * T'.v) (by linear_combination m1') hid' (by omega) (by omega)
  have q2 : P.I.q2 = word T'.q := by
    unfold BIn.q2 pW
    rewrite [r2, hB, hg0b, hfib, and_80' _ _ (by omega) (by omega), word_shl, sx_eq]
    exact col_word (Z := 2 ^ 21 * T'.r) (by linear_combination m2') hid' (by omega) (by omega)
  have u1 : P.I.u1 = word (-2 * T.u) := by
    rewrite [I_u1, uW_eq]; unfold pW
    rewrite [v1, w1, hg0, hf, hi, show 64 * t0.f + 2 ^ 33 * T.v = 64 * (t0.f + 2 ^ 27 * T.v) by ring, and_c0',
      word_shl, col_word (u := T.u) (Z := 2 ^ 21 * T.v) (by linear_combination m1) hid (by omega) (by omega), nd2_word]
    rfl
  have q1 : P.I.q1 = word (-2 * T.q) := by
    rewrite [I_q1, uW_eq]; unfold pW
    rewrite [r1, w1, hg0, hf, hi, show 128 * t0.g + e + 2 ^ 34 * T.r = 128 * (t0.g + 2 ^ 27 * T.r) + e by ring,
      and_80' _ _ (by omega) (by omega), word_shl,
      col_word (u := T.q) (Z := 2 ^ 21 * T.r) (by linear_combination m2) hid (by omega) (by omega), nd2_word]
    rfl
  have V1 : P.I.v1 = word (-2 * T.v) := by rw [I_v1, v1, nd2_word]
  have R1 : P.I.r1 = word (-2 * T.r) := by rw [I_r1, r1, nd2_word]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold BIn.a1; rewrite [u2, u1, v2, q1, word_mul, word_mul, word_add]; exact congrArg word (by simp only [Mat.mul]; ring)
  · unfold BIn.a2; rewrite [u2, V1, v2, R1, word_mul, word_mul, word_add]; exact congrArg word (by simp only [Mat.mul]; ring)
  · unfold BIn.a3; rewrite [q2, u1, r2, q1, word_mul, word_mul, word_add]; exact congrArg word (by simp only [Mat.mul]; ring)
  · unfold BIn.a4; rewrite [q2, V1, r2, R1, word_mul, word_mul, word_add]; exact congrArg word (by simp only [Mat.mul]; ring)
  · have hc := congrArg Regs.c w3
    simp only at hc
    rw [I_c, hc]

end PIn
end

/-! ## The next low words -/

section
open VG.Proof.Divstep52 (word_add word_mul word_sub word_toNat word_of_toNat word_shl sar_word)

theorem sar63_and {P : Int} (h1 : -2 ^ 63 ≤ P) (h2 : P < 2 ^ 63) (x : Word) :
    (word P).sshiftRight 63 &&& x = if P < 0 then x else 0 := by
  have e := sar_word h1 h2 63
  change (word P).sshiftRight 63 = _ at e
  rw [e]
  split_ifs with h
  · rw [show P / 2 ^ 63 = -1 by omega, show word (-1) = BitVec.allOnes 64 from rfl, BitVec.allOnes_and]
  · rw [show P / 2 ^ 63 = 0 by omega, show word 0 = 0 from rfl]; simp

theorem toNat_word_lt {X : Int} (h0 : 0 ≤ X) (h1 : X < 2 ^ 64) : ((word X).toNat : Int) = X := by
  rw [word_toNat]; omega

theorem low_core (A B a b c : Int) (hc : A / 2 ^ 64 + B / 2 ^ 64 + c = (A + B) / 2 ^ 64) :
    2 ^ 12 * ((A / 2 ^ 64 - a + B / 2 ^ 64 + c - b) % 2 ^ 64 % 2 ^ 52) + (A + B) % 2 ^ 64 / 2 ^ 52 =
      (A - a * 2 ^ 64 + (B - b * 2 ^ 64)) / 2 ^ 52 % 2 ^ 64 := by
  have e1 : A / 2 ^ 64 - a + B / 2 ^ 64 + c - b = (A + B - 2 ^ 64 * (a + b)) / 2 ^ 64 := by omega
  have e2 : (A + B) % 2 ^ 64 = (A + B - 2 ^ 64 * (a + b)) % 2 ^ 64 := by omega
  have e3 : A - a * 2 ^ 64 + (B - b * 2 ^ 64) = A + B - 2 ^ 64 * (a + b) := by ring
  rw [e1, e2, e3]
  generalize A + B - 2 ^ 64 * (a + b) = S
  omega

/-- The low word of `(P x + Q y) / 2^52` for words `x`, `y` and signed `P`, `Q`, as `lowWord`'s
128-bit sum finds it. -/
theorem low_part {P Q : Int} (hP1 : -2 ^ 63 ≤ P) (hP2 : P < 2 ^ 63) (hQ1 : -2 ^ 63 ≤ Q) (hQ2 : Q < 2 ^ 63)
    (x y : Word) :
    (((mhi x (word P) - ((word P).sshiftRight 63 &&& x) + mhi y (word Q) +
        (BitVec.ofBool (decide (2 ^ 64 ≤ (mlo x (word P)).toNat + (mlo y (word Q)).toNat))).setWidth 64 -
        ((word Q).sshiftRight 63 &&& y)) <<< 12) |||
      ((mlo x (word P) + mlo y (word Q)) >>> 52)) =
      word ((x.toNat * P + y.toNat * Q) / 2 ^ 52) := by
  rw [sar63_and hP1 hP2, sar63_and hQ1 hQ2]
  have ofn : ∀ n : Nat, BitVec.ofNat 64 n = word n := fun n => (BitVec.ofInt_natCast 64 n).symm
  have ox : ∀ c : Prop, ∀ _ : Decidable c, (BitVec.ofBool (decide c)).setWidth 64 = word (if c then 1 else 0) := by
    intro c _
    by_cases hc : c
    · rw [decide_eq_true hc, ite_eq_left_of_eq_true _ _ (eq_true hc)]; rfl
    · rw [decide_eq_false hc, ite_eq_right_of_eq_false _ _ (eq_false hc)]; rfl
  rw [ox]
  unfold mlo mhi
  have hp := word_toNat P
  have hq := word_toNat Q
  obtain ⟨xn, rfl, hx⟩ : ∃ n : Nat, x = word n ∧ n < 2 ^ 64 := ⟨x.toNat, (word_of_toNat x).symm, x.isLt⟩
  obtain ⟨yn, rfl, hy⟩ : ∃ n : Nat, y = word n ∧ n < 2 ^ 64 := ⟨y.toNat, (word_of_toNat y).symm, y.isLt⟩
  have tx : (word (xn : Int)).toNat = xn := by have := word_toNat xn; omega
  have ty : (word (yn : Int)).toNat = yn := by have := word_toNat yn; omega
  rw [tx, ty, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ofn, ofn, ofn, ofn]
  generalize (word P).toNat = pn at *
  generalize (word Q).toNat = qn at *
  have ite_w : ∀ (c : Prop) [Decidable c] (a : Int), (if c then word a else 0) = word (if c then a else 0) := by
    intro c _ a; split_ifs <;> rfl
  rw [ite_w, ite_w, word_sub, word_add, word_add, word_sub, word_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  generalize hH : (((↑(xn * pn / 2 ^ 64) - if P < 0 then (xn : Int) else 0) + ↑(yn * qn / 2 ^ 64) +
      if 2 ^ 64 ≤ xn * pn % 2 ^ 64 + yn * qn % 2 ^ 64 then 1 else 0) - if Q < 0 then (yn : Int) else 0) = H
  have wH := word_toNat H
  have wL := word_toNat (↑(xn * pn) + ↑(yn * qn))
  have wR := word_toNat ((↑xn * P + ↑yn * Q) / 2 ^ 52)
  have hb : (word (↑(xn * pn) + ↑(yn * qn))).toNat / 2 ^ 52 < 2 ^ 12 := by omega
  rw [show (word H).toNat * 2 ^ 12 % 2 ^ 64 = 2 ^ 12 * ((word H).toNat % 2 ^ 52) by omega,
    ← Nat.two_pow_add_eq_or_of_lt hb]
  have eP : (xn : Int) * P = xn * pn - (if P < 0 then (xn : Int) else 0) * 2 ^ 64 := by
    by_cases sp : P < 0
    · simp only [sp, ite_true]; obtain rfl : P = pn - 2 ^ 64 := by omega
      ring
    · simp only [sp, ite_false]; obtain rfl : P = pn := by omega
      ring
  have eQ : (yn : Int) * Q = yn * qn - (if Q < 0 then (yn : Int) else 0) * 2 ^ 64 := by
    by_cases sq : Q < 0
    · simp only [sq, ite_true]; obtain rfl : Q = qn - 2 ^ 64 := by omega
      ring
    · simp only [sq, ite_false]; obtain rfl : Q = qn := by omega
      ring
  have hc : ((xn * pn / 2 ^ 64 : Nat) : Int) + ((yn * qn / 2 ^ 64 : Nat) : Int) +
      (if 18446744073709551616 ≤ xn * pn % 18446744073709551616 + yn * qn % 18446744073709551616 then 1 else 0) =
        ((xn * pn + yn * qn) / 2 ^ 64 : Nat) := by
    generalize xn * pn = A; generalize yn * qn = B
    split_ifs <;> omega
  zify
  have wL' := word_toNat ((xn : Int) * pn + (yn : Int) * qn)
  rw [wH, wL', wR]
  subst hH
  rw [eP, eQ]
  push_cast
  refine low_core _ _ _ _ _ ?_
  push_cast at hc
  exact hc

/-- `lowWord`: the low word of `(P F + Q G) / 2^52` from limbs 0–2 of `F` and `G`. -/
theorem lowW_eq {P Q F G : Int} (hP1 : -2 ^ 63 ≤ P) (hP2 : P < 2 ^ 63) (hQ1 : -2 ^ 63 ≤ Q) (hQ2 : Q < 2 ^ 63)
    (x0f x0g x1f x1g x2f x2g : Word)
    (hF : (2 : Int) ^ 156 ∣ F - (x0f.toNat + 2 ^ 52 * x1f.toNat + 2 ^ 104 * x2f.toNat))
    (hG : (2 : Int) ^ 156 ∣ G - (x0g.toNat + 2 ^ 52 * x1g.toNat + 2 ^ 104 * x2g.toNat)) :
    lowW (word P) (word Q) x0f x0g x1f x1g x2f x2g = word ((P * F + Q * G) / 2 ^ 52) := by
  unfold lowW
  simp only []
  rw [low_part hP1 hP2 hQ1 hQ2, ← word_of_toNat x1f, ← word_of_toNat x1g, ← word_of_toNat x2f,
    ← word_of_toNat x2g]
  simp only [word_mul, word_add, word_shl]
  obtain ⟨kf, hkf⟩ := hF
  obtain ⟨kg, hkg⟩ := hG
  apply VG.Proof.Divstep52.word_congr
  rw [show P * F + Q * G = (x0f.toNat * P + x0g.toNat * Q) + 2 ^ 52 * ((x1f.toNat * P + x1g.toNat * Q) +
      (x2f.toNat * P + x2g.toNat * Q) * 2 ^ 52 + 2 ^ 64 * (2 ^ 40 * (P * kf + Q * kg))) by
    linear_combination P * hkf + Q * hkg]
  rw [Int.add_mul_ediv_left _ _ (by norm_num)]
  omega

end

end VG.Proof.Weierstrass.X86_64.Inv52
