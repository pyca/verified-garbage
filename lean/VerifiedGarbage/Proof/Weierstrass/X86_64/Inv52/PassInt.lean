module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Pass
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.UpdMath
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.VecRun
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Upd
public import VerifiedGarbage.Proof.Divstep52.Asm
public import VerifiedGarbage.Proof.Divstep52.Basic
public import VerifiedGarbage.Proof.Divstep.Steps
import VerifiedGarbage.Proof.Divstep.Iter

/-!
# The P-384 IFMA inversion on x86-64: a pass, as integers

The four lanes `f`, `g`, `d`, `e` after an update by a matrix `T` (`upd_lanes`): `f`, `g` the
exact quotients, `d`, `e` their quotients made exact by a multiple of the modulus.
-/

-- separate module: it builds in parallel with `Start`, which `Code` also imports.

@[expose] public section

/-! # The half-delta divsteps of `Divstep52` are those of `Proof/Divstep`

`Proof/Divstep` counts `d = 2δ`, starting at `1`; `Divstep52` counts `y = δ - 1/2`, starting at `0`.
The two runs agree step by step (`d = 2y + 1`), so the bounds proven there (`divsteps_885`) hold
for `run halfDelta`. -/

namespace VG.Proof.Divstep52

local notation "dstep" => VG.Proof.Divstep.divstep
local notation "dsteps" => VG.Proof.Divstep.divsteps

/-- The state of `Proof/Divstep` that a `Divstep52` state is. -/
def State.toD (s : State) : Int × Int × Int := (2 * s.y + 1, s.f, s.g)

theorem step_toD (s : State) : (step halfKind s).toD = dstep s.toD := by
  unfold step VG.Proof.Divstep.divstep State.toD
  simp only [halfKind, sign, bit, Bool.false_eq_true, ↓reduceIte]
  rcases Int.emod_two_eq_zero_or_one s.g with hk | hk <;> rw [hk] <;>
    split_ifs <;> simp only [Prod.mk.injEq, zero_mul, one_mul, true_and, and_true] <;> omega

theorem run_toD (s : State) (n : Nat) : (run halfDelta s n).toD = dsteps n s.toD := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, VG.Proof.Divstep.divsteps_succ, ← ih]; exact step_toD _

/-- 384-bit moduli: 885 half-delta divsteps end in `g = 0` and `|f| = gcd`; 521-bit ones, 1201. -/
theorem halfDelta_384 {f g : Int} (hf : f % 2 = 1) (hg : 0 ≤ g) (hgf : g ≤ f) {n : Nat}
    (hb : (f ≤ 2 ^ 384 ∧ 885 ≤ n) ∨ (f ≤ 2 ^ 521 ∧ 1201 ≤ n)) :
    (run halfDelta (start f g) n).g = 0 ∧ (run halfDelta (start f g) n).f.natAbs = Int.gcd f g := by
  have h : (VG.Proof.Divstep.divsteps n (1, f, g)).2.2 = 0 ∧
      (VG.Proof.Divstep.divsteps n (1, f, g)).2.1.natAbs = Int.gcd f g := by
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact VG.Proof.Divstep.divsteps_885 hf hg hgf h1 h2
    · exact VG.Proof.Divstep.divsteps_1201 hf hg hgf h1 h2
  have e := run_toD (start f g) n
  simp only [State.toD, start, mul_zero, zero_add] at e
  rw [← e] at h
  exact h

end VG.Proof.Divstep52

/-!
# The P-384 IFMA inversion on x86-64: the lanes' update, as integers

Lane `k` of the update (`UIn`) as `LIn` (`UIn.lin`): when the limbs in and the modulus's limbs are
below `2^52`, the limbs out are those of `LIn.out` (`lane_words`), whose number is the update's
(`LIn.value`).
-/

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.X25519.X86_64.Ifma (mad52 mad52_toNat)
open VG.Proof.Divstep52 (word_add word_sub word_toNat word_of_toNat word_shr sar_word word_and_low sar)
local notation "word" => VG.Proof.Divstep52.word

theorem pp_lt (h : Bool) (a b : BitVec 64) : 0 ≤ pp h a b ∧ pp h a b < 2 ^ 52 := by
  have ha := Nat.mod_lt a.toNat (show 0 < 2 ^ 52 by decide)
  have hb := Nat.mod_lt b.toNat (show 0 < 2 ^ 52 by decide)
  have := Nat.mul_lt_mul'' ha hb
  cases h <;> simp only [pp, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> try positivity
  · have := Nat.mod_lt (a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52)) (show 0 < 2 ^ 52 by decide); omega
  · have : a.toNat % 2 ^ 52 * (b.toNat % 2 ^ 52) / 2 ^ 52 < 2 ^ 52 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; exact lt_of_lt_of_le this (by norm_num)
    omega

theorem pp_true_eq {a b : BitVec 64} (ha : a.toNat < 2 ^ 52) (hb : b.toNat < 2 ^ 52) :
    pp true a b = ((a.toNat * b.toNat / 2 ^ 52 : Nat) : Int) := by
  simp only [pp, ite_true, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem pp_false_eq {a b : BitVec 64} (ha : a.toNat < 2 ^ 52) (hb : b.toNat < 2 ^ 52) :
    pp false a b = ((a.toNat * b.toNat % 2 ^ 52 : Nat) : Int) := by
  simp only [pp, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- A lane's number from its `L` limbs, the top one biased by `2^51`. -/
def V (L : Nat) (l : Nat → BitVec 64) : Int := LIn.valN L (fun j => ((l j).toNat : Int)) - Bias L

/-- `L` limbs below `2^52` holding `X`. -/
def Rep (L : Nat) (l : Nat → BitVec 64) (X : Int) : Prop := (∀ j, j < L → (l j).toNat < 2 ^ 52) ∧ V L l = X

theorem word_shr63 {A : Int} (h1 : -2 ^ 63 ≤ A) (h2 : A < 2 ^ 63) :
    word A >>> 63 = if A < 0 then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := word_toNat A
  by_cases h : A < 0
  · simp only [h, ite_true, BitVec.toNat_ofNat]
    have : (word A).toNat = (A + 2 ^ 64).toNat := by omega
    omega
  · simp only [h, ite_false, BitVec.toNat_ofNat]
    omega

namespace UIn

variable (U : UIn)

/-- Lane `k` as integers. -/
def lin (k : Nat) : LIn :=
  ⟨fun j => (U.x j k).toNat, fun j => (U.y j k).toNat, fun j => (U.m j k).toNat, (U.d k).toNat, (U.a k).toNat,
    (U.t k).toNat, U.b1 k, U.b2 k, (U.unb k).toInt⟩

/-- The limbs of lane `k`, its partner's and the modulus's are below `2^52`. -/
def Limbs (k : Nat) : Prop := ∀ j, j < U.L → (U.x j k).toNat < 2 ^ 52 ∧ (U.y j k).toNat < 2 ^ 52 ∧ (U.m j k).toNat < 2 ^ 52

theorem d_lt (k : Nat) : (U.d k).toNat < 2 ^ 52 := by
  unfold d; rw [BitVec.toNat_and]; exact lt_of_le_of_lt (Nat.and_le_right) (by decide)

theorem a_lt (k : Nat) : (U.a k).toNat < 2 ^ 52 := by
  unfold a; rw [BitVec.toNat_and]; exact lt_of_le_of_lt (Nat.and_le_right) (by decide)

theorem t_lt (k : Nat) : (U.t k).toNat < 2 ^ 52 := by
  unfold t; rw [BitVec.toNat_and]
  refine lt_of_le_of_lt Nat.and_le_left ?_
  rw [mad52_toNat, show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add]
  simp only [Bool.false_eq_true, ite_false]
  have := Nat.mod_lt ((U.low k &&& MASK52).toNat % 2 ^ 52 * ((U.minv k).toNat % 2 ^ 52)) (show 0 < 2 ^ 52 by decide)
  omega

theorem hiW_eq {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < U.L) : U.hiW j k = word ((U.lin k).hi j) := by
  obtain ⟨hx, hy, hm⟩ := h j hj
  unfold hiW
  rw [hiPart_word, pp_true_eq (U.d_lt k) hx, pp_true_eq (U.a_lt k) hy, pp_true_eq (U.t_lt k) hm]
  unfold LIn.hi lin LIn.bit
  congr 1
  cases U.b1 k <;> cases U.b2 k <;> simp

theorem hi_bounds {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < U.L) :
    -2 ^ 53 ≤ (U.lin k).hi j ∧ (U.lin k).hi j < 3 * 2 ^ 52 := by
  obtain ⟨hx, hy, hm⟩ := h j hj
  have e1 := pp_true_eq (U.d_lt k) hx; have e2 := pp_true_eq (U.a_lt k) hy; have e3 := pp_true_eq (U.t_lt k) hm
  have p1 := pp_lt true (U.d k) (U.x j k); have p2 := pp_lt true (U.a k) (U.y j k)
  have p3 := pp_lt true (U.t k) (U.m j k)
  unfold LIn.hi lin LIn.bit
  simp only []
  rw [← e1, ← e2, ← e3]
  cases U.b1 k <;> cases U.b2 k <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem lo_eq {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < U.L) :
    (U.lin k).lo j = pp false (U.d k) (U.x j k) + pp false (U.a k) (U.y j k) + pp false (U.t k) (U.m j k) := by
  obtain ⟨hx, hy, hm⟩ := h j hj
  rw [pp_false_eq (U.d_lt k) hx, pp_false_eq (U.a_lt k) hy, pp_false_eq (U.t_lt k) hm]; rfl

theorem lo_bounds {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < U.L) :
    0 ≤ (U.lin k).lo j ∧ (U.lin k).lo j < 3 * 2 ^ 52 := by
  rw [U.lo_eq h hj]
  have p1 := pp_lt false (U.d k) (U.x j k); have p2 := pp_lt false (U.a k) (U.y j k)
  have p3 := pp_lt false (U.t k) (U.m j k)
  omega

theorem car0_eq {k : Nat} (h : U.Limbs k) (h0 : 0 < U.L) : U.car0 k = word ((U.lin k).car 0) := by
  unfold car0 low
  rw [show (0 : BitVec 64) = word 0 from rfl, mad52_word, mad52_word, mad52_word, word_shr]
  simp only [LIn.car]
  rw [U.lo_eq h h0]
  have p1 := pp_lt false (U.d k) (U.x 0 k); have p2 := pp_lt false (U.a k) (U.y 0 k)
  have p3 := pp_lt false (U.t k) (U.m 0 k)
  congr 1
  omega

theorem carW_eq {k : Nat} (h : U.Limbs k) : ∀ j, j < U.L →
    U.carW j k = word ((U.lin k).car j) ∧ -4 ≤ (U.lin k).car j ∧ (U.lin k).car j ≤ 8
  | 0, h0 => by
    refine ⟨U.car0_eq h h0, ?_⟩
    have := U.lo_bounds h (j := 0) h0
    simp only [LIn.car]; omega
  | j + 1, hj => by
    obtain ⟨ih, c1, c2⟩ := carW_eq h j (by omega)
    have hh := U.hi_bounds h (j := j) (by omega)
    have hl := U.lo_bounds h (j := j + 1) (by omega)
    have es : U.sumOf j k (U.carW j k) = word ((U.lin k).sum j) := by
      unfold sumOf
      rw [U.hiW_eq h (by omega), ih, loPart_word, LIn.sum, U.lo_eq h (by omega)]
      congr 1; ring
    refine ⟨?_, ?_, ?_⟩
    · show (U.sumOf j k (U.carW j k)).sshiftRight 52 = _
      rw [es]
      change sar _ 52 = _
      rw [sar_word (by unfold LIn.sum; omega) (by unfold LIn.sum; omega)]
      rfl
    · simp only [LIn.car]; omega
    · simp only [LIn.car]; omega

theorem sumW_eq {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j + 1 < U.L) : U.sumW j k = word ((U.lin k).sum j) := by
  obtain ⟨ih, -, -⟩ := U.carW_eq h j (by omega)
  unfold sumW sumOf
  rw [U.hiW_eq h (by omega), ih, loPart_word, LIn.sum, U.lo_eq h (by omega)]
  congr 1; ring

/-- The limbs out are those of `LIn.out`. -/
theorem outW_eq {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j < U.L) :
    U.outW j k = word ((U.lin k).out (U.L - 1) j) := by
  unfold outW LIn.out
  by_cases h7 : j + 1 < U.L
  · have h7' : j < U.L - 1 := by omega
    simp only [h7, h7', ite_true]
    rw [U.sumW_eq h h7, show MASK52 = word (2 ^ 52 - 1) from rfl, word_and_low _ (by norm_num)]
  · obtain rfl : j = U.L - 1 := by omega
    simp only [h7, Nat.lt_irrefl, ite_false]
    rw [U.hiW_eq h hj, (U.carW_eq h _ hj).1, ← VG.Proof.Divstep52.word_of_toInt (U.unb k),
      word_sub, word_add]
    rfl

/-- The sums' and carries' bounds. -/
theorem sum_bounds {k : Nat} (h : U.Limbs k) {j : Nat} (hj : j + 1 < U.L) :
    -2 ^ 54 ≤ (U.lin k).sum j ∧ (U.lin k).sum j < 2 ^ 55 := by
  obtain ⟨-, c1, c2⟩ := U.carW_eq h j (by omega)
  have hh := U.hi_bounds h (j := j) (by omega)
  have hl := U.lo_bounds h (j := j + 1) (by omega)
  unfold LIn.sum; omega

theorem car7_bounds {k : Nat} (h : U.Limbs k) (h0 : 0 < U.L) :
    -4 ≤ (U.lin k).car (U.L - 1) ∧ (U.lin k).car (U.L - 1) ≤ 8 :=
  (U.carW_eq h _ (by omega)).2

theorem d_word {N : Int} (h1 : -2 ^ 52 ≤ N) (h2 : N < 2 ^ 52) (k : Nat) (hN : U.nd k = word N)
    (hb : U.b1 k = decide (N < 0)) : ((U.lin k).d : Int) - 2 ^ 52 * LIn.bit (U.lin k).b1 = N := by
  unfold lin d LIn.bit
  simp only []
  rw [hN, hb, show MASK52 = word (2 ^ 52 - 1) from rfl, word_and_low _ (by norm_num), word_toNat]
  by_cases h : N < 0 <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> omega

theorem a_word {N : Int} (h1 : -2 ^ 52 ≤ N) (h2 : N < 2 ^ 52) (k : Nat) (hN : U.nc k = word N)
    (hb : U.b2 k = decide (N < 0)) : ((U.lin k).a : Int) - 2 ^ 52 * LIn.bit (U.lin k).b2 = N := by
  unfold lin a LIn.bit
  simp only []
  rw [hN, hb, show MASK52 = word (2 ^ 52 - 1) from rfl, word_and_low _ (by norm_num), word_toNat]
  by_cases h : N < 0 <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> omega

theorem u_word {N N' : Int} (h1 : -2 ^ 52 ≤ N) (h2 : N < 2 ^ 52) (h1' : -2 ^ 52 ≤ N') (h2' : N' < 2 ^ 52)
    (he : 2 ∣ N + N') (k : Nat) (hN : U.nd k = word N) (hN' : U.nc k = word N') (hb : U.bias k = word (2 ^ 51)) :
    2 * ((U.lin k).u + 2 ^ 51) = N + N' := by
  unfold lin unb
  simp only []
  rw [hN, hN', hb, word_add]
  change 2 * ((sar _ 1 - _).toInt + 2 ^ 51) = _
  rw [sar_word (by omega) (by omega), word_sub, VG.Proof.Divstep52.word_toInt (by omega) (by omega)]
  omega

/-- A lane's number after the update, from the matrix's entries `N` (the lane's own) and `N'`
(its partner's), given that the low sum is divisible. -/
theorem lane_value {k : Nat} {N N' : Int} (h1 : -2 ^ 52 ≤ N) (h2 : N < 2 ^ 52)
    (h1' : -2 ^ 52 ≤ N') (h2' : N' < 2 ^ 52) (he : 2 ∣ N + N') (hN : U.nd k = word N) (hN' : U.nc k = word N')
    (hb1 : U.b1 k = decide (N < 0)) (hb2 : U.b2 k = decide (N' < 0)) (hbias : U.bias k = word (2 ^ 51))
    (hdiv : (U.lin k).lo 0 % 2 ^ 52 = 0) (T : Nat) :
    2 ^ 52 * (LIn.valN (T + 1) ((U.lin k).out T) - (2 ^ 52) ^ T * 2 ^ 51) =
      N * (LIn.valN (T + 1) (fun j => ((U.x j k).toNat : Int)) - (2 ^ 52) ^ T * 2 ^ 51) +
      N' * (LIn.valN (T + 1) (fun j => ((U.y j k).toNat : Int)) - (2 ^ 52) ^ T * 2 ^ 51) +
      ((U.t k).toNat : Int) * LIn.valN (T + 1) (fun j => ((U.m j k).toNat : Int)) := by
  have v := (U.lin k).value T hdiv (by rw [U.u_word h1 h2 h1' h2' he k hN hN' hbias, U.d_word h1 h2 k hN hb1,
    U.a_word h1' h2' k hN' hb2])
  rw [U.d_word h1 h2 k hN hb1, U.a_word h1' h2' k hN' hb2] at v
  exact v

theorem valN_dvd (f : Nat → Int) : ∀ n, (2 : Int) ^ 52 ∣ LIn.valN (n + 1) f - f 0
  | 0 => ⟨0, by simp only [LIn.valN]; ring⟩
  | n + 1 => by
    obtain ⟨e, he⟩ := valN_dvd f n
    exact ⟨e + (2 ^ 52) ^ n * f (n + 1), by
      rw [show LIn.valN (n + 1 + 1) f = LIn.valN (n + 1) f + (2 ^ 52) ^ (n + 1) * f (n + 1) from rfl]
      linear_combination he⟩

theorem bias_dvd {L : Nat} (h : 2 ≤ L) : (2 : Int) ^ 52 ∣ Bias L :=
  ⟨(2 ^ 52) ^ (L - 2) * 2 ^ 51, by
    unfold Bias; rw [show L - 1 = L - 2 + 1 by omega, pow_succ]; ring⟩

theorem lo0_key (h2 : 2 ≤ U.L) {k : Nat} {N N' : Int}
    (hd : ((U.lin k).d : Int) - 2 ^ 52 * LIn.bit (U.lin k).b1 = N)
    (ha : ((U.lin k).a : Int) - 2 ^ 52 * LIn.bit (U.lin k).b2 = N') :
    ∃ c, N * V U.L (fun j => U.x j k) + N' * V U.L (fun j => U.y j k) +
      ((U.t k).toNat : Int) * LIn.valN U.L (fun j => ((U.m j k).toNat : Int)) = (U.lin k).lo 0 + 2 ^ 52 * c := by
  have l := (U.lin k).lo_hi 0
  rw [hd, ha] at l
  obtain ⟨T, hT⟩ : ∃ T, U.L = T + 1 := ⟨U.L - 1, by omega⟩
  have dv : ∀ (f : Nat → Int) (b : Int), (2 : Int) ^ 52 ∣ b → (2 : Int) ^ 52 ∣ LIn.valN U.L f - b - f 0 := by
    intro f b hb
    rw [hT]
    have := dvd_sub (valN_dvd f T) hb
    rw [show LIn.valN (T + 1) f - b - f 0 = LIn.valN (T + 1) f - f 0 - b by ring]
    exact this
  have e1 := dv (fun j => ((U.x j k).toNat : Int)) (Bias U.L) (bias_dvd h2)
  have e2 := dv (fun j => ((U.y j k).toNat : Int)) (Bias U.L) (bias_dvd h2)
  have e3 := dv (fun j => ((U.m j k).toNat : Int)) 0 ⟨0, by ring⟩
  have key : (U.lin k).lo 0 = (N * V U.L (fun j => U.x j k) + N' * V U.L (fun j => U.y j k) +
      ((U.t k).toNat : Int) * LIn.valN U.L (fun j => ((U.m j k).toNat : Int))) -
      (N * (LIn.valN U.L (fun j => ((U.x j k).toNat : Int)) - Bias U.L - (U.x 0 k).toNat) +
        N' * (LIn.valN U.L (fun j => ((U.y j k).toNat : Int)) - Bias U.L - (U.y 0 k).toNat) +
        ((U.t k).toNat : Int) * (LIn.valN U.L (fun j => ((U.m j k).toNat : Int)) - 0 - (U.m 0 k).toNat)) -
      2 ^ 52 * (U.lin k).hi 0 := by
    unfold V; simp only [lin] at l ⊢; linear_combination l
  obtain ⟨c1, h1⟩ := e1; obtain ⟨c2, h2⟩ := e2; obtain ⟨c3, h3⟩ := e3
  exact ⟨N * c1 + N' * c2 + (U.t k).toNat * c3 + (U.lin k).hi 0, by linear_combination -key + N * h1 + N' * h2 + ((U.t k).toNat : Int) * h3⟩

theorem lo0_dvd (h2 : 2 ≤ U.L) {k : Nat} {N N' : Int}
    (hd : ((U.lin k).d : Int) - 2 ^ 52 * LIn.bit (U.lin k).b1 = N)
    (ha : ((U.lin k).a : Int) - 2 ^ 52 * LIn.bit (U.lin k).b2 = N')
    (h : 2 ^ 52 ∣ N * V U.L (fun j => U.x j k) + N' * V U.L (fun j => U.y j k) +
      ((U.t k).toNat : Int) * LIn.valN U.L (fun j => ((U.m j k).toNat : Int))) :
    (U.lin k).lo 0 % 2 ^ 52 = 0 := by
  obtain ⟨c, hc⟩ := U.lo0_key h2 hd ha
  rw [hc] at h
  apply Int.emod_eq_zero_of_dvd
  have := dvd_sub h (dvd_mul_right (2 ^ 52 : Int) c)
  simpa using this

theorem dvd_of_lo0 (h2 : 2 ≤ U.L) {k : Nat} {N N' : Int}
    (hd : ((U.lin k).d : Int) - 2 ^ 52 * LIn.bit (U.lin k).b1 = N)
    (ha : ((U.lin k).a : Int) - 2 ^ 52 * LIn.bit (U.lin k).b2 = N') (h : (U.lin k).lo 0 % 2 ^ 52 = 0) :
    2 ^ 52 ∣ N * V U.L (fun j => U.x j k) + N' * V U.L (fun j => U.y j k) +
      ((U.t k).toNat : Int) * LIn.valN U.L (fun j => ((U.m j k).toNat : Int)) := by
  obtain ⟨c, hc⟩ := U.lo0_key h2 hd ha
  rw [hc]
  exact dvd_add (Int.dvd_of_emod_eq_zero h) (dvd_mul_right _ _)

theorem out_lt {k T : Nat} {j : Nat} (hj : j < T) :
    0 ≤ (U.lin k).out T j ∧ (U.lin k).out T j < 2 ^ 52 := by
  simp only [LIn.out, hj, ite_true]; omega

theorem toNat_word_of {z : Int} (h0 : 0 ≤ z) (h1 : z < 2 ^ 64) : ((word z).toNat : Int) = z := by
  rw [word_toNat]; exact Int.emod_eq_of_lt h0 h1

/-- Lane `k` after the update holds `(N X + N' Y + t M) / 2^52`. -/
theorem lane_rep (h2 : 2 ≤ U.L) {k : Nat} {X Y R N N' : Int} (hx : Rep U.L (fun j => U.x j k) X)
    (hy : Rep U.L (fun j => U.y j k) Y)
    (hm : ∀ j, j < U.L → (U.m j k).toNat < 2 ^ 52) (h1 : -2 ^ 52 ≤ N) (h2' : N < 2 ^ 52)
    (h1' : -2 ^ 52 ≤ N') (h2'' : N' < 2 ^ 52) (he : 2 ∣ N + N') (hN : U.nd k = word N) (hN' : U.nc k = word N')
    (hb1 : U.b1 k = decide (N < 0)) (hb2 : U.b2 k = decide (N' < 0)) (hbias : U.bias k = word (2 ^ 51))
    (hR : 2 ^ 52 * R = N * X + N' * Y + ((U.t k).toNat : Int) * LIn.valN U.L (fun j => ((U.m j k).toNat : Int)))
    (r1 : -Bias U.L ≤ R) (r2 : R < Bias U.L) :
    Rep U.L (fun j => U.outW j k) R := by
  have hl : U.Limbs k := fun j hj => ⟨hx.1 j hj, hy.1 j hj, hm j hj⟩
  have hd := U.d_word h1 h2' k hN hb1
  have ha := U.a_word h1' h2'' k hN' hb2
  have hdiv := U.lo0_dvd h2 hd ha (by rw [hx.2, hy.2, ← hR]; exact dvd_mul_right _ _)
  obtain ⟨T, hT⟩ : ∃ T, U.L = T + 1 := ⟨U.L - 1, by omega⟩
  have v := U.lane_value h1 h2' h1' h2'' he hN hN' hb1 hb2 hbias hdiv T
  have hX := hx.2; have hY := hy.2
  unfold V Bias at hX hY
  rw [hT, Nat.add_sub_cancel] at hX hY
  rw [hT] at hR
  rw [hX, hY, ← hR] at v
  have vo : LIn.valN (T + 1) ((U.lin k).out T) - (2 ^ 52) ^ T * 2 ^ 51 = R := by
    have := mul_left_cancel₀ (show (2 : Int) ^ 52 ≠ 0 by norm_num) v; exact this
  have o := fun j (hj : j < T) => U.out_lt (k := k) hj
  -- the limbs below the top are below `2^52`, so the top one is too
  have lowB : ∀ n, n ≤ T → 0 ≤ LIn.valN n ((U.lin k).out T) ∧ LIn.valN n ((U.lin k).out T) < (2 ^ 52) ^ n := by
    intro n
    induction n with
    | zero => intro _; simp only [LIn.valN, pow_zero]; omega
    | succ n ih =>
      intro hn
      obtain ⟨a1, a2⟩ := ih (by omega)
      obtain ⟨b1, b2⟩ := o n (by omega)
      rw [show LIn.valN (n + 1) ((U.lin k).out T) = LIn.valN n ((U.lin k).out T) + (2 ^ 52) ^ n * (U.lin k).out T n
        from rfl, pow_succ ((2 : Int) ^ 52) n]
      have p : (0 : Int) < (2 ^ 52) ^ n := by positivity
      have q := mul_le_mul_of_nonneg_left (show (U.lin k).out T n ≤ 2 ^ 52 - 1 by omega) p.le
      have q2 := add_le_add (Int.le_sub_one_of_lt a2) q
      have e : ((2 : Int) ^ 52) ^ n - 1 + (2 ^ 52) ^ n * (2 ^ 52 - 1) = (2 ^ 52) ^ n * 2 ^ 52 - 1 := by ring
      constructor
      · positivity
      · linarith
  obtain ⟨lb1, lb2⟩ := lowB T (Nat.le_refl _)
  have vT : LIn.valN (T + 1) ((U.lin k).out T) = LIn.valN T ((U.lin k).out T) + (2 ^ 52) ^ T * (U.lin k).out T T :=
    rfl
  have rb : -Bias U.L ≤ R ∧ R < Bias U.L := ⟨r1, r2⟩
  unfold Bias at rb
  rw [hT, Nat.add_sub_cancel] at rb
  have p : (0 : Int) < (2 ^ 52) ^ T := by positivity
  rw [vT] at vo
  have oT : 0 ≤ (U.lin k).out T T ∧ (U.lin k).out T T < 2 ^ 52 := by
    constructor
    · rcases le_or_gt 0 ((U.lin k).out T T) with h | h
      · exact h
      · exfalso
        have := mul_le_mul_of_nonneg_left (show (U.lin k).out T T ≤ -1 by omega) p.le
        linarith
    · rcases lt_or_ge ((U.lin k).out T T) (2 ^ 52) with h | h
      · exact h
      · exfalso
        have := mul_le_mul_of_nonneg_left h p.le
        linarith
  have ob : ∀ j, j < U.L → 0 ≤ (U.lin k).out T j ∧ (U.lin k).out T j < 2 ^ 52 := fun j hj => by
    by_cases h7 : j < T
    · exact o j h7
    · obtain rfl : j = T := by omega
      exact oT
  have hw : ∀ j, j < U.L → ((U.outW j k).toNat : Int) = (U.lin k).out T j := fun j hj => by
    rw [U.outW_eq hl hj, hT, Nat.add_sub_cancel]
    exact toNat_word_of (ob j hj).1 (by have := (ob j hj).2; omega)
  refine ⟨fun j hj => ?_, ?_⟩
  · show (U.outW j k).toNat < 2 ^ 52
    have := hw j hj; have := ob j hj; omega
  · unfold V Bias
    rw [hT, Nat.add_sub_cancel, LIn.valN_congr fun j hj => hw j (by omega), ← vo, vT]

theorem t_zero {k : Nat} (h : U.dev k = 0) : U.t k = 0 := by
  unfold t; rw [h]; exact BitVec.and_zero

theorem lo0_dev {k : Nat} (h : U.Limbs k) (h0 : 0 < U.L) (hd : U.dev k = BitVec.allOnes 64)
    (hmv : (U.minv k).toNat % 2 ^ 52 * (U.m 0 k).toNat % 2 ^ 52 = 2 ^ 52 - 1) :
    (U.lin k).lo 0 % 2 ^ 52 = 0 := by
  obtain ⟨hx, hy, hm⟩ := h 0 h0
  have hlow : (U.low k).toNat = (U.d k).toNat * (U.x 0 k).toNat % 2 ^ 52 + (U.a k).toNat * (U.y 0 k).toNat % 2 ^ 52 := by
    unfold low
    rw [mad52_toNat, mad52_toNat, show (0 : BitVec 64).toNat = 0 from rfl]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add, Nat.mod_eq_of_lt (U.d_lt k), Nat.mod_eq_of_lt (U.a_lt k),
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    generalize (U.d k).toNat * (U.x 0 k).toNat = P1
    generalize (U.a k).toNat * (U.y 0 k).toNat = P2
    omega
  have ht : (U.t k).toNat = (U.low k).toNat % 2 ^ 52 * ((U.minv k).toNat % 2 ^ 52) % 2 ^ 52 := by
    unfold t; rw [hd, BitVec.and_allOnes, mad52_toNat, show (0 : BitVec 64).toNat = 0 from rfl]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    rw [BitVec.toNat_and, show MASK52.toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    generalize (U.low k).toNat % 2 ^ 52 * ((U.minv k).toNat % 2 ^ 52) = P
    omega
  unfold LIn.lo lin
  simp only []
  apply Int.emod_eq_zero_of_dvd
  rw [← Nat.cast_add, ← Nat.cast_add, ← hlow]
  generalize (U.low k).toNat = A at ht
  generalize (U.minv k).toNat % 2 ^ 52 = mv at ht hmv
  generalize (U.m 0 k).toNat = m0 at hmv
  generalize (U.t k).toNat = t at ht
  subst ht
  have e3 := Nat.mod_add_div A (2 ^ 52)
  have e1 := Nat.mod_add_div (A % 2 ^ 52 * mv) (2 ^ 52)
  have e2 := Nat.mod_add_div (mv * m0) (2 ^ 52)
  have e4 := Nat.mod_add_div (A % 2 ^ 52 * mv % 2 ^ 52 * m0) (2 ^ 52)
  rw [hmv] at e2
  generalize A % 2 ^ 52 * mv % 2 ^ 52 * m0 % 2 ^ 52 = r at e4 ⊢
  generalize A % 2 ^ 52 * mv % 2 ^ 52 = T at e1 e4
  generalize A % 2 ^ 52 = L at e1 e3
  zify at e1 e2 e3 e4
  rw [Nat.cast_sub (by norm_num)] at e2
  push_cast at e1 e2 e3 e4 ⊢
  exact ⟨A / 2 ^ 52 + L + L * (mv * m0 / 2 ^ 52 : Nat) - (L * mv / 2 ^ 52 : Nat) * m0 - (T * m0 / 2 ^ 52 : Nat), by
    push_cast; linear_combination -e3 + e4 + (m0 : Int) * e1 - (L : Int) * e2⟩


end UIn

end VG.Proof.Weierstrass.X86_64.Inv52

/-!
# The P-384 IFMA inversion on x86-64: a pass's steps, as integers

The words a pass starts from are those of an integer state `(y, f, g)` (`PIn.OfState`): the low
words of `f` and `g` and the counter. The pass's steps and the scalar work between them then
give the words of `-2` times the matrix of the 51 half-delta divsteps from that state, and the
counter after them (`steps_mat`).
-/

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

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Divstep52 (Mat Tracks mat run halfDelta)
local notation "DS" => VG.Proof.Divstep52.State
open VG.Proof.Poly1305.X86_64.Avx2 (sel4)
local notation "word" => VG.Proof.Divstep52.word

/-- The update's constants: the modulus's limbs, its inverse, which lanes are `d`, `e`, the bias. -/
def Consts (M : Int) (U : UIn) : Prop :=
  ∀ k, k < 4 → (∀ j, j < U.L → (U.m j k).toNat < 2 ^ 52) ∧ LIn.valN U.L (fun j => ((U.m j k).toNat : Int)) = M ∧
    U.bias k = word (2 ^ 51) ∧ (k < 2 → U.dev k = 0) ∧
    (2 ≤ k → U.dev k = BitVec.allOnes 64 ∧ (U.minv k).toNat % 2 ^ 52 * (U.m 0 k).toNat % 2 ^ 52 = 2 ^ 52 - 1)

/-- Lane `k`'s entry of the matrix, and its partner's. -/
def own (T : Mat) (k : Nat) : Int := if k % 2 = 0 then T.u else T.r
def across (T : Mat) (k : Nat) : Int := if k % 2 = 0 then T.v else T.q

/-- The update's matrix `T`. -/
def Mtx (U : UIn) (T : Mat) : Prop :=
  (-2 ^ 52 ≤ T.u ∧ T.u < 2 ^ 52) ∧ (-2 ^ 52 ≤ T.v ∧ T.v < 2 ^ 52) ∧ (-2 ^ 52 ≤ T.q ∧ T.q < 2 ^ 52) ∧
    (-2 ^ 52 ≤ T.r ∧ T.r < 2 ^ 52) ∧ 2 ∣ T.u + T.v ∧ 2 ∣ T.q + T.r ∧ T.RowsLe (2 ^ 52) ∧
    ∀ k, k < 4 → U.nd k = word (own T k) ∧ U.nc k = word (across T k) ∧ U.b1 k = decide (own T k < 0) ∧
      U.b2 k = decide (across T k < 0)

theorem own0 (T : Mat) : own T 0 = T.u := rfl
theorem own1 (T : Mat) : own T 1 = T.r := rfl
theorem own2 (T : Mat) : own T 2 = T.u := rfl
theorem own3 (T : Mat) : own T 3 = T.r := rfl
theorem across0 (T : Mat) : across T 0 = T.v := rfl
theorem across1 (T : Mat) : across T 1 = T.q := rfl
theorem across2 (T : Mat) : across T 2 = T.v := rfl
theorem across3 (T : Mat) : across T 3 = T.q := rfl

theorem sel177_eq : ∀ k, k < 4 → sel4 177 k = (if k % 2 = 0 then k + 1 else k - 1) := by decide

/-- Lane `k` after the update, its partner `k'`. -/
theorem lane_ok {M : Int} {U : UIn} (hL : 2 ≤ U.L) {T : Mat} (hC : Consts M U) (hT : Mtx U T) {X : Nat → Int}
    (hX : ∀ k, k < 4 → Rep U.L (fun j => U.x j k) (X k)) {k : Nat} (hk : k < 4) {B : Int}
    (hB : |X k| ≤ B ∧ |X (sel4 177 k)| ≤ B) (hM : 0 ≤ M) (hBM : B + M < Bias U.L)
    (hfg : k < 2 → 2 ^ 52 ∣ own T k * X k + across T k * X (sel4 177 k)) :
    ∃ R, Rep U.L (fun j => U.outW j k) R ∧
      2 ^ 52 * R = own T k * X k + across T k * X (sel4 177 k) + ((U.t k).toNat : Int) * M ∧
      |R| ≤ B + M ∧ (k < 2 → U.t k = 0) := by
  obtain ⟨hm, hv, hbias, hd0, hd1⟩ := hC k hk
  obtain ⟨a1, a2, a3, a4, e1, e2, ⟨r1, r2⟩, hk'⟩ := hT
  obtain ⟨hnd, hnc, hb1, hb2⟩ := hk' k hk
  have hxk := hX k hk
  have hyk : Rep U.L (fun j => U.y j k) (X (sel4 177 k)) := hX _ (VG.Proof.Weierstrass.X86_64.Inv52.sel177 k hk)
  have hl : U.Limbs k := fun j hj => ⟨hxk.1 j hj, hyk.1 j hj, hm j hj⟩
  have bo : (-2 ^ 52 ≤ own T k ∧ own T k < 2 ^ 52) ∧ (-2 ^ 52 ≤ across T k ∧ across T k < 2 ^ 52) ∧
      2 ∣ own T k + across T k ∧ |own T k| + |across T k| ≤ 2 ^ 52 := by
    unfold own across; split_ifs
    · exact ⟨a1, a2, e1, r1⟩
    · exact ⟨a4, a3, by rw [add_comm]; exact e2, by rw [add_comm]; exact r2⟩
  obtain ⟨⟨n1, n2⟩, ⟨n1', n2'⟩, ne, nr⟩ := bo
  have hd := U.d_word n1 n2 k hnd hb1
  have ha := U.a_word n1' n2' k hnc hb2
  have hdv : 2 ^ 52 ∣ own T k * X k + across T k * X (sel4 177 k) + ((U.t k).toNat : Int) * M := by
    by_cases h2 : k < 2
    · rw [U.t_zero (hd0 h2), show (0 : BitVec 64).toNat = 0 from rfl]; simpa using hfg h2
    · obtain ⟨hdev, hmv⟩ := hd1 (by omega)
      have := U.dvd_of_lo0 hL hd ha (U.lo0_dev hl (by omega) hdev hmv)
      rwa [hxk.2, hyk.2, hv] at this
  obtain ⟨R, hR⟩ := hdv
  have ht := U.t_lt k
  have row := VG.Proof.Divstep52.abs_row_le nr hB.1 hB.2
  have hRb : |R| ≤ B + M := by
    have : |(2 : Int) ^ 52 * R| ≤ 2 ^ 52 * B + 2 ^ 52 * M := by
      rw [← hR]
      refine (abs_add_le _ _).trans ?_
      have : |((U.t k).toNat : Int) * M| ≤ 2 ^ 52 * M := by
        rw [abs_mul, abs_of_nonneg hM, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by omega) hM
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2 ^ 52), ← mul_add] at this
    exact le_of_mul_le_mul_left this (by norm_num)
  refine ⟨R, U.lane_rep hL hxk hyk hm n1 n2 n1' n2' ne hnd hnc hb1 hb2 hbias (by rw [hv]; exact hR.symm)
    (by have := abs_le.mp hRb; linarith [abs_nonneg (X k)]) (by have := abs_le.mp hRb; linarith),
    hR.symm, hRb, fun h2 => U.t_zero (hd0 h2)⟩

/-- The masks of the matrix's signs: lanes 0 and 2 the sign of `A`, lanes 1 and 3 of `D`. -/
theorem kmovw_smW {A D : Int} (a1 : -2 ^ 63 ≤ A) (a2 : A < 2 ^ 63) (d1 : -2 ^ 63 ≤ D) (d2 : D < 2 ^ 63)
    {k : Nat} (hk : k < 4) :
    (kmovw (smW (word A) (word D))).getLsbD k = decide (if k % 2 = 0 then A < 0 else D < 0) := by
  unfold smW
  rw [word_shr63 a1 a2, word_shr63 d1 d2]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  by_cases ha : A < 0 <;> by_cases hd : D < 0 <;> simp only [ha, hd, ite_true, ite_false] <;>
    rcases hk' with rfl | rfl | rfl | rfl <;> decide

theorem valN_dvd3 (f : Nat → Int) : ∀ n, (2 : Int) ^ 156 ∣ LIn.valN (n + 3) f - (f 0 + 2 ^ 52 * f 1 + 2 ^ 104 * f 2)
  | 0 => ⟨0, by simp only [LIn.valN]; ring⟩
  | n + 1 => by
    obtain ⟨e, he⟩ := valN_dvd3 f n
    exact ⟨e + (2 ^ 52) ^ n * f (n + 3), by
      rw [show LIn.valN (n + 1 + 3) f = LIn.valN (n + 3) f + (2 ^ 52) ^ (n + 3) * f (n + 3) from rfl]
      linear_combination he⟩

/-- The low three limbs of a lane. -/
theorem rep_low3 {L : Nat} (hL : 4 ≤ L) {l : Nat → BitVec 64} {X : Int} (h : Rep L l X) :
    (2 : Int) ^ 156 ∣ X - ((l 0).toNat + 2 ^ 52 * (l 1).toNat + 2 ^ 104 * (l 2).toNat) := by
  rw [← h.2]
  unfold V Bias
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 4 := ⟨L - 4, by omega⟩
  obtain ⟨e, he⟩ := valN_dvd3 (fun j => ((l j).toNat : Int)) (n + 1)
  exact ⟨e - (2 ^ 52) ^ n * 2 ^ 51, by
    rw [show n + 4 - 1 = n + 3 by omega, show n + 4 = n + 1 + 3 by omega]
    linear_combination he⟩

/-- The next pass's words are those of the state after `51` steps, negated. -/
theorem next_ofState (P : PIn) (hL : 4 ≤ P.U.L) {s : DS} (h : P.OfState s) (ho : s.f % 2 = 1)
    (hy : |s.y| + 51 ≤ 2 ^ 62)
    (hF : Rep P.U.L (fun j => P.U.outW j 0) s.f) (hG : Rep P.U.L (fun j => P.U.outW j 1) s.g) :
    P.next.OfState ⟨(run halfDelta s 51).y, -(run halfDelta s 51).f, -(run halfDelta s 51).g⟩ := by
  obtain ⟨m1, m2, m3, m4, mc⟩ := P.steps_mat h ho hy
  obtain ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩⟩ := mat51_entries s
  obtain ⟨sf, sg⟩ := VG.Proof.Divstep52.mat_spec halfDelta s ho 51
  have fl : P.I.fl = word (-(run halfDelta s 51).f) := by
    show lowW P.I.a1 P.I.a2 (P.U.outW 0 0) (P.U.outW 0 1) (P.U.outW 1 0) (P.U.outW 1 1) (P.U.outW 2 0)
      (P.U.outW 2 1) = _
    rewrite [m1, m2, lowW_eq (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ (rep_low3 hL hF) (rep_low3 hL hG)]
    refine congrArg word ?_
    rw [show -2 * (mat halfDelta s 51).u * s.f + -2 * (mat halfDelta s 51).v * s.g =
      2 ^ 52 * (-(run halfDelta s 51).f) by linear_combination (2 : Int) * sf]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have gl : P.I.gl = word (-(run halfDelta s 51).g) := by
    show lowW P.I.a3 P.I.a4 (P.U.outW 0 0) (P.U.outW 0 1) (P.U.outW 1 0) (P.U.outW 1 1) (P.U.outW 2 0)
      (P.U.outW 2 1) = _
    rewrite [m3, m4, lowW_eq (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ (rep_low3 hL hF) (rep_low3 hL hG)]
    refine congrArg word ?_
    rw [show -2 * (mat halfDelta s 51).q * s.f + -2 * (mat halfDelta s 51).r * s.g =
      2 ^ 52 * (-(run halfDelta s 51).g) by linear_combination (2 : Int) * sg]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show P.I.fl &&& 0x3ffffff = _; rw [fl, and_26]
  · show P.I.gl &&& 0x3ffffff = _; rw [gl, and_26]
  · show P.I.fl >>> 26 = _; rw [fl]
  · show P.I.gl >>> 26 = _; rw [gl]
  · show (⟨(P.I.fl <<< 38) >>> 32, ((P.I.gl <<< 38) >>> 31) ||| (1 : BitVec 64) <<< (60 : Nat), P.I.c⟩ :
      VG.Proof.Divstep52.Regs VG.Proof.Divstep52.Word) = _
    rw [fl, gl, low_a, low_b, mc]

/-- From `g = 0` the steps only halve `g` and count. -/
theorem run_g_zero (s : DS) (hg : s.g = 0) (n : Nat) :
    run halfDelta s n = ⟨s.y + n, s.f, 0⟩ ∧ mat halfDelta s n = ⟨2 ^ n, 0, 0, 1⟩ := by
  induction n with
  | zero => obtain ⟨y, f, g⟩ := s; subst hg; exact ⟨by simp [run], rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · show VG.Proof.Divstep52.step _ (run halfDelta s n) = _
      rw [h1]; simp [VG.Proof.Divstep52.step, VG.Proof.Divstep52.halfDelta, VG.Proof.Divstep52.halfKind,
        VG.Proof.Divstep52.bit]; ring
    · rw [VG.Proof.Divstep52.mat_succ, h2, h1]
      simp [VG.Proof.Divstep52.stepMat, Mat.mul, pow_succ, mul_comm]

/-- What holds before a pass (or the finish): the update takes the lanes `X` by `T` to `s`'s `f`, `g`
and to `d`, `e` that track them (`d x ≡ c f`), the pass's words are `s`'s. -/
def PInv (M x c B : Int) (P : PIn) (s : DS) : Prop :=
  ∃ (X : Nat → Int) (T : Mat), Consts M P.U ∧ Mtx P.U T ∧ (∀ k, k < 4 → Rep P.U.L (fun j => P.U.x j k) (X k)) ∧
    |X 0| ≤ M ∧ |X 1| ≤ M ∧ |X 2| ≤ B ∧ |X 3| ≤ B ∧
    2 ^ 52 * s.f = T.u * X 0 + T.v * X 1 ∧ 2 ^ 52 * s.g = T.q * X 0 + T.r * X 1 ∧
    Tracks M x c (X 0) (X 2) ∧ Tracks M x c (X 1) (X 3) ∧ P.OfState s ∧
    (x = 0 → X 1 = 0 ∧ M ∣ X 2 ∧ T.v = 0 ∧ T.q = 0)

theorem abs_le_of_row {u v a b M : Int} (h : |u| + |v| ≤ 2 ^ 52) (ha : |a| ≤ M) (hb : |b| ≤ M) {F : Int}
    (hF : 2 ^ 52 * F = u * a + v * b) : |F| ≤ M := by
  have := VG.Proof.Divstep52.abs_row_le h ha hb
  rw [← hF, abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2 ^ 52)] at this
  nlinarith

/-- The lanes after the update. -/
theorem PInv.lanes {M x c B : Int} {P : PIn} {s : DS} (h : PInv M x c B P s) (hL : 2 ≤ P.U.L) (hM : 0 ≤ M)
    (hMo : M % 2 = 1) (hBM : B + M < Bias P.U.L) (hMM : M + M < Bias P.U.L) :
    ∃ D E, Rep P.U.L (fun j => P.U.outW j 0) s.f ∧ Rep P.U.L (fun j => P.U.outW j 1) s.g ∧
      Rep P.U.L (fun j => P.U.outW j 2) D ∧ Rep P.U.L (fun j => P.U.outW j 3) E ∧ |s.f| ≤ M ∧ |s.g| ≤ M ∧
      |D| ≤ B + M ∧ |E| ≤ B + M ∧ Tracks M x c s.f D ∧ Tracks M x c s.g E ∧ (x = 0 → s.g = 0 ∧ M ∣ D) := by
  obtain ⟨X, T, hC, hT, hX, b0, b1, b2, b3, hf, hg, td, te, -, hz⟩ := h
  have rows := hT.2.2.2.2.2.2.1
  have s0 : sel4 177 0 = 1 := by decide
  have s1 : sel4 177 1 = 0 := by decide
  have s2 : sel4 177 2 = 3 := by decide
  have s3 : sel4 177 3 = 2 := by decide
  have p0 : 0 < (2 : Int) ^ 52 := by norm_num
  obtain ⟨R0, h0, e0, -, t0⟩ := lane_ok hL hC hT hX (k := 0) (by decide) (B := M) ⟨b0, s0 ▸ b1⟩ hM hMM
    (fun _ => ⟨s.f, by rw [s0, own0, across0]; exact hf.symm⟩)
  obtain ⟨R1, h1, e1, -, t1⟩ := lane_ok hL hC hT hX (k := 1) (by decide) (B := M) ⟨b1, s1 ▸ b0⟩ hM hMM
    (fun _ => ⟨s.g, by rw [s1, own1, across1]; linear_combination -hg⟩)
  obtain ⟨D, h2, e2, d2, -⟩ := lane_ok hL hC hT hX (k := 2) (by decide) (B := B) ⟨b2, s2 ▸ b3⟩ hM hBM
    (fun h => absurd h (by decide))
  obtain ⟨E, h3, e3, d3, -⟩ := lane_ok hL hC hT hX (k := 3) (by decide) (B := B) ⟨b3, s3 ▸ b2⟩ hM hBM
    (fun h => absurd h (by decide))
  rw [t0 (by decide), show (0 : BitVec 64).toNat = 0 from rfl, s0] at e0
  rw [t1 (by decide), show (0 : BitVec 64).toNat = 0 from rfl, s1] at e1
  rw [s2] at e2; rw [s3] at e3
  rw [own0, across0] at e0; rw [own1, across1] at e1; rw [own2, across2] at e2; rw [own3, across3] at e3
  have r0 : R0 = s.f := mul_left_cancel₀ p0.ne' (by rw [e0, hf]; ring)
  have r1 : R1 = s.g := mul_left_cancel₀ p0.ne' (by rw [e1, hg]; ring)
  subst r0 r1
  refine ⟨D, E, h0, h1, h2, h3, abs_le_of_row rows.1 b0 b1 hf, abs_le_of_row rows.2 b0 b1 hg, d2, d3, ?_, ?_,
    fun hx => ?_⟩
  rotate_left 2
  · obtain ⟨z1, ⟨k2, hk2⟩, z3, z4⟩ := hz hx
    rw [z1, z4] at hg; rw [z3, hk2] at e2
    refine ⟨mul_left_cancel₀ p0.ne' (by rw [hg]; ring), ?_⟩
    exact VG.Proof.Divstep52.odd_dvd_of_dvd_pow_mul hMo 52 ⟨T.u * k2 + (P.U.t 2).toNat, by rw [e2]; ring⟩
  · exact Tracks.update (N := 52) (k := 52) (a := 1) hMo td te hf
      ⟨(P.U.t 2).toNat, by rw [e2]; ring⟩ ⟨0, by ring⟩
  · exact Tracks.update (N := 52) (k := 52) (a := 1) hMo td te hg
      ⟨(P.U.t 3).toNat, by rw [e3]; ring⟩ ⟨0, by ring⟩

/-- The next pass's matrix: `-2` times the `51` steps'. -/
def nextMat (s : DS) : Mat :=
  ⟨-2 * (mat halfDelta s 51).u, -2 * (mat halfDelta s 51).v, -2 * (mat halfDelta s 51).q, -2 * (mat halfDelta s 51).r⟩

/-- The state after a pass: `51` steps, negated. -/
def nextState (s : DS) : DS :=
  ⟨(run halfDelta s 51).y, -(run halfDelta s 51).f, -(run halfDelta s 51).g⟩

theorem mtx_next (P : PIn) {s : DS} (h : P.OfState s) (ho : s.f % 2 = 1) (hy : |s.y| + 51 ≤ 2 ^ 62) :
    Mtx P.U' (nextMat s) := by
  obtain ⟨m1, m2, m3, m4, -⟩ := P.steps_mat h ho hy
  obtain ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩⟩ := mat51_entries s
  obtain ⟨w1, w2⟩ := VG.Proof.Divstep52.mat_rowsLe halfDelta s 51
  refine ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩, ⟨-(mat halfDelta s 51).u - (mat halfDelta s 51).v, by
    simp only [nextMat]; ring⟩, ⟨-(mat halfDelta s 51).q - (mat halfDelta s 51).r, by simp only [nextMat]; ring⟩,
    ⟨?_, ?_⟩, fun k hk => ?_⟩
  · simp only [nextMat, abs_mul, abs_neg, abs_two]; norm_num at w1 ⊢; linarith
  · simp only [nextMat, abs_mul, abs_neg, abs_two]; norm_num at w2 ⊢; linarith
  · have k1 := kmovw_smW (A := -2 * (mat halfDelta s 51).u) (D := -2 * (mat halfDelta s 51).r)
      (by omega) (by omega) (by omega) (by omega) hk
    have k2 := kmovw_smW (A := -2 * (mat halfDelta s 51).v) (D := -2 * (mat halfDelta s 51).q)
      (by omega) (by omega) (by omega) (by omega) hk
    rw [← m1, ← m4] at k1; rw [← m2, ← m3] at k2
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (if k % 2 = 0 then P.I.a1 else P.I.a4) = _
      unfold own nextMat; split_ifs
      · exact m1
      · exact m4
    · show (if k % 2 = 0 then P.I.a2 else P.I.a3) = _
      unfold across nextMat; split_ifs
      · exact m2
      · exact m3
    · show (kmovw (smW P.I.a1 P.I.a4)).getLsbD k = _
      rw [k1]; unfold own nextMat; split_ifs <;> rfl
    · show (kmovw (smW P.I.a2 P.I.a3)).getLsbD k = _
      rw [k2]; unfold across nextMat; split_ifs <;> rfl

/-- A pass keeps the invariant, `d` and `e` growing by at most `M`. -/
theorem PInv.next {M x c B : Int} {P : PIn} {s : DS} (h : PInv M x c B P s) (hL : 4 ≤ P.U.L) (hM : 0 ≤ M)
    (hMo : M % 2 = 1) (hBM : B + M < Bias P.U.L) (hMM : M + M < Bias P.U.L) (ho : s.f % 2 = 1)
    (hy : |s.y| + 51 ≤ 2 ^ 62) : PInv M x c (B + M) P.next (nextState s) := by
  obtain ⟨D, E, h0, h1, h2, h3, bf, bg, bd, be, td, te, hz⟩ := h.lanes (by omega) hM hMo hBM hMM
  obtain ⟨X, T, hC, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := h
  obtain ⟨sf, sg⟩ := VG.Proof.Divstep52.mat_spec halfDelta s ho 51
  refine ⟨fun k => [s.f, s.g, D, E].getD k 0, nextMat s, hC, mtx_next P hs ho hy, fun k hk => ?_, bf, bg, bd, be,
    ?_, ?_, td, te, next_ofState P hL hs ho hy h0 h1, fun hx => ?_⟩
  · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · show 2 ^ 52 * -(run halfDelta s 51).f = -2 * (mat halfDelta s 51).u * s.f + -2 * (mat halfDelta s 51).v * s.g
    linear_combination (-2 : Int) * sf
  · show 2 ^ 52 * -(run halfDelta s 51).g = -2 * (mat halfDelta s 51).q * s.f + -2 * (mat halfDelta s 51).r * s.g
    linear_combination (-2 : Int) * sg
  · obtain ⟨g0, dd⟩ := hz hx
    have m0 := (run_g_zero s g0 51).2
    refine ⟨g0, dd, ?_, ?_⟩
    · show -2 * (mat halfDelta s 51).v = 0; rw [m0]; rfl
    · show -2 * (mat halfDelta s 51).q = 0; rw [m0]; rfl

/-- `n` passes keep the invariant. -/
theorem PInv.iter {M x c : Int} {L : Nat} (hL : 4 ≤ L) (hM : 0 ≤ M) (hMo : M % 2 = 1) (hMM : M + M < Bias L) :
    ∀ (n : Nat) {B : Int} {P : PIn} {s : DS}, P.U.L = L → PInv M x c B P s → s.f % 2 = 1 →
      |s.y| + 51 * n ≤ 2 ^ 62 → B + n * M < Bias L →
      PInv M x c (B + n * M) (Nat.repeat PIn.next n P) (Nat.repeat nextState n s) ∧
        (Nat.repeat nextState n s).f % 2 = 1 ∧ |(Nat.repeat nextState n s).y| ≤ |s.y| + 51 * n
  | 0, B, P, s, _, h, ho, _, _ => ⟨by simp only [Nat.repeat, Nat.cast_zero, zero_mul, add_zero]; exact h, ho,
    by simp [Nat.repeat]⟩
  | n + 1, B, P, s, hPL, h, ho, hy, hb => by
    obtain ⟨ih, io, iy⟩ := PInv.iter hL hM hMo hMM n hPL h ho (by omega) (by push_cast at hb; nlinarith)
    have hRL : (Nat.repeat PIn.next n P).U.L = L := (repeat_L P n).trans hPL
    have hy' : |(Nat.repeat nextState n s).y| + 51 ≤ 2 ^ 62 := by push_cast at hy; omega
    refine ⟨?_, ?_, ?_⟩
    · have := ih.next (by rw [hRL]; exact hL) hM hMo (by rw [hRL]; push_cast at hb; linarith) (by rw [hRL]; exact hMM)
        io hy'
      obtain e : B + ((n + 1 : Nat) : Int) * M = B + n * M + M := by push_cast; ring
      exact e ▸ this
    · show (-(run halfDelta (Nat.repeat nextState n s) 51).f) % 2 = 1
      have := VG.Proof.Divstep52.run_odd halfDelta _ io 51
      omega
    · rewrite [show Nat.repeat nextState (n + 1) s = nextState (Nat.repeat nextState n s) from rfl]
      have := VG.Proof.Divstep52.run_y_abs_le halfDelta (Nat.repeat nextState n s) 51
      simp only [nextState]; push_cast; omega

theorem state_eta (s : DS) : (⟨s.y, s.f, s.g⟩ : DS) = s := rfl

/-- `n` passes' states are the steps', up to sign. -/
theorem repeat_nextState (s : DS) (ho : s.f % 2 = 1) :
    ∀ n, ∃ σ : Int, (σ = 1 ∨ σ = -1) ∧ Nat.repeat nextState n s =
      ⟨(run halfDelta s (51 * n)).y, σ * (run halfDelta s (51 * n)).f, σ * (run halfDelta s (51 * n)).g⟩
  | 0 => ⟨1, Or.inl rfl, by simp only [Nat.repeat, one_mul, run]⟩
  | n + 1 => by
    obtain ⟨σ, hσ, ih⟩ := repeat_nextState s ho n
    have ha : run halfDelta s (51 * (n + 1)) = run halfDelta (run halfDelta s (51 * n)) 51 := by
      rw [show 51 * (n + 1) = 51 * n + 51 by ring, VG.Proof.Divstep52.run_add]; rfl
    have ro := VG.Proof.Divstep52.run_odd halfDelta s ho (51 * n)
    show ∃ σ, _ ∧ nextState (Nat.repeat nextState n s) = _
    rw [ih, ha]
    rcases hσ with rfl | rfl
    · refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [one_mul, state_eta, nextState, neg_mul, one_mul]
    · refine ⟨1, Or.inl rfl, ?_⟩
      have := (VG.Proof.Divstep52.run_mat_neg halfDelta (run halfDelta s (51 * n)) ro 51).1
      simp only [neg_mul, one_mul, nextState] at this ⊢
      rw [this]; simp

/-- After `n` passes of `51` steps from `(m, x)`, `885` or more steps, `g = 0` and `f = ±gcd`. -/
theorem final_state {M x : Int} (hMo : M % 2 = 1) (hx0 : 0 ≤ x) (hxM : x ≤ M) {n : Nat}
    (hb : (M ≤ 2 ^ 384 ∧ 885 ≤ 51 * n) ∨ (M ≤ 2 ^ 521 ∧ 1201 ≤ 51 * n)) :
    (Nat.repeat nextState n (VG.Proof.Divstep52.start M x)).g = 0 ∧
      (Nat.repeat nextState n (VG.Proof.Divstep52.start M x)).f.natAbs = Int.gcd M x := by
  obtain ⟨σ, hσ, e⟩ := repeat_nextState (VG.Proof.Divstep52.start M x) hMo n
  obtain ⟨hg, hf⟩ := VG.Proof.Divstep52.halfDelta_384 hMo hx0 hxM hb
  rw [e]
  rcases hσ with rfl | rfl <;> simp [hg, hf]

/-- The steps commute with `(f, g) ↦ (-f, -g)`. -/
theorem run_neg (r : VG.Proof.Divstep52.Rule) (y f g : Int) (hf : f % 2 = 1) :
    ∀ n, VG.Proof.Divstep52.run r ⟨y, -f, -g⟩ n =
      ⟨(VG.Proof.Divstep52.run r ⟨y, f, g⟩ n).y, -(VG.Proof.Divstep52.run r ⟨y, f, g⟩ n).f,
        -(VG.Proof.Divstep52.run r ⟨y, f, g⟩ n).g⟩
  | 0 => rfl
  | n + 1 => by
    show VG.Proof.Divstep52.step _ _ = ⟨(VG.Proof.Divstep52.step _ _).y, -(VG.Proof.Divstep52.step _ _).f,
      -(VG.Proof.Divstep52.step _ _).g⟩
    rw [run_neg r y f g hf n]
    exact VG.Proof.Divstep52.step_neg _ _ _ _ (VG.Proof.Divstep52.run_odd r ⟨y, f, g⟩ hf n)

/-- `final_state` from `-M` and `-x`. -/
theorem final_state_neg {M x : Int} (hMo : M % 2 = 1) (hx0 : 0 ≤ x) (hxM : x ≤ M) {n : Nat}
    (hb : (M ≤ 2 ^ 384 ∧ 885 ≤ 51 * n) ∨ (M ≤ 2 ^ 521 ∧ 1201 ≤ 51 * n)) :
    (Nat.repeat nextState n (VG.Proof.Divstep52.start (-M) (-x))).g = 0 ∧
      (Nat.repeat nextState n (VG.Proof.Divstep52.start (-M) (-x))).f.natAbs = Int.gcd M x := by
  obtain ⟨σ, hσ, e⟩ := repeat_nextState (VG.Proof.Divstep52.start (-M) (-x)) (by show -M % 2 = 1; omega) n
  obtain ⟨hg, hf⟩ := VG.Proof.Divstep52.halfDelta_384 hMo hx0 hxM hb
  rw [e]
  show (⟨_, _, σ * (VG.Proof.Divstep52.run halfDelta ⟨0, -M, -x⟩ (51 * n)).g⟩ : DS).g = 0 ∧
    (σ * (VG.Proof.Divstep52.run halfDelta ⟨0, -M, -x⟩ (51 * n)).f).natAbs = _
  rw [run_neg halfDelta 0 M x hMo]
  rcases hσ with rfl | rfl <;> simp [VG.Proof.Divstep52.start] at hg hf ⊢ <;> simp [hg, hf]

end VG.Proof.Weierstrass.X86_64.Inv52
