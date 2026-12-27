/- Ported from crypto-notes (https://github.com/anthropics/crypto-notes, note 2,
`proofs/NistP/Inversion/`: `InverseLag.lean`, `PackedDefs.lean`, `InverseWordDefs.lean`, `PackedWords.lean`, `PackedSteps.lean`, `InverseWord.lean`, `PackedMoreDefs.lean`, `InverseAsmDefs.lean`, `PackedPublic.lean`, `PackedMore.lean`, `InverseAsm.lean`), MIT or CC0. -/
module

public import VerifiedGarbage.Proof.Divstep52.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Bitwise
public import VerifiedGarbage.Proof.Framework.PowLit

@[expose] public section

/-! ## From crypto-notes' `InverseLag.lean` -/

/-!
# Applying the matrix one pass late

The steps of a pass are one long chain of dependent instructions; the update of the long numbers by
the matrix of the *previous* pass fills the idle slots between them (as in section 5.3 of
Bernstein et al., EUROCRYPT 2026).  The invariant below is
relational and says nothing about limbs or about how the matrix was found.
-/

namespace VG.Proof.Divstep52

/-- The stored numbers `f, g, d, e` with the waiting matrix `P`, which takes `(f, g)` to
`2^K (F, G)`; `d x = f` and `e x = g` modulo `M`, `|d|, |e| ≤ B`; for `x = 0`, `d` is a multiple of
`M` and the waiting matrix keeps it so. -/
structure Lag (M x : Int) (K : Nat) (B F G f g d e : Int) (P : Mat) : Prop where
  row_f : 2 ^ K * F = P.u * f + P.v * g
  row_g : 2 ^ K * G = P.q * f + P.r * g
  tracks_d : Tracks M x 1 f d
  tracks_e : Tracks M x 1 g e
  rows : P.RowsLe (2 ^ K)
  size_d : |d| ≤ B
  size_e : |e| ≤ B
  zero : x = 0 → M ∣ d ∧ P.v = 0

/-- A quotient with any remainder below `2^K` is the exact quotient. -/
theorem eq_of_quotient {K : Nat} {F a f' l : Int} (h : 2 ^ K * F = a) (h' : 2 ^ K * f' + l = a)
    (l0 : 0 ≤ l) (l1 : l < 2 ^ K) : f' = F ∧ l = 0 := by
  have hp : (0 : Int) < 2 ^ K := by positivity
  have : l = 2 ^ K * (F - f') := by linear_combination h' - h
  have h2 : F - f' = 0 := by
    have : 0 ≤ F - f' := by by_contra hc; nlinarith
    have : F - f' < 1 := by by_contra hc; nlinarith
    omega
  constructor
  · omega
  · rw [this, h2, mul_zero]

/-- One row of the update of the cofactors. -/
theorem Lag.row {M x B F G f g d e : Int} {K : Nat} {P : Mat} (h : Lag M x K B F G f g d e P)
    (hM : M % 2 = 1) (h0 : 0 ≤ M) {s d' t : Int} (hs : s = 1 ∨ s = -1) (ht : |t| ≤ 2 ^ K)
    (hd : 2 ^ K * d' = s * P.u * d + s * P.v * e + t * M) :
    Tracks M x 1 (s * F) d' ∧ |d'| ≤ B + M ∧ (x = 0 → M ∣ d') := by
  refine ⟨h.tracks_d.update (a := 1) (u := s * P.u) (v := s * P.v) (N := K) (k := K) hM h.tracks_e
    (by linear_combination s * h.row_f) (by rw [hd]; simp) (by simp), ?_, fun hx => ?_⟩
  · have := update_size (j := 0) (u := s * P.u) (v := s * P.v) h0
      (by rcases hs with rfl | rfl <;> simpa using h.rows.1) h.size_d h.size_e ht hd
    simpa using this
  · apply odd_dvd_of_dvd_pow_mul hM K
    rw [hd, (h.zero hx).2]
    simpa using ((h.zero hx).1.mul_left _)

/-- STATUS: The end: the first row of the last matrix, times the sign `s` of `F = ±1`, gives the
inverse up to a small multiple of `M`; for `x = 0` it gives a multiple of `M` whatever `s` is. -/
theorem Lag.tail {M x B F G f g d e : Int} {K : Nat} {P : Mat} (h : Lag M x K B F G f g d e P)
    (hM : M % 2 = 1) (h0 : 0 ≤ M) {s d' t : Int} (hs : s = 1 ∨ s = -1) (ht : |t| ≤ 2 ^ K)
    (hd : 2 ^ K * d' = s * P.u * d + s * P.v * e + t * M) :
    (F = s → M ∣ d' * x - 1) ∧ (x = 0 → M ∣ d') ∧ |d'| ≤ B + M := by
  obtain ⟨a1, a2, a3⟩ := h.row hM h0 hs ht hd
  refine ⟨fun hF => ?_, a3, a2⟩
  rcases hs with rfl | rfl <;> simpa [Tracks, hF] using a1

end VG.Proof.Divstep52

/-! ## From crypto-notes' `PackedDefs.lean` -/

/-!
# Divsteps as programs on 64-bit words (definitions)

Each definition below is one instruction sequence for a divstep, with the relation that says
which integer state `(y, f, g)` its registers stand for.  The theorems (`PackedSteps.lean`,
`PackedPublic.lean`) say that the sequence performs the step on every state that fits.

In the packed forms the integers `f` and `g` of the state are not the long numbers: they are the low
bits of the long numbers with a mark added high up in `g`, so that one run of steps carries the low
bits and one column of the transition matrix at once (`PackedGroup.lean`).

This file needs no library beyond Lean's core and all programs are computable.
-/

namespace VG.Proof.Divstep52

/-- A machine word. -/
abbrev Word := BitVec 64

/-- The word that holds an integer modulo `2^64`. -/
def word (a : Int) : Word := BitVec.ofInt 64 a

/-! ## Instructions that are not plain operators -/

/-- Arithmetic shift right (`sar`, `sarx`). -/
def sar (x : Word) (n : Nat) : Word := x.sshiftRight n

/-- `bzhi` at operand width `w`: the index is the low byte of the second operand; bits from the index
on are cleared, and an index of `w` or more leaves the operand whole.  The sign flag is the result's
top bit. -/
def bzhi {w : Nat} (a : BitVec w) (i : Word) : BitVec w :=
  if i.toNat % 256 < w then a &&& BitVec.ofNat w (2 ^ (i.toNat % 256) - 1) else a

/-- Conditional move: `a` if the flag is set, else `b`. -/
def cmov {α : Type} (c : Bool) (a b : α) : α := if c then a else b

/-- The carry flag of `cmp a, b` (computing `a - b`): `a < b` unsigned. -/
def carryCmp (a b : Word) : Bool := a.ult b

/-- The sign flag of `test` on the low bytes: bit 7 of the conjunction. -/
def signTest8 (a b : Word) : Bool := (a &&& b).getLsbD 7

/-- Three registers: one for `f`, one for `g`, one for the counter. -/
structure Regs (γ : Type) where
  a : Word
  g : Word
  c : γ
  deriving Repr, DecidableEq

/-- `f` is odd, `|f| ≤ B` and `-B ≤ g < B`.  For even `B` every step keeps this. -/
def State.Fits (B : Int) (s : State) : Prop :=
  s.f % 2 = 1 ∧ -B ≤ s.f ∧ s.f ≤ B ∧ -B ≤ s.g ∧ s.g < B

instance (B : Int) (s : State) : Decidable (s.Fits B) := by unfold State.Fits; infer_instance

/-! ## Steps that select by `bzhi`

The register `a` holds `64 f` and the register `g` holds `128 g + e` with a stray bit `e`.  The low
byte of the latter is at least 128 for odd `g` and at most 1 for even `g`, so `bzhi a g` is `64 f` or
`0` by the parity of `g`: one instruction makes the mask and applies it. -/

/-- `a = 64 f` and `g = 128 g + e` with `e = 0` or `1`. -/
def ScaledRep {γ : Type} (w : Regs γ) (s : State) : Prop :=
  w.a = word (64 * s.f) ∧ (w.g = word (128 * s.g) ∨ w.g = word (128 * s.g + 1))

/-- Ten instructions; the counter register holds `y`; the exchange is the carry of one comparison. -/
def tenStep (w : Regs Word) : Regs Word :=
  let t := bzhi w.a w.g
  let n := sar w.c 63
  let h := sar w.g 1
  let up := w.c + 1
  let neg := -w.c
  let swap := carryCmp n t
  ⟨cmov swap h w.a, h - (t ^^^ n), cmov swap neg up⟩

/-- The registers of `tenStep`. -/
def TenRep (w : Regs Word) (s : State) : Prop := ScaledRep w s ∧ w.c = word s.y

/-! ## Steps with a public sign

When the sign is public (`publicKind`, the rule of period three) no mask is needed and there is no
stray bit.  The counter needs three operations; several layouts provide them. -/

/-- A layout of the counter: how `y` is stored, negated, incremented, and tested together with the
parity of `g`. -/
structure Counter (γ : Type) where
  enc : Int → γ
  neg : γ → γ
  inc : γ → γ
  /-- the flag of an exchange, from the counter and the register that holds `128 g` -/
  test : γ → Word → Bool

end VG.Proof.Divstep52

/-! ## From crypto-notes' `InverseWordDefs.lean` -/

/-!
# A packed group with `f` negated, on 64-bit words (definitions)

Start and end of a group of `N ≤ 30` halved steps.  The numbers are `-f` and `g`; the
words start as `X = f0` (held as `(X - 1)/2`) and `Y = g0 + 2^(N+1) 2^N`, where `f0, g0` are the low
`N` bits of `-f` and `g`.  This file needs no library beyond Lean's core.
-/

namespace VG.Proof.Divstep52

/-- `1/f` modulo `2^40` for odd `f`: five bits, then three Newton steps. -/
def inv40 (f : Word) : Word :=
  let i := (3 * f) ^^^ 2
  let i := i * (2 - f * i)
  let i := i * (2 - f * i)
  i * (2 - f * i)

/-- Sign extension of the low 32 bits. -/
def sx32 (w : Word) : Word := sar (w <<< 32) 32

/-- The matrix that acts on `(-f, g)` as `T` acts on `(f, g)`. -/
def Mat.conj (T : Mat) : Mat := ⟨T.u, -T.v, -T.q, T.r⟩

end VG.Proof.Divstep52

/-! ## From crypto-notes' `PackedWords.lean` -/

/-!
# What the instructions do to words that hold integers

Rewriting rules that move every instruction of the word programs inside `word`.
-/

namespace VG.Proof.Divstep52

theorem word_toNat (a : Int) : ((word a).toNat : Int) = a % 2 ^ 64 := by
  unfold word; rw [BitVec.toNat_ofInt]; omega

theorem word_congr {a b : Int} (h : (a - b) % 2 ^ 64 = 0) : word a = word b := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat b; omega

theorem word_toInt {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) : (word a).toInt = a := by
  have := word_toNat a
  rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega

theorem word_of_toNat (x : Word) : word x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat x.toNat; have := x.isLt; omega

theorem word_of_toInt (x : Word) : word x.toInt = x := BitVec.ofInt_toInt

theorem word_add (a b : Int) : word a + word b = word (a + b) := (BitVec.ofInt_add a b).symm
theorem word_neg (a : Int) : -word a = word (-a) := BitVec.ofInt_neg.symm
theorem word_mul (a b : Int) : word a * word b = word (a * b) := (BitVec.ofInt_mul a b).symm
theorem word_sub (a b : Int) : word a - word b = word (a - b) := by
  rw [BitVec.sub_eq_add_neg, word_neg, word_add, Int.sub_eq_add_neg]
theorem word_zero : word 0 = 0 := rfl
theorem word_ones : word (-1) = BitVec.allOnes 64 := rfl
theorem word_add_one (a : Int) : word a + 1 = word (a + 1) := word_add a 1
theorem word_sub_one (a : Int) : word a - 1 = word (a - 1) := word_sub a 1
theorem word_not (a : Int) : ~~~word a = word (-a - 1) := by
  rw [← word_sub_one, ← word_neg, BitVec.not_eq_neg_add]; rfl

theorem word_shl_one (a : Int) : word a <<< 1 = word (2 * a) := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat (2 * a)
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem xor_word_zero (x : Word) : x ^^^ word 0 = x := by simp [word_zero]
theorem word_ones_and (x : Word) : word (-1) &&& x = x := by rw [word_ones, BitVec.allOnes_and]
theorem xor_word_ones (a : Int) : word a ^^^ word (-1) = word (-a - 1) := by
  rw [word_ones, BitVec.xor_allOnes, word_not]

theorem word_and_one (a : Int) : word a &&& 1 = word (a % 2) := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat (a % 2)
  rw [BitVec.toNat_and, show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]; omega

theorem sar_word {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) (n : Nat) :
    sar (word a) n = word (a / 2 ^ n) := by
  rw [← word_of_toInt (sar _ _), sar, BitVec.toInt_sshiftRight, word_toInt h1 h2,
    Int.shiftRight_eq_div_pow]; norm_cast

theorem sar_one {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) : sar (word a) 1 = word (a / 2) := by
  simpa using sar_word h1 h2 1

theorem sar_63_neg {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 0) : sar (word a) 63 = word (-1) := by
  rw [sar_word h1 (by omega)]; congr 1; omega

theorem sar_63_nonneg {a : Int} (h1 : 0 ≤ a) (h2 : a < 2 ^ 63) : sar (word a) 63 = word 0 := by
  rw [sar_word (by omega) h2]; congr 1; omega

theorem index_word (a : Int) : (((word a).toNat % 256 : Nat) : Int) = a % 256 := by
  have := word_toNat a; omega

/-- An index of 64 or more leaves the operand whole. -/
theorem bzhi_high {w : Nat} (hw : w ≤ 64) (x : BitVec w) {i : Int} (h : 64 ≤ i % 256) :
    bzhi x (word i) = x := by
  have := index_word i
  unfold bzhi; rw [ite_eq_right (by omega)]

/-- The index 0 clears everything. -/
theorem bzhi_zero {w : Nat} (hw : 0 < w) (x : BitVec w) {i : Int} (h : i % 256 = 0) :
    bzhi x (word i) = 0 := by
  have := index_word i
  have e : (word i).toNat % 256 = 0 := by omega
  unfold bzhi; rw [e, ite_eq_left hw]; simp

theorem bzhi_word_zero (x : Word) {i : Int} (h : i % 256 = 0) : bzhi x (word i) = word 0 :=
  bzhi_zero (by norm_num) x h

/-- The index 1 keeps the lowest bit. -/
theorem bzhi_word_one (a : Int) {i : Int} (h : i % 256 = 1) : bzhi (word a) (word i) = word (a % 2) := by
  have := index_word i
  have e : (word i).toNat % 256 = 1 := by omega
  unfold bzhi; rw [e, ite_eq_left (by norm_num)]; exact word_and_one a

theorem carryCmp_ones (x : Word) : carryCmp (word (-1)) x = false := by
  have := x.isLt
  simp only [carryCmp, BitVec.ult, show (word (-1)).toNat = 2 ^ 64 - 1 from rfl, decide_eq_false_iff_not]
  omega

theorem carryCmp_zero (a : Int) : carryCmp (word 0) (word a) = decide (a % 2 ^ 64 ≠ 0) := by
  have := word_toNat a
  simp only [carryCmp, BitVec.ult, show (word 0).toNat = 0 from rfl]
  congr 1; apply propext; omega

theorem signTest8_ones (a : Int) : signTest8 (word (-1)) (word a) = decide (128 ≤ a % 256) := by
  have := word_toNat a
  rw [signTest8, word_ones_and, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  congr 1; apply propext; omega

end VG.Proof.Divstep52

/-! ## From crypto-notes' `PackedSteps.lean` -/

/-!
# The word programs perform half-delta divsteps

For the masked steps on half of `-f` and the steps that select by `bzhi` (the steps with a public
sign are in `PackedPublic.lean`): one repetition performs
`step halfKind` on every state that fits, and `n` repetitions perform `run halfDelta`.  All proofs are
by cases on the parity of `g` and the sign of the counter, followed by linear arithmetic; no SAT solver
is used.
-/

namespace VG.Proof.Divstep52

/-- Every step keeps `Fits B` for even `B`. -/
theorem State.Fits.step {B : Int} {s : State} (h : s.Fits B) (hB : B % 2 = 0) (k : Kind) :
    (step k s).Fits B := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  unfold State.Fits
  rcases step_cases k s h0 with h | h | h
  · omega
  · rcases sign_cases k.swapAdd with e | e <;> rw [e] at h <;> omega
  · rcases sign_cases k.keepAdd with e | e <;> rw [e] at h <;> omega

theorem State.Fits.run {B : Int} {s : State} (h : s.Fits B) (hB : B % 2 = 0) (r : Rule) (n : Nat) :
    (run r s n).Fits B := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step hB _

/-- The half-delta step as four linear cases. -/
theorem half_cases (s : State) :
    (s.g % 2 = 0 ∧ 0 ≤ s.y ∧ step halfKind s = ⟨s.y + 1, s.f, s.g / 2⟩) ∨
    (s.g % 2 = 0 ∧ s.y < 0 ∧ step halfKind s = ⟨s.y + 1, s.f, s.g / 2⟩) ∨
    (s.g % 2 = 1 ∧ 0 ≤ s.y ∧ step halfKind s = ⟨-s.y, s.g, (s.g - s.f) / 2⟩) ∨
    (s.g % 2 = 1 ∧ s.y < 0 ∧ step halfKind s = ⟨s.y + 1, s.f, (s.g + s.f) / 2⟩) := by
  unfold step halfKind
  rcases Int.emod_two_eq_zero_or_one s.g with h | h <;> by_cases hy : 0 ≤ s.y <;>
    simp [h, hy, sign, bit, sub_eq_add_neg] <;> omega

/-- From one step to `n` steps, for a relation indexed by the step number. -/
theorem repeat_rep {α : Type} {F : α → α} {R : Nat → α → State → Prop} {r : Rule} {B Y : Int}
    (hB : B % 2 = 0)
    (hstep : ∀ i w s, R i w s → s.Fits B → |s.y| < Y → R (i + 1) (F w) (step (r i) s))
    {w : α} {s : State} (h : R 0 w s) (hs : s.Fits B) (n : Nat) (hy : |s.y| + n ≤ Y) :
    R n (Nat.repeat F n w) (run r s n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    push_cast at hy
    have := run_y_abs_le r s n
    exact hstep n _ _ (ih (by omega)) (hs.run hB r n) (by omega)

/-- Closes `word a = word b` by arithmetic modulo `2^64`. -/
local macro "word_eq" : tactic => `(tactic| first | exact True.intro | rfl | (apply word_congr; omega))

/-! ### Steps that select by `bzhi` -/

/-- What the shift and `bzhi` make of the register `128 g + e`. -/
theorem scaled_facts {G : Word} {g : Int} (hG : G = word (128 * g) ∨ G = word (128 * g + 1))
    (h3 : -2 ^ 56 ≤ g) (h4 : g < 2 ^ 56) :
    sar G 1 = word (64 * g) ∧
    (g % 2 = 1 → (∀ x : Word, bzhi x G = x) ∧ signTest8 (word (-1)) G = true) ∧
    (g % 2 = 0 → (∀ a, a % 2 = 0 → bzhi (word a) G = word 0) ∧ signTest8 (word (-1)) G = false ∧
      ∀ a, bzhi (word a) G = word 0 ∨ bzhi (word a) G = word 1) := by
  rcases hG with rfl | rfl
  · refine ⟨by rw [sar_one (by omega) (by omega)]; word_eq, fun h => ⟨fun x => bzhi_high le_rfl x (by omega), ?_⟩,
      fun h => ⟨fun a _ => bzhi_word_zero _ (by omega), ?_, fun a => .inl (bzhi_word_zero _ (by omega))⟩⟩ <;>
    rw [signTest8_ones] <;> simp <;> omega
  · refine ⟨by rw [sar_one (by omega) (by omega)]; word_eq, fun h => ⟨fun x => bzhi_high le_rfl x (by omega), ?_⟩,
      fun h => ⟨fun a ha => by rw [bzhi_word_one _ (by omega), ha], ?_, fun a => ?_⟩⟩
    · rw [signTest8_ones]; simp; omega
    · rw [signTest8_ones]; simp; omega
    · rw [bzhi_word_one _ (by omega)]
      rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [h]

theorem cmov_true {α : Type} (a b : α) : cmov true a b = a := rfl
theorem cmov_false {α : Type} (a b : α) : cmov false a b = b := rfl

/-- Closes the three parts of a representation with a stray bit. -/
local macro "rep_eq" : tactic => `(tactic| first
  | word_eq | (left; word_eq) | (right; word_eq))

theorem ten_step {w : Regs Word} {s : State} (h : TenRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 62) : TenRep (tenStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  have nz : decide (64 * s.f % 2 ^ 64 ≠ 0) = true := by simp; omega
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, tenStep, TenRep, ScaledRep, ha, hc, hh] <;>
  (first | rw [(even hg).1 _ (by omega)] | rw [(odd hg).1]) <;>
  first | rw [sar_63_neg (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)]
  all_goals
    simp only [carryCmp_ones, carryCmp_zero, nz, xor_word_zero, xor_word_ones, word_sub, word_neg,
      word_add_one, Int.zero_emod, ne_eq, not_true, decide_false, cmov_true, cmov_false]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq

end VG.Proof.Divstep52

/-! ## From crypto-notes' `InverseWord.lean` -/

/-!
# A packed group with `f` negated, on 64-bit words

What `word` does to sums, products, shifts and low bits, for groups of `N ≤ 30` half-delta steps.
-/

namespace VG.Proof.Divstep52

theorem word_dvd (a : Int) : (2 : Int) ^ 64 ∣ (word a).toNat - a := by
  rw [word_toNat]; exact Int.dvd_emod_sub_self

theorem word_shl (a : Int) (n : Nat) : word a <<< n = word (a * 2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [BitVec.shiftLeft_add, ih, word_shl_one]; congr 1; ring

theorem word_two : (2 : Word) = word 2 := rfl
theorem word_three : (3 : Word) = word 3 := rfl

theorem word_and_low (a : Int) {n : Nat} (hn : n ≤ 64) :
    word a &&& word (2 ^ n - 1) = word (a % 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have hp : (0 : Int) < 2 ^ n := by positivity
  have hle : (2 : Int) ^ n ≤ 2 ^ 64 := pow_le_pow_right₀ (by norm_num) hn
  have e1 : (word (2 ^ n - 1)).toNat = 2 ^ n - 1 := by
    have := word_toNat (2 ^ n - 1)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    have h : ((2 ^ n : Nat) : Int) = 2 ^ n := by push_cast; rfl
    omega
  rw [BitVec.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod]
  zify
  rw [word_toNat, word_toNat, Int.emod_emod_of_dvd _ (pow_dvd_pow 2 hn),
    Int.emod_eq_of_lt (a := a % 2 ^ n) (Int.emod_nonneg _ hp.ne')
      (lt_of_lt_of_le (Int.emod_lt_of_pos _ hp) hle)]

/-- Sign extension finds the number of 32 signed bits in the residue class. -/
theorem sx32_word {a x : Int} (h : (2 : Int) ^ 32 ∣ a - x) (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) :
    sx32 (word a) = word x := by
  rw [sx32, word_shl, word_congr (b := x * 2 ^ 32) (by omega), sar_word (by omega) (by omega)]
  congr 1; omega

/-- A logical shift of a word that is right modulo `2^(n+k)` is right modulo `2^k`. -/
theorem shr_dvd {w : Word} {a : Int} {n k : Nat} (h : (2 : Int) ^ (n + k) ∣ w.toNat - a) :
    (2 : Int) ^ k ∣ ((w >>> n).toNat : Int) - a / 2 ^ n := by
  obtain ⟨c, hc⟩ := h
  have hp : (2 : Int) ^ n ≠ 0 := by positivity
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  push_cast
  rw [show (w.toNat : Int) = a + 2 ^ n * (2 ^ k * c) by linear_combination hc,
    Int.add_mul_ediv_left _ _ hp]
  simp

theorem newton_inv {f w : Int} {k : Nat} (h : (2 : Int) ^ k ∣ w * f - 1) :
    (2 : Int) ^ (2 * k) ∣ w * (2 - f * w) * f - 1 := by
  rw [show w * (2 - f * w) * f - 1 = -((w * f - 1) * (w * f - 1)) by ring, two_mul, pow_add]
  exact (mul_dvd_mul h h).neg_right

theorem inv5 {a : Int} (ha : a % 2 = 1) :
    (2 : Int) ^ 5 ∣ ((3 * word a ^^^ 2).toNat : Int) * a - 1 := by
  have h1 : (3 * word a ^^^ 2).toNat % 2 ^ 5 = (3 * word a).toNat % 2 ^ 5 ^^^ 2 := by
    rw [BitVec.toNat_xor, Nat.xor_mod_two_pow]; rfl
  have h2 := word_toNat (3 * a)
  rw [word_three, word_mul] at *
  generalize (word (3 * a) ^^^ 2).toNat = i at *
  generalize (word (3 * a)).toNat = t at *
  have key : ∀ b < 32, b % 2 = 1 → ((3 * b) % 2 ^ 5 ^^^ 2) * b % 32 = 1 := by decide
  obtain ⟨b, hb⟩ : ∃ b : Nat, a % 32 = b := ⟨(a % 32).toNat, by omega⟩
  have := key b (by omega) (by omega)
  rw [show 3 * b % 2 ^ 5 = t % 2 ^ 5 by omega, ← h1] at this
  have h3 : ((i : Int) % 32 * (a % 32)) % 32 = 1 := by rw [hb]; exact_mod_cast this
  rw [← Int.mul_emod] at h3
  omega

/-- STATUS: For an odd word `f`, `inv40 f` is the inverse of `f` modulo `2^40`. -/
theorem inv40_word {a : Int} (ha : a % 2 = 1) :
    ∃ w : Int, inv40 (word a) = word w ∧ (2 : Int) ^ 40 ∣ w * a - 1 := by
  refine ⟨_, ?_, newton_inv (newton_inv (newton_inv (inv5 ha)))⟩
  unfold inv40
  generalize 3 * word a ^^^ 2 = i
  simp only [← word_mul, ← word_sub, word_of_toNat, ← word_two]

theorem Mat.RowsLe.conj {T : Mat} {B : Int} (h : T.RowsLe B) : T.conj.RowsLe B := by
  simpa [Mat.RowsLe, Mat.conj] using h

theorem low_facts {N : Nat} (h1 : 1 ≤ N) (a : Int) :
    0 ≤ a % 2 ^ N ∧ a % 2 ^ N < 2 ^ N ∧ a % 2 ^ N % 2 = a % 2 := by
  have hp : (0 : Int) < 2 ^ N := by positivity
  exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp,
    Int.emod_emod_of_dvd _ (dvd_pow_self 2 (by omega))⟩

theorem Mat.RowsLe.mono {T : Mat} {A B : Int} (h : T.RowsLe A) (hAB : A ≤ B) : T.RowsLe B :=
  ⟨h.1.trans hAB, h.2.trans hAB⟩

/-! ## Passes of two groups, the matrix applied one pass late -/

/-- The state at the head of pass number `i`: the words describe the true state after `2 N i` steps;
the stored long numbers are one pass behind, and `P` is the matrix that waits. -/
structure PassInv (M x : Int) (N i : Nat) (f g d e : Int) (P : Mat) (z f0 g0 : Word) : Prop where
  lag : Lag M x (2 * N) (1 + i * M) (-(run halfDelta (start M x) (2 * N * i)).f)
    (run halfDelta (start M x) (2 * N * i)).g f g d e P
  z : z = word (-((run halfDelta (start M x) (2 * N * i)).y + 1))
  f0 : f0 = word (-(run halfDelta (start M x) (2 * N * i)).f % 2 ^ N)
  g0 : g0 = word ((run halfDelta (start M x) (2 * N * i)).g % 2 ^ N)
  size_f : |f| ≤ M
  size_g : |g| ≤ M

/-- The update of `f, g` in a pass gives the true numbers: any remainder is zero. -/
theorem PassInv.update {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {z f0 g0 : Word}
    (h : PassInv M x N i f g d e P z f0 g0) {f' g' lf lg : Int}
    (hf : 2 ^ (2 * N) * f' + lf = P.u * f + P.v * g) (hg : 2 ^ (2 * N) * g' + lg = P.q * f + P.r * g)
    (lf0 : 0 ≤ lf ∧ lf < 2 ^ (2 * N)) (lg0 : 0 ≤ lg ∧ lg < 2 ^ (2 * N)) :
    f' = -(run halfDelta (Divstep52.start M x) (2 * N * i)).f ∧
    g' = (run halfDelta (Divstep52.start M x) (2 * N * i)).g :=
  ⟨(eq_of_quotient h.lag.row_f hf lf0.1 lf0.2).1, (eq_of_quotient h.lag.row_g hg lg0.1 lg0.2).1⟩

/-- STATUS: The end of that model: with the sign read from bit 1 of the low word, the first
row of the last matrix gives the inverse of `x` up to a multiple of `M` if the steps have reached
`f = ±1`, and a multiple of `M` if `x = 0`; its size is at most `1 + (i + 1) M` (the multiple `t` of `M`
added is at most `2^(2N)`). -/
theorem PassInv.tail {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {z f0 g0 : Word}
    (h : PassInv M x N i f g d e P z f0 g0) (h2 : 2 ≤ N) (h30 : N ≤ 30) (hM : M % 2 = 1)
    (h0 : 0 ≤ M) {d' t : Int} (ht : |t| ≤ 2 ^ (2 * N))
    (hd : 2 ^ (2 * N) * d' = (if f0.getLsbD 1 then -1 else 1) * P.u * d +
      (if f0.getLsbD 1 then -1 else 1) * P.v * e + t * M) :
    ((run halfDelta (Divstep52.start M x) (2 * N * i)).f = 1 ∨
      (run halfDelta (Divstep52.start M x) (2 * N * i)).f = -1 → M ∣ d' * x - 1) ∧
    (x = 0 → M ∣ d') ∧ |d'| ≤ 1 + (i + 1) * M := by
  obtain ⟨a1, a2, a3⟩ := h.lag.tail hM h0 (by split_ifs <;> simp) ht hd
  refine ⟨fun hf => a1 ?_, a2, by linarith⟩
  rw [h.f0]
  rcases hf with hf | hf <;> rw [hf] <;> interval_cases N <;> decide

end VG.Proof.Divstep52

/-! ## From crypto-notes' `PackedMoreDefs.lean` -/

/-!
# Further word programs for divsteps (definitions)

The first step of an inner batch with its index word apart, three more layouts of the half-delta counter, and
the clamp that keeps a counter within a byte.  Lean's core library only.
-/

namespace VG.Proof.Divstep52

/-- The short counter `y` and the rest `d` stand for the true counter `Y`; if something is kept aside,
`y` is at least `m` away from changing its sign. -/
def Shadow (m d y Y : Int) : Prop :=
  (d = 0 ∧ y = Y) ∨ (0 < d ∧ ((m ≤ y ∧ Y = y + d) ∨ (y ≤ -m ∧ Y = y - d)))

end VG.Proof.Divstep52

/-! ## From crypto-notes' `InverseAsmDefs.lean` -/

/-!
# A packed group of the ten-instruction step (definitions)

A model of packed groups of 26 steps (no code runs it).  A group starts from the low 26 bits `f0, g0` of
`f, g`, takes `N ≤ 26` steps on `64 f0` and `128 g0 + 2^62`, and ends with `64 f1 + 2^33 V` and
`128 g1 + e + 2^34 R`, where `(V, R) = 2^(28-N) (v, r)`: the matrix of a group comes out scaled to
`2^28`, that of two groups to `2^56`.  Here `(u v; q r)` is the matrix of the `N` steps, `f1, g1` are
what the steps make of `f0, g0` (`2^N f1 = u f0 + v g0`, `2^N g1 = q f0 + r g0`), and `e` is a stray
bit.  This file needs no library beyond Lean's core.
-/

namespace VG.Proof.Divstep52

/-- The registers between groups: `a = 64 f0`, an index word `g`, `h = 64 g0`, the counter. -/
structure Chain where
  a : Word
  g : Word
  h : Word
  y : Word
  deriving Repr, DecidableEq

/-- The registers stand for the low 26 bits of the state. -/
def Chain.Starts (c : Chain) (s : State) : Prop :=
  c.a = word (64 * (s.f % 2 ^ 26)) ∧ c.h = word (64 * (s.g % 2 ^ 26)) ∧
  ((c.g.toNat : Int) % 256 = 128 * s.g % 256 ∨ (c.g.toNat : Int) % 256 = 128 * s.g % 256 + 1) ∧
  c.y = word s.y

end VG.Proof.Divstep52

/-! ## From crypto-notes' `PackedPublic.lean` -/

/-!
# Steps with a public sign; one negation for two steps; layouts of the counter
-/

/-! ## From crypto-notes' `PackedMore.lean` -/

/-!
# Further word programs for divsteps
-/

namespace VG.Proof.Divstep52

local macro "word_eq" : tactic => `(tactic| first | exact True.intro | rfl | (apply word_congr; omega))
local macro "rep_eq" : tactic => `(tactic| first | word_eq | (left; word_eq) | (right; word_eq))

/-! ### The clamped counter -/

/-- STATUS: For steps whose exchange maps `y` to `-y` (half-delta and public-sign kinds):
while the margin `m` is positive, a step with the short counter makes the same move as the
step with the true counter (same numbers, same matrix), and the margin shrinks by the increment. -/
theorem Shadow.step {m d y Y : Int} (h : Shadow m d y Y) (hm : 0 < m) (k : Kind) (hk : k.off = false)
    (f g : Int) :
    (step k ⟨y, f, g⟩).f = (step k ⟨Y, f, g⟩).f ∧ (step k ⟨y, f, g⟩).g = (step k ⟨Y, f, g⟩).g ∧
    stepMat k ⟨y, f, g⟩ = stepMat k ⟨Y, f, g⟩ ∧
    Shadow (m - bit k.inc) d (step k ⟨y, f, g⟩).y (step k ⟨Y, f, g⟩).y ∧
    |(step k ⟨y, f, g⟩).y| ≤ |y| + bit k.inc := by
  have hs : 0 ≤ y ↔ 0 ≤ Y := by unfold Shadow at h; omega
  have hb := bit_cases k.inc
  have b0 : bit false = 0 := rfl
  unfold Shadow at h ⊢
  simp only [Divstep52.step, stepMat, ← hs, hk, b0, Int.abs_eq_natAbs]
  split_ifs <;> simp only [true_and] <;> omega

/-- The number of increments among the first `n` steps of a rule. -/
def Rule.incs (r : Rule) : Nat → Int
  | 0 => 0
  | n + 1 => r.incs n + bit (r n).inc

theorem Rule.incs_mono (r : Rule) (n : Nat) : r.incs n ≤ r.incs (n + 1) := by
  have := bit_cases (r n).inc; simp only [Rule.incs]; omega

/-- STATUS: For rules whose exchanges map `y` to `-y`,
a run with the short counter equals the run with the true counter as long as the number of
increments stays below the margin; the short counter grows by at most that number. -/
theorem Shadow.run {m d y Y : Int} (h : Shadow m d y Y) (r : Rule) (hr : ∀ k, (r k).off = false)
    (f g : Int) (n : Nat) (hn : r.incs n < m) :
    (run r ⟨y, f, g⟩ n).f = (run r ⟨Y, f, g⟩ n).f ∧ (run r ⟨y, f, g⟩ n).g = (run r ⟨Y, f, g⟩ n).g ∧
    mat r ⟨y, f, g⟩ n = mat r ⟨Y, f, g⟩ n ∧
    Shadow (m - r.incs n) d (run r ⟨y, f, g⟩ n).y (run r ⟨Y, f, g⟩ n).y ∧
    |(run r ⟨y, f, g⟩ n).y| ≤ |y| + r.incs n := by
  induction n with
  | zero => simpa [Rule.incs] using h
  | succ n ih =>
    have := r.incs_mono n
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
    have := i4.step (by omega) (r n) (hr n) (Divstep52.run r ⟨y, f, g⟩ n).f (Divstep52.run r ⟨y, f, g⟩ n).g
    have e : (⟨(Divstep52.run r ⟨Y, f, g⟩ n).y, (Divstep52.run r ⟨y, f, g⟩ n).f,
        (Divstep52.run r ⟨y, f, g⟩ n).g⟩ : State) = Divstep52.run r ⟨Y, f, g⟩ n := by rw [i1, i2]
    rw [e] at this
    obtain ⟨j1, j2, j3, j4, j5⟩ := this
    refine ⟨j1, j2, by rw [mat_succ, mat_succ, i3]; exact congrArg (fun M : Mat => M.mul _) j3, ?_, ?_⟩
    · rw [Rule.incs, ← sub_sub]; exact j4
    · simp only [Rule.incs]; exact j5.trans (by omega)

end VG.Proof.Divstep52

/-! ## From crypto-notes' `InverseAsm.lean` -/

/-!
# A packed inner batch of the ten-instruction step computes the scaled matrix and the next low bits

The steps, the hand-overs and the product of the two matrices of a batch are modelled on words.  The start,
the limb arithmetic of the long numbers and the final reduction are not modelled in this file: the
updates appear as equations between integers.
-/

namespace VG.Proof.Divstep52

theorem word_shr (a : Int) (n : Nat) : word a >>> n = word (a % 2 ^ 64 / 2 ^ n) := by
  rw [← word_of_toNat (word a >>> n), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← word_toNat]
  push_cast; rfl

/-- The state at the head of pass number `i`: the registers describe the true state after `2 N i`
steps; the long numbers are one pass behind, and `P` is the matrix that waits. -/
structure AsmInv (M x : Int) (N i : Nat) (f g d e : Int) (P : Mat) (c : Chain) : Prop where
  lag : Lag M x 56 (1 + i * M) (run halfDelta (start M x) (2 * N * i)).f
    (run halfDelta (start M x) (2 * N * i)).g f g d e P
  regs : c.Starts (run halfDelta (start M x) (2 * N * i))
  even : 16 ∣ P.u ∧ 16 ∣ P.v ∧ 16 ∣ P.q ∧ 16 ∣ P.r
  size_f : |f| ≤ M
  size_g : |g| ≤ M

/-- STATUS: The end: with the sign read from bit 7 of the register `64 f`, the first row of the last
matrix gives the inverse of `x` up to a multiple of `M` if the steps have reached `f = ±1`, and a
multiple of `M` if `x = 0`; its size is at most `1 + (i + 1) M` (the multiple `t` of `M` added is at
most `2^56`). -/
theorem AsmInv.tail {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {c : Chain}
    (h : AsmInv M x N i f g d e P c) (hM : M % 2 = 1) (h0 : 0 ≤ M) {d' t : Int} (ht : |t| ≤ 2 ^ 56)
    (hd : 2 ^ 56 * d' = (if c.a.getLsbD 7 then -1 else 1) * P.u * d +
      (if c.a.getLsbD 7 then -1 else 1) * P.v * e + t * M) :
    ((run halfDelta (Divstep52.start M x) (2 * N * i)).f = 1 ∨
      (run halfDelta (Divstep52.start M x) (2 * N * i)).f = -1 → M ∣ d' * x - 1) ∧
    (x = 0 → M ∣ d') ∧ |d'| ≤ 1 + (i + 1) * M := by
  obtain ⟨a1, a2, a3⟩ := h.lag.tail hM h0 (by split_ifs <;> simp) ht hd
  refine ⟨fun hf => a1 ?_, a2, by linarith⟩
  rw [h.regs.1]
  rcases hf with hf | hf <;> rw [hf] <;> decide

end VG.Proof.Divstep52
