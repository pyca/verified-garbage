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

/-- At the start the waiting matrix is `2^K` times the unit matrix; `f` is `M` or `-M`. -/
theorem Lag.start (M x : Int) (K : Nat) {f : Int} (hf : f = M ∨ f = -M) :
    Lag M x K 1 f x f x 0 1 ⟨2 ^ K, 0, 0, 2 ^ K⟩ where
  row_f := by simp
  row_g := by simp
  tracks_d := by rcases hf with rfl | rfl <;> simp [Tracks]
  tracks_e := by simp [Tracks]
  rows := by simp [Mat.RowsLe]
  size_d := by simp
  size_e := by simp
  zero _ := by simp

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

/-- STATUS: One pass with the matrix applied late: after the update by `P` the stored numbers are
`F, G` and new cofactors whose bound has grown by `M`; any matrix `P'` that takes `(F, G)` to
`2^K (F', G')` may wait next. -/
theorem Lag.pass {M x B F G f g d e : Int} {K : Nat} {P : Mat} (h : Lag M x K B F G f g d e P)
    (hM : M % 2 = 1) (h0 : 0 ≤ M) {d' e' t t' F' G' : Int} {P' : Mat}
    (ht : |t| ≤ 2 ^ K) (ht' : |t'| ≤ 2 ^ K)
    (hd : 2 ^ K * d' = P.u * d + P.v * e + t * M) (he : 2 ^ K * e' = P.q * d + P.r * e + t' * M)
    (hF : 2 ^ K * F' = P'.u * F + P'.v * G) (hG : 2 ^ K * G' = P'.q * F + P'.r * G)
    (hP : P'.RowsLe (2 ^ K)) (hz : x = 0 → P'.v = 0) :
    Lag M x K (B + M) F' G' F G d' e' P' := by
  obtain ⟨a1, a2, a3⟩ := h.row hM h0 (s := 1) (.inl rfl) ht (by simpa using hd)
  refine ⟨hF, hG, by simpa using a1, ?_, hP, a2, ?_, fun hx => ⟨a3 hx, hz hx⟩⟩
  · exact h.tracks_d.update (a := 1) (N := K) (k := K) hM h.tracks_e h.row_g
      (by rw [he]; simp) (by simp)
  · simpa using update_size (j := 0) h0 h.rows.2 h.size_d h.size_e ht' he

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

/-- The overflow flag of `cmp` on the low bytes (computing `a - b`). -/
def overflowCmp8 (a b : Word) : Bool := (a.setWidth 8).ssubOverflow (b.setWidth 8)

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

/-! ## The masked step on half of the negated `f`

The register `a` holds `(-f - 1)/2`: the odd number `-f` without its lowest bit.  Twelve operations
(copies of registers not counted) without any special instruction. -/

/-- The step with `a = (-f - 1)/2`, `g` itself, and `c = -(y + 1)`. -/
def halvedStep (w : Regs Word) : Regs Word :=
  let b := w.g &&& 1
  let c := sar w.c 63
  let o := -b
  let t := (w.a ^^^ c) &&& o
  let s := c &&& o
  let z := (w.c ^^^ s) - 1
  let y := sar w.g 1 - t
  ⟨w.a - (y &&& s), y, z⟩

/-- The registers of `halvedStep`. -/
def halvedRegs (s : State) : Regs Word := ⟨word ((-s.f - 1) / 2), word s.g, word (-(s.y + 1))⟩

/-- The same with `g` kept complemented, which takes the new `g` off the path to the new `a`. -/
def halvedNotStep (w : Regs Word) : Regs Word :=
  let c := sar w.c 63
  let h := sar w.g 1
  let o := (w.g &&& 1) - 1
  let s := c &&& o
  ⟨w.a + ((h - w.a) &&& s), h + ((w.a ^^^ c) &&& o), (w.c ^^^ s) - 1⟩

/-- The registers of `halvedNotStep`. -/
def halvedNotRegs (s : State) : Regs Word :=
  ⟨word ((-s.f - 1) / 2), word (-s.g - 1), word (-(s.y + 1))⟩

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

/-- Ten instructions; the counter register holds `2^63 + y`; the exchange is the sign flag of a
byte-wide `test`. -/
def tenTestStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let h := sar w.g 1
  let swap := signTest8 n w.g
  ⟨cmov swap h w.a, h + (t ^^^ n) + 1, cmov swap (-w.c) (w.c + 1)⟩

/-- The same words, with the exchange read from the sign flag of `bzhi` on the counter. -/
def tenSignStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let h := sar w.g 1
  let swap := (bzhi w.c w.g).msb
  ⟨cmov swap h w.a, h + (t ^^^ n) + 1, cmov swap (-w.c) (w.c + 1)⟩

/-- The registers of `tenTestStep` and `tenSignStep`. -/
def BiasedRep (w : Regs Word) (s : State) : Prop := ScaledRep w s ∧ w.c = word (2 ^ 63 + s.y)

/-- Nine instructions.  The counter is updated without a conditional move, by an exclusive or with
`bzhi n g`, which is the mask of an exchange but may be a stray `1`; the counter register holds
`2^63 + 4097 y + 2048` up to an error that grows by at most one a step. -/
def nineStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let s := bzhi n w.g
  let h := sar w.g 1
  ⟨cmov s.msb h w.a, h + (t ^^^ n) + 1, (w.c ^^^ s) + 4097⟩

/-- The registers of `nineStep`, with an error of at most `E` in the counter. -/
def NineRep (E : Int) (w : Regs Word) (s : State) : Prop :=
  ScaledRep w s ∧ ∃ c : Int, -E ≤ c ∧ c ≤ E ∧ w.c = word (2 ^ 63 + 4097 * s.y + 2048 + c)

/-- The `bzhi` step without conditional moves, for compilers: `a = -64 f`, and the counter register
holds `-64 (y + 1)` with six stray low bits. -/
def maskedBzhiStep (w : Regs Word) : Regs Word :=
  let t := bzhi w.a w.g
  let c := sar w.c 63
  let s := bzhi c w.g
  let p := w.c ^^^ s
  let h := sar w.g 1
  let x := w.a + h
  let u := t ^^^ c
  ⟨w.a - (x &&& s), h - u, p + word (-64)⟩

/-- The registers of `maskedBzhiStep`. -/
def MaskedBzhiRep (w : Regs Word) (s : State) : Prop :=
  w.a = word (-64 * s.f) ∧ (w.g = word (128 * s.g) ∨ w.g = word (128 * s.g + 1)) ∧
  ∃ c : Int, 0 ≤ c ∧ c < 64 ∧ w.c = word (-64 * (s.y + 1) + c)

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

/-- The layout does what it should for all `|y| ≤ Y`. -/
def Counter.Works {γ : Type} (C : Counter γ) (Y : Int) : Prop :=
  ∀ y : Int, -Y ≤ y → y ≤ Y →
    C.neg (C.enc y) = C.enc (-y) ∧ C.inc (C.enc y) = C.enc (y + 1) ∧
    ∀ g : Int, C.test (C.enc y) (word (128 * g)) = decide (g % 2 = 1 ∧ 0 ≤ y)

/-- A step with public sign and increment; `n` is a register that holds the negated counter. -/
def publicStepWith {γ : Type} (C : Counter γ) (add inc : Bool) (n : γ) (w : Regs γ) : Regs γ :=
  let t := bzhi w.a w.g
  let swap := C.test w.c w.g
  let h := sar w.g 1
  ⟨cmov swap h w.a, if add then h + t else h - t, cmov swap n (if inc then C.inc w.c else w.c)⟩

/-- The step with its own negation. -/
def publicStep {γ : Type} (C : Counter γ) (add inc : Bool) (w : Regs γ) : Regs γ :=
  publicStepWith C add inc (C.neg w.c) w

/-- Three steps of the rule of period three with two negations: the first serves two steps. -/
def threeSteps {γ : Type} (C : Counter γ) (w : Regs γ) : Regs γ :=
  let n := C.neg w.c
  let w1 := publicStepWith C false false n w
  let w2 := publicStepWith C false true n w1
  publicStepWith C true true (C.neg w2.c) w2

/-- The registers of the steps with a public sign. -/
def publicRegs {γ : Type} (C : Counter γ) (s : State) : Regs γ :=
  ⟨word (64 * s.f), word (128 * s.g), C.enc s.y⟩

/-- `2^63 + y` in 64 bits. -/
def biased64 : Counter Word where
  enc y := word (2 ^ 63 + y)
  neg c := -c
  inc c := c + 1
  test c g := (bzhi c g).msb

/-- `2^31 + 2 y` in 32 bits. -/
def biased32 : Counter (BitVec 32) where
  enc y := BitVec.ofInt 32 (2 ^ 31 + 2 * y)
  neg c := -c
  inc c := c + 2
  test c g := (bzhi c g).msb

/-- `y` itself, read as a signed byte: the low byte of `128 g` is `-128` or `0`, so subtracting it
overflows exactly when `g` is odd and `y ≥ 0`. -/
def byteCounter : Counter Word where
  enc y := word y
  neg c := -c
  inc c := c + 1
  test c g := overflowCmp8 c g

/-- The counter and its negative in the two halves of a 64-bit word: negation is a rotation (`rorx`,
which writes no flag). -/
def paired64 : Counter Word where
  enc y := word ((2 ^ 31 + y) + 2 ^ 32 * (2 ^ 31 - y))
  neg c := c.rotateRight 32
  inc c := c + word (1 - 2 ^ 32)
  test c g := (bzhi (c.setWidth 32) g).msb

/-- The counter and its negative in the two halves of a 32-bit word. -/
def paired32 : Counter (BitVec 32) where
  enc y := BitVec.ofInt 32 (2 ^ 16 * (2 ^ 15 + y) + (2 ^ 15 - y))
  neg c := c.rotateRight 16
  inc c := c + BitVec.ofInt 32 (2 ^ 16 - 1)
  test c g := (bzhi c g).msb

/-- The same for code that counts `2 y`. -/
def paired32Doubled : Counter (BitVec 32) where
  enc y := BitVec.ofInt 32 (2 ^ 16 * (2 ^ 15 + 2 * y) + (2 ^ 15 - 2 * y))
  neg c := c.rotateRight 16
  inc c := c + BitVec.ofInt 32 (2 ^ 17 - 2)
  test c g := (bzhi c g).msb

/-- Three steps of the rule of period three with the byte counter kept as `y - 1` between blocks, so
that both negations are complements: `-y = ~(y - 1)` and `-y - 1 = ~y`. -/
def threeStepsByte (w : Regs Word) : Regs Word :=
  let w0 : Regs Word := ⟨w.a, w.g, w.c + 1⟩
  let n := ~~~w.c
  let w1 := publicStepWith byteCounter false false n w0
  let w2 := publicStepWith byteCounter false true n w1
  publicStepWith byteCounter true false (~~~w2.c) w2

/-- The registers of `threeStepsByte`. -/
def byteRegs (s : State) : Regs Word := ⟨word (64 * s.f), word (128 * s.g), word (s.y - 1)⟩


end VG.Proof.Divstep52

/-! ## From crypto-notes' `InverseWordDefs.lean` -/

/-!
# A packed group with `f` negated, on 64-bit words (definitions)

Start and end of a group of `N ≤ 30` steps of `halvedStep`.  The numbers are `-f` and `g`; the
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

/-- The registers at the start of a group. -/
def halvedInit (N : Nat) (f0 g0 z : Word) : Regs Word := ⟨f0 >>> 1, g0 + word (2 ^ (2 * N + 1)), z⟩

/-- What the end of a group delivers: the matrix, the low bits for the next group, and the new
numbers modulo a power of two. -/
structure GroupEnd where
  u : Word
  v : Word
  q : Word
  r : Word
  f0 : Word
  g0 : Word
  f : Word
  g : Word
  deriving Repr, DecidableEq

/-- Sign extension of the low 32 bits. -/
def sx32 (w : Word) : Word := sar (w <<< 32) 32

/-- The end of a group: `x, y` are the registers after the steps, `inv = 1/f0`, `ratio = g0/f0`, and
`fh, gh` are the bits of the numbers above the low `N`. -/
def halvedFinish (N : Nat) (x y inv ratio fh gh : Word) : GroupEnd :=
  let low := word (2 ^ N - 1)
  let c := gh - ratio * fh
  let v := sar (x + word (2 ^ (N - 1))) N
  let r := sar (y + word (2 ^ N)) (N + 1)
  let f1 := 2 * x + 1 - (v <<< (N + 1))
  let g1 := y - (r <<< (N + 1))
  let high := inv <<< N
  let u := sx32 (f1 * high - v * ratio)
  let q := sx32 (g1 * high - r * ratio)
  ⟨u, v, q, r, (f1 + v * c) &&& low, (g1 + r * c) &&& low, f1 + u * fh + v * gh, g1 + q * fh + r * gh⟩

/-- A whole group: the new counter word and the group's end. -/
def halvedGroup (N : Nat) (f0 g0 z fh gh : Word) : Word × GroupEnd :=
  let w := Nat.repeat halvedStep N (halvedInit N f0 g0 z)
  (w.c, halvedFinish N w.a w.g (inv40 f0) (g0 * inv40 f0) fh gh)

/-- The matrix that acts on `(-f, g)` as `T` acts on `(f, g)`. -/
def Mat.conj (T : Mat) : Mat := ⟨T.u, -T.v, -T.q, T.r⟩

/-- The matrix in the words of a group's end, read as signed numbers. -/
def GroupEnd.mat (o : GroupEnd) : Mat := ⟨o.u.toInt, o.v.toInt, o.q.toInt, o.r.toInt⟩

/-! ## The whole portable inversion, with the long numbers as integers -/

/-- Long numbers (`f` and `d` negated, one pass behind), the waiting matrix, and the three words. -/
structure Portable where
  f : Int
  g : Int
  d : Int
  e : Int
  P : Mat
  z : Word
  f0 : Word
  g0 : Word

/-- A pass of two groups of `N` steps; `w = -1/M` modulo `2^(2N)`. -/
def Portable.pass (M w : Int) (N : Nat) (s : Portable) : Portable :=
  let f := (s.P.u * s.f + s.P.v * s.g) / 2 ^ (2 * N)
  let g := (s.P.q * s.f + s.P.r * s.g) / 2 ^ (2 * N)
  let A := halvedGroup N s.f0 s.g0 s.z (word (f / 2 ^ N)) (word (g / 2 ^ N))
  let B := halvedGroup N A.2.f0 A.2.g0 A.1 (A.2.f >>> N) (A.2.g >>> N)
  ⟨f, g, montDiv M w (2 * N) (s.P.u * s.d + s.P.v * s.e),
    montDiv M w (2 * N) (s.P.q * s.d + s.P.r * s.e), B.2.mat.mul A.2.mat, B.1, B.2.f0, B.2.g0⟩

/-- The start. -/
def Portable.start (M x : Int) (N : Nat) : Portable :=
  ⟨-M, x, 0, 1, ⟨2 ^ (2 * N), 0, 0, 2 ^ (2 * N)⟩, word (-1), word (-M % 2 ^ N), word (x % 2 ^ N)⟩

/-- The inverse of `x` modulo `M = 2^n - δ`. -/
def portableInverse (n : Nat) (δ w : Int) (N passes : Nat) (x : Int) : Int :=
  let M := 2 ^ n - δ
  let s := Nat.repeat (Portable.pass M w N) passes (Portable.start M x N)
  let σ : Int := if s.f0.getLsbD 1 then -1 else 1
  foldFinish n δ 32 (montDiv M w (2 * N) (σ * s.P.u * s.d + σ * s.P.v * s.e))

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
theorem word_one : word 1 = 1 := rfl
theorem word_ones : word (-1) = BitVec.allOnes 64 := rfl
theorem word_add_one (a : Int) : word a + 1 = word (a + 1) := word_add a 1
theorem word_sub_one (a : Int) : word a - 1 = word (a - 1) := word_sub a 1
theorem word_not (a : Int) : ~~~word a = word (-a - 1) := by
  rw [← word_sub_one, ← word_neg, BitVec.not_eq_neg_add]; rfl

theorem word_shl_one (a : Int) : word a <<< 1 = word (2 * a) := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat (2 * a)
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem word_shr_one (a : Int) : word a >>> 1 = word (a % 2 ^ 64 / 2) := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat (a % 2 ^ 64 / 2)
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem xor_word_zero (x : Word) : x ^^^ word 0 = x := by simp [word_zero]
theorem and_word_zero (x : Word) : x &&& word 0 = word 0 := by simp [word_zero]
theorem word_zero_and (x : Word) : word 0 &&& x = word 0 := by simp [word_zero]
theorem and_word_ones (x : Word) : x &&& word (-1) = x := by rw [word_ones, BitVec.and_allOnes]
theorem word_ones_and (x : Word) : word (-1) &&& x = x := by rw [word_ones, BitVec.allOnes_and]
theorem xor_word_ones (a : Int) : word a ^^^ word (-1) = word (-a - 1) := by
  rw [word_ones, BitVec.xor_allOnes, word_not]

theorem word_and_one (a : Int) : word a &&& 1 = word (a % 2) := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat (a % 2)
  rw [BitVec.toNat_and, show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]; omega

theorem word_xor_one (a : Int) : word a ^^^ word 1 = word (a + 1 - 2 * (a % 2)) := by
  apply BitVec.eq_of_toNat_eq
  have := word_toNat a; have := word_toNat (a + 1 - 2 * (a % 2))
  rw [BitVec.toNat_xor, show (word 1).toNat = 1 from rfl]
  rcases Nat.even_or_odd (word a).toNat with h | h
  · rw [Nat.xor_one_of_even h]; obtain ⟨k, hk⟩ := h; omega
  · rw [Nat.xor_one_of_odd h]; obtain ⟨k, hk⟩ := h; omega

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

/-- A word with the top bit as bias: the sign mask is set for the upper half. -/
theorem sar_63_high {a : Int} (h1 : 2 ^ 63 ≤ a) (h2 : a < 2 ^ 64) : sar (word a) 63 = word (-1) := by
  rw [word_congr (b := a - 2 ^ 64) (by omega)]; exact sar_63_neg (by omega) (by omega)

theorem msb_word (a : Int) : (word a).msb = decide (2 ^ 63 ≤ a % 2 ^ 64) := by
  have := word_toNat a
  rw [BitVec.msb_eq_decide]; congr 1; apply propext; omega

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

theorem signTest8_zero (x : Word) : signTest8 (word 0) x = false := by
  simp [signTest8, word_zero]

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

/-! ### The masked steps on half of the negated `f` -/

theorem halved_step {s : State} (hs : s.Fits (2 ^ 63)) (hy : |s.y| < 2 ^ 62) :
    halvedStep (halvedRegs s) = halvedRegs (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  rw [abs_lt] at hy
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, halvedStep, halvedRegs, word_and_one, hg, sar_one h3 h4, word_neg] <;>
  first | rw [sar_63_neg (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)]
  all_goals
    simp only [neg_zero, and_word_zero, and_word_ones, xor_word_zero, xor_word_ones, word_sub,
      word_sub_one, Regs.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> word_eq

/-- STATUS: `n` repetitions of the twelve-operation masked step (registers `(-f-1)/2`, `g`, `-(y+1)`)
perform `n` half-delta divsteps, for all odd `|f| ≤ 2^63`, `-2^63 ≤ g < 2^63`
and `|y| + n ≤ 2^62`. -/
theorem halved_run {s : State} (hs : s.Fits (2 ^ 63)) (n : Nat) (hy : |s.y| + n ≤ 2 ^ 62) :
    Nat.repeat halvedStep n (halvedRegs s) = halvedRegs (run halfDelta s n) :=
  repeat_rep (R := fun _ w s => w = halvedRegs s) (by norm_num)
    (fun _ _ _ h hs hy => h ▸ halved_step hs hy) rfl hs n hy

theorem halvedNot_step {s : State} (hs : s.Fits (2 ^ 63)) (hy : |s.y| < 2 ^ 62) :
    halvedNotStep (halvedNotRegs s) = halvedNotRegs (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  rw [abs_lt] at hy
  have hh := sar_one (a := -s.g - 1) (by omega) (by omega)
  have p0 : s.g % 2 = 0 → (-s.g - 1) % 2 - 1 = 0 := by omega
  have p1 : s.g % 2 = 1 → (-s.g - 1) % 2 - 1 = -1 := by omega
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, halvedNotStep, halvedNotRegs, word_and_one, hh, word_sub_one] <;>
  (first | rw [p0 hg] | rw [p1 hg]) <;>
  first | rw [sar_63_neg (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)]
  all_goals
    simp only [and_word_zero, and_word_ones, xor_word_zero, xor_word_ones, word_sub, word_add,
      word_sub_one, Regs.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> word_eq

/-- STATUS: The same for the variant that keeps `g` complemented. -/
theorem halvedNot_run {s : State} (hs : s.Fits (2 ^ 63)) (n : Nat) (hy : |s.y| + n ≤ 2 ^ 62) :
    Nat.repeat halvedNotStep n (halvedNotRegs s) = halvedNotRegs (run halfDelta s n) :=
  repeat_rep (R := fun _ w s => w = halvedNotRegs s) (by norm_num)
    (fun _ _ _ h hs hy => h ▸ halvedNot_step hs hy) rfl hs n hy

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

/-- STATUS: `n` repetitions of the ten-instruction step (`64 f`, `128 g + e`, counter `y`, exchange by
the carry of one comparison) perform `n` half-delta divsteps, for all odd `|f| ≤ 2^56` and
`-2^56 ≤ g < 2^56`, and `|y| + n ≤ 2^62`. -/
theorem ten_run {w : Regs Word} {s : State} (h : TenRep w s) (hs : s.Fits (2 ^ 56)) (n : Nat)
    (hy : |s.y| + n ≤ 2 ^ 62) : TenRep (Nat.repeat tenStep n w) (run halfDelta s n) :=
  repeat_rep (R := fun _ => TenRep) (by norm_num) (fun _ _ _ h hs hy => ten_step h hs hy) h hs n hy

theorem tenTest_step {w : Regs Word} {s : State} (h : BiasedRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 62) : BiasedRep (tenTestStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, tenTestStep, BiasedRep, ScaledRep, ha, hc, hh] <;>
  (first | rw [(even hg).1 _ (by omega)] | rw [(odd hg).1]) <;>
  (first
    | (rw [sar_63_high (by omega) (by omega)]; first | rw [(even hg).2.1] | rw [(odd hg).2])
    | rw [sar_63_nonneg (by omega) (by omega), signTest8_zero])
  all_goals
    simp only [xor_word_zero, xor_word_ones, word_add, word_neg, word_add_one, cmov_true, cmov_false]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq

/-- STATUS: The same for the ten-instruction step with the counter `2^63 + y` and the exchange by the
sign flag of a byte-wide test. -/
theorem tenTest_run {w : Regs Word} {s : State} (h : BiasedRep w s) (hs : s.Fits (2 ^ 56)) (n : Nat)
    (hy : |s.y| + n ≤ 2 ^ 62) : BiasedRep (Nat.repeat tenTestStep n w) (run halfDelta s n) :=
  repeat_rep (R := fun _ => BiasedRep) (by norm_num) (fun _ _ _ h hs hy => tenTest_step h hs hy)
    h hs n hy

theorem msb_small {x : Word} (h : x = word 0 ∨ x = word 1) : x.msb = false := by
  rcases h with rfl | rfl <;> rfl

theorem tenSign_step {w : Regs Word} {s : State} (h : BiasedRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 62) : BiasedRep (tenSignStep w) (step halfKind s) := by
  have e : tenSignStep w = tenTestStep w := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hs
    obtain ⟨⟨ha, hG⟩, hc⟩ := h
    obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
    rw [abs_lt] at hy
    have : (bzhi w.c w.g).msb = signTest8 (sar w.c 63) w.g := by
      rw [hc]
      rcases Int.emod_two_eq_zero_or_one s.g with hg | hg <;> by_cases hy' : 0 ≤ s.y
      · rw [msb_small ((even hg).2.2 _), sar_63_high (by omega) (by omega), (even hg).2.1]
      · rw [msb_small ((even hg).2.2 _), sar_63_nonneg (by omega) (by omega), signTest8_zero]
      · rw [(odd hg).1, sar_63_high (by omega) (by omega), (odd hg).2, msb_word]; simp; omega
      · rw [(odd hg).1, sar_63_nonneg (by omega) (by omega), signTest8_zero, msb_word]; simp; omega
    simp only [tenSignStep, tenTestStep, this]
  exact e ▸ tenTest_step h hs hy

/-- STATUS: The same with the exchange read from the sign flag of `bzhi` on the counter. -/
theorem tenSign_run {w : Regs Word} {s : State} (h : BiasedRep w s) (hs : s.Fits (2 ^ 56)) (n : Nat)
    (hy : |s.y| + n ≤ 2 ^ 62) : BiasedRep (Nat.repeat tenSignStep n w) (run halfDelta s n) :=
  repeat_rep (R := fun _ => BiasedRep) (by norm_num) (fun _ _ _ h hs hy => tenSign_step h hs hy)
    h hs n hy

theorem nine_step {E : Int} {w : Regs Word} {s : State} (h : NineRep E w s) (hE : E ≤ 2048)
    (hs : s.Fits (2 ^ 56)) (hy : |s.y| < 2 ^ 50) : NineRep (E + 1) (nineStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, c, c1, c2, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  have m1 : (word (-1)).msb = true := rfl
  have m0 : (word 0).msb = false := rfl
  have m1' : (word 1).msb = false := rfl
  have k : (4097 : Word) = word 4097 := rfl
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, nineStep, NineRep, ScaledRep, ha, hc, hh]
  · rw [(even hg).1 _ (by omega), sar_63_high (by omega) (by omega)]
    rcases (even hg).2.2 (-1) with e | e <;>
    simp only [e, m0, m1', k, xor_word_zero, xor_word_ones, word_xor_one, word_add, word_add_one,
      cmov_false]
    · exact ⟨⟨trivial, by rep_eq⟩, c, by omega, by omega, by word_eq⟩
    · exact ⟨⟨trivial, by rep_eq⟩, c + 1 - 2 * ((2 ^ 63 + 4097 * s.y + 2048 + c) % 2), by omega,
        by omega, by word_eq⟩
  · rw [(even hg).1 _ (by omega), sar_63_nonneg (by omega) (by omega), (even hg).1 _ (by omega)]
    simp only [m0, k, xor_word_zero, word_add, word_add_one, cmov_false]
    exact ⟨⟨trivial, by rep_eq⟩, c, by omega, by omega, by word_eq⟩
  · rw [(odd hg).1, (odd hg).1, sar_63_high (by omega) (by omega)]
    simp only [m1, k, xor_word_ones, word_add, word_add_one, cmov_true]
    exact ⟨⟨trivial, by rep_eq⟩, -c, by omega, by omega, by word_eq⟩
  · rw [(odd hg).1, (odd hg).1, sar_63_nonneg (by omega) (by omega)]
    simp only [m0, k, xor_word_zero, word_add, word_add_one, cmov_false]
    exact ⟨⟨trivial, by rep_eq⟩, c, by omega, by omega, by word_eq⟩

/-- STATUS: `n` repetitions of the nine-instruction step perform `n` half-delta divsteps as long as
the error of the counter, which grows by at most one a step, stays within 2048: from an exact counter,
2049 steps (same ranges of `f` and `g`, `|y| + n ≤ 2^50`). -/
theorem nine_run {E : Int} {w : Regs Word} {s : State} (h : NineRep E w s) (hs : s.Fits (2 ^ 56))
    (n : Nat) (hE : E + n ≤ 2049) (hy : |s.y| + n ≤ 2 ^ 50) :
    NineRep (E + n) (Nat.repeat nineStep n w) (run halfDelta s n) := by
  have := repeat_rep (F := nineStep) (r := halfDelta) (B := 2 ^ 56) (Y := 2 ^ 50)
    (R := fun i w s => E + i ≤ 2049 → NineRep (E + i) w s) (by norm_num)
    (fun i w s h hs hy hi => by
      push_cast at hi ⊢
      rw [← add_assoc]; exact nine_step (h (by omega)) (by omega) hs hy)
    (w := w) (fun _ => by simpa using h) hs n hy
  exact this hE

theorem maskedBzhi_step {w : Regs Word} {s : State} (h : MaskedBzhiRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 56) : MaskedBzhiRep (maskedBzhiStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨ha, hG, c, c1, c2, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  have a1 : ∀ a, word a &&& word 1 = word (a % 2) := word_and_one
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, maskedBzhiStep, MaskedBzhiRep, ha, hc, hh]
  · rw [(even hg).1 _ (by omega), sar_63_neg (by omega) (by omega)]
    rcases (even hg).2.2 (-1) with e | e <;>
    simp only [e, a1, and_word_zero, xor_word_zero, xor_word_ones, word_xor_one, word_add, word_sub]
    · exact ⟨by word_eq, by rep_eq, c, by omega, by omega, by word_eq⟩
    · exact ⟨by word_eq, by rep_eq, c + 1 - 2 * (c % 2), by omega, by omega, by word_eq⟩
  · rw [(even hg).1 _ (by omega), sar_63_nonneg (by omega) (by omega), (even hg).1 _ (by omega)]
    simp only [and_word_zero, xor_word_zero, word_add, word_sub]
    exact ⟨by word_eq, by rep_eq, c, by omega, by omega, by word_eq⟩
  · rw [(odd hg).1, (odd hg).1, sar_63_neg (by omega) (by omega)]
    simp only [and_word_ones, xor_word_ones, word_add, word_sub]
    exact ⟨by word_eq, by rep_eq, 63 - c, by omega, by omega, by word_eq⟩
  · rw [(odd hg).1, (odd hg).1, sar_63_nonneg (by omega) (by omega)]
    simp only [and_word_zero, xor_word_zero, word_add, word_sub]
    exact ⟨by word_eq, by rep_eq, c, by omega, by omega, by word_eq⟩

/-- STATUS: The same for the `bzhi` step without conditional moves (`-64 f`, `128 g + e`, counter
`-64 (y + 1)` with six stray bits), for `|y| + n ≤ 2^56`. -/
theorem maskedBzhi_run {w : Regs Word} {s : State} (h : MaskedBzhiRep w s) (hs : s.Fits (2 ^ 56))
    (n : Nat) (hy : |s.y| + n ≤ 2 ^ 56) :
    MaskedBzhiRep (Nat.repeat maskedBzhiStep n w) (run halfDelta s n) :=
  repeat_rep (R := fun _ => MaskedBzhiRep) (by norm_num)
    (fun _ _ _ h hs hy => maskedBzhi_step h hs hy) h hs n hy

end VG.Proof.Divstep52

/-! ## From crypto-notes' `InverseWord.lean` -/

/-!
# A packed group with `f` negated, on 64-bit words

`halvedGroup` computes the matrix of `N ≤ 30` half-delta steps, the counter, and the low bits of
the next group.  Two such groups make a pass of the portable inversion.
-/

namespace VG.Proof.Divstep52

theorem word_congr_dvd {a b : Int} (h : (2 : Int) ^ 64 ∣ a - b) : word a = word b :=
  word_congr (Int.emod_eq_zero_of_dvd h)

theorem word_dvd (a : Int) : (2 : Int) ^ 64 ∣ (word a).toNat - a := by
  rw [word_toNat]; exact Int.dvd_emod_sub_self

theorem dvd_word {a c : Int} {k : Nat} (hk : k ≤ 64) (h : (2 : Int) ^ k ∣ a - c) :
    (2 : Int) ^ k ∣ (word a).toNat - c := by
  convert ((pow_dvd_pow 2 hk).trans (word_dvd a)).add h using 1; ring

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

theorem Mat.conj_mul (A B : Mat) : (A.mul B).conj = A.conj.mul B.conj := by
  simp only [Mat.mul, Mat.conj, Mat.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- What the words at a group's end hold, for the state `t` after the group and its matrix `T`:
the matrix for `(-f, g)`, the low `N` bits, and the numbers modulo `2^k`. -/
structure GroupEnd.Holds (o : GroupEnd) (N k : Nat) (T : Mat) (t : State) : Prop where
  u : o.u = word T.conj.u
  v : o.v = word T.conj.v
  q : o.q = word T.conj.q
  r : o.r = word T.conj.r
  f0 : o.f0 = word (-t.f % 2 ^ N)
  g0 : o.g0 = word (t.g % 2 ^ N)
  f : (2 : Int) ^ k ∣ o.f.toNat - -t.f
  g : (2 : Int) ^ k ∣ o.g.toNat - t.g

/-- The state whose registers start the group: the low bits of `(-f, g)`, with the mark. -/
def State.halvedPacked (N : Nat) (s : State) : State :=
  ⟨s.y, -(-s.f % 2 ^ N), s.g % 2 ^ N + 2 ^ (N + 1) * 2 ^ N⟩

theorem emod_eq_of_dvd_sub {a b n : Int} (h : n ∣ a - b) : a % n = b % n :=
  (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 (Int.emod_eq_zero_of_dvd h)

theorem low_facts {N : Nat} (h1 : 1 ≤ N) (a : Int) :
    0 ≤ a % 2 ^ N ∧ a % 2 ^ N < 2 ^ N ∧ a % 2 ^ N % 2 = a % 2 := by
  have hp : (0 : Int) < 2 ^ N := by positivity
  exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp,
    Int.emod_emod_of_dvd _ (dvd_pow_self 2 (by omega))⟩

theorem halvedInit_eq {N : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (s : State) (ho : s.f % 2 = 1) :
    halvedInit N (word (-s.f % 2 ^ N)) (word (s.g % 2 ^ N)) (word (-(s.y + 1))) =
      halvedRegs (s.halvedPacked N) ∧ (s.halvedPacked N).Fits (2 ^ 63) := by
  obtain ⟨a0, a1, ao⟩ := low_facts h1 (-s.f)
  obtain ⟨b0, b1, -⟩ := low_facts h1 s.g
  have p1 : (2 : Int) ^ N ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) h30
  have p2 : (2 : Int) ^ (N + 1) * 2 ^ N ≤ 2 ^ 61 := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have p3 : (0 : Int) < 2 ^ (N + 1) * 2 ^ N := by positivity
  refine ⟨?_, by simp only [State.Fits, State.halvedPacked]; omega⟩
  simp only [halvedInit, halvedRegs, State.halvedPacked, word_shr_one, word_add, Regs.mk.injEq,
    and_true]
  exact ⟨by congr 1; omega, by congr 2; ring⟩

/-- The end of a group, from the registers of the packed state after `N` steps of any rule. -/
theorem halvedFinish_holds (r : Rule) {N k : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (hk : N ≤ k)
    (hk' : k ≤ 64) (s : State) (ho : s.f % 2 = 1) {fh gh : Word}
    (hf : (2 : Int) ^ k ∣ fh.toNat - -s.f / 2 ^ N) (hg : (2 : Int) ^ k ∣ gh.toNat - s.g / 2 ^ N) :
    (halvedFinish N (halvedRegs (run r (s.halvedPacked N) N)).a
      (halvedRegs (run r (s.halvedPacked N) N)).g (inv40 (word (-s.f % 2 ^ N)))
      (word (s.g % 2 ^ N) * inv40 (word (-s.f % 2 ^ N))) fh gh).Holds N k (mat r s N)
      (run r s N) ∧ (run r (s.halvedPacked N) N).y = (run r s N).y := by
  obtain ⟨a0, a1, ao⟩ := low_facts h1 (-s.f)
  obtain ⟨b0, b1, -⟩ := low_facts h1 s.g
  have ea := Int.mul_ediv_add_emod (-s.f) (2 ^ N)
  have eb := Int.mul_ediv_add_emod s.g (2 ^ N)
  set a := -s.f % 2 ^ N
  set b := s.g % 2 ^ N
  set F := -s.f / 2 ^ N
  set G := s.g / 2 ^ N
  -- the run on the low bits alone
  set s0 : State := ⟨s.y, -a, b⟩ with hs0
  have o0 : s0.f % 2 = 1 := by simp only [hs0]; omega
  have es : s = ⟨s0.y, s0.f + -F * 2 ^ N, s0.g + G * 2 ^ N⟩ := by
    cases s; simp only [hs0, State.mk.injEq, true_and] at *; constructor <;> linarith
  have em : mat r s N = mat r s0 N := by
    rw [es]; simpa using (run_add_high r s0 o0 N 0 (-F) G).2
  have er := run_split r s0 o0 N (-F) G
  rw [← es] at er
  have ep : run r (s.halvedPacked N) N = _ := run_packed r s0 o0 N (2 ^ (N + 1))
  obtain ⟨w, hw, hw'⟩ := inv40_word (a := a) (by omega)
  have hw0 : (2 : Int) ^ 40 ∣ w * s0.f + 1 := by
    have := hw'.neg_right; convert this using 1; simp only [hs0]; ring
  obtain ⟨c1, c2⟩ := first_column_dvd r s0 o0 N 32 ((pow_dvd_pow 2 (by norm_num)).trans hw0)
  have hj := joint r s0 o0 (le_refl N) (-F) G (w := w) (γ := gh.toNat - b * w * fh.toNat)
    ((pow_dvd_pow 2 (by omega)).trans hw0) (by
      refine (pow_dvd_pow 2 hk).trans ?_
      convert hg.sub (hf.mul_left (b * w)) using 1; simp only [hs0]; ring)
  rw [← es] at hj
  obtain ⟨z1, z2⟩ := run_abs_le r s0 o0 (B := 2 ^ N - 1) (by rw [abs_le]; simp only [hs0]; omega)
    (by rw [abs_le]; simp only [hs0]; omega) N
  have z3 := run_odd r s0 o0 N
  obtain ⟨n1, n2⟩ := mat_rowsLe r s0 N
  refine ⟨?_, by rw [ep, er]⟩
  rw [ep, em, hw, ← word_of_toNat fh, ← word_of_toNat gh]
  generalize mat r s0 N = T at *
  generalize run r s0 N = t at *
  generalize (fh.toNat : Int) = x at *
  generalize (gh.toNat : Int) = y at *
  obtain ⟨H, hH⟩ : ∃ H : Int, H = 2 ^ (N - 1) := ⟨_, rfl⟩
  have pH : (2 : Int) ^ N = 2 * H := by rw [hH, ← pow_succ']; congr 1; omega
  have pH' : (2 : Int) ^ (N + 1) = 4 * H := by rw [pow_succ, pH]; ring
  have p1 : (2 : Int) ^ N ≤ 2 ^ 30 := pow_le_pow_right₀ (by norm_num) h30
  have u1 := abs_le.1 (le_refl |T.u|); have q1 := abs_le.1 (le_refl |T.q|)
  have v0 := abs_nonneg T.v; have r0 := abs_nonneg T.r
  have u0 := abs_nonneg T.u; have q0 := abs_nonneg T.q
  have H0 : 0 < H := by rw [hH]; positivity
  have v1 : |H * T.v| ≤ 2 ^ 59 := by rw [abs_mul, abs_of_pos H0]; nlinarith
  have r1 : |H * T.r| ≤ 2 ^ 59 := by rw [abs_mul, abs_of_pos H0]; nlinarith
  rw [abs_le] at z1 z2 v1 r1
  have ex : (-(t.f + 2 ^ (N + 1) * T.v) - 1) / 2 = (-t.f - 1) / 2 + 2 ^ N * -T.v := by
    rw [pH', pH, show 4 * H * T.v = 4 * (H * T.v) by ring, show 2 * H * -T.v = -2 * (H * T.v) by ring]
    omega
  have ev : sar (word ((-t.f - 1) / 2 + 2 ^ N * -T.v) + word (2 ^ (N - 1))) N = word (-T.v) := by
    have e : (2 : Int) ^ N * -T.v = -2 * (H * T.v) := by rw [pH]; ring
    rw [word_add, sar_word (by omega) (by omega), field_high (by omega) (by omega)]
  have er' : sar (word (t.g + 2 ^ (N + 1) * T.r) + word (2 ^ N)) (N + 1) = word T.r := by
    have e : (2 : Int) ^ (N + 1) * T.r = 4 * (H * T.r) := by rw [pH']; ring
    rw [word_add, sar_word (by omega) (by omega), field_high (by omega) (by omega)]
  have ef : 2 * word ((-t.f - 1) / 2 + 2 ^ N * -T.v) + 1 - word (-T.v) <<< (N + 1) = word (-t.f) := by
    rw [word_two, word_mul, word_add_one, word_shl, word_sub]; congr 1
    have : 2 * ((-t.f - 1) / 2) = -t.f - 1 := by omega
    linear_combination this
  have eg : word (t.g + 2 ^ (N + 1) * T.r) - word T.r <<< (N + 1) = word t.g := by
    rw [word_shl, word_sub]; congr 1; ring
  have eu : sx32 (word (-t.f) * word w <<< N - word (-T.v) * (word b * word w)) = word T.u := by
    simp only [word_shl, word_mul, word_sub]
    exact sx32_word (by convert c1 using 1; simp only [hs0]; ring) (by omega) (by omega)
  have eq : sx32 (word t.g * word w <<< N - word T.r * (word b * word w)) = word (-T.q) := by
    simp only [word_shl, word_mul, word_sub]
    exact sx32_word (by convert c2.neg_right using 1; simp only [hs0]; ring) (by omega) (by omega)
  simp only [halvedFinish, halvedRegs, ex, ev, er', ef, eg, eu, eq]
  simp only [word_mul, word_sub, word_add, word_and_low _ (show N ≤ 64 by omega)]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine congrArg word (emod_eq_of_dvd_sub ?_); convert hj.2.1 using 1; ring
  · refine congrArg word (emod_eq_of_dvd_sub ?_); convert hj.2.2.neg_right using 1; ring
  · apply dvd_word hk'
    convert (hf.mul_left T.u).add (hg.mul_left (-T.v)) using 1
    rw [er]; ring
  · apply dvd_word hk'
    convert (hf.mul_left (-T.q)).add (hg.mul_left T.r) using 1
    rw [er]; ring

/-- STATUS: Given odd `f`, the low `N` bits of `-f` and `g`, and their higher bits modulo `2^k`
(`N ≤ k ≤ 64`), a packed group of `1 ≤ N ≤ 30` half-delta steps on 64-bit words returns the counter,
the matrix that acts on `(-f, g)`, the low `N` bits of the next `-f` and `g`, and these numbers
modulo `2^k`. -/
theorem halvedGroup_holds {N k : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (hk : N ≤ k) (hk' : k ≤ 64)
    (s : State) (ho : s.f % 2 = 1) (hy : |s.y| + N ≤ 2 ^ 62) {fh gh : Word}
    (hf : (2 : Int) ^ k ∣ fh.toNat - -s.f / 2 ^ N) (hg : (2 : Int) ^ k ∣ gh.toNat - s.g / 2 ^ N) :
    (halvedGroup N (word (-s.f % 2 ^ N)) (word (s.g % 2 ^ N)) (word (-(s.y + 1))) fh gh).1 =
      word (-((run halfDelta s N).y + 1)) ∧
    (halvedGroup N (word (-s.f % 2 ^ N)) (word (s.g % 2 ^ N)) (word (-(s.y + 1))) fh gh).2.Holds
      N k (mat halfDelta s N) (run halfDelta s N) := by
  obtain ⟨e, hfit⟩ := halvedInit_eq h1 h30 s ho
  obtain ⟨a, b⟩ := halvedFinish_holds halfDelta h1 h30 hk hk' s ho hf hg
  simp only [halvedGroup, e, halved_run hfit N hy]
  exact ⟨by rw [← b]; rfl, a⟩

theorem GroupEnd.Holds.mat_eq {o : GroupEnd} {N k : Nat} {T : Mat} {t : State}
    (h : o.Holds N k T t) (hT : T.RowsLe (2 ^ 62)) : o.mat = T.conj := by
  obtain ⟨h1, h2⟩ := hT.conj
  have := abs_nonneg T.conj.u; have := abs_nonneg T.conj.v
  have := abs_nonneg T.conj.q; have := abs_nonneg T.conj.r
  have := abs_le.1 (le_refl |T.conj.u|); have := abs_le.1 (le_refl |T.conj.v|)
  have := abs_le.1 (le_refl |T.conj.q|); have := abs_le.1 (le_refl |T.conj.r|)
  rw [GroupEnd.mat, h.u, h.v, h.q, h.r, word_toInt (by omega) (by omega),
    word_toInt (by omega) (by omega), word_toInt (by omega) (by omega),
    word_toInt (by omega) (by omega)]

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

theorem PassInv.start {M x : Int} (N : Nat) (h0 : 0 ≤ x) (hx : x ≤ M) :
    PassInv M x N 0 (-M) x 0 1 ⟨2 ^ (2 * N), 0, 0, 2 ^ (2 * N)⟩ (word (-1)) (word (-M % 2 ^ N))
      (word (x % 2 ^ N)) where
  lag := by simpa [Divstep52.start] using Lag.start M x (2 * N) (.inr rfl)
  z := rfl
  f0 := rfl
  g0 := rfl
  size_f := by rw [abs_le]; omega
  size_g := by rw [abs_le]; omega

/-- The update of `f, g` in a pass gives the true numbers: any remainder is zero. -/
theorem PassInv.update {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {z f0 g0 : Word}
    (h : PassInv M x N i f g d e P z f0 g0) {f' g' lf lg : Int}
    (hf : 2 ^ (2 * N) * f' + lf = P.u * f + P.v * g) (hg : 2 ^ (2 * N) * g' + lg = P.q * f + P.r * g)
    (lf0 : 0 ≤ lf ∧ lf < 2 ^ (2 * N)) (lg0 : 0 ≤ lg ∧ lg < 2 ^ (2 * N)) :
    f' = -(run halfDelta (Divstep52.start M x) (2 * N * i)).f ∧
    g' = (run halfDelta (Divstep52.start M x) (2 * N * i)).g :=
  ⟨(eq_of_quotient h.lag.row_f hf lf0.1 lf0.2).1, (eq_of_quotient h.lag.row_g hg lg0.1 lg0.2).1⟩

/-- STATUS: One pass of the model with a lagged update (no code runs it): if the long numbers are updated by the waiting matrix
(assumed here as equations between integers) and `fh, gh` hold their bits from `N` on, then two
packed groups of `1 ≤ N ≤ 30` steps on words keep the invariant, with the product of their matrices waiting
next (odd `M`, `0 ≤ x ≤ M`, multiples `t` of `M` at most `2^(2N)`). -/
theorem PassInv.pass {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {z f0 g0 : Word}
    (h : PassInv M x N i f g d e P z f0 g0) (h1 : 1 ≤ N) (h30 : N ≤ 30) (hi : i < 2 ^ 32)
    (hM : M % 2 = 1) (h0 : 0 ≤ x) (hx : x ≤ M) {f' g' lf lg d' e' t t' : Int} {fh gh : Word}
    (hf : 2 ^ (2 * N) * f' + lf = P.u * f + P.v * g) (hg : 2 ^ (2 * N) * g' + lg = P.q * f + P.r * g)
    (lf0 : 0 ≤ lf ∧ lf < 2 ^ (2 * N)) (lg0 : 0 ≤ lg ∧ lg < 2 ^ (2 * N))
    (hd : 2 ^ (2 * N) * d' = P.u * d + P.v * e + t * M)
    (he : 2 ^ (2 * N) * e' = P.q * d + P.r * e + t' * M)
    (ht : |t| ≤ 2 ^ (2 * N)) (ht' : |t'| ≤ 2 ^ (2 * N))
    (hfh : (2 : Int) ^ 64 ∣ fh.toNat - f' / 2 ^ N) (hgh : (2 : Int) ^ 64 ∣ gh.toNat - g' / 2 ^ N) :
    let A := halvedGroup N f0 g0 z fh gh
    let B := halvedGroup N A.2.f0 A.2.g0 A.1 (A.2.f >>> N) (A.2.g >>> N)
    A.2.mat.RowsLe (2 ^ N) ∧ B.2.mat.RowsLe (2 ^ N) ∧
    PassInv M x N (i + 1) f' g' d' e' (B.2.mat.mul A.2.mat) B.1 B.2.f0 B.2.g0 := by
  obtain ⟨rfl, rfl⟩ := h.update hf hg lf0 lg0
  obtain ⟨lag, rfl, rfl, rfl, -, -⟩ := h
  have ho := run_odd halfDelta (Divstep52.start M x) hM (2 * N * i)
  have hy := run_y_abs_le halfDelta (Divstep52.start M x) (2 * N * i)
  have hb := run_abs_le halfDelta (Divstep52.start M x) hM (B := M)
    (by simp only [Divstep52.start]; rw [abs_le]; omega)
    (by simp only [Divstep52.start]; rw [abs_le]; omega) (2 * N * i)
  have hz : x = 0 → (run halfDelta (Divstep52.start M x) (2 * N * i)).g = 0 := fun h =>
    (run_of_g_zero halfDelta (Divstep52.start M x) (Nat.zero_le _) h).1
  have es : run halfDelta (Divstep52.start M x) (2 * N * (i + 1)) =
      run halfDelta (run halfDelta (Divstep52.start M x) (2 * N * i)) (N + N) := by
    rw [show 2 * N * (i + 1) = 2 * N * i + (N + N) by ring, run_add, halfDelta_drop]
  have hy' : |(run halfDelta (Divstep52.start M x) (2 * N * i)).y| ≤ 2 ^ 40 := by
    have : 2 * N * i ≤ 2 * 30 * 2 ^ 32 := by gcongr
    simp only [Divstep52.start, abs_zero, zero_add] at hy ⊢; omega
  generalize run halfDelta (Divstep52.start M x) (2 * N * i) = s at *
  have p : (2 : Int) ^ N ≤ 2 ^ 62 := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨a1, a2⟩ := halvedGroup_holds h1 h30 (by omega) (le_refl 64) s ho (by omega) hfh hgh
  intro A B
  have hy2 := run_y_abs_le halfDelta s N
  obtain ⟨b1, b2⟩ := halvedGroup_holds h1 h30 (le_refl N) (by omega) (run halfDelta s N)
    (run_odd _ _ ho N) (by omega) (fh := A.2.f >>> N) (gh := A.2.g >>> N)
    (shr_dvd ((pow_dvd_pow 2 (by omega)).trans a2.f)) (shr_dvd ((pow_dvd_pow 2 (by omega)).trans a2.g))
  rw [← a1, ← a2.f0, ← a2.g0] at b1 b2
  have ma : A.2.mat = _ := a2.mat_eq ((mat_rowsLe _ _ _).mono p)
  have mb : B.2.mat = _ := b2.mat_eq ((mat_rowsLe _ _ _).mono p)
  have er : run halfDelta (run halfDelta s N) N = run halfDelta s (N + N) := by
    rw [run_add, halfDelta_drop]
  have em : B.2.mat.mul A.2.mat = (mat halfDelta s (N + N)).conj := by
    rw [ma, mb, mat_add, Mat.conj_mul, halfDelta_drop]
  rw [er] at b1 b2
  obtain ⟨m1, m2⟩ := mat_spec halfDelta s ho (N + N)
  refine ⟨ma ▸ (mat_rowsLe _ _ _).conj, mb ▸ (mat_rowsLe _ _ _).conj, ?_, es ▸ b1, es ▸ b2.f0,
    es ▸ b2.g0, by simpa using hb.1, hb.2⟩
  rw [es, em, show 1 + ((i + 1 : Nat) : Int) * M = 1 + i * M + M by push_cast; ring]
  refine lag.pass hM (by omega) ht ht' hd he ?_ ?_ ?_ ?_
  · simp only [Mat.conj, two_mul]; linear_combination -m1
  · simp only [Mat.conj, two_mul]; linear_combination m2
  · rw [two_mul]; exact (mat_rowsLe _ _ _).conj
  · intro h; rw [mat_of_g_zero _ _ (hz h)]; rfl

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

theorem Portable.passes_inv {M w x : Int} {N : Nat} (h1 : 1 ≤ N) (h30 : N ≤ 30) (hM : M % 2 = 1)
    (hw : (2 : Int) ^ (2 * N) ∣ w * M + 1) (h0 : 0 ≤ x) (hx : x ≤ M) (i : Nat) (hi : i ≤ 2 ^ 32) :
    let s := Nat.repeat (Portable.pass M w N) i (Portable.start M x N)
    PassInv M x N i s.f s.g s.d s.e s.P s.z s.f0 s.g0 := by
  induction i with
  | zero => exact PassInv.start N h0 hx
  | succ i ih =>
    have hp : (0 : Int) < 2 ^ (2 * N) := by positivity
    have ht : ∀ a : Int, |a % 2 ^ (2 * N)| ≤ 2 ^ (2 * N) := fun a => by
      rw [abs_of_nonneg (Int.emod_nonneg _ hp.ne')]; exact (Int.emod_lt_of_pos _ hp).le
    exact ((ih (by omega)).pass h1 h30 (by omega) hM h0 hx (Int.mul_ediv_add_emod _ _)
      (Int.mul_ediv_add_emod _ _) ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
      ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩ (montDiv_exact hw _) (montDiv_exact hw _)
      (ht _) (ht _) (word_dvd _) (word_dvd _)).2.2

/-- STATUS: The model with a lagged update (no code runs it; steps on words, long numbers as integers) of `0 ≤ x ≤ M` modulo
an odd `M = 2^n - δ` with `0 < 65 δ < 2^n`, by at most 30 passes of two groups of `2 ≤ N ≤ 30` steps
and with `w = -1/M` modulo `2^(2N)`: the result is in `[0, M)`, it is 0 for `x = 0`, and its product with
`x` is 1 modulo `M` if the number of steps suffices for `f = ±1`. -/
theorem portableInverse_spec {n N passes : Nat} {δ w x : Int} (h2 : 2 ≤ N) (h30 : N ≤ 30)
    (hp : passes ≤ 30) (hδ : 0 < δ) (hδ' : 65 * δ < 2 ^ n) (hM : (2 ^ n - δ) % 2 = 1)
    (hw : (2 : Int) ^ (2 * N) ∣ w * (2 ^ n - δ) + 1) (h0 : 0 ≤ x) (hx : x ≤ 2 ^ n - δ) :
    0 ≤ portableInverse n δ w N passes x ∧ portableInverse n δ w N passes x < 2 ^ n - δ ∧
    (x = 0 → portableInverse n δ w N passes x = 0) ∧
    ((run halfDelta (start (2 ^ n - δ) x) (2 * N * passes)).f = 1 ∨
      (run halfDelta (start (2 ^ n - δ) x) (2 * N * passes)).f = -1 →
      (2 ^ n - δ) ∣ portableInverse n δ w N passes x * x - 1) := by
  have hp' : (0 : Int) < 2 ^ (2 * N) := by positivity
  have hM0 : (0 : Int) < 2 ^ n - δ := by omega
  obtain ⟨a1, a2, a3⟩ := (Portable.passes_inv (by omega) h30 hM hw h0 hx passes (by omega)).tail
    h2 h30 hM hM0.le (by
      rw [abs_of_nonneg (Int.emod_nonneg _ hp'.ne')]; exact (Int.emod_lt_of_pos _ hp').le)
    (montDiv_exact hw _)
  have hq : (passes : Int) ≤ 30 := by exact_mod_cast hp
  unfold portableInverse
  simp only []
  rw [foldFinish_spec hδ (by omega) (a3.trans (by nlinarith)) (by norm_num)]
  refine ⟨Int.emod_nonneg _ hM0.ne', Int.emod_lt_of_pos _ hM0,
    fun h => Int.emod_eq_zero_of_dvd (a2 h), fun h => ?_⟩
  convert (a1 h).add (Int.dvd_emod_sub_self.mul_right x) using 1
  ring

end VG.Proof.Divstep52

/-! ## From crypto-notes' `PackedMoreDefs.lean` -/

/-!
# Further word programs for divsteps (definitions)

The first step of an inner batch with its index word apart, three more layouts of the half-delta counter, and
the clamp that keeps a counter within a byte.  Lean's core library only.
-/

namespace VG.Proof.Divstep52

/-- The ten-instruction step when the index word `i` and the halved word `h` come separately, as in
the first step of a group: the step reads the register of `g` only through its low byte and through
its half. -/
def tenStepSplit (a i h c : Word) : Regs Word :=
  let t := bzhi a i
  let n := sar c 63
  let swap := carryCmp n t
  ⟨cmov swap h a, h - (t ^^^ n), cmov swap (-c) (c + 1)⟩

/-- Counter `2^63 + 2 y + ρ` with a stray bit `ρ`; the exchange by `bzhi` on the counter. -/
def doubledSignStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let h := sar w.g 1
  let swap := (bzhi w.c w.g).msb
  ⟨cmov swap h w.a, h + (t ^^^ n) + 1, cmov swap (1 - w.c) (w.c + 2)⟩

/-- The same counter, updated by an exclusive or: nine instructions, and the error never grows. -/
def doubledMaskStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let s := bzhi n w.g
  let h := sar w.g 1
  ⟨cmov s.msb h w.a, h + (t ^^^ n) + 1, (w.c ^^^ s) + 2⟩

/-- The registers of `doubledSignStep` and `doubledMaskStep`. -/
def DoubledRep (w : Regs Word) (s : State) : Prop :=
  ScaledRep w s ∧ (w.c = word (2 ^ 63 + 2 * s.y) ∨ w.c = word (2 ^ 63 + 2 * s.y + 1))

/-- Counter `4 y + 2`; the exchange where `bzhi` on the counter is positive as a signed word. -/
def fourfoldStep (w : Regs Word) : Regs Word :=
  let n := sar w.c 63
  let t := bzhi w.a w.g
  let h := sar w.g 1
  let swap := BitVec.slt 0 (bzhi w.c w.g)
  ⟨cmov swap h w.a, h - (t ^^^ n), cmov swap (4 - w.c) (w.c + 4)⟩

/-- The registers of `fourfoldStep`. -/
def FourfoldRep (w : Regs Word) (s : State) : Prop := ScaledRep w s ∧ w.c = word (4 * s.y + 2)

/-- The clamp: of the size of the counter (`y` for `y ≥ 0`, `-y - 1` for `y < 0`)
plus the rest kept aside, at most `L` goes back into the
counter, with its sign, and the remainder is kept aside. -/
def clamp (L : Word) (c rest : Word) : Word × Word :=
  let n := sar c 63
  let a := (c ^^^ n) + rest
  let m := cmov (a.slt L) a L
  (m ^^^ n, a - m)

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

/-- The low half of a word, as a 32-bit instruction leaves it. -/
def lo32 (x : Word) : Word := x &&& 0xffffffff

/-- One Newton step for `-1/x` in 32-bit registers. -/
def asmNewton (x i : Word) : Word := lo32 (i * lo32 (lo32 (i * x) + 2))

/-- From `a0 = 64 f0` and `h0 = 64 g0`: the pair `(nb, na) = (g0 i, 2^22 i)` for `i = -1/f0`, modulo
`2^32`. -/
def asmInverse (a0 h0 : Word) : Word × Word :=
  let x := lo32 a0 >>> 6
  let i := lo32 (lo32 (lo32 (3 * x) ^^^ 0xfffffffd) + 1)
  let i := asmNewton x (asmNewton x (asmNewton x i))
  (lo32 ((lo32 h0 >>> 6) * i), lo32 (i <<< 22))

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

/-- `N ≥ 1` steps; the first adds the mark to `h` instead of shifting. -/
def asmSteps (N : Nat) (c : Chain) : Regs Word :=
  Nat.repeat tenStep (N - 1) (tenStepSplit c.a c.g (c.h + word (2 ^ 61)) c.y)

/-- What the hand-over leaves: the next registers and four kept words, `sa = 64 f1 + 2^33 V`,
`sh = 64 g1 + 2^33 R` (half of the word of `g`), `sv = V` and `sr = R`. -/
structure Joint where
  next : Chain
  sa : Word
  sh : Word
  sv : Word
  sr : Word
  deriving Repr, DecidableEq

/-- The hand-over of two inner batches; `w = 16 (g / 2^26 + nb (f / 2^26))` modulo `2^32`, `nb = -g0/f0`. -/
def asmJoint (p : Regs Word) (w : Word) : Joint :=
  let r := sar (p.g + word (2 ^ 33)) 34
  let v := sar (p.a + word (2 ^ 32)) 33
  let h := sar p.g 1
  ⟨⟨lo32 (p.a + w * v), p.g + 2 * (w * r), lo32 (h + w * r), p.c⟩, p.a, h, v, r⟩

/-- An entry of the first column from the kept word, the entry of the second column and the inverse. -/
def asmColumn (sa sv na nb : Word) : Word := sx32 (lo32 (sv * nb) - lo32 (sa * na))

/-- The bits from 26 on of the new number, from a row of the matrix and the old high parts. -/
def asmHigh (u sa v fh gh : Word) : Word := (u * fh + sa + v * gh) >>> 32

/-- A whole inner batch: steps, hand-over, and the first column `(U, Q)`. -/
def asmGroup (N : Nat) (c : Chain) (w : Word) : Joint × Word × Word :=
  let i := asmInverse c.a c.h
  let j := asmJoint (asmSteps N c) w
  (j, asmColumn j.sa j.sv i.2 i.1, asmColumn j.sh j.sr i.2 i.1)

/-- The result of two groups: the next registers and the four entries of the product matrix. -/
structure AsmPass where
  next : Chain
  u : Word
  v : Word
  q : Word
  r : Word
  deriving Repr, DecidableEq

/-- A pass of two groups; `fh = 16 (f / 2^26)` and `gh = 16 (g / 2^26) - 2^33`. -/
def asmPass (N : Nat) (c : Chain) (fh gh : Word) : AsmPass :=
  let w0 := fh * (asmInverse c.a c.h).1 + gh
  let A := asmGroup N c w0
  let fb := asmHigh A.2.1 A.1.sa A.1.sv fh gh
  let gb := asmHigh A.2.2 A.1.sh A.1.sr fh gh
  let w1 := (fb * (asmInverse A.1.next.a A.1.next.h).1 + gb) <<< 4
  let B := asmGroup N A.1.next w1
  ⟨B.1.next, B.2.1 * A.2.1 + B.1.sv * A.2.2, B.2.1 * A.1.sv + B.1.sv * A.1.sr,
    B.2.2 * A.2.1 + B.1.sr * A.2.2, B.2.2 * A.1.sv + B.1.sr * A.1.sr⟩

/-- A matrix times a number. -/
def Mat.scale (k : Int) (T : Mat) : Mat := ⟨k * T.u, k * T.v, k * T.q, k * T.r⟩

end VG.Proof.Divstep52

/-! ## From crypto-notes' `PackedPublic.lean` -/

/-!
# Steps with a public sign; one negation for two steps; layouts of the counter
-/

namespace VG.Proof.Divstep52

variable {γ : Type} {C : Counter γ} {Y : Int}

/-- A step whose negation register `n` needs to be right only if the step can be an exchange. -/
theorem publicStepWith_eq (hC : C.Works Y) (add inc : Bool) {s : State} (hs : s.Fits (2 ^ 56))
    (hy : |s.y| ≤ Y) {n : γ} (hn : 0 ≤ s.y → n = C.enc (-s.y)) :
    publicStepWith C add inc n (publicRegs C s) = publicRegs C (step (publicKind add inc) s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨hh, odd, even⟩ := scaled_facts (G := word (128 * s.g)) (.inl rfl) h3 h4
  rw [abs_le] at hy
  obtain ⟨-, ci, ct⟩ := hC s.y hy.1 hy.2
  simp only [publicStepWith, publicRegs, hh, ct, ci, step, publicKind]
  rcases Int.emod_two_eq_zero_or_one s.g with hg | hg <;> by_cases hy' : 0 ≤ s.y <;>
  (first | rw [(even hg).1 _ (by omega)] | rw [(odd hg).1]) <;>
  cases add <;> cases inc <;>
  simp [hg, hy', cmov, word_add, word_sub, sign, bit, hn] <;> (apply word_congr; omega)

/-- STATUS: For every layout of the counter that works up to `Y`, odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`
and `|y| ≤ Y`, one repetition of the step with public sign and
increment performs the divstep of that kind. -/
theorem publicStep_eq (hC : C.Works Y) (add inc : Bool) {s : State} (hs : s.Fits (2 ^ 56))
    (hy : |s.y| ≤ Y) :
    publicStep C add inc (publicRegs C s) = publicRegs C (step (publicKind add inc) s) :=
  publicStepWith_eq hC add inc hs hy fun _ => (hC s.y (abs_le.1 hy).1 (abs_le.1 hy).2).1

/-- The negation made before a step without increment also serves the next step. -/
theorem neg_serves_next (add : Bool) (s : State) :
    0 ≤ (step (publicKind add false) s).y → -s.y = -(step (publicKind add false) s).y := by
  unfold step publicKind; split_ifs <;> simp [bit]; omega

/-- STATUS: Three steps with two negations of the counter equal three steps of the rule of period
three, for every layout of the counter that works up to `Y`, odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`
and `|y| + 2 ≤ Y`. -/
theorem threeSteps_eq (hC : C.Works Y) {s : State} (hs : s.Fits (2 ^ 56)) (hy : |s.y| + 2 ≤ Y) :
    threeSteps C (publicRegs C s) = publicRegs C (run periodThree s 3) := by
  have y1 := step_y_abs_le (publicKind false false) s
  have y2 := step_y_abs_le (publicKind false true) (step (publicKind false false) s)
  have f1 := hs.step (by norm_num) (publicKind false false)
  have f2 := f1.step (by norm_num) (publicKind false true)
  have hy0 : |s.y| ≤ Y := by omega
  have hn : C.neg (publicRegs C s).c = C.enc (-s.y) := (hC s.y (abs_le.1 hy0).1 (abs_le.1 hy0).2).1
  simp only [threeSteps]
  rw [hn, publicStepWith_eq hC _ _ hs hy0 fun _ => rfl,
    publicStepWith_eq hC _ _ f1 (by omega) fun h => by rw [neg_serves_next _ _ h]]
  exact publicStep_eq hC _ _ f2 (by omega)

theorem periodThree_drop (m : Nat) : periodThree.drop (3 * m) = periodThree := by
  funext k; simp [Rule.drop, periodThree]

theorem run_periodThree_succ (s : State) (m : Nat) :
    run periodThree s (3 * (m + 1)) = run periodThree (run periodThree s (3 * m)) 3 := by
  rw [Nat.mul_succ, run_add, periodThree_drop]

/-- One step in three has no increment: the counter grows by at most 2 in three steps. -/
theorem periodThree_y_abs_le (s : State) (m : Nat) :
    |(run periodThree s (3 * m)).y| ≤ |s.y| + 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [run_periodThree_succ]
    generalize run periodThree s (3 * m) = t at ih
    have y1 : |(step (publicKind false false) t).y| ≤ |t.y| := by
      unfold step publicKind; split_ifs <;> simp [bit]
    have y2 := step_y_abs_le (publicKind false true) (step (publicKind false false) t)
    have y3 := step_y_abs_le (publicKind true true)
      (step (publicKind false true) (step (publicKind false false) t))
    show |(step (publicKind true true) (step (publicKind false true)
      (step (publicKind false false) t))).y| ≤ _
    push_cast; omega

/-- STATUS: `m` blocks of three steps with two negations each perform `3 m` steps of the rule of
period three, for every layout that works up to `Y`, odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`
and `|y| + 2 m ≤ Y`. -/
theorem threeSteps_run (hC : C.Works Y) {s : State} (hs : s.Fits (2 ^ 56)) (m : Nat)
    (hy : |s.y| + 2 * m ≤ Y) :
    Nat.repeat (threeSteps C) m (publicRegs C s) = publicRegs C (run periodThree s (3 * m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    push_cast at hy
    have := periodThree_y_abs_le s m
    rw [Nat.repeat, ih (by omega), run_periodThree_succ]
    exact threeSteps_eq hC (hs.run (by norm_num) _ _) (by omega)

/-! ### The layouts -/

/-- The sign flag of `bzhi` by the low byte of `128 g`. -/
theorem msb_bzhi {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (x : BitVec w) (g : Int) :
    (bzhi x (word (128 * g))).msb = (decide (g % 2 = 1) && x.msb) := by
  rcases Int.emod_two_eq_zero_or_one g with hg | hg
  · rw [bzhi_zero h0 x (by omega)]; simp [hg]
  · rw [bzhi_high hw x (by omega)]; simp [hg]

theorem ofInt32_toNat (a : Int) : ((BitVec.ofInt 32 a).toNat : Int) = a % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt]; omega

theorem ofInt32_congr {a b : Int} (h : (a - b) % 2 ^ 32 = 0) :
    BitVec.ofInt 32 a = BitVec.ofInt 32 b := by
  apply BitVec.eq_of_toNat_eq
  have := ofInt32_toNat a; have := ofInt32_toNat b; omega

theorem msb_ofInt32 (a : Int) : (BitVec.ofInt 32 a).msb = decide (2 ^ 31 ≤ a % 2 ^ 32) := by
  have := ofInt32_toNat a
  rw [BitVec.msb_eq_decide]; congr 1; apply propext; omega

theorem flag_eq {g y : Int} {P : Prop} [Decidable P] (h : P ↔ 0 ≤ y) :
    (decide (g % 2 = 1) && decide P) = decide (g % 2 = 1 ∧ 0 ≤ y) := by simp [h]

/-- STATUS: The counter `2^63 + y` in 64 bits works for `|y| < 2^63`. -/
theorem biased64_works : biased64.Works (2 ^ 63 - 1) := by
  intro y h1 h2
  simp only [biased64, word_neg, word_add_one]
  refine ⟨word_congr (by omega), word_congr (by omega), fun g => ?_⟩
  rw [msb_bzhi (by norm_num) le_rfl, msb_word]; exact flag_eq (by omega)

/-- STATUS: The counter `2^31 + 2 y` in 32 bits works for `|y| < 2^30`. -/
theorem biased32_works : biased32.Works (2 ^ 30 - 1) := by
  intro y h1 h2
  simp only [biased32]
  refine ⟨?_, ?_, fun g => ?_⟩
  · rw [← BitVec.ofInt_neg]; exact ofInt32_congr (by omega)
  · rw [show (2 : BitVec 32) = BitVec.ofInt 32 2 from rfl, ← BitVec.ofInt_add]
    exact ofInt32_congr (by omega)
  · rw [msb_bzhi (by norm_num) (by norm_num), msb_ofInt32]; exact flag_eq (by omega)

theorem toInt_byte (a : Int) : ((word a).setWidth 8).toInt = (a + 128) % 256 - 128 := by
  have := word_toNat a
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]; split_ifs <;> omega

/-- STATUS: The counter read as a signed byte, tested by the overflow flag, works for `|y| ≤ 127`. -/
theorem byteCounter_works : byteCounter.Works 127 := by
  intro y h1 h2
  simp only [byteCounter, word_neg, word_add_one, true_and]
  intro g
  rw [overflowCmp8, BitVec.ssubOverflow, toInt_byte, toInt_byte, ← Bool.decide_or]
  congr 1; apply propext; omega

theorem toNat_rotateRight_half {k : Nat} (hk : 0 < k) (x : BitVec (k + k)) :
    (x.rotateRight k).toNat = x.toNat / 2 ^ k + 2 ^ k * (x.toNat % 2 ^ k) := by
  have hx : x.toNat / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact x.isLt)
  rw [BitVec.toNat_rotateRight, Nat.mod_eq_of_lt (by omega : k < k + k), Nat.add_sub_cancel,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_add, Nat.mul_mod_mul_right, Nat.or_comm,
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

/-- A rotation by half the width exchanges the halves. -/
theorem rotateRight_halves {k : Nat} (hk : 0 < k) {lo hi : Int} (l0 : 0 ≤ lo) (l1 : lo < 2 ^ k)
    (h0 : 0 ≤ hi) (h1 : hi < 2 ^ k) :
    (BitVec.ofInt (k + k) (lo + 2 ^ k * hi)).rotateRight k = BitVec.ofInt (k + k) (hi + 2 ^ k * lo) := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le l0
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have ha : a < 2 ^ k := by exact_mod_cast l1
  have hb : b < 2 ^ k := by exact_mod_cast h1
  have lt : ∀ {a b : Nat}, a < 2 ^ k → b < 2 ^ k → a + 2 ^ k * b < 2 ^ (k + k) := by
    intro a b ha hb; rw [pow_add]; nlinarith
  apply BitVec.eq_of_toNat_eq
  rw [toNat_rotateRight_half hk]
  norm_cast
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt ha hb),
    Nat.mod_eq_of_lt (lt hb ha)]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt ha,
    Nat.mod_eq_of_lt ha, Nat.zero_add]

/-- STATUS: The counter and its negative in the halves of a 64-bit word: a rotation by 32 negates, adding
`1 - 2^32` increments, bit 31 is the sign; for `|y| < 2^31`. -/
theorem paired64_works : paired64.Works (2 ^ 31 - 1) := by
  intro y h1 h2
  simp only [paired64, word_add]
  refine ⟨?_, word_congr (by omega), fun g => ?_⟩
  · have := rotateRight_halves (k := 32) (by norm_num) (lo := 2 ^ 31 + y) (hi := 2 ^ 31 - y)
      (by omega) (by omega) (by omega) (by omega)
    refine this.trans (word_congr ?_); omega
  · have e := word_toNat (2 ^ 31 + y + 2 ^ 32 * (2 ^ 31 - y))
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    have : (((word (2 ^ 31 + y + 2 ^ 32 * (2 ^ 31 - y))).toNat % 2 ^ 32 : Nat) : Int) = 2 ^ 31 + y := by
      rw [Int.natCast_emod, e]; omega
    rw [msb_bzhi (by norm_num) (by norm_num), BitVec.msb_eq_decide, BitVec.toNat_setWidth]
    exact flag_eq (by omega)

/-- STATUS: The same in the halves of a 32-bit word, for `|y| < 2^15`. -/
theorem paired32_works : paired32.Works (2 ^ 15 - 1) := by
  intro y h1 h2
  simp only [paired32]
  refine ⟨?_, ?_, fun g => ?_⟩
  · have := rotateRight_halves (k := 16) (by norm_num) (lo := 2 ^ 15 - y) (hi := 2 ^ 15 + y)
      (by omega) (by omega) (by omega) (by omega)
    rw [add_comm (2 ^ 15 - y)] at this
    refine this.trans (ofInt32_congr ?_); omega
  · rw [← BitVec.ofInt_add]; exact ofInt32_congr (by omega)
  · rw [msb_bzhi (by norm_num) (by norm_num), msb_ofInt32,
      Int.emod_eq_of_lt (b := 2 ^ 32) (by omega) (by omega)]
    exact flag_eq (by omega)

/-- STATUS: The same for code that counts `2 y`, for `|y| < 2^14`. -/
theorem paired32Doubled_works : paired32Doubled.Works (2 ^ 14 - 1) := by
  intro y h1 h2
  simp only [paired32Doubled]
  refine ⟨?_, ?_, fun g => ?_⟩
  · have := rotateRight_halves (k := 16) (by norm_num) (lo := 2 ^ 15 - 2 * y) (hi := 2 ^ 15 + 2 * y)
      (by omega) (by omega) (by omega) (by omega)
    rw [add_comm (2 ^ 15 - 2 * y)] at this
    refine this.trans (ofInt32_congr ?_); omega
  · rw [← BitVec.ofInt_add]; exact ofInt32_congr (by omega)
  · rw [msb_bzhi (by norm_num) (by norm_num), msb_ofInt32,
      Int.emod_eq_of_lt (b := 2 ^ 32) (by omega) (by omega)]
    exact flag_eq (by omega)

/-- STATUS: Three steps with the byte counter kept as `y - 1`, both negations being complements, equal
three steps of the rule of period three while `|y| ≤ 125`
(odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`). -/
theorem threeStepsByte_eq {s : State} (hs : s.Fits (2 ^ 56)) (hy : |s.y| ≤ 125) :
    threeStepsByte (byteRegs s) = byteRegs (run periodThree s 3) := by
  have hC := byteCounter_works
  have y1 := step_y_abs_le (publicKind false false) s
  have y2 := step_y_abs_le (publicKind false true) (step (publicKind false false) s)
  have f1 := hs.step (by norm_num) (publicKind false false)
  have f2 := f1.step (by norm_num) (publicKind false true)
  have e0 : (⟨(byteRegs s).a, (byteRegs s).g, (byteRegs s).c + 1⟩ : Regs Word) =
      publicRegs byteCounter s := by
    simp only [byteRegs, publicRegs, byteCounter, word_add_one, sub_add_cancel]
  have hn : ~~~(byteRegs s).c = byteCounter.enc (-s.y) := by
    simp only [byteRegs, byteCounter, word_not]; congr 1; ring
  simp only [threeStepsByte]
  rw [e0, hn, publicStepWith_eq hC _ _ hs (by omega) fun _ => rfl,
    publicStepWith_eq hC _ _ f1 (by omega) fun h => by rw [neg_serves_next _ _ h]]
  show _ = byteRegs (step (publicKind true true) (step (publicKind false true)
    (step (publicKind false false) s)))
  generalize step (publicKind false true) (step (publicKind false false) s) = t at f2 y2
  have hy2 : |t.y| ≤ 127 := by omega
  have e := publicStep_eq hC true true f2 hy2
  have ea := congrArg Regs.a e
  have eg := congrArg Regs.g e
  obtain ⟨-, -, ct⟩ := hC t.y (abs_le.1 hy2).1 (abs_le.1 hy2).2
  simp only [publicStep, publicStepWith, publicRegs, byteRegs, Regs.mk.injEq] at ea eg ⊢
  refine ⟨ea, eg, ?_⟩
  rw [ct]
  simp only [byteCounter, word_not, step, publicKind]
  rcases Int.emod_two_eq_zero_or_one t.g with hg | hg <;> by_cases hy' : 0 ≤ t.y <;>
    simp [hg, hy', cmov, bit]

/-- STATUS: `m` such blocks perform `3 m` steps of the rule of period three if `|y| + 2 m ≤ 127`
(same ranges of `f` and `g`). -/
theorem threeStepsByte_run {s : State} (hs : s.Fits (2 ^ 56)) (m : Nat) (hy : |s.y| + 2 * m ≤ 127) :
    Nat.repeat threeStepsByte m (byteRegs s) = byteRegs (run periodThree s (3 * m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    push_cast at hy
    have := periodThree_y_abs_le s m
    rw [Nat.repeat, ih (by omega), run_periodThree_succ]
    exact threeStepsByte_eq (hs.run (by norm_num) _ _) (by omega)

end VG.Proof.Divstep52

/-! ## From crypto-notes' `PackedMore.lean` -/

/-!
# Further word programs for divsteps
-/

namespace VG.Proof.Divstep52

local macro "word_eq" : tactic => `(tactic| first | exact True.intro | rfl | (apply word_congr; omega))
local macro "rep_eq" : tactic => `(tactic| first | word_eq | (left; word_eq) | (right; word_eq))

theorem bzhi_congr {w : Nat} (x : BitVec w) {i j : Int} (h : i % 256 = j % 256) :
    bzhi x (word i) = bzhi x (word j) := by
  have := index_word i; have := index_word j
  have e : (word i).toNat % 256 = (word j).toNat % 256 := by omega
  unfold bzhi; rw [e]

/-- STATUS: The first step of a group may take its index word and the halved word separately: any index
word whose low byte is that of `128 g` or `128 g + 1` will do
(odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`, `|y| < 2^62`). -/
theorem tenSplit_step {s : State} {i : Int} (hi : i % 256 = 128 * s.g % 256 ∨ i % 256 = 128 * s.g % 256 + 1)
    (hs : s.Fits (2 ^ 56)) (hy : |s.y| < 2 ^ 62) :
    TenRep (tenStepSplit (word (64 * s.f)) (word i) (word (64 * s.g)) (word s.y)) (step halfKind s) := by
  obtain ⟨-, -, -, h3, h4⟩ := id hs
  rcases hi with hi | hi
  · have := ten_step (w := ⟨word (64 * s.f), word (128 * s.g), word s.y⟩) ⟨⟨rfl, .inl rfl⟩, rfl⟩ hs hy
    simp only [tenStep, (scaled_facts (.inl rfl) h3 h4).1] at this
    simpa only [tenStepSplit, bzhi_congr _ hi] using this
  · have := ten_step (w := ⟨word (64 * s.f), word (128 * s.g + 1), word s.y⟩) ⟨⟨rfl, .inr rfl⟩, rfl⟩ hs hy
    simp only [tenStep, (scaled_facts (.inr rfl) h3 h4).1] at this
    simpa only [tenStepSplit, bzhi_congr _ (show i % 256 = (128 * s.g + 1) % 256 by omega)] using this

theorem doubledSign_step {w : Regs Word} {s : State} (h : DoubledRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 61) : DoubledRep (doubledSignStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : Int, 0 ≤ c ∧ c ≤ 1 ∧ w.c = word (2 ^ 63 + 2 * s.y + c) := by
    rcases hc with h | h
    exacts [⟨0, le_rfl, by norm_num, by simpa using h⟩, ⟨1, by norm_num, le_rfl, h⟩]
  have k1 : (1 : Word) - word (2 ^ 63 + 2 * s.y + c) = word (1 - (2 ^ 63 + 2 * s.y + c)) := word_sub 1 _
  have k2 : ∀ a, word a + 2 = word (a + 2) := fun a => word_add a 2
  have mp : 0 ≤ s.y → (word (2 ^ 63 + 2 * s.y + c)).msb = true := by
    intro h; rw [msb_word]; simp; omega
  have mn : s.y < 0 → (word (2 ^ 63 + 2 * s.y + c)).msb = false := by
    intro h; rw [msb_word]; simp; omega
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, doubledSignStep, DoubledRep, ScaledRep, ha, hc, hh, k1, k2] <;>
  (first
    | rw [(even hg).1 (64 * s.f) (by omega), msb_small ((even hg).2.2 _)]
    | (rw [(odd hg).1, (odd hg).1]; first | rw [mp hy'] | rw [mn hy'])) <;>
  (first | rw [sar_63_high (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)]) <;>
  simp only [xor_word_zero, xor_word_ones, word_add, word_add_one, cmov_true, cmov_false] <;>
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  all_goals refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq

theorem doubledMask_step {w : Regs Word} {s : State} (h : DoubledRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 61) : DoubledRep (doubledMaskStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : Int, 0 ≤ c ∧ c ≤ 1 ∧ w.c = word (2 ^ 63 + 2 * s.y + c) := by
    rcases hc with h | h
    exacts [⟨0, le_rfl, by norm_num, by simpa using h⟩, ⟨1, by norm_num, le_rfl, h⟩]
  have k2 : ∀ a, word a + 2 = word (a + 2) := fun a => word_add a 2
  have m1 : (word (-1)).msb = true := rfl
  have m0 : (word 0).msb = false := rfl
  have m1' : (word 1).msb = false := rfl
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, doubledMaskStep, DoubledRep, ScaledRep, ha, hc, hh] <;>
  (first | rw [sar_63_high (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)])
  · rw [(even hg).1 (64 * s.f) (by omega)]
    rcases (even hg).2.2 (-1) with e | e <;>
    simp only [e, m0, m1', k2, xor_word_zero, xor_word_ones, word_xor_one, word_add, word_add_one,
      cmov_false] <;>
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    all_goals refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq
  all_goals
    first
      | rw [(even hg).1 (64 * s.f) (by omega), (even hg).1 0 (by omega)]
      | rw [(odd hg).1, (odd hg).1]
    simp only [m0, m1, k2, xor_word_zero, xor_word_ones, word_add, word_add_one, cmov_false, cmov_true]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    all_goals refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq

/-- STATUS: The two steps on the counter `2^63 + 2 y + ρ` (ten and nine instructions), in any order
chosen by `pick`, perform half-delta divsteps
(odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`, `|y| + n ≤ 2^61`). -/
theorem doubled_run (pick : Nat → Bool) {w : Regs Word} {s : State} (h : DoubledRep w s)
    (hs : s.Fits (2 ^ 56)) (n : Nat) (hy : |s.y| + n ≤ 2 ^ 61) :
    DoubledRep (Nat.rec w (fun i w => if pick i then doubledSignStep w else doubledMaskStep w) n)
      (run halfDelta s n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    push_cast at hy
    have := run_y_abs_le halfDelta s n
    have hf := hs.run (by norm_num) halfDelta n
    show DoubledRep (if pick n then _ else _) _
    split_ifs
    · exact doubledSign_step (ih (by omega)) hf (by omega)
    · exact doubledMask_step (ih (by omega)) hf (by omega)

theorem slt_word {a b : Int} (a1 : -2 ^ 63 ≤ a) (a2 : a < 2 ^ 63) (b1 : -2 ^ 63 ≤ b) (b2 : b < 2 ^ 63) :
    (word a).slt (word b) = decide (a < b) := by
  rw [BitVec.slt, word_toInt a1 a2, word_toInt b1 b2]

theorem fourfold_step {w : Regs Word} {s : State} (h : FourfoldRep w s) (hs : s.Fits (2 ^ 56))
    (hy : |s.y| < 2 ^ 60) : FourfoldRep (fourfoldStep w) (step halfKind s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨ha, hG⟩, hc⟩ := h
  obtain ⟨hh, odd, even⟩ := scaled_facts hG h3 h4
  rw [abs_lt] at hy
  have k1 : ∀ a, (4 : Word) - word a = word (4 - a) := fun a => word_sub 4 a
  have k2 : ∀ a, word a + 4 = word (a + 4) := fun a => word_add a 4
  have z : BitVec.slt (0 : Word) (word 0) = false := rfl
  have lt : BitVec.slt (0 : Word) (word (4 * s.y + 2)) = decide (0 < 4 * s.y + 2) :=
    slt_word (a := 0) (by omega) (by omega) (by omega) (by omega)
  have mp : 0 ≤ s.y → decide (0 < 4 * s.y + 2) = true := by intro h; simp; omega
  have mn : s.y < 0 → decide (0 < 4 * s.y + 2) = false := by intro h; simp; omega
  rcases half_cases s with ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ | ⟨hg, hy', e⟩ <;>
  simp only [e, fourfoldStep, FourfoldRep, ScaledRep, ha, hc, hh, k1, k2] <;>
  (first
    | rw [(even hg).1 (64 * s.f) (by omega), (even hg).1 (4 * s.y + 2) (by omega), z]
    | (rw [(odd hg).1, (odd hg).1, lt]; first | rw [mp hy'] | rw [mn hy'])) <;>
  (first | rw [sar_63_neg (by omega) (by omega)] | rw [sar_63_nonneg (by omega) (by omega)]) <;>
  simp only [xor_word_zero, xor_word_ones, word_sub, cmov_true, cmov_false] <;>
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rep_eq

/-- STATUS: The step on the counter `4 y + 2` performs half-delta divsteps
(odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`, `|y| + n ≤ 2^60`). -/
theorem fourfold_run {w : Regs Word} {s : State} (h : FourfoldRep w s) (hs : s.Fits (2 ^ 56)) (n : Nat)
    (hy : |s.y| + n ≤ 2 ^ 60) : FourfoldRep (Nat.repeat fourfoldStep n w) (run halfDelta s n) :=
  repeat_rep (R := fun _ => FourfoldRep) (by norm_num) (fun _ _ _ h hs hy => fourfold_step h hs hy)
    h hs n hy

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

/-- STATUS: The clamp restores the margin (from any positive one; `0 ≤ L < 2^62`, true counter below
`2^62` in size): afterwards the short counter lies in `[-L-1, L]`, and it and
the rest still stand for the true counter with margin `L`. -/
theorem clamp_shadow {L m d y Y : Int} (h : Shadow m d y Y) (hm : 0 < m) (hL : 0 ≤ L) (hL' : L < 2 ^ 62)
    (hY : |Y| < 2 ^ 62) :
    ∃ y' d', clamp (word L) (word y) (word d) = (word y', word d') ∧ Shadow L d' y' Y ∧
      -L - 1 ≤ y' ∧ y' ≤ L := by
  rw [abs_lt] at hY
  unfold Shadow at h ⊢
  by_cases hy : 0 ≤ y
  · simp only [clamp, sar_63_nonneg hy (by omega), xor_word_zero, word_add]
    rw [slt_word (by omega) (by omega) (by omega) (by omega)]
    by_cases hl : y + d < L <;> simp only [hl, decide_true, decide_false, cmov_true, cmov_false, word_sub]
    · exact ⟨_, _, rfl, by omega⟩
    · exact ⟨_, _, rfl, by omega⟩
  · simp only [clamp, sar_63_neg (a := y) (by omega) (by omega), xor_word_ones, word_add]
    rw [slt_word (by omega) (by omega) (by omega) (by omega)]
    by_cases hl : -y - 1 + d < L <;>
      simp only [hl, decide_true, decide_false, cmov_true, cmov_false, word_sub, xor_word_ones]
    · exact ⟨_, _, rfl, by omega⟩
    · exact ⟨_, _, rfl, by omega⟩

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

theorem periodThree_incs (m : Nat) : periodThree.incs (3 * m) = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have a : periodThree (3 * m) = publicKind false false := by simp [periodThree]
    have b : periodThree (3 * m + 1) = publicKind false true := by simp [periodThree]
    have c : periodThree (3 * m + 1 + 1) = publicKind true true := by
      simp [periodThree, Nat.add_assoc]
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring]
    simp only [Rule.incs, ih, a, b, c, publicKind, bit]; push_cast; simp; ring

/-- STATUS: After a clamp at `L`, `m` blocks of three steps on words with the byte counter compute the
numbers of the run with the true counter `Y`, and the byte still stands for the true counter with a
positive margin, if `2 m < L` and `L + 1 + 2 m ≤ 127` (odd `|f| ≤ 2^56`, `-2^56 ≤ g < 2^56`). -/
theorem clamped_threeSteps {L d y Y f g : Int} (h : Shadow L d y Y) (hy : -L - 1 ≤ y ∧ y ≤ L)
    (hs : State.Fits (2 ^ 56) ⟨Y, f, g⟩) (m : Nat) (h1 : 2 * m < L) (h2 : L + 1 + 2 * m ≤ 127) :
    ∃ y', Nat.repeat (threeSteps byteCounter) m (publicRegs byteCounter ⟨y, f, g⟩) =
        publicRegs byteCounter ⟨y', (run periodThree ⟨Y, f, g⟩ (3 * m)).f,
          (run periodThree ⟨Y, f, g⟩ (3 * m)).g⟩ ∧
      Shadow (L - 2 * m) d y' (run periodThree ⟨Y, f, g⟩ (3 * m)).y := by
  have ho : ∀ k, (periodThree k).off = false := fun k => by unfold periodThree; split <;> rfl
  obtain ⟨a, b, -, c, -⟩ := h.run periodThree ho f g (3 * m) (by rw [periodThree_incs]; exact h1)
  rw [periodThree_incs] at c
  have hy' : |y| ≤ L + 1 := by rw [abs_le]; omega
  refine ⟨_, ?_, c⟩
  rw [threeSteps_run byteCounter_works (s := ⟨y, f, g⟩) hs m (by simp only; omega), ← a, ← b]


end VG.Proof.Divstep52

/-! ## From crypto-notes' `InverseAsm.lean` -/

/-!
# A packed inner batch of the ten-instruction step computes the scaled matrix and the next low bits

The steps, the hand-overs and the product of the two matrices of a batch are modelled on words.  The start,
the limb arithmetic of the long numbers and the final reduction are not modelled in this file: the
updates appear as equations between integers.
-/

namespace VG.Proof.Divstep52

theorem lo32_word (a : Int) : lo32 (word a) = word (a % 2 ^ 32) := word_and_low a (n := 32) (by norm_num)

theorem word_shr (a : Int) (n : Nat) : word a >>> n = word (a % 2 ^ 64 / 2 ^ n) := by
  rw [← word_of_toNat (word a >>> n), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← word_toNat]
  push_cast; rfl

theorem lo32_shr_six {a : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ 26) : lo32 (word (64 * a)) >>> 6 = word a := by
  rw [lo32_word, word_shr]; congr 1; omega

theorem asmNewton_word {x i : Int} {k : Nat} (h : (2 : Int) ^ k ∣ i * x + 1) :
    ∃ j : Int, asmNewton (word x) (word i) = word j ∧ (2 : Int) ^ min (2 * k) 32 ∣ j * x + 1 := by
  refine ⟨_, by simp only [asmNewton, word_two, word_mul, word_add, lo32_word]; rfl, ?_⟩
  have a := (pow_dvd_pow 2 (min_le_left (2 * k) 32)).trans (newton_neg_inv h)
  have m : ∀ z : Int, (2 : Int) ^ min (2 * k) 32 ∣ z % 2 ^ 32 - z := fun z =>
    (pow_dvd_pow 2 (min_le_right _ _)).trans Int.dvd_emod_sub_self
  have := (a.add ((m (i * ((i * x % 2 ^ 32 + 2) % 2 ^ 32))).mul_left x)).add
    (((m (i * x % 2 ^ 32 + 2)).add (m (i * x))).mul_left (i * x))
  convert this using 1; ring

theorem asm_start_five {a : Int} (ha : a % 2 = 1) :
    (2 : Int) ^ 5 ∣ ((lo32 (lo32 (lo32 (3 * word a) ^^^ 0xfffffffd) + 1)).toNat : Int) * a + 1 := by
  have h1 : (lo32 (3 * word a) ^^^ 0xfffffffd).toNat % 2 ^ 5 =
      (lo32 (3 * word a)).toNat % 2 ^ 5 ^^^ 29 := by
    rw [BitVec.toNat_xor, Nat.xor_mod_two_pow]; rfl
  rw [word_three, word_mul, lo32_word] at *
  have h2 := word_toNat (3 * a % 2 ^ 32)
  generalize word (3 * a % 2 ^ 32) ^^^ 0xfffffffd = i at *
  generalize (word (3 * a % 2 ^ 32)).toNat = t at *
  rw [← word_of_toNat i, lo32_word, word_add_one, lo32_word, word_toNat]
  generalize i.toNat = n at *
  have key : ∀ b < 32, b % 2 = 1 → (((3 * b) % 2 ^ 5 ^^^ 29) + 1) % 32 * b % 32 = 31 := by decide
  obtain ⟨b, hb⟩ : ∃ b : Nat, a % 32 = b := ⟨(a % 32).toNat, by omega⟩
  have := key b (by omega) (by omega)
  rw [show 3 * b % 2 ^ 5 = t % 2 ^ 5 by omega, ← h1] at this
  generalize hz : ((n : Int) % 2 ^ 32 + 1) % 2 ^ 32 % 2 ^ 64 = z
  have h3 : (z % 32 * (a % 32)) % 32 = 31 := by
    rw [hb, show z % 32 = ((n % 2 ^ 5 + 1) % 32 : Nat) by omega]; exact_mod_cast this
  rw [← Int.mul_emod] at h3
  omega

/-- STATUS: From `64 f0` and `64 g0` with `f0` odd (both below `2^26`), `asmInverse` returns `g0 i` and
`2^22 i` modulo `2^32` for `i = -1/f0` modulo `2^32`. -/
theorem asmInverse_word {a b : Int} (ha : a % 2 = 1) (a0 : 0 ≤ a) (a1 : a < 2 ^ 26) (b0 : 0 ≤ b)
    (b1 : b < 2 ^ 26) :
    ∃ i : Int, (2 : Int) ^ 32 ∣ i * a + 1 ∧
      asmInverse (word (64 * a)) (word (64 * b)) = (word (b * i % 2 ^ 32), word (i * 2 ^ 22 % 2 ^ 32)) := by
  obtain ⟨i1, e1, h1⟩ := asmNewton_word (asm_start_five ha)
  obtain ⟨i2, e2, h2⟩ := asmNewton_word h1
  obtain ⟨i3, e3, h3⟩ := asmNewton_word h2
  rw [word_of_toNat] at e1
  refine ⟨i3, h3, ?_⟩
  simp only [asmInverse, lo32_shr_six a0 a1, lo32_shr_six b0 b1, e1, e2, e3]
  simp only [word_mul, word_shl, lo32_word]

/-- The registers after the steps represent the run on the low bits with the mark `2^55`. -/
theorem asmSteps_rep {N : Nat} (h1 : 1 ≤ N) {c : Chain} {s : State} (hc : c.Starts s)
    (ho : s.f % 2 = 1) (hy : |s.y| + N ≤ 2 ^ 62) :
    TenRep (asmSteps N c) (run halfDelta ⟨s.y, s.f % 2 ^ 26, s.g % 2 ^ 26 + 2 ^ 55⟩ N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = 1 + n := ⟨N - 1, by omega⟩
  obtain ⟨ea, eh, eg, ey⟩ := hc
  have fit : State.Fits (2 ^ 56) ⟨s.y, s.f % 2 ^ 26, s.g % 2 ^ 26 + 2 ^ 55⟩ := by
    simp only [State.Fits]; omega
  push_cast at hy
  have := tenSplit_step (i := c.g.toNat) (by simp only; omega) fit (by simp only; omega)
  have hy1 := step_y_abs_le halfKind ⟨s.y, s.f % 2 ^ 26, s.g % 2 ^ 26 + 2 ^ 55⟩
  rw [run_add, halfDelta_drop, asmSteps, Nat.add_sub_cancel_left, ea, eh, ey, word_add,
    show 64 * (s.g % 2 ^ 26) + 2 ^ 61 = 64 * (s.g % 2 ^ 26 + 2 ^ 55) by ring]
  rw [word_of_toNat] at this
  exact ten_run this (fit.step (by norm_num) _) n (by
    show |(step halfKind _).y| + _ ≤ _
    simp only at hy1; omega)

/-- What a group delivers for the state `t` after it and its matrix `T`, already scaled. -/
structure AsmHolds (o : Joint × Word × Word) (T : Mat) (s t : State) : Prop where
  next : o.1.next.Starts t
  u : o.2.1 = word T.u
  v : o.1.sv = word T.v
  q : o.2.2 = word T.q
  r : o.1.sr = word T.r
  high : ∀ fh gh : Word, (2 : Int) ^ 60 ∣ fh.toNat - 16 * (s.f / 2 ^ 26) →
    (2 : Int) ^ 60 ∣ gh.toNat - (16 * (s.g / 2 ^ 26) - 2 ^ 33) →
    (2 : Int) ^ 28 ∣ (asmHigh o.2.1 o.1.sa o.1.sv fh gh).toNat - t.f / 2 ^ 26 ∧
    (2 : Int) ^ 28 ∣ (asmHigh o.2.2 o.1.sh o.1.sr fh gh).toNat - t.g / 2 ^ 26

theorem lo32_eq {a x : Int} (h : (2 : Int) ^ 32 ∣ a - 64 * x) :
    lo32 (word a) = word (64 * (x % 2 ^ 26)) := by
  rw [lo32_word]; congr 1; omega

theorem high_dvd {a x : Int} (h : (2 : Int) ^ 60 ∣ a - 64 * x) :
    (2 : Int) ^ 28 ∣ ((word a >>> 32).toNat : Int) - x / 2 ^ 26 := by
  have := shr_dvd (w := word a) (n := 32) (k := 28) (dvd_word (by norm_num) h)
  rwa [show 64 * x / 2 ^ 32 = x / 2 ^ 26 by omega] at this

/-- STATUS: A packed group of `1 ≤ N ≤ 26` ten-instruction steps, started from the low 26 bits of
odd `f` and of `g`, with `w = 16 (g / 2^26 + nb (f / 2^26))` modulo `2^32` for `nb = -g0/f0` and
`|y| + N ≤ 2^62`, returns the matrix of the `N` steps times `2^(28-N)` and the registers for the next
group; `asmHigh` then gives bits 26 to 53 of the new `f` and `g` if `fh = 16 (f / 2^26)` and
`gh = 16 (g / 2^26) - 2^33` are right modulo `2^60`. -/
theorem asmGroup_holds {N : Nat} (h1 : 1 ≤ N) (h26 : N ≤ 26) {c : Chain} {s : State}
    (hc : c.Starts s) (ho : s.f % 2 = 1) (hy : |s.y| + N ≤ 2 ^ 62) {w : Word}
    (hw : (2 : Int) ^ 32 ∣ w.toNat -
      16 * (s.g / 2 ^ 26 + (asmInverse c.a c.h).1.toNat * (s.f / 2 ^ 26))) :
    AsmHolds (asmGroup N c w) ((mat halfDelta s N).scale (2 ^ (28 - N))) s (run halfDelta s N) := by
  have rep := asmSteps_rep h1 hc ho hy
  obtain ⟨ca, ch, -, -⟩ := hc
  obtain ⟨j, hj⟩ : ∃ j, N + j = 26 := ⟨26 - N, by omega⟩
  obtain ⟨a0, a1, ao⟩ := low_facts (N := 26) (by norm_num) s.f
  obtain ⟨b0, b1, -⟩ := low_facts (N := 26) (by norm_num) s.g
  have ea := Int.mul_ediv_add_emod s.f (2 ^ 26)
  have eb := Int.mul_ediv_add_emod s.g (2 ^ 26)
  obtain ⟨i, hi, ei⟩ := asmInverse_word (ao.trans ho) a0 a1 b0 b1
  generalize s.f % 2 ^ 26 = a at *
  generalize s.g % 2 ^ 26 = b at *
  obtain ⟨F, hF⟩ : ∃ F, F = s.f / 2 ^ 26 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = s.g / 2 ^ 26 := ⟨_, rfl⟩
  rw [← hF] at ea hw; rw [← hG] at eb hw
  obtain ⟨s0, hs0⟩ : ∃ s0 : State, s0 = ⟨s.y, a, b⟩ := ⟨_, rfl⟩
  have sy : s0.y = s.y := by rw [hs0]
  have sf : s0.f = a := by rw [hs0]
  have sg : s0.g = b := by rw [hs0]
  have o0 : s0.f % 2 = 1 := by omega
  have es : (⟨s0.y, s0.f + F * 2 ^ (N + j), s0.g + G * 2 ^ (N + j)⟩ : State) = s := by
    rw [hj, sy, sf, sg]; cases s; simp only [State.mk.injEq, true_and] at *; constructor <;> linarith
  obtain ⟨er, em⟩ := run_add_high halfDelta s0 o0 N j F G
  rw [es] at er em
  have hJ : (2 : Int) ^ j * 2 ^ N = 2 ^ 26 := by rw [← pow_add, add_comm, hj]
  have ep := run_packed halfDelta s0 o0 N (2 ^ 29 * 2 ^ j)
  rw [mul_assoc, hJ, sy, sf, sg, show (2 : Int) ^ 29 * 2 ^ 26 = 2 ^ 55 by norm_num] at ep
  rw [ep] at rep
  obtain ⟨c1, c2⟩ := first_column_dvd halfDelta s0 o0 N 32 (w := i) (sf ▸ hi)
  obtain ⟨z1, z2⟩ := run_abs_le halfDelta s0 o0 (B := 2 ^ 26 - 1) (by rw [abs_le]; omega)
    (by rw [abs_le]; omega) N
  obtain ⟨n1, n2⟩ := mat_rowsLe halfDelta s0 N
  have e4 : (2 : Int) ^ (28 - N) = 4 * 2 ^ j := by
    rw [show 28 - N = 2 + j by omega, pow_add]; norm_num
  rw [ca, ch, ei] at hw
  rw [em, er, e4, sg] at *
  generalize mat halfDelta s0 N = T at *
  generalize run halfDelta s0 N = t at *
  have J0 : (0 : Int) < 2 ^ j := by positivity
  generalize (2 : Int) ^ j = J at *
  have sz : ∀ x : Int, |x| ≤ 2 ^ N → -2 ^ 28 ≤ 4 * J * x ∧ 4 * J * x ≤ 2 ^ 28 := by
    intro x hx; rw [abs_le] at hx; constructor <;> nlinarith
  have := abs_nonneg T.u; have := abs_nonneg T.v; have := abs_nonneg T.q; have := abs_nonneg T.r
  have zu := sz T.u (by omega); have zv := sz T.v (by omega)
  have zq := sz T.q (by omega); have zr := sz T.r (by omega)
  have d1 : (2 : Int) ^ 32 ∣ 4 * J * T.v * b * i - 2 ^ 28 * t.f * i - 4 * J * T.u := by
    convert c1.mul_left (4 * J) using 1; linear_combination (4 * i * t.f) * hJ
  have d2 : (2 : Int) ^ 32 ∣ 4 * J * T.r * b * i - 2 ^ 28 * t.g * i - 4 * J * T.q := by
    convert c2.mul_left (4 * J) using 1; linear_combination (4 * i * t.g) * hJ
  have f' : 64 * (t.f + J * (T.u * F + T.v * G)) =
    64 * t.f + 16 * (4 * J * T.u * F + 4 * J * T.v * G) := by ring
  have g' : 64 * (t.g + J * (T.q * F + T.r * G)) =
    64 * t.g + 16 * (4 * J * T.q * F + 4 * J * T.r * G) := by ring
  obtain ⟨⟨pa, pg⟩, pc⟩ := rep
  simp only at pa pg pc
  rw [show 64 * (t.f + 2 ^ 29 * J * T.v) = 64 * t.f + 2 ^ 33 * (4 * J * T.v) by ring] at pa
  obtain ⟨e, e0, e1, pg⟩ : ∃ e : Int, 0 ≤ e ∧ e ≤ 1 ∧
      (asmSteps N c).g = word (128 * t.g + e + 2 ^ 34 * (4 * J * T.r)) := by
    rcases pg with h | h
    · exact ⟨0, le_rfl, by norm_num, by rw [h]; congr 1; ring⟩
    · exact ⟨1, by norm_num, le_rfl, by rw [h]; congr 1; ring⟩
  simp only [Mat.scale]
  generalize t.f + J * (T.u * F + T.v * G) = f2 at *
  generalize t.g + J * (T.q * F + T.r * G) = g2 at *
  generalize 4 * J * T.u = U at *
  generalize 4 * J * T.v = V at *
  generalize 4 * J * T.q = Q at *
  generalize 4 * J * T.r = R at *
  rw [abs_le] at z1 z2
  have ev : sar (word (64 * t.f + 2 ^ 33 * V) + word (2 ^ 32)) 33 = word V := by
    rw [word_add, sar_word (by omega) (by omega), field_high (by omega) (by omega)]
  have er' : sar (word (128 * t.g + e + 2 ^ 34 * R) + word (2 ^ 33)) 34 = word R := by
    rw [word_add, sar_word (by omega) (by omega), field_high (by omega) (by omega)]
  have eh : sar (word (128 * t.g + e + 2 ^ 34 * R)) 1 = word (64 * t.g + 2 ^ 33 * R) := by
    rw [sar_one (by omega) (by omega)]; congr 1; omega
  have m : ∀ z : Int, (2 : Int) ^ 32 ∣ z % 2 ^ 32 - z := fun z => Int.dvd_emod_sub_self
  have p32 : ∀ z : Int, (2 : Int) ^ 32 ∣ 2 ^ 32 * z := fun z => Dvd.intro _ rfl
  have col : ∀ x V U : Int, (2 : Int) ^ 32 ∣ V * b * i - 2 ^ 28 * x * i - U → -2 ^ 28 ≤ U ∧ U ≤ 2 ^ 28 →
      asmColumn (word (64 * x + 2 ^ 33 * V)) (word V) (word (i * 2 ^ 22 % 2 ^ 32))
        (word (b * i % 2 ^ 32)) = word U := by
    intro x V U d z
    simp only [asmColumn, word_mul, lo32_word, word_sub]
    refine sx32_word ?_ (by omega) (by omega)
    convert ((((d.add (m (V * (b * i % 2 ^ 32)))).add ((m (b * i)).mul_left V)).sub
      (m ((64 * x + 2 ^ 33 * V) * (i * 2 ^ 22 % 2 ^ 32)))).sub
      ((m (i * 2 ^ 22)).mul_left (64 * x + 2 ^ 33 * V))).sub (p32 (2 ^ 23 * V * i)) using 1
    ring
  have hw' : (2 : Int) ^ 32 ∣ w.toNat - 16 * (G + b * i * F) := by
    have k := (pow_dvd_pow 2 (by norm_num : 32 ≤ 64)).trans (word_dvd (b * i % 2 ^ 32))
    convert hw.add ((k.add (m (b * i))).mul_left (16 * F)) using 1; ring
  have jt : ∀ x V U y : Int, (2 : Int) ^ 32 ∣ V * b * i - 2 ^ 28 * x * i - U →
      64 * y = 64 * x + 16 * (U * F + V * G) → (2 : Int) ^ 32 ∣ 64 * x + w.toNat * V - 64 * y := by
    intro x V U y d h
    convert ((hw'.mul_left V).add (d.mul_left (16 * F))).add (p32 (F * x * i)) using 1
    linear_combination -h
  have j1 := jt _ _ _ _ d1 f'
  have j2 := jt _ _ _ _ d2 g'
  rw [← word_of_toNat w]
  generalize (w.toNat : Int) = W at *
  simp only [asmGroup, asmJoint, ca, ch, ei, pa, pg, pc, ev, er', eh, col _ _ _ d1 zu, col _ _ _ d2 zq]
  refine ⟨⟨?_, ?_, ?_, rfl⟩, rfl, rfl, rfl, rfl, fun fh gh hf hg => ?_⟩
  · simp only [word_mul, word_add]; apply lo32_eq; omega
  · simp only [word_mul, word_add]; apply lo32_eq; omega
  · simp only [word_two, word_mul, word_add, word_toNat]; omega
  · rw [← hF] at hf; rw [← hG] at hg
    rw [← word_of_toNat fh, ← word_of_toNat gh]
    simp only [asmHigh, word_mul, word_add]
    constructor <;> apply high_dvd
    · convert (hf.mul_left U).add (hg.mul_left V) using 1; linear_combination -f'
    · convert (hf.mul_left Q).add (hg.mul_left R) using 1; linear_combination -g'

theorem Mat.scale_mul (a b : Int) (B A : Mat) : (B.scale b).mul (A.scale a) = (B.mul A).scale (b * a) := by
  simp only [Mat.mul, Mat.scale, Mat.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem Mat.RowsLe.scale {T : Mat} {B k : Int} (h : T.RowsLe B) (hk : 0 ≤ k) :
    (T.scale k).RowsLe (k * B) := by
  simp only [Mat.RowsLe, Mat.scale, abs_mul, abs_of_nonneg hk, ← mul_add]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hk, mul_le_mul_of_nonneg_left h.2 hk⟩

/-- STATUS: A pass of two such groups returns the registers for the state after `2 N` steps and the
matrix of these steps times `2^(56-2N)`, given `fh` and `gh` as above modulo `2^60`. -/
theorem asmPass_holds {N : Nat} (h1 : 1 ≤ N) (h26 : N ≤ 26) {c : Chain} {s : State}
    (hc : c.Starts s) (ho : s.f % 2 = 1) (hy : |s.y| + 2 * N ≤ 2 ^ 62) {fh gh : Word}
    (hf : (2 : Int) ^ 60 ∣ fh.toNat - 16 * (s.f / 2 ^ 26))
    (hg : (2 : Int) ^ 60 ∣ gh.toNat - (16 * (s.g / 2 ^ 26) - 2 ^ 33)) :
    let o := asmPass N c fh gh
    let P := (mat halfDelta s (2 * N)).scale (2 ^ (56 - 2 * N))
    o.next.Starts (run halfDelta s (2 * N)) ∧
      o.u = word P.u ∧ o.v = word P.v ∧ o.q = word P.q ∧ o.r = word P.r := by
  have A := asmGroup_holds h1 h26 hc ho (by omega) (w := fh * (asmInverse c.a c.h).1 + gh) (by
    generalize (asmInverse c.a c.h).1 = nb
    rw [← word_of_toNat fh, ← word_of_toNat gh, ← word_of_toNat nb, word_mul, word_add, word_of_toNat nb]
    apply dvd_word (by norm_num)
    have k : (2 : Int) ^ 32 ∣ 2 ^ 60 := by norm_num
    convert (((k.trans hf).mul_left nb.toNat).add (k.trans hg)).sub
      (by norm_num : (2 : Int) ^ 32 ∣ 2 ^ 33) using 1
    ring)
  obtain ⟨hfb, hgb⟩ := A.high fh gh hf hg
  have hy2 := run_y_abs_le halfDelta s N
  simp only [asmPass]
  generalize asmGroup N c (fh * (asmInverse c.a c.h).1 + gh) = a at *
  generalize asmHigh a.2.1 a.1.sa a.1.sv fh gh = fb at *
  generalize asmHigh a.2.2 a.1.sh a.1.sr fh gh = gb at *
  have B := asmGroup_holds h1 h26 A.next (run_odd _ _ ho N) (by omega)
    (w := (fb * (asmInverse a.1.next.a a.1.next.h).1 + gb) <<< 4) (by
    generalize (asmInverse a.1.next.a a.1.next.h).1 = nb
    rw [← word_of_toNat fb, ← word_of_toNat gb, ← word_of_toNat nb, word_mul, word_add, word_shl,
      word_of_toNat nb]
    apply dvd_word (by norm_num)
    have := mul_dvd_mul_left 16 ((hfb.mul_left nb.toNat).add hgb)
    convert this using 1 <;> ring)
  have ep : (2 : Int) ^ (56 - 2 * N) = 2 ^ (28 - N) * 2 ^ (28 - N) := by rw [← pow_add]; congr 1; omega
  rw [ep, two_mul, run_add, mat_add, halfDelta_drop, ← Mat.scale_mul]
  refine ⟨B.next, ?_⟩
  simp only [A.u, A.v, A.q, A.r, B.u, B.v, B.q, B.r, word_mul, word_add, Mat.mul, and_self]

/-- The scaled matrix of a pass takes `(f, g)` to `2^56` times the pair after the pass, has rows of
1-norm at most `2^56`, and its entries are multiples of 16. -/
theorem scaled_pass {N : Nat} (h26 : N ≤ 26) (s : State) (ho : s.f % 2 = 1) :
    let P := (mat halfDelta s (2 * N)).scale (2 ^ (56 - 2 * N))
    let t := run halfDelta s (2 * N)
    2 ^ 56 * t.f = P.u * s.f + P.v * s.g ∧ 2 ^ 56 * t.g = P.q * s.f + P.r * s.g ∧ P.RowsLe (2 ^ 56) ∧
      (16 ∣ P.u ∧ 16 ∣ P.v ∧ 16 ∣ P.q ∧ 16 ∣ P.r) ∧ (s.g = 0 → P.v = 0) := by
  obtain ⟨m1, m2⟩ := mat_spec halfDelta s ho (2 * N)
  have e : (2 : Int) ^ 56 = 2 ^ (56 - 2 * N) * 2 ^ (2 * N) := by rw [← pow_add]; congr 1; omega
  have d : (16 : Int) ∣ 2 ^ (56 - 2 * N) := pow_dvd_pow (2 : Int) (show 4 ≤ 56 - 2 * N by omega)
  refine ⟨?_, ?_, e ▸ (mat_rowsLe _ _ _).scale (by positivity),
    ⟨d.mul_right _, d.mul_right _, d.mul_right _, d.mul_right _⟩, fun h => ?_⟩
  · rw [e]; simp only [Mat.scale]; linear_combination (2 ^ (56 - 2 * N)) * m1
  · rw [e]; simp only [Mat.scale]; linear_combination (2 ^ (56 - 2 * N)) * m2
  · rw [mat_of_g_zero _ _ h]; simp [Mat.scale]

/-- The state at the head of pass number `i`: the registers describe the true state after `2 N i`
steps; the long numbers are one pass behind, and `P` is the matrix that waits. -/
structure AsmInv (M x : Int) (N i : Nat) (f g d e : Int) (P : Mat) (c : Chain) : Prop where
  lag : Lag M x 56 (1 + i * M) (run halfDelta (start M x) (2 * N * i)).f
    (run halfDelta (start M x) (2 * N * i)).g f g d e P
  regs : c.Starts (run halfDelta (start M x) (2 * N * i))
  even : 16 ∣ P.u ∧ 16 ∣ P.v ∧ 16 ∣ P.q ∧ 16 ∣ P.r
  size_f : |f| ≤ M
  size_g : |g| ≤ M

theorem AsmInv.start {M x : Int} (N : Nat) (h0 : 0 ≤ x) (hx : x ≤ M) {c : Chain}
    (hc : c.Starts (Divstep52.start M x)) : AsmInv M x N 0 M x 0 1 ⟨2 ^ 56, 0, 0, 2 ^ 56⟩ c where
  lag := by simpa [Divstep52.start] using Lag.start M x 56 (.inl rfl)
  regs := hc
  even := by norm_num
  size_f := by rw [abs_le]; omega
  size_g := by rw [abs_le]; omega

/-- STATUS: One pass of a model with groups of 26 steps (no code runs it): if the long numbers are updated by the waiting matrix
(assumed here as equations between integers, with any remainder below `2^56`) and `fh = 16 (f'/2^26)`,
`gh = 16 (g'/2^26) - 2^33` modulo `2^60`, then two packed groups of `1 ≤ N ≤ 26` steps keep the
invariant, with a next matrix `P'` whose entries are the four words modulo `2^64` (odd `M`, `0 ≤ x ≤ M`,
multiples `t` of `M` at most `2^56`). -/
theorem AsmInv.pass {M x : Int} {N i : Nat} {f g d e : Int} {P : Mat} {c : Chain}
    (h : AsmInv M x N i f g d e P c) (h1 : 1 ≤ N) (h26 : N ≤ 26) (hi : i < 2 ^ 32)
    (hM : M % 2 = 1) (h0 : 0 ≤ x) (hx : x ≤ M) {f' g' lf lg d' e' t t' : Int} {fh gh : Word}
    (hf : 2 ^ 56 * f' + lf = P.u * f + P.v * g) (hg : 2 ^ 56 * g' + lg = P.q * f + P.r * g)
    (lf0 : 0 ≤ lf ∧ lf < 2 ^ 56) (lg0 : 0 ≤ lg ∧ lg < 2 ^ 56)
    (hd : 2 ^ 56 * d' = P.u * d + P.v * e + t * M) (he : 2 ^ 56 * e' = P.q * d + P.r * e + t' * M)
    (ht : |t| ≤ 2 ^ 56) (ht' : |t'| ≤ 2 ^ 56)
    (hfh : (2 : Int) ^ 60 ∣ fh.toNat - 16 * (f' / 2 ^ 26))
    (hgh : (2 : Int) ^ 60 ∣ gh.toNat - (16 * (g' / 2 ^ 26) - 2 ^ 33)) :
    let o := asmPass N c fh gh
    ∃ P' : Mat, o.u = word P'.u ∧ o.v = word P'.v ∧ o.q = word P'.q ∧ o.r = word P'.r ∧
      AsmInv M x N (i + 1) f' g' d' e' P' o.next := by
  obtain ⟨lag, regs, -, -, -⟩ := h
  obtain rfl := (eq_of_quotient lag.row_f hf lf0.1 lf0.2).1
  obtain rfl := (eq_of_quotient lag.row_g hg lg0.1 lg0.2).1
  have ho := run_odd halfDelta (Divstep52.start M x) hM (2 * N * i)
  have hy := run_y_abs_le halfDelta (Divstep52.start M x) (2 * N * i)
  have hb := run_abs_le halfDelta (Divstep52.start M x) hM (B := M)
    (by simp only [Divstep52.start]; rw [abs_le]; omega)
    (by simp only [Divstep52.start]; rw [abs_le]; omega) (2 * N * i)
  have hz : x = 0 → (run halfDelta (Divstep52.start M x) (2 * N * i)).g = 0 := fun h =>
    (run_of_g_zero halfDelta (Divstep52.start M x) (Nat.zero_le _) h).1
  have es : run halfDelta (Divstep52.start M x) (2 * N * (i + 1)) =
      run halfDelta (run halfDelta (Divstep52.start M x) (2 * N * i)) (2 * N) := by
    rw [Nat.mul_succ, run_add, halfDelta_drop]
  have hy' : |(run halfDelta (Divstep52.start M x) (2 * N * i)).y| ≤ 2 ^ 40 := by
    have : 2 * N * i ≤ 2 * 26 * 2 ^ 32 := by gcongr
    simp only [Divstep52.start, abs_zero, zero_add] at hy ⊢; omega
  generalize run halfDelta (Divstep52.start M x) (2 * N * i) = s at *
  obtain ⟨a, b⟩ := asmPass_holds h1 h26 regs ho (by omega) hfh hgh
  obtain ⟨m1, m2, m3, m4, m5⟩ := scaled_pass h26 s ho
  refine ⟨_, b.1, b.2.1, b.2.2.1, b.2.2.2, ?_, es ▸ a, m4, hb.1, hb.2⟩
  rw [es, show 1 + ((i + 1 : Nat) : Int) * M = 1 + i * M + M by push_cast; ring]
  exact lag.pass hM (by omega) ht ht' hd he m1 m2 m3 fun h => m5 (hz h)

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
