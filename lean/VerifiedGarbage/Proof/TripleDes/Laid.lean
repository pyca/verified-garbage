module

public import VerifiedGarbage.Proof.TripleDes.Bitslice.Tdea
import VerifiedGarbage.Proof.TripleDes.Schedule
import VerifiedGarbage.Proof.Framework.Omega

/-!
# A schedule laid out for passes that all step forward

TDEA's middle pass, and every pass of decryption, takes its component's
round keys from the last to the first. `laid dec k` lays the schedule `k`
out so that the three passes all take their keys in order, from the first
word on: `[c0, rev c1, c2]` to encrypt (`dec` false), and its reverse,
`[rev c2, c1, rev c0]`, to decrypt. Three forward passes over it
(`fwdCore`, `fwdW`) are TDEA's in the direction `dirOf dec`
(`fwdCore_laid`, `fwdW_laid`).
-/

@[expose] public section

namespace VG.Proof.TripleDes

open VG.Spec.TripleDes

/-- The index in `k` of word `i` of `laid dec k`. -/
def laidIdx (dec : Bool) (i : Nat) : Nat :=
  let j := if dec then 47 - i else i
  if 16 ≤ j ∧ j < 32 then 47 - j else j

/-- The schedule `k`, laid out for passes that all step forward. -/
def laid (dec : Bool) (k : Schedule) : Schedule :=
  Vector.ofFn fun i => k.getD (laidIdx dec i.val) 0

/-- The direction of `laid dec`. -/
def dirOf (dec : Bool) : Direction := if dec then .decrypt else .encrypt

/-- The component and direction of TDEA's pass that the forward pass over
component `c` of `laid dec k` is. -/
def laidPass (dec : Bool) (c : Nat) : Nat × Direction :=
  match dec, c with
  | false, 1 => (1, .decrypt)
  | false, c => (c, .encrypt)
  | true, 0 => (2, .decrypt)
  | true, 1 => (1, .encrypt)
  | true, _ => (0, .decrypt)

theorem laidIdx_eq : ∀ dec : Bool, ∀ c < 3, ∀ j < 16,
    laidIdx dec (16 * c + j) = 16 * (laidPass dec c).1 +
      (if (laidPass dec c).2 = .encrypt then j else 15 - j) := by
  decide

theorem laid_roundKey (dec : Bool) (k : Schedule) {c : Nat} (hc : c < 3) {j : Nat} (hj : j < 16) :
    roundKey (componentSchedule (laid dec k) c) .encrypt j =
      roundKey (componentSchedule k (laidPass dec c).1) (laidPass dec c).2 j := by
  have hl : (laidPass dec c).1 < 3 := by
    revert hc; rcases dec <;> rcases c with _ | _ | _ | c <;> simp [laidPass]
  have hi : (if (laidPass dec c).2 = .encrypt then j else 15 - j) < 16 := by
    split <;> omega_using [hj]
  simp only [roundKey, ite_true]
  rw [vector_getD _ j hj, vector_getD _ _ hi]
  simp only [componentSchedule, laid, Vector.getElem_ofFn]
  rw [vector_getD _ (16 * c + j) (by omega_using [hc, hj]), Vector.getElem_ofFn, laidIdx_eq dec c hc j hj]

theorem roundPrefix_congr {a b : DesSchedule} {da db : Direction}
    (h : ∀ j < 16, roundKey a da j = roundKey b db j) (v : BitVec 32 × BitVec 32) :
    ∀ n ≤ 16, roundPrefix a da n v = roundPrefix b db n v := by
  intro n hn
  induction n with
  | zero => simp only [roundPrefix, List.range_zero, List.foldl_nil]
  | succ n ih =>
    rw [roundPrefix_succ, roundPrefix_succ, ih (by omega_using [hn]), h n (by omega_using [hn])]

theorem desCore_congr {a b : DesSchedule} {da db : Direction}
    (h : ∀ j < 16, roundKey a da j = roundKey b db j) (x : BitVec 64) :
    desCore a da x = desCore b db x := by
  rw [desCore_roundPrefix, desCore_roundPrefix, roundPrefix_congr h _ 16 (Nat.le_refl _)]

/-- Three forward passes over the schedule `F`, between IP and FP. -/
def fwdCore (F : Schedule) (x : BitVec 64) : BitVec 64 :=
  desCore (componentSchedule F 2) .encrypt
    (desCore (componentSchedule F 1) .encrypt (desCore (componentSchedule F 0) .encrypt x))

theorem fwdCore_laid (dec : Bool) (k : Schedule) (x : BitVec 64) :
    fwdCore (laid dec k) x = Bitslice.cores k (dirOf dec) x := by
  have e : ∀ c < 3, ∀ y, desCore (componentSchedule (laid dec k) c) .encrypt y =
      desCore (componentSchedule k (laidPass dec c).1) (laidPass dec c).2 y :=
    fun c hc y => desCore_congr (fun j hj => laid_roundKey dec k hc hj) y
  unfold fwdCore
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide)]
  cases dec <;> rfl

/-- Three forward bitsliced passes over the schedule `F`. -/
def fwdW {w : Nat} (F : Schedule) (W : Nat → BitVec w) : Nat → BitVec w :=
  Bitslice.passW (componentSchedule F 2) .encrypt
    (Bitslice.passW (componentSchedule F 1) .encrypt (Bitslice.passW (componentSchedule F 0) .encrypt W))

theorem fwdW_laid {w : Nat} (dec : Bool) (k : Schedule) (W : Nat → BitVec w) :
    fwdW (laid dec k) W = Bitslice.tdeaW k (dirOf dec) W := by
  have e : ∀ c < 3, ∀ V : Nat → BitVec w, Bitslice.passW (componentSchedule (laid dec k) c) .encrypt V =
      Bitslice.passW (componentSchedule k (laidPass dec c).1) (laidPass dec c).2 V :=
    fun c hc V => by
      unfold Bitslice.passW
      rw [Bitslice.pairs_keys_congr 8 (fun r hr => laid_roundKey dec k hc (j := r) (by omega_using [hr]))]
  unfold fwdW
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide)]
  cases dec <;> rfl

end VG.Proof.TripleDes
