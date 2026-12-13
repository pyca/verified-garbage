module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb4
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# P-384 on x86-64 with AVX512_IFMA: the sum of the comb of four rounds

`hsum4` (`Impl/Fe48/X86_64/P384HComb4.lean`) is `Comb.lean`'s `hsum` on the
accumulators of plain `ZZ` and `ZZZ` (the doubling's `σ` is one), with `ρ`
multiplying `ZZ₁ ZZ₂` rather than `R²` (`sum2k`, `sum3k`, `sum4k`): the sum
`(X, Y, Z)` of the first accumulator and twice the second is
`(X Z³, Y Z², ρ Z⁵)`, which the conversion (`toR`) makes `ρ` times its
projective coordinates.

The sum runs on halves in slots from `SLOTS`, which it reads from the slots
from `W4` (`geoS`); its products are `P384Comb.lean`'s (`par0`, `mok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Sum4

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P384 VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.Wide (WideOk SumOk DblOk uK uM uX ldO dK dB u0O u1O dP dR dX)
open VG.Proof.Fe48.X86_64.P384.Comb (geo mok)
open VG.Impl.Fe48.X86_64.P384.HComb4 (sum2k sum3k sum4k)
open VG.Spec.P384 (p)

/-- The sum's halves: in slots from `SLOTS`, from those from `W4`. -/
def geoS : Wide.Geo := ⟨2240, 1056, 4096, 3296⟩

theorem wokS : WideOk par0 p 8 [(3264, 32)] geoS 102 (carI ++ sqrI) (car2I ++ mulI) (car2Z ++ mulZ) where
  ok := by constructor <;> decide
  madd := mok
  ctx hl hs h10 hk := ctxG_ok (A := .ifma) hs (by omega) h10 hk (by decide) (fun _ h => absurd h List.not_mem_nil)
  m1 := by kernel_rfl
  m2 := by kernel_rfl
  m3 := by kernel_rfl
  m4 := by kernel_rfl
  mz := by kernel_rfl
  q := by decide
  l := by decide

/-! ## The blocks of the sum

`sum0` and `sum1` as `Wide.lean`'s (`u0O`, `u1O`); then, after
`[P², R², ZZ₁ ZZ₂, ZZZ₁ ZZZ₂]`, `[P, ZZ₁ ZZ₂, U₁, ZZ₁ ZZ₂]` by `[P², ρ, P², P²]`,
slot `SA` keeping `P²`, `R²` and `ZZZ₁ ZZZ₂`; then `[R, S₁, ZZZ₁ ZZZ₂, ρ ZZ₁ ZZ₂]`
by `[U₁ P² - X, P³, P³, P²]`, slot `SB` keeping `X` and `ZZ = ZZ₁ ZZ₂ P²`; then
`[X, Y, ρ ZZ, ZZ]` by `[ZZZ, ZZ, ZZZ, ZZZ]`. -/

def u2K (n q : Nat) : List Out := [⟨0, 0, t1 6⟩, ⟨0, 1, t1 2⟩, ⟨0, 2, t1 4⟩, ⟨0, 3, t1 2⟩, ⟨n, 0, t1 0⟩, ⟨n, 1, t1 8⟩, ⟨n, 2, t1 0⟩, ⟨n, 3, t1 0⟩,
  ⟨q + n, 0, t1 0⟩, ⟨q + n, 1, t1 1⟩, ⟨q + n, 3, t1 3⟩, ⟨q + 3 * n, 1, t1 5⟩, ⟨q, 1, t1 7⟩]
def u3K (n q : Nat) : List Out := [⟨0, 0, t1 8⟩, ⟨0, 1, t1 7⟩, ⟨0, 2, t1 6⟩, ⟨0, 3, t1 1⟩, ⟨n, 0, [⟨2, 3, false⟩, ⟨5, 1, true⟩, ⟨0, 1, false⟩]⟩, ⟨n, 1, t1 0⟩,
  ⟨n, 2, t1 0⟩, ⟨n, 3, t1 4⟩, ⟨q + 2 * n, 0, [⟨5, 1, false⟩, ⟨0, 1, true⟩, ⟨2, 2, true⟩]⟩, ⟨q + 2 * n, 3, t1 3⟩]
def u4K (n : Nat) : List Out := [⟨0, 0, t1 4⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩]⟩, ⟨0, 2, t1 3⟩, ⟨0, 3, t1 5⟩, ⟨n, 0, t1 2⟩, ⟨n, 1, t1 5⟩, ⟨n, 2, t1 2⟩, ⟨n, 3, t1 2⟩]
def uB4 (n q base : Nat) : List Blk := [.lin (u2K n q) (sum2k n base), .mul, .lin (u3K n q) (sum3k n base), .mul, .lin (u4K n) (sum4k n base), .mul]

theorem runB4 : Run par0 8 8 [(3264, 32)] (uM 8 102 ++ ([⟨8, 1, 1⟩] : List Ent)) (uB4 8 102 geoS.n) one4 := by decide +kernel

theorem narS : Wide.nar geoS ((List.range 8).map fun i => ld true 8 geoS.w i SA i) = some ((List.range 8).map fun i => ld false 8 geoS.n i SA i) := by
  kernel_rfl

/-- The sum as the code leaves it: `(X Z³, Y Z², ρ Z⁵)`, and `Z⁵`. -/
def sXk {m : Nat} [NeZero m] (ρ : Fin m) (A : J3 m) (i : Nat) : Fin m :=
  match i with
  | 0 => A.X * (A.Z * A.Z * A.Z)
  | 1 => A.Y * (A.Z * A.Z)
  | 2 => ρ * (A.Z * A.Z * (A.Z * A.Z * A.Z))
  | _ => A.Z * A.Z * (A.Z * A.Z * A.Z)

open VG.Proof.Fe48.X86_64.Wide (uA) in
theorem sumX4 {m : Nat} [NeZero m] (n q base : Nat) (ρ : Fin m) (A B : J3 m) {x : Nat → Fin m} (h : ∀ i < 8, x i = seqX (uX 1 A B) (uA n q base) i) (h8 : x 8 = ρ) :
    ∀ i < 4, seqX x (uB4 n q base) i = sXk ρ (A.add B) i := fun i hi => by
  obtain ⟨X, Y, Z⟩ := A
  obtain ⟨X', Y', Z'⟩ := B
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  clear h
  simp only [uA, seqX, Blk.val, outX, u0O, u1O, t1, dP, dR, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, uX, cX, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
    ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, Fin.zero_add, Fin.one_mul] at h0 h1 h2 h3 h4 h5 h6 h7
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  all_goals
    simp only [uB4, seqX, Blk.val, outX, u2K, u3K, u4K, t1, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul, h0, h1, h2, h3, h4, h5, h6, h7, h8, sXk, J3.add, jacAddF]
  all_goals grind -lia

end VG.Proof.Fe48.X86_64.P384.Sum4
