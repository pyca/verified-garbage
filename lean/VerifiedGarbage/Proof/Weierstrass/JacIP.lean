module

public import VerifiedGarbage.Proof.Weierstrass.JacMadd
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
public import VerifiedGarbage.Proof.Framework.IsPrime
public import VerifiedGarbage.Impl.Weierstrass.JacIP
public import VerifiedGarbage.Impl.Weierstrass.JacMul
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Hamburg's comb with incomplete additions: what every target shares

The facts the signed comb with one Jacobian accumulator needs on every
target (`Proof/Weierstrass/<ISA>/TCombA.lean`) that are not about its code:
what a Jacobian triple of a point other than `O` stands for (`invJ_rep`,
`invJ_z_ne`), what the incomplete additions need of the curve (`HSafe`,
from a prime order, `HSafe.of_prime`), and what the in-place formulas
(`Impl/Weierstrass/JacIP.lean`) compute on any slots (`jmaddIP_runA`,
`dbl_runA`, `toh_runA`) and which slots they name.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open VG Spec.Weierstrass VG.Impl.Weierstrass

/-! ## Jacobian facts -/

section
variable {C : Curve} {X Y Z : Fe C} {A : Point C}

/-- A Jacobian triple of a point other than `O` is the homogeneous
`(X Z, Y, Z³)`. -/
theorem invJ_rep (h : InvJ C X Y Z A) (hA : A ≠ .infinity) : Rep C (X * Z) Y (Z * Z * Z) A := by
  rcases h with ⟨h0, -⟩ | h
  · exact absurd h0 hA
  · exact h

/-- ... and its `Z` is not zero. -/
theorem invJ_z_ne (h : InvJ C X Y Z A) (hA : A ≠ .infinity) : Z ≠ 0 := by
  intro hz
  obtain r := invJ_rep h hA
  cases A with
  | infinity => exact hA rfl
  | affine x y => exact r.1 (by rw [hz]; grind)

end


/-- What the incomplete additions need of the curve: `a = -3` (for the
Jacobian addition and doubling), `G` of odd prime order `n`, and the combs
below the top below `n`. -/
structure HSafe (C : Curve) (J w st : Nat) : Prop where
  am3 : AM3 C
  nG : mul C.n (G C) = .infinity
  n0 : 0 < C.n
  cop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1
  odd : C.n % 2 = 1
  bound : 2 ^ ((J - 1) * w * st) ≤ C.n

/-- `[n]G = O` from `[n]P = O` and `2 P = G`. -/
theorem nG_of {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true) (h2 : Spec.Weierstrass.add P P = G C)
    (hn : mul C.n P = .infinity) : mul C.n (G C) = .infinity := by
  have hG : onCurve C (G C) = true := by rw [← h2]; exact hC.onCurve_add hP hP
  obtain ⟨A, _, f, hf⟩ := hC.group
  have hO : f .infinity = 0 := by
    have := hf.mul hP 0
    rw [show mul 0 P = .infinity by rw [Spec.Weierstrass.mul]; simp, Int.natCast_zero,
      Lean.Grind.IntModule.zero_zsmul] at this
    exact this
  refine hf.inj (hC.onCurve_mul hG _) rfl ?_
  rw [hf.mul hG, ← h2, hf.add hP hP, Lean.Grind.IntModule.zsmul_add, ← hf.mul hP, hn, hO]
  grind

/-- `HSafe` for a curve of prime order, from `HambOk`'s `P`. -/
theorem HSafe.of_prime {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) (ha : AM3 C) (hp : IsPrime C.n)
    (hodd : C.n % 2 = 1) {J w st : Nat} (hb : 2 ^ ((J - 1) * w * st) ≤ C.n) : HSafe C J w st :=
  ⟨ha, nG_of hC hP h2 hn, Nat.lt_of_lt_of_le (by decide) hp.1, fun m h0 h1 => by
    rcases hp.2 _ (Nat.gcd_dvd_right m C.n) with h | h
    · exact h
    · have : C.n ∣ m := h ▸ Nat.gcd_dvd_left m C.n
      exact absurd (Nat.le_of_dvd h0 this) (Nat.not_le.mpr h1), hodd, hb⟩


/-- `[a]P ≠ -[d]P` gives `[a + d]P ≠ O`. -/
theorem zmul_add_ne_inf {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true) {a d : Int}
    (h : zmul a P ≠ negPt (zmul d P)) : zmul (a + d) P ≠ .infinity := fun h0 => h (by
  rw [show a = (a + d) + -d by omega_using [], ← hC.add_zmul hP, h0, infinity_add', zmul_neg])


/-! ## The formulas in place, on any slots -/

/-- `jmaddIP`, `dblJMulT` and `jtohIP` on the numbered slots of `ofN`: the
point in place at `6, 7, 8`, the entry at `14, 15, 16`. -/
def jmaddN : List FOp := jmaddIP ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩ ⟨14, 15, 16⟩
def dblN : List FOp := dblJMulT ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩
def tohN : List FOp := jtohIP ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩

theorem jmaddN_out : ∀ op ∈ jmaddN, op.out < 9 := by decide
theorem dblN_out : ∀ op ∈ dblN, op.out < 9 := by decide
theorem tohN_out : ∀ op ∈ tohN, op.out < 9 := by decide

theorem jmaddN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps jmaddN e 6, runOps jmaddN e 7, runOps jmaddN e 8) = maddJF (e 6) (e 7) (e 8) (e 14) (e 15) := by
  simp only [jmaddN, jmaddIP, runOps, List.foldl, FOp.run, Fun.update_apply, maddJF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem dblN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps dblN e 6, runOps dblN e 7, runOps dblN e 8) = dblJF (e 6) (e 7) (e 8) := by
  simp only [dblN, dblJMulT, runOps, List.foldl, FOp.run, Fun.update_apply, dblJF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem tohN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps tohN e 6, runOps tohN e 7, runOps tohN e 8) = (e 6 * e 8, e 7, e 8 * e 8 * e 8) := by
  simp only [tohN, jtohIP, runOps, List.foldl, FOp.run, Fun.update_apply, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem runOps_append {F : Type _} [Lean.Grind.CommRing F] (l₁ l₂ : List FOp) (e : Nat → F) :
    runOps (l₁ ++ l₂) e = runOps l₂ (runOps l₁ e) := by
  simp only [runOps, List.foldl_append]

section
variable {F : Type _} [Lean.Grind.CommRing F] {S : RcbSlots} {d q p : Pt}

/-- `p = p + q` in place, by `jmaddIP`, on slots as `RcbApart` has them
(`d` a point it does not read). -/
theorem jmaddIP_runA (h : RcbApart S d q p) (E : Nat → F) :
    (runOps (jmaddIP S p q) E p.x, runOps (jmaddIP S p q) E p.y, runOps (jmaddIP S p q) E p.z) =
      maddJF (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) := by
  have key := runOps_rename (rcbσ S d q p) jmaddN E fun op hop => h.inj (jmaddN_out op hop)
  show (runOps (jmaddN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 6),
      runOps (jmaddN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 7),
      runOps (jmaddN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 8)) =
    maddJF (E (rcbσ S d q p 6)) (E (rcbσ S d q p 7)) (E (rcbσ S d q p 8)) (E (rcbσ S d q p 14))
      (E (rcbσ S d q p 15))
  rw [congrFun key 6, congrFun key 7, congrFun key 8]
  exact jmaddN_run (fun y => E (rcbσ S d q p y))

/-- `p = 2 p` in place, by `dblJMulT`. -/
theorem dbl_runA (h : RcbApart S d q p) (E : Nat → F) :
    (runOps (dblJMulT S p) E p.x, runOps (dblJMulT S p) E p.y, runOps (dblJMulT S p) E p.z) =
      dblJF (E p.x) (E p.y) (E p.z) := by
  have key := runOps_rename (rcbσ S d q p) dblN E fun op hop => h.inj (dblN_out op hop)
  show (runOps (dblN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 6),
      runOps (dblN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 7),
      runOps (dblN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 8)) =
    dblJF (E (rcbσ S d q p 6)) (E (rcbσ S d q p 7)) (E (rcbσ S d q p 8))
  rw [congrFun key 6, congrFun key 7, congrFun key 8]
  exact dblN_run (fun y => E (rcbσ S d q p y))

/-- `p` to homogeneous coordinates in place, by `jtohIP`. -/
theorem toh_runA (h : RcbApart S d q p) (E : Nat → F) :
    (runOps (jtohIP S p) E p.x, runOps (jtohIP S p) E p.y, runOps (jtohIP S p) E p.z) =
      (E p.x * E p.z, E p.y, E p.z * E p.z * E p.z) := by
  have key := runOps_rename (rcbσ S d q p) tohN E fun op hop => h.inj (tohN_out op hop)
  show (runOps (tohN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 6),
      runOps (tohN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 7),
      runOps (tohN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 8)) =
    (E (rcbσ S d q p 6) * E (rcbσ S d q p 8), E (rcbσ S d q p 7),
      E (rcbσ S d q p 8) * E (rcbσ S d q p 8) * E (rcbσ S d q p 8))
  rw [congrFun key 6, congrFun key 7, congrFun key 8]
  exact tohN_run (fun y => E (rcbσ S d q p y))

theorem jmaddIP_out (S : RcbSlots) (p q : Pt) : ∀ op ∈ jmaddIP S p q, op.out ∈ rcbW S p := by
  intro op hop
  simp only [jmaddIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp [rcbW, FOp.out]

theorem dbl_out (S : RcbSlots) (p : Pt) : ∀ op ∈ dblJMulT S p, op.out ∈ rcbW S p := by
  intro op hop
  simp only [dblJMulT, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> simp [rcbW, FOp.out]

theorem toh_out (S : RcbSlots) (p : Pt) : ∀ op ∈ jtohIP S p, op.out ∈ rcbW S p := by
  intro op hop
  simp only [jtohIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> simp [rcbW, FOp.out]

end



theorem jmaddIP_slots (S : RcbSlots) (p q : Pt) :
    ∀ op ∈ jmaddIP S p q, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p ∨ x = q.x ∨ x = q.y := by
  intro op hop x hx
  simp only [jmaddIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

theorem dbl_slots (S : RcbSlots) (p : Pt) : ∀ op ∈ dblJMulT S p, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p := by
  intro op hop x hx
  simp only [dblJMulT, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

theorem toh_slots (S : RcbSlots) (p : Pt) : ∀ op ∈ jtohIP S p, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p := by
  intro op hop x hx
  simp only [jtohIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

theorem readsOk_appI : ∀ (a b : List FOp) (V : List Nat), readsOk a V = true →
    readsOk b (validAfter a V) = true → readsOk (a ++ b) V = true
  | [], _, _, _, hb => hb
  | op :: a, b, V, ha, hb => by
    simp only [readsOk, Bool.and_eq_true] at ha
    simp only [List.cons_append, readsOk, Bool.and_eq_true]
    exact ⟨ha.1, readsOk_appI a b _ ha.2 hb⟩


end VG.Proof.Weierstrass
