module

public import VerifiedGarbage.Impl.Weierstrass.DblAny
public import VerifiedGarbage.Proof.Weierstrass.Env
public import VerifiedGarbage.Proof.Weierstrass.JacMaddAny

/-! # The Jacobian doubling for any `a`, as field operations, on any target

`dblJAIP` (`Impl/Weierstrass/DblAny.lean`) computes dbl-2007-bl (`dblJAF`) on
any slots apart as `RcbApart` has them (`dblA_runA`), which each target's
comb runs as a point function or inlined.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open VG.Impl.Weierstrass

/-- `dblJAIP` on the numbered slots of `ofN`: the point at `6, 7, 8`, `a` at `9`. -/
def dblAN : List FOp := dblJAIP ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩

theorem dblAN_out : ∀ op ∈ dblAN, op.out < 9 := by decide

theorem dblAN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps dblAN e 6, runOps dblAN e 7, runOps dblAN e 8) = dblJAF (e 9) (e 6) (e 7) (e 8) := by
  simp only [dblAN, dblJAIP, runOps, List.foldl, FOp.run, Fun.update_apply, dblJAF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `p = 2 p` in place, by `dblJAIP`, on slots as `RcbApart` has them. -/
theorem dblA_runA {F : Type _} [Lean.Grind.CommRing F] {S : RcbSlots} {d q p : Pt} (h : RcbApart S d q p)
    (E : Nat → F) :
    (runOps (dblJAIP S p) E p.x, runOps (dblJAIP S p) E p.y, runOps (dblJAIP S p) E p.z) =
      dblJAF (E S.a) (E p.x) (E p.y) (E p.z) := by
  have key := runOps_rename (rcbσ S d q p) dblAN E fun op hop => h.inj (dblAN_out op hop)
  show (runOps (dblAN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 6),
      runOps (dblAN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 7),
      runOps (dblAN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 8)) =
    dblJAF (E (rcbσ S d q p 9)) (E (rcbσ S d q p 6)) (E (rcbσ S d q p 7)) (E (rcbσ S d q p 8))
  rw [congrFun key 6, congrFun key 7, congrFun key 8]
  exact dblAN_run (fun y => E (rcbσ S d q p y))

theorem dblA_out (S : RcbSlots) (p : Pt) : ∀ op ∈ dblJAIP S p, op.out ∈ rcbW S p := by
  intro op hop
  simp only [dblJAIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rcbW, FOp.out]

theorem dblA_slots (S : RcbSlots) (p : Pt) :
    ∀ op ∈ dblJAIP S p, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p ∨ x = S.a := by
  intro op hop x hx
  simp only [dblJAIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

end VG.Proof.Weierstrass
