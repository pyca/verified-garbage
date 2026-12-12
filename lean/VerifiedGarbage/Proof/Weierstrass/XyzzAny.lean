module

public import VerifiedGarbage.Proof.Weierstrass.Xyzz
public import VerifiedGarbage.Proof.Weierstrass.JacMaddAny

/-!
# XYZZ coordinates on any curve

`InvZ.madd` and `InvZ.dbl` (`Proof/Weierstrass/Xyzz.lean`) take `a = -3`
(`AM3`): through `InvJ.madd` and `dblZF`, whose `M = 3(X - ZZ)(X + ZZ)` is
`3X² + aZ⁴` for `a = -3` only. The mixed addition madd-2008-s (`maddZF`)
does not read `a`, and keeps `InvZ` on any curve through `InvJ.maddAny`
(`InvZ.maddAny`). The doubling dbl-2008-s-1 with `a` read, `M = 3X² + aZZ²`
(`dblZFA`), is `dblJAF` with the square and cube of its `Z` (`dblZFA_eq`),
so it keeps `InvZ` on any curve through `InvJ.dblAny` (`InvZ.dblAny`): a
signed comb's XYZZ accumulator then serves secp256k1 and brainpool.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- The XYZZ doubling for any `a` (dbl-2008-s-1), in the code's order:
`U = 2Y`, `V = U²`, `W = UV`, `S = XV`, `M = 3X² + a ZZ²`,
`X₃ = M² - 2S`, `Y₃ = M(S - X₃) - WY`, `ZZ₃ = V ZZ`, `ZZZ₃ = W ZZZ`. -/
def dblZFA (a X Y ZZ ZZZ : F) : F × F × F × F :=
  let t0 := Y + Y; let t1 := t0 * t0; let t2 := t0 * t1; let t3 := X * t1; let t4 := X * X
  let ox := t4 + t4; let t4 := ox + t4; let oy := ZZ * ZZ; let oy := a * oy; let t4 := t4 + oy
  let oz := t1 * ZZ; let t5 := t2 * ZZZ; let ox := t4 * t4; let ox := ox - t3; let ox := ox - t3
  let t3 := t3 - ox; let t3 := t4 * t3; let t2 := t2 * Y; let oy := t3 - t2
  (ox, oy, oz, t5)

theorem dblZFA_eq (a X Y Z : F) :
    dblZFA a X Y (Z * Z) (Z * Z * Z) = ((dblJAF a X Y Z).1, (dblJAF a X Y Z).2.1,
      (dblJAF a X Y Z).2.2 * (dblJAF a X Y Z).2.2,
      (dblJAF a X Y Z).2.2 * (dblJAF a X Y Z).2.2 * (dblJAF a X Y Z).2.2) := by
  simp only [dblZFA, dblJAF, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end

/-- The mixed addition keeps XYZZ coordinates, on any curve, for a point other
than `O` and an affine point of the curve other than it. -/
theorem InvZ.maddAny (hC : Law C) {X Y ZZ ZZZ x2 y2 : Fe C} {Q : Point C}
    (hQ : onCurve C Q = true) (hE : onCurve C (.affine x2 y2) = true) (h : InvZ C X Y ZZ ZZZ Q)
    (hQ0 : Q ≠ .infinity) (hne : Q ≠ .affine x2 y2) :
    InvZ C (maddZF X Y ZZ x2 y2 ZZZ).1 (maddZF X Y ZZ x2 y2 ZZZ).2.1 (maddZF X Y ZZ x2 y2 ZZZ).2.2.1
      (maddZF X Y ZZ x2 y2 ZZZ).2.2.2 (Spec.Weierstrass.add Q (.affine x2 y2)) := by
  obtain ⟨Z, rfl, rfl, hJ⟩ := h
  rw [maddZF_eq]
  exact ⟨_, rfl, rfl, InvJ.maddAny hC hQ hE hJ (InvJ.z_ne hJ hQ0) hne⟩

/-- The doubling with `a` read keeps XYZZ coordinates, on any curve, for a
point of the curve. -/
theorem InvZ.dblAny (hC : Law C) {X Y ZZ ZZZ : Fe C} {Q : Point C} (hQ : onCurve C Q = true)
    (h : InvZ C X Y ZZ ZZZ Q) :
    InvZ C (dblZFA (Fin.ofNat C.p C.a) X Y ZZ ZZZ).1 (dblZFA (Fin.ofNat C.p C.a) X Y ZZ ZZZ).2.1
      (dblZFA (Fin.ofNat C.p C.a) X Y ZZ ZZZ).2.2.1 (dblZFA (Fin.ofNat C.p C.a) X Y ZZ ZZZ).2.2.2
      (Spec.Weierstrass.add Q Q) := by
  obtain ⟨Z, rfl, rfl, hJ⟩ := h
  rw [dblZFA_eq]
  exact ⟨_, rfl, rfl, InvJ.dblAny hC hQ hJ⟩

end VG.Proof.Weierstrass
