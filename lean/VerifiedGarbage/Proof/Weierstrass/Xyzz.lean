module

-- separate module: XYZZ coordinates on any curve and target, out of the x86-64 comb (`X86_64/TCombHJ`), which
-- other targets' combs cannot import (one target's module never imports another's).

public import VerifiedGarbage.Proof.Weierstrass.JacMadd
public import VerifiedGarbage.Proof.Weierstrass.Env
public import VerifiedGarbage.Impl.Weierstrass.Xyzz

/-!
# XYZZ coordinates

`(X, Y, ZZ, ZZZ)` with `ZZ = Z²` and `ZZZ = Z³` for a Jacobian `(X : Y : Z)`
(`InvZ`). The mixed addition madd-2008-s (`maddZF`) and the doubling
dbl-2008-s-1 for `a = -3` (`dblZF`) keep it where the Jacobian formulas
(`maddJF`, `dblJF`) keep `InvJ` (`InvZ.madd`, `InvZ.dbl`), and `InvZ.out`
gives back a projective representative.

Moved out of `Proof/Weierstrass/X86_64/TCombHJ.lean` (#7268), from its namespace
`X86_64` to `VG.Proof.Weierstrass`, so that other targets can use it without
importing x86-64 modules.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- `InvJ` of a point other than `O` has `Z ≠ 0`. -/
theorem InvJ.z_ne {X Y Z : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) (hQ : Q ≠ .infinity) : Z ≠ 0 := by
  rcases h with ⟨hq, -⟩ | h
  · exact absurd hq hQ
  · cases Q with
    | infinity => exact absurd rfl hQ
    | affine x y => exact fun hz => h.1 (by rw [hz]; grind)

/-! ## XYZZ coordinates

`(X, Y, ZZ, ZZZ)` stands for the Jacobian `(X : Y : Z)` with `ZZ = Z²` and
`ZZZ = Z³` (`InvZ`). The mixed addition (`maddZF`) and the doubling (`dblZF`)
give the same `X` and `Y` as the Jacobian ones (`maddJF`, `dblJF`) and the
squares and cubes of their `Z` (`maddZF_eq`, `dblZF_eq`), so they keep `InvZ`
where those keep `InvJ`. -/

section
variable {F : Type _} [Lean.Grind.CommRing F]

/-- The XYZZ mixed addition, in the code's order (`maddZ`): `(X₃, Y₃, ZZ₃, ZZZ₃)`. -/
def maddZF (X Y ZZ x2 y2 ZZZ : F) : F × F × F × F :=
  let t0 := x2 * ZZ; let t1 := y2 * ZZZ; let t0 := t0 - X; let t1 := t1 - Y; let t2 := t0 * t0
  let t3 := t0 * t2; let t4 := X * t2; let oz := ZZ * t2; let t5 := ZZZ * t3; let ox := t1 * t1
  let ox := ox - t3; let ox := ox - t4; let ox := ox - t4; let t4 := t4 - ox; let t4 := t1 * t4
  let t3 := Y * t3; let oy := t4 - t3
  (ox, oy, oz, t5)

/-- The XYZZ doubling for `a = -3`, in the code's order (`dblZ`): `(X₃, Y₃, ZZ₃, ZZZ₃)`. -/
def dblZF (X Y ZZ ZZZ : F) : F × F × F × F :=
  let t0 := Y + Y; let t1 := t0 * t0; let t2 := t0 * t1; let t3 := X * t1; let t4 := X - ZZ
  let ox := X + ZZ; let t4 := t4 * ox; let ox := t4 + t4; let t4 := ox + t4; let oz := t1 * ZZ
  let t5 := t2 * ZZZ; let ox := t4 * t4; let ox := ox - t3; let ox := ox - t3; let t3 := t3 - ox
  let t3 := t4 * t3; let t2 := t2 * Y; let oy := t3 - t2
  (ox, oy, oz, t5)

theorem maddZF_eq (X Y Z x2 y2 : F) :
    maddZF X Y (Z * Z) x2 y2 (Z * Z * Z) = ((maddJF X Y Z x2 y2).1, (maddJF X Y Z x2 y2).2.1,
      (maddJF X Y Z x2 y2).2.2 * (maddJF X Y Z x2 y2).2.2,
      (maddJF X Y Z x2 y2).2.2 * (maddJF X Y Z x2 y2).2.2 * (maddJF X Y Z x2 y2).2.2) := by
  simp only [maddZF, maddJF, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem dblZF_eq (X Y Z : F) :
    dblZF X Y (Z * Z) (Z * Z * Z) = ((dblJF X Y Z).1, (dblJF X Y Z).2.1,
      (dblJF X Y Z).2.2 * (dblJF X Y Z).2.2, (dblJF X Y Z).2.2 * (dblJF X Y Z).2.2 * (dblJF X Y Z).2.2) := by
  simp only [dblZF, dblJF, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end

/-- XYZZ coordinates of `Q`: a Jacobian triple `(X : Y : Z)` of it with `ZZ = Z²`, `ZZZ = Z³`. -/
def InvZ (C : Curve) (X Y ZZ ZZZ : Fe C) (Q : Point C) : Prop :=
  ∃ Z, ZZ = Z * Z ∧ ZZZ = Z * Z * Z ∧ InvJ C X Y Z Q

/-- An affine representative (`Z = 1`) is in XYZZ coordinates with `ZZ = ZZZ = 1`. -/
theorem InvZ.of_rep1 {x y : Fe C} {Q : Point C} (h : Rep C x y 1 Q) : InvZ C x y 1 1 Q :=
  ⟨1, by grind, by grind, InvJ.of_rep01 h (Or.inl rfl)⟩

/-- The mixed addition keeps it, for a point other than `O` and an affine point of the curve
other than it. -/
theorem InvZ.madd (hC : Law C) (ha : AM3 C) {X Y ZZ ZZZ x2 y2 : Fe C} {Q : Point C}
    (hQ : onCurve C Q = true) (hE : onCurve C (.affine x2 y2) = true) (h : InvZ C X Y ZZ ZZZ Q)
    (hQ0 : Q ≠ .infinity) (hne : Q ≠ .affine x2 y2) :
    InvZ C (maddZF X Y ZZ x2 y2 ZZZ).1 (maddZF X Y ZZ x2 y2 ZZZ).2.1 (maddZF X Y ZZ x2 y2 ZZZ).2.2.1
      (maddZF X Y ZZ x2 y2 ZZZ).2.2.2 (Spec.Weierstrass.add Q (.affine x2 y2)) := by
  obtain ⟨Z, rfl, rfl, hJ⟩ := h
  rw [maddZF_eq]
  exact ⟨_, rfl, rfl, InvJ.madd hC ha hQ hE hJ (InvJ.z_ne hJ hQ0) hne⟩

/-- The doubling keeps it. -/
theorem InvZ.dbl (hC : Law C) (ha : AM3 C) {X Y ZZ ZZZ : Fe C} {Q : Point C} (hQ : onCurve C Q = true)
    (h : InvZ C X Y ZZ ZZZ Q) :
    InvZ C (dblZF X Y ZZ ZZZ).1 (dblZF X Y ZZ ZZZ).2.1 (dblZF X Y ZZ ZZZ).2.2.1 (dblZF X Y ZZ ZZZ).2.2.2
      (Spec.Weierstrass.add Q Q) := by
  obtain ⟨Z, rfl, rfl, hJ⟩ := h
  rw [dblZF_eq]
  exact ⟨_, rfl, rfl, InvJ.dbl hC ha hQ hJ⟩

/-- Back in projective coordinates, `(X·ZZZ : Y·ZZ : ZZ·ZZZ)` with `Y = 1` where `Z = 0`:
a representative. -/
theorem InvZ.out (hC : Law C) {X Y ZZ ZZZ : Fe C} {Q : Point C} (h : InvZ C X Y ZZ ZZZ Q) :
    Rep C (X * ZZZ) (if ZZ * ZZZ = 0 then 1 else Y * ZZ) (ZZ * ZZZ) Q := by
  obtain ⟨Z, rfl, rfl, hJ⟩ := h
  by_cases hZ : Z = 0
  · subst hZ
    have hQ : Q = .infinity := InvJ.eq_infinity hJ
    subst hQ
    refine ⟨by grind, ?_, by grind⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd (by grind) h)]
    exact hC.one_ne_zero
  · have hZ5 : Z * Z * (Z * Z * Z) ≠ 0 := hC.mul_ne_zero (hC.mul_ne_zero hZ hZ) (cube_ne_zero hC hZ)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hZ5)]
    rcases hJ with ⟨-, h0⟩ | hJ
    · exact absurd h0 hZ
    cases Q with
    | infinity => exact absurd hJ.2.2 (by grind)
    | affine x y =>
      obtain ⟨-, hX, hY⟩ := hJ
      refine ⟨hZ5, ?_, ?_⟩
      · have : X * Z * (Z * Z) = x * (Z * Z * Z) * (Z * Z) := by rw [hX]
        grind
      · rw [hY]; grind

/-! ## The formulas on numbered slots -/

open VG.Impl.Weierstrass

/-- `maddZ` on numbered slots: the sum's `(X, Y, ZZ)` at `6 … 8` and its `ZZZ` at `5`. -/
def maddZN : List FOp := maddZ ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨11, 12, 13⟩ ⟨14, 15, 16⟩ ⟨6, 7, 8⟩

theorem maddZN_ok : NumOk maddZN := ⟨by decide, by decide, by decide⟩

theorem maddZN_out5 : 5 ∈ maddZN.map FOp.out := by decide

theorem maddZ_eq (S : RcbSlots) (p q o : Pt) : maddZ S p q o = ofN maddZN S p q o := rfl

theorem maddZN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps maddZN e 6, runOps maddZN e 7, runOps maddZN e 8, runOps maddZN e 5) =
      maddZF (e 11) (e 12) (e 13) (e 14) (e 15) (e 16) := rfl

/-- `dblZ` on numbered slots. -/
def dblZN : List FOp := dblZ ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨11, 12, 13⟩ ⟨14, 15, 16⟩ ⟨6, 7, 8⟩

theorem dblZN_ok : NumOk dblZN := ⟨by decide, by decide, by decide⟩

theorem dblZN_out5 : 5 ∈ dblZN.map FOp.out := by decide

theorem dblZ_eq (S : RcbSlots) (p q o : Pt) : dblZ S p q o = ofN dblZN S p q o := rfl

theorem dblZN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps dblZN e 6, runOps dblZN e 7, runOps dblZN e 8, runOps dblZN e 5) =
      dblZF (e 11) (e 12) (e 13) (e 16) := rfl

end VG.Proof.Weierstrass
