module

public import VerifiedGarbage.Impl.Weierstrass.CombForm
public import VerifiedGarbage.Proof.Weierstrass.Env
public import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Proof.Weierstrass.Rcb0

/-!
# The additions of a signed comb add

Each `CombForm` is a formula on numbered slots (`formN`, `ops_eq`, as
`ofN_ok` takes them) which, on what the form needs of the curve (`FormOk`)
and with `S.b3` holding `CombForm.b3`, maps representatives of two points
of the curve, the second's `Z` one for an affine addition, to one of their
sum (`formN_rep`). Algorithm 2, the mixed addition for any `a`, is
Algorithm 1 with `Z₂ = 1` (`rcbAddm_eq`).
-/

-- separate module: what every architecture's signed comb proves its additions by, which
-- `Rcb0.lean`'s and `Law3.lean`'s importers do not need.

@[expose] public section

namespace VG.Proof.Weierstrass

open VG.Impl.Weierstrass Spec.Weierstrass

section Ring

variable {F : Type _} [Lean.Grind.CommRing F]

/-- Algorithm 2 (the second point `(X₂ : Y₂ : 1)`), in its stated order,
with `3b`. -/
def rcbAddm (a b3 X1 Y1 Z1 X2 Y2 : F) : F × F × F :=
  let t0 := X1 * X2; let t1 := Y1 * Y2; let t3 := X2 + Y2; let t4 := X1 + Y1; let t3 := t3 * t4
  let t4 := t0 + t1; let t3 := t3 - t4; let t4 := X2 * Z1; let t4 := t4 + X1; let t5 := Y2 * Z1
  let t5 := t5 + Y1; let Z3 := a * t4; let X3 := b3 * Z1; let Z3 := X3 + Z3; let X3 := t1 - Z3
  let Z3 := t1 + Z3; let Y3 := X3 * Z3; let t1 := t0 + t0; let t1 := t1 + t0; let t2 := a * Z1
  let t4 := b3 * t4; let t1 := t1 + t2; let t2 := t0 - t2; let t2 := a * t2; let t4 := t4 + t2
  let t0 := t1 * t4; let Y3 := Y3 + t0; let t0 := t5 * t4; let X3 := t3 * X3; let X3 := X3 - t0
  let t0 := t3 * t1; let Z3 := t5 * Z3; let Z3 := Z3 + t0
  (X3, Y3, Z3)

/-- Algorithm 2 is Algorithm 1 with `Z₂ = 1`. -/
theorem rcbAddm_eq (a b3 X1 Y1 Z1 X2 Y2 : F) :
    rcbAddm a b3 X1 Y1 Z1 X2 Y2 = rcbAdd a b3 X1 Y1 Z1 X2 Y2 1 := by
  simp only [rcbAddm, rcbAdd, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

end Ring

/-- Algorithm 2 on numbered slots (`Q`'s `Z`, `16`, not read). -/
def rcbmN : List FOp := rcbm ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨11, 12, 13⟩ ⟨14, 15, 16⟩ ⟨6, 7, 8⟩

theorem rcbmN_ok : NumOk rcbmN := ⟨by decide, by decide, by decide⟩

theorem rcbmN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps rcbmN e 6, runOps rcbmN e 7, runOps rcbmN e 8) =
      rcbAddm (e 9) (e 10) (e 11) (e 12) (e 13) (e 14) (e 15) := rfl

/-- The form on numbered slots. -/
def formN : CombForm → Bool → List FOp
  | .gen, true => rcbmN
  | .gen, false => rcbN
  | .m3, true => rcb3mN
  | .m3, false => rcb3N
  | .m0, true => rcb0mN
  | .m0, false => rcbN

theorem formN_ok (f : CombForm) (aff : Bool) : NumOk (formN f aff) := by
  cases f
  · cases aff
    · exact rcbN_ok
    · exact rcbmN_ok
  · cases aff
    · exact rcb3N_ok
    · exact rcb3mN_ok
  · cases aff
    · exact rcbN_ok
    · exact rcb0mN_ok

theorem ops_eq (f : CombForm) (aff : Bool) (S : RcbSlots) (p q o : Pt) :
    f.ops aff S p q o = ofN (formN f aff) S p q o := by
  cases f <;> cases aff <;> rfl

/-- What the form needs of the curve: nothing, `a = -3`, or `a = 0`. -/
def FormOk (C : Curve) : CombForm → Prop
  | .gen => True
  | .m3 => AM3 C
  | .m0 => (Fin.ofNat C.p C.a : Fe C) = 0

/-- The form of the curve's `a` (`CombForm.ofA`) is one it may use. -/
theorem formOk_ofA (C : Curve) : FormOk C (CombForm.ofA C.p C.a) := by
  unfold CombForm.ofA
  by_cases h0 : C.a = 0
  · simp only [h0, ↓reduceIte]
    show (Fin.ofNat C.p C.a : Fe C) = 0
    rw [h0]; rfl
  · by_cases h3 : C.a + 3 = C.p
    · simp only [h0, h3, ↓reduceIte]
      show (Fin.ofNat C.p C.a : Fe C) = -3
      apply Fin.ext
      have hp : 3 < C.p := by omega
      have e3 : ((3 : Fe C) : Nat) = 3 := Nat.mod_eq_of_lt hp
      rw [Fin.val_ofNat, Fin.val_neg, e3, Nat.mod_eq_of_lt (show C.a < C.p by omega)]
      split
      · rename_i h
        have h' := congrArg Fin.val h
        rw [e3, Fin.val_zero] at h'
        exact absurd h' (by decide)
      · omega
    · simp only [h0, h3, ↓reduceIte]
      trivial

variable {C : Curve}

/-- The form adds: on what it needs of the curve, with `a` in slot `9`,
`CombForm.b3` in slot `10`, and for an affine addition a second point whose
`Z` is one. -/
theorem formN_rep (hC : Law C) {f : CombForm} {aff : Bool} (hf : FormOk C f) {e : Nat → Fe C}
    {P Q : Point C} (hP : onCurve C P = true) (hQ : onCurve C Q = true)
    (ha : e 9 = Fin.ofNat C.p C.a) (hb : e 10 = Fin.ofNat C.p (f.b3 C.b))
    (hz : aff = true → e 16 = 1)
    (h1 : Rep C (e 11) (e 12) (e 13) P) (h2 : Rep C (e 14) (e 15) (e 16) Q) :
    Rep C (runOps (formN f aff) e 6) (runOps (formN f aff) e 7) (runOps (formN f aff) e 8)
      (Spec.Weierstrass.add P Q) := by
  cases f with
  | gen =>
    cases aff with
    | false =>
      refine Rep.add hC hP hQ h1 h2 ?_
      rw [← ha, ← (show e 10 = Fin.ofNat C.p (3 * C.b) from hb)]
      exact (rcbN_run e).symm
    | true =>
      refine Rep.add hC hP hQ h1 (hz rfl ▸ h2) ?_
      rw [← ha, ← (show e 10 = Fin.ofNat C.p (3 * C.b) from hb), ← rcbAddm_eq]
      exact (rcbmN_run e).symm
  | m3 =>
    cases aff with
    | false => exact hC.add3 hf hP hQ h1 h2 (by rw [← (show e 10 = Fin.ofNat C.p C.b from hb)]; exact (rcb3N_run e).symm)
    | true =>
      refine hC.add3m hf hP hQ h1 (hz rfl ▸ h2) ?_
      rw [← (show e 10 = Fin.ofNat C.p C.b from hb)]; exact (rcb3mN_run e).symm
  | m0 =>
    cases aff with
    | false =>
      refine Rep.add hC hP hQ h1 h2 ?_
      rw [← ha, ← (show e 10 = Fin.ofNat C.p (3 * C.b) from hb)]
      exact (rcbN_run e).symm
    | true =>
      refine Rep.add hC hP hQ h1 (hz rfl ▸ h2) ?_
      rw [show (Fin.ofNat C.p C.a : Fe C) = 0 from hf, ← (show e 10 = Fin.ofNat C.p (3 * C.b) from hb),
        ← rcbAdd0m_eq]
      exact (rcb0mN_run e).symm

end VG.Proof.Weierstrass
