module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombA
public import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
public import VerifiedGarbage.Proof.Weierstrass.HambDown
public import VerifiedGarbage.Proof.Weierstrass.XyzzIP
public import VerifiedGarbage.Proof.Weierstrass.XyzzM3IP
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.Arm.Loop
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Framework.Arm.Syms

/-!
# Hamburg's signed comb with one accumulator and no tail, on 32-bit ARM

`combS` (`Impl/Weierstrass/Arm/TCombH.lean`): two rounds, each round's combs
from the top down, into the point functions' `P` in Jacobian coordinates
(`SInv`): the first entry loaded, every other added in place by the incomplete
mixed addition, `P` doubled between the rounds, then to homogeneous
coordinates and `R = P`. For `2^N < 2 n` (`HSafe2`), every addition is of
points neither `O` nor equal (`hamb2_r1`, `hamb2_r0`) but the last, which is
when `n ∤ hHi 0 - 2 d` for the last comb's digit `d` (`hamb2_last`); with
`R` holds `jtoh` of a Jacobian triple of `[hHi 0]P` (`OAt`, `combS_ok`), whose
`Y` the caller sets where `Z = 0` (`rep_of_invJ`). Whatever the scalar, `R`'s
words are reduced: the caller sets the result where `SGood` fails.
-/

-- separate module: the comb's code, on any layout and curve, apart from the ECDSA
-- generator's slots, scalar and fixes (`Proof/Ecdsa/Arm/HCombS.lean`), as `TCombA` is.

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.TCombS

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.X25519.Arm
open VG.Proof.Weierstrass.Arm.Point VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH
open VG.Proof.Weierstrass.Arm.TCombA
open Spec.Weierstrass

/-- What the comb of two rounds needs of the curve: `a = -3`, `[n]G = O`, `n`
prime and odd, and `2^N < 2 n` for its `N = 2 w J` bits. -/
structure HSafe2 (C : Curve) (J w : Nat) : Prop where
  am3 : AM3 C
  nG : mul C.n (G C) = .infinity
  n0 : 0 < C.n
  cop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1
  odd : C.n % 2 = 1
  bound : 2 ^ (J * w * 2) < 2 * C.n

/-- The scalars whose `[k]G` the comb gives: its last addition is of distinct
points. -/
def SGood (C : Curve) (B w J : Nat) : Prop :=
  ¬ (C.n : Int) ∣ (hHi B w 2 J 0 - 2 * hDig B w 2 0 0)

/-- `(x, y, z)` is `c (X Z, Y, Z³)` for a Jacobian triple `(X, Y, Z)` of `A`
and a `c` not zero where `Z` is not: it stands for `A` once `y` is a nonzero
where `z = 0` (`rep_of_jout`). -/
def JOut (C : Curve) (x y z : Fe C) (A : Point C) : Prop :=
  ∃ X Y Z c : Fe C, InvJ C X Y Z A ∧ (Z ≠ 0 → c ≠ 0) ∧ x = c * (X * Z) ∧ y = c * Y ∧ z = c * (Z * Z * Z)

/-- A point holds `jtoh` of a Jacobian triple of `A`: `(X Z, Y, Z³)`, which
stands for `A` (`OAt.rep`) once `Y` is a nonzero where `Z = 0`, as for `A = O`. -/
def OAt (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (p : Pt) (A : Point C) : Prop :=
  PLt K C base s.mem p ∧ JOut C (tmv C K.L.M.n base s p.x) (tmv C K.L.M.n base s p.y) (tmv C K.L.M.n base s p.z) A

theorem OAt.congr {K : TCombCfg} {C : Curve} {base : Addr} {s t : State} {p p' : Pt} {A : Point C}
    (e : PV K t.mem base p = PV K s.mem base p') (h : OAt K C base s p' A) : OAt K C base t p A := by
  refine ⟨h.1.congr e, ?_⟩
  simp only [PV, Prod.mk.injEq] at e
  obtain ⟨ex, ey, ez⟩ := e
  show JOut C (toM _ _ _) (toM _ _ _) (toM _ _ _) A
  rw [ex, ey, ez]
  exact h.2

/-- `(X Z, Y', Z³)` stands for `A`, for `Y' = Y` where `Z³ ≠ 0`, and a nonzero where it is. -/
theorem rep_of_invJ {C : Curve} (hC : Law C) {X Y Z Y' : Fe C} {A : Point C} (h : InvJ C X Y Z A)
    (hY : Z * Z * Z = 0 → Y' ≠ 0) (hY' : Z * Z * Z ≠ 0 → Y' = Y) : Rep C (X * Z) Y' (Z * Z * Z) A := by
  by_cases hZ : Z = 0
  · subst hZ
    have hA : A = .infinity := InvJ.eq_infinity h
    subst hA
    exact ⟨by grind, hY (by grind), by grind⟩
  · rw [hY' (cube_ne_zero hC hZ)]
    rcases h with ⟨-, h0⟩ | h
    · exact absurd h0 hZ
    · exact h

/-- `JOut` stands for `A`, with `y` replaced by a nonzero where `z = 0`. -/
theorem rep_of_jout {C : Curve} (hC : Law C) {x y z Y' : Fe C} {A : Point C} (h : JOut C x y z A)
    (hY : z = 0 → Y' ≠ 0) (hY' : z ≠ 0 → Y' = y) : Rep C x Y' z A := by
  obtain ⟨X, Y, Z, c, hJ, hc, rfl, rfl, rfl⟩ := h
  by_cases hZ : Z = 0
  · subst hZ
    have hA : A = .infinity := InvJ.eq_infinity hJ
    subst hA
    exact ⟨by grind, hY (by grind), by grind⟩
  · obtain hc0 := hc hZ
    obtain hz : c * (Z * Z * Z) ≠ 0 := hC.mul_ne_zero hc0 (cube_ne_zero hC hZ)
    rw [hY' hz]
    rcases hJ with ⟨-, h0⟩ | hJ
    · exact absurd h0 hZ
    · cases A with
      | infinity => exact absurd hJ.2.2 (cube_ne_zero hC hZ)
      | affine x0 y0 =>
        obtain ⟨-, hx, hy⟩ := hJ
        exact ⟨hz, by rw [hx]; grind, by rw [hy]; grind⟩

section
variable {C : Curve} {J w : Nat}

/-- Distinct multiples, from `n ∤ a - b`. -/
theorem zmul_ne_of {P : Point C} (hC : Law C) (hP : onCurve C P = true) (h2 : Spec.Weierstrass.add P P = G C)
    (hS : HSafe2 C J w) {a b : Int} (h : ¬ (C.n : Int) ∣ a - b) : zmul a P ≠ zmul b P := fun e =>
  h (hC.zmul_dvd_half hP h2 hS.nG hS.n0 hS.cop e)

/-- Not `O`, from `n ∤ a`. -/
theorem zmul_ne_inf_of {P : Point C} (hC : Law C) (hP : onCurve C P = true) (h2 : Spec.Weierstrass.add P P = G C)
    (hS : HSafe2 C J w) {a : Int} (h : ¬ (C.n : Int) ∣ a) : zmul a P ≠ .infinity := by
  intro e
  refine zmul_ne_of hC hP h2 hS (a := a) (b := 0) (by rw [Int.sub_zero]; exact h) ?_
  rw [e]
  show _ = (if (0 : Int) ≤ 0 then mul (0 : Int).toNat P else _)
  rw [ite_eq_left (Int.le_refl 0)]
  show _ = mul 0 P
  rw [Spec.Weierstrass.mul]; simp

end

/-! ## The point functions, where the accumulator's value may be lost -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- `P = P + Q` in place: `P`'s words reduced, and its value where `g` makes
the addition exact. -/
theorem jmaddPG_ok (h : HConfigR K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C} {g : Prop}
    (hA : onCurve C A = true) (hE : onCurve C E = true) (lp : PLt K C base s.mem K.P)
    (jp : g → JAt K C base s K.P A) (qa : QAt K C base s E) (hsafe : g → A ≠ .infinity ∧ A ≠ E) :
    WP isa (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ (g → JAt K C base t K.P (Spec.Weierstrass.add A E)) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jmadd" jmaddP_okW
    (bounds8 h iv lp qa.1.1)) fun t ⟨kt, ut, rt, qt, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [jmaddIP, sId, pId, qId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  refine ⟨kt, ut, rt, qt, lt, fun hg => ⟨lt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := jmaddIP_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_P0, r.1] at e3
  rw [eb_P1, r.2.1] at e4
  rw [eb_P2, r.2.2] at e5
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e3, e4, e5, eb_P0, eb_P1, eb_P2, eb_Q0 h.qBase, eb_Q1 h.qBase]
  obtain eE := entry_affine hC qa.2.2 qa.1.2
  subst eE
  obtain ⟨hA0, hne⟩ := hsafe hg
  exact InvJ.madd hC ha3 hA hE (jp hg).2 (invJ_z_ne (jp hg).2 hA0) hne

/-- `P = 2 P` in place: `P`'s words reduced, and its value where `g`. -/
theorem dblPG_ok (h : HConfigR K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} {g : Prop} (hA : onCurve C A = true)
    (lp : PLt K C base s.mem K.P) (jp : g → JAt K C base s K.P A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "jdbl" (dblJMulT sId pId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ (g → JAt K C base t K.P (Spec.Weierstrass.add A A)) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jdbl" dblP_okW
    (bounds8 h iv lp lq)) fun t ⟨kt, ut, rt, qt, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [dblJMulT, sId, pId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  refine ⟨kt, ut, rt, qt, lt, fun hg => ⟨lt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := dblP_run (Eb K.L.M.n C.p false s.mem base)
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_P0, ← eb_P1, ← eb_P2, e3, e4, e5]
  refine InvJ.dbl' hC ha3 hA ?_ r
  rw [eb_P0, eb_P1, eb_P2]
  exact (jp hg).2

/-- `P` to homogeneous coordinates in place: its words reduced, and its value
where `g` (for `A` not `O`). -/
theorem tohPG_ok (h : HConfigR K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} {g : Prop}
    (lp : PLt K C base s.mem K.P) (jp : g → JAt K C base s K.P A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "jtoh" (jtohIP sId pId) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧ PLt K C base t.mem K.P ∧ (g → OAt K C base t K.P A) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "jtoh" tohP_okW
    (bounds8 h iv lp lq)) fun t ⟨kt, ut, _, _, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [jtohIP, sId, pId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  refine ⟨kt, ut, lt, fun hg => ⟨lt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := tohP_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  refine ⟨_, _, _, 1, (jp hg).2, fun _ => hC.one_ne_zero, ?_, ?_, ?_⟩ <;> show toM _ _ _ = _ <;>
    rw [Lean.Grind.Semiring.one_mul]
  · rw [← eb_P0, e3, r.1, eb_P0, eb_P2]
  · rw [← eb_P1, e4, r.2.1, eb_P1]
  · rw [← eb_P2, e5, r.2.2, eb_P2]

end

/-! ## The accumulator in XYZZ coordinates, its `ZZZ` in `O`'s `z` -/

/-- What the XYZZ point functions read: `O`'s `z` (the accumulator's `ZZZ`),
`P`, `Q`, `a` and `3b`. -/
def rIdsZ : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem zmaddP_okW : OpsOkW rIdsZ (maddZIP sId pId qId 2) := ⟨by decide, by decide, by decide, by decide⟩
theorem zdblP_okW : OpsOkW rIdsZ (dblZAIP sId pId 2) := ⟨by decide, by decide, by decide, by decide⟩
theorem ztohP_okW : OpsOkW rIdsZ (ztohIP pId 2) := ⟨by decide, by decide, by decide, by decide⟩
theorem zdbl3P_okW : OpsOkW rIdsZ (dblZM3IP sId pId 2) := ⟨by decide, by decide, by decide, by decide⟩

theorem zdbl3P_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (dblZM3IP sId pId 2) E 3, runOps (dblZM3IP sId pId 2) E 4,
      runOps (dblZM3IP sId pId 2) E 5, runOps (dblZM3IP sId pId 2) E 2) =
      dblZF (E 3) (E 4) (E 5) (E 2) :=
  dblZM3IP_run sId pId 2 E (by decide)

theorem zmaddP_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (maddZIP sId pId qId 2) E 3, runOps (maddZIP sId pId qId 2) E 4,
      runOps (maddZIP sId pId qId 2) E 5, runOps (maddZIP sId pId qId 2) E 2) =
      maddZF (E 3) (E 4) (E 5) (E 6) (E 7) (E 2) :=
  maddZIP_run sId pId qId 2 E (by decide)

theorem zdblP_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (dblZAIP sId pId 2) E 3, runOps (dblZAIP sId pId 2) E 4,
      runOps (dblZAIP sId pId 2) E 5, runOps (dblZAIP sId pId 2) E 2) =
      dblZFA (E 9) (E 3) (E 4) (E 5) (E 2) :=
  dblZAIP_run sId pId 2 E (by decide)

theorem ztohP_run {F : Type _} [Lean.Grind.CommRing F] (E : Nat → F) :
    (runOps (ztohIP pId 2) E 3, runOps (ztohIP pId 2) E 4, runOps (ztohIP pId 2) E 5) =
      (E 3 * E 2, E 4 * E 5, E 5 * E 2) :=
  ztohIP_run pId 2 E (by decide)

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat} {base : Addr}

/-- The accumulator in `P` in XYZZ coordinates, its `ZZZ` in `O`'s `z`: their
words reduced, and `(X, Y, ZZ, ZZZ)` for `A`. -/
def ZAt (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (A : Point C) : Prop :=
  PLt K C base s.mem K.P ∧ wordsVal s.mem base K.O.z K.L.M.n < C.p ∧
  InvZ C (tmv C K.L.M.n base s K.P.x) (tmv C K.L.M.n base s K.P.y) (tmv C K.L.M.n base s K.P.z)
    (tmv C K.L.M.n base s K.O.z) A

/-- The accumulator for `A`: in XYZZ coordinates for `xyzz`, else Jacobian. -/
def AccAt (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (A : Point C) : Prop :=
  (K.xyzz = true → ZAt K C base s A) ∧ (K.xyzz = false → JAt K C base s K.P A)

/-- For `xyzz`, the accumulator's `ZZZ` reduced. -/
def ZLt (K : TCombCfg) (C : Curve) (base : Addr) (m : Mem) : Prop :=
  K.xyzz = true → wordsVal m base K.O.z K.L.M.n < C.p

theorem ZAt.congr {s t : State} {A : Point C} (e : PV K t.mem base K.P = PV K s.mem base K.P)
    (ez : wordsVal t.mem base K.O.z K.L.M.n = wordsVal s.mem base K.O.z K.L.M.n) (h : ZAt K C base s A) :
    ZAt K C base t A := by
  refine ⟨h.1.congr e, by rw [ez]; exact h.2.1, ?_⟩
  simp only [PV, Prod.mk.injEq] at e
  obtain ⟨ex, ey, ez'⟩ := e
  show InvZ C (toM _ _ _) (toM _ _ _) (toM _ _ _) (toM _ _ _) A
  rw [ex, ey, ez', ez]
  exact h.2.2

theorem AccAt.congr {s t : State} {A : Point C} (e : PV K t.mem base K.P = PV K s.mem base K.P)
    (ez : wordsVal t.mem base K.O.z K.L.M.n = wordsVal s.mem base K.O.z K.L.M.n) (h : AccAt K C base s A) :
    AccAt K C base t A :=
  ⟨fun hx => (h.1 hx).congr e ez, fun hx => (h.2 hx).congr e⟩

theorem ZLt.congr {m m' : Mem} (ez : wordsVal m' base K.O.z K.L.M.n = wordsVal m base K.O.z K.L.M.n)
    (h : ZLt K C base m) : ZLt K C base m' := fun hx => by rw [ez]; exact h hx

/-- The bounds an XYZZ call reads. -/
theorem boundsZ (h : HConfigR K C P tbl st hb) {s : State} {T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) (lp : PLt K C base s.mem K.P) (lq : PLt K C base s.mem K.Q)
    (lz : wordsVal s.mem base K.O.z K.L.M.n < C.p) :
    ∀ x ∈ rIdsZ, wordsVal s.mem base (enc K.L.M.n false x) K.L.M.n < C.p := by
  intro x hx
  by_cases h2 : x = 2
  · subst h2; rw [enc_2]; exact lz
  · exact bounds8 h iv lp lq x (by
      simp only [rIdsZ, rIds, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      omega_using [hx, h2])

/-- `(P, ZZZ) = (P, ZZZ) + Q` in place, on any curve: words reduced, and its
value where `g` makes the addition exact (`InvZ.maddAny`). -/
theorem zmaddPG_ok (h : HConfigR K C P tbl st hb) (hC : Law C) {s : State} {T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C} {g : Prop}
    (hA : onCurve C A = true) (hE : onCurve C E = true) (lp : PLt K C base s.mem K.P)
    (lz : wordsVal s.mem base K.O.z K.L.M.n < C.p)
    (jp : g → ZAt K C base s A) (qa : QAt K C base s E) (hsafe : g → A ≠ .infinity ∧ A ≠ E) :
    WP isa (opsCall K.F "zmadd" (maddZIP sId pId qId 2) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ wordsVal t.mem base K.O.z K.L.M.n < C.p ∧
      (g → ZAt K C base t (Spec.Weierstrass.add A E)) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "zmadd" zmaddP_okW
    (boundsZ h iv lp qa.1.1 lz)) fun t ⟨kt, ut, rt, qt, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [maddZIP, sId, pId, qId, validAfter, FOp.out, rIdsZ, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  obtain v2 := vt 2 (by decide) (by decide)
  obtain lzt : wordsVal t.mem base K.O.z K.L.M.n < C.p := by have := v2.1; rw [enc_2] at this; exact this
  refine ⟨kt, ut, rt, qt, lt, lzt, fun hg => ⟨lt, lzt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain e2 := v2.2
  obtain r := zmaddP_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_P0, r.1] at e3
  rw [eb_P1, r.2.1] at e4
  rw [eb_P2, r.2.2.1] at e5
  rw [eb_O2, r.2.2.2] at e2
  show InvZ C (toM _ _ _) (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e3, e4, e5, e2, eb_P0, eb_P1, eb_P2, eb_O2, eb_Q0 h.qBase, eb_Q1 h.qBase]
  obtain eE := entry_affine hC qa.2.2 qa.1.2
  subst eE
  obtain ⟨hA0, hne⟩ := hsafe hg
  exact InvZ.maddAny hC hA hE (jp hg).2.2 hA0 hne

/-- `(P, ZZZ) = 2 (P, ZZZ)` in place, on any curve (`InvZ.dblAny`). -/
theorem zdblPG_ok (h : HConfigR K C P tbl st hb) (hC : Law C) {s : State} {T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} {g : Prop} (hA : onCurve C A = true)
    (lp : PLt K C base s.mem K.P) (lz : wordsVal s.mem base K.O.z K.L.M.n < C.p)
    (jp : g → ZAt K C base s A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "zdbla" (dblZAIP sId pId 2) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ wordsVal t.mem base K.O.z K.L.M.n < C.p ∧
      (g → ZAt K C base t (Spec.Weierstrass.add A A)) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "zdbla" zdblP_okW
    (boundsZ h iv lp lq lz)) fun t ⟨kt, ut, rt, qt, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [dblZAIP, sId, pId, validAfter, FOp.out, rIdsZ, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  obtain v2 := vt 2 (by decide) (by decide)
  obtain lzt : wordsVal t.mem base K.O.z K.L.M.n < C.p := by have := v2.1; rw [enc_2] at this; exact this
  refine ⟨kt, ut, rt, qt, lt, lzt, fun hg => ⟨lt, lzt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain e2 := v2.2
  obtain r := zdblP_run (Eb K.L.M.n C.p false s.mem base)
  obtain ea : Eb K.L.M.n C.p false s.mem base 9 = Fin.ofNat C.p C.a := by
    rw [Eb, enc_9, iv.coeffA, toM_mont h.unit]
  rw [ea, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_P0, r.1] at e3
  rw [eb_P1, r.2.1] at e4
  rw [eb_P2, r.2.2.1] at e5
  rw [eb_O2, r.2.2.2] at e2
  show InvZ C (toM _ _ _) (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e3, e4, e5, e2, eb_P0, eb_P1, eb_P2, eb_O2]
  exact InvZ.dblAny hC hA (jp hg).2.2

/-- `(P, ZZZ) = 2 (P, ZZZ)` in place, for `a = -3` (`InvZ.dbl`). -/
theorem zdbl3PG_ok (h : HConfigR K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} {g : Prop} (hA : onCurve C A = true)
    (lp : PLt K C base s.mem K.P) (lz : wordsVal s.mem base K.O.z K.L.M.n < C.p)
    (jp : g → ZAt K C base s A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "zdbl" (dblZM3IP sId pId 2) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ wordsVal t.mem base K.O.z K.L.M.n < C.p ∧
      (g → ZAt K C base t (Spec.Weierstrass.add A A)) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "zdbl" zdbl3P_okW
    (boundsZ h iv lp lq lz)) fun t ⟨kt, ut, rt, qt, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [dblZM3IP, sId, pId, validAfter, FOp.out, rIdsZ, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  obtain v2 := vt 2 (by decide) (by decide)
  obtain lzt : wordsVal t.mem base K.O.z K.L.M.n < C.p := by have := v2.1; rw [enc_2] at this; exact this
  refine ⟨kt, ut, rt, qt, lt, lzt, fun hg => ⟨lt, lzt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain e2 := v2.2
  obtain r := zdbl3P_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_P0, r.1] at e3
  rw [eb_P1, r.2.1] at e4
  rw [eb_P2, r.2.2.1] at e5
  rw [eb_O2, r.2.2.2] at e2
  show InvZ C (toM _ _ _) (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e3, e4, e5, e2, eb_P0, eb_P1, eb_P2, eb_O2]
  exact InvZ.dbl hC ha3 hA (jp hg).2.2

/-- `P` to homogeneous coordinates in place, `(X ZZZ, Y ZZ, ZZ ZZZ)`: its
words reduced, and where `g`, `Z²` times `jtoh` of a Jacobian triple of `A`. -/
theorem ztohPG_ok (h : HConfigR K C P tbl st hb) (hC : Law C) {s : State} {T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} {g : Prop}
    (lp : PLt K C base s.mem K.P) (lz : wordsVal s.mem base K.O.z K.L.M.n < C.p)
    (jp : g → ZAt K C base s A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "ztoh" (ztohIP pId 2) K.u) s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧ PLt K C base t.mem K.P ∧ (g → OAt K C base t K.P A) := by
  refine WP.mono (callW4_ok h.layout h.qBase iv.scr iv.far h.fieldM h.fieldK h.modulus "ztoh" ztohP_okW
    (boundsZ h iv lp lq lz)) fun t ⟨kt, ut, _, _, _, _, vt⟩ => ?_
  obtain lt : PLt K C base t.mem K.P := pLt_of fun j h1 h2 => (vt j h2 (by
    simp only [ztohIP, pId, validAfter, FOp.out, rIdsZ, List.mem_cons, List.not_mem_nil, or_false]
    omega_using [h1, h2])).1
  refine ⟨kt, ut, lt, fun hg => ⟨lt, ?_⟩⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := ztohP_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  obtain ⟨Z, hZZ, hZZZ, hJ⟩ := (jp hg).2.2
  refine ⟨_, _, Z, Z * Z, hJ, fun hZ => hC.mul_ne_zero hZ hZ, ?_, ?_, ?_⟩ <;> show toM _ _ _ = _
  · rw [← eb_P0, e3, r.1, eb_P0, eb_O2]
    show tmv C K.L.M.n base s K.P.x * tmv C K.L.M.n base s K.O.z = _
    rw [hZZZ]; grind
  · rw [← eb_P1, e4, r.2.1, eb_P1, eb_P2]
    show tmv C K.L.M.n base s K.P.y * tmv C K.L.M.n base s K.P.z = _
    rw [hZZ]; grind
  · rw [← eb_P2, e5, r.2.2, eb_P2, eb_O2]
    show tmv C K.L.M.n base s K.P.z * tmv C K.L.M.n base s K.O.z = _
    rw [hZZ, hZZZ]

end

/-! ## The accumulator, by `xyzz` -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat} {base : Addr}

/-- `O`'s `z` and `Q`'s, and `P`'s slots, as numbers. -/
theorem zslot_nums (h : HConfigR K C P tbl st hb) :
    K.O.z = Impl.Weierstrass.Point.oAt K.L.M.n + 16 * K.L.M.n ∧
    K.P.x = Impl.Weierstrass.Point.oAt K.L.M.n + 24 * K.L.M.n ∧
    K.P.y = Impl.Weierstrass.Point.oAt K.L.M.n + 32 * K.L.M.n ∧
    K.P.z = Impl.Weierstrass.Point.oAt K.L.M.n + 40 * K.L.M.n ∧
    K.Q.x = Impl.Weierstrass.Point.oAt K.L.M.n + 48 * K.L.M.n ∧
    K.Q.y = Impl.Weierstrass.Point.oAt K.L.M.n + 56 * K.L.M.n ∧
    K.Q.z = Impl.Weierstrass.Point.oAt K.L.M.n + 64 * K.L.M.n ∧
    Impl.Weierstrass.Point.oAt K.L.M.n + 72 * K.L.M.n ≤ 4096 := by
  obtain ⟨h1, h2, he, hb3, ha, hq, hp, ho, -⟩ := lay_nums h.layout.n3 h.layout.n6
  simp only [TCombCfg.O, TCombCfg.P, TCombCfg.Q, ptAt, h.qBase, he]
  omega_using [h1, h2, he, hb3, ha, hq, hp, ho]

/-- `A = Q`, an affine entry: `Q` kept, the accumulator holds `E`. -/
theorem accLoad_ok (h : HConfigR K C P tbl st hb) {s : State} (hs : Scr s base 4096) {E : Point C}
    (qa : QAt K C base s E) :
    WP isa (.block K.accLoad) s fun t => Rest [.r4] s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PLt K C base t.mem K.P ∧ ZLt K C base t.mem ∧
      AccAt K C base t E := by
  unfold TCombCfg.accLoad
  cases hx : K.xyzz
  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    refine WP.mono (copy4_ok h.layout h.qBase hs .p .q) fun t ⟨kt, ut, ct⟩ =>
      ⟨kt, ut, ct .q, qa.1.1.congr (ct .p), fun e => absurd (hx.symm.trans e) (by decide),
        fun e => absurd (hx.symm.trans e) (by decide), fun _ => qa.jat.congr (ct .p)⟩
  · simp only [↓reduceIte]
    rw [WP.block_append_iff]
    have nw := hs.nowrap
    obtain ⟨oz, px, py, pz, qx, qy, qz, hO⟩ := zslot_nums h
    refine WP.mono (copy4_ok h.layout h.qBase hs .p .q) fun u ⟨ku, uu, cu⟩ => ?_
    refine WP.mono (copy_ok (2 * K.L.M.n) (hs.of_rest ku (by decide)) (o := K.O.z) (a := K.Q.z)
      (by omega_using [oz, hO]) (by omega_using [qz, hO]) (.inl (by omega_using [oz, qz])))
      fun t ⟨vt, kt, ot⟩ => ?_
    obtain wz : wordsVal t.mem base K.O.z K.L.M.n = wordsVal s.mem base K.Q.z K.L.M.n := by
      rw [wordsVal_eq_val32, vt, ← wordsVal_eq_val32]
      exact congrArg (·.2.2) (cu .q)
    obtain keep : ∀ x, (x + 8 * K.L.M.n ≤ K.O.z ∨ K.O.z + 8 * K.L.M.n ≤ x) → x + 8 * K.L.M.n ≤ 4096 →
        wordsVal t.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n := fun x hx' hx4 =>
      ot.wordsVal (by omega_using [hx']) (by omega_using [hx4, nw])
    obtain ep : PV K t.mem base K.P = PV K s.mem base K.Q := (PV.of_words fun x hx' => keep x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl <;> omega_using [oz, px, py, pz]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl <;> omega_using [hO, px, py, pz])).trans (cu .p)
    obtain eq : PV K t.mem base K.Q = PV K s.mem base K.Q := (PV.of_words fun x hx' => keep x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl <;> omega_using [oz, qx, qy, qz]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl <;> omega_using [hO, qx, qy, qz])).trans (cu .q)
    obtain lq := qa.1.1
    simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lq
    obtain lz : wordsVal t.mem base K.O.z K.L.M.n < C.p := by rw [wz]; exact lq.2.2
    refine ⟨(ku.mono (by simp)).trans kt, unch_lw uu ((Outside.unch ot).cover fun w hw => ?_), eq,
      qa.1.1.congr ep, fun _ => lz, fun _ => ⟨qa.1.1.congr ep, lz, ?_⟩, fun e => absurd (hx.symm.trans e) (by decide)⟩
    · rw [List.mem_singleton] at hw; subst hw
      exact ⟨(Impl.Weierstrass.Point.oAt K.L.M.n, 72 * K.L.M.n), by simp [loopWrites],
        by dsimp only; omega_using [oz], by dsimp only; omega_using [oz]⟩
    · simp only [PV, Prod.mk.injEq] at ep
      obtain ⟨ex, ey, ez⟩ := ep
      obtain r := qa.2.2
      obtain z1 := qa.1.2
      show InvZ C (toM _ _ _) (toM _ _ _) (toM _ _ _) (toM _ _ _) E
      rw [ex, ey, ez, wz]
      change InvZ C (tmv C K.L.M.n base s K.Q.x) (tmv C K.L.M.n base s K.Q.y) (tmv C K.L.M.n base s K.Q.z)
        (tmv C K.L.M.n base s K.Q.z) E
      rw [z1] at r ⊢
      exact InvZ.of_rep1 r

/-- `A = A + Q` in place, for `a = -3`: words reduced, and the sum where `g`
makes it exact. -/
theorem accAdd3_ok (h : HConfigR K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C} {g : Prop}
    (hA : onCurve C A = true) (hE : onCurve C E = true) (lp : PLt K C base s.mem K.P) (lz : ZLt K C base s.mem)
    (jp : g → AccAt K C base s A) (qa : QAt K C base s E) (hsafe : g → A ≠ .infinity ∧ A ≠ E) :
    WP isa K.accAdd s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ ZLt K C base t.mem ∧ (g → AccAt K C base t (Spec.Weierstrass.add A E)) := by
  unfold TCombCfg.accAdd
  cases hx : K.xyzz
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact WP.mono (jmaddPG_ok h hC ha3 iv hA hE lp (fun hg => (jp hg).2 hx) qa hsafe)
      fun t ⟨kt, ut, rt, qt, lt, jt⟩ => ⟨kt, ut, rt, qt, lt, fun e => absurd (hx.symm.trans e) (by decide),
        fun hg => ⟨fun e => absurd (hx.symm.trans e) (by decide), fun _ => jt hg⟩⟩
  · simp only [↓reduceIte]
    exact WP.mono (zmaddPG_ok h hC iv hA hE lp (lz hx) (fun hg => (jp hg).1 hx) qa hsafe)
      fun t ⟨kt, ut, rt, qt, lt, zt, jt⟩ => ⟨kt, ut, rt, qt, lt, fun _ => zt,
        fun hg => ⟨fun _ => jt hg, fun e => absurd (hx.symm.trans e) (by decide)⟩⟩

/-- `A = 2 A` in place, for `a = -3`. -/
theorem accDbl3_ok (h : HConfigR K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {s : State} {T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} {g : Prop} (hA : onCurve C A = true)
    (lp : PLt K C base s.mem K.P) (lz : ZLt K C base s.mem) (jp : g → AccAt K C base s A)
    (lq : PLt K C base s.mem K.Q) :
    WP isa K.accDbl3 s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧ ZLt K C base t.mem ∧ (g → AccAt K C base t (Spec.Weierstrass.add A A)) := by
  unfold TCombCfg.accDbl3
  cases hx : K.xyzz
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact WP.mono (dblPG_ok h hC ha3 iv hA lp (fun hg => (jp hg).2 hx) lq)
      fun t ⟨kt, ut, rt, qt, lt, jt⟩ => ⟨kt, ut, rt, qt, lt, fun e => absurd (hx.symm.trans e) (by decide),
        fun hg => ⟨fun e => absurd (hx.symm.trans e) (by decide), fun _ => jt hg⟩⟩
  · simp only [↓reduceIte]
    exact WP.mono (zdbl3PG_ok h hC ha3 iv hA lp (lz hx) (fun hg => (jp hg).1 hx) lq)
      fun t ⟨kt, ut, rt, qt, lt, zt, jt⟩ => ⟨kt, ut, rt, qt, lt, fun _ => zt,
        fun hg => ⟨fun _ => jt hg, fun e => absurd (hx.symm.trans e) (by decide)⟩⟩

/-- `A` to homogeneous coordinates in place: words reduced, and where `g`, a
multiple of `jtoh` of a Jacobian triple of `A`. -/
theorem accToh_ok (h : HConfigR K C P tbl st hb) (hC : Law C) {s : State} {T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} {g : Prop}
    (lp : PLt K C base s.mem K.P) (lz : ZLt K C base s.mem) (jp : g → AccAt K C base s A)
    (lq : PLt K C base s.mem K.Q) :
    WP isa K.accToh s fun t => Rest [.r10, .r0, .r1, .r2, .r3] s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧ PLt K C base t.mem K.P ∧ (g → OAt K C base t K.P A) := by
  unfold TCombCfg.accToh
  cases hx : K.xyzz
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact tohPG_ok h hC iv lp (fun hg => (jp hg).2 hx) lq
  · simp only [↓reduceIte]
    exact ztohPG_ok h hC iv lp (lz hx) (fun hg => (jp hg).1 hx) lq

end

/-! ## A comb's step -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- The accumulator's invariant: `P`'s words reduced and, where `g`, a
Jacobian triple of `[z]P`; `Q` an affine entry's reduced words. -/
structure SInv (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (g : Prop) (z : Int) (j : Nat) (s : State) : Prop where
  ab : ABase K C tbl base T B hb st s₀ j s
  lp : PLt K C base s.mem K.P
  lz : ZLt K C base s.mem
  acc : g → AccAt K C base s (zmul z P)
  lq : PLt K C base s.mem K.Q

/-- `r11 = v` and `r4` written keep it. -/
theorem SInv.reg (h : HConfig K C P tbl st hb) {s₀ s t : State} {base T : Addr} {B j v : Nat} {g : Prop}
    {z : Int} (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (I : SInv K C P tbl base T B hb st s₀ g z j s) (k : Rest [.r4, .r11] s t) (m : t.mem = s.mem)
    (gv : t.gpr .r11 = BitVec.ofNat 32 v) (sy : t.syms = s.syms) :
    SInv K C P tbl base T B hb st s₀ g z v t := by
  refine ⟨I.ab.next h.toHConfigR hd (k.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) (by rw [m]; exact Unch.refl _ _ _)
    gv sy, ?_, I.lz.congr (by rw [m]), fun hg => (I.acc hg).congr (by rw [m]) (by rw [m]), ?_⟩
  · exact (I.lp.congr (p' := K.P) (by rw [m]))
  · exact (I.lq.congr (p' := K.Q) (by rw [m]))

/-- The next comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: its signed
entry to `P` if it is the first (then `z = 0`), else added to `P` in place,
exact where `g` makes it so, and `Z` for `c = 0`. -/
theorem stepS_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {g : Prop}
    {s₀ s : State} {base T : Addr} {B i c : Nat} {z : Int}
    (I : ABase K C tbl base T B hb st s₀ (TCombCfg.hctr (c + 1) i) s)
    (first : TCombCfg.hctr c i = TCombCfg.hctr (K.J - 1) (st - 1) → z = 0)
    (rest : TCombCfg.hctr c i ≠ TCombCfg.hctr (K.J - 1) (st - 1) →
      SInv K C P tbl base T B hb st s₀ g z (TCombCfg.hctr (c + 1) i) s)
    (safe : TCombCfg.hctr c i ≠ TCombCfg.hctr (K.J - 1) (st - 1) → g →
      zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (hDig B K.w st c i) P)
    (hi : i < st) (hc : c < K.J)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) :
    WP isa (K.stepS hb st) s fun t =>
      SInv K C P tbl base T B hb st s₀ g (z + hDig B K.w st c i) (TCombCfg.hctr c i) t ∧ t.z = decide (c = 0) := by
  apply WP.of_syms
  unfold TCombCfg.stepS
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain hP := h.hamb.onP
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain e1 : TCombCfg.hctr (c + 1) i - 1 = TCombCfg.hctr c i := by unfold TCombCfg.hctr; omega_using []
  obtain dec : WP isa (.block [decCounter]) s fun u =>
      u.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) ∧ RegOnly [.r11] s u :=
    wp_decCounter (by unfold TCombCfg.hctr; omega_using []) I.r11 fun u up =>
      WP.block_nil ⟨by rw [up.gpr, e1], ⟨up.rest (by simp), up.mem⟩⟩
  refine WP.seq (WP.mono_syms dec fun u ⟨gu, ku⟩ syu => ?_)
  obtain Iu : ABase K C tbl base T B hb st s₀ (TCombCfg.hctr c i) u :=
    I.next h.toHConfigR hd (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) (by rw [ku.mem]; exact Unch.refl _ _ _)
      gu syu
  refine WP.seq (WP.mono_syms (hentry_ok K h hC Iu.inp hi hc gu hd) fun v ⟨kv, ov, rv, lv, pv, zv, pk⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), gu]
  obtain iv := h.keep Iu.inp hd kv (by decide) ov syv
  obtain epv : PV K v.mem base K.P = PV K u.mem base K.P := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  obtain ezv : wordsVal v.mem base K.O.z K.L.M.n = wordsVal u.mem base K.O.z K.L.M.n := pk _ (by simp)
  obtain htop : TCombCfg.hctr (K.J - 1) (st - 1) < 2 ^ 32 := by
    unfold TCombCfg.hctr; omega_using [hJ8, hs10]
  obtain hv32 : TCombCfg.hctr c i < 2 ^ 32 := by unfold TCombCfg.hctr; omega_using [hc8, hi, hs10]
  refine WP.seq (WP.mono_syms (hfirst_ok K h.encRound h.encLast hv32 htop gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain mw : w.mem = v.mem := kw.mem
  obtain iw := h.keep iv hd kw.keep (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kw.keep.gpr .r11 (by decide), gv]
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (hDig B K.w st c i) P) :=
    QAt.congr (s := v) (ewv _) ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain branch : WP isa (.ite .eq (.block K.accLoad) K.accAdd) w fun a =>
      Rest cl w a ∧ Unch base (loopWrites K) w.mem a.mem ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
      PLt K C base a.mem K.P ∧ ZLt K C base a.mem ∧
      (g → AccAt K C base a (zmul (z + hDig B K.w st c i) P)) := by
    by_cases hf : TCombCfg.hctr c i = TCombCfg.hctr (K.J - 1) (st - 1)
    · apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true hf])
      · intro _
        refine WP.mono (accLoad_ok h.toHConfigR iw.scr qw) fun a ⟨ka, ua, qa, la, za, ja⟩ =>
          ⟨ka.mono (by simp), ua, qa, la, za, fun _ => ?_⟩
        rw [first hf, Int.zero_add]
        exact ja
      · intro e; cases e
    · apply WP.ite false (by change some w.z = some false; rw [zw, decide_eq_false hf])
      · intro e; cases e
      · intro _
        obtain Is := rest hf
        obtain epw : PV K w.mem base K.P = PV K s.mem base K.P :=
          (ewv _).trans (epv.trans (by rw [ku.mem]))
        obtain ezw : wordsVal w.mem base K.O.z K.L.M.n = wordsVal s.mem base K.O.z K.L.M.n := by
          rw [mw, ezv, ku.mem]
        refine WP.mono (accAdd3_ok h.toHConfigR hC ha3 iw (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
          (Is.lp.congr epw) (Is.lz.congr ezw) (fun hg => (Is.acc hg).congr epw ezw) qw (safe hf))
          fun a ⟨ka, ua, _, qa, la, za, ja⟩ => ⟨ka.mono (by simp), ua, qa, la, za, fun hg => ?_⟩
        rw [← hC.add_zmul hP]; exact ja hg
  refine WP.seq (WP.mono_syms branch fun a ⟨ka, ua, qa, la, za, ja⟩ sya => ?_)
  obtain ga : a.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ka.gpr .r11 (by decide), gw]
  refine WP.mono_syms (hlast_ok hc8 ga) fun t ⟨zt, kt⟩ syt _ => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, zt⟩
  · refine Iu.next h.toHConfigR hd ?_ ?_ (by rw [kt.keep.gpr .r11 (by decide), ga]) (by rw [syt, sya, syw, syv])
    · exact (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
        ((kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
        ((ka.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
        (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))))
    · rw [kt.mem]
      exact unch_lw ov (by rw [← mw]; exact ua)
  · exact la.congr (p' := K.P) (by rw [kt.mem])
  · exact za.congr (by rw [kt.mem])
  · intro hg; exact (ja hg).congr (by rw [kt.mem]) (by rw [kt.mem])
  · exact (qw.1.1.congr qa).congr (p' := K.Q) (by rw [kt.mem])

end

/-! ## The rounds -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- The invariant of the loop over round `i`'s combs at `jc`, after `[z₀]P`:
before the first entry (comb `J` of round `st - 1`, with `z₀ = 0`), or `P`
holding the combs from `jc` up added. -/
def SLoop (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (g : Prop) (i : Nat) (z₀ : Int) (jc : Nat) (s : State) : Prop :=
  (i = st - 1 ∧ jc = K.J ∧ z₀ = 0 ∧ ABase K C tbl base T B hb st s₀ (TCombCfg.hctr jc i) s) ∨
  ((i = st - 1 → jc < K.J) ∧
    SInv K C P tbl base T B hb st s₀ g (z₀ + hPartT B K.w st K.J i jc) (TCombCfg.hctr jc i) s)

/-- A round's combs from the top down, each addition exact where `g` makes
it so (`safe`). -/
theorem roundLoopS_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {g : Prop} {s₀ : State}
    {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) {z₀ : Int}
    (safe : ∀ j, 1 ≤ j → j ≤ K.J → (i = st - 1 → j < K.J) → g →
      zmul (z₀ + hPartT B K.w st K.J i j) P ≠ .infinity ∧
      zmul (z₀ + hPartT B K.w st K.J i j) P ≠ zmul (hDig B K.w st (j - 1) i) P)
    {s : State} (I : SLoop K C P tbl base T B hb st s₀ g i z₀ K.J s) :
    WP isa (.loop (K.stepS hb st) .ne) s fun t =>
      SInv K C P tbl base T B hb st s₀ g (z₀ + hRound B K.w st K.J i) (TCombCfg.hctr 0 i) t := by
  have hJ2 := h.J2
  have hJ8 := h.J8
  refine countLoop_ok (Inv := SLoop K C P tbl base T B hb st s₀ g i z₀) (fun j t h1 h2 L => ?_) (fun t L => ?_)
    (by omega_using [hJ2]) I
  · obtain e : TCombCfg.hctr (j - 1 + 1) i = TCombCfg.hctr j i := by rw [Nat.sub_add_cancel h1]
    obtain eP : z₀ + hPartT B K.w st K.J i j + hDig B K.w st (j - 1) i =
        z₀ + hPartT B K.w st K.J i (j - 1) := by
      rw [hPartT_step h1 h2]; omega_using []
    obtain hne : i = st - 1 → j - 1 < K.J := fun _ => by omega_using [h1, h2]
    obtain notFirst : TCombCfg.hctr (j - 1) i ≠ TCombCfg.hctr (K.J - 1) (st - 1) → (i = st - 1 → j < K.J) :=
      fun hf hi' => by
        by_contra hj
        exact hf (by rw [hi', show j - 1 = K.J - 1 by omega_using [hj, h2]])
    rcases L with ⟨ei, ej, ez, Pt⟩ | ⟨hlt, It⟩
    · refine WP.mono (stepS_ok h hC ha3 (g := g) (B := B) (s₀ := s₀) (i := i)
        (z := z₀ + hPartT B K.w st K.J i j) (c := j - 1) (by rw [e]; exact Pt)
        (fun _ => by rw [ej, hPartT_top, ez, Int.add_zero])
        (fun hf => absurd (by rw [ei, ej]) hf)
        (fun hf => absurd (by rw [ei, ej]) hf) hi (by omega_using [h1, h2]) hd)
        fun t' ⟨I', z'⟩ => ⟨.inr ⟨hne, by rw [eP] at I'; exact I'⟩, z'⟩
    · refine WP.mono (stepS_ok h hC ha3 (g := g) (B := B) (s₀ := s₀) (i := i)
        (z := z₀ + hPartT B K.w st K.J i j) (c := j - 1) (by rw [e]; exact It.ab)
        (fun hf => absurd hf ?_) (fun _ => by rw [e]; exact It)
        (fun hf => safe j h1 h2 (notFirst hf)) hi (by omega_using [h1, h2]) hd)
        fun t' ⟨I', z'⟩ => ⟨.inr ⟨hne, by rw [eP] at I'; exact I'⟩, z'⟩
      unfold TCombCfg.hctr
      intro eq
      obtain hi' : i = st - 1 := by omega_using [eq, h1, h2, hJ8, hi]
      obtain hj' := hlt hi'
      omega_using [eq, hi', hj', h1, h2, hJ8, hi]
  · rcases L with ⟨-, ej, -, -⟩ | ⟨-, It⟩
    · exact absurd ej (by omega_using [hJ2])
    · rw [hPartT_zero] at It; exact It

/-- The rounds' invariant before round `k - 1`, after `[2 hHi k]P` (`SLoop`
at comb `J`), and after round `0`, `P` at `[hHi 0]P` and `r11 = 0`. -/
def SRounds (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st : Nat) (s₀ : State) (g : Prop) (k : Nat) (s : State) : Prop :=
  if k = 0 then SInv K C P tbl base T B hb st s₀ g (hHi B K.w st K.J 0) 0 s
  else SLoop K C P tbl base T B hb st s₀ g (k - 1) (2 * hHi B K.w st K.J k) K.J s

/-- Round `k - 1`, and the doubling and counter for the next. -/
theorem roundS_ok (h : HConfig K C P tbl st hb) (hC : Law C) (ha3 : AM3 C) {g : Prop} {s₀ : State}
    {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (h1 : 1 ≤ k) (h2 : k ≤ st)
    (safe : ∀ j, 1 ≤ j → j ≤ K.J → (k - 1 = st - 1 → j < K.J) → g →
      zmul (2 * hHi B K.w st K.J k + hPartT B K.w st K.J (k - 1) j) P ≠ .infinity ∧
      zmul (2 * hHi B K.w st K.J k + hPartT B K.w st K.J (k - 1) j) P ≠ zmul (hDig B K.w st (j - 1) (k - 1)) P)
    {s : State} (I : SRounds K C P tbl base T B hb st s₀ g k s) :
    WP isa (K.roundS hb st) s fun t =>
      SRounds K C P tbl base T B hb st s₀ g (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  unfold TCombCfg.roundS
  have hs10 := h.st10
  have hJ8 := h.J8
  have hJ2 := h.J2
  obtain hP := h.hamb.onP
  rw [SRounds, ite_eq_right (by omega_using [h1])] at I
  refine WP.seq (WP.mono_syms (roundLoopS_ok h hC ha3 hd (i := k - 1) (by omega_using [h1, h2]) safe I)
    fun s₁ I₁ sy₁ => ?_)
  obtain eH : 2 * hHi B K.w st K.J k + hRound B K.w st K.J (k - 1) = hHi B K.w st K.J (k - 1) := by
    have e := hHi_step (B := B) (t := K.w) (s := st) (nc := K.J) (r := k - 1) (by omega_using [h1, h2])
    rw [Nat.sub_add_cancel h1] at e
    omega_using [e]
  rw [eH] at I₁
  have tc : WP isa (.block [testCounter]) s₁ fun s₂ =>
      Fupd s₁ s₂ ∧ s₂.z = decide (TCombCfg.hctr 0 (k - 1) = 0) :=
    wp_testCounter (by unfold TCombCfg.hctr; omega_using [h2, hs10]) I₁.ab.r11 fun s₂ f₂ z₂ => WP.block_nil ⟨f₂, z₂⟩
  refine WP.seq (WP.mono_syms tc fun s₂ ⟨f₂, z₂⟩ sy₂ => ?_)
  obtain I₂ : SInv K C P tbl base T B hb st s₀ g (hHi B K.w st K.J (k - 1)) (TCombCfg.hctr 0 (k - 1)) s₂ :=
    I₁.reg h hd (f₂.rest _) f₂.mem (by rw [f₂.gpr]; exact I₁.ab.r11) sy₂
  by_cases hk : k - 1 = 0
  · apply WP.ite true (by
      change some s₂.z = some true
      rw [z₂, decide_eq_true (by unfold TCombCfg.hctr; omega_using [hk])])
    · intro _
      refine WP.block_nil fun _ => ⟨?_, by rw [z₂, decide_eq_true hk, decide_eq_true (by
        unfold TCombCfg.hctr; omega_using [hk])]⟩
      rw [SRounds, ite_eq_left hk]
      rw [hk, show TCombCfg.hctr 0 0 = 0 from rfl] at I₂
      exact I₂
    · intro e; cases e
  · apply WP.ite false (by
      change some s₂.z = some false
      rw [z₂, decide_eq_false (by unfold TCombCfg.hctr; omega_using [hk])])
    · intro e; cases e
    · intro _
      refine WP.seq (WP.mono_syms (accDbl3_ok h.toHConfigR hC ha3 I₂.ab.inp (hC.onCurve_zmul hP _) I₂.lp I₂.lz
        I₂.acc I₂.lq) fun s₃ ⟨k₃, u₃, _, q₃, l₃, z₃, j₃⟩ sy₃ => ?_)
      obtain I₃ : SInv K C P tbl base T B hb st s₀ g (2 * hHi B K.w st K.J (k - 1)) (TCombCfg.hctr 0 (k - 1)) s₃ := by
        refine ⟨I₂.ab.next h.toHConfigR hd (k₃.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) u₃
          (by rw [k₃.gpr .r11 (by decide)]; exact I₂.ab.r11) sy₃, l₃, z₃, fun hg => ?_, I₂.lq.congr q₃⟩
        rw [Int.two_mul, ← hC.add_zmul hP]; exact j₃ hg
      refine WP.mono_syms (nextRound_ok K (i := k - 1) (by omega_using [hk]) (by omega_using [h2, hs10]) hJ8
        (by omega_using [hJ2]) h.encJ I₃.ab.r11) fun t ⟨gt, zt, kt⟩ syt _ => ⟨?_, ?_⟩
      · rw [SRounds, ite_eq_right hk]
        refine .inr ⟨fun e => by omega_using [e, h1, h2, hk], ?_⟩
        rw [hPartT_top, Int.add_zero]
        exact I₃.reg h hd (kt.keep.mono (by simp)) kt.mem gt syt
      · rw [zt, decide_eq_false hk]

end

/-! ## The comb -/

private theorem b3_ne' {f : CombForm} (h : f ≠ .m3) (b : Nat) : f.b3 b = 3 * b := by
  cases f with
  | m3 => exact absurd rfl h
  | m0 => rfl
  | gen => rfl

/-- The signed comb of two rounds with one accumulator: `R`'s words reduced,
and `R = [hHi 0]P` for the scalars `SGood` holds of, from the `2 w J` bits of
`B` at `hb`, with only the registers of `powClob` and the memory of `writes`
changed. -/
theorem combS_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb : Nat}
    (h : HConfig K C P tbl 2 hb) (hC : Law C) (hS : HSafe2 C K.J K.w) {s : State} {base T : Addr} {B : Nat}
    (hs : Scr s base 4096) (hf : Far s base 8192)
    (ht : TableMem s T (tableWords K C tbl)) (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * 2 * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combS hb 2 (CombForm.ofA C.p C.a) bm) s fun t =>
      Rest powClob s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      (SGood C B K.w K.J → OAt K C base t K.L.R (zmul (hHi B K.w 2 K.J 0) P)) := by
  apply WP.of_syms
  unfold TCombCfg.combS
  have hk3 := h.layout.n3
  have hk6 := h.layout.n6
  obtain hl := lay_nums hk3 hk6
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have hbE := h.bitsEnd
  have hJ2 := h.J2
  obtain hP := h.hamb.onP
  obtain h2 := h.hamb.dbl
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  obtain setup : WP isa (.block (ladderSetup K.L ++ K.formSetup (CombForm.ofA C.p C.a) bm ++
      [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * (2 - 1)))), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))]))
      s fun u' =>
      Rest [.r4, .r11] s u' ∧ Unch base (writes K) s.mem u'.mem ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n =
          (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p ∧
        u'.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J (2 - 1)) := by
    rw [List.append_assoc]
    refine VG.Proof.X25519.Arm.WP.append (ladderSetup_ok hs hk3 hk6 h.layout.point) fun u ⟨ku, ou, cp⟩ => ?_
    refine VG.Proof.X25519.Arm.WP.append (formSetup_ok K h.layout (hs.of_rest ku (by decide)) _ bmlt)
      fun u₂ ⟨k₂, ob, bv, bm'⟩ => ?_
    obtain ou₂ : Unch base [(Impl.Weierstrass.Point.oAt K.L.M.n, 4096 - Impl.Weierstrass.Point.oAt K.L.M.n)]
        s.mem u₂.mem :=
      (ou.trans ob.unch).cover fun w hw' => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · exact ⟨_, List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨_, List.mem_singleton_self _, by dsimp only; omega_using [hl], by dsimp only; omega_using [hl]⟩
    obtain ua : wordsVal u₂.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n =
        C.a * 2 ^ (64 * K.L.M.n) % C.p := by
      rw [ob.wordsVal (.inl (by omega_using [hl])) (by omega_using [hl]), cp.2.2.2.1, coeffA]
    obtain ub : wordsVal u₂.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n =
        (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
      by_cases hf3 : CombForm.ofA C.p C.a = .m3
      · rw [bv hf3, hbm, hf3]; rfl
      · rw [bm' hf3, cp.2.2.2.2, coeffB, b3_ne' hf3]
    exact wp_mov (op2_imm h.encRound) fun u₁ uu₁ => wp_dp (op2_imm h.encJ) fun u' uu => WP.block_nil
      ⟨(ku.mono (by simp)).trans ((k₂.mono (by simp)).trans ((uu₁.rest (by simp)).trans (uu.rest (by simp)))),
        by rw [uu.mem, uu₁.mem]; exact ou₂.mono fun w hw' => by rw [List.mem_singleton] at hw'; subst hw'; simp [writes],
        by rw [uu.mem, uu₁.mem]; exact ua,
        by rw [uu.mem, uu₁.mem]; exact ub,
        by rw [uu.gpr, dpVal, uu₁.gpr, ← BitVec.ofNat_add, TCombCfg.hctr, Nat.add_comm]⟩
  refine WP.seq (WP.mono_syms setup fun u' ⟨ku', ou', ua, ub, gu'⟩ syu' => ?_)
  obtain frame : Frame [⟨base, 4096⟩] s.mem u'.mem := outside_frame
    (ou'.outside (o := 0) (n := 4096) h.layout.bounded) (Nat.le_refl _)
  obtain iu : HCurveInputs K C tbl base T B hb 2 u' := by
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku',
      ht.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
      by rw [syu']; exact sym, ?_, ?_, ?_, ?_⟩
    · rw [ou'.wordsVal (by
        intro r hr
        simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact (h.layout.negApart K.zero (by simp)).symm
        · exact .inl zlo) (by omega_using [hl, zlo]), zero]
    · intro q hq
      rw [ou'.byte (fun w hw' => by
          rcases h.bitsApart w hw' with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq]), bits q hq]
    · exact ua
    · exact ub
  -- The additions' safety, from `HambSafeTwo.lean`.
  obtain safe : ∀ k, 1 ≤ k → k ≤ 2 → ∀ j, 1 ≤ j → j ≤ K.J → (k - 1 = 2 - 1 → j < K.J) →
      SGood C B K.w K.J →
      zmul (2 * hHi B K.w 2 K.J k + hPartT B K.w 2 K.J (k - 1) j) P ≠ .infinity ∧
      zmul (2 * hHi B K.w 2 K.J k + hPartT B K.w 2 K.J (k - 1) j) P ≠ zmul (hDig B K.w 2 (j - 1) (k - 1)) P := by
    intro k k1 k2 j j1 j2 jt hg
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega_using [k1, k2]
    · obtain ⟨r0, r0d⟩ := hamb2_r0 (B := B) hw1 hS.bound hS.odd j1 j2
      refine ⟨zmul_ne_inf_of hC hP h2 hS r0, zmul_ne_of hC hP h2 hS ?_⟩
      by_cases hj : 2 ≤ j
      · exact r0d hj
      · obtain rfl : j = 1 := by omega_using [hj, j1]
        rw [hamb2_last (by omega_using [hJ2])]
        exact hg
    · obtain ⟨r1, r1d⟩ := hamb2_r1 (B := B) hw1 hS.bound j1 (jt rfl)
      rw [hHi_top, Int.mul_zero, Int.zero_add]
      exact ⟨zmul_ne_inf_of hC hP h2 hS r1, zmul_ne_of hC hP h2 hS r1d⟩
  obtain I₀ : SRounds K C P tbl base T B hb 2 s (SGood C B K.w K.J) 2 u' := by
    rw [SRounds, ite_eq_right (by decide)]
    exact .inl ⟨rfl, rfl, by rw [hHi_top, Int.mul_zero],
      ⟨iu, gu', ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]), ou'⟩⟩
  refine WP.seq (WP.mono_syms (countLoop_ok (Inv := SRounds K C P tbl base T B hb 2 s (SGood C B K.w K.J))
    (fun k t h1 h2 I => roundS_ok h hC hS.am3 hd h1 h2 (safe k h1 h2) I) (fun t I => I) (by decide) I₀)
    fun v I sv => ?_)
  rw [SRounds, ite_eq_left rfl] at I
  refine WP.seq (WP.mono_syms (accToh_ok h.toHConfigR hC I.ab.inp I.lp I.lz I.acc I.lq)
    fun w ⟨kw, uw, lw, jw⟩ sw => ?_)
  obtain iw := h.keep I.ab.inp hd kw (by decide) uw sw
  refine WP.mono (copy4_ok h.layout h.qBase iw.scr .r .p) fun t ⟨kt, ut, ct⟩ _ =>
    ⟨I.ab.keep.trans ((kw.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
      (kt.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))),
      (I.ab.unch.trans ((unch_lw uw ut).cover h.layout.loop_cover)).cover fun r hr => ⟨r, by
        simpa only [List.mem_append, or_self] using hr, Nat.le_refl _, Nat.le_refl _⟩,
      lw.congr (p' := K.P) (ct .r), fun hg => OAt.congr (p' := K.P) (ct .r) (jw hg)⟩


/-- The signed comb of `st` rounds with one accumulator, its combs from the
top down: `R`'s words reduced, and `R = [hHi 0]P` where `Q`, for a `B` whose
additions are exact where `Q` (`SafeDown`), from the `st w J` bits of `B` at `hb`, with only the
registers of `powClob` and the memory of `writes` changed. -/
theorem combSD_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}
    (h : HConfig K C P tbl st hb) (hC : Law C) (hS : HSafe2 C K.J K.w) {s : State} {base T : Addr} {B : Nat}
    {Q : Prop} (hsafe : Q → SafeDown C B K.w K.J st)
    (hs : Scr s base 4096) (hf : Far s base 8192)
    (ht : TableMem s T (tableWords K C tbl)) (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combS hb st (CombForm.ofA C.p C.a) bm) s fun t =>
      Rest powClob s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      (Q → OAt K C base t K.L.R (zmul (hHi B K.w st K.J 0) P)) := by
  apply WP.of_syms
  unfold TCombCfg.combS
  have hk3 := h.layout.n3
  have hk6 := h.layout.n6
  obtain hl := lay_nums hk3 hk6
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have hbE := h.bitsEnd
  obtain hP := h.hamb.onP
  obtain h2 := h.hamb.dbl
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  obtain setup : WP isa (.block (ladderSetup K.L ++ K.formSetup (CombForm.ofA C.p C.a) bm ++
      [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * (st - 1)))), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))]))
      s fun u' =>
      Rest [.r4, .r11] s u' ∧ Unch base (writes K) s.mem u'.mem ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p ∧
        wordsVal u'.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n =
          (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p ∧
        u'.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J (st - 1)) := by
    rw [List.append_assoc]
    refine VG.Proof.X25519.Arm.WP.append (ladderSetup_ok hs hk3 hk6 h.layout.point) fun u ⟨ku, ou, cp⟩ => ?_
    refine VG.Proof.X25519.Arm.WP.append (formSetup_ok K h.layout (hs.of_rest ku (by decide)) _ bmlt)
      fun u₂ ⟨k₂, ob, bv, bm'⟩ => ?_
    obtain ou₂ : Unch base [(Impl.Weierstrass.Point.oAt K.L.M.n, 4096 - Impl.Weierstrass.Point.oAt K.L.M.n)]
        s.mem u₂.mem :=
      (ou.trans ob.unch).cover fun w hw' => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · exact ⟨_, List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨_, List.mem_singleton_self _, by dsimp only; omega_using [hl], by dsimp only; omega_using [hl]⟩
    obtain ua : wordsVal u₂.mem base (Impl.Weierstrass.Point.aAt K.L.M.n) K.L.M.n =
        C.a * 2 ^ (64 * K.L.M.n) % C.p := by
      rw [ob.wordsVal (.inl (by omega_using [hl])) (by omega_using [hl]), cp.2.2.2.1, coeffA]
    obtain ub : wordsVal u₂.mem base (Impl.Weierstrass.Point.b3At K.L.M.n) K.L.M.n =
        (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
      by_cases hf3 : CombForm.ofA C.p C.a = .m3
      · rw [bv hf3, hbm, hf3]; rfl
      · rw [bm' hf3, cp.2.2.2.2, coeffB, b3_ne' hf3]
    exact wp_mov (op2_imm h.encRound) fun u₁ uu₁ => wp_dp (op2_imm h.encJ) fun u' uu => WP.block_nil
      ⟨(ku.mono (by simp)).trans ((k₂.mono (by simp)).trans ((uu₁.rest (by simp)).trans (uu.rest (by simp)))),
        by rw [uu.mem, uu₁.mem]; exact ou₂.mono fun w hw' => by rw [List.mem_singleton] at hw'; subst hw'; simp [writes],
        by rw [uu.mem, uu₁.mem]; exact ua,
        by rw [uu.mem, uu₁.mem]; exact ub,
        by rw [uu.gpr, dpVal, uu₁.gpr, ← BitVec.ofNat_add, TCombCfg.hctr, Nat.add_comm]⟩
  refine WP.seq (WP.mono_syms setup fun u' ⟨ku', ou', ua, ub, gu'⟩ syu' => ?_)
  obtain frame : Frame [⟨base, 4096⟩] s.mem u'.mem := outside_frame
    (ou'.outside (o := 0) (n := 4096) h.layout.bounded) (Nat.le_refl _)
  obtain iu : HCurveInputs K C tbl base T B hb st u' := by
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku',
      ht.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
      by rw [syu']; exact sym, ?_, ?_, ?_, ?_⟩
    · rw [ou'.wordsVal (by
        intro r hr
        simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact h.layout.zeroApart _ (by simp)
        · exact (h.layout.negApart K.zero (by simp)).symm
        · exact .inl zlo) (by omega_using [hl, zlo]), zero]
    · intro q hq
      rw [ou'.byte (fun w hw' => by
          rcases h.bitsApart w hw' with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq]), bits q hq]
    · exact ua
    · exact ub
  -- The additions' safety, from `SafeDown`.
  obtain safe : ∀ k, 1 ≤ k → k ≤ st → ∀ j, 1 ≤ j → j ≤ K.J → (k - 1 = st - 1 → j < K.J) → Q →
      zmul (2 * hHi B K.w st K.J k + hPartT B K.w st K.J (k - 1) j) P ≠ .infinity ∧
      zmul (2 * hHi B K.w st K.J k + hPartT B K.w st K.J (k - 1) j) P ≠ zmul (hDig B K.w st (j - 1) (k - 1)) P := by
    intro k k1 k2 j j1 j2 jt hq
    obtain ⟨r, rd⟩ := hsafe hq (k - 1) (by omega_using [k1, k2]) j j1 j2
      (by by_cases hk : k - 1 = st - 1
          · exact .inl (jt hk)
          · exact .inr (by omega_using [hk, k1, k2]))
    rw [show k - 1 + 1 = k by omega_using [k1]] at r rd
    exact ⟨zmul_ne_inf_of hC hP h2 hS r, zmul_ne_of hC hP h2 hS rd⟩
  have hst1 := h.st1
  obtain I₀ : SRounds K C P tbl base T B hb st s Q st u' := by
    rw [SRounds, ite_eq_right (by omega_using [hst1])]
    exact .inl ⟨rfl, rfl, by rw [hHi_top, Int.mul_zero],
      ⟨iu, gu', ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]), ou'⟩⟩
  refine WP.seq (WP.mono_syms (countLoop_ok (Inv := SRounds K C P tbl base T B hb st s Q)
    (fun k t h1 h2 I => roundS_ok h hC hS.am3 hd h1 h2 (safe k h1 h2) I) (fun t I => I) hst1 I₀)
    fun v I sv => ?_)
  rw [SRounds, ite_eq_left rfl] at I
  refine WP.seq (WP.mono_syms (accToh_ok h.toHConfigR hC I.ab.inp I.lp I.lz I.acc I.lq)
    fun w ⟨kw, uw, lw, jw⟩ sw => ?_)
  obtain iw := h.keep I.ab.inp hd kw (by decide) uw sw
  refine WP.mono (copy4_ok h.layout h.qBase iw.scr .r .p) fun t ⟨kt, ut, ct⟩ _ =>
    ⟨I.ab.keep.trans ((kw.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
      (kt.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))),
      (I.ab.unch.trans ((unch_lw uw ut).cover h.layout.loop_cover)).cover fun r hr => ⟨r, by
        simpa only [List.mem_append, or_self] using hr, Nat.le_refl _, Nat.le_refl _⟩,
      lw.congr (p' := K.P) (ct .r), fun hq => OAt.congr (p' := K.P) (ct .r) (jw hq)⟩

end VG.Proof.Weierstrass.Arm.TCombS
