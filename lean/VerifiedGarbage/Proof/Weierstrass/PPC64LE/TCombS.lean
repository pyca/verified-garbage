module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombS
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombC
public import VerifiedGarbage.Proof.Weierstrass.HambShort
public import VerifiedGarbage.Proof.Weierstrass.JacMaddAny
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Row
import VerifiedGarbage.Proof.Weierstrass.Env

/-!
# Hamburg's signed comb with one accumulator and a narrower top comb, on PPC64LE

`combS` (`Impl/Weierstrass/PPC64LE/TCombS.lean`): two rounds of `J` combs of
`w` teeth and a top comb of `w'`, the rounds' widths `ts = J × w ++ [w']`
(`Proof/Weierstrass/HambShort.lean`), into one Jacobian accumulator in the
point functions' `P`. Every addition is the incomplete mixed one
(`jmaddPA_ok`, `InvJ.maddAny`, for any `a`), exact by `gamb_r1` and `gamb_r0`
but the last, which the caller's `LastSafe` makes exact; the one doubling is
dbl-2007-bl's, for any `a` (`dblAP_ok`, `InvJ.dblAny`). The top comb's entry
is read by the comb of `w'` teeth from row `J 2^(w - w')` of the table in rows
of `2^(w' - 1)` entries (`hentryT_ok`).
-/

-- separate module: the comb of one accumulator and a narrower top comb, which only the generators of the
-- curves on it use.

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombS

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Weierstrass.PPC64LE.TCombA VG.Proof.Weierstrass.PPC64LE.TCombC
open VG.Impl.Weierstrass.Point (elemBytes ownAt aAt b3At oAt pAt qAt)
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass

/-! ## The doubling for any `a`, in place -/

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

theorem dblAP_okW : OpsOkW rIds (dblJAIP sId pId) := ⟨by decide, by decide, by decide, by decide⟩

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

theorem eb_A (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 9 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base (aAt K.L.M.n) K.L.M.n) := by
  rw [Eb, enc_9]

/-- `P = 2 P` in place, on any curve. -/
theorem dblAP_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} (hA : onCurve C A = true)
    (jp : JAt K C base s K.P A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "jdbla" (dblJAIP sId pId)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.O = PV K s.mem base K.O ∧ JAt K C base t K.P (Spec.Weierstrass.add A A) := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "jdbla" dblAP_okW
    (bounds8 h iv jp.1 lq)) fun t ⟨kt, ut, rt, qt, ot, _, vt⟩ =>
      ⟨kt, ut, rt, qt, ot (by decide), pLt_of fun j h1 h2 => (vt j h2 (by
        simp only [dblJAIP, sId, pId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
        omega_using [h1, h2])).1, ?_⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r := dblA_runA (F := Fin C.p) (S := sId) apartP (Eb K.L.M.n C.p false s.mem base)
  obtain ea : Eb K.L.M.n C.p false s.mem base sId.a = Fin.ofNat C.p C.a := by
    show Eb K.L.M.n C.p false s.mem base 9 = _
    rw [eb_A, iv.coeffA, toM_mont h.unit]
  rw [ea] at r
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [← eb_P0, ← eb_P1, ← eb_P2, e3, e4, e5]
  obtain d := InvJ.dblAny hC hA (by rw [eb_P0, eb_P1, eb_P2]; exact jp.2 :
    InvJ C (Eb K.L.M.n C.p false s.mem base 3) (Eb K.L.M.n C.p false s.mem base 4)
      (Eb K.L.M.n C.p false s.mem base 5) A)
  rw [show (runOps (dblJAIP sId pId) (Eb K.L.M.n C.p false s.mem base) 3) = _ from r.1,
    show (runOps (dblJAIP sId pId) (Eb K.L.M.n C.p false s.mem base) 4) = _ from r.2.1,
    show (runOps (dblJAIP sId pId) (Eb K.L.M.n C.p false s.mem base) 5) = _ from r.2.2]
  exact d

/-- `P = P + Q` in place by the incomplete Jacobian mixed addition, on any
curve, for `P` neither `O` nor the entry. -/
theorem jmaddPA_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C}
    (hA : onCurve C A = true) (hE : onCurve C E = true)
    (jp : JAt K C base s K.P A) (qa : QAt K C base s E) (hA0 : A ≠ .infinity) (hne : A ≠ E) :
    WP isa (opsCall K.F "jmadd" (jmaddIP sId pId qId)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PV K t.mem base K.O = PV K s.mem base K.O ∧ JAt K C base t K.P (Spec.Weierstrass.add A E) := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "jmadd" jmaddP_okW
    (bounds8 h iv jp.1 qa.1.1)) fun t ⟨kt, ut, rt, qt, ot, _, vt⟩ =>
      ⟨kt, ut, rt, qt, ot (by decide), pLt_of fun j h1 h2 => (vt j h2 (by
        simp only [jmaddIP, sId, pId, qId, validAfter, FOp.out, rIds, List.mem_cons, List.not_mem_nil, or_false]
        omega_using [h1, h2])).1, ?_⟩
  obtain e3 := (vt 3 (by decide) (by decide)).2
  obtain e4 := (vt 4 (by decide) (by decide)).2
  obtain e5 := (vt 5 (by decide) (by decide)).2
  obtain r : (runOps (jmaddIP sId pId qId) (Eb K.L.M.n C.p false s.mem base) 3, runOps (jmaddIP sId pId qId) (Eb K.L.M.n C.p false s.mem base) 4,
      runOps (jmaddIP sId pId qId) (Eb K.L.M.n C.p false s.mem base) 5) =
      maddJF (Eb K.L.M.n C.p false s.mem base 3) (Eb K.L.M.n C.p false s.mem base 4) (Eb K.L.M.n C.p false s.mem base 5) (Eb K.L.M.n C.p false s.mem base 6) (Eb K.L.M.n C.p false s.mem base 7) :=
    jmaddIP_runA apartP _
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  rw [eb_P0, r.1] at e3
  rw [eb_P1, r.2.1] at e4
  rw [eb_P2, r.2.2] at e5
  show InvJ C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
  rw [e3, e4, e5, eb_P0, eb_P1, eb_P2, eb_Q0 h.layout, eb_Q1 h.layout]
  obtain eE := entry_affine hC qa.2.2 qa.1.2
  subst eE
  exact InvJ.maddAny hC hA hE jp.2 (invJ_z_ne jp.2 hA0) hne

end

end VG.Proof.Weierstrass.PPC64LE.TCombS
