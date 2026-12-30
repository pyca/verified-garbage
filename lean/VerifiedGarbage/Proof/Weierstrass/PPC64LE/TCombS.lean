module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombT
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombC
public import VerifiedGarbage.Proof.Weierstrass.HambShort
public import VerifiedGarbage.Proof.Weierstrass.XyzzAny
public import VerifiedGarbage.Proof.Weierstrass.HambShortS
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombZ
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Row
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombJ

/-!
# The accumulator and the top comb's entry of Hamburg's comb with a top comb, on PPC64LE

What `combTL` (`Impl/Weierstrass/PPC64LE/TCombT.lean`) runs in its rounds (`TCombT.lean` proves the
comb from them): one XYZZ accumulator in the point functions' `P` and `O.z` (`ZAt`), with the
incomplete mixed addition, madd-2008-s (`zmaddPA_ok`, `InvZ.maddAny`, for any `a`), the doubling
dbl-2008-s-1, for any `a` (`zdblA_ok`, `InvZ.dblAny`), and the end's homogeneous coordinates
(`ztohS_ok`, `outS_ok`); and the entry of the comb of `w'` teeth, from a row of the table in rows of
`2^(w' - 1)` entries (`hentryTR_ok`).
-/

-- separate module: the comb's parts, apart from its rounds.

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombS

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Weierstrass.PPC64LE.TCombA VG.Proof.Weierstrass.PPC64LE.TCombC
open VG.Impl.Weierstrass.Point (elemBytes ownAt aAt b3At oAt pAt qAt)
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass
open VG.Proof.Weierstrass.PPC64LE.TCombJ (zMask_ok nzMask_eq selPt_ok')

/-! ## The table in rows of the top comb's width -/

/-- `c` pieces of `k` elements of `l`. -/
def chunkS {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | c + 1, l => l.take k :: chunkS k c (l.drop k)

theorem chunkS_length {α : Type} (k : Nat) : ∀ (c : Nat) (l : List α), (chunkS k c l).length = c
  | 0, _ => rfl
  | c + 1, l => by simp only [chunkS, List.length_cons, chunkS_length k c]

theorem chunkS_flatMap {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (c : Nat) (l : List α), (chunkS k c l).flatMap (fun t => t.flatMap f) = (l.take (k * c)).flatMap f
  | 0, _ => by simp [chunkS]
  | c + 1, l => by
    rw [chunkS, List.flatMap_cons, chunkS_flatMap f k c, Nat.mul_succ, Nat.add_comm, List.take_add,
      List.flatMap_append]

private theorem getD_app_l {α : Type} {l r : List α} {i : Nat} {d : α} (h : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_app_r {α : Type} {l r : List α} {i : Nat} {d : α} (h : l.length ≤ i) :
    (l ++ r).getD i d = r.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem chunkS_getD_length {α : Type} (k : Nat) :
    ∀ (c : Nat) (l : List α), k * c ≤ l.length → ∀ j < c, ((chunkS k c l).getD j []).length = k
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | c + 1, l, hl, j, hj => by
    cases j with
    | zero =>
      simp only [chunkS, List.getD_cons_zero, List.length_take]
      exact Nat.min_eq_left (by rw [Nat.mul_succ] at hl; omega_using [hl])
    | succ j =>
      simp only [chunkS, List.getD_cons_succ]
      exact chunkS_getD_length k c _ (by rw [List.length_drop, Nat.mul_succ] at *; omega_using [hl])
        j (by omega_using [hj])

/-! ## The XYZZ accumulator, in place

`(X, Y, ZZ)` in `P` and `ZZZ` in `O.z` (`ZAt`): the formulas read `O.z`,
`P`, `Q`, `a` and `3b` (`rIdsZ`), and write `O.z`, `P` and the temporaries. -/

/-- The slots the XYZZ formulas read first: `O.z`, `P`, `Q`, `a` and `3b`. -/
def rIdsZ : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10]

theorem zmadd_okW : OpsOkW rIdsZ (maddZIP sId pId qId oId.z) := ⟨by decide, by decide, by decide, by decide⟩
theorem zdbl_okW : OpsOkW rIdsZ (dblZAIP sId pId oId.z) := ⟨by decide, by decide, by decide, by decide⟩
theorem ztoh_okW : OpsOkW rIdsZ (ztohIP pId oId.z) := ⟨by decide, by decide, by decide, by decide⟩

theorem zmadd_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps (maddZIP sId pId qId oId.z) e 3, runOps (maddZIP sId pId qId oId.z) e 4,
      runOps (maddZIP sId pId qId oId.z) e 5, runOps (maddZIP sId pId qId oId.z) e 2) =
      maddZF (e 3) (e 4) (e 5) (e 6) (e 7) (e 2) := by
  simp only [maddZIP, sId, pId, qId, oId, runOps, List.foldl, FOp.run, Fun.update_apply, maddZF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem zdbl_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps (dblZAIP sId pId oId.z) e 3, runOps (dblZAIP sId pId oId.z) e 4,
      runOps (dblZAIP sId pId oId.z) e 5, runOps (dblZAIP sId pId oId.z) e 2) =
      dblZFA (e 9) (e 3) (e 4) (e 5) (e 2) := by
  simp only [dblZAIP, sId, pId, oId, runOps, List.foldl, FOp.run, Fun.update_apply, dblZFA, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem ztoh_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps (ztohIP pId oId.z) e 3, runOps (ztohIP pId oId.z) e 4, runOps (ztohIP pId oId.z) e 5) =
      (e 3 * e 2, e 4 * e 5, e 5 * e 2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [ztohIP, pId, oId, runOps, List.foldl, FOp.run, Fun.update_apply, Nat.reduceEqDiff, ↓reduceIte]

section
variable {K : TCombCfg} {C : Curve} {base : Addr}

/-- `P` and `O.z` hold XYZZ coordinates of `A`: `(X, Y, ZZ)` and `ZZZ`. -/
def ZAt (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (A : Point C) : Prop :=
  PLt K C base s.mem K.P ∧ wordsVal s.mem base K.O.z K.L.M.n < C.p ∧
    InvZ C (tmv C K.L.M.n base s K.P.x) (tmv C K.L.M.n base s K.P.y) (tmv C K.L.M.n base s K.P.z)
      (tmv C K.L.M.n base s K.O.z) A

theorem ZAt.congr {s t : State} {A : Point C} (eP : PV K t.mem base K.P = PV K s.mem base K.P)
    (eO : wordsVal t.mem base K.O.z K.L.M.n = wordsVal s.mem base K.O.z K.L.M.n) (h : ZAt K C base s A) :
    ZAt K C base t A := by
  refine ⟨h.1.congr eP, by rw [eO]; exact h.2.1, ?_⟩
  simp only [PV, Prod.mk.injEq] at eP
  obtain ⟨ex, ey, ez⟩ := eP
  show InvZ C (toM _ _ _) (toM _ _ _) (toM _ _ _) (toM _ _ _) A
  rw [ex, ey, ez, eO]; exact h.2.2

/-- The entry `E` copied to `P`, and its `Z` to `O.z`: `ZZ = ZZZ = 1`. -/
theorem ZAt.of_q {s t : State} {E : Point C} (qa : QAt K C base s E)
    (eP : PV K t.mem base K.P = PV K s.mem base K.Q)
    (eoz : wordsVal t.mem base K.O.z K.L.M.n = wordsVal s.mem base K.Q.z K.L.M.n) :
    ZAt K C base t E := by
  obtain ⟨⟨lq, zq⟩, -, rq⟩ := qa
  simp only [PV, Prod.mk.injEq] at eP
  obtain ⟨ex, ey, ez⟩ := eP
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lq
  refine ⟨?_, by rw [eoz]; exact lq.2.2, ?_⟩
  · simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [ex, ey, ez]; exact lq
  · rw [zq] at rq
    have z1 : tmv C K.L.M.n base t K.P.z = 1 := by
      show toM _ _ _ = _; rw [ez]; exact zq
    have z2 : tmv C K.L.M.n base t K.O.z = 1 := by
      show toM _ _ _ = _; rw [eoz]; exact zq
    have x1 : tmv C K.L.M.n base t K.P.x = tmv C K.L.M.n base s K.Q.x := by
      show toM _ _ _ = toM _ _ _; rw [ex]
    have y1 : tmv C K.L.M.n base t K.P.y = tmv C K.L.M.n base s K.Q.y := by
      show toM _ _ _ = toM _ _ _; rw [ey]
    rw [z1, z2, x1, y1]
    exact InvZ.of_rep1 rq


/-- `O.z = Q.z`: the accumulator's `ZZZ`, from the entry's `Z`. -/
theorem copyOz_ok (h : Layout K) {s : State} (hw : WsReg s base) :
    WP isa (.block (copy K.L.M.n K.O.z K.Q.z)) s fun t =>
      Kp [.r4] s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      wordsVal t.mem base K.O.z K.L.M.n = wordsVal s.mem base K.Q.z K.L.M.n ∧
      PV K t.mem base K.P = PV K s.mem base K.P ∧ PV K t.mem base K.Q = PV K s.mem base K.Q := by
  have nw := hw.nowrap
  obtain ⟨io, -, oq⟩ := sl_geom h .o .q
  obtain ⟨iq, -, -⟩ := sl_geom h .q .o
  obtain ⟨ip, -, -⟩ := sl_geom h .p .o
  obtain op := (sl_geom h .o .p).2.2 (Sl.ne (by decide))
  obtain oq' := oq (Sl.ne (by decide))
  simp only [Sl.pt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at io iq ip oq' op
  refine WP.mono (copy_ok K.L.M.n hw.ws hw.at3 io.2.2.2 iq.2.2.2 (by omega_using [io.2.2.1]) (by omega_using [iq.2.2.1])
    (by omega_using [oq'.2.2.2.2])) fun t ⟨e, kt, ot⟩ => ⟨kt, ?_, e, ?_, ?_⟩
  · exact (show Unch base _ s.mem t.mem from Outs.of_outside ot (List.mem_singleton_self _)).cover
      fun w hw => sl_cover h .o w (by
        rw [List.mem_singleton] at hw
        subst hw
        exact .tail _ (.tail _ (.head _)))
  · refine PV.of_words fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ot.wordsVal (by omega_using [op.2.2.1]) (by omega_using [ip.1.1, nw])
    · exact ot.wordsVal (by omega_using [op.2.2.2.1]) (by omega_using [ip.2.1.1, nw])
    · exact ot.wordsVal (by omega_using [op.2.2.2.2]) (by omega_using [ip.2.2.1, nw])
  · refine PV.of_words fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ot.wordsVal (by omega_using [oq'.2.2.1]) (by omega_using [iq.1.1, nw])
    · exact ot.wordsVal (by omega_using [oq'.2.2.2.1]) (by omega_using [iq.2.1.1, nw])
    · exact ot.wordsVal (by omega_using [oq'.2.2.2.2]) (by omega_using [iq.2.2.1, nw])

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

theorem eb_A (mem : Mem) (base : Addr) :
    Eb K.L.M.n C.p false mem base 9 = toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal mem base (aAt K.L.M.n) K.L.M.n) := by
  rw [Eb, enc_9]

/-- The bounds the XYZZ formulas read. -/
theorem boundsZ (h : HConfig K C P tbl st hb) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} (za : ZAt K C base s A)
    (lq : PLt K C base s.mem K.Q) :
    ∀ x ∈ rIdsZ, wordsVal s.mem base (enc K.L.M.n false x) K.L.M.n < C.p := by
  intro x hx
  by_cases h2 : x = 2
  · subst h2; rw [enc_2]; exact za.2.1
  · exact bounds8 h iv za.1 lq x (by
      simp only [rIdsZ, rIds, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      omega_using [hx, h2])

/-- What an XYZZ formula leaves in `P` and `O.z`: their bounds, and the values
`ops` computes. -/
theorem zOut_of {s t : State} {base : Addr} {ops : List FOp}
    (h2 : 2 ∈ validAfter ops rIdsZ) (h3 : 3 ∈ validAfter ops rIdsZ) (h4 : 4 ∈ validAfter ops rIdsZ)
    (h5 : 5 ∈ validAfter ops rIdsZ)
    (vt : ∀ j < 6, j ∈ validAfter ops rIdsZ → wordsVal t.mem base (enc K.L.M.n false j) K.L.M.n < C.p ∧
      Eb K.L.M.n C.p false t.mem base j = runOps ops (Eb K.L.M.n C.p false s.mem base) j) :
    PLt K C base t.mem K.P ∧ wordsVal t.mem base K.O.z K.L.M.n < C.p ∧
      tmv C K.L.M.n base t K.P.x = runOps ops (Eb K.L.M.n C.p false s.mem base) 3 ∧
      tmv C K.L.M.n base t K.P.y = runOps ops (Eb K.L.M.n C.p false s.mem base) 4 ∧
      tmv C K.L.M.n base t K.P.z = runOps ops (Eb K.L.M.n C.p false s.mem base) 5 ∧
      tmv C K.L.M.n base t K.O.z = runOps ops (Eb K.L.M.n C.p false s.mem base) 2 := by
  obtain ⟨l2, e2⟩ := vt 2 (by decide) h2
  obtain ⟨l3, e3⟩ := vt 3 (by decide) h3
  obtain ⟨l4, e4⟩ := vt 4 (by decide) h4
  obtain ⟨l5, e5⟩ := vt 5 (by decide) h5
  rw [eb_O2] at e2; rw [eb_P0] at e3; rw [eb_P1] at e4; rw [eb_P2] at e5
  rw [enc_2] at l2; rw [enc_3] at l3; rw [enc_4] at l4; rw [enc_5] at l5
  refine ⟨?_, l2, e3, e4, e5, e2⟩
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨l3, l4, l5⟩

/-- The accumulator plus `Q` in place by the incomplete XYZZ mixed addition,
on any curve, for a sum neither `O` nor the entry. -/
theorem zmaddPA_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A E : Point C}
    (hA : onCurve C A = true) (hE : onCurve C E = true)
    (za : ZAt K C base s A) (qa : QAt K C base s E) (hA0 : A ≠ .infinity) (hne : A ≠ E) :
    WP isa (opsCall K.F "zmadd" (maddZIP sId pId qId oId.z)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      ZAt K C base t (Spec.Weierstrass.add A E) := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "zmadd" zmadd_okW
    (boundsZ h iv za qa.1.1)) fun t ⟨kt, ut, rt, qt, _, _, vt⟩ => ⟨kt, ut, rt, qt, ?_⟩
  obtain ⟨lp, lo, ex, ey, ez, ezz⟩ := zOut_of (by decide) (by decide) (by decide) (by decide) vt
  refine ⟨lp, lo, ?_⟩
  obtain r := zmadd_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at r
  rw [ex, ey, ez, ezz, r.1, r.2.1, r.2.2.1, r.2.2.2, eb_P0, eb_P1, eb_P2, eb_O2, eb_Q0 h.layout,
    eb_Q1 h.layout]
  obtain eE := entry_affine hC qa.2.2 qa.1.2
  subst eE
  exact InvZ.maddAny hC hA hE za.2.2 hA0 hne

/-- The accumulator doubled in place, on any curve. -/
theorem zdblA_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} (hA : onCurve C A = true)
    (za : ZAt K C base s A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "zdbla" (dblZAIP sId pId oId.z)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      ZAt K C base t (Spec.Weierstrass.add A A) := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "zdbla" zdbl_okW
    (boundsZ h iv za lq)) fun t ⟨kt, ut, rt, qt, _, _, vt⟩ => ⟨kt, ut, rt, qt, ?_⟩
  obtain ⟨lp, lo, ex, ey, ez, ezz⟩ := zOut_of (by decide) (by decide) (by decide) (by decide) vt
  refine ⟨lp, lo, ?_⟩
  obtain r := zdbl_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at r
  obtain ea : Eb K.L.M.n C.p false s.mem base 9 = Fin.ofNat C.p C.a := by
    rw [eb_A, iv.coeffA, toM_mont h.unit]
  rw [ex, ey, ez, ezz, r.1, r.2.1, r.2.2.1, r.2.2.2, ea, eb_P0, eb_P1, eb_P2, eb_O2]
  exact InvZ.dblAny hC hA za.2.2

/-- The accumulator to homogeneous coordinates in `P`, for any sum: a triple
of it, or, for `O`, a zero `Z`. -/
theorem ztohS_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C}
    (za : ZAt K C base s A) (lq : PLt K C base s.mem K.Q) :
    WP isa (opsCall K.F "ztoh" (ztohIP pId oId.z)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem K.P ∧
      (Rep C (tmv C K.L.M.n base t K.P.x) (tmv C K.L.M.n base t K.P.y) (tmv C K.L.M.n base t K.P.z) A ∨
        (A = .infinity ∧ tmv C K.L.M.n base t K.P.z = 0)) := by
  refine WP.mono (callW4_ok h.layout iv.wsr h.fieldM h.fieldK h.modulus h.odd "ztoh" ztoh_okW
    (boundsZ h iv za lq)) fun t ⟨kt, ut, _, qt, _, _, vt⟩ => ⟨kt, ut, qt, ?_⟩
  obtain ⟨lp, -, ex, ey, ez, -⟩ := zOut_of (by decide) (by decide) (by decide) (by decide) vt
  refine ⟨lp, ?_⟩
  obtain r := ztoh_run (Eb K.L.M.n C.p false s.mem base)
  rw [Prod.mk.injEq, Prod.mk.injEq] at r
  rw [ex, ey, ez, r.1, r.2.1, r.2.2, eb_P0, eb_P1, eb_P2, eb_O2]
  exact invZ_toh hC za.2.2

/-! ## The top comb's entry -/

private theorem layH_linS {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    ownAt k + 64 + 6 * elemBytes k = own k ∧ own k + 64 * k = 4096 ∧ elemBytes k = 8 * k ∧
    b3At k + elemBytes k = ownAt k ∧ aAt k + elemBytes k = b3At k ∧
    qAt k + 3 * elemBytes k = aAt k ∧ pAt k + 3 * elemBytes k = qAt k ∧
    oAt k + 3 * elemBytes k = pAt k ∧ 1000 ≤ oAt k :=
  let ⟨a, b, c, d, e, f, g, h, i, _⟩ := lay_nums hk3 hk6
  ⟨a, b, c, d, e, f, g, h, i⟩

/-- `HConfig`'s side conditions of a comb's code, without its table's: those
the signed entry needs, for the top comb of `w'` teeth (`J = 1`). -/
structure TConfig (K : TCombCfg) (C : Curve) (st hb : Nat) : Prop where
  layout : Layout K
  fieldK : K.F.k = K.L.M.n
  fieldM : K.F.m = C.p
  modulus : ModOk K.L.M.n C.p
  unit : UnitMod C.p (2 ^ (64 * K.L.M.n))
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.L.M.n)) K.one = 1
  w2 : 2 ≤ K.w
  w9 : K.w < 9
  J15 : K.J < 2 ^ 15
  ws15 : K.w * st < 2 ^ 15
  bitsEnd : hb + K.w * st * K.J ≤ 4096
  bitsApart : ∀ r ∈ writes K, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb
  row : 16 * K.L.M.n * K.H < 2 ^ 15

theorem TConfig.loopApart {K : TCombCfg} {C : Curve} {st hb : Nat} (h : TConfig K C st hb) :
    ∀ r ∈ loopWrites K, hb + K.w * st * K.J ≤ r.1 ∨ r.1 + r.2 ≤ hb := by
  intro r hr
  obtain ⟨t, ht, h1, h2⟩ := h.layout.loop_cover r hr
  rcases h.bitsApart t ht with e | e
  · exact .inl (by omega_using [e, h1])
  · exact .inr (by omega_using [e, h2])

theorem TConfig.keep {K : TCombCfg} {C : Curve} {st hb : Nat} (h : TConfig K C st hb) {base T : Addr}
    {ws : List (BitVec 64)} {B a b : Nat} {s t : State} {rs : List Reg}
    (i : HInputs K base T ws B hb (K.w * st * K.J) a b s)
    (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (loopWrites K) s.mem t.mem)
    (syms : t.syms = s.syms) : HInputs K base T ws B hb (K.w * st * K.J) a b t :=
  i.keep h.layout h.loopApart (by have := h.bitsEnd; omega_using [this]) hd keep r3 mem syms

/-- `hentryT_ok`'s run, of any code `dg` for the digit and `sm` for the
sign's mask that give what `hdigit` and `hsignMask` give. -/
theorem hentryTG_ok (K : TCombCfg) {C : Curve} {P : Point C} {F : List (List (Nat × Nat))} {st hb : Nat}
    (h : TConfig K C st hb) (hC : Law C) {s : State} {base T : Addr} {ws : List (BitVec 64)} {B i c j J' a b : Nat}
    (inp : HInputs K base T ws B hb (K.w * st * K.J) a b s)
    (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hJ' : J' < 2 ^ 32) (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 8192⟩)
    (gj : s.gpr .r12 = BitVec.ofNat 64 j)
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) {dg sm : List Instr}
    (hdg : WP isa (.block dg) s fun t =>
      t.gpr .r9 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Kp [.r4, .r5, .r9, .r10] s t ∧ t.mem = s.mem)
    (hsm : ∀ a, Rk fnClob s a → WsReg a base →
      (∀ q < K.w * st * K.J, a.mem (off base (hb + q)) = if B.testBit q then 1 else 0) →
      WP isa (.block sm) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r10] a b ∧ b.mem = a.mem) :
    WP isa (.seq (.block dg) <| .seq (K.selectR .r12) <| .seq (subCall K.F K.neg K.zero K.Q.y) <|
      .seq (.block sm) (.block (sel K.L.M.n K.Q.y K.Q.y K.neg))) s fun t =>
      Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z],
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hfit : C.p ≤ 2 ^ (64 * K.L.M.n) := Nat.le_of_lt h.modulus.m_lt
  obtain hl := layH_linS h.layout.point.k3 h.layout.point.k6
  obtain ⟨hqx, hqy, hqz, hqa, hown, hown', -, -, hq4⟩ := q_lay h.layout
  have lo := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨rx, ry, rz, zlo, nlo⟩ := lo
  have nowrap := inp.wsr.nowrap
  have hbE := h.bitsEnd
  obtain hH15 : K.H + 1 ≤ 2 ^ 15 := by
    have := h.row
    have := Nat.le_mul_of_pos_left K.H (show 0 < 16 * K.L.M.n by have := h.layout.point.k3; omega_using [this])
    omega_arith
  refine WP.seq (WP.mono_syms hdg fun u ⟨gu, ku, mu⟩ syu => ?_)
  obtain iu : HInputs K base T ws B hb (K.w * st * K.J) a b u :=
    h.keep inp hd (ku.rk (rs' := fnClob)) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain htFu : TableMem u T (tableWords K C F) :=
    ⟨htF.fit, by rw [ku.rd, ku.wr]; exact htF.readable, by rw [mu]; exact htF.words⟩
  refine WP.seq (WP.mono_syms (selectTableR_ok K (row := .r12) (by decide) (by decide)
    (a := hIdx B K.w st c i + 1) iu.wsr hq4 h.layout.al.1
    (by omega_using [hl, hqx]) (by omega_using [hl, zlo]) (.inl (by omega_using [hqx, zlo]))
    (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero
    (by have := h.layout.point.k3; omega_using [this]) (by have := h.layout.point.k6; omega_using [hl]) hH15 h.row
    (by omega_using [hidx, hHd]) gu (by rw [ku.g]; exact gj) htFu iu.symbol hFl hFr hj hJ' hp hfit hdF)
    fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ouv : Unch base (loopWrites K) u.mem v.mem :=
    ov.unch.cover fun w hw' => by
      rw [List.mem_singleton] at hw'; subst hw'
      exact ⟨(oAt K.L.M.n, 72 * K.L.M.n), by simp [loopWrites], by dsimp only; omega_using [hqx],
        by dsimp only; omega_using [hqx]⟩
  obtain iv : HInputs K base T ws B hb (K.w * st * K.J) a b v := h.keep iu hd kv (by decide) ouv syv
  obtain ylt : wordsVal v.mem base K.Q.y K.L.M.n < C.p := by rw [yv]; exact Nat.mod_lt _ hp
  obtain oldR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    obtain lowx : x + 8 * K.L.M.n ≤ oAt K.L.M.n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    rw [ov.wordsVal (.inl (by omega_using [hqx, lowx])) (by omega_using [hl, lowx]), mu]
  obtain hbL := h.loopApart
  obtain mask : ∀ a, Rk fnClob v a → Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] v.mem a.mem →
      WP isa (.block sm) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 64) ∧ Kp [.r4, .r6, .r10] a b ∧
          b.mem = a.mem := by
    intro a ka ma
    obtain wa := iv.wsr.of_rk ka
    refine WP.mono (hsm a (((ku.rk (rs' := fnClob)).trans (kv.mono (by decide))).trans ka) wa fun q hq => ?_)
      fun t ⟨v', k', m'⟩ => ⟨v', k'.mono (by decide), m'⟩
    obtain an := hbL (K.neg, 8 * K.L.M.n) (by simp [loopWrites])
    obtain ao := hbL (ownAt K.L.M.n, 4096 - ownAt K.L.M.n) (by simp [loopWrites])
    dsimp only at an ao
    rw [ma.byte (fun w hw' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · rcases an with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])
        · rcases ao with e | e
          · exact .inl (by dsimp only; omega_using [e, hq, hl])
          · exact .inr (by dsimp only; omega_using [e, hl])) (by omega_using [hbE, hq]), iv.bits q hq]
  refine WP.mono (negate_ok K (hTop B K.w st c i = true) h.layout iv.wsr h.fieldM h.fieldK h.modulus iv.zero ylt
    mask) fun t ⟨kt, ot, rt, xt, yt, zt, pt⟩ => ?_
  refine ⟨((ku.rk (rs' := fnClob)).trans ((kv.mono (by decide)).trans kt)), ?_,
    fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_, ?_, ?_⟩
  · have ou : Unch base (loopWrites K) s.mem u.mem := by rw [mu]; exact Unch.refl _ _ _
    exact (ou.trans (ouv.trans ot)).cover fun w hw' => ⟨w, by
      simpa only [List.mem_append, or_self] using hw', Nat.le_refl _, Nat.le_refl _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [xt, yt, zt, xv, zv]
    refine ⟨Nat.mod_lt _ hp, ?_, h.one_lt⟩
    split
    · exact ylt
    · exact Nat.mod_lt _ hp
  · obtain hR : Rep C (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.x K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.y K.L.M.n))
        (toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal v.mem base K.Q.z K.L.M.n))
        (ptN C (combAt F j (hIdx B K.w st c i))) := by
      rw [xv, yv, zv, toM_mont h.unit, toM_mont h.unit, h.one]
      exact rep_affine' hC _ _
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [xt, yt, zt, hE]
    cases ht : hTop B K.w st c i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toM_negY ylt]
      exact Rep.negY hR
    · simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = 1
    rw [zt, zv, h.one]
  · intro x hx
    obtain px : x + 8 * K.L.M.n ≤ K.Q.x := by
      obtain ⟨-, -, he, -, -, -, hp, ho, -, -⟩ := lay_nums h.layout.point.k3 h.layout.point.k6
      simp only [TCombCfg.P, TCombCfg.O, ptAt, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega_using [he, hp, ho, hqx]
    rw [pt x hx, ov.wordsVal (.inl px) (by omega_using [hl, px, hqx, hqa, hown]), mu]


/-- The signed entry of row `j` (the row in `r12`) of a table `F` of `K`'s rows, whose signed point is
`[D]P` (`hE`), for round `i` from `r30 = i + 1` (`hentryR30`, `hb ≥ 1`). -/
theorem hentryTR_ok (K : TCombCfg) {C : Curve} {P : Point C} {F : List (List (Nat × Nat))} {st hb : Nat}
    (h : TConfig K C st hb) (hC : Law C) {s : State} {base T : Addr} {ws : List (BitVec 64)} {B i c j J' a b : Nat}
    (inp : HInputs K base T ws B hb (K.w * st * K.J) a b s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c) (g30 : s.gpr .r30 = BitVec.ofNat 64 (i + 1)) (hb1 : 1 ≤ hb)
    (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hJ' : J' < 2 ^ 32) (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 8192⟩)
    (gj : s.gpr .r12 = BitVec.ofNat 64 j)
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) :
    WP isa (K.hentryR30 hb st) s fun t =>
      Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z],
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  have hbE := h.bitsEnd
  exact hentryTG_ok K h hC inp hd htF hFl hFr hj hJ' hdF gj hE
    (hdigitR_ok K inp.wsr.ws inp.wsr.at3 h.w2 h.w9 h.ws15 hi hc (by omega_using [hbE]) hb1 gc g30 inp.bits)
    fun a ka wa hbits => hsignMaskR_ok K wa.ws wa.at3 (by have := h.w2; omega_using [this]) h.ws15 hi hc
      (by omega_using [hbE]) hb1 (by rw [ka.g]; exact gc) (by rw [ka.g]; exact g30) hbits

end

/-! ## The end: homogeneous coordinates, and `O` -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb : Nat}

/-- `R = P`, and `(0 : 1 : 0)` if its `Z` is zero. -/
theorem outS_ok (h : HConfig K C P tbl st hb) (hC : Law C) {s : State} {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (iv : HCurveInputs K C tbl base T B hb st s) {A : Point C} (lp : PLt K C base s.mem K.P)
    (hp : Rep C (tmv C K.L.M.n base s K.P.x) (tmv C K.L.M.n base s K.P.y) (tmv C K.L.M.n base s K.P.z) A ∨
        (A = .infinity ∧ tmv C K.L.M.n base s K.P.z = 0)) (qo : QOk K C base s) :
    WP isa (.block (copyPt K.L.M.n K.L.R K.P ++ K.zeroFix)) s fun t => Rk fnClob s t ∧
      Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z) A := by
  apply WP.of_syms
  rw [WP.block_append_iff]
  refine WP.mono_syms (copy4_ok h.layout iv.wsr .r .p) fun u ⟨ku, uu, cu⟩ syu => ?_
  obtain iu := h.keep iv hd (ku.rk (rs' := fnClob)) (by decide) uu syu
  obtain ep : PV K u.mem base K.L.R = PV K s.mem base K.P := cu .r
  obtain lu : PLt K C base u.mem K.L.R := lp.congr ep
  obtain qu : QOk K C base u := qo.congr (cu .q)
  simp only [PV, Prod.mk.injEq] at ep
  obtain ⟨epx, epy, epz⟩ := ep
  have hk3 := h.layout.point.k3
  have hk6 := h.layout.point.k6
  obtain ⟨hqx, hqy, hqz, hqa, -, -, -, -, hq4⟩ := q_lay h.layout
  have nums := lay_nums hk3 hk6
  have hR := h.layout.point
  obtain ⟨-, -, -, -, -, rxl, ryl, rzl⟩ := hR.al
  have rne := hR.rne
  have rx := hR.rx
  have ry := hR.ry
  have rz := hR.rz
  have low := h.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have za := h.layout.zeroApart
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at za
  obtain ⟨zax, zay, zaz⟩ := za
  obtain ⟨zal, -⟩ := h.layout.al
  unfold TCombCfg.zeroFix
  rw [WP.block_append_iff]
  refine WP.mono (zMask_ok K iu.wsr.ws iu.wsr.at3 (by omega_using [hk3]) rzl (by omega_using [nums, rz]))
    fun v ⟨e₁, k₁, m₁⟩ => ?_
  rw [nzMask_eq] at e₁
  refine WP.mono (selPt_ok' (k₁.ws iu.wsr.ws) (k₁.at iu.wsr.at3) _ e₁ (n := K.L.M.n) (o := K.L.R)
    (a := ⟨K.zero, K.Q.z, K.zero⟩) (b := K.L.R)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega_using [rxl, ryl, rzl, zal, hq4, hqz])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega_using [nums, rx, ry, rz, zlo, hqx, hqz, hqa])
    rne
    (by dsimp only; omega_using [zax, zaz, nums, rx, ry, rz, hqx, hqz])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega_using [zax, zay, rne, nums, rx, ry, hqx, hqz]))
    fun t ⟨x, y, z, kt, ot⟩ _ => ?_
  rw [m₁] at x y z ot
  have hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain zv : wordsVal u.mem base K.zero K.L.M.n = 0 := iu.zero
  obtain qzl : wordsVal u.mem base K.Q.z K.L.M.n < C.p := qu.1 _ (by simp)
  refine ⟨((ku.rk (by decide)).trans (k₁.rk (by decide))).trans (kt.rk (by decide)),
    unch_lw uu (Unch.cover (by exact ot) fun w hw => ?_), ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact ⟨_, by simp [loopWrites], Nat.le_refl _, Nat.le_refl _⟩
  · simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lu ⊢
    rw [x, y, z]
    refine ⟨?_, ?_, ?_⟩ <;> split
    all_goals first | omega_using [lu.1, lu.2.1, lu.2.2] | rw [zv]; exact hp0 | exact qzl
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) A
    rw [x, y, z]
    have hu := h.unit
    simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lp
    by_cases hz : wordsVal u.mem base K.L.R.z K.L.M.n = 0
    · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, zv]
      obtain hA : A = .infinity := by
        rcases hp with hr | ⟨hA, -⟩
        · cases A with
          | infinity => rfl
          | affine _ _ =>
            refine absurd ?_ hr.1
            show toM _ _ _ = 0
            rw [← epz, hz]; exact toM_zero _ _
        · exact hA
      subst hA
      refine ⟨toM_zero _ _, ?_, toM_zero _ _⟩
      have q1 : toM C.p (2 ^ (64 * K.L.M.n)) (wordsVal u.mem base K.Q.z K.L.M.n) = 1 := qu.2
      rw [q1]; exact hC.one_ne_zero
    · simp only [hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      rw [epx, epy, epz]
      rcases hp with hr | ⟨-, h0⟩
      · exact hr
      · refine absurd ?_ hz
        rw [epz]
        exact (toM_eq_zero_iff hu lp.2.2).mp h0

end

/-! ## The comb -/

theorem b3_neS {f : CombForm} (h : f ≠ .m3) (b : Nat) : f.b3 b = 3 * b := by
  cases f
  · rfl
  · exact absurd rfl h
  · rfl

end VG.Proof.Weierstrass.PPC64LE.TCombS
