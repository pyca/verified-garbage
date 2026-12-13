module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TCombS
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
# Hamburg's signed comb with one accumulator and a narrower top comb, on PPC64LE

`combS` (`Impl/Weierstrass/PPC64LE/TCombS.lean`): two rounds of `J` combs of
`w` teeth and a top comb of `w'`, the rounds' widths `ts = J × w ++ [w']`
(`Proof/Weierstrass/HambShort.lean`), into one XYZZ accumulator in the
point functions' `P` and `O.z` (`ZAt`). Every addition is the incomplete
mixed one, madd-2008-s (`zmaddPA_ok`, `InvZ.maddAny`, for any `a`), exact by
`gamb_r1` and `gamb_r0` but the last, which the caller's `LastSafe` makes
exact; the one doubling is dbl-2008-s-1's, for any `a` (`zdblA_ok`,
`InvZ.dblAny`). The top comb's entry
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

/-- The full combs' rows cut in rows of `k`, `M` each, then the top comb's. -/
def topTbl (k M J : Nat) (tbl : List (List (Nat × Nat))) : List (List (Nat × Nat)) :=
  (tbl.take J).flatMap (chunkS k M) ++ [tbl.getD J []]

theorem topTbl_length (k M J : Nat) (tbl : List (List (Nat × Nat))) (hl : tbl.length = J + 1) :
    (topTbl k M J tbl).length = J * M + 1 := by
  simp only [topTbl, List.length_append, List.length_flatMap, chunkS_length, List.length_singleton]
  rw [List.map_const', List.sum_replicate_nat, List.length_take, Nat.min_eq_left (by omega_using [hl])]

theorem take_getD_eq {α : Type} {l : List α} {J : Nat} {d : α} (hl : l.length = J + 1) :
    l = l.take J ++ [l.getD J d] := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  by_cases hi : i < J
  · rw [List.getElem_append_left (by simp only [List.length_take]; omega_using [hi, hl]), List.getElem_take]
  · obtain rfl : i = J := by omega_using [hi, h1, hl]
    rw [List.getElem_append_right (by simp only [List.length_take]; omega_using [hl])]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.length_take, Nat.min_eq_left (show i ≤ l.length by omega_using [hl]), Nat.sub_self,
      List.getElem_singleton]

theorem topTbl_words (n R p k M J : Nat) (tbl : List (List (Nat × Nat))) (hl : tbl.length = J + 1)
    (hr : ∀ j < J, (tbl.getD j []).length = k * M) :
    tcombWords n R p (topTbl k M J tbl) = tcombWords n R p tbl := by
  conv => rhs; rw [take_getD_eq (d := []) hl]
  simp only [topTbl, tcombWords, List.flatMap_append, List.flatMap_assoc]
  congr 1
  apply flatMap_congr'
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  simp only [List.length_take] at hj
  rw [chunkS_flatMap, List.take_of_length_le]
  rw [List.getElem_take, ← hr j (by omega_using [hj]), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega_using [hj, hl]), Option.getD_some]

theorem topTbl_top (k M J : Nat) (tbl : List (List (Nat × Nat))) (hl : tbl.length = J + 1) (m : Nat) :
    combAt (topTbl k M J tbl) (J * M) m = combAt tbl J m := by
  have hlen : ((tbl.take J).flatMap (chunkS k M)).length = J * M := by
    have := topTbl_length k M J tbl hl
    simp only [topTbl, List.length_append, List.length_singleton] at this
    omega_using [this]
  simp only [combAt, topTbl]
  rw [getD_app_r (by omega_using [hlen]), hlen, Nat.sub_self]
  rfl

theorem topTbl_rows (k M J : Nat) (tbl : List (List (Nat × Nat))) (hl : tbl.length = J + 1)
    (hr : ∀ j < J, (tbl.getD j []).length = k * M) (htop : (tbl.getD J []).length = k) :
    ∀ j < J * M + 1, ((topTbl k M J tbl).getD j []).length = k := by
  induction J generalizing tbl with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega_using [hj]
    simpa [topTbl] using htop
  | succ J ih =>
    intro j hj
    obtain ⟨r, rs, rfl⟩ : ∃ r rs, tbl = r :: rs := by
      cases tbl with
      | nil => simp at hl
      | cons r rs => exact ⟨r, rs, rfl⟩
    have hrs : rs.length = J + 1 := by simpa using hl
    have e : topTbl k M (J + 1) (r :: rs) = chunkS k M r ++ topTbl k M J rs := by
      simp [topTbl, List.take_succ_cons, List.flatMap_cons, List.append_assoc]
    rw [e]
    have hr0 : r.length = k * M := by simpa using hr 0 (by omega_using [])
    by_cases hjm : j < M
    · rw [getD_app_l (by rw [chunkS_length]; exact hjm)]
      exact chunkS_getD_length k M r (by omega_using [hr0]) j hjm
    · rw [getD_app_r (by rw [chunkS_length]; omega_using [hjm]), chunkS_length]
      exact ih rs hrs (fun j hj => by simpa using hr (j + 1) (by omega_using [hj])) (by simpa using htop) _
        (by rw [Nat.succ_mul] at hj; omega_using [hj, hjm])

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


/-- The top comb's signed entry, of comb `c = r31` from row `j = r12` of `F`, in round `i`. -/
theorem hentryT_ok (K : TCombCfg) {C : Curve} {P : Point C} {F : List (List (Nat × Nat))} {st hb : Nat}
    (h : TConfig K C st hb) (hC : Law C) {s : State} {base T : Addr} {ws : List (BitVec 64)} {B i c j J' a b : Nat}
    (inp : HInputs K base T ws B hb (K.w * st * K.J) a b s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r31 = BitVec.ofNat 64 c)
    (hd : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hJ' : J' < 2 ^ 32) (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 8192⟩)
    (gj : s.gpr .r12 = BitVec.ofNat 64 j)
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) :
    WP isa (K.hentryR hb st i) s fun t =>
      Rk fnClob s t ∧ Unch base (loopWrites K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 ∧
      (∀ x ∈ [K.P.x, K.P.y, K.P.z, K.O.x, K.O.y, K.O.z],
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  have hbE := h.bitsEnd
  exact hentryTG_ok K h hC inp hd htF hFl hFr hj hJ' hdF gj hE
    (hdigit_ok K inp.wsr.ws inp.wsr.at3 h.w2 h.w9 h.ws15 hi hc (by omega_using [hbE]) gc inp.bits)
    fun a ka wa hbits => hsignMask_ok K wa.ws wa.at3 (by have := h.w2; omega_using [this]) h.ws15 hi hc
      (by omega_using [hbE]) (by rw [ka.g]; exact gc) hbits

/-- `hentryT_ok` for round `i` from `r30 = i + 1` (`hentryR30`, `hb ≥ 1`). -/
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

/-! ## The rounds -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb hbT : Nat}

/-- Before comb `j - 1` of a round (`r31 = j`): the inputs of the full combs
(`K`) and of the top comb (`Kt`, of `B'` at `hbT`) kept, `P` holding a
Jacobian triple of `[z]P`, `Q` below `p`. -/
structure SInv (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (Kt : TCombCfg)
    (ws : List (BitVec 64)) (base T : Addr) (B B' hb hbT : Nat) (s₀ : State) (z : Int) (j : Nat) (s : State) :
    Prop where
  ab : ABase K C tbl base T B hb 2 s₀ s
  top : HInputs Kt base T ws B' hbT (Kt.w * 2 * Kt.J) (C.a * 2 ^ (64 * K.L.M.n) % C.p)
    ((CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p) s
  r31 : s.gpr .r31 = BitVec.ofNat 64 j
  acc : ZAt K C base s (zmul z P)
  q : QOk K C base s

/-- `SInv` after a step that changed only `fnClob` and `loopWrites`. -/
theorem SInv.next (h : HConfig K C P tbl 2 hb) {Kt : TCombCfg} (hT : TConfig Kt C 2 hbT)
    (hLw : loopWrites Kt = loopWrites K) {ws : List (BitVec 64)} {base T : Addr} {B B' : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
    {s₀ s t : State} {z z' : Int} {j j' : Nat} (I : SInv K C P tbl Kt ws base T B B' hb hbT s₀ z j s)
    (k : Rk powClob s t) (U : Unch base (loopWrites K) s.mem t.mem) (sy : t.syms = s.syms)
    (g : t.gpr .r31 = BitVec.ofNat 64 j') (ja : ZAt K C base t (zmul z' P)) (lq : QOk K C base t) :
    SInv K C P tbl Kt ws base T B B' hb hbT s₀ z' j' t :=
  ⟨I.ab.next h hd k U sy, hT.keep I.top hdw k (by decide) (by rw [hLw]; exact U) sy, g, ja, lq⟩

/-- Comb `j - 1` of round `i`: `r31 -= 1`, its entry added to `P`, for a sum
`[z]P` neither `O` nor the entry. -/
theorem stepS_ok (h : HConfig K C P tbl 2 hb) (hC : Law C) {Kt : TCombCfg} (hT : TConfig Kt C 2 hbT)
    (hLw : loopWrites Kt = loopWrites K) {ws : List (BitVec 64)} {base T : Addr} {B B' i j : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩)
    {s₀ s : State} {z : Int} (I : SInv K C P tbl Kt ws base T B B' hb hbT s₀ z j s)
    (hi : i < 2) (hj : 1 ≤ j) (hJ : j ≤ K.J)
    (h0 : zmul z P ≠ .infinity) (hne : zmul z P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa (K.stepS hb i) s fun t =>
      SInv K C P tbl Kt ws base T B B' hb hbT s₀ (z + hDig B K.w 2 (j - 1) i) (j - 1) t := by
  apply WP.of_syms
  unfold TCombCfg.stepS
  refine WP.seq (wp_decCounter hj I.r31 (WP.block_nil ?_))
  generalize hu : s.write .r31 (BitVec.ofNat 64 (j - 1)) = u
  obtain ku : Kp [.r31] s u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 (j - 1) := by rw [← hu]; simp only [write_gpr, ite_true]
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  obtain Iu : SInv K C P tbl Kt ws base T B B' hb hbT s₀ z (j - 1) u :=
    I.next h hT hLw hd hdw (ku.rk (by decide)) (by rw [mu]; exact Unch.refl _ _ _) syu gu
      (I.acc.congr (by rw [mu]) (by rw [mu])) (I.q.congr (by rw [mu]))
  obtain hP := h.hamb.onP
  refine WP.seq (WP.mono_syms (hentry_ok K h hC Iu.ab.inp hi (by omega_using [hj, hJ]) gu hd)
    fun v ⟨kv, ov, _, lv, pv, zv, pk⟩ syv => ?_)
  obtain iv := h.keep Iu.ab.inp hd kv (by decide) ov syv
  obtain epv : PV K v.mem base K.P = PV K u.mem base K.P := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  obtain qv : QAt K C base v (zmul (hDig B K.w 2 (j - 1) i) P) := ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  refine WP.mono_syms (zmaddPA_ok h hC iv (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
    (Iu.acc.congr epv (pk _ (by simp))) qv h0 hne) fun t ⟨kt, ut, _, qt, pt⟩ syt _ => ?_
  refine Iu.next h hT hLw hd hdw ((kv.mono (by decide)).trans (kt.mono (by decide)))
    (unch_lw ov ut) (by rw [syt, syv]) (by rw [kt.g, kv.g]; exact gu) ?_ (qv.1.congr qt)
  rw [← hC.add_zmul hP]; exact pt


/-- A round's combs from the top one down. -/
theorem stepLoopS_ok (h : HConfig K C P tbl 2 hb) (hC : Law C) {Kt : TCombCfg} (hT : TConfig Kt C 2 hbT)
    (hLw : loopWrites Kt = loopWrites K) {ws : List (BitVec 64)} {base T : Addr} {B B' i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * ws.length⟩ ⟨base, 8192⟩) (hi : i < 2) (f : Nat → Int)
    (hf : ∀ j, 1 ≤ j → j ≤ K.J → f (j - 1) = f j + hDig B K.w 2 (j - 1) i)
    (hs : ∀ j, 1 ≤ j → j ≤ K.J → zmul (f j) P ≠ .infinity ∧ zmul (f j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P)
    {s₀ s : State} (I : SInv K C P tbl Kt ws base T B B' hb hbT s₀ (f K.J) K.J s) :
    WP isa (.loop (K.stepS hb i) more) s fun t => SInv K C P tbl Kt ws base T B B' hb hbT s₀ (f 0) 0 t := by
  have hJ2 := h.J2
  refine countLoop_ok (Inv := fun j t => SInv K C P tbl Kt ws base T B B' hb hbT s₀ (f j) j t)
    (fun j t L => L.r31) (fun j t h1 h2 L => ?_) (fun t L => L) (by omega_using [hJ2])
    (by have := h.J15; omega_using [this]) I
  obtain ⟨s0, s1⟩ := hs j h1 h2
  refine WP.mono (stepS_ok h hC hT hLw hd hdw L hi h1 h2 s0 s1) fun t ht => ?_
  rw [hf j h1 h2]; exact ht

end

/-- The top comb's entry, from row `J M` of the table in rows of `k`. -/
theorem top_entry {C : Curve} {P : Point C} {w J w' : Nat} {tbl : List (List (Nat × Nat))}
    (hR : GRows C P (sSpec w J w') tbl) (M B i : Nat) :
    zmul (gDig B (J * w) w' i) P =
      if hTop (B >>> (2 * (J * w))) w' 2 0 i then
        ptN C (combAt (topTbl (2 ^ (w' - 1)) M J tbl) (J * M) (hIdx (B >>> (2 * (J * w))) w' 2 0 i))
      else negPt (ptN C (combAt (topTbl (2 ^ (w' - 1)) M J tbl) (J * M)
        (hIdx (B >>> (2 * (J * w))) w' 2 0 i))) := by
  have hl : tbl.length = J + 1 := by rw [hR.len, sSpec_length]
  have := gDig_pt hR (r := J) (by rw [sSpec_length]; omega_using []) B i
  rw [sSpec_top] at this
  rw [this, hTop_shift, hIdx_shift, topTbl_top _ _ _ _ hl]

/-! ## A round -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb w' : Nat}

/-- What the round's top comb needs, but the scalar's bits and the state. -/
structure STop (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (hb w' : Nat) : Prop where
  cfg : HConfig K C P (tbl.take K.J) 2 hb
  top : TConfig (K.topK w') C 2 (hb + 2 * K.w * K.J)
  lw : loopWrites (K.topK w') = loopWrites K
  rows : GRows C P (sSpec K.w K.J w') tbl
  w1 : 1 ≤ w'
  ww : w' ≤ K.w
  row15 : K.J * 2 ^ (K.w - w') + 1 < 2 ^ 15

/-- The top comb's inputs: the bits from comb `J`'s, the whole table. -/
abbrev TInputs (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb w' : Nat)
    (s : State) : Prop :=
  HInputs (K.topK w') base T (tableWords K C tbl) (B >>> (2 * (K.J * K.w))) (hb + 2 * K.w * K.J)
    ((K.topK w').w * 2 * (K.topK w').J) (C.a * 2 ^ (64 * K.L.M.n) % C.p)
    ((CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p) s

/-- `SInv` of a round of the top comb `w'`. -/
abbrev SInvT (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb w' : Nat) (s₀ : State) (z : Int) (j : Nat) (s : State) : Prop :=
  SInv K C P (tbl.take K.J) (K.topK w') (tableWords K C tbl) base T B (B >>> (2 * (K.J * K.w))) hb
    (hb + 2 * K.w * K.J) s₀ z j s

/-- Round `i`'s top comb: its entry to `Q`, then loaded into `P` (`fst`) or
added to it. -/
theorem topS_ok (h : STop K C P tbl hb w') (hC : Law C) {base T : Addr} {B i : Nat} {fst : Bool}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hi : i < 2)
    {s₀ s : State} (ab : ABase K C (tbl.take K.J) base T B hb 2 s₀ s) (top : TInputs K C tbl base T B hb w' s)
    {z : Int} (hacc : fst = false → ZAt K C base s (zmul z P) ∧ zmul z P ≠ .infinity ∧
      zmul z P ≠ zmul (gDig B (K.J * K.w) w' i) P) :
    WP isa (K.topS hb w' i fst) s fun t =>
      SInvT K C P tbl base T B hb w' s₀ ((if fst then 0 else z) + gDig B (K.J * K.w) w' i) 0 t := by
  apply WP.of_syms
  unfold TCombCfg.topS
  have hl : tbl.length = K.J + 1 := by rw [h.rows.len, sSpec_length]
  have hrow := h.row15
  obtain hkM : 2 ^ (w' - 1) * 2 ^ (K.w - w') = 2 ^ (K.w - 1) := by
    rw [← Nat.pow_add]; congr 1; have a1 := h.w1; have a2 := h.ww; omega_using [a1, a2]
  obtain hfr : ∀ j < K.J, (tbl.getD j []).length = 2 ^ (w' - 1) * 2 ^ (K.w - w') := fun j hj => by
    rw [hkM]
    have := h.rows.lenR j (by rw [sSpec_length]; omega_using [hj])
    rwa [sSpec_lo hj] at this
  obtain htop : (tbl.getD K.J []).length = 2 ^ (w' - 1) := by
    have := h.rows.lenR K.J (by rw [sSpec_length]; omega_using [])
    rwa [sSpec_top] at this
  obtain hw : tableWords (K.topK w') C (topTbl (2 ^ (w' - 1)) (2 ^ (K.w - w')) K.J tbl) = tableWords K C tbl :=
    topTbl_words _ _ _ _ _ _ tbl hl hfr
  refine WP.seq (wp_step (exec_li (show (0 : Nat) < 2 ^ 15 by decide)) (wp_step (exec_li (show K.topRow w' < 2 ^ 15 by
    unfold TCombCfg.topRow; omega_using [hrow])) (WP.block_nil ?_)))
  generalize hu : (s.write .r31 (BitVec.ofNat 64 0)).write .r12 (BitVec.ofNat 64 (K.topRow w')) = u
  obtain ku : Kp [.r31, .r12] s u := by
    rw [← hu]; exact (Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 0 := by rw [← hu]; simp only [write_gpr]; rfl
  obtain gu12 : u.gpr .r12 = BitVec.ofNat 64 (K.J * 2 ^ (K.w - w')) := by
    rw [← hu]; simp only [write_gpr, ite_true]; rfl
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  obtain abu := ab.next h.cfg hd (ku.rk (by decide)) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain topu : TInputs K C tbl base T B hb w' u :=
    h.top.keep top hdw (ku.rk (rs' := [.r31, .r12])) (by decide) (by rw [h.lw, mu]; exact Unch.refl _ _ _) syu
  obtain hP := h.rows.onP
  refine WP.seq (WP.mono_syms (hentryT_ok (K.topK w') h.top hC (F := topTbl (2 ^ (w' - 1)) (2 ^ (K.w - w')) K.J tbl)
    (J' := K.J * 2 ^ (K.w - w') + 1) (j := K.J * 2 ^ (K.w - w')) (c := 0) topu hi Nat.one_pos gu hdw
    (by rw [hw]; exact topu.table) (topTbl_length _ _ _ _ hl)
    (topTbl_rows _ _ _ _ hl hfr htop) (by omega_using []) (by omega_using [hrow]) (by rw [hw]; exact hdw) gu12
    (top_entry h.rows (2 ^ (K.w - w')) B i)) fun v ⟨kv, ov, _, lv, pv, zv, pk⟩ syv => ?_)
  obtain abv := abu.next h.cfg hd (kv.mono (by decide)) (by rw [← h.lw]; exact ov) syv
  obtain topv : TInputs K C tbl base T B hb w' v := h.top.keep topu hdw kv (by decide) ov syv
  obtain gv : v.gpr .r31 = BitVec.ofNat 64 0 := by rw [kv.g, gu]
  obtain epv : PV K v.mem base K.P = PV K u.mem base K.P := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain qv : QAt K C base v (zmul (gDig B (K.J * K.w) w' i) P) := ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  cases fst with
  | true =>
    simp only [↓reduceIte, Int.zero_add]
    rw [WP.block_append_iff]
    refine WP.mono_syms (copy4_ok h.cfg.layout abv.inp.wsr .p .q) fun u ⟨ku, uu, cu⟩ syu => ?_
    obtain abu := abv.next h.cfg hd (ku.rk (by decide)) uu syu
    obtain topu := h.top.keep topv hdw (ku.rk (rs' := [.r4])) (by decide) (by rw [h.lw]; exact uu) syu
    refine WP.mono_syms (copyOz_ok h.cfg.layout abu.inp.wsr) fun t ⟨kt, ut, et, pt, qt⟩ syt _ => ?_
    exact ⟨abu.next h.cfg hd (kt.rk (by decide)) ut syt,
      h.top.keep topu hdw (kt.rk (rs' := [.r4])) (by decide) (by rw [h.lw]; exact ut) syt,
      by rw [kt.g, ku.g, gv], ZAt.of_q qv (pt.trans (cu .p)) (et.trans (congrArg (fun x : Nat × Nat × Nat => x.2.2) (cu .q))),
      qv.1.congr (qt.trans (cu .q))⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ja, h0, hne⟩ := hacc rfl
    refine WP.mono_syms (zmaddPA_ok h.cfg hC abv.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
      (ja.congr (epv.trans (by rw [mu]))
        ((pk K.O.z (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).trans (by rw [mu]; rfl))) qv h0 hne)
      fun t ⟨kt, ut, _, qt, pt⟩ syt _ => ?_
    refine ⟨abv.next h.cfg hd (kt.mono (by decide)) ut syt,
      h.top.keep topv hdw kt (by decide) (by rw [h.lw]; exact ut) syt, by rw [kt.g, gv], ?_, qv.1.congr qt⟩
    rw [← hC.add_zmul hP]; exact pt


/-- Round `i`: the top comb, then the full combs from `J - 1` down. -/
theorem roundS_ok (h : STop K C P tbl hb w') (hC : Law C) {base T : Addr} {B i : Nat} {fst : Bool}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hi : i < 2)
    {s₀ s : State} (ab : ABase K C (tbl.take K.J) base T B hb 2 s₀ s) (top : TInputs K C tbl base T B hb w' s)
    {z : Int} (hacc : fst = false → ZAt K C base s (zmul z P) ∧ zmul z P ≠ .infinity ∧
      zmul z P ≠ zmul (gDig B (K.J * K.w) w' i) P)
    (hs : ∀ j, 1 ≤ j → j ≤ K.J →
      zmul ((if fst then 0 else z) + gPart B (sTs K.w K.J w') i j) P ≠ .infinity ∧
      zmul ((if fst then 0 else z) + gPart B (sTs K.w K.J w') i j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa (K.roundS hb w' i fst) s fun t =>
      SInvT K C P tbl base T B hb w' s₀ ((if fst then 0 else z) + gPart B (sTs K.w K.J w') i 0) 0 t := by
  apply WP.of_syms
  unfold TCombCfg.roundS
  refine WP.seq (WP.mono_syms (topS_ok h hC hd hdw hi ab top hacc) fun u Iu syu => ?_)
  have hJ15 := h.cfg.J15
  refine WP.seq (wp_step (exec_li (show K.J < 2 ^ 15 from hJ15)) (WP.block_nil ?_))
  obtain kv : Kp [.r31] u (u.write .r31 (BitVec.ofNat 64 K.J)) := Kp.write _ _ (by decide)
  obtain Iv : SInvT K C P tbl base T B hb w' s₀
      ((if fst then 0 else z) + gPart B (sTs K.w K.J w') i K.J) K.J (u.write .r31 (BitVec.ofNat 64 K.J)) := by
    rw [gPart_topS]
    exact Iu.next h.cfg h.top h.lw hd hdw (kv.rk (by decide)) (Unch.refl _ _ _) rfl
      (by simp only [write_gpr, ite_true]) (Iu.acc.congr rfl rfl) (Iu.q.congr rfl)
  exact WP.mono_syms (stepLoopS_ok h.cfg hC h.top h.lw hd hdw hi
    (fun j => (if fst then 0 else z) + gPart B (sTs K.w K.J w') i j)
    (fun j h1 h2 => by simp only [gPart_stepS h1 h2, Int.add_assoc]) hs Iv) fun t ht _ _ => ht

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

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb w' : Nat}

/-- The signed comb of one accumulator and a top comb of `w'` teeth:
`R = [2 gPart 1 + gPart 0]P` (`gTotal`), from the `2 (w J + w')` bits of
`B` at `hb`, reduced, with only the registers of `powClob` and the memory of
`writes` changed, for `B` whose last addition is exact (`hlast`). -/
theorem combS_ok (h : STop K C P tbl hb w') (hC : Law C) (hS : SSafe C (2 * (K.w * K.J + w')))
    {s : State} {base T : Addr} {B : Nat}
    (hw : WsReg s base) (ht : TableMem s T (tableWords K C tbl)) (sym : s.syms K.tsym = T)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < 2 * (K.w * K.J + w'), s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p)
    (hlast : ¬ (C.n : Int) ∣ (2 * gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 0 1 -
      gDig B 0 K.w 0)) :
    WP isa (K.combS hb w' (CombForm.ofA C.p C.a) bm) s fun t =>
      Rk powClob s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (2 * gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 0 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combS
  obtain hc := h.cfg
  have hl : tbl.length = K.J + 1 := by rw [h.rows.len, sSpec_length]
  obtain htbl := take_getD_eq (d := []) hl
  obtain htT : TableMem s T (tableWords K C (tbl.take K.J)) := by
    rw [htbl, tableWords_append] at ht; exact tableMem_prefix ht
  obtain hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩ := by
    rw [htbl, tableWords_append] at hdF
    exact hdF.sub_left (Region.sub_prefix (by rw [List.length_append]; omega_using []))
  have hk3 := hc.layout.point.k3
  have hk6 := hc.layout.point.k6
  obtain ⟨h1, h2, he, hb3, ha, hq, hp, ho, h1000, -⟩ := lay_nums hk3 hk6
  have low := hc.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have nowrap := hw.nowrap
  have hbE := hc.bitsEnd
  have hbT := h.top.bitsEnd
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt hc.modulus.m_lt)
  refine WP.seq (wp_append (WP.mono_syms (ladderSetup_ok hw hc.layout.point) fun u₀ ⟨ku₀, ou₀, cp⟩ syu₀ => ?_))
  refine WP.mono_syms (formSetup_ok K hc.layout (hw.of_kp ku₀) (CombForm.ofA C.p C.a) bmlt)
    fun u ⟨ku₁, ob, bv, bm'⟩ syu₁ => ?_
  obtain ku : Kp [.r4, .r11] s u := (ku₀.mono (by decide)).trans (ku₁.mono (by decide))
  obtain syu : u.syms = s.syms := by rw [syu₁, syu₀]
  obtain ou : Unch base (writes K) s.mem u.mem := by
    refine (ou₀.trans ob.unch).cover fun w hw' => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨_, by simp [writes], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(oAt K.L.M.n, 4096 - oAt K.L.M.n), by simp [writes], by dsimp only; omega_using [hb3, ha, hq, hp, ho],
        by dsimp only; omega_using [h1, h2, he, hb3, ha, hq, hp, ho]⟩
  obtain ua : wordsVal u.mem base (aAt K.L.M.n) K.L.M.n = wordsVal s.mem base K.L.S.a K.L.M.n := by
    rw [ob.wordsVal (.inl (by omega_using [he, hb3, ha])) (by omega_using [h1, h2, he, hb3, ha, nowrap]), cp.2.2.2.1]
  obtain ub : wordsVal u.mem base (b3At K.L.M.n) K.L.M.n =
      (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
    by_cases hf3 : CombForm.ofA C.p C.a = .m3
    · rw [bv hf3, hbm, hf3]; rfl
    · rw [bm' hf3, cp.2.2.2.2, coeffB, b3_neS hf3]
  obtain zu : wordsVal u.mem base K.zero K.L.M.n = 0 := by
    rw [ou.wordsVal (by
        intro r hr
        simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact hc.layout.zeroApart _ (by simp)
        · exact hc.layout.zeroApart _ (by simp)
        · exact hc.layout.zeroApart _ (by simp)
        · exact (hc.layout.negApart K.zero (by simp)).symm
        · exact .inl zlo) (by omega_using [h1, h2, he, hb3, ha, hq, hp, ho, zlo]), zero]
  obtain iu : HCurveInputs K C (tbl.take K.J) base T B hb 2 u := by
    refine ⟨hw.of_kp ku, htT.unch (by rw [ku.rd, ku.wr]) ou (fun w hw' => by
        have := hc.layout.bounded w hw'; omega_using [this]) hd, by rw [syu]; exact sym, zu, ?_, ?_, ub⟩
    · intro q hq'
      rw [ou.byte (fun w hw' => by
          rcases hc.bitsApart w hw' with e | e
          · exact .inl (by omega_using [e, hq'])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq']),
        bits q (by rw [Nat.mul_comm K.w 2, Nat.mul_assoc] at hq'; omega_using [hq'])]
    · rw [ua]; exact coeffA
  obtain tu : TInputs K C tbl base T B hb w' u := by
    refine ⟨hw.of_kp ku, ht.unch (by rw [ku.rd, ku.wr]) ou (fun w hw' => by
        have := hc.layout.bounded w hw'; omega_using [this]) hdF, by rw [syu]; exact sym, zu, ?_, iu.coeffA, ub⟩
    intro q hq'
    have hq2 : q < 2 * w' := by
      have : (K.topK w').w * 2 * (K.topK w').J = w' * 2 := by simp [TCombCfg.topK]
      rw [this] at hq'; omega_using [hq']
    rw [ou.byte (fun w hw' => by
        rcases h.top.bitsApart w hw' with e | e
        · exact .inl (by omega_using [e, hq'])
        · exact .inr (by omega_using [e])) (by omega_using [hbT, hq']),
      Nat.testBit_shiftRight, show hb + 2 * K.w * K.J + q = hb + (2 * (K.J * K.w) + q) by
        rw [Nat.mul_comm K.J K.w, ← Nat.mul_assoc]; omega_using [],
      bits _ (by rw [Nat.mul_comm K.J K.w]; omega_using [hq2])]
  obtain ab : ABase K C (tbl.take K.J) base T B hb 2 s u := ⟨iu, ku.rk (by decide), ou⟩
  obtain hP := h.rows.onP
  obtain h2P := h.rows.dbl
  have hJ2 := hc.J2
  obtain hw1 : 1 ≤ K.w := by have := hc.w2; omega_using [this]
  obtain hteeth := sTs_teeth (J := K.J) hw1 h.w1
  obtain hn2 : 2 ^ ((sTs K.w K.J w').sum + (sTs K.w K.J w').sum) < 2 * C.n := by
    rw [sTs_sum, show K.w * K.J + w' + (K.w * K.J + w') = 2 * (K.w * K.J + w') by omega_using []]
    exact hS.bound
  obtain hlen : 1 ≤ (sTs K.w K.J w').length := by rw [sTs_length]; omega_using []
  -- Round 1.
  refine WP.seq (WP.mono_syms (roundS_ok h hC (fst := true) (z := 0) hd hdF (by decide) ab tu
    (fun e => absurd e (by decide)) fun j h1 h2 => ?_) fun v Iv syv => ?_)
  · obtain ⟨n1, n2⟩ := gamb_r1 (B := B) hteeth (Nat.le_refl _) hn2 h1 (by rw [sTs_length]; omega_using [h2])
    simp only [↓reduceIte, Int.zero_add]
    refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
    rwa [sTs_start (by omega_using [h2]), sTs_lo (by omega_using [h1, h2]), ← hDig_g] at n2
  simp only [↓reduceIte, Int.zero_add] at Iv
  -- The doubling.
  refine WP.seq (WP.mono_syms (zdblA_ok hc hC Iv.ab.inp (hC.onCurve_zmul hP _) Iv.acc Iv.q.1)
    fun x ⟨kx, ux, _, qx, px⟩ syx => ?_)
  obtain abx := Iv.ab.next hc hd (kx.mono (by decide)) ux syx
  obtain tx : TInputs K C tbl base T B hb w' x := h.top.keep Iv.top hdF kx (by decide) (by rw [h.lw]; exact ux) syx
  obtain jx : ZAt K C base x (zmul (2 * gPart B (sTs K.w K.J w') 1 0) P) := by
    rw [hC.add_zmul hP, show gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 1 0 =
      2 * gPart B (sTs K.w K.J w') 1 0 by omega_using []] at px
    exact px
  -- Round 0.
  obtain r0 := fun j (h1 : 1 ≤ j) (h2 : j ≤ (sTs K.w K.J w').length) =>
    gamb_r0 (B := B) hteeth hteeth hlen (.inl rfl) hn2 hS.odd h1 h2
  refine WP.seq (WP.mono_syms (roundS_ok h hC (fst := false) (z := 2 * gPart B (sTs K.w K.J w') 1 0)
    hd hdF (by decide) abx tx (fun _ => ⟨jx, ?_, ?_⟩) fun j h1 h2 => ?_) fun y Iy syy => ?_)
  · obtain ⟨n1, -⟩ := r0 (K.J + 1) (by omega_using []) (by rw [sTs_length])
    rw [show K.J + 1 = (sTs K.w K.J w').length by rw [sTs_length], gPart_top, Int.add_zero] at n1
    exact zmul_ne_inf_of_ndvd hC hP h2P hS n1
  · obtain ⟨-, n2⟩ := r0 (K.J + 1) (by omega_using []) (by rw [sTs_length])
    obtain n2 := n2 (by omega_using [hJ2])
    rw [Nat.add_sub_cancel, show K.J + 1 = (sTs K.w K.J w').length by rw [sTs_length], gPart_top,
      Int.add_zero, sTs_start (Nat.le_refl _), sTs_top] at n2
    exact zmul_ne_of_ndvd hC hP h2P hS n2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨n1, n2⟩ := r0 j h1 (by rw [sTs_length]; omega_using [h2])
    refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
    by_cases hj : 2 ≤ j
    · obtain n2 := n2 hj
      rwa [sTs_start (by omega_using [h2]), sTs_lo (by omega_using [h1, h2]), ← hDig_g] at n2
    · obtain rfl : j = 1 := by omega_using [hj, h1]
      rw [hDig_g, Nat.sub_self, Nat.zero_mul]
      exact hlast
  simp only [Bool.false_eq_true, ↓reduceIte] at Iy
  -- Homogeneous coordinates, `R`, and `O`.
  refine WP.seq (WP.mono_syms (ztohS_ok hc hC Iy.ab.inp Iy.acc Iy.q.1) fun t ⟨kt, ut, qt, lt, rt⟩ syt => ?_)
  obtain abt := Iy.ab.next hc hd (kt.mono (by decide)) ut syt
  refine WP.mono_syms (outS_ok hc hC hd abt.inp lt rt (Iy.q.congr qt)) fun t' ⟨kt', ut', lt', rt'⟩ _ _ =>
    ⟨abt.keep.trans (kt'.mono (by decide)), ?_, lt', rt'⟩
  exact (abt.unch.trans (ut'.cover hc.layout.loop_cover)).cover fun w hw => ⟨w, by
    simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩

end

/-! ## The rounds as one loop

`combSL` is `combS` with its two rounds one loop over `r30`, the round plus
one: the same additions, in the same order, so the same facts make them
exact (`combSL_ok`, as `combS_ok`). A round's state is stated through the
reference state `at30 s₀ (i + 1)`, `s₀` with `r30 = i + 1`
(`TCombZ.lean`), so that the digits find the round in `r30` (`hentry30_ok`,
`hentryTR_ok`), and the top comb and the doubling branch on it: the first
round (`r30 = 2`) loads its top comb's entry and does not double. -/

open VG.Proof.Weierstrass.PPC64LE.TCombZ (at30 at30_r30 at30_write at30_final eval_zero_sub1 countLoop30_ok)

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb w' : Nat}

/-- `r30 = b`, from a state of the reference `at30 s₀ a`. -/
theorem SInvT.r30 (h : STop K C P tbl hb w') {base T : Addr} {B a b j : Nat} {s₀ s : State} {z : Int}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (I : SInvT K C P tbl base T B hb w' (at30 s₀ a) z j s) :
    SInvT K C P tbl base T B hb w' (at30 s₀ b) z j (s.write .r30 (BitVec.ofNat 64 b)) := by
  obtain k : Rk [.r30] s (s.write .r30 (BitVec.ofNat 64 b)) :=
    (Kp.write s (BitVec.ofNat 64 b) (rs := [.r30]) (by decide)).rk (rs' := [.r30])
  exact ⟨⟨h.cfg.keep I.ab.inp hd k (by decide) (Unch.refl _ _ _) rfl, at30_write I.ab.keep, I.ab.unch⟩,
    h.top.keep I.top hdw k (by decide) (Unch.refl _ _ _) rfl,
    by simp only [write_gpr, reduceCtorEq, ↓reduceIte]; exact I.r31, I.acc.congr rfl rfl, I.q.congr rfl⟩

/-- `stepS_ok` for `stepSL`: comb `j - 1` of round `i`, the round from `r30 = i + 1`. -/
theorem stepSL_ok (h : STop K C P tbl hb w') (hC : Law C) {base T : Addr} {B i j : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    {s₀ s : State} {z : Int} (I : SInvT K C P tbl base T B hb w' (at30 s₀ (i + 1)) z j s)
    (hi : i < 2) (hj : 1 ≤ j) (hJ : j ≤ K.J) (hb1 : 1 ≤ hb)
    (h0 : zmul z P ≠ .infinity) (hne : zmul z P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa (K.stepSL hb) s fun t =>
      SInvT K C P tbl base T B hb w' (at30 s₀ (i + 1)) (z + hDig B K.w 2 (j - 1) i) (j - 1) t := by
  apply WP.of_syms
  unfold TCombCfg.stepSL
  obtain g30 := at30_r30 I.ab.keep
  refine WP.seq (wp_decCounter hj I.r31 (WP.block_nil ?_))
  generalize hu : s.write .r31 (BitVec.ofNat 64 (j - 1)) = u
  obtain ku : Kp [.r31] s u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 (j - 1) := by rw [← hu]; simp only [write_gpr, ite_true]
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  obtain Iu : SInvT K C P tbl base T B hb w' (at30 s₀ (i + 1)) z (j - 1) u :=
    I.next h.cfg h.top h.lw hd hdw (ku.rk (by decide)) (by rw [mu]; exact Unch.refl _ _ _) syu gu
      (I.acc.congr (by rw [mu]) (by rw [mu])) (I.q.congr (by rw [mu]))
  obtain hP := h.cfg.hamb.onP
  refine WP.seq (WP.mono_syms (hentry30_ok K h.cfg hC Iu.ab.inp hi (by omega_using [hj, hJ]) gu
    (by rw [ku.g]; exact g30) hb1 hd) fun v ⟨kv, ov, _, lv, pv, zv, pk⟩ syv => ?_)
  obtain iv := h.cfg.keep Iu.ab.inp hd kv (by decide) ov syv
  obtain epv : PV K v.mem base K.P = PV K u.mem base K.P := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  obtain qv : QAt K C base v (zmul (hDig B K.w 2 (j - 1) i) P) := ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  refine WP.mono_syms (zmaddPA_ok h.cfg hC iv (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
    (Iu.acc.congr epv (pk _ (by simp))) qv h0 hne) fun t ⟨kt, ut, _, qt, pt⟩ syt _ => ?_
  refine Iu.next h.cfg h.top h.lw hd hdw ((kv.mono (by decide)).trans (kt.mono (by decide)))
    (unch_lw ov ut) (by rw [syt, syv]) (by rw [kt.g, kv.g]; exact gu) ?_ (qv.1.congr qt)
  rw [← hC.add_zmul hP]; exact pt

/-- A round's combs from the top one down (`stepLoopS_ok` for `stepSL`). -/
theorem stepLoopSL_ok (h : STop K C P tbl hb w') (hC : Law C) {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hi : i < 2) (hb1 : 1 ≤ hb)
    (f : Nat → Int)
    (hf : ∀ j, 1 ≤ j → j ≤ K.J → f (j - 1) = f j + hDig B K.w 2 (j - 1) i)
    (hs : ∀ j, 1 ≤ j → j ≤ K.J → zmul (f j) P ≠ .infinity ∧ zmul (f j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P)
    {s₀ s : State} (I : SInvT K C P tbl base T B hb w' (at30 s₀ (i + 1)) (f K.J) K.J s) :
    WP isa (.loop (K.stepSL hb) more) s fun t => SInvT K C P tbl base T B hb w' (at30 s₀ (i + 1)) (f 0) 0 t := by
  have hJ2 := h.cfg.J2
  refine countLoop_ok (Inv := fun j t => SInvT K C P tbl base T B hb w' (at30 s₀ (i + 1)) (f j) j t)
    (fun j t L => L.r31) (fun j t h1 h2 L => ?_) (fun t L => L) (by omega_using [hJ2])
    (by have := h.cfg.J15; omega_using [this]) I
  obtain ⟨s0, s1⟩ := hs j h1 h2
  refine WP.mono (stepSL_ok h hC hd hdw L hi h1 h2 hb1 s0 s1) fun t ht => ?_
  rw [hf j h1 h2]; exact ht

/-- `topS_ok` for `topSL`: round `i`'s top comb, from `r30 = i + 1`, its entry loaded into `P` in
the first round (`i = 1`) and added to it otherwise. -/
theorem topSL_ok (h : STop K C P tbl hb w') (hC : Law C) {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hi : i < 2) (hb1 : 1 ≤ hb)
    {s₀ s : State} (ab : ABase K C (tbl.take K.J) base T B hb 2 (at30 s₀ (i + 1)) s)
    (top : TInputs K C tbl base T B hb w' s)
    {z : Int} (hacc : i ≠ 1 → ZAt K C base s (zmul z P) ∧ zmul z P ≠ .infinity ∧
      zmul z P ≠ zmul (gDig B (K.J * K.w) w' i) P) :
    WP isa (K.topSL hb w') s fun t =>
      SInvT K C P tbl base T B hb w' (at30 s₀ (i + 1)) ((if i = 1 then 0 else z) + gDig B (K.J * K.w) w' i) 0 t := by
  apply WP.of_syms
  unfold TCombCfg.topSL
  obtain g30 := at30_r30 ab.keep
  have hl : tbl.length = K.J + 1 := by rw [h.rows.len, sSpec_length]
  have hrow := h.row15
  obtain hkM : 2 ^ (w' - 1) * 2 ^ (K.w - w') = 2 ^ (K.w - 1) := by
    rw [← Nat.pow_add]; congr 1; have a1 := h.w1; have a2 := h.ww; omega_using [a1, a2]
  obtain hfr : ∀ j < K.J, (tbl.getD j []).length = 2 ^ (w' - 1) * 2 ^ (K.w - w') := fun j hj => by
    rw [hkM]
    have := h.rows.lenR j (by rw [sSpec_length]; omega_using [hj])
    rwa [sSpec_lo hj] at this
  obtain htop : (tbl.getD K.J []).length = 2 ^ (w' - 1) := by
    have := h.rows.lenR K.J (by rw [sSpec_length]; omega_using [])
    rwa [sSpec_top] at this
  obtain hw : tableWords (K.topK w') C (topTbl (2 ^ (w' - 1)) (2 ^ (K.w - w')) K.J tbl) = tableWords K C tbl :=
    topTbl_words _ _ _ _ _ _ tbl hl hfr
  refine WP.seq (wp_step (exec_li (show (0 : Nat) < 2 ^ 15 by decide)) (wp_step (exec_li (show K.topRow w' < 2 ^ 15 by
    unfold TCombCfg.topRow; omega_using [hrow])) (WP.block_nil ?_)))
  generalize hu : (s.write .r31 (BitVec.ofNat 64 0)).write .r12 (BitVec.ofNat 64 (K.topRow w')) = u
  obtain ku : Kp [.r31, .r12] s u := by
    rw [← hu]; exact (Kp.write _ _ (by decide)).trans (Kp.write _ _ (by decide))
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 0 := by rw [← hu]; simp only [write_gpr]; rfl
  obtain gu12 : u.gpr .r12 = BitVec.ofNat 64 (K.J * 2 ^ (K.w - w')) := by
    rw [← hu]; simp only [write_gpr, ite_true]; rfl
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  obtain abu := ab.next h.cfg hd (ku.rk (by decide)) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain topu : TInputs K C tbl base T B hb w' u :=
    h.top.keep top hdw (ku.rk (rs' := [.r31, .r12])) (by decide) (by rw [h.lw, mu]; exact Unch.refl _ _ _) syu
  obtain hP := h.rows.onP
  obtain hbT : 1 ≤ hb + 2 * K.w * K.J := by omega_using [hb1]
  refine WP.seq (WP.mono_syms (hentryTR_ok (K.topK w') h.top hC (F := topTbl (2 ^ (w' - 1)) (2 ^ (K.w - w')) K.J tbl)
    (J' := K.J * 2 ^ (K.w - w') + 1) (j := K.J * 2 ^ (K.w - w')) (c := 0) topu hi Nat.one_pos gu
    (by rw [ku.g]; exact g30) hbT hdw
    (by rw [hw]; exact topu.table) (topTbl_length _ _ _ _ hl)
    (topTbl_rows _ _ _ _ hl hfr htop) (by omega_using []) (by omega_using [hrow]) (by rw [hw]; exact hdw) gu12
    (top_entry h.rows (2 ^ (K.w - w')) B i)) fun v ⟨kv, ov, _, lv, pv, zv, pk⟩ syv => ?_)
  obtain abv := abu.next h.cfg hd (kv.mono (by decide)) (by rw [← h.lw]; exact ov) syv
  obtain topv : TInputs K C tbl base T B hb w' v := h.top.keep topu hdw kv (by decide) ov syv
  obtain gv : v.gpr .r31 = BitVec.ofNat 64 0 := by rw [kv.g, gu]
  obtain epv : PV K v.mem base K.P = PV K u.mem base K.P := PV.of_words fun x hx => pk x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain qv : QAt K C base v (zmul (gDig B (K.J * K.w) w' i) P) := ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain ov₀ : wordsVal v.mem base K.O.z K.L.M.n = wordsVal s.mem base K.O.z K.L.M.n :=
    (pk K.O.z (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).trans (by rw [mu]; rfl)
  -- `r6 = r30 - 2`, then the branch on the first round.
  obtain g30v : v.gpr .r30 = BitVec.ofNat 64 (i + 1) := by rw [kv.g, ku.g]; exact g30
  refine WP.seq (wp_step (exec_subi (by decide) (by decide)) (WP.block_nil ?_))
  generalize hw' : v.write .r6 (v.gpr .r30 - BitVec.ofNat 64 2) = w
  obtain kw : Kp [.r6] v w := by rw [← hw']; exact Kp.write _ _ (by decide)
  obtain r6w : w.gpr .r6 = BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 2 := by
    rw [← hw']; simp only [write_gpr, ite_true]; rw [g30v]
  obtain mw : w.mem = v.mem := by rw [← hw']; rfl
  obtain syw : w.syms = v.syms := by rw [← hw']; rfl
  obtain abw := abv.next h.cfg hd (kw.rk (by decide)) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain topw : TInputs K C tbl base T B hb w' w :=
    h.top.keep topv hdw (kw.rk (rs' := [.r6])) (by decide) (by rw [h.lw, mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r31 = BitVec.ofNat 64 0 := by rw [kw.g, gv]
  obtain qw : QAt K C base w (zmul (gDig B (K.J * K.w) w' i) P) := by rw [← hw']; exact qv
  apply WP.ite (decide (i + 1 = 2)) (eval_zero_sub1 r6w (by omega_using [hi]) (by decide))
  · intro hb'
    obtain e : i = 1 := by have := of_decide_eq_true hb'; omega_using [this]
    simp only [e, ↓reduceIte, Int.zero_add]
    subst e
    rw [WP.block_append_iff]
    refine WP.mono_syms (copy4_ok h.cfg.layout abw.inp.wsr .p .q) fun u ⟨ku, uu, cu⟩ syu => ?_
    obtain abu := abw.next h.cfg hd (ku.rk (by decide)) uu syu
    obtain topu := h.top.keep topw hdw (ku.rk (rs' := [.r4])) (by decide) (by rw [h.lw]; exact uu) syu
    refine WP.mono_syms (copyOz_ok h.cfg.layout abu.inp.wsr) fun t ⟨kt, ut, et, pt, qt⟩ syt _ => ?_
    exact ⟨abu.next h.cfg hd (kt.rk (by decide)) ut syt,
      h.top.keep topu hdw (kt.rk (rs' := [.r4])) (by decide) (by rw [h.lw]; exact ut) syt,
      by rw [kt.g, ku.g, gw], ZAt.of_q qw (pt.trans (cu .p)) (et.trans (congrArg (fun x : Nat × Nat × Nat => x.2.2) (cu .q))),
      qw.1.congr (qt.trans (cu .q))⟩
  · intro hb'
    obtain e : i ≠ 1 := by have := of_decide_eq_false hb'; omega_using [this]
    simp only [e, ↓reduceIte]
    obtain ⟨ja, h0, hne⟩ := hacc e
    refine WP.mono_syms (zmaddPA_ok h.cfg hC abw.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
      (ja.congr (by rw [mw, epv, mu]) (by rw [mw, ov₀])) qw h0 hne)
      fun t ⟨kt, ut, _, qt, pt⟩ syt _ => ?_
    refine ⟨abw.next h.cfg hd (kt.mono (by decide)) ut syt,
      h.top.keep topw hdw kt (by decide) (by rw [h.lw]; exact ut) syt, by rw [kt.g, gw], ?_, qw.1.congr qt⟩
    rw [← hC.add_zmul hP]; exact pt

/-- Round `i`'s top comb, combs and `r30 -= 1`, from the state after its doubling (none in the
first round): `SInvT` of round `i` after its last comb, of the reference `at30 s₀ i`. -/
theorem roundTailSL_ok (h : STop K C P tbl hb w') (hC : Law C) {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hi : i < 2) (hb1 : 1 ≤ hb)
    {s₀ s : State} (ab : ABase K C (tbl.take K.J) base T B hb 2 (at30 s₀ (i + 1)) s)
    (top : TInputs K C tbl base T B hb w' s)
    {z : Int} (hacc : i ≠ 1 → ZAt K C base s (zmul z P) ∧ zmul z P ≠ .infinity ∧
      zmul z P ≠ zmul (gDig B (K.J * K.w) w' i) P)
    (hs : ∀ j, 1 ≤ j → j ≤ K.J →
      zmul ((if i = 1 then 0 else z) + gPart B (sTs K.w K.J w') i j) P ≠ .infinity ∧
      zmul ((if i = 1 then 0 else z) + gPart B (sTs K.w K.J w') i j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa (.seq (K.topSL hb w') <| .seq (.block [.li .r31 K.J]) <| .seq (.loop (K.stepSL hb) more) <|
        .block [.subi .r30 .r30 1]) s fun t =>
      SInvT K C P tbl base T B hb w' (at30 s₀ i) ((if i = 1 then 0 else z) + gPart B (sTs K.w K.J w') i 0) 0 t := by
  refine WP.seq (WP.mono (topSL_ok h hC hd hdw hi hb1 ab top hacc) fun u Iu => ?_)
  have hJ15 := h.cfg.J15
  refine WP.seq (wp_step (exec_li (show K.J < 2 ^ 15 from hJ15)) (WP.block_nil ?_))
  obtain kv : Kp [.r31] u (u.write .r31 (BitVec.ofNat 64 K.J)) := Kp.write _ _ (by decide)
  obtain Iv : SInvT K C P tbl base T B hb w' (at30 s₀ (i + 1))
      ((if i = 1 then 0 else z) + gPart B (sTs K.w K.J w') i K.J) K.J (u.write .r31 (BitVec.ofNat 64 K.J)) := by
    rw [gPart_topS]
    exact Iu.next h.cfg h.top h.lw hd hdw (kv.rk (by decide)) (Unch.refl _ _ _) rfl
      (by simp only [write_gpr, ite_true]) (Iu.acc.congr rfl rfl) (Iu.q.congr rfl)
  refine WP.seq (WP.mono (stepLoopSL_ok h hC hd hdw hi hb1
    (fun j => (if i = 1 then 0 else z) + gPart B (sTs K.w K.J w') i j)
    (fun j h1 h2 => by simp only [gPart_stepS h1 h2, Int.add_assoc]) hs Iv) fun t It => ?_)
  refine wp_step (exec_subi (by decide) (by decide)) (WP.block_nil ?_)
  rw [at30_r30 It.ab.keep, ofNat_pred64 (Nat.le_add_left 1 i), Nat.add_sub_cancel]
  exact It.r30 h hd hdw

/-- `r6 = r30 - 2`, `r30 = i + 1`: the branch of a round's doubling. -/
theorem roundHead_ok {s : State} {i : Nat} (g30 : s.gpr .r30 = BitVec.ofNat 64 (i + 1)) (hi : i < 2) {Q : State → Prop}
    {a b rest : Prog isa}
    (ha : i = 1 → ∀ u, Kp [.r6] s u → u.mem = s.mem → u.syms = s.syms → WP isa a u fun t => WP isa rest t Q)
    (hb : i ≠ 1 → ∀ u, Kp [.r6] s u → u.mem = s.mem → u.syms = s.syms → WP isa b u fun t => WP isa rest t Q) :
    WP isa (.seq (.block [.subi .r6 .r30 2]) (.seq (.ite (.zero .d .r6) a b) rest)) s Q := by
  refine WP.seq (wp_step (exec_subi (by decide) (by decide)) (WP.block_nil ?_))
  obtain ku : Kp [.r6] s (s.write .r6 (s.gpr .r30 - BitVec.ofNat 64 2)) := Kp.write _ _ (by decide)
  obtain r6u : (s.write .r6 (s.gpr .r30 - BitVec.ofNat 64 2)).gpr .r6 = BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 2 := by
    simp only [write_gpr, ite_true]; rw [g30]
  refine WP.seq (WP.ite (decide (i + 1 = 2)) (eval_zero_sub1 r6u (by omega_using [hi]) (by decide)) ?_ ?_)
  · intro hb'
    exact ha (by have := of_decide_eq_true hb'; omega_using [this]) _ ku rfl rfl
  · intro hb'
    exact hb (by have := of_decide_eq_false hb'; omega_using [this]) _ ku rfl rfl

/-- The first round (`r30 = 2`): no doubling, then `roundTailSL_ok` of round 1. -/
theorem roundSL1_ok (h : STop K C P tbl hb w') (hC : Law C) {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hb1 : 1 ≤ hb)
    {s₀ s : State} (ab : ABase K C (tbl.take K.J) base T B hb 2 (at30 s₀ 2) s)
    (top : TInputs K C tbl base T B hb w' s)
    (hs : ∀ j, 1 ≤ j → j ≤ K.J →
      zmul (gPart B (sTs K.w K.J w') 1 j) P ≠ .infinity ∧
      zmul (gPart B (sTs K.w K.J w') 1 j) P ≠ zmul (hDig B K.w 2 (j - 1) 1) P) :
    WP isa (K.roundSL hb w') s fun t =>
      SInvT K C P tbl base T B hb w' (at30 s₀ 1) (gPart B (sTs K.w K.J w') 1 0) 0 t := by
  unfold TCombCfg.roundSL
  refine roundHead_ok (at30_r30 ab.keep) (by decide) (fun _ u ku mu syu => WP.block_nil ?_)
    (fun e => absurd rfl e)
  obtain abu := ab.next h.cfg hd (ku.rk (by decide)) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain topu : TInputs K C tbl base T B hb w' u :=
    h.top.keep top hdw (ku.rk (rs' := [.r6])) (by decide) (by rw [h.lw, mu]; exact Unch.refl _ _ _) syu
  refine WP.mono (roundTailSL_ok h hC (i := 1) (z := 0) hd hdw (by decide) hb1 abu topu
    (fun e => absurd rfl e) fun j h1 h2 => ?_) fun t It => ?_
  · simp only [↓reduceIte, Int.zero_add]; exact hs j h1 h2
  · simp only [↓reduceIte, Int.zero_add] at It; exact It

/-- The second round (`r30 = 1`): `P` doubled, then `roundTailSL_ok` of round 0. -/
theorem roundSL0_ok (h : STop K C P tbl hb w') (hC : Law C) {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hb1 : 1 ≤ hb)
    {s₀ s : State} {z : Int} (I : SInvT K C P tbl base T B hb w' (at30 s₀ 1) z 0 s)
    (h0 : zmul (2 * z) P ≠ .infinity) (hne : zmul (2 * z) P ≠ zmul (gDig B (K.J * K.w) w' 0) P)
    (hs : ∀ j, 1 ≤ j → j ≤ K.J →
      zmul (2 * z + gPart B (sTs K.w K.J w') 0 j) P ≠ .infinity ∧
      zmul (2 * z + gPart B (sTs K.w K.J w') 0 j) P ≠ zmul (hDig B K.w 2 (j - 1) 0) P) :
    WP isa (K.roundSL hb w') s fun t =>
      SInvT K C P tbl base T B hb w' (at30 s₀ 0) (2 * z + gPart B (sTs K.w K.J w') 0 0) 0 t := by
  unfold TCombCfg.roundSL
  obtain hP := h.rows.onP
  refine roundHead_ok (i := 0) (at30_r30 I.ab.keep) (by decide) (fun e => absurd e (by decide))
    fun _ u ku mu syu => ?_
  obtain Iu : SInvT K C P tbl base T B hb w' (at30 s₀ 1) z 0 u :=
    I.next h.cfg h.top h.lw hd hdw (ku.rk (by decide)) (by rw [mu]; exact Unch.refl _ _ _) syu
      (by rw [ku.g]; exact I.r31) (I.acc.congr (by rw [mu]) (by rw [mu])) (I.q.congr (by rw [mu]))
  refine WP.mono_syms (zdblA_ok h.cfg hC Iu.ab.inp (hC.onCurve_zmul hP _) Iu.acc Iu.q.1)
    fun x ⟨kx, ux, _, qx, px⟩ syx => ?_
  obtain abx := Iu.ab.next h.cfg hd (kx.mono (by decide)) ux syx
  obtain tx : TInputs K C tbl base T B hb w' x := h.top.keep Iu.top hdw kx (by decide) (by rw [h.lw]; exact ux) syx
  obtain jx : ZAt K C base x (zmul (2 * z) P) := by
    rw [hC.add_zmul hP, show z + z = 2 * z by omega_using []] at px
    exact px
  exact WP.mono (roundTailSL_ok h hC (i := 0) (z := 2 * z) hd hdw (by decide) hb1 abx tx
    (fun _ => ⟨jx, h0, hne⟩) fun j h1 h2 => by simpa using hs j h1 h2) fun t It => by simpa using It



/-- The comb (`combSL`): `combS_ok`, with `r30` also changed. -/
theorem combSL_ok (h : STop K C P tbl hb w') (hC : Law C) (hb1 : 1 ≤ hb) (hS : SSafe C (2 * (K.w * K.J + w')))
    {s : State} {base T : Addr} {B : Nat}
    (hw : WsReg s base) (ht : TableMem s T (tableWords K C tbl)) (sym : s.syms K.tsym = T)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < 2 * (K.w * K.J + w'), s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p)
    (hlast : ¬ (C.n : Int) ∣ (2 * gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 0 1 -
      gDig B 0 K.w 0)) :
    WP isa (K.combSL hb w' (CombForm.ofA C.p C.a) bm) s fun t =>
      Rk (.r30 :: powClob) s t ∧ Unch base (writes K) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (2 * gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 0 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combSL
  obtain hc := h.cfg
  have hl : tbl.length = K.J + 1 := by rw [h.rows.len, sSpec_length]
  obtain htbl := take_getD_eq (d := []) hl
  obtain htT : TableMem s T (tableWords K C (tbl.take K.J)) := by
    rw [htbl, tableWords_append] at ht; exact tableMem_prefix ht
  obtain hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩ := by
    rw [htbl, tableWords_append] at hdF
    exact hdF.sub_left (Region.sub_prefix (by rw [List.length_append]; omega_using []))
  have hk3 := hc.layout.point.k3
  have hk6 := hc.layout.point.k6
  obtain ⟨h1, h2, he, hb3, ha, hq, hp, ho, h1000, -⟩ := lay_nums hk3 hk6
  have low := hc.layout.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at low
  obtain ⟨-, -, -, zlo, -⟩ := low
  have nowrap := hw.nowrap
  have hbE := hc.bitsEnd
  have hbT := h.top.bitsEnd
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt hc.modulus.m_lt)
  rw [List.append_assoc]
  refine WP.seq (wp_append (WP.mono_syms (ladderSetup_ok hw hc.layout.point) fun u₀ ⟨ku₀, ou₀, cp⟩ syu₀ => ?_))
  refine wp_append (WP.mono_syms (formSetup_ok K hc.layout (hw.of_kp ku₀) (CombForm.ofA C.p C.a) bmlt)
    fun u₁ ⟨ku₁, ob, bv, bm'⟩ syu₁ => ?_)
  refine wp_step (exec_li (show (2 : Nat) < 2 ^ 15 by decide)) (WP.block_nil ?_)
  generalize hu : u₁.write .r30 (BitVec.ofNat 64 2) = u
  obtain ku₂ : Kp [.r30] u₁ u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain ku : Kp [.r4, .r11, .r30] s u :=
    ((ku₀.mono (by decide)).trans (ku₁.mono (by decide))).trans (ku₂.mono (by decide))
  obtain syu : u.syms = s.syms := by rw [← hu]; show u₁.syms = _; rw [syu₁, syu₀]
  obtain mu : u.mem = u₁.mem := by rw [← hu]; rfl
  obtain g30 : u.gpr .r30 = BitVec.ofNat 64 2 := by rw [← hu]; simp only [write_gpr, ite_true]
  obtain ou : Unch base (writes K) s.mem u.mem := by
    rw [mu]
    refine (ou₀.trans ob.unch).cover fun w hw' => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨_, by simp [writes], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(oAt K.L.M.n, 4096 - oAt K.L.M.n), by simp [writes], by dsimp only; omega_using [hb3, ha, hq, hp, ho],
        by dsimp only; omega_using [h1, h2, he, hb3, ha, hq, hp, ho]⟩
  obtain ua : wordsVal u.mem base (aAt K.L.M.n) K.L.M.n = wordsVal s.mem base K.L.S.a K.L.M.n := by
    rw [mu, ob.wordsVal (.inl (by omega_using [he, hb3, ha])) (by omega_using [h1, h2, he, hb3, ha, nowrap]), cp.2.2.2.1]
  obtain ub : wordsVal u.mem base (b3At K.L.M.n) K.L.M.n =
      (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
    by_cases hf3 : CombForm.ofA C.p C.a = .m3
    · rw [mu, bv hf3, hbm, hf3]; rfl
    · rw [mu, bm' hf3, cp.2.2.2.2, coeffB, b3_neS hf3]
  obtain zu : wordsVal u.mem base K.zero K.L.M.n = 0 := by
    rw [ou.wordsVal (by
        intro r hr
        simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact hc.layout.zeroApart _ (by simp)
        · exact hc.layout.zeroApart _ (by simp)
        · exact hc.layout.zeroApart _ (by simp)
        · exact (hc.layout.negApart K.zero (by simp)).symm
        · exact .inl zlo) (by omega_using [h1, h2, he, hb3, ha, hq, hp, ho, zlo]), zero]
  obtain iu : HCurveInputs K C (tbl.take K.J) base T B hb 2 u := by
    refine ⟨hw.of_kp ku, htT.unch (by rw [ku.rd, ku.wr]) ou (fun w hw' => by
        have := hc.layout.bounded w hw'; omega_using [this]) hd, by rw [syu]; exact sym, zu, ?_, ?_, ub⟩
    · intro q hq'
      rw [ou.byte (fun w hw' => by
          rcases hc.bitsApart w hw' with e | e
          · exact .inl (by omega_using [e, hq'])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq']),
        bits q (by rw [Nat.mul_comm K.w 2, Nat.mul_assoc] at hq'; omega_using [hq'])]
    · rw [ua]; exact coeffA
  obtain tu : TInputs K C tbl base T B hb w' u := by
    refine ⟨hw.of_kp ku, ht.unch (by rw [ku.rd, ku.wr]) ou (fun w hw' => by
        have := hc.layout.bounded w hw'; omega_using [this]) hdF, by rw [syu]; exact sym, zu, ?_, iu.coeffA, ub⟩
    intro q hq'
    have hq2 : q < 2 * w' := by
      have : (K.topK w').w * 2 * (K.topK w').J = w' * 2 := by simp [TCombCfg.topK]
      rw [this] at hq'; omega_using [hq']
    rw [ou.byte (fun w hw' => by
        rcases h.top.bitsApart w hw' with e | e
        · exact .inl (by omega_using [e, hq'])
        · exact .inr (by omega_using [e])) (by omega_using [hbT, hq']),
      Nat.testBit_shiftRight, show hb + 2 * K.w * K.J + q = hb + (2 * (K.J * K.w) + q) by
        rw [Nat.mul_comm K.J K.w, ← Nat.mul_assoc]; omega_using [],
      bits _ (by rw [Nat.mul_comm K.J K.w]; omega_using [hq2])]
  obtain ab : ABase K C (tbl.take K.J) base T B hb 2 (at30 s 2) u := by
    refine ⟨iu, ⟨fun r hr => ?_, ku.rd, ku.wr, ku.sp⟩, ou⟩
    by_cases e : r = .r30
    · subst e; rw [g30]; simp only [write_gpr, ite_true]
    · rw [ku.g (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e' => hr (e' ▸ by decide), fun e' => hr (e' ▸ by decide), e⟩)]
      simp only [write_gpr, e, ↓reduceIte]
  obtain hP := h.rows.onP
  obtain h2P := h.rows.dbl
  have hJ2 := hc.J2
  obtain hw1 : 1 ≤ K.w := by have := hc.w2; omega_using [this]
  obtain hteeth := sTs_teeth (J := K.J) hw1 h.w1
  obtain hn2 : 2 ^ ((sTs K.w K.J w').sum + (sTs K.w K.J w').sum) < 2 * C.n := by
    rw [sTs_sum, show K.w * K.J + w' + (K.w * K.J + w') = 2 * (K.w * K.J + w') by omega_using []]
    exact hS.bound
  obtain hlen : 1 ≤ (sTs K.w K.J w').length := by rw [sTs_length]; omega_using []
  -- The rounds, one loop over `r30`.
  obtain r0 := fun j (h1 : 1 ≤ j) (h2 : j ≤ (sTs K.w K.J w').length) =>
    gamb_r0 (B := B) hteeth hteeth hlen (.inl rfl) hn2 hS.odd h1 h2
  let z₁ := gPart B (sTs K.w K.J w') 1 0
  let Inv : Nat → State → Prop := fun j t =>
    (j = 2 ∧ ABase K C (tbl.take K.J) base T B hb 2 (at30 s 2) t ∧ TInputs K C tbl base T B hb w' t) ∨
    (j = 1 ∧ SInvT K C P tbl base T B hb w' (at30 s 1) z₁ 0 t) ∨
    (j = 0 ∧ SInvT K C P tbl base T B hb w' (at30 s 0) (2 * z₁ + gPart B (sTs K.w K.J w') 0 0) 0 t)
  refine WP.seq (WP.mono (countLoop30_ok (Inv := Inv) (n := 2) (Q := Inv 0) (fun j t I => ?_)
    (fun j t h1 h2 I => ?_) (fun t I => I) (by decide) (by decide) (.inl ⟨rfl, ab, tu⟩)) fun y Iy => ?_)
  · rcases I with ⟨rfl, I, -⟩ | ⟨rfl, I⟩ | ⟨rfl, I⟩
    · exact at30_r30 I.keep
    · exact at30_r30 I.ab.keep
    · exact at30_r30 I.ab.keep
  · rcases I with ⟨rfl, I, It⟩ | ⟨rfl, I⟩ | ⟨rfl, -⟩
    · refine WP.mono (roundSL1_ok h hC hd hdF hb1 I It fun j h1 h2 => ?_) fun t It' => .inr (.inl ⟨rfl, It'⟩)
      obtain ⟨n1, n2⟩ := gamb_r1 (B := B) hteeth (Nat.le_refl _) hn2 h1 (by rw [sTs_length]; omega_using [h2])
      refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
      rwa [sTs_start (by omega_using [h2]), sTs_lo (by omega_using [h1, h2]), ← hDig_g] at n2
    · refine WP.mono (roundSL0_ok h hC hd hdF hb1 I ?_ ?_ fun j h1 h2 => ?_) fun t It' => .inr (.inr ⟨rfl, It'⟩)
      · obtain ⟨n1, -⟩ := r0 (K.J + 1) (by omega_using []) (by rw [sTs_length])
        rw [show K.J + 1 = (sTs K.w K.J w').length by rw [sTs_length], gPart_top, Int.add_zero] at n1
        exact zmul_ne_inf_of_ndvd hC hP h2P hS n1
      · obtain ⟨-, n2⟩ := r0 (K.J + 1) (by omega_using []) (by rw [sTs_length])
        obtain n2 := n2 (by omega_using [hJ2])
        rw [Nat.add_sub_cancel, show K.J + 1 = (sTs K.w K.J w').length by rw [sTs_length], gPart_top,
          Int.add_zero, sTs_start (Nat.le_refl _), sTs_top] at n2
        exact zmul_ne_of_ndvd hC hP h2P hS n2
      · obtain ⟨n1, n2⟩ := r0 j h1 (by rw [sTs_length]; omega_using [h2])
        refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
        by_cases hj : 2 ≤ j
        · obtain n2 := n2 hj
          rwa [sTs_start (by omega_using [h2]), sTs_lo (by omega_using [h1, h2]), ← hDig_g] at n2
        · obtain rfl : j = 1 := by omega_using [hj, h1]
          rw [hDig_g, Nat.sub_self, Nat.zero_mul]
          exact hlast
    · omega_using [h1]
  obtain Iy : SInvT K C P tbl base T B hb w' (at30 s 0) (2 * z₁ + gPart B (sTs K.w K.J w') 0 0) 0 y := by
    rcases Iy with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, I⟩
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact I
  -- Homogeneous coordinates, `R`, and `O`.
  refine WP.seq (WP.mono_syms (ztohS_ok hc hC Iy.ab.inp Iy.acc Iy.q.1) fun t ⟨kt, ut, qt, lt, rt⟩ syt => ?_)
  obtain abt := Iy.ab.next hc hd (kt.mono (by decide)) ut syt
  refine WP.mono_syms (outS_ok hc hC hd abt.inp lt rt (Iy.q.congr qt)) fun t' ⟨kt', ut', lt', rt'⟩ _ _ =>
    ⟨at30_final (abt.keep.trans (kt'.mono (by decide))), ?_, lt', rt'⟩
  exact (abt.unch.trans (ut'.cover hc.layout.loop_cover)).cover fun w hw => ⟨w, by
    simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩

end

end VG.Proof.Weierstrass.PPC64LE.TCombS
