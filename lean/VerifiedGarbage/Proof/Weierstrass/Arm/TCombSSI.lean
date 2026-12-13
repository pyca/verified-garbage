module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombSSI
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombSS
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombAI
public import VerifiedGarbage.Impl.Weierstrass.DblAny
public import VerifiedGarbage.Proof.Weierstrass.Env
public import VerifiedGarbage.Proof.Weierstrass.JacMaddAny
public import VerifiedGarbage.Proof.Weierstrass.XyzzIP
public import VerifiedGarbage.Proof.Weierstrass.XyzzM3IP
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.Arm.Loop
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Weierstrass.Arm.Saves
import VerifiedGarbage.Proof.Framework.Arm.Syms

/-!
# The one-accumulator comb with a narrower top comb, the formulas inlined, on 32-bit ARM

`combSSI` (`Impl/Weierstrass/Arm/TCombSSI.lean`): `TCombSS.lean`'s `combSS_ok`
for coordinates of more than 6 words, on the ladder's layout (`LayoutI`), the
accumulator in three slots `A` apart from the ladder's (`AccOk`), its
additions, doubling and change of coordinates inlined (`fprogI_ok`), for any
`a`: the mixed addition by `InvJ.maddAny`, the doubling by `InvJ.dblAny`
(`dblJAIP`) or, for `a = -3`, `InvJ.dbl'`.
-/

-- separate module: the inlined comb of the curves of more than 6 words, which only their generator
-- (`Proof/Ecdsa/Arm/HCombSSW.lean`) uses.

@[expose] public section

namespace VG.Proof.Weierstrass

/-! ## The Jacobian doubling for any `a`, as field operations

`dblJAIP` (`Impl/Weierstrass/DblAny.lean`) computes dbl-2007-bl (`dblJAF`) on
any slots apart as `RcbApart` has them (`dblA_runA`). -/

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

namespace VG.Proof.Weierstrass.Arm.TCombSSI

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.X25519.Arm
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Impl.Weierstrass.Arm.Mont (own)
open VG.Proof.Weierstrass.Arm.Point VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH
open VG.Proof.Weierstrass.Arm.TCombHI VG.Proof.Weierstrass.Arm.TCombA VG.Proof.Weierstrass.Arm.TCombAI
open VG.Proof.Weierstrass.Arm.TCombS VG.Proof.Weierstrass.Arm.TCombSS
open Spec.Weierstrass

/-! ## The accumulator's operations, inlined, for any `a` -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- `A = A + Q` in place by the incomplete mixed addition, on any curve: `A`'s
words reduced, and its value where `g` makes the addition exact. -/
theorem jmaddAG_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X E : Point C}
    {g : Prop} (hX : onCurve C X = true) (hE : onCurve C E = true) (la : PLt K C base s.mem A)
    (ja : g → JAt K C base s A X) (qa : QAt K C base s E) (hsafe : g → X ≠ .infinity ∧ X ≠ E) :
    WP isa (fprog K.F (jmaddIP K.L.S A K.Q) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧
      PLt K C base t.mem A ∧ (g → JAt K C base t A (Spec.Weierstrass.add X E)) := by
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z, K.Q.x, K.Q.y]
    (fun op hop x hx => ?_) (fun x hx => ?_) (by simp [jmaddIP, readsOk, FOp.ins, FOp.out])
    (fun op hop => rcbW_A _ (jmaddIP_out _ _ _ op hop)) (fun x hx => ?_))
    fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
      PV.of_words fun x hx => ft x (slA_Q h x hx) (notOut (jmaddIP_out _ _ _) (Q_notA hA hx)),
      PV.of_words fun x hx => ft x (slA_R x hx) (notOut (jmaddIP_out _ _ _) (R_notA h hA hx)), ?_⟩
  · rcases jmaddIP_slots _ _ _ op hop x hx with e | e | e
    · exact slA_W_A x e
    · exact slA_Q h x (by simp [e])
    · exact slA_Q h x (by simp [e])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e
    · exact slA_A x (by simp [e])
    · exact slA_A x (by simp [e])
    · exact slA_A x (by simp [e])
    · exact slA_Q h x (by simp [e])
    · exact slA_Q h x (by simp [e])
  · obtain lq := qa.1.1
    simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at la lq hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [la.1, la.2.1, la.2.2, lq.1, lq.2.1]
  · obtain vA : ∀ x ∈ [A.x, A.y, A.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (jmaddIP K.L.S A K.Q) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])))
    obtain lt : PLt K C base t.mem A := fun x hx => (vA x hx).1
    refine ⟨lt, fun hg => ⟨lt, ?_⟩⟩
    show InvJ C (tmv C K.L.M.n base t A.x) (tmv C K.L.M.n base t A.y) (tmv C K.L.M.n base t A.z) _
    rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
    obtain r := jmaddIP_runA hA.mA (tmv C K.L.M.n base s)
    rw [Prod.mk.injEq, Prod.mk.injEq] at r
    rw [r.1, r.2.1, r.2.2]
    obtain eE := entry_affine hC qa.2.2 qa.1.2
    subst eE
    obtain ⟨hX0, hne⟩ := hsafe hg
    exact InvJ.maddAny hC hX hE (ja hg).2 (invJ_z_ne (ja hg).2 hX0) hne

/-- `A = 2 A` in place by the form `f`'s doubling (`dblOfI`): `A`'s words
reduced, and its value where `g`. -/
theorem dblOfAG_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) {f : CombForm}
    (hf : f = .m3 → AM3 C) {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s)
    {X : Point C} {g : Prop} (hX : onCurve C X = true) (la : PLt K C base s.mem A) (ja : g → JAt K C base s A X) :
    WP isa (match f with
      | .m3 => fprog K.F (dblJMulT K.L.S A) K.u
      | _ => fprog K.F (dblJAIP K.L.S A) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧
      PLt K C base t.mem A ∧ (g → JAt K C base t A (Spec.Weierstrass.add X X)) := by
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain aSl : SlA K bAt A K.L.S.a := slA_lad (ladR_slots K.L _ (by simp [ladR, ladRo]))
  obtain laa : wordsVal s.mem base K.L.S.a K.L.M.n < C.p := by rw [iv.coeffA]; exact Nat.mod_lt _ hp
  have lA : PLt K C base s.mem A := la
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lA
  cases f with
  | m3 =>
    obtain oA := dbl_out K.L.S A
    refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z]
      (fun op hop x hx => slA_W_A x (dbl_slots _ _ op hop x hx)) (fun x hx => slA_A x hx)
      (by simp [dblJMulT, readsOk, FOp.ins, FOp.out]) (fun op hop => rcbW_A _ (oA op hop)) (fun x hx => ?_))
      fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
        PV.of_words fun x hx => ft x (slA_Q h x hx) (notOut oA (Q_notA hA hx)),
        PV.of_words fun x hx => ft x (slA_R x hx) (notOut oA (R_notA h hA hx)), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [lA.1, lA.2.1, lA.2.2]
    · obtain vA : ∀ x ∈ [A.x, A.y, A.z], wordsVal t.mem base x K.L.M.n < C.p ∧
          tmv C K.L.M.n base t x = runOps (dblJMulT K.L.S A) (tmv C K.L.M.n base s) x := fun x hx =>
        vt x ((mem_validAfter _ _).mpr (.inl hx))
      obtain lt : PLt K C base t.mem A := fun x hx => (vA x hx).1
      refine ⟨lt, fun hg => ⟨lt, ?_⟩⟩
      show InvJ C (tmv C K.L.M.n base t A.x) (tmv C K.L.M.n base t A.y) (tmv C K.L.M.n base t A.z) _
      rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
      exact InvJ.dbl' hC (hf rfl) hX (ja hg).2 (dbl_runA hA.dA _)
  | gen | m0 =>
    obtain oA := dblA_out K.L.S A
    refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z, K.L.S.a]
      (fun op hop x hx => (dblA_slots _ _ op hop x hx).elim (slA_W_A x) (fun e => e ▸ aSl))
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with e | e | e | e
        iterate 3 (· exact slA_A x (by simp [e]))
        · rw [e]; exact aSl)
      (by simp [dblJAIP, readsOk, FOp.ins, FOp.out]) (fun op hop => rcbW_A _ (oA op hop))
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [lA.1, lA.2.1, lA.2.2, laa]))
      fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
        PV.of_words fun x hx => ft x (slA_Q h x hx) (notOut oA (Q_notA hA hx)),
        PV.of_words fun x hx => ft x (slA_R x hx) (notOut oA (R_notA h hA hx)), ?_⟩
    · obtain vA : ∀ x ∈ [A.x, A.y, A.z], wordsVal t.mem base x K.L.M.n < C.p ∧
          tmv C K.L.M.n base t x = runOps (dblJAIP K.L.S A) (tmv C K.L.M.n base s) x := fun x hx =>
        vt x ((mem_validAfter _ _).mpr (.inl (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])))
      obtain lt : PLt K C base t.mem A := fun x hx => (vA x hx).1
      refine ⟨lt, fun hg => ⟨lt, ?_⟩⟩
      show InvJ C (tmv C K.L.M.n base t A.x) (tmv C K.L.M.n base t A.y) (tmv C K.L.M.n base t A.z) _
      rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
      obtain r := dblA_runA hA.dA (tmv C K.L.M.n base s)
      obtain ea : tmv C K.L.M.n base s K.L.S.a = Fin.ofNat C.p C.a := by
        show toM _ _ _ = _
        rw [iv.coeffA, toM_mont h.unit]
      rw [ea, Prod.mk.injEq, Prod.mk.injEq] at r
      rw [r.1, r.2.1, r.2.2]
      exact InvJ.dblAny hC hX (ja hg).2

/-- `A` to homogeneous coordinates in place: its words reduced, and its value
where `g` (for `X` not `O`). -/
theorem tohAG_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s)
    {X : Point C} {g : Prop} (la : PLt K C base s.mem A) (ja : g → JAt K C base s A X) :
    WP isa (fprog K.F (jtohIP K.L.S A) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PLt K C base t.mem A ∧ (g → OAt K C base t A X) := by
  have lA : PLt K C base s.mem A := la
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lA
  obtain oA := toh_out K.L.S A
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z]
    (fun op hop x hx => slA_W_A x (toh_slots _ _ op hop x hx)) (fun x hx => slA_A x hx)
    (by simp [jtohIP, readsOk, FOp.ins, FOp.out]) (fun op hop => rcbW_A _ (oA op hop)) (fun x hx => ?_))
    fun t ⟨kt, ut, vt, _⟩ => ⟨kt, ut, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [lA.1, lA.2.1, lA.2.2]
  · obtain vA : ∀ x ∈ [A.x, A.y, A.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (jtohIP K.L.S A) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl hx))
    obtain lt : PLt K C base t.mem A := fun x hx => (vA x hx).1
    refine ⟨lt, fun hg => ⟨lt, ?_⟩⟩
    obtain r := toh_runA hA.dA (tmv C K.L.M.n base s)
    rw [Prod.mk.injEq, Prod.mk.injEq] at r
    exact ⟨_, _, _, 1, (ja hg).2, fun _ => hC.one_ne_zero,
      by rw [(vA _ (by simp)).2, r.1, Lean.Grind.Semiring.one_mul],
      by rw [(vA _ (by simp)).2, r.2.1, Lean.Grind.Semiring.one_mul],
      by rw [(vA _ (by simp)).2, r.2.2, Lean.Grind.Semiring.one_mul]⟩

end

/-! ## The accumulator's operations in XYZZ coordinates, inlined, its `ZZZ` in `R`'s `z` -/

/-- What the XYZZ formulas need of the comb's slots: those each names apart. -/
structure ZOkI (K : TCombCfg) (A : Pt) : Prop where
  madd : [K.L.S.t0, K.L.S.t1, K.L.S.t2, K.L.S.t3, K.L.S.t4, A.x, A.y, A.z, K.Q.x, K.Q.y, K.L.R.z].Nodup
  dbl : [K.L.S.t0, K.L.S.t1, K.L.S.t2, K.L.S.t3, K.L.S.t4, K.L.S.t5, K.L.S.a, A.x, A.y, A.z, K.L.R.z].Nodup
  toh : [A.x, A.y, A.z, K.L.R.z].Nodup
  dbl3 : [K.L.S.t0, K.L.S.t1, K.L.S.t2, K.L.S.t3, K.L.S.t4, A.x, A.y, A.z, K.L.R.z].Nodup

theorem zmaddI_out (S : RcbSlots) (p q : Pt) (z : Nat) :
    ∀ op ∈ maddZIP S p q z, op.out ∈ rcbW S p ∨ op.out = z := by
  intro op hop
  simp only [maddZIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> simp [rcbW, FOp.out]

theorem zdblI_out (S : RcbSlots) (p : Pt) (z : Nat) :
    ∀ op ∈ dblZAIP S p z, op.out ∈ rcbW S p ∨ op.out = z := by
  intro op hop
  simp only [dblZAIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> simp [rcbW, FOp.out]

theorem zdbl3I_out (S : RcbSlots) (p : Pt) (z : Nat) :
    ∀ op ∈ dblZM3IP S p z, op.out ∈ rcbW S p ∨ op.out = z := by
  intro op hop
  simp only [dblZM3IP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rcbW, FOp.out]

theorem ztohI_out (S : RcbSlots) (p : Pt) (z : Nat) : ∀ op ∈ ztohIP p z, op.out ∈ rcbW S p ∨ op.out = z := by
  intro op hop
  simp only [ztohIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> simp [rcbW, FOp.out]

theorem zmaddI_slots (S : RcbSlots) (p q : Pt) (z : Nat) :
    ∀ op ∈ maddZIP S p q z, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p ∨ x = q.x ∨ x = q.y ∨ x = z := by
  intro op hop x hx
  simp only [maddZIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

theorem zdblI_slots (S : RcbSlots) (p : Pt) (z : Nat) :
    ∀ op ∈ dblZAIP S p z, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p ∨ x = S.a ∨ x = z := by
  intro op hop x hx
  simp only [dblZAIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

theorem zdbl3I_slots (S : RcbSlots) (p : Pt) (z : Nat) :
    ∀ op ∈ dblZM3IP S p z, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p ∨ x = z := by
  intro op hop x hx
  simp only [dblZM3IP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

theorem ztohI_slots (S : RcbSlots) (p : Pt) (z : Nat) :
    ∀ op ∈ ztohIP p z, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p ∨ x = z := by
  intro op hop x hx
  simp only [ztohIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}
  {base : Addr}

/-- The accumulator `A` in XYZZ coordinates, its `ZZZ` in `R`'s `z`. -/
def ZAtI (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (A : Pt) (X : Point C) : Prop :=
  PLt K C base s.mem A ∧ wordsVal s.mem base K.L.R.z K.L.M.n < C.p ∧
  InvZ C (tmv C K.L.M.n base s A.x) (tmv C K.L.M.n base s A.y) (tmv C K.L.M.n base s A.z)
    (tmv C K.L.M.n base s K.L.R.z) X

/-- The accumulator `A` for `X`: in XYZZ coordinates for `xyzz`, else Jacobian. -/
def AccAtI (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (A : Pt) (X : Point C) : Prop :=
  (K.xyzz = true → ZAtI K C base s A X) ∧ (K.xyzz = false → JAt K C base s A X)

/-- For `xyzz`, the accumulator's `ZZZ` reduced. -/
def ZLtI (K : TCombCfg) (C : Curve) (base : Addr) (m : Mem) : Prop :=
  K.xyzz = true → wordsVal m base K.L.R.z K.L.M.n < C.p

theorem ZAtI.congr {s t : State} {X : Point C} (e : PV K t.mem base A = PV K s.mem base A)
    (ez : wordsVal t.mem base K.L.R.z K.L.M.n = wordsVal s.mem base K.L.R.z K.L.M.n) (h : ZAtI K C base s A X) :
    ZAtI K C base t A X := by
  refine ⟨h.1.congr e, by rw [ez]; exact h.2.1, ?_⟩
  simp only [PV, Prod.mk.injEq] at e
  obtain ⟨ex, ey, ez'⟩ := e
  show InvZ C (toM _ _ _) (toM _ _ _) (toM _ _ _) (toM _ _ _) X
  rw [ex, ey, ez', ez]
  exact h.2.2

theorem AccAtI.congr {s t : State} {X : Point C} (e : PV K t.mem base A = PV K s.mem base A)
    (ez : wordsVal t.mem base K.L.R.z K.L.M.n = wordsVal s.mem base K.L.R.z K.L.M.n) (h : AccAtI K C base s A X) :
    AccAtI K C base t A X :=
  ⟨fun hx => (h.1 hx).congr e ez, fun hx => (h.2 hx).congr e⟩

theorem ZLtI.congr {m m' : Mem} (ez : wordsVal m' base K.L.R.z K.L.M.n = wordsVal m base K.L.R.z K.L.M.n)
    (h : ZLtI K C base m) : ZLtI K C base m' := fun hx => by rw [ez]; exact h hx

theorem rz_slA : SlA K bAt A K.L.R.z := slA_R _ (by simp)

theorem rz_ws : K.L.R.z ∈ ladWs K.L := by simp [ladWs]

theorem slA_WZ (x : Nat) (hx : x ∈ rcbW K.L.S A ∨ x = K.L.R.z) : SlA K bAt A x :=
  hx.elim (slA_W_A x) fun e => e ▸ rz_slA

theorem wsZ (x : Nat) (hx : x ∈ rcbW K.L.S A ∨ x = K.L.R.z) : x ∈ ladWs K.L ∨ x ∈ [A.x, A.y, A.z] :=
  hx.elim (rcbW_A x) fun e => .inl (e ▸ rz_ws)

/-- `Q`'s slots are none of the XYZZ formulas' outputs. -/
theorem Q_notZ (hA : AccOk K bAt A) {ops : List FOp} (hO : ∀ op ∈ ops, op.out ∈ rcbW K.L.S A ∨ op.out = K.L.R.z)
    {x : Nat} (hx : x ∈ [K.Q.x, K.Q.y, K.Q.z]) : ∀ op ∈ ops, op.out ≠ x := fun op hop e => by
  rcases hO op hop with h | h
  · exact Q_notA hA hx (e ▸ h)
  · exact R_ne_Q hA K.L.R.z (by simp) x hx (h.symm.trans e)

/-- `(A, ZZZ) = (A, ZZZ) + Q` in place, inlined, on any curve. -/
theorem zmaddAG_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hz : ZOkI K A) (hC : Law C)
    {s : State} {T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X E : Point C}
    {g : Prop} (hX : onCurve C X = true) (hE : onCurve C E = true) (la : PLt K C base s.mem A)
    (lz : wordsVal s.mem base K.L.R.z K.L.M.n < C.p)
    (ja : g → ZAtI K C base s A X) (qa : QAt K C base s E) (hsafe : g → X ≠ .infinity ∧ X ≠ E) :
    WP isa (fprog K.F (maddZIP K.L.S A K.Q K.L.R.z) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem A ∧ wordsVal t.mem base K.L.R.z K.L.M.n < C.p ∧
      (g → ZAtI K C base t A (Spec.Weierstrass.add X E)) := by
  obtain lq := qa.1.1
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lq
  have lA : PLt K C base s.mem A := la
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lA
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z, K.Q.x, K.Q.y, K.L.R.z]
    (fun op hop x hx => ?_) (fun x hx => ?_) (by simp [maddZIP, readsOk, FOp.ins, FOp.out])
    (fun op hop => wsZ _ (zmaddI_out _ _ _ _ op hop)) (fun x hx => ?_))
    fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
      PV.of_words fun x hx => ft x (slA_Q h x hx) (Q_notZ hA (zmaddI_out _ _ _ _) hx), ?_⟩
  · rcases zmaddI_slots _ _ _ _ op hop x hx with e | e | e | e
    · exact slA_W_A x e
    · exact slA_Q h x (by simp [e])
    · exact slA_Q h x (by simp [e])
    · exact e ▸ rz_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e | e
    iterate 3 (· exact slA_A x (by simp [e]))
    · exact slA_Q h x (by simp [e])
    · exact slA_Q h x (by simp [e])
    · exact e ▸ rz_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [lA.1, lA.2.1, lA.2.2, lq.1, lq.2.1, lz]
  · obtain vA : ∀ x ∈ [A.x, A.y, A.z, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (maddZIP K.L.S A K.Q K.L.R.z) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e | e <;> simp [e])))
    obtain lt : PLt K C base t.mem A := fun x hx => (vA x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])).1
    obtain lzt := (vA K.L.R.z (by simp)).1
    refine ⟨lt, lzt, fun hg => ⟨lt, lzt, ?_⟩⟩
    show InvZ C (tmv C K.L.M.n base t A.x) (tmv C K.L.M.n base t A.y) (tmv C K.L.M.n base t A.z)
      (tmv C K.L.M.n base t K.L.R.z) _
    rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
    obtain r := maddZIP_run K.L.S A K.Q K.L.R.z (tmv C K.L.M.n base s) hz.madd
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at r
    rw [r.1, r.2.1, r.2.2.1, r.2.2.2]
    obtain eE := entry_affine hC qa.2.2 qa.1.2
    subst eE
    obtain ⟨hX0, hne⟩ := hsafe hg
    exact InvZ.maddAny hC hX hE (ja hg).2.2 hX0 hne

/-- `(A, ZZZ) = 2 (A, ZZZ)` in place, inlined, on any curve. -/
theorem zdblAG_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hz : ZOkI K A) (hC : Law C)
    {s : State} {T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s)
    {X : Point C} {g : Prop} (hX : onCurve C X = true) (la : PLt K C base s.mem A)
    (lz : wordsVal s.mem base K.L.R.z K.L.M.n < C.p) (ja : g → ZAtI K C base s A X) :
    WP isa (fprog K.F (dblZAIP K.L.S A K.L.R.z) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem A ∧ wordsVal t.mem base K.L.R.z K.L.M.n < C.p ∧
      (g → ZAtI K C base t A (Spec.Weierstrass.add X X)) := by
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain aSl : SlA K bAt A K.L.S.a := slA_lad (ladR_slots K.L _ (by simp [ladR, ladRo]))
  obtain laa : wordsVal s.mem base K.L.S.a K.L.M.n < C.p := by rw [iv.coeffA]; exact Nat.mod_lt _ hp
  have lA : PLt K C base s.mem A := la
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lA
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z, K.L.S.a, K.L.R.z]
    (fun op hop x hx => ?_) (fun x hx => ?_) (by simp [dblZAIP, readsOk, FOp.ins, FOp.out])
    (fun op hop => wsZ _ (zdblI_out _ _ _ op hop)) (fun x hx => ?_))
    fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
      PV.of_words fun x hx => ft x (slA_Q h x hx) (Q_notZ hA (zdblI_out _ _ _) hx), ?_⟩
  · rcases zdblI_slots _ _ _ op hop x hx with e | e | e
    · exact slA_W_A x e
    · exact e ▸ aSl
    · exact e ▸ rz_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e
    iterate 3 (· exact slA_A x (by simp [e]))
    · exact e ▸ aSl
    · exact e ▸ rz_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [lA.1, lA.2.1, lA.2.2, laa, lz]
  · obtain vA : ∀ x ∈ [A.x, A.y, A.z, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (dblZAIP K.L.S A K.L.R.z) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e | e <;> simp [e])))
    obtain lt : PLt K C base t.mem A := fun x hx => (vA x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])).1
    obtain lzt := (vA K.L.R.z (by simp)).1
    refine ⟨lt, lzt, fun hg => ⟨lt, lzt, ?_⟩⟩
    show InvZ C (tmv C K.L.M.n base t A.x) (tmv C K.L.M.n base t A.y) (tmv C K.L.M.n base t A.z)
      (tmv C K.L.M.n base t K.L.R.z) _
    rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
    obtain r := dblZAIP_run K.L.S A K.L.R.z (tmv C K.L.M.n base s) hz.dbl
    obtain ea : tmv C K.L.M.n base s K.L.S.a = Fin.ofNat C.p C.a := by
      show toM _ _ _ = _
      rw [iv.coeffA, toM_mont h.unit]
    rw [ea, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at r
    rw [r.1, r.2.1, r.2.2.1, r.2.2.2]
    exact InvZ.dblAny hC hX (ja hg).2.2

/-- `(A, ZZZ) = 2 (A, ZZZ)` in place, for `a = -3` (`InvZ.dbl`). -/
theorem zdbl3AG_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hz : ZOkI K A) (hC : Law C)
    (ha3 : AM3 C) {s : State} {T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s)
    {X : Point C} {g : Prop} (hX : onCurve C X = true) (la : PLt K C base s.mem A)
    (lz : wordsVal s.mem base K.L.R.z K.L.M.n < C.p) (ja : g → ZAtI K C base s A X) :
    WP isa (fprog K.F (dblZM3IP K.L.S A K.L.R.z) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem A ∧ wordsVal t.mem base K.L.R.z K.L.M.n < C.p ∧
      (g → ZAtI K C base t A (Spec.Weierstrass.add X X)) := by
  have lA : PLt K C base s.mem A := la
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lA
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z, K.L.R.z]
    (fun op hop x hx => ?_) (fun x hx => ?_) (by simp [dblZM3IP, readsOk, FOp.ins, FOp.out])
    (fun op hop => wsZ _ (zdbl3I_out _ _ _ op hop)) (fun x hx => ?_))
    fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
      PV.of_words fun x hx => ft x (slA_Q h x hx) (Q_notZ hA (zdbl3I_out _ _ _) hx), ?_⟩
  · rcases zdbl3I_slots _ _ _ op hop x hx with e | e
    · exact slA_W_A x e
    · exact e ▸ rz_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e
    iterate 3 (· exact slA_A x (by simp [e]))
    · exact e ▸ rz_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [lA.1, lA.2.1, lA.2.2, lz]
  · obtain vA : ∀ x ∈ [A.x, A.y, A.z, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (dblZM3IP K.L.S A K.L.R.z) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e | e <;> simp [e])))
    obtain lt : PLt K C base t.mem A := fun x hx => (vA x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])).1
    obtain lzt := (vA K.L.R.z (by simp)).1
    refine ⟨lt, lzt, fun hg => ⟨lt, lzt, ?_⟩⟩
    show InvZ C (tmv C K.L.M.n base t A.x) (tmv C K.L.M.n base t A.y) (tmv C K.L.M.n base t A.z)
      (tmv C K.L.M.n base t K.L.R.z) _
    rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
    obtain r := dblZM3IP_run K.L.S A K.L.R.z (tmv C K.L.M.n base s) hz.dbl3
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at r
    rw [r.1, r.2.1, r.2.2.1, r.2.2.2]
    exact InvZ.dbl hC ha3 hX (ja hg).2.2

/-- `A` to homogeneous coordinates in place, `(X ZZZ, Y ZZ, ZZ ZZZ)`. -/
theorem ztohAG_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hz : ZOkI K A) (hC : Law C)
    {s : State} {T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s)
    {X : Point C} {g : Prop} (la : PLt K C base s.mem A) (lz : wordsVal s.mem base K.L.R.z K.L.M.n < C.p)
    (ja : g → ZAtI K C base s A X) :
    WP isa (fprog K.F (ztohIP A K.L.R.z) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PLt K C base t.mem A ∧ (g → OAt K C base t A X) := by
  have lA : PLt K C base s.mem A := la
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lA
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z, K.L.R.z]
    (fun op hop x hx => slA_WZ x (ztohI_slots _ _ _ op hop x hx)) (fun x hx => ?_)
    (by simp [ztohIP, readsOk, FOp.ins, FOp.out]) (fun op hop => wsZ _ (ztohI_out _ _ _ op hop))
    (fun x hx => ?_)) fun t ⟨kt, ut, vt, _⟩ => ⟨kt, ut, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e
    iterate 3 (· exact slA_A x (by simp [e]))
    · exact e ▸ rz_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [lA.1, lA.2.1, lA.2.2, lz]
  · obtain vA : ∀ x ∈ [A.x, A.y, A.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (ztohIP A K.L.R.z) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])))
    obtain lt : PLt K C base t.mem A := fun x hx => (vA x hx).1
    refine ⟨lt, fun hg => ⟨lt, ?_⟩⟩
    obtain r := ztohIP_run A K.L.R.z (tmv C K.L.M.n base s) hz.toh
    rw [Prod.mk.injEq, Prod.mk.injEq] at r
    obtain ⟨Z, hZZ, hZZZ, hJ⟩ := (ja hg).2.2
    refine ⟨_, _, Z, Z * Z, hJ, fun hZ => hC.mul_ne_zero hZ hZ, ?_, ?_, ?_⟩
    · rw [(vA _ (by simp)).2, r.1, hZZZ]; grind
    · rw [(vA _ (by simp)).2, r.2.1, hZZ]; grind
    · rw [(vA _ (by simp)).2, r.2.2, hZZ, hZZZ]

end

/-! ## The inlined accumulator, by `xyzz` -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}
  {base : Addr}

/-- `A = Q`, an affine entry, inlined: `Q` kept, `A` holds `E`. -/
theorem accLoadI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) {s : State} (hs : Scr s base 4096)
    {E : Point C} (qa : QAt K C base s E) :
    WP isa (.block (K.accLoadI A)) s fun t => Rest [.r4] s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PLt K C base t.mem A ∧ ZLtI K C base t.mem ∧
      AccAtI K C base t A E := by
  obtain uA : ∀ w ∈ [(A.x, 8 * K.L.M.n), (A.y, 8 * K.L.M.n), (A.z, 8 * K.L.M.n)], w ∈ lwA K A :=
    fun w hw => List.mem_append_right _ hw
  obtain ⟨hL, -⟩ := slA_lay h hA
  have nw := hs.nowrap
  unfold TCombCfg.accLoadI
  cases hx : K.xyzz
  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    refine WP.mono (copyI_ok h hA hs (o := A) (a := K.Q) slA_A (slA_Q h) (A_ne3 h hA) (A_ne_Q h hA))
      fun t ⟨kt, ot, ct, kp⟩ => ⟨kt, (Outs.unch ot).mono uA,
        PV.of_words fun x hx' => kp x (slA_Q h x hx') fun ha => A_ne_Q h hA x ha x hx' rfl,
        qa.1.1.congr ct, fun e => absurd (hx.symm.trans e) (by decide),
        fun e => absurd (hx.symm.trans e) (by decide), fun _ => qa.jat.congr ct⟩
  · simp only [↓reduceIte]
    rw [WP.block_append_iff]
    refine WP.mono (copyI_ok h hA hs (o := A) (a := K.Q) slA_A (slA_Q h) (A_ne3 h hA) (A_ne_Q h hA))
      fun u ⟨ku, ou, cu, kpu⟩ => ?_
    obtain qz : SlA K bAt A K.Q.z := slA_Q h _ (by simp)
    obtain rq : K.L.R.z ≠ K.Q.z := R_ne_Q hA _ (by simp) _ (by simp)
    obtain ap := hL.apart _ _ rz_slA qz rq
    obtain zle := hL.le _ rz_slA
    obtain qle := hL.le _ qz
    refine WP.mono (copy_ok (2 * K.L.M.n) (hs.of_rest ku (by decide)) (o := K.L.R.z) (a := K.Q.z)
      (by omega_using [zle]) (by omega_using [qle]) (by
        rcases ap with e | e
        · exact .inl (by omega_using [e])
        · exact .inr (by omega_using [e]))) fun t ⟨vt, kt, ot⟩ => ?_
    obtain keep : ∀ x, SlA K bAt A x → x ≠ K.L.R.z →
        wordsVal t.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n := fun x hx' hne => by
      obtain a := hL.apart _ _ hx' rz_slA hne
      obtain xle := hL.le _ hx'
      exact ot.wordsVal (by omega_using [a]) (by omega_using [xle, nw])
    obtain ep : PV K t.mem base A = PV K s.mem base K.Q := (PV.of_words fun x hx' => keep x (slA_A x hx')
      fun e => A_ne_lad h hA hx' (R_lad (by simp)) e).trans cu
    obtain eq : PV K t.mem base K.Q = PV K s.mem base K.Q := (PV.of_words fun x hx' => keep x (slA_Q h x hx')
      fun e => R_ne_Q hA _ (by simp) x hx' e.symm).trans (PV.of_words fun x hx' =>
        kpu x (slA_Q h x hx') fun ha => A_ne_Q h hA x ha x hx' rfl)
    obtain wz : wordsVal t.mem base K.L.R.z K.L.M.n = wordsVal s.mem base K.Q.z K.L.M.n := by
      rw [wordsVal_eq_val32, vt, ← wordsVal_eq_val32]
      exact kpu _ qz fun ha => A_ne_Q h hA _ ha _ (by simp) rfl
    obtain lq := qa.1.1
    simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lq
    obtain lz : wordsVal t.mem base K.L.R.z K.L.M.n < C.p := by rw [wz]; exact lq.2.2
    refine ⟨(ku.mono (by simp)).trans kt, unch_lwA ((Outs.unch ou).mono uA)
      ((Outside.unch ot).cover fun w hw => ?_), eq, qa.1.1.congr ep, fun _ => lz,
      fun _ => ⟨qa.1.1.congr ep, lz, ?_⟩, fun e => absurd (hx.symm.trans e) (by decide)⟩
    · rw [List.mem_singleton] at hw; subst hw
      exact ⟨(K.L.R.z, 8 * K.L.M.n), List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_, rz_ws, rfl⟩))), Nat.le_refl _, by dsimp only; omega_using []⟩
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

/-- `A = A + Q` in place, inlined, on any curve. -/
theorem accAddI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hz : ZOkI K A) (hC : Law C)
    {s : State} {T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X E : Point C}
    {g : Prop} (hX : onCurve C X = true) (hE : onCurve C E = true) (la : PLt K C base s.mem A)
    (lz : ZLtI K C base s.mem) (ja : g → AccAtI K C base s A X) (qa : QAt K C base s E)
    (hsafe : g → X ≠ .infinity ∧ X ≠ E) :
    WP isa (K.accAddI A) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PLt K C base t.mem A ∧ ZLtI K C base t.mem ∧
      (g → AccAtI K C base t A (Spec.Weierstrass.add X E)) := by
  unfold TCombCfg.accAddI
  cases hx : K.xyzz
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact WP.mono (jmaddAG_ok h hA hC iv hX hE la (fun hg => (ja hg).2 hx) qa hsafe)
      fun t ⟨kt, ut, qt, _, lt, jt⟩ => ⟨kt, ut, qt, lt, fun e => absurd (hx.symm.trans e) (by decide),
        fun hg => ⟨fun e => absurd (hx.symm.trans e) (by decide), fun _ => jt hg⟩⟩
  · simp only [↓reduceIte]
    exact WP.mono (zmaddAG_ok h hA hz hC iv hX hE la (lz hx) (fun hg => (ja hg).1 hx) qa hsafe)
      fun t ⟨kt, ut, qt, lt, zt, jt⟩ => ⟨kt, ut, qt, lt, fun _ => zt,
        fun hg => ⟨fun _ => jt hg, fun e => absurd (hx.symm.trans e) (by decide)⟩⟩

/-- `A = 2 A` in place, inlined, by the form `f` (`dblOfI`). -/
theorem accDblI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hz : ZOkI K A) (hC : Law C)
    {f : CombForm} (hf : f = .m3 → AM3 C) {s : State} {T : Addr} {B : Nat}
    (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X : Point C} {g : Prop} (hX : onCurve C X = true)
    (la : PLt K C base s.mem A) (lz : ZLtI K C base s.mem) (ja : g → AccAtI K C base s A X) :
    WP isa (K.dblOfI f A) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PLt K C base t.mem A ∧ ZLtI K C base t.mem ∧
      (g → AccAtI K C base t A (Spec.Weierstrass.add X X)) := by
  obtain jac : K.xyzz = false → WP isa (match f with
      | .m3 => fprog K.F (dblJMulT K.L.S A) K.u
      | _ => fprog K.F (dblJAIP K.L.S A) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PLt K C base t.mem A ∧ ZLtI K C base t.mem ∧
      (g → AccAtI K C base t A (Spec.Weierstrass.add X X)) := fun hx =>
    WP.mono (dblOfAG_ok h hA hC hf iv hX la (fun hg => (ja hg).2 hx))
      fun t ⟨kt, ut, qt, _, lt, jt⟩ => ⟨kt, ut, qt, lt, fun e => absurd (hx.symm.trans e) (by decide),
        fun hg => ⟨fun e => absurd (hx.symm.trans e) (by decide), fun _ => jt hg⟩⟩
  obtain xy : K.xyzz = true → WP isa (match f with
      | .m3 => fprog K.F (dblZM3IP K.L.S A K.L.R.z) K.u
      | _ => fprog K.F (dblZAIP K.L.S A K.L.R.z) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PLt K C base t.mem A ∧ ZLtI K C base t.mem ∧
      (g → AccAtI K C base t A (Spec.Weierstrass.add X X)) := by
    intro hx
    cases f <;> dsimp only
    case m3 =>
      exact WP.mono (zdbl3AG_ok h hA hz hC (hf rfl) iv hX la (lz hx) (fun hg => (ja hg).1 hx))
        fun t ⟨kt, ut, qt, lt, zt, jt⟩ => ⟨kt, ut, qt, lt, fun _ => zt,
          fun hg => ⟨fun _ => jt hg, fun e => absurd (hx.symm.trans e) (by decide)⟩⟩
    all_goals
      exact WP.mono (zdblAG_ok h hA hz hC iv hX la (lz hx) (fun hg => (ja hg).1 hx))
        fun t ⟨kt, ut, qt, lt, zt, jt⟩ => ⟨kt, ut, qt, lt, fun _ => zt,
          fun hg => ⟨fun _ => jt hg, fun e => absurd (hx.symm.trans e) (by decide)⟩⟩
  unfold TCombCfg.dblOfI
  cases hx : K.xyzz <;> cases f <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first | exact xy hx | exact jac hx

/-- `A` to homogeneous coordinates in place, inlined. -/
theorem accTohI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hz : ZOkI K A) (hC : Law C)
    {s : State} {T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s)
    {X : Point C} {g : Prop} (la : PLt K C base s.mem A) (lz : ZLtI K C base s.mem)
    (ja : g → AccAtI K C base s A X) :
    WP isa (K.accTohI A) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PLt K C base t.mem A ∧ (g → OAt K C base t A X) := by
  unfold TCombCfg.accTohI
  cases hx : K.xyzz
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact tohAG_ok h hA hC iv la (fun hg => (ja hg).2 hx)
  · simp only [↓reduceIte]
    exact ztohAG_ok h hA hz hC iv la (lz hx) (fun hg => (ja hg).1 hx)

end

/-! ## The top comb's entry, inlined -/

/-- `HConfigI`'s side conditions of a comb's code, without its table's: those
the signed entry at a constant row needs, for the top comb. -/
structure TConfigI (K : TCombCfg) (C : Curve) (st hb bAt : Nat) : Prop where
  layout : LayoutI K
  fieldK : K.F.k = K.L.M.n
  fieldM : K.F.m = C.p
  modulus : VG.Proof.Weierstrass.Arm.Mont.ModOk K.L.M.n C.p
  unit : UnitMod C.p (2 ^ (64 * K.L.M.n))
  one_lt : K.one < C.p
  one : toM C.p (2 ^ (64 * K.L.M.n)) K.one = 1
  w2 : 2 ≤ K.w
  w9 : K.w < 9
  st10 : st ≤ 1023
  bitsLow : 4096 ≤ hb
  bitsEnd : hb + K.w * st * K.J ≤ 8192
  encWs : encodable (BitVec.ofNat 32 (K.w * st)) = true
  encRow : encodable (BitVec.ofNat 32 (16 * K.L.M.n * K.H)) = true
  encEntry : encodable (BitVec.ofNat 32 (16 * K.L.M.n)) = true
  encH : encodable (BitVec.ofNat 32 (K.H + 1)) = true
  bLe : bAt + 8 * K.L.M.n ≤ own K.L.M.n
  bW : ∀ w ∈ ladWx K.L (own K.L.M.n), bAt + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ bAt

theorem TConfigI.halfBound {K : TCombCfg} {C : Curve} {st hb bAt : Nat} (h : TConfigI K C st hb bAt) :
    K.H + 1 < 2 ^ 31 := by
  have hw := h.w9
  have bound : K.H ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega_using [hw])
  omega_using [bound]

theorem TConfigI.formB {K : TCombCfg} {C : Curve} {st hb bAt : Nat} (h : TConfigI K C st hb bAt) (f : CombForm) :
    (K.formSI f bAt).b3 + 8 * K.L.M.n ≤ own K.L.M.n ∧ ∀ w ∈ ladWx K.L (own K.L.M.n),
      (K.formSI f bAt).b3 + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ (K.formSI f bAt).b3 := by
  rcases formSI_b3 K f bAt with e | e <;> rw [e]
  · exact ⟨h.bLe, h.bW⟩
  · obtain ⟨lo, -⟩ := h.layout.nums
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
    obtain ⟨-, -, -, -, -, -, -, -, -, b⟩ := lo
    exact ⟨b, ladLay_apart_wx h.layout.lad h.layout.wk (ladR_slots K.L _ (by simp [ladR, ladRo]))
      (h.layout.lad.ro _ (by simp [ladRo]))⟩

theorem TConfigI.keep {K : TCombCfg} {C : Curve} {st hb bAt : Nat} (h : TConfigI K C st hb bAt)
    {tbl : List (List (Nat × Nat))} {base T : Addr} {B : Nat} {s t : State} {rs : List Reg}
    (i : HInputsI K C tbl base T B hb (K.w * st * K.J) bAt s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (keep : Rest rs s t) (r12 : Reg.r12 ∉ rs) (mem : Unch base (ladWx K.L (own K.L.M.n)) s.mem t.mem)
    (syms : t.syms = s.syms) : HInputsI K C tbl base T B hb (K.w * st * K.J) bAt t := by
  obtain ⟨lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, z, a, -⟩ := lo
  obtain ⟨b, rb⟩ := h.formB (CombForm.ofA C.p C.a)
  have hown := h.layout.wk.le
  have nowrap := i.scr.nowrap
  have bounded := h.layout.bounded
  have hlo := h.bitsLow
  have hend := h.bitsEnd
  obtain frame : Frame [⟨base, 4096⟩] s.mem t.mem := outside_frame
    (mem.outside (o := 0) (n := 4096) bounded) (Nat.le_refl _)
  obtain ra : ∀ w ∈ ladWx K.L (own K.L.M.n), K.L.S.a + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.L.S.a :=
    ladLay_apart_wx h.layout.lad h.layout.wk (ladR_slots K.L _ (by simp [ladR, ladRo]))
      (h.layout.lad.ro _ (by simp [ladRo]))
  obtain hmo : ∀ w ∈ ladWx K.L (own K.L.M.n), K.L.M.mo + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.L.M.mo := by
    intro w hw
    simp only [ladWx, ladW, List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with (⟨y, hy, rfl⟩ | rfl) | rfl
    · exact (h.layout.lad.lay.mo y (ladWs_slots K.L y hy)).symm
    · exact i.mod.sep
    · exact .inl h.layout.wk.mo
  have hM := i.mod
  have hmo4 := hM.mo
  refine ⟨i.scr.of_rest keep r12, i.far.of_rest keep,
    ⟨hM.n0, hM.mo, hM.tmp, hM.sep, by rw [mem.wordsVal hmo (by omega_using [hmo4, nowrap])]; exact hM.val,
      hM.inv, hM.red⟩,
    i.table.of_frame (by rw [keep.rd, keep.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
    by rw [syms]; exact i.symbol, ?_, ?_, ?_, ?_⟩
  · rw [mem.wordsVal h.layout.zeroW (by omega_using [z, hown]), i.zero]
  · intro j hj
    rw [mem.byte (fun w hw => .inr (by have := bounded w hw; omega_using [hlo, this])) (by omega_using [hend, hj]),
      i.bits j hj]
  · rw [mem.wordsVal ra (by omega_using [a, hown]), i.coeffA]
  · rw [mem.wordsVal rb (by omega_using [b, hown]), i.coeffB]

theorem hentryTF_ok (K : TCombCfg) {C : Curve} {P : Point C} {F : List (List (Nat × Nat))} {st hb bAt : Nat}
    (h : TConfigI K C st hb bAt) (hC : Law C) {s : State} {base T : Addr} {tbl : List (List (Nat × Nat))}
    {B i c j J' : Nat}
    (inp : HInputsI K C tbl base T B hb (K.w * st * K.J) bAt s) (hi : i < st) (hc : c < K.J)
    (gc : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i)) (hc8 : c < 256)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (htF : TableMem s T (tableWords K C F)) (hFl : F.length = J') (hFr : ∀ j < J', (F.getD j []).length = K.H)
    (hj : j < J') (hoff : 16 * K.L.M.n * K.H * j < 2 ^ 32)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C F).length⟩ ⟨base, 4096⟩)
    {D : Int} (hE : zmul D P = if hTop B K.w st c i then ptN C (combAt F j (hIdx B K.w st c i))
      else negPt (ptN C (combAt F j (hIdx B K.w st c i)))) :
    WP isa (K.hentryTF hb st (16 * K.L.M.n * K.H * j)) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (ladWx K.L (own K.L.M.n)) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) ∧
      (∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.Q.x) (tmv C K.L.M.n base t K.Q.y) (tmv C K.L.M.n base t K.Q.z)
        (zmul D P) ∧ tmv C K.L.M.n base t K.Q.z = 1 := by
  unfold TCombCfg.hentryTF
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain hfit : C.p ≤ 2 ^ (64 * K.L.M.n) := Nat.le_of_lt h.modulus.m_lt
  obtain ⟨lo, hqy, hqz, qap, -, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap
  obtain ⟨rx, ry, rz, qx, qy, qz, ng, zr, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, qzr, -⟩ := qap
  have hown := h.layout.wk.le
  have nowrap := inp.scr.nowrap
  have hlo := h.bitsLow
  have hbE := h.bitsEnd
  obtain hi10 : i < 1024 := by have := h.st10; omega_using [hi, this]
  refine WP.seq (WP.mono_syms (hdigitF_ok K inp.scr inp.far h.w2 h.w9 h.encWs hi hc hlo hbE hc8 hi10 gc
    inp.bits) fun u ⟨gu, ku⟩ syu => ?_)
  obtain iu : HInputsI K C tbl base T B hb (K.w * st * K.J) bAt u :=
    h.keep inp hd ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain htFu : TableMem u T (tableWords K C F) :=
    ⟨htF.fit, by rw [ku.keep.rd, ku.keep.wr]; exact htF.readable, by rw [ku.mem]; exact htF.words⟩
  refine WP.seq (WP.mono_syms (selectTableT_ok K (a := hIdx B K.w st c i + 1) iu.scr
    (by omega_using [hqz, qz, hown]) (by omega_using [zr, hown]) qzr
    (Nat.lt_of_lt_of_le h.one_lt hfit) iu.zero
    (by have := h.modulus.n3; omega_using [this]) h.halfBound (by omega_using [hidx, hHd]) gu
    hoff htFu iu.symbol hFl hFr hj hp hfit hdF h.encRow h.encEntry h.encH) fun v ⟨xv, yv, zv, kv, ov⟩ syv => ?_)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at xv yv zv
  obtain ouv : Unch base (ladWx K.L (own K.L.M.n)) u.mem v.mem :=
    (unch_three ov.unch).cover fun w hw => h.layout.entry_cover w (List.mem_append_right _ hw)
  obtain iv : HInputsI K C tbl base T B hb (K.w * st * K.J) bAt v := h.keep iu hd kv (by decide) ouv syv
  obtain ylt : wordsVal v.mem base K.Q.y K.L.M.n < C.p := by rw [yv]; exact Nat.mod_lt _ hp
  obtain oldR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z],
      wordsVal v.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain lowx : x + 8 * K.L.M.n ≤ own K.L.M.n := by rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    obtain qx' : x + 8 * K.L.M.n ≤ K.Q.x ∨ K.Q.x + 24 * K.L.M.n ≤ x := by
      rcases hx with rfl | rfl | rfl <;> with_reducible assumption
    rw [ov.wordsVal qx' (by omega_using [lowx, hown]), ku.mem]
  obtain mask : ∀ a, Rest VG.Proof.Weierstrass.Arm.Mont.callClob v a →
      Unch base [(K.neg, 8 * K.L.M.n), (own K.L.M.n, 64 * K.L.M.n)] v.mem a.mem →
      WP isa (.block (K.hsignMaskF hb st)) a fun b =>
        b.gpr .r10 = (if hTop B K.w st c i = true then 0 else BitVec.allOnes 32) ∧ RegOnly [.r4, .r10] a b := by
    intro a keep mem
    refine hsignMaskF_ok K (iv.scr.of_rest keep (by decide)) (iv.far.of_rest keep)
      (by have := h.w2; omega_using [this]) h.encWs hi hc hlo hbE hc8 hi10
      (by rw [keep.gpr .r11 (by decide), kv.gpr .r11 (by decide), ku.keep.gpr .r11 (by decide), gc])
      fun q hq => ?_
    rw [mem.byte (fun w hw => .inr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> (dsimp only; omega_using [ng, hown, hlo])))
      (by omega_using [hq, hbE]), iv.bits q hq]
  refine WP.mono (negateI_ok K (hTop B K.w st c i = true) h.layout iv.scr iv.far
    h.fieldM h.fieldK h.modulus iv.zero ylt mask) fun t ⟨kt, ot, rt, xt, yt, zt⟩ => ?_
  obtain ku' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob s u := ku.keep.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  obtain kv' : Rest VG.Proof.Weierstrass.Arm.Mont.callClob u v := kv.mono (by
    simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])
  refine ⟨ku'.trans (kv'.trans kt), ?_, fun x hx => (rt x hx).trans (oldR x hx), ?_, ?_, ?_⟩
  · have ou : Unch base (ladWx K.L (own K.L.M.n)) s.mem u.mem := by rw [ku.mem]; exact Unch.refl _ _ _
    exact (ou.trans (ouv.trans (ot.cover fun w hw => h.layout.entry_cover w
      (List.mem_append_left _ hw)))).cover fun w hw => ⟨w, by
        simpa only [List.mem_append, or_self] using hw, Nat.le_refl _, Nat.le_refl _⟩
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
  · show toM _ _ _ = _
    rw [zt, zv]
    exact h.one


/-- `TConfigI.keep` with `A` written too. -/
theorem TConfigI.keepA {K : TCombCfg} {C : Curve} {st hb bAt : Nat} {A : Pt} (h : TConfigI K C st hb bAt)
    (hA : AccOk K bAt A) {tbl : List (List (Nat × Nat))} {base T : Addr} {B : Nat} {s t : State} {rs : List Reg}
    (i : HInputsI K C tbl base T B hb (K.w * st * K.J) bAt s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (keep : Rest rs s t) (r12 : Reg.r12 ∉ rs) (mem : Unch base (lwA K A) s.mem t.mem)
    (syms : t.syms = s.syms) : HInputsI K C tbl base T B hb (K.w * st * K.J) bAt t := by
  obtain ⟨lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, z, a, -⟩ := lo
  obtain ⟨b, rb⟩ := h.formB (CombForm.ofA C.p C.a)
  have hown := h.layout.wk.le
  have nowrap := i.scr.nowrap
  have bounded := h.layout.bounded
  have hlo := h.bitsLow
  have hend := h.bitsEnd
  obtain hle := hA.le
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hle
  obtain ⟨lx, ly, lz⟩ := hle
  obtain apW : ∀ y, (∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x) →
      ∀ w ∈ wA K A, y + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ y := by
    intro y hy w hw
    simp only [wA, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hy A.x (by simp)).symm
    · exact (hy A.y (by simp)).symm
    · exact (hy A.z (by simp)).symm
  obtain sw : ∀ y ∈ ladSlots K.L, ∀ w ∈ wA K A, y + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ y :=
    fun y hy => apW y fun x hx => hA.sl x hx y hy
  obtain frame : Frame [⟨base, 4096⟩] s.mem t.mem := outside_frame
    (mem.outside (o := 0) (n := 4096) fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact bounded w hw
      · simp only [wA, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> exact ⟨Nat.zero_le _, by dsimp only; omega_using [lx, ly, lz, hown]⟩)
    (Nat.le_refl _)
  obtain ra : ∀ w ∈ lwA K A, K.L.S.a + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.L.S.a :=
    apart_append' (ladLay_apart_wx h.layout.lad h.layout.wk (ladR_slots K.L K.L.S.a (by simp [ladR, ladRo]))
      (h.layout.lad.ro K.L.S.a (by simp [ladRo]))) (sw K.L.S.a (ladR_slots K.L K.L.S.a (by simp [ladR, ladRo])))
  obtain hmo : ∀ w ∈ lwA K A, K.L.M.mo + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.L.M.mo := by
    refine apart_append' (fun w hw => ?_) (apW _ fun x hx => hA.mo x hx)
    simp only [ladWx, ladW, List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with (⟨y, hy, rfl⟩ | rfl) | rfl
    · exact (h.layout.lad.lay.mo y (ladWs_slots K.L y hy)).symm
    · exact i.mod.sep
    · exact .inl h.layout.wk.mo
  obtain rB : ∀ w ∈ lwA K A, (K.formSI (CombForm.ofA C.p C.a) bAt).b3 + 8 * K.L.M.n ≤ w.1 ∨
      w.1 + w.2 ≤ (K.formSI (CombForm.ofA C.p C.a) bAt).b3 := by
    refine apart_append' rb (apW _ fun x hx => ?_)
    rcases formSI_b3 K (CombForm.ofA C.p C.a) bAt with e | e <;> rw [e]
    · exact hA.b x hx
    · exact hA.sl x hx K.L.S.b3 (ladR_slots K.L K.L.S.b3 (by simp [ladR, ladRo]))
  have hM := i.mod
  have hmo4 := hM.mo
  refine ⟨i.scr.of_rest keep r12, i.far.of_rest keep,
    ⟨hM.n0, hM.mo, hM.tmp, hM.sep, by rw [mem.wordsVal hmo (by omega_using [hmo4, nowrap])]; exact hM.val,
      hM.inv, hM.red⟩,
    i.table.of_frame (by rw [keep.rd, keep.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
    by rw [syms]; exact i.symbol, ?_, ?_, ?_, ?_⟩
  · rw [mem.wordsVal (apart_append' h.layout.zeroW (apW _ fun x hx => hA.zero x hx))
      (by omega_using [z, hown]), i.zero]
  · intro j hj
    rw [mem.byte (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact .inr (by have := bounded w hw; omega_using [hlo, this])
        · simp only [wA, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> exact .inr (by dsimp only; omega_using [lx, ly, lz, hown, hlo]))
      (by omega_using [hend, hj]), i.bits j hj]
  · rw [mem.wordsVal ra (by omega_using [a, hown]), i.coeffA]
  · rw [mem.wordsVal rB (by omega_using [b, hown]), i.coeffB]

/-! ## The comb's configuration and invariant -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb w' bAt : Nat} {A : Pt}

/-- What the inlined comb with a narrower top comb needs, but the scalar's
bits and the state: the full combs' configuration, of the table's first `J`
rows; the accumulator's slots; the top comb's code's; the rows. -/
structure STopI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (hb w' bAt : Nat)
    (A : Pt) : Prop where
  cfg : HConfigI K C P (tbl.take K.J) 2 hb bAt
  acc : AccOk K bAt A
  top : TConfigI (K.topK w') C 2 (hb + 2 * K.J * (K.w - w')) bAt
  rows : GRows C P (sSpec K.w K.J w') tbl
  ww : w' ≤ K.w
  off : 16 * K.L.M.n * (K.topK w').H * (K.J * 2 ^ (K.w - w')) < 2 ^ 32
  topOff : K.topOff = 16 * K.L.M.n * (K.topK w').H * (K.J * 2 ^ (K.w - w'))
  zok : ZOkI K A
  /-- The rows' length lets the counter's round bits wrap out of the row's offset. -/
  rowWrap : 16 * K.L.M.n * K.H * 4194304 % 4294967296 = 0

theorem _root_.VG.Proof.Weierstrass.Arm.TCombAI.AccOk.topK {K : TCombCfg} {bAt : Nat} {A : Pt} (hA : AccOk K bAt A)
    (w' : Nat) : AccOk (K.topK w') bAt A :=
  ⟨hA.le, hA.ne, hA.sl, hA.mo, hA.tmp, hA.b, hA.zero, hA.wx, hA.mR, hA.mA, hA.dR, hA.dA, hA.sg, hA.s3⟩

/-- The top comb's inputs: the bits from `2 J (w - w')`, the whole table. -/
abbrev TInI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb w' bAt : Nat)
    (s : State) : Prop :=
  HInputsI (K.topK w') C tbl base T (B >>> (2 * (K.J * (K.w - w')))) (hb + 2 * K.J * (K.w - w'))
    ((K.topK w').w * 2 * (K.topK w').J) bAt s

theorem TInI.keep (h : STopI K C P tbl hb w' bAt A) {base T : Addr} {B : Nat} {s t : State} {rs : List Reg}
    (i : TInI K C tbl base T B hb w' bAt s) (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (keep : Rest rs s t) (r12 : Reg.r12 ∉ rs) (mem : Unch base (lwA K A) s.mem t.mem)
    (syms : t.syms = s.syms) : TInI K C tbl base T B hb w' bAt t :=
  h.top.keepA (h.acc.topK w') i hdw keep r12 mem syms

/-- The accumulator's invariant: the full combs' and the top comb's inputs,
`A`'s words reduced and, where `g`, a Jacobian triple of `[z]P`. -/
structure SSInvI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb w' bAt : Nat) (A : Pt) (s₀ : State) (g : Prop) (z : Int) (j : Nat) (s : State) : Prop where
  ab : ABaseI K C (tbl.take K.J) base T B hb 2 bAt A s₀ j s
  top : TInI K C tbl base T B hb w' bAt s
  lp : PLt K C base s.mem A
  lz : ZLtI K C base s.mem
  acc : g → AccAtI K C base s A (zmul z P)

/-- `A`'s words, kept by what writes only the ladder's. -/
theorem pvA_keep (h : STopI K C P tbl hb w' bAt A) {base : Addr} {s t : State} (hs : Scr s base 4096)
    (o : Unch base (ladWx K.L (own K.L.M.n)) s.mem t.mem) : PV K t.mem base A = PV K s.mem base A :=
  PV.of_words fun x hx => by
    obtain hle := h.acc.le x hx
    have own := h.cfg.layout.wk.le
    have nw := hs.nowrap
    exact o.wordsVal (h.acc.wx x hx) (by omega_using [hle, own, nw])

/-- Comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: its signed entry added
to `A` in place, exact where `g` makes it so, and `Z` for `c = 0`. -/
theorem stepSSI_ok (h : STopI K C P tbl hb w' bAt A) (hC : Law C) {g : Prop}
    {s₀ s : State} {base T : Addr} {B i c : Nat} {z : Int}
    (I : SSInvI K C P tbl base T B hb w' bAt A s₀ g z (TCombCfg.hctr (c + 1) i) s)
    (safe : g → zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (hDig B K.w 2 c i) P)
    (hi : i < 2) (hc : c < K.J)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 4096⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) :
    WP isa (K.stepSSI hb A) s fun t =>
      SSInvI K C P tbl base T B hb w' bAt A s₀ g (z + hDig B K.w 2 c i) (TCombCfg.hctr c i) t ∧
        t.z = decide (c = 0) := by
  apply WP.of_syms
  unfold TCombCfg.stepSSI
  obtain hh := h.cfg
  obtain hA := h.acc
  have hJ8 := hh.J8
  obtain hP := h.rows.onP
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain e1 : TCombCfg.hctr (c + 1) i - 1 = TCombCfg.hctr c i := by unfold TCombCfg.hctr; omega_using []
  obtain dec : WP isa (.block [decCounter]) s fun u =>
      u.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) ∧ RegOnly [.r11] s u :=
    wp_decCounter (by unfold TCombCfg.hctr; omega_using []) I.ab.r11 fun u up =>
      WP.block_nil ⟨by rw [up.gpr, e1], ⟨up.rest (by simp), up.mem⟩⟩
  refine WP.seq (WP.mono_syms dec fun u ⟨gu, ku⟩ syu => ?_)
  obtain Iu := I.ab.next hh hA hd (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
    (by rw [ku.mem]; exact Unch.refl _ _ _) gu syu
  obtain Tu := I.top.keep h hdw ku.keep (by decide) (by rw [ku.mem]; exact Unch.refl _ _ _) syu
  refine WP.seq (WP.mono_syms (hentryF_ok K hh hC Iu.inp hi hc gu hd h.rowWrap) fun v ⟨kv, ov, rv, lv, pv, zv⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), gu]
  obtain iv := keepA hh hA Iu.inp hd kv (by decide) (unch_lwA_of ov) syv
  obtain Tv := Tu.keep h hdw kv (by decide) (unch_lwA_of ov) syv
  obtain epw : PV K v.mem base A = PV K s.mem base A :=
    (pvA_keep h Iu.inp.scr ov).trans (by rw [ku.mem])
  obtain qv : QAt K C base v (zmul (hDig B K.w 2 c i) P) := ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain ezw : wordsVal v.mem base K.L.R.z K.L.M.n = wordsVal s.mem base K.L.R.z K.L.M.n := by
    rw [rv _ (by simp), ku.mem]
  refine WP.seq (WP.mono_syms (accAddI_ok hh hA h.zok hC iv (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
    (I.lp.congr epw) (I.lz.congr ezw) (fun hg => (I.acc hg).congr epw ezw) qv safe)
    fun a ⟨ka, ua, _, la, za, ja⟩ sya => ?_)
  obtain ga : a.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ka.gpr .r11 (by decide), gv]
  refine WP.mono_syms (hlast_ok hc8 ga) fun t ⟨zt, kt⟩ syt _ => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, zt⟩
  · refine Iu.next hh hA hd ?_ ?_ (by rw [kt.keep.gpr .r11 (by decide), ga]) (by rw [syt, sya, syv])
    · exact (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
        ((ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
        (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])))
    · rw [kt.mem]
      exact unch_lwA (unch_lwA_of ov) ua
  · refine (Tv.keep h hdw ka (by decide) ua sya).keep h hdw kt.keep (by decide) ?_ syt
    rw [kt.mem]; exact Unch.refl _ _ _
  · exact la.congr (p' := A) (by rw [kt.mem])
  · exact za.congr (by rw [kt.mem])
  · intro hg
    rw [← Int.add_comm (hDig B K.w 2 c i) z, Int.add_comm, ← hC.add_zmul hP]
    exact (ja hg).congr (by rw [kt.mem]) (by rw [kt.mem])

end

/-! ## A round -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb w' bAt : Nat} {A : Pt}

/-- A round's full combs from `J - 1` down, after `[z₀]P` and the top comb. -/
theorem loopSSI_ok (h : STopI K C P tbl hb w' bAt A) (hC : Law C) {g : Prop} {s₀ : State}
    {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 4096⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < 2) {z₀ : Int}
    (safe : ∀ j, 1 ≤ j → j ≤ K.J → g →
      zmul (z₀ + gPart B (sTs K.w K.J w') i j) P ≠ .infinity ∧
      zmul (z₀ + gPart B (sTs K.w K.J w') i j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P)
    {s : State} (I : SSInvI K C P tbl base T B hb w' bAt A s₀ g (z₀ + gPart B (sTs K.w K.J w') i K.J)
      (TCombCfg.hctr K.J i) s) :
    WP isa (.loop (K.stepSSI hb A) .ne) s fun t =>
      SSInvI K C P tbl base T B hb w' bAt A s₀ g (z₀ + gPart B (sTs K.w K.J w') i 0) (TCombCfg.hctr 0 i) t := by
  have hJ2 := h.cfg.J2
  refine countLoop_ok (Inv := fun j t => SSInvI K C P tbl base T B hb w' bAt A s₀ g
    (z₀ + gPart B (sTs K.w K.J w') i j) (TCombCfg.hctr j i) t) (fun j t h1 h2 L => ?_) (fun t L => L)
    (by omega_using [hJ2]) I
  obtain e : TCombCfg.hctr (j - 1 + 1) i = TCombCfg.hctr j i := by rw [Nat.sub_add_cancel h1]
  obtain eP : z₀ + gPart B (sTs K.w K.J w') i j + hDig B K.w 2 (j - 1) i = z₀ + gPart B (sTs K.w K.J w') i (j - 1) := by
    rw [gPart_stepS h1 h2]; omega_using []
  refine WP.mono (stepSSI_ok h hC (s₀ := s₀) (c := j - 1) (by rw [e]; exact L) (safe j h1 h2) hi
    (by omega_using [h1, h2]) hd hdw) fun t' ⟨I', z'⟩ => ⟨by rw [eP] at I'; exact I', z'⟩

/-- Round `i`'s top comb (`r11 = J + 2²² i`): its signed entry loaded into `A`
in round `1`, else added to `[z]P`, exact where `g` makes it so. -/
theorem topSSI_ok (h : STopI K C P tbl hb w' bAt A) (hC : Law C) {g : Prop} {s₀ s : State}
    {base T : Addr} {B i : Nat} {z : Int}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 4096⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) (hi : i < 2)
    (ab : ABaseI K C (tbl.take K.J) base T B hb 2 bAt A s₀ (TCombCfg.hctr K.J i) s)
    (top : TInI K C tbl base T B hb w' bAt s)
    (hacc : i = 0 → PLt K C base s.mem A ∧ ZLtI K C base s.mem ∧ (g → AccAtI K C base s A (zmul z P)))
    (safe : i = 0 → g → zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (gDig B (K.J * K.w) w' i) P) :
    WP isa (K.topSSI hb w' A) s fun t =>
      SSInvI K C P tbl base T B hb w' bAt A s₀ g ((if i = 1 then 0 else z) + gPart B (sTs K.w K.J w') i K.J)
        (TCombCfg.hctr K.J i) t := by
  apply WP.of_syms
  unfold TCombCfg.topSSI
  rw [h.topOff]
  obtain hh := h.cfg
  obtain hA := h.acc
  have hJ8 := hh.J8
  have hl : tbl.length = K.J + 1 := by rw [h.rows.len, sSpec_length]
  obtain hP := h.rows.onP
  obtain hww := h.ww
  obtain hw2 := h.top.w2
  obtain hkM : 2 ^ (w' - 1) * 2 ^ (K.w - w') = 2 ^ (K.w - 1) := by
    rw [← Nat.pow_add]; congr 1; change 2 ≤ w' at hw2; omega_using [hww, hw2]
  obtain hfr : ∀ j < K.J, (tbl.getD j []).length = 2 ^ (w' - 1) * 2 ^ (K.w - w') := fun j hj => by
    rw [hkM]
    have := h.rows.lenR j (by rw [sSpec_length]; omega_using [hj])
    rwa [sSpec_lo hj] at this
  obtain htop : (tbl.getD K.J []).length = 2 ^ (w' - 1) := by
    have := h.rows.lenR K.J (by rw [sSpec_length]; omega_using [])
    rwa [sSpec_top] at this
  obtain hw : tableWords (K.topK w') C (topTbl (2 ^ (w' - 1)) (2 ^ (K.w - w')) K.J tbl) = tableWords K C tbl :=
    topTbl_words _ _ _ _ _ _ tbl hl hfr
  refine WP.seq (WP.mono_syms (hentryTF_ok (K.topK w') h.top hC (F := topTbl (2 ^ (w' - 1)) (2 ^ (K.w - w')) K.J tbl)
    (J' := K.J * 2 ^ (K.w - w') + 1) (j := K.J * 2 ^ (K.w - w')) (c := K.J) top hi (show K.J < K.J + 1 by omega_using [])
    ab.r11 (by exact hJ8) hdw (by rw [hw]; exact top.table) (topTbl_length _ _ _ _ hl)
    (topTbl_rows _ _ _ _ hl hfr htop) (by omega_using []) h.off (by rw [hw]; exact hdw)
    (top_entryJ h.rows hww (2 ^ (K.w - w')) B i)) fun v ⟨kv, ov, rv, lv, pv, zv⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J i) := by rw [kv.gpr .r11 (by decide), ab.r11]
  obtain ezv : wordsVal v.mem base K.L.R.z K.L.M.n = wordsVal s.mem base K.L.R.z K.L.M.n :=
    rv _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  obtain abv := ab.next hh hA hd (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob,
    VG.Proof.Mont.Arm.clob])) (unch_lwA_of ov) gv syv
  obtain Tv := top.keep h hdw kv (by decide) (unch_lwA_of ov) syv
  obtain epv : PV K v.mem base A = PV K s.mem base A := pvA_keep h ab.inp.scr ov
  obtain qv : QAt K C base v (zmul (gDig B (K.J * K.w) w' i) P) := ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain hs10 := hh.st10
  obtain hv32 : TCombCfg.hctr K.J i < 2 ^ 32 := by unfold TCombCfg.hctr; omega_using [hJ8, hi]
  obtain ht32 : TCombCfg.hctr K.J 1 < 2 ^ 32 := by unfold TCombCfg.hctr; omega_using [hJ8]
  refine WP.seq (WP.mono_syms (topFirst_ok K hh.encJ hv32 ht32 gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain mw : w.mem = v.mem := kw.mem
  obtain abw := abv.next hh hA hd (kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
    (by rw [mw]; exact Unch.refl _ _ _) (by rw [kw.keep.gpr .r11 (by decide), gv]) syw
  obtain Tw := Tv.keep h hdw kw.keep (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (gDig B (K.J * K.w) w' i) P) := QAt.congr (s := v) (ewv _) qv
  rw [gPart_topS]
  by_cases hf : i = 1
  · subst hf
    apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true rfl])
    · intro _
      refine WP.mono_syms (accLoadI_ok hh hA abw.inp.scr qw) fun a ⟨ka, ua, _, la, za, ja⟩ sya _ =>
        ⟨abw.next hh hA hd (ka.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])) ua
          (by rw [ka.gpr .r11 (by decide)]; exact abw.r11) sya,
          Tw.keep h hdw ka (by decide) ua sya, la, za, fun _ => ?_⟩
      simp only [↓reduceIte, Int.zero_add]
      exact ja
    · intro e; cases e
  · obtain hi0 : i = 0 := by omega_using [hi, hf]
    apply WP.ite false (by
      change some w.z = some false
      rw [zw, decide_eq_false (by unfold TCombCfg.hctr; omega_using [hf, hJ8, hi])])
    · intro e; cases e
    · intro _
      obtain ⟨lp, lz, ja⟩ := hacc hi0
      obtain epw : PV K w.mem base A = PV K s.mem base A := (ewv _).trans epv
      obtain ezw : wordsVal w.mem base K.L.R.z K.L.M.n = wordsVal s.mem base K.L.R.z K.L.M.n := by rw [mw, ezv]
      refine WP.mono_syms (accAddI_ok hh hA h.zok hC abw.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
        (lp.congr epw) (lz.congr ezw) (fun hg => (ja hg).congr epw ezw) qw (safe hi0))
        fun a ⟨ka, ua, _, la, za, jaa⟩ sya _ =>
        ⟨abw.next hh hA hd (ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob,
            VG.Proof.Mont.Arm.clob])) ua (by rw [ka.gpr .r11 (by decide)]; exact abw.r11) sya,
          Tw.keep h hdw ka (by decide) ua sya, la, za, fun hg => ?_⟩
      rw [ite_eq_right hf, ← hC.add_zmul hP]
      exact jaa hg

/-! ## The rounds -/

/-- Before round `k - 1`: the inputs, at comb `J`, and for round `0`, `A` at
`[2 r₁]P` for round `1`'s digits `r₁`; after round `0`, `A` at all of them. -/
def SSRI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb w' bAt : Nat) (A : Pt) (s₀ : State) (g : Prop) (k : Nat) (s : State) : Prop :=
  if k = 0 then SSInvI K C P tbl base T B hb w' bAt A s₀ g
    (2 * gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 0 0) (TCombCfg.hctr 0 0) s
  else ABaseI K C (tbl.take K.J) base T B hb 2 bAt A s₀ (TCombCfg.hctr K.J (k - 1)) s ∧
    TInI K C tbl base T B hb w' bAt s ∧
    (k = 1 → PLt K C base s.mem A ∧ ZLtI K C base s.mem ∧
      (g → AccAtI K C base s A (zmul (2 * gPart B (sTs K.w K.J w') 1 0) P)))

/-- Round `k - 1`, and the doubling and counter for the next. -/
theorem roundSSI_ok (h : STopI K C P tbl hb w' bAt A) (hC : Law C) {f : CombForm} (hf : f = .m3 → AM3 C)
    {g : Prop} {s₀ : State} {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 4096⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (h1 : 1 ≤ k) (h2 : k ≤ 2)
    (safeT : k = 1 → g → zmul (2 * gPart B (sTs K.w K.J w') 1 0) P ≠ .infinity ∧
      zmul (2 * gPart B (sTs K.w K.J w') 1 0) P ≠ zmul (gDig B (K.J * K.w) w' 0) P)
    (safe : ∀ j, 1 ≤ j → j ≤ K.J → g →
      zmul ((if k - 1 = 1 then 0 else 2 * gPart B (sTs K.w K.J w') 1 0) + gPart B (sTs K.w K.J w') (k - 1) j) P ≠
        .infinity ∧
      zmul ((if k - 1 = 1 then 0 else 2 * gPart B (sTs K.w K.J w') 1 0) + gPart B (sTs K.w K.J w') (k - 1) j) P ≠
        zmul (hDig B K.w 2 (j - 1) (k - 1)) P)
    {s : State} (I : SSRI K C P tbl base T B hb w' bAt A s₀ g k s) :
    WP isa (K.roundSSI hb w' f A) s fun t =>
      SSRI K C P tbl base T B hb w' bAt A s₀ g (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  unfold TCombCfg.roundSSI
  obtain hh := h.cfg
  obtain hA := h.acc
  have hs10 := hh.st10
  have hJ8 := hh.J8
  have hJ2 := hh.J2
  obtain hP := h.rows.onP
  rw [SSRI, ite_eq_right (by omega_using [h1])] at I
  obtain ⟨ab, top, hacc⟩ := I
  refine WP.seq (WP.mono_syms (topSSI_ok h hC (z := 2 * gPart B (sTs K.w K.J w') 1 0) (i := k - 1) hd hdw
    (by omega_using [h1, h2]) ab top (fun e => hacc (by omega_using [e, h1]))
    (fun e => by rw [e]; exact safeT (by omega_using [e, h1]))) fun s₁ I₁ sy₁ => ?_)
  refine WP.seq (WP.mono_syms (loopSSI_ok h hC hd hdw (i := k - 1) (by omega_using [h1, h2]) safe I₁)
    fun s₂ I₂ sy₂ => ?_)
  have tc : WP isa (.block [testCounter]) s₂ fun s₃ =>
      Fupd s₂ s₃ ∧ s₃.z = decide (TCombCfg.hctr 0 (k - 1) = 0) :=
    wp_testCounter (by unfold TCombCfg.hctr; omega_using [h2]) I₂.ab.r11 fun s₃ f₃ z₃ => WP.block_nil ⟨f₃, z₃⟩
  refine WP.seq (WP.mono_syms tc fun s₃ ⟨f₃, z₃⟩ sy₃ => ?_)
  obtain I₃ : SSInvI K C P tbl base T B hb w' bAt A s₀ g
      ((if k - 1 = 1 then 0 else 2 * gPart B (sTs K.w K.J w') 1 0) + gPart B (sTs K.w K.J w') (k - 1) 0)
      (TCombCfg.hctr 0 (k - 1)) s₃ :=
    ⟨I₂.ab.next hh hA hd (f₃.rest _) (by rw [f₃.mem]; exact Unch.refl _ _ _)
      (by rw [f₃.gpr]; exact I₂.ab.r11) sy₃,
      I₂.top.keep h hdw (f₃.rest []) (by decide) (by rw [f₃.mem]; exact Unch.refl _ _ _) sy₃,
      I₂.lp.congr (p' := A) (by rw [f₃.mem]), I₂.lz.congr (by rw [f₃.mem]),
      fun hg => (I₂.acc hg).congr (by rw [f₃.mem]) (by rw [f₃.mem])⟩
  by_cases hk : k - 1 = 0
  · apply WP.ite true (by
      change some s₃.z = some true
      rw [z₃, decide_eq_true (by unfold TCombCfg.hctr; omega_using [hk])])
    · intro _
      refine WP.block_nil fun _ => ⟨?_, by rw [z₃, decide_eq_true hk, decide_eq_true (by
        unfold TCombCfg.hctr; omega_using [hk])]⟩
      rw [SSRI, ite_eq_left hk]
      rw [hk, show TCombCfg.hctr 0 0 = 0 from rfl, ite_eq_right (by decide)] at I₃
      exact I₃
    · intro e; cases e
  · obtain hk1 : k - 1 = 1 := by omega_using [hk, h2]
    apply WP.ite false (by
      change some s₃.z = some false
      rw [z₃, decide_eq_false (by unfold TCombCfg.hctr; omega_using [hk])])
    · intro e; cases e
    · intro _
      rw [ite_eq_left hk1, Int.zero_add, hk1] at I₃
      refine WP.seq (WP.mono_syms (accDblI_ok hh hA h.zok hC hf I₃.ab.inp (hC.onCurve_zmul hP _) I₃.lp I₃.lz I₃.acc)
        fun s₄ ⟨k₄, u₄, _, l₄, z₄, j₄⟩ sy₄ => ?_)
      obtain ab₄ := I₃.ab.next hh hA hd (k₄.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob,
        VG.Proof.Mont.Arm.clob])) u₄ (by rw [k₄.gpr .r11 (by decide)]; exact I₃.ab.r11) sy₄
      obtain T₄ := I₃.top.keep h hdw k₄ (by decide) u₄ sy₄
      refine WP.mono_syms (nextRound_ok K (i := 1) (by decide) (by decide) hJ8
        (by omega_using [hJ2]) hh.encJ ab₄.r11) fun t ⟨gt, zt, kt⟩ syt _ => ⟨?_, ?_⟩
      · rw [SSRI, ite_eq_right hk, hk1]
        refine ⟨ab₄.next hh hA hd (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
          (by rw [kt.mem]; exact Unch.refl _ _ _) gt syt,
          T₄.keep h hdw kt.keep (by decide) (by rw [kt.mem]; exact Unch.refl _ _ _) syt,
          fun _ => ⟨?_, z₄.congr (by rw [kt.mem]), fun hg => ?_⟩⟩
        · exact l₄.congr (p' := A) (by rw [kt.mem])
        · rw [Int.two_mul, ← hC.add_zmul hP]
          exact (j₄ hg).congr (by rw [kt.mem]) (by rw [kt.mem])
      · rw [zt, decide_eq_false hk]

end

/-! ## The comb -/

/-- The additions of the comb of the widths `sTs w J w'` on `B` are exact:
round `1`'s from comb `1` up, and round `0`'s after the doubling, but the
last's second condition, which `SGoodS` is. -/
def SafeSS (C : Curve) (B w J w' : Nat) : Prop :=
  (∀ j, 1 ≤ j → j < J + 1 → ¬ (C.n : Int) ∣ gPart B (sTs w J w') 1 j ∧
    ¬ (C.n : Int) ∣ (gPart B (sTs w J w') 1 j -
      gDig B (gStart (sTs w J w') (j - 1)) ((sTs w J w').getD (j - 1) 0) 1)) ∧
  (∀ j, 1 ≤ j → j ≤ J + 1 → ¬ (C.n : Int) ∣ (2 * gPart B (sTs w J w') 1 0 + gPart B (sTs w J w') 0 j) ∧
    (2 ≤ j → ¬ (C.n : Int) ∣ (2 * gPart B (sTs w J w') 1 0 + gPart B (sTs w J w') 0 j -
      gDig B (gStart (sTs w J w') (j - 1)) ((sTs w J w').getD (j - 1) 0) 0)))

/-- A comb whose top comb is as wide as the rest is `Hamburg.lean`'s comb of `J + 1` combs. -/
theorem gDig_sTs_same {B w J c : Nat} (hc : c ≤ J) (i : Nat) :
    gDig B (gStart (sTs w J w) c) ((sTs w J w).getD c 0) i = hDig B w 2 c i := by
  obtain hg : (sTs w J w).getD c 0 = w := by
    rcases Nat.lt_or_eq_of_le hc with h | h
    · exact sTs_lo h
    · rw [h]; exact sTs_top w J w
  rw [sTs_start hc, hg]
  rfl

theorem gPart_sTs_same (B w J i : Nat) {j : Nat} (hj : j ≤ J + 1) :
    gPart B (sTs w J w) i j = hPartT B w 2 (J + 1) i j := by
  unfold gPart hPartT
  rw [sTs_length]
  exact isum_congr fun x hx => gDig_sTs_same (by omega_using [hj, hx]) i

/-- The additions of `Hamburg.lean`'s two-round comb of `J + 1` combs that
`hcomb6Safe`'s statement names are exact: then so are `SafeSS`'s. -/
theorem SafeSS.of_hamb {C : Curve} {B w J : Nat}
    (H : ∀ i < 2, ∀ j, 1 ≤ j → j ≤ J + 1 → (j < J + 1 ∨ i + 1 < 2) →
      ¬ (C.n : Int) ∣ (2 * hHi B w 2 (J + 1) (i + 1) + hPartT B w 2 (J + 1) i j) ∧
      ¬ (C.n : Int) ∣ (2 * hHi B w 2 (J + 1) (i + 1) + hPartT B w 2 (J + 1) i j - hDig B w 2 (j - 1) i)) :
    SafeSS C B w J w := by
  obtain h2 : hHi B w 2 (J + 1) 2 = 0 := rfl
  obtain h1 : hHi B w 2 (J + 1) 1 = hPartT B w 2 (J + 1) 1 0 := by
    rw [hPartT_zero]; simp [hHi, isum]
  refine ⟨fun j j1 j2 => ?_, fun j j1 j2 => ?_⟩
  · obtain ⟨a, b⟩ := H 1 (by decide) j j1 (by omega_using [j2]) (.inl j2)
    rw [h2, Int.mul_zero, Int.zero_add] at a b
    rw [gPart_sTs_same B w J 1 (by omega_using [j2]), gDig_sTs_same (by omega_using [j2])]
    exact ⟨a, b⟩
  · obtain ⟨a, b⟩ := H 0 (by decide) j j1 j2 (.inr (by decide))
    rw [h1] at a b
    rw [gPart_sTs_same B w J 1 (by omega_using []), gPart_sTs_same B w J 0 j2,
      gDig_sTs_same (by omega_using [j1, j2])]
    exact ⟨a, fun _ => b⟩

/-- With `2^N < 2 n`, every `B` is safe (`HambShort.lean`). -/
theorem SafeSS.of_lt {C : Curve} {w J w' : Nat} (hw : 1 ≤ w) (hw' : 1 ≤ w') (hodd : C.n % 2 = 1)
    (hN : 2 ^ (2 * (w * J + w')) < 2 * C.n) (B : Nat) : SafeSS C B w J w' := by
  obtain hts := sTs_teeth (J := J) hw hw'
  obtain hsum : 2 ^ ((sTs w J w').sum + (sTs w J w').sum) < 2 * C.n := by
    rw [sTs_sum, show w * J + w' + (w * J + w') = 2 * (w * J + w') by omega_using []]; exact hN
  obtain hlen : (sTs w J w').length = J + 1 := sTs_length _ _ _
  exact ⟨fun j j1 j2 => gamb_r1 (B := B) hts (Nat.le_refl _) hsum j1 (by omega_using [hlen, j2]),
    fun j j1 j2 => gamb_r0 (B := B) hts hts (by omega_using [hlen]) (.inl rfl) hsum hodd j1
      (by omega_using [hlen, j2])⟩

/-- The signed comb of two rounds with one accumulator and a narrower top
comb, inlined: `R`'s words reduced, and `R` `jtoh` of a Jacobian triple of
`[z]P`, for all its digits `z`, for the scalars `SGoodS` holds of, from the
`N = 2 (w J + w')` bits of `B` at `hb`, with only the registers of `powClob`,
`bAt`, the ladder's writes and `A` changed. -/
theorem combSSI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb w' bAt : Nat}
    {A : Pt} (hT : STopI K C P tbl hb w' bAt A) (hC : Law C) (hS : HSafe2A C)
    (hfm : CombForm.ofA C.p C.a = .m3 → AM3 C)
    {s : State} {base T : Addr} {B : Nat} (hsafe : SafeSS C B K.w K.J w')
    (hs : Scr s base 4096) (hf : Far s base 8192) (hM : ModOkW K.L.M 4096 C.p s.mem base)
    (ht : TableMem s T (tableWords K C tbl)) (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < 2 * (K.w * K.J + w'), s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combSSI hb w' (CombForm.ofA C.p C.a) bAt bm A) s fun t =>
      Rest powClob s t ∧ Unch base ((bAt, 8 * K.L.M.n) :: lwA K A) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      (SGoodS C B K.w K.J w' → OAt K C base t K.L.R
        (zmul (2 * gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 0 0) P)) := by
  apply WP.of_syms
  unfold TCombCfg.combSSI
  obtain h := hT.cfg
  obtain hA := hT.acc
  have htl : tbl.length = K.J + 1 := by rw [hT.rows.len, sSpec_length]
  obtain htw := tableWords_take K C (tbl := tbl) htl
  obtain ht' : TableMem s T (tableWords K C (tbl.take K.J)) := by rw [htw] at ht; exact TableMem.append_left ht
  obtain hd' : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 4096⟩ :=
    hd.sub_left (Region.sub_prefix (by rw [htw, List.length_append]; omega_using []))
  have hown := h.layout.wk.le
  have nowrap := hs.nowrap
  have hlo := h.bitsLow
  have hend := h.bitsEnd
  obtain hbL := h.bLe
  obtain ⟨lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, z, a, -⟩ := lo
  have hJ2 := h.J2
  obtain hP := hT.rows.onP
  obtain h2 := hT.rows.dbl
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  -- For `a = -3`, `b` to `bAt`; `r11 = J + 2²²`.
  obtain setup : WP isa (.block (K.formSetupI (CombForm.ofA C.p C.a) bAt bm ++
      [.mov .r11 (.imm (BitVec.ofNat 32 4194304)), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))])) s fun u' =>
      Rest [.r4, .r11] s u' ∧ Outside base bAt (8 * K.L.M.n) s.mem u'.mem ∧
      (CombForm.ofA C.p C.a = .m3 → wordsVal u'.mem base bAt K.L.M.n = bm) ∧
      (CombForm.ofA C.p C.a ≠ .m3 → u'.mem = s.mem) ∧
      u'.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr K.J 1) :=
    VG.Proof.X25519.Arm.WP.append (formSetupI_ok K hs _ (by omega_using [hbL, hown]) bmlt)
      fun u ⟨ku, ob, bv, bm'⟩ =>
    wp_mov (op2_imm (by decide)) fun u₁ uu₁ => wp_dp (op2_imm h.encJ) fun u' uu => WP.block_nil
      ⟨(ku.mono (by simp)).trans ((uu₁.rest (by simp)).trans (uu.rest (by simp))),
        by rw [uu.mem, uu₁.mem]; exact ob,
        fun e => by rw [uu.mem, uu₁.mem]; exact bv e,
        fun e => by rw [uu.mem, uu₁.mem]; exact bm' e,
        by rw [uu.gpr, dpVal, uu₁.gpr, ← BitVec.ofNat_add, TCombCfg.hctr, Nat.add_comm, Nat.mul_one]⟩
  refine WP.seq (WP.mono_syms setup fun u' ⟨ku', ob, bv, bm', gu'⟩ syu' => ?_)
  obtain ou' : Unch base [(bAt, 8 * K.L.M.n)] s.mem u'.mem := ob.unch
  obtain apB : ∀ x, (bAt + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ bAt) →
      ∀ w ∈ [(bAt, 8 * K.L.M.n)], x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
    intro x hx w hw'
    rw [List.mem_singleton] at hw'
    subst hw'
    exact hx.symm
  obtain frame : Frame [⟨base, 4096⟩] s.mem u'.mem := outside_frame
    (ou'.outside (o := 0) (n := 4096) (fun w hw' => by
      rw [List.mem_singleton] at hw'; subst hw'; dsimp only; omega_using [hbL, hown])) (Nat.le_refl _)
  obtain mod' : ModOkW K.L.M 4096 C.p u'.mem base :=
    ⟨hM.n0, hM.mo, hM.tmp, hM.sep, by
      rw [ou'.wordsVal (apB _ h.bMo) (by have := hM.mo; omega_using [this, nowrap])]; exact hM.val,
      hM.inv, hM.red⟩
  obtain zero' : wordsVal u'.mem base K.zero K.L.M.n = 0 := by
    rw [ou'.wordsVal (apB _ h.bZero) (by omega_using [z, hown]), zero]
  obtain ua : wordsVal u'.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p := by
    rw [ou'.wordsVal (apB _ (h.bSlots _ (ladR_slots K.L _ (by simp [ladR, ladRo])))) (by omega_using [a, hown]),
      coeffA]
  obtain ub : wordsVal u'.mem base (K.formSI (CombForm.ofA C.p C.a) bAt).b3 K.L.M.n =
      (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p := by
    by_cases hf3 : CombForm.ofA C.p C.a = .m3
    · rw [hf3]
      show wordsVal u'.mem base bAt K.L.M.n = C.b * 2 ^ (64 * K.L.M.n) % C.p
      rw [bv hf3, hbm]
    · obtain ⟨e1, e2⟩ := formSI_b3_ne K hf3 bAt C.b
      rw [e1, e2, bm' hf3, coeffB]
  obtain bitsU : ∀ q < 2 * (K.w * K.J + w'), u'.mem (off base (hb + q)) = if B.testBit q then 1 else 0 :=
    fun q hq => by
      rw [ou'.byte (fun w hw' => by
          rw [List.mem_singleton] at hw'; subst hw'; dsimp only
          exact .inr (by omega_using [hbL, hown, hlo])) (by
          obtain hbt := hT.top.bitsEnd
          obtain hww := hT.ww
          change hb + 2 * K.J * (K.w - w') + w' * 2 * (K.J + 1) ≤ 8192 at hbt
          have hA' : K.J * (K.w - w') + K.J * w' = K.J * K.w := by rw [← Nat.mul_add, Nat.sub_add_cancel hww]
          have hB : w' * 2 * (K.J + 1) = 2 * (K.J * w') + 2 * w' := by rw [Nat.mul_add, Nat.mul_one,
            Nat.mul_comm w' 2, Nat.mul_assoc, Nat.mul_comm w' K.J]
          rw [Nat.mul_assoc, hB] at hbt
          rw [Nat.mul_comm K.w K.J] at hq
          omega_using [hbt, hq, hA']), bits q hq]
  obtain tu : TInI K C tbl base T B hb w' bAt u' := by
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku', mod',
      ht.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
      by rw [syu']; exact sym, zero', fun q hq => ?_, ua, ub⟩
    obtain hww := hT.ww
    change q < w' * 2 * (K.J + 1) at hq
    obtain e1 : 2 * (K.J * (K.w - w')) + q < 2 * (K.w * K.J + w') := by
      have hA' : K.J * (K.w - w') + K.J * w' = K.J * K.w := by rw [← Nat.mul_add, Nat.sub_add_cancel hww]
      have hB : w' * 2 * (K.J + 1) = 2 * (K.J * w') + 2 * w' := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm w' 2,
        Nat.mul_assoc, Nat.mul_comm w' K.J]
      rw [Nat.mul_comm K.w K.J]; omega_using [hq, hA', hB]
    rw [show hb + 2 * K.J * (K.w - w') + q = hb + (2 * (K.J * (K.w - w')) + q) by rw [Nat.mul_assoc]; omega_using [],
      bitsU _ e1, Nat.testBit_shiftRight]
  obtain iu : HCurveInputsI K C (tbl.take K.J) base T B hb 2 bAt u' := by
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku', mod',
      ht'.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd'),
      by rw [syu']; exact sym, zero', fun q hq => bitsU q ?_, ua, ub⟩
    change q < K.w * 2 * K.J at hq; rw [Nat.mul_comm K.w 2, Nat.mul_assoc] at hq
    omega_using [hq]
  -- The additions' safety, from `HambShort.lean`.
  obtain hts := sTs_teeth (w := K.w) (J := K.J) (w' := w') hw1 (by have := hT.top.w2; change 2 ≤ w' at this; omega_using [this])
  obtain hlen : (sTs K.w K.J w').length = K.J + 1 := sTs_length _ _ _
  obtain safeT : 1 = 1 → SGoodS C B K.w K.J w' →
      zmul (2 * gPart B (sTs K.w K.J w') 1 0) P ≠ .infinity ∧
      zmul (2 * gPart B (sTs K.w K.J w') 1 0) P ≠ zmul (gDig B (K.J * K.w) w' 0) P := fun _ _ => by
    obtain ⟨r0, r0d⟩ := hsafe.2 (K.J + 1) (by omega_using []) (Nat.le_refl _)
    rw [show K.J + 1 = (sTs K.w K.J w').length from hlen.symm, gPart_top, Int.add_zero] at r0 r0d
    refine ⟨zmul_ne_inf_ofA hC hP h2 hS r0, zmul_ne_ofA hC hP h2 hS ?_⟩
    obtain d := r0d (by omega_using [hlen, hJ2])
    rwa [hlen, Nat.add_sub_cancel, sTs_start (Nat.le_refl _), sTs_top] at d
  obtain safe : ∀ k, 1 ≤ k → k ≤ 2 → ∀ j, 1 ≤ j → j ≤ K.J → SGoodS C B K.w K.J w' →
      zmul ((if k - 1 = 1 then 0 else 2 * gPart B (sTs K.w K.J w') 1 0) + gPart B (sTs K.w K.J w') (k - 1) j) P ≠
        .infinity ∧
      zmul ((if k - 1 = 1 then 0 else 2 * gPart B (sTs K.w K.J w') 1 0) + gPart B (sTs K.w K.J w') (k - 1) j) P ≠
        zmul (hDig B K.w 2 (j - 1) (k - 1)) P := by
    intro k k1 k2 j j1 j2 hg
    obtain eS : gDig B (gStart (sTs K.w K.J w') (j - 1)) ((sTs K.w K.J w').getD (j - 1) 0) (k - 1) =
        hDig B K.w 2 (j - 1) (k - 1) := by
      rw [sTs_start (by omega_using [j2]), sTs_lo (by omega_using [j1, j2]), hDig_g]
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega_using [k1, k2]
    · rw [ite_eq_right (by decide)]
      obtain ⟨r0, r0d⟩ := hsafe.2 j j1 (by omega_using [j2])
      refine ⟨zmul_ne_inf_ofA hC hP h2 hS r0, zmul_ne_ofA hC hP h2 hS ?_⟩
      rw [← eS]
      by_cases hj : 2 ≤ j
      · exact r0d hj
      · obtain rfl : j = 1 := by omega_using [hj, j1]
        rw [Nat.sub_self, gStart_zero, gamb_last (B := B) (ts0 := sTs K.w K.J w') (ts1 := sTs K.w K.J w')
          (by omega_using [hlen])]
        obtain e0 : (sTs K.w K.J w').getD 0 0 = K.w := sTs_lo (by omega_using [hJ2])
        rw [e0]
        exact hg
    · rw [ite_eq_left rfl, Int.zero_add]
      obtain ⟨r1, r1d⟩ := hsafe.1 j j1 (by omega_using [j2])
      rw [← eS]
      exact ⟨zmul_ne_inf_ofA hC hP h2 hS r1, zmul_ne_ofA hC hP h2 hS r1d⟩
  obtain I₀ : SSRI K C P tbl base T B hb w' bAt A u' (SGoodS C B K.w K.J w') 2 u' := by
    rw [SSRI, ite_eq_right (by decide)]
    exact ⟨⟨iu, gu', Rest.refl _ _, Unch.refl _ _ _⟩, tu, fun e => absurd e (by decide)⟩
  refine WP.seq (WP.mono_syms (countLoop_ok (Inv := SSRI K C P tbl base T B hb w' bAt A u' (SGoodS C B K.w K.J w'))
    (fun k t h1 h2 I => roundSSI_ok hT hC hfm hd' hd h1 h2 (fun e hg => by rw [e] at h1; exact safeT rfl hg)
      (safe k h1 h2) I) (fun t I => I) (by decide) I₀)
    fun v I sv => ?_)
  rw [SSRI, ite_eq_left rfl] at I
  refine WP.seq (WP.mono_syms (accTohI_ok h hA hT.zok hC I.ab.inp I.lp I.lz I.acc) fun w ⟨kw, uw, lw, jw⟩ sw => ?_)
  obtain iw := keepA h hA I.ab.inp hd' kw (by decide) uw sw
  obtain ⟨rxy, rxz, ryz⟩ := h.layout.lad.rne
  refine WP.mono (copyI_ok h hA iw.scr (o := K.L.R) (a := A) slA_R slA_A ⟨rxy, rxz, ryz⟩
    (fun x hx y hy e => A_ne_lad h hA hy (R_lad hx) e.symm)) fun t ⟨kt, ot, ct, _⟩ _ =>
    ⟨(ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans (I.ab.keep.trans
      ((kw.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
      (kt.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])))),
      (ou'.trans (unch_lwA I.ab.unch (unch_lwA uw ((Outs.unch ot).mono fun w hw =>
        List.mem_append_left _ (List.mem_append_left _ (mem_ladW_R w hw)))))).cover fun w hw' =>
        ⟨w, by simpa only [List.singleton_append] using hw', Nat.le_refl _, Nat.le_refl _⟩,
      lw.congr (p' := A) ct, fun hg => OAt.congr (p' := A) ct (jw hg)⟩

end VG.Proof.Weierstrass.Arm.TCombSSI
