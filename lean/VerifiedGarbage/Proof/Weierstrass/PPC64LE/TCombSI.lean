module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombR
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombT
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombAI
public import VerifiedGarbage.Proof.Weierstrass.XyzzIP
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombJ

/-!
# The comb of any number of rounds with a top comb, inlined, on PPC64LE

`combTI` (`Impl/Weierstrass/PPC64LE/TCombT.lean`): `TCombT.lean`'s `combTL_ok`
for coordinates of more than 6 words, on the ladder's layout (`LayoutI`):
the accumulator `(X, Y, ZZ)` in three slots `A` apart from the ladder's
(`AccOk`), its `ZZZ` in `R`'s `z`, which only the end writes otherwise, and
its additions, doubling and change of coordinates inlined (`fprogI_ok`, by
the run lemmas of `Proof/Weierstrass/XyzzIP.lean`), as the parts of the
rounds (`roundOpsI`, `TCombR.lean`).
-/

-- separate module: the inlined comb of the curves of more than 6 words, which only their generator
-- (`Proof/Ecdsa/PPC64LE/MulGT.lean`) uses.

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombSI

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Weierstrass.PPC64LE.TCombA VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.TCombAI VG.Proof.Weierstrass.PPC64LE.TCombC VG.Proof.Weierstrass.PPC64LE.TCombS
  VG.Proof.Weierstrass.PPC64LE.TCombR VG.Proof.Weierstrass.PPC64LE.TCombT
open VG.Proof.Weierstrass.PPC64LE.TCombZ (at30 at30_r30 at30_write at30_final)
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass
open VG.Proof.Weierstrass.PPC64LE.TCombJ (zMask_ok nzMask_eq selPt_ok')

/-! ## The XYZZ accumulator, inlined -/

/-- The XYZZ formulas' slots on the comb's: distinct, as their run lemmas need. -/
structure ZOkSI (K : TCombCfg) (A : Pt) : Prop where
  madd : [K.L.S.t0, K.L.S.t1, K.L.S.t2, K.L.S.t3, K.L.S.t4, A.x, A.y, A.z, K.Q.x, K.Q.y, K.L.R.z].Nodup
  dbl : [K.L.S.t0, K.L.S.t1, K.L.S.t2, K.L.S.t3, K.L.S.t4, K.L.S.t5, K.L.S.a, A.x, A.y, A.z, K.L.R.z].Nodup
  toh : [A.x, A.y, A.z, K.L.R.z].Nodup

theorem zmaddSI_out (S : RcbSlots) (p q : Pt) (z : Nat) :
    ∀ op ∈ maddZIP S p q z, op.out ∈ rcbW S p ∨ op.out = z := by
  intro op hop
  simp only [maddZIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> simp [rcbW, FOp.out]

theorem zdblSI_out (S : RcbSlots) (p : Pt) (z : Nat) :
    ∀ op ∈ dblZAIP S p z, op.out ∈ rcbW S p ∨ op.out = z := by
  intro op hop
  simp only [dblZAIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> simp [rcbW, FOp.out]

theorem ztohSI_out (S : RcbSlots) (p : Pt) (z : Nat) : ∀ op ∈ ztohIP p z, op.out ∈ rcbW S p ∨ op.out = z := by
  intro op hop
  simp only [ztohIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> simp [rcbW, FOp.out]

theorem zmaddSI_slots (S : RcbSlots) (p q : Pt) (z : Nat) :
    ∀ op ∈ maddZIP S p q z, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p ∨ x = q.x ∨ x = q.y ∨ x = z := by
  intro op hop x hx
  simp only [maddZIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

theorem zdblSI_slots (S : RcbSlots) (p : Pt) (z : Nat) :
    ∀ op ∈ dblZAIP S p z, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p ∨ x = S.a ∨ x = z := by
  intro op hop x hx
  simp only [dblZAIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

theorem ztohSI_slots (S : RcbSlots) (p : Pt) (z : Nat) :
    ∀ op ∈ ztohIP p z, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p ∨ x = z := by
  intro op hop x hx
  simp only [ztohIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}
  {base : Addr}

/-- The accumulator `A` in XYZZ coordinates of `X`, its `ZZZ` in `R`'s `z`. -/
def ZAtSI (K : TCombCfg) (C : Curve) (base : Addr) (s : State) (A : Pt) (X : Point C) : Prop :=
  PLt K C base s.mem A ∧ wordsVal s.mem base K.L.R.z K.L.M.n < C.p ∧
  InvZ C (tmv C K.L.M.n base s A.x) (tmv C K.L.M.n base s A.y) (tmv C K.L.M.n base s A.z)
    (tmv C K.L.M.n base s K.L.R.z) X

theorem ZAtSI.congr {s t : State} {X : Point C} (e : PV K t.mem base A = PV K s.mem base A)
    (ez : wordsVal t.mem base K.L.R.z K.L.M.n = wordsVal s.mem base K.L.R.z K.L.M.n) (h : ZAtSI K C base s A X) :
    ZAtSI K C base t A X := by
  refine ⟨h.1.congr e, by rw [ez]; exact h.2.1, ?_⟩
  simp only [PV, Prod.mk.injEq] at e
  obtain ⟨ex, ey, ez'⟩ := e
  show InvZ C (toM _ _ _) (toM _ _ _) (toM _ _ _) (toM _ _ _) X
  rw [ex, ey, ez', ez]
  exact h.2.2

theorem rzSI_slA : SlA K bAt A K.L.R.z := slA_R _ (by simp)

theorem rzSI_ws : K.L.R.z ∈ ladWs K.L := rcbW_R _ (by simp [rcbW])

theorem slA_WZSI (x : Nat) (hx : x ∈ rcbW K.L.S A ∨ x = K.L.R.z) : SlA K bAt A x :=
  hx.elim (slA_W_A x) fun e => e ▸ rzSI_slA

theorem wsZSI (x : Nat) (hx : x ∈ rcbW K.L.S A ∨ x = K.L.R.z) : x ∈ ladWs K.L ∨ x ∈ [A.x, A.y, A.z] :=
  hx.elim (rcbW_A x) fun e => .inl (e ▸ rzSI_ws)

/-- `Q`'s slots are none of the XYZZ formulas' outputs. -/
theorem Q_notZSI (hA : AccOk K bAt hb A) {ops : List FOp}
    (hO : ∀ op ∈ ops, op.out ∈ rcbW K.L.S A ∨ op.out = K.L.R.z)
    {x : Nat} (hx : x ∈ [K.Q.x, K.Q.y, K.Q.z]) : ∀ op ∈ ops, op.out ≠ x := fun op hop e => by
  rcases hO op hop with h | h
  · exact Q_notA hA hx (e ▸ h)
  · exact R_ne_Q hA K.L.R.z (by simp) x hx (h.symm.trans e)

/-- `(A, ZZZ) = (A, ZZZ) + Q` in place, inlined, on any curve, for a sum
neither `O` nor the entry. -/
theorem zmaddSI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hz : ZOkSI K A) (hC : Law C)
    {s : State} {T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X E : Point C}
    (hX : onCurve C X = true) (hE : onCurve C E = true)
    (ja : ZAtSI K C base s A X) (qa : QAt K C base s E) (hX0 : X ≠ .infinity) (hne : X ≠ E) :
    WP isa (fprog K.F (maddZIP K.L.S A K.Q K.L.R.z)) s fun t =>
      Rk fnClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      ZAtSI K C base t A (Spec.Weierstrass.add X E) := by
  obtain lq := qa.1.1
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lq
  have lA : PLt K C base s.mem A := ja.1
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lA
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z, K.Q.x, K.Q.y, K.L.R.z]
    (fun op hop x hx => ?_) (fun x hx => ?_) (by simp [maddZIP, readsOk, FOp.ins, FOp.out])
    (fun op hop => wsZSI _ (zmaddSI_out _ _ _ _ op hop)) (fun x hx => ?_))
    fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
      PV.of_words fun x hx => ft x (slA_Q h x hx) (Q_notZSI hA (zmaddSI_out _ _ _ _) hx), ?_⟩
  · rcases zmaddSI_slots _ _ _ _ op hop x hx with e | e | e | e
    · exact slA_W_A x e
    · exact slA_Q h x (by simp [e])
    · exact slA_Q h x (by simp [e])
    · exact e ▸ rzSI_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e | e
    iterate 3 (· exact slA_A x (by simp [e]))
    · exact slA_Q h x (by simp [e])
    · exact slA_Q h x (by simp [e])
    · exact e ▸ rzSI_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [lA.1, lA.2.1, lA.2.2, lq.1, lq.2.1, ja.2.1]
  · obtain vA : ∀ x ∈ [A.x, A.y, A.z, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (maddZIP K.L.S A K.Q K.L.R.z) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e | e <;> simp [e])))
    obtain lt : PLt K C base t.mem A := fun x hx => (vA x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])).1
    refine ⟨lt, (vA K.L.R.z (by simp)).1, ?_⟩
    show InvZ C (tmv C K.L.M.n base t A.x) (tmv C K.L.M.n base t A.y) (tmv C K.L.M.n base t A.z)
      (tmv C K.L.M.n base t K.L.R.z) _
    rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
    obtain r := maddZIP_run K.L.S A K.Q K.L.R.z (tmv C K.L.M.n base s) hz.madd
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at r
    rw [r.1, r.2.1, r.2.2.1, r.2.2.2]
    obtain eE := entry_affine hC qa.2.2 qa.1.2
    subst eE
    exact InvZ.maddAny hC hX hE ja.2.2 hX0 hne

/-- `(A, ZZZ) = 2 (A, ZZZ)` in place, inlined, on any curve. -/
theorem zdblSI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hz : ZOkSI K A) (hC : Law C)
    {s : State} {T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s)
    {X : Point C} (hX : onCurve C X = true) (ja : ZAtSI K C base s A X) :
    WP isa (fprog K.F (dblZAIP K.L.S A K.L.R.z)) s fun t =>
      Rk fnClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      ZAtSI K C base t A (Spec.Weierstrass.add X X) := by
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain aSl : SlA K bAt A K.L.S.a := slA_lad (ladR_slots K.L _ (by simp [ladR, ladRo]))
  obtain laa : wordsVal s.mem base K.L.S.a K.L.M.n < C.p := by rw [iv.coeffA]; exact Nat.mod_lt _ hp
  have lA : PLt K C base s.mem A := ja.1
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lA
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z, K.L.S.a, K.L.R.z]
    (fun op hop x hx => ?_) (fun x hx => ?_) (by simp [dblZAIP, readsOk, FOp.ins, FOp.out])
    (fun op hop => wsZSI _ (zdblSI_out _ _ _ op hop)) (fun x hx => ?_))
    fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
      PV.of_words fun x hx => ft x (slA_Q h x hx) (Q_notZSI hA (zdblSI_out _ _ _) hx), ?_⟩
  · rcases zdblSI_slots _ _ _ op hop x hx with e | e | e
    · exact slA_W_A x e
    · exact e ▸ aSl
    · exact e ▸ rzSI_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e
    iterate 3 (· exact slA_A x (by simp [e]))
    · exact e ▸ aSl
    · exact e ▸ rzSI_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [lA.1, lA.2.1, lA.2.2, laa, ja.2.1]
  · obtain vA : ∀ x ∈ [A.x, A.y, A.z, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (dblZAIP K.L.S A K.L.R.z) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e | e <;> simp [e])))
    obtain lt : PLt K C base t.mem A := fun x hx => (vA x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])).1
    refine ⟨lt, (vA K.L.R.z (by simp)).1, ?_⟩
    show InvZ C (tmv C K.L.M.n base t A.x) (tmv C K.L.M.n base t A.y) (tmv C K.L.M.n base t A.z)
      (tmv C K.L.M.n base t K.L.R.z) _
    rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
    obtain r := dblZAIP_run K.L.S A K.L.R.z (tmv C K.L.M.n base s) hz.dbl
    obtain ea : tmv C K.L.M.n base s K.L.S.a = Fin.ofNat C.p C.a := by
      show toM _ _ _ = _
      rw [iv.coeffA, toM_mont h.unit]
    rw [ea, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at r
    rw [r.1, r.2.1, r.2.2.1, r.2.2.2]
    exact InvZ.dblAny hC hX ja.2.2

/-- `A` to homogeneous coordinates in place, `(X ZZZ, Y ZZ, ZZ ZZZ)`: a triple
of the sum, or, for `O`, a zero `Z`. -/
theorem ztohSI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hz : ZOkSI K A) (hC : Law C)
    {s : State} {T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s)
    {X : Point C} (ja : ZAtSI K C base s A X) :
    WP isa (fprog K.F (ztohIP A K.L.R.z)) s fun t =>
      Rk fnClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      PLt K C base t.mem A ∧
      (Rep C (tmv C K.L.M.n base t A.x) (tmv C K.L.M.n base t A.y) (tmv C K.L.M.n base t A.z) X ∨
        (X = .infinity ∧ tmv C K.L.M.n base t A.z = 0)) := by
  have lA : PLt K C base s.mem A := ja.1
  simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lA
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z, K.L.R.z]
    (fun op hop x hx => ?_) (fun x hx => ?_) (by simp [ztohIP, readsOk, FOp.ins, FOp.out])
    (fun op hop => wsZSI _ (ztohSI_out K.L.S _ _ op hop)) (fun x hx => ?_))
    fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
      PV.of_words fun x hx => ft x (slA_Q h x hx) (Q_notZSI hA (ztohSI_out K.L.S _ _) hx), ?_⟩
  · rcases ztohSI_slots K.L.S _ _ op hop x hx with e | e
    · exact slA_W_A x e
    · exact e ▸ rzSI_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e
    iterate 3 (· exact slA_A x (by simp [e]))
    · exact e ▸ rzSI_slA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [lA.1, lA.2.1, lA.2.2, ja.2.1]
  · obtain vA : ∀ x ∈ [A.x, A.y, A.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (ztohIP A K.L.R.z) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])))
    refine ⟨fun x hx => (vA x hx).1, ?_⟩
    rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
    obtain r := ztohIP_run A K.L.R.z (tmv C K.L.M.n base s) hz.toh
    rw [Prod.mk.injEq, Prod.mk.injEq] at r
    rw [r.1, r.2.1, r.2.2]
    exact invZ_toh hC ja.2.2

/-- `A = Q`, an affine entry, and `ZZZ = Q`'s `Z` (`1`): `ZZ = ZZZ = 1`. -/
theorem loadSI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) {s : State} (hw : WsReg s base)
    {E : Point C} (qa : QAt K C base s E) :
    WP isa (.block (copyPt K.L.M.n A K.Q ++ copy K.L.M.n K.L.R.z K.Q.z)) s fun t => Kp [.r4] s t ∧
      Unch base (lwA K A) s.mem t.mem ∧ PV K t.mem base K.Q = PV K s.mem base K.Q ∧ ZAtSI K C base t A E := by
  obtain hL := slA_lay h hA
  obtain ⟨hown, -, -⟩ := h.layout.nums
  have nw := hw.nowrap
  obtain ⟨qxa, qya, qza⟩ : K.Q.x % 4 = 0 ∧ K.Q.y % 4 = 0 ∧ K.Q.z % 4 = 0 := by
    have := q_al h; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this
    exact this
  obtain rza : K.L.R.z % 4 = 0 := r_al h _ (by simp)
  obtain hAal := hA.al
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hAal
  obtain rzq : K.L.R.z ≠ K.Q.z := R_ne_Q hA _ (by simp) _ (by simp)
  obtain qzSl : SlA K bAt A K.Q.z := slA_Q h _ (by simp)
  obtain sep := hL.apart _ _ rzSI_slA qzSl rzq
  obtain lrz := hL.le _ (rzSI_slA (K := K) (bAt := bAt) (A := A))
  obtain lqz := hL.le _ qzSl
  rw [WP.block_append_iff]
  refine WP.mono (copyI_ok h hA hw (o := A) (a := K.Q) slA_A (slA_Q h)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hAal.1, hAal.2.1, hAal.2.2, qxa, qya, qza⟩)
    (A_ne3 h hA) (A_ne_Q h hA)) fun u ⟨ku, ou, eu, fu⟩ => ?_
  obtain hwu : WsReg u base := hw.of_rk (ku.rk (rs' := [.r4])) (by decide)
  refine WP.mono (copy_ok K.L.M.n hwu.ws hwu.at3 rza qza (by omega_using [lrz, hown]) (by omega_using [lqz, hown])
    (by rcases sep with e | e
        · exact .inl (by omega_using [e])
        · exact .inr (by omega_using [e]))) fun t ⟨et, kt, ot⟩ => ?_
  obtain eqz : wordsVal u.mem base K.Q.z K.L.M.n = wordsVal s.mem base K.Q.z K.L.M.n :=
    fu _ qzSl (fun hm => A_ne_Q h hA _ hm _ (by simp) rfl)
  obtain keepRz : ∀ x, SlA K bAt A x → x ≠ K.L.R.z →
      wordsVal t.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n := fun x hx hne =>
    ot.wordsVal (by rcases hL.apart _ _ hx rzSI_slA hne with e | e
                    · exact .inl e
                    · exact .inr e) (by have := hL.le x hx; omega_using [this, hown, nw])
  obtain eA : PV K t.mem base A = PV K s.mem base K.Q := by
    refine Eq.trans (PV.of_words fun x hx => keepRz x (slA_A x hx) ?_) eu
    intro e; subst e; exact A_ne_lad h hA hx (R_lad (by simp)) rfl
  obtain eQ : PV K t.mem base K.Q = PV K s.mem base K.Q := PV.of_words fun x hx => by
    rw [keepRz x (slA_Q h x hx) (fun e => R_ne_Q hA _ (by simp) x hx e.symm)]
    exact fu x (slA_Q h x hx) (fun hm => A_ne_Q h hA _ hm _ hx rfl)
  obtain ez : wordsVal t.mem base K.L.R.z K.L.M.n = wordsVal s.mem base K.Q.z K.L.M.n := et.trans eqz
  refine ⟨ku.trans kt, ?_, eQ, ?_⟩
  · refine (show Unch base _ s.mem u.mem from ou).trans (Outs.of_outside ot (List.mem_singleton_self _))
      |>.cover fun w hw' => ?_
    rcases List.mem_append.mp hw' with hw' | hw'
    · refine ⟨w, List.mem_append_right _ ?_, Nat.le_refl _, Nat.le_refl _⟩
      simpa only [wA] using hw'
    · rw [List.mem_singleton] at hw'; subst hw'
      exact ⟨_, List.mem_append_left _ (mem_ladWx rzSI_ws), Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨⟨lq, zq⟩, -, rq⟩ := qa
    simp only [PV, Prod.mk.injEq] at eA
    obtain ⟨ex, ey, ez'⟩ := eA
    simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lq
    refine ⟨?_, by rw [ez]; exact lq.2.2, ?_⟩
    · simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [ex, ey, ez']; exact lq
    · rw [zq] at rq
      have z1 : tmv C K.L.M.n base t A.z = 1 := by show toM _ _ _ = _; rw [ez']; exact zq
      have z2 : tmv C K.L.M.n base t K.L.R.z = 1 := by show toM _ _ _ = _; rw [ez]; exact zq
      have x1 : tmv C K.L.M.n base t A.x = tmv C K.L.M.n base s K.Q.x := by show toM _ _ _ = toM _ _ _; rw [ex]
      have y1 : tmv C K.L.M.n base t A.y = tmv C K.L.M.n base s K.Q.y := by show toM _ _ _ = toM _ _ _; rw [ey]
      rw [z1, z2, x1, y1]
      exact InvZ.of_rep1 rq

end

/-! ## The rounds -/

/-- The accumulator's slots, for the top comb, whose bits are past the full combs'. -/
theorem _root_.VG.Proof.Weierstrass.PPC64LE.TCombAI.AccOk.topSI {K : TCombCfg} {bAt hb hb' : Nat} {A : Pt} (hA : AccOk K bAt hb A) (hle : hb ≤ hb') (w' : Nat) :
    AccOk (K.topK w') bAt hb' A :=
  ⟨fun x hx => Nat.le_trans (hA.bits x hx) hle, hA.le, hA.al, hA.ne, hA.sl, hA.mo, hA.tmp, hA.b, hA.zero, hA.wx,
    hA.mR, hA.mA, hA.dR, hA.dA, hA.sg, hA.s3⟩

/-- The comb's configuration: `HConfigI` of the full combs, `HConfigIR` of the top comb, the top
comb's row, the accumulator's slots and the XYZZ formulas'. -/
structure STopTI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (rowT : List (Nat × Nat))
    (st hb w' bAt : Nat) (A : Pt) : Prop where
  cfg : HConfigI K C P tbl st hb bAt
  top : HConfigIR (K.topK w') C st (hb + K.w * st * K.J) bAt
  acc : AccOk K bAt hb A
  row : TopRows K C P rowT st w'
  zok : ZOkSI K A

/-- The table with its rows cut to the top comb's width (`topF_words`). -/
abbrev topFI (K : TCombCfg) (w' : Nat) (tbl : List (List (Nat × Nat))) (rowT : List (Nat × Nat)) :
    List (List (Nat × Nat)) := topF (2 ^ (w' - 1)) (K.topRowT w') tbl rowT

/-- What every part of a round keeps, with `r30 = r`: the full combs' inputs, the top comb's (the
bits of `B` from `st w J` on, the whole table), and what is not the comb's since `s₀`. -/
def EAtI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (rowT : List (Nat × Nat)) (base T : Addr)
    (B hb w' st bAt : Nat) (A : Pt) (s₀ : State) (r : Nat) (s : State) : Prop :=
  ABaseI K C tbl base T B hb st bAt A (at30 s₀ r) s ∧
  HCurveInputsI (K.topK w') C (topFI K w' tbl rowT) base T (B / 2 ^ (K.J * K.w * st)) (hb + K.w * st * K.J) st bAt s

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {rowT : List (Nat × Nat)}
  {st hb w' bAt : Nat} {A : Pt} {base : Addr}

theorem STopTI.words (h : STopTI K C P tbl rowT st hb w' bAt A) :
    tableWords (K.topK w') C (topFI K w' tbl rowT) = tableWords K C (tbl ++ [rowT]) :=
  topF_words _ _ _ _ (h.row.flat h.cfg.hamb)

theorem EAtI.next (h : STopTI K C P tbl rowT st hb w' bAt A) {T : Addr} {B r : Nat} {s₀ s t : State}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ [rowT])).length⟩ ⟨base, 8192⟩)
    (e : EAtI K C tbl rowT base T B hb w' st bAt A s₀ r s) (k : Rk powClob s t) (U : Unch base (lwA K A) s.mem t.mem)
    (sy : t.syms = s.syms) : EAtI K C tbl rowT base T B hb w' st bAt A s₀ r t :=
  ⟨e.1.next h.cfg h.acc hd k U sy,
    keepAR h.top (h.acc.topSI (Nat.le_add_right ..) w') e.2 (by rw [h.words]; exact hdw) k (by decide) U sy⟩

/-- `A`'s words, kept by what writes only the ladder's. -/
theorem pvSI_keep (hA : AccOk K bAt hb A) {s t : State} (hw : WsReg s base)
    (o : Unch base (ladWx K.L) s.mem t.mem) : PV K t.mem base A = PV K s.mem base A :=
  PV.of_words fun x hx => by
    obtain hle := hA.le x hx
    have own := own_lt K.L.M.n
    have nw := hw.nowrap
    exact o.wordsVal (hA.wx x hx) (by omega_using [hle, own, nw])

/-- `roundsT`'s parts, inlined. -/
theorem roundOpsI (h : STopTI K C P tbl rowT st hb w' bAt A) (hC : Law C) (hb1 : 1 ≤ hb) {T : Addr} {B : Nat}
    {s₀ : State} (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ [rowT])).length⟩ ⟨base, 8192⟩) :
    RoundOps K C P hb w' st B (B / 2 ^ (K.J * K.w * st)) (K.J * K.w * st)
      (fprog K.F (dblZAIP K.L.S A K.L.R.z))
      (.block (copyPt K.L.M.n A K.Q ++ copy K.L.M.n K.L.R.z K.Q.z))
      (fprog K.F (maddZIP K.L.S A K.Q K.L.R.z))
      (EAtI K C tbl rowT base T B hb w' st bAt A s₀)
      (fun z s => ZAtSI K C base s A (zmul z P) ∧ QOk K C base s) (fun d s => QAt K C base s (zmul d P)) := by
  obtain hP := h.cfg.hamb.onP
  refine { r30 := fun e => at30_r30 e.1.keep, wrE := ?_, wr30 := ?_, wrZ := fun _ _ z => ⟨z.1.congr rfl rfl, z.2.congr rfl⟩,
           wrQ := fun _ _ q => q.congr rfl, entry := ?_, top := ?_, dbl := ?_, load := ?_, add := ?_ }
  · intro r s g v hg e
    refine e.next h hd hdw ((Kp.write _ _ (rs := [.r6, .r12, .r31]) hg).rk (rs' := powClob) (by decide)) (Unch.refl _ _ _) rfl
  · intro a s b e
    obtain k : Rk [.r30] s (s.write .r30 (BitVec.ofNat 64 b)) :=
      (Kp.write s (BitVec.ofNat 64 b) (rs := [.r30]) (by decide)).rk (rs' := [.r30])
    exact ⟨⟨keepA h.cfg h.acc e.1.inp hd k (by decide) (Unch.refl _ _ _) rfl, at30_write e.1.keep, e.1.unch⟩,
      keepAR h.top (h.acc.topSI (Nat.le_add_right ..) w') e.2 (by rw [h.words]; exact hdw) k (by decide)
        (Unch.refl _ _ _) rfl⟩
  · intro i c s hi hc e g31
    refine WP.mono_syms (hentryER_ok K h.cfg.toE hC e.1.inp.toE hi hc g31 (at30_r30 e.1.keep) hb1 hd)
      fun t ⟨kt, ot, rt, lt, pt, zt, _⟩ syt => ?_
    refine ⟨e.next h hd hdw (kt.mono (by decide)) (unch_lwA_of ot) syt, kt.g (by decide), ⟨⟨lt, zt⟩, ⟨lt, pt⟩⟩,
      fun z hz => ⟨hz.1.congr (pvSI_keep h.acc e.1.inp.wsr ot) (rt _ (by simp)), ⟨lt, zt⟩⟩⟩
  · intro i s hi e g31 g12
    obtain hfl := h.row.flat h.cfg.hamb
    have hrow := h.row.row15
    refine WP.mono_syms (hentryRI_ok (K.topK w') h.top hC (F := topFI K w' tbl rowT)
      (J' := K.topRowT w' + 1) (j := K.topRowT w') (c := 0) e.2 hi Nat.one_pos g31 (at30_r30 e.1.keep)
      (by omega_using [hb1]) (by rw [h.words]; exact hdw) e.2.table (topF_length ..) (topF_rows hfl h.row.lenT)
      (Nat.lt_succ_self _) (by omega_using [hrow]) (by rw [h.words]; exact hdw) g12
      (h.row.entry hC hP tbl _ _ _ i)) fun t ⟨kt, ot, rt, lt, pt, zt⟩ syt => ?_
    exact ⟨e.next h hd hdw (kt.mono (by decide)) (unch_lwA_of ot) syt, ⟨⟨lt, zt⟩, ⟨lt, pt⟩⟩,
      fun z hz => ⟨hz.1.congr (pvSI_keep h.acc e.1.inp.wsr ot) (rt _ (by simp [TCombCfg.topK])), ⟨lt, zt⟩⟩⟩
  · intro r z s e hz
    refine WP.mono_syms (zdblSI_ok h.cfg h.acc h.zok hC e.1.inp (hC.onCurve_zmul hP _) hz.1)
      fun t ⟨kt, ut, qt, pt⟩ syt => ⟨e.next h hd hdw (kt.mono (by decide)) ut syt, ?_, hz.2.congr qt⟩
    rw [Int.two_mul, ← hC.add_zmul hP]; exact pt
  · intro r d s e hq
    exact WP.mono_syms (loadSI_ok h.cfg h.acc e.1.inp.wsr hq) fun t ⟨kt, ut, qt, pt⟩ syt =>
      ⟨e.next h hd hdw (kt.rk (by decide)) ut syt, pt, hq.1.congr qt⟩
  · intro r z d s e hz hq h0 hne
    refine WP.mono_syms (zmaddSI_ok h.cfg h.acc h.zok hC e.1.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) hz.1 hq h0 hne)
      fun t ⟨kt, ut, qt, pt⟩ syt => ⟨e.next h hd hdw (kt.mono (by decide)) ut syt, kt.g (by decide), ?_, hq.1.congr qt⟩
    rw [← hC.add_zmul hP]; exact pt

/-! ## The comb -/

/-- `R = A`, and `(0 : 1 : 0)` if its `Z` is zero (`zeroFix`, with `1` from `Q`'s `Z`). -/
theorem outSI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C) {s : State}
    (hw : WsReg s base) (zero : wordsVal s.mem base K.zero K.L.M.n = 0) {X : Point C}
    (lp : PLt K C base s.mem A)
    (hp : Rep C (tmv C K.L.M.n base s A.x) (tmv C K.L.M.n base s A.y) (tmv C K.L.M.n base s A.z) X ∨
        (X = .infinity ∧ tmv C K.L.M.n base s A.z = 0)) (qo : QOk K C base s) :
    WP isa (.block (copyPt K.L.M.n K.L.R A ++ K.zeroFix)) s fun t => Rk fnClob s t ∧
      Unch base (lwA K A) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z) X := by
  apply WP.of_syms
  obtain ⟨hown, lo, hqy, hqz, qap, -, zap⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo qap zap
  obtain ⟨⟨rx, rx4⟩, ⟨ry, ry4⟩, ⟨rz, rz4⟩, ⟨qx, qx4⟩, ⟨qy, qy4⟩, ⟨qz, qz4⟩, -, ⟨zl, z4⟩, -, -⟩ := lo
  obtain ⟨qrx, qry, qrz, qzr, -⟩ := qap
  obtain ⟨zrx, zry, zrz⟩ := zap
  obtain ⟨-, -, rxy, rxz, ryz, -⟩ := h.layout.rq
  obtain hn1 := h.n1
  have nw := hw.nowrap
  obtain ⟨al4, -⟩ := h.layout.rq
  obtain hAal := hA.al
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hAal
  obtain ⟨rne1, rne2, rne3⟩ := h.layout.lad.lay.rne
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyI_ok h hA hw (o := K.L.R) (a := A) slA_R slA_A
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨rx4, ry4, rz4, hAal.1, hAal.2.1, hAal.2.2⟩)
    ⟨rne1, rne2, rne3⟩ (fun x hx y hy e => A_ne_lad h hA hy (R_lad hx) e.symm))
    fun u ⟨ku, uu, cu, fu⟩ syu => ?_
  obtain hwu : WsReg u base := hw.of_rk (ku.rk (rs' := [.r4])) (by decide)
  have eRA : PV K u.mem base K.L.R = PV K s.mem base A := cu
  obtain lu : PLt K C base u.mem K.L.R := lp.congr eRA
  obtain qu : QOk K C base u := qo.congr (PV.of_words fun x hx =>
    fu x (slA_Q h x hx) (fun hm => R_ne_Q hA _ hm x hx rfl))
  obtain zu : wordsVal u.mem base K.zero K.L.M.n = 0 := by
    rw [(show Unch base _ s.mem u.mem from uu).wordsVal (fun w hw' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · rcases zrx with e | e
        · exact .inl e
        · exact .inr e
      · rcases zry with e | e
        · exact .inl e
        · exact .inr e
      · rcases zrz with e | e
        · exact .inl e
        · exact .inr e) (by omega_using [zl, hown, nw]), zero]
  simp only [PV, Prod.mk.injEq] at eRA
  obtain ⟨epx, epy, epz⟩ := eRA
  unfold TCombCfg.zeroFix
  rw [WP.block_append_iff]
  refine WP.mono (zMask_ok K hwu.ws hwu.at3 hn1 rz4 (by omega_using [rz, hown]))
    fun v ⟨e₁, k₁, m₁⟩ => ?_
  rw [nzMask_eq] at e₁
  refine WP.mono (selPt_ok' (k₁.ws hwu.ws) (k₁.at hwu.at3) _ e₁ (n := K.L.M.n) (o := K.L.R)
    (a := ⟨K.zero, K.Q.z, K.zero⟩) (b := K.L.R)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨rx4, ry4, rz4, z4, qz4, z4, rx4, ry4, rz4⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        omega_using [rx, ry, rz, zl, qz, hown])
    ⟨rxy, rxz, ryz⟩
    (by dsimp only
        refine ⟨?_, .inl (Nat.le_refl _), ?_, .inl (Nat.le_refl _), ?_, .inl (Nat.le_refl _)⟩
        · rcases zrx with e | e
          · exact .inr e
          · exact .inl (by omega_using [e])
        · rcases qry with e | e
          · exact .inl (by omega_using [e, hqz, hqy])
          · omega_using [e, hqz, hqy]
        · rcases zrz with e | e
          · exact .inr e
          · exact .inl (by omega_using [e]))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨⟨?_, ?_, rxy, rxz⟩, ?_, ryz⟩
        · rcases qrx with e | e
          · exact .inl (by omega_using [e, hqz])
          · exact .inr (by omega_using [e, hqz])
        · rcases zrx with e | e
          · exact .inr e
          · exact .inl e
        · rcases zry with e | e
          · exact .inr e
          · exact .inl e))
    fun t ⟨x, y, z, kt, ot⟩ _ => ?_
  rw [m₁] at x y z ot
  have hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain qzl : wordsVal u.mem base K.Q.z K.L.M.n < C.p := qu.1 _ (by simp)
  have U1 : Unch base [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n)] s.mem u.mem := uu
  have U2 : Unch base [(K.L.R.x, 8 * K.L.M.n), (K.L.R.y, 8 * K.L.M.n), (K.L.R.z, 8 * K.L.M.n)] u.mem t.mem := ot
  refine ⟨((ku.rk (by decide)).trans (k₁.rk (by decide))).trans (kt.rk (by decide)),
    (U1.trans U2).cover fun w hw' => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hw' with hw' | hw' <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw' <;>
      rcases hw' with rfl | rfl | rfl <;>
      exact ⟨_, List.mem_append_left _ (mem_ladWx (rcbW_R _ (by simp [rcbW]))), Nat.le_refl _, Nat.le_refl _⟩
  · simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lu ⊢
    rw [x, y, z]
    refine ⟨?_, ?_, ?_⟩ <;> split
    all_goals first | omega_using [lu.1, lu.2.1, lu.2.2] | rw [zu]; exact hp0 | exact qzl
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) X
    rw [x, y, z]
    have hu := h.unit
    simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lp
    by_cases hz : wordsVal u.mem base K.L.R.z K.L.M.n = 0
    · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, zu]
      obtain hX : X = .infinity := by
        rcases hp with hr | ⟨hX, -⟩
        · cases X with
          | infinity => rfl
          | affine _ _ =>
            refine absurd ?_ hr.1
            show toM _ _ _ = 0
            rw [← epz, hz]; exact toM_zero _ _
        · exact hX
      subst hX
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

/-- The signed comb of `st` rounds with a top comb, inlined: `R = [hHiT 0]P`, from the
`st (w J + w')` bits of `B` at `hb`, reduced, with only the registers of `powClob`, `r30`, the
ladder's writes and `A` changed, for `B` whose additions are safe (`HSafeT`). -/
theorem combTI_ok (h : STopTI K C P tbl rowT st hb w' bAt A) (hC : Law C) (hb1 : 1 ≤ hb) (hord : ZDvd C P)
    {s : State} {T : Addr} {B : Nat}
    (hw : WsReg s base) (ht : TableMem s T (tableWords K C (tbl ++ [rowT]))) (sym : s.syms K.tsym = T)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl ++ [rowT])).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J + w' * st, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base (K.formSI (CombForm.ofA C.p C.a) bAt).b3 K.L.M.n =
      (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p)
    (hS : HSafeT C B (B / 2 ^ (K.J * K.w * st)) K.w w' st K.J (K.J * K.w * st) True) :
    WP isa (K.combTI hb w' st A K.L.R.z) s fun t =>
      Rk (.r30 :: powClob) s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHiT B (B / 2 ^ (K.J * K.w * st)) K.w w' st K.J (K.J * K.w * st) 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combTI
  obtain hc := h.cfg
  have eq : K.J * K.w * st = K.w * st * K.J := by rw [Nat.mul_comm K.J, Nat.mul_right_comm]
  obtain ⟨bitsF, bitsT⟩ := bits_split bits
  rw [← eq] at bitsT
  obtain hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩ := by
    rw [tableWords_append] at hdw
    exact hdw.sub_left (Region.sub_prefix (by
      rw [List.length_append]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
  obtain htT : TableMem s T (tableWords K C tbl) := by rw [tableWords_append] at ht; exact tableMem_prefix ht
  obtain iu : HCurveInputsI K C tbl base T B hb st bAt s := ⟨hw, htT, sym, zero, bitsF, coeffA, coeffB⟩
  obtain ju : HCurveInputsI (K.topK w') C (topFI K w' tbl rowT) base T (B / 2 ^ (K.J * K.w * st))
      (hb + K.w * st * K.J) st bAt s :=
    ⟨hw, by rw [h.words]; exact ht, sym, zero, fun q hq => by
      rw [← eq]; exact bitsT q (by simpa [TCombCfg.topK] using hq), coeffA, coeffB⟩
  obtain k : Rk [.r30] s (s.write .r30 (BitVec.ofNat 64 st)) :=
    (Kp.write s (BitVec.ofNat 64 st) (rs := [.r30]) (by decide)).rk (rs' := [.r30])
  obtain tu : EAtI K C tbl rowT base T B hb w' st bAt A s st (s.write .r30 (BitVec.ofNat 64 st)) :=
    ⟨⟨keepA hc h.acc iu hd k (by decide) (Unch.refl _ _ _) rfl, Rk.refl _ _, Unch.refl _ _ _⟩,
      keepAR h.top (h.acc.topSI (Nat.le_add_right ..) w') ju (by rw [h.words]; exact hdw) k (by decide)
        (Unch.refl _ _ _) rfl⟩
  refine WP.seq (WP.mono_syms (roundsT_ok (roundOpsI h hC hb1 hd hdw) hc.st1 (by
      have a := hc.ws15
      have b := hc.w2
      have c : st ≤ K.w * st := Nat.le_mul_of_pos_left st (by omega_using [b])
      omega_using [a, c]) (by have := hc.J2; omega_using [this]) hc.J15 (by
      have := h.row.row15; omega_using [this]) hord hS tu) fun y ⟨Ey, Zy, Qy⟩ _ => ?_)
  -- Homogeneous coordinates, `R`, and `O`.
  refine WP.seq (WP.mono_syms (ztohSI_ok hc h.acc h.zok hC Ey.1.inp Zy) fun t ⟨kt, ut, qt, lt, rt⟩ syt => ?_)
  obtain abt := Ey.1.next hc h.acc hd (kt.mono (by decide)) ut syt
  refine WP.mono_syms (outSI_ok hc h.acc hC abt.inp.wsr abt.inp.zero lt rt (Qy.congr qt))
    fun t' ⟨kt', ut', lt', rt'⟩ _ _ =>
      ⟨at30_final (abt.keep.trans (kt'.mono (by decide))), unch_lwA abt.unch ut', lt', rt'⟩

end

end VG.Proof.Weierstrass.PPC64LE.TCombSI
