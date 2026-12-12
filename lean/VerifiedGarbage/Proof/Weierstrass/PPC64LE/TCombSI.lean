module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombS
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
# The comb of one XYZZ accumulator and a narrower top comb, inlined, on PPC64LE

`combSI` (`Impl/Weierstrass/PPC64LE/TCombS.lean`): `TCombS.lean`'s `combS_ok`
for coordinates of more than 6 words, on the ladder's layout (`LayoutI`):
the accumulator `(X, Y, ZZ)` in three slots `A` apart from the ladder's
(`AccOk`), its `ZZZ` in `R`'s `z`, which only the end writes otherwise, and
its additions, doubling and change of coordinates inlined (`fprogI_ok`, by
the run lemmas of `Proof/Weierstrass/XyzzIP.lean`).
-/

-- separate module: the inlined comb of the curves of more than 6 words, which only their generator
-- (`Proof/Ecdsa/PPC64LE/MulGS.lean`) uses.

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombSI

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Weierstrass.PPC64LE.TCombA VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.TCombAI VG.Proof.Weierstrass.PPC64LE.TCombC VG.Proof.Weierstrass.PPC64LE.TCombS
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

/-! ## The top comb, the steps and the rounds -/

/-- The accumulator's slots, for the top comb, whose bits are past the full combs'. -/
theorem _root_.VG.Proof.Weierstrass.PPC64LE.TCombAI.AccOk.topSI {K : TCombCfg} {bAt hb hb' : Nat} {A : Pt} (hA : AccOk K bAt hb A) (hle : hb ≤ hb') (w' : Nat) :
    AccOk (K.topK w') bAt hb' A :=
  ⟨fun x hx => Nat.le_trans (hA.bits x hx) hle, hA.le, hA.al, hA.ne, hA.sl, hA.mo, hA.tmp, hA.b, hA.zero, hA.wx,
    hA.mR, hA.mA, hA.dR, hA.dA, hA.sg, hA.s3⟩

/-- The comb's configuration: `HConfigI` of the full combs, `HConfigIR` of
the top comb (`w'` teeth, from bit `2 w J`), the table's rows, the
accumulator's slots and the XYZZ formulas'. -/
structure STopSI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (hb w' bAt : Nat)
    (A : Pt) : Prop where
  cfg : HConfigI K C P (tbl.take K.J) 2 hb bAt
  top : HConfigIR (K.topK w') C 2 (hb + 2 * K.w * K.J) bAt
  acc : AccOk K bAt hb A
  rows : GRows C P (sSpec K.w K.J w') tbl
  w1 : 1 ≤ w'
  ww : w' ≤ K.w
  row15 : K.J * 2 ^ (K.w - w') + 1 < 2 ^ 15
  zok : ZOkSI K A

/-- The top comb's inputs: the bits from comb `J`'s, the table in rows of its width. -/
abbrev TInputsSI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb w' bAt : Nat)
    (s : State) : Prop :=
  HCurveInputsI (K.topK w') C (topTbl (2 ^ (w' - 1)) (2 ^ (K.w - w')) K.J tbl) base T (B >>> (2 * (K.J * K.w)))
    (hb + 2 * K.w * K.J) 2 bAt s

/-- The accumulator's invariant at comb `j` (`r31 = j`): the inputs, `A` at
`[z]P` in XYZZ coordinates, `Q` an affine entry's. -/
structure SInvSI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb w' bAt : Nat) (A : Pt) (s₀ : State) (z : Int) (j : Nat) (s : State) : Prop where
  ab : ABaseI K C (tbl.take K.J) base T B hb 2 bAt A s₀ s
  top : TInputsSI K C tbl base T B hb w' bAt s
  r31 : s.gpr .r31 = BitVec.ofNat 64 j
  acc : ZAtSI K C base s A (zmul z P)
  q : QOk K C base s

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {hb w' bAt : Nat} {A : Pt}
  {base : Addr}

theorem STopSI.hl (h : STopSI K C P tbl hb w' bAt A) : tbl.length = K.J + 1 := by
  rw [h.rows.len, sSpec_length]

theorem STopSI.hw (h : STopSI K C P tbl hb w' bAt A) :
    tableWords (K.topK w') C (topTbl (2 ^ (w' - 1)) (2 ^ (K.w - w')) K.J tbl) = tableWords K C tbl := by
  obtain hkM : 2 ^ (w' - 1) * 2 ^ (K.w - w') = 2 ^ (K.w - 1) := by
    rw [← Nat.pow_add]; congr 1; have a1 := h.w1; have a2 := h.ww; omega_using [a1, a2]
  refine topTbl_words _ _ _ _ _ _ tbl h.hl fun j hj => ?_
  rw [hkM]
  have := h.rows.lenR j (by rw [sSpec_length]; omega_using [hj])
  rwa [sSpec_lo hj] at this

/-- The top comb's inputs, kept by what writes only the ladder's slots and `A`. -/
theorem TInputsSI.keep (h : STopSI K C P tbl hb w' bAt A) {T : Addr} {B : Nat} {s t : State} {rs : List Reg}
    (i : TInputsSI K C tbl base T B hb w' bAt s)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (lwA K A) s.mem t.mem) (syms : t.syms = s.syms) :
    TInputsSI K C tbl base T B hb w' bAt t :=
  keepAR h.top (h.acc.topSI (by omega_using []) w') i (by rw [h.hw]; exact hdw) keep r3 mem syms

/-- `A`'s words, kept by what writes only the ladder's. -/
theorem pvSI_keep (h : STopSI K C P tbl hb w' bAt A) {s t : State} (hw : WsReg s base)
    (o : Unch base (ladWx K.L) s.mem t.mem) : PV K t.mem base A = PV K s.mem base A :=
  PV.of_words fun x hx => by
    obtain hle := h.acc.le x hx
    have own := own_lt K.L.M.n
    have nw := hw.nowrap
    exact o.wordsVal (h.acc.wx x hx) (by omega_using [hle, own, nw])

theorem SInvSI.next (h : STopSI K C P tbl hb w' bAt A) {T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    {s₀ s t : State} {z z' : Int} {j j' : Nat} (I : SInvSI K C P tbl base T B hb w' bAt A s₀ z j s)
    (k : Rk powClob s t) (U : Unch base (lwA K A) s.mem t.mem) (sy : t.syms = s.syms)
    (g : t.gpr .r31 = BitVec.ofNat 64 j') (ja : ZAtSI K C base t A (zmul z' P)) (lq : QOk K C base t) :
    SInvSI K C P tbl base T B hb w' bAt A s₀ z' j' t :=
  ⟨I.ab.next h.cfg h.acc hd k U sy, I.top.keep h hdw k (by decide) U sy, g, ja, lq⟩

/-- Comb `j - 1` of round `i`: `r31 -= 1`, its entry added to `A`, for a sum
`[z]P` neither `O` nor the entry. -/
theorem stepSI_ok (h : STopSI K C P tbl hb w' bAt A) (hC : Law C) {T : Addr} {B i j : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    {s₀ s : State} {z : Int} (I : SInvSI K C P tbl base T B hb w' bAt A s₀ z j s)
    (hi : i < 2) (hj : 1 ≤ j) (hJ : j ≤ K.J)
    (h0 : zmul z P ≠ .infinity) (hne : zmul z P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa (K.stepSI hb i A K.L.R.z) s fun t =>
      SInvSI K C P tbl base T B hb w' bAt A s₀ (z + hDig B K.w 2 (j - 1) i) (j - 1) t := by
  apply WP.of_syms
  unfold TCombCfg.stepSI
  refine WP.seq (wp_decCounter hj I.r31 (WP.block_nil ?_))
  generalize hu : s.write .r31 (BitVec.ofNat 64 (j - 1)) = u
  obtain ku : Kp [.r31] s u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain gu : u.gpr .r31 = BitVec.ofNat 64 (j - 1) := by rw [← hu]; simp only [write_gpr, ite_true]
  obtain mu : u.mem = s.mem := by rw [← hu]; rfl
  obtain syu : u.syms = s.syms := by rw [← hu]; rfl
  obtain Iu : SInvSI K C P tbl base T B hb w' bAt A s₀ z (j - 1) u :=
    I.next h hd hdw (ku.rk (by decide)) (by rw [mu]; exact Unch.refl _ _ _) syu gu
      (I.acc.congr (by rw [mu]) (by rw [mu])) (I.q.congr (by rw [mu]))
  obtain hP := h.rows.onP
  refine WP.seq (WP.mono_syms (hentryI_ok K h.cfg hC Iu.ab.inp hi (by omega_using [hj, hJ]) gu hd)
    fun v ⟨kv, ov, rv, lv, pv, zv⟩ syv => ?_)
  obtain iv := keepA h.cfg h.acc Iu.ab.inp hd kv (by decide) (unch_lwA_of ov) syv
  obtain epv : PV K v.mem base A = PV K u.mem base A := pvSI_keep h Iu.ab.inp.wsr ov
  obtain ezv : wordsVal v.mem base K.L.R.z K.L.M.n = wordsVal u.mem base K.L.R.z K.L.M.n := rv _ (by simp)
  obtain qv : QAt K C base v (zmul (hDig B K.w 2 (j - 1) i) P) := ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  refine WP.mono_syms (zmaddSI_ok h.cfg h.acc h.zok hC iv (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
    (Iu.acc.congr epv ezv) qv h0 hne) fun t ⟨kt, ut, qt, pt⟩ syt _ => ?_
  refine Iu.next h hd hdw ((kv.mono (by decide)).trans (kt.mono (by decide)))
    (unch_lwA (unch_lwA_of ov) ut) (by rw [syt, syv]) (by rw [kt.g, kv.g]; exact gu) ?_ (qv.1.congr qt)
  rw [← hC.add_zmul hP]; exact pt

/-- A round's combs from the top one down. -/
theorem stepLoopSI_ok (h : STopSI K C P tbl hb w' bAt A) (hC : Law C) {T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hi : i < 2) (f : Nat → Int)
    (hf : ∀ j, 1 ≤ j → j ≤ K.J → f (j - 1) = f j + hDig B K.w 2 (j - 1) i)
    (hs : ∀ j, 1 ≤ j → j ≤ K.J → zmul (f j) P ≠ .infinity ∧ zmul (f j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P)
    {s₀ s : State} (I : SInvSI K C P tbl base T B hb w' bAt A s₀ (f K.J) K.J s) :
    WP isa (.loop (K.stepSI hb i A K.L.R.z) more) s fun t => SInvSI K C P tbl base T B hb w' bAt A s₀ (f 0) 0 t := by
  have hJ2 := h.cfg.J2
  refine countLoop_ok (Inv := fun j t => SInvSI K C P tbl base T B hb w' bAt A s₀ (f j) j t)
    (fun j t L => L.r31) (fun j t h1 h2 L => ?_) (fun t L => L) (by omega_using [hJ2])
    (by have := h.cfg.J15; omega_using [this]) I
  obtain ⟨s0, s1⟩ := hs j h1 h2
  refine WP.mono (stepSI_ok h hC hd hdw L hi h1 h2 s0 s1) fun t ht => ?_
  rw [hf j h1 h2]; exact ht

/-- Round `i`'s top comb: its entry to `Q`, then loaded into `A` (`fst`, with
`ZZZ = 1`) or added to it. -/
theorem topSI_ok (h : STopSI K C P tbl hb w' bAt A) (hC : Law C) {T : Addr} {B i : Nat} {fst : Bool}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hi : i < 2)
    {s₀ s : State} (ab : ABaseI K C (tbl.take K.J) base T B hb 2 bAt A s₀ s)
    (top : TInputsSI K C tbl base T B hb w' bAt s)
    {z : Int} (hacc : fst = false → ZAtSI K C base s A (zmul z P) ∧ zmul z P ≠ .infinity ∧
      zmul z P ≠ zmul (gDig B (K.J * K.w) w' i) P) :
    WP isa (K.topSI hb w' i fst A K.L.R.z) s fun t =>
      SInvSI K C P tbl base T B hb w' bAt A s₀ ((if fst then 0 else z) + gDig B (K.J * K.w) w' i) 0 t := by
  apply WP.of_syms
  unfold TCombCfg.topSI
  have hl := h.hl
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
  obtain hw := h.hw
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
  obtain abu := ab.next h.cfg h.acc hd (ku.rk (by decide)) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain topu : TInputsSI K C tbl base T B hb w' bAt u :=
    top.keep h hdw (ku.rk (rs' := [.r31, .r12])) (by decide) (by rw [mu]; exact Unch.refl _ _ _) syu
  obtain hP := h.rows.onP
  refine WP.seq (WP.mono_syms (hentryRI_ok (K.topK w') (P := P) h.top hC
    (F := topTbl (2 ^ (w' - 1)) (2 ^ (K.w - w')) K.J tbl)
    (J' := K.J * 2 ^ (K.w - w') + 1) (j := K.J * 2 ^ (K.w - w')) (c := 0) topu hi Nat.one_pos gu
    (by rw [hw]; exact hdw) topu.table (topTbl_length _ _ _ _ hl)
    (topTbl_rows _ _ _ _ hl hfr htop) (by omega_using []) (by omega_using [hrow]) (by rw [hw]; exact hdw) gu12
    (top_entry h.rows (2 ^ (K.w - w')) B i)) fun v ⟨kv, ov, rv, lv, pv, zv⟩ syv => ?_)
  obtain abv := abu.next h.cfg h.acc hd (kv.mono (by decide)) (unch_lwA_of ov) syv
  obtain topv : TInputsSI K C tbl base T B hb w' bAt v := topu.keep h hdw kv (by decide) (unch_lwA_of ov) syv
  obtain gv : v.gpr .r31 = BitVec.ofNat 64 0 := by rw [kv.g, gu]
  obtain epv : PV K v.mem base A = PV K u.mem base A := pvSI_keep h abu.inp.wsr ov
  obtain ezv : wordsVal v.mem base K.L.R.z K.L.M.n = wordsVal u.mem base K.L.R.z K.L.M.n :=
    rv _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  obtain qv : QAt K C base v (zmul (gDig B (K.J * K.w) w' i) P) := ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  cases fst with
  | true =>
    simp only [↓reduceIte, Int.zero_add]
    refine WP.mono_syms (loadSI_ok h.cfg h.acc abv.inp.wsr qv) fun t ⟨kt, ut, qt, jt⟩ syt _ => ?_
    exact ⟨abv.next h.cfg h.acc hd (kt.rk (by decide)) ut syt,
      topv.keep h hdw (kt.rk (rs' := [.r4])) (by decide) ut syt, by rw [kt.g, gv], jt, qv.1.congr qt⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ja, h0, hne⟩ := hacc rfl
    refine WP.mono_syms (zmaddSI_ok h.cfg h.acc h.zok hC abv.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
      (ja.congr (epv.trans (by rw [mu])) (ezv.trans (by rw [mu]))) qv h0 hne)
      fun t ⟨kt, ut, qt, pt⟩ syt _ => ?_
    refine ⟨abv.next h.cfg h.acc hd (kt.mono (by decide)) ut syt,
      topv.keep h hdw kt (by decide) ut syt, by rw [kt.g, gv], ?_, qv.1.congr qt⟩
    rw [← hC.add_zmul hP]; exact pt

/-- Round `i`: the top comb, then the full combs from `J - 1` down. -/
theorem roundSI_ok (h : STopSI K C P tbl hb w' bAt A) (hC : Law C) {T : Addr} {B i : Nat} {fst : Bool}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩)
    (hdw : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hi : i < 2)
    {s₀ s : State} (ab : ABaseI K C (tbl.take K.J) base T B hb 2 bAt A s₀ s)
    (top : TInputsSI K C tbl base T B hb w' bAt s)
    {z : Int} (hacc : fst = false → ZAtSI K C base s A (zmul z P) ∧ zmul z P ≠ .infinity ∧
      zmul z P ≠ zmul (gDig B (K.J * K.w) w' i) P)
    (hs : ∀ j, 1 ≤ j → j ≤ K.J →
      zmul ((if fst then 0 else z) + gPart B (sTs K.w K.J w') i j) P ≠ .infinity ∧
      zmul ((if fst then 0 else z) + gPart B (sTs K.w K.J w') i j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa (K.roundSI hb w' i fst A K.L.R.z) s fun t =>
      SInvSI K C P tbl base T B hb w' bAt A s₀ ((if fst then 0 else z) + gPart B (sTs K.w K.J w') i 0) 0 t := by
  apply WP.of_syms
  unfold TCombCfg.roundSI
  refine WP.seq (WP.mono_syms (topSI_ok h hC hd hdw hi ab top hacc) fun u Iu syu => ?_)
  have hJ15 := h.cfg.J15
  refine WP.seq (wp_step (exec_li (show K.J < 2 ^ 15 from hJ15)) (WP.block_nil ?_))
  obtain kv : Kp [.r31] u (u.write .r31 (BitVec.ofNat 64 K.J)) := Kp.write _ _ (by decide)
  obtain Iv : SInvSI K C P tbl base T B hb w' bAt A s₀
      ((if fst then 0 else z) + gPart B (sTs K.w K.J w') i K.J) K.J (u.write .r31 (BitVec.ofNat 64 K.J)) := by
    rw [gPart_topS]
    exact Iu.next h hd hdw (kv.rk (by decide)) (Unch.refl _ _ _) rfl
      (by simp only [write_gpr, ite_true]) (Iu.acc.congr rfl rfl) (Iu.q.congr rfl)
  exact WP.mono_syms (stepLoopSI_ok h hC hd hdw hi
    (fun j => (if fst then 0 else z) + gPart B (sTs K.w K.J w') i j)
    (fun j h1 h2 => by simp only [gPart_stepS h1 h2, Int.add_assoc]) hs Iv) fun t ht _ _ => ht

/-- `R = A`, and `(0 : 1 : 0)` if its `Z` is zero (`zeroFix`, with `1` from `Q`'s `Z`). -/
theorem outSI_ok (hT : STopSI K C P tbl hb w' bAt A) (hC : Law C) {s : State}
    (hw : WsReg s base) (zero : wordsVal s.mem base K.zero K.L.M.n = 0) {X : Point C}
    (lp : PLt K C base s.mem A)
    (hp : Rep C (tmv C K.L.M.n base s A.x) (tmv C K.L.M.n base s A.y) (tmv C K.L.M.n base s A.z) X ∨
        (X = .infinity ∧ tmv C K.L.M.n base s A.z = 0)) (qo : QOk K C base s) :
    WP isa (.block (copyPt K.L.M.n K.L.R A ++ K.zeroFix)) s fun t => Rk fnClob s t ∧
      Unch base (lwA K A) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z) X := by
  apply WP.of_syms
  obtain h := hT.cfg
  obtain hA := hT.acc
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

/-- The signed comb of one XYZZ accumulator and a top comb of `w'` teeth,
inlined: `R = [2 gPart 1 + gPart 0]P`, from the `2 (w J + w')` bits of `B`
at `hb`, reduced, with only the registers of `powClob`, the ladder's writes
and `A` changed, for `B` whose last addition is exact (`hlast`). -/
theorem combSI_ok (h : STopSI K C P tbl hb w' bAt A) (hC : Law C) (hS : SSafe C (2 * (K.w * K.J + w')))
    {s : State} {T : Addr} {B : Nat}
    (hw : WsReg s base) (ht : TableMem s T (tableWords K C tbl)) (sym : s.syms K.tsym = T)
    (hdF : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < 2 * (K.w * K.J + w'), s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base (K.formSI (CombForm.ofA C.p C.a) bAt).b3 K.L.M.n =
      (CombForm.ofA C.p C.a).b3 C.b * 2 ^ (64 * K.L.M.n) % C.p)
    (hlast : ¬ (C.n : Int) ∣ (2 * gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 0 1 -
      gDig B 0 K.w 0)) :
    WP isa (K.combSI hb w' A K.L.R.z) s fun t =>
      Rk powClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (2 * gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 0 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combSI
  obtain hc := h.cfg
  have hl := h.hl
  obtain htbl := take_getD_eq (d := []) hl
  obtain htT : TableMem s T (tableWords K C (tbl.take K.J)) := by
    rw [htbl, tableWords_append] at ht; exact tableMem_prefix ht
  obtain hd : Region.Disjoint ⟨T, 8 * (tableWords K C (tbl.take K.J)).length⟩ ⟨base, 8192⟩ := by
    rw [htbl, tableWords_append] at hdF
    exact hdF.sub_left (Region.sub_prefix (by rw [List.length_append]; omega_using []))
  obtain iu : HCurveInputsI K C (tbl.take K.J) base T B hb 2 bAt s :=
    ⟨hw, htT, sym, zero, fun q hq => bits q (by rw [Nat.mul_comm K.w 2, Nat.mul_assoc] at hq; omega_using [hq]),
      coeffA, coeffB⟩
  obtain tu : TInputsSI K C tbl base T B hb w' bAt s := by
    refine ⟨hw, by rw [h.hw]; exact ht, sym, zero, fun q hq => ?_, coeffA, coeffB⟩
    have hq2 : q < 2 * w' := by
      have : (K.topK w').w * 2 * (K.topK w').J = w' * 2 := by simp [TCombCfg.topK]
      rw [this] at hq; omega_using [hq]
    rw [Nat.testBit_shiftRight, show hb + 2 * K.w * K.J + q = hb + (2 * (K.J * K.w) + q) by
        rw [Nat.mul_comm K.J K.w, ← Nat.mul_assoc]; omega_using [],
      bits _ (by rw [Nat.mul_comm K.J K.w]; omega_using [hq2])]
  obtain ab : ABaseI K C (tbl.take K.J) base T B hb 2 bAt A s s := ⟨iu, Rk.refl _ _, Unch.refl _ _ _⟩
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
  refine WP.seq (WP.mono_syms (roundSI_ok h hC (fst := true) (z := 0) hd hdF (by decide) ab tu
    (fun e => absurd e (by decide)) fun j h1 h2 => ?_) fun v Iv syv => ?_)
  · obtain ⟨n1, n2⟩ := gamb_r1 (B := B) hteeth (Nat.le_refl _) hn2 h1 (by rw [sTs_length]; omega_using [h2])
    simp only [↓reduceIte, Int.zero_add]
    refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
    rwa [sTs_start (by omega_using [h2]), sTs_lo (by omega_using [h1, h2]), ← hDig_g] at n2
  simp only [↓reduceIte, Int.zero_add] at Iv
  -- The doubling.
  refine WP.seq (WP.mono_syms (zdblSI_ok hc h.acc h.zok hC Iv.ab.inp (hC.onCurve_zmul hP _) Iv.acc)
    fun x ⟨kx, ux, qx, px⟩ syx => ?_)
  obtain abx := Iv.ab.next hc h.acc hd (kx.mono (by decide)) ux syx
  obtain tx : TInputsSI K C tbl base T B hb w' bAt x := Iv.top.keep h hdF kx (by decide) ux syx
  obtain jx : ZAtSI K C base x A (zmul (2 * gPart B (sTs K.w K.J w') 1 0) P) := by
    rw [hC.add_zmul hP, show gPart B (sTs K.w K.J w') 1 0 + gPart B (sTs K.w K.J w') 1 0 =
      2 * gPart B (sTs K.w K.J w') 1 0 by omega_using []] at px
    exact px
  -- Round 0.
  obtain r0 := fun j (h1 : 1 ≤ j) (h2 : j ≤ (sTs K.w K.J w').length) =>
    gamb_r0 (B := B) hteeth hteeth hlen (.inl rfl) hn2 hS.odd h1 h2
  refine WP.seq (WP.mono_syms (roundSI_ok h hC (fst := false) (z := 2 * gPart B (sTs K.w K.J w') 1 0)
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
  refine WP.seq (WP.mono_syms (ztohSI_ok hc h.acc h.zok hC Iy.ab.inp Iy.acc) fun t ⟨kt, ut, qt, lt, rt⟩ syt => ?_)
  obtain abt := Iy.ab.next hc h.acc hd (kt.mono (by decide)) ut syt
  refine WP.mono_syms (outSI_ok h hC abt.inp.wsr abt.inp.zero lt rt (Iy.q.congr qt))
    fun t' ⟨kt', ut', lt', rt'⟩ _ _ => ⟨abt.keep.trans (kt'.mono (by decide)), unch_lwA abt.unch ut', lt', rt'⟩

end

end VG.Proof.Weierstrass.PPC64LE.TCombSI
