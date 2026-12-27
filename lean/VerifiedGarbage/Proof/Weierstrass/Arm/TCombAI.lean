module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombHI
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombA
public import VerifiedGarbage.Proof.Weierstrass.JacIP
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Weierstrass.Arm.Loop
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Weierstrass.Arm.Saves

/-!
# Hamburg's signed comb with incomplete additions, inlined, on 32-bit ARM

`combBI` (`Impl/Weierstrass/Arm/TCombHI.lean`): `TCombA.lean`'s comb with
one Jacobian accumulator, for coordinates of more than 6 words, with the
formulas inlined on the ladder's layout (`LayoutI`). The accumulator lies in
three slots `A` apart from the ladder's (`AccOk`), which the comb writes
besides the ladder's (`wA`); the tops' accumulator is the ladder's `R`. The
formulas run in place (`fprogI_ok`, on the ladder's slots, `b` and `A`).
-/

-- separate module: the comb with incomplete additions of the curves of more than 6 words, which only their
-- signatures' generator (`Proof/Ecdsa/Arm/HCombW.lean`) uses.

@[expose] public section

namespace VG.Proof.Weierstrass.Arm.TCombAI

open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm VG.Impl.Weierstrass.Arm.Point VG.Impl.Mont.Arm
open VG.Proof.Mont VG.Proof.Mont.Arm VG.Proof.X25519.Arm
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Impl.Weierstrass.Arm.Mont (own)
open VG.Proof.Weierstrass.Arm.Point VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH
open VG.Proof.Weierstrass.Arm.TCombHI VG.Proof.Weierstrass.Arm.TCombA
open Spec.Weierstrass

/-! ## The accumulator's slots -/

/-- What the accumulator `A`'s three slots need: below the functions' own
working space, apart from each other, from the ladder's slots, the
modulus, its temporary area, `b`'s slot, zero, and what the ladder writes. -/
structure AccOk (K : TCombCfg) (bAt : Nat) (A : Pt) : Prop where
  le : ∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ own K.L.M.n
  ne : (A.x + 8 * K.L.M.n ≤ A.y ∨ A.y + 8 * K.L.M.n ≤ A.x) ∧
    (A.x + 8 * K.L.M.n ≤ A.z ∨ A.z + 8 * K.L.M.n ≤ A.x) ∧
    (A.y + 8 * K.L.M.n ≤ A.z ∨ A.z + 8 * K.L.M.n ≤ A.y)
  sl : ∀ x ∈ [A.x, A.y, A.z], ∀ y ∈ ladSlots K.L, x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x
  mo : ∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ K.L.M.mo ∨ K.L.M.mo + 8 * K.L.M.n ≤ x
  tmp : ∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ K.L.M.tmp ∨ K.L.M.tmp + 8 * K.L.M.n ≤ x
  b : ∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ bAt ∨ bAt + 8 * K.L.M.n ≤ x
  zero : ∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ K.zero ∨ K.zero + 8 * K.L.M.n ≤ x
  wx : ∀ x ∈ [A.x, A.y, A.z], ∀ w ∈ ladWx K.L (own K.L.M.n), x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x
  /-- The formulas' slots, as `RcbApart` has them (`G` a point they do not read). -/
  mR : RcbApart K.L.S K.L.G K.Q K.L.R
  mA : RcbApart K.L.S K.L.G K.Q A
  dR : RcbApart K.L.S K.L.G K.L.G K.L.R
  dA : RcbApart K.L.S K.L.G K.L.G A
  sg : RcbApart K.L.S A K.L.R K.L.D
  s3 : RcbApart { K.L.S with b3 := bAt } A K.L.R K.L.D

/-- The accumulator's slots, as ranges. -/
def wA (K : TCombCfg) (A : Pt) : List (Nat × Nat) :=
  [(A.x, 8 * K.L.M.n), (A.y, 8 * K.L.M.n), (A.z, 8 * K.L.M.n)]

/-- What the comb's formulas name: the ladder's slots, `b`'s, and `A`'s. -/
def SlA (K : TCombCfg) (bAt : Nat) (A : Pt) (x : Nat) : Prop :=
  x = A.x ∨ x = A.y ∨ x = A.z ∨ x = bAt ∨ x ∈ ladSlots K.L

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

theorem AccOk.apart (hA : AccOk K bAt A) (h : HConfigI K C P tbl st hb bAt) :
    ∀ x ∈ [A.x, A.y, A.z], ∀ y, (y = bAt ∨ y ∈ ladSlots K.L) → x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x := by
  intro x hx y hy
  rcases hy with rfl | hy
  · exact hA.b x hx
  · exact hA.sl x hx y hy

theorem slA_lay (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) :
    Lay K.L.M 4096 (SlA K bAt A) ∧ WkOk K.L.M 4096 (own K.L.M.n) (SlA K bAt A) := by
  obtain hown := h.layout.wk.le
  obtain hbL := h.bLe
  obtain hle := hA.le
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hle
  obtain ⟨lx, ly, lz⟩ := hle
  obtain ap := hA.apart h
  obtain ⟨axy, axz, ayz⟩ := hA.ne
  obtain hmo := hA.mo
  obtain htmp := hA.tmp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hmo htmp
  obtain L0 : Lay K.L.M 4096 (fun x => x = bAt ∨ x ∈ ladSlots K.L) :=
    lay_cons h.layout.lad.lay (by omega_using [hbL, hown]) h.bSlots h.bMo h.bTmp
  obtain L1 : Lay K.L.M 4096 (fun x => x = A.z ∨ (x = bAt ∨ x ∈ ladSlots K.L)) :=
    lay_cons L0 (by omega_using [lz, hown]) (ap A.z (by simp)) hmo.2.2 htmp.2.2
  obtain L2 : Lay K.L.M 4096 (fun x => x = A.y ∨ (x = A.z ∨ (x = bAt ∨ x ∈ ladSlots K.L))) :=
    lay_cons L1 (by omega_using [ly, hown]) (fun y hy => by
      rcases hy with rfl | hy
      · exact ayz
      · exact ap A.y (by simp) y hy) hmo.2.1 htmp.2.1
  obtain L3 : Lay K.L.M 4096 (fun x => x = A.x ∨ (x = A.y ∨ (x = A.z ∨ (x = bAt ∨ x ∈ ladSlots K.L)))) :=
    lay_cons L2 (by omega_using [lx, hown]) (fun y hy => by
      rcases hy with rfl | rfl | hy
      · exact axy
      · exact axz
      · exact ap A.x (by simp) y hy) hmo.1 htmp.1
  refine ⟨L3, h.layout.wk.le, fun x hx => ?_, h.layout.wk.mo, h.layout.wk.tmp⟩
  rcases hx with rfl | rfl | rfl | rfl | hx
  · exact lx
  · exact ly
  · exact lz
  · exact hbL
  · exact h.layout.wk.sl x hx

/-- What the comb writes: the ladder's writes and `A`. -/
abbrev lwA (K : TCombCfg) (A : Pt) : List (Nat × Nat) := ladWx K.L (own K.L.M.n) ++ wA K A

theorem unch_lwA {base : Addr} {m₁ m₂ m₃ : Mem} (h₁ : Unch base (lwA K A) m₁ m₂) (h₂ : Unch base (lwA K A) m₂ m₃) :
    Unch base (lwA K A) m₁ m₃ :=
  (h₁.trans h₂).cover fun w hw => ⟨w, by simpa only [List.mem_append, or_self] using hw, Nat.le_refl _,
    Nat.le_refl _⟩

theorem unch_lwA_of {base : Addr} {m m' : Mem} (h : Unch base (ladWx K.L (own K.L.M.n)) m m') :
    Unch base (lwA K A) m m' :=
  h.mono fun _ hw => List.mem_append_left _ hw

theorem apart_append' {W W' : List (Nat × Nat)} {x k : Nat}
    (h : ∀ w ∈ W, x + k ≤ w.1 ∨ w.1 + w.2 ≤ x) (h' : ∀ w ∈ W', x + k ≤ w.1 ∨ w.1 + w.2 ≤ x) :
    ∀ w ∈ W ++ W', x + k ≤ w.1 ∨ w.1 + w.2 ≤ x :=
  fun w hw => (List.mem_append.mp hw).elim (h w) (h' w)

/-- `HConfigI.keep` with `A` written too. -/
theorem keepA (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) {base T : Addr} {B : Nat}
    {s t : State} {rs : List Reg}
    (i : HCurveInputsI K C tbl base T B hb st bAt s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (keep : Rest rs s t) (r12 : Reg.r12 ∉ rs) (mem : Unch base (lwA K A) s.mem t.mem)
    (syms : t.syms = s.syms) : HCurveInputsI K C tbl base T B hb st bAt t := by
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

end
/-! ## Inlined formulas and copies on the comb's slots -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- A field program on the comb's slots (`SlA`), writing the ladder's or
`A`'s: the slots it leaves valid hold what it computes, and the others of
`SlA` it does not write are kept. -/
theorem fprogI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) {s : State} {base T : Addr} {B : Nat}
    (iv : HCurveInputsI K C tbl base T B hb st bAt s) (ops : List FOp) (V : List Nat)
    (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, SlA K bAt A x) (hV : ∀ x ∈ V, SlA K bAt A x)
    (hR : readsOk ops V = true) (hO : ∀ op ∈ ops, op.out ∈ ladWs K.L ∨ op.out ∈ [A.x, A.y, A.z])
    (hlt : ∀ x ∈ V, wordsVal s.mem base x K.L.M.n < C.p) :
    WP isa (fprog K.F ops K.u) s fun t => Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧
      Unch base (lwA K A) s.mem t.mem ∧
      (∀ x ∈ validAfter ops V, wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps ops (tmv C K.L.M.n base s) x) ∧
      (∀ x, SlA K bAt A x → (∀ op ∈ ops, op.out ≠ x) →
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  obtain ⟨hL, hW⟩ := slA_lay h hA
  have nw := iv.scr.nowrap
  obtain I₀ : Inv K.L.M base 4096 C.p (SlA K bAt A) V (tmv C K.L.M.n base s) s :=
    ⟨iv.scr, iv.mod, hV, hlt, fun _ _ => rfl, iv.far⟩
  refine WP.mono (fprog_ok hL hW ⟨h.fieldK, h.fieldM, by rw [h.fieldK, h.fieldM]; exact h.modulus, rfl⟩ h.unit
    ops I₀ hS hR) fun t ⟨k, I⟩ => ⟨k.rest, ?_, fun x hx => ⟨I.lt x hx, I.val x hx⟩, fun x hx hn => ?_⟩
  · refine k.unch.mono fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hy
      rcases hO op hop with ho | ho
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, ho, rfl⟩)))
      · refine List.mem_append_right _ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        simp only [wA, List.mem_cons, List.not_mem_nil, or_false]
        rcases ho with e | e | e <;> rw [e] <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  · refine k.unch.wordsVal (fun w hw => ?_) (by have := hL.le x hx; omega_using [this, nw])
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hy
      exact hL.apart x op.out hx (hS op hop op.out List.mem_cons_self) (fun e => hn op hop e.symm)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hL.tmp x hx
      · exact .inl (hW.sl x hx)

/-- `o = a`, for points of the comb's slots, `o`'s apart from each other and
from `a`'s. -/
theorem copyI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) {s : State} {base : Addr}
    (hs : Scr s base 4096) {o a : Pt}
    (ho : ∀ x ∈ [o.x, o.y, o.z], SlA K bAt A x) (ha : ∀ x ∈ [a.x, a.y, a.z], SlA K bAt A x)
    (hoo : o.x ≠ o.y ∧ o.x ≠ o.z ∧ o.y ≠ o.z)
    (hoa : ∀ x ∈ [o.x, o.y, o.z], ∀ y ∈ [a.x, a.y, a.z], x ≠ y) :
    WP isa (.block (copyPt K.L.M.n o a)) s fun t => Rest [.r4] s t ∧
      Outs base [(o.x, 8 * K.L.M.n), (o.y, 8 * K.L.M.n), (o.z, 8 * K.L.M.n)] s.mem t.mem ∧
      PV K t.mem base o = PV K s.mem base a ∧
      ∀ x, SlA K bAt A x → x ∉ [o.x, o.y, o.z] →
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
  obtain ⟨hL, -⟩ := slA_lay h hA
  have nw := hs.nowrap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ho ha hoa
  obtain ⟨xy, xz, yz⟩ := hoo
  refine WP.mono (copyPt_ok hs (n := K.L.M.n) (o := o) (a := a) ?_
    ⟨hL.apart _ _ ho.1 ho.2.1 xy, hL.apart _ _ ho.1 ho.2.2 xz, hL.apart _ _ ho.2.1 ho.2.2 yz⟩ ?_)
    fun t ⟨tx, ty, tz, kt, ot⟩ => ⟨kt, ot, by simp only [PV]; rw [tx, ty, tz], fun x hx hn => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hL.le _ ho.1, hL.le _ ho.2.1, hL.le _ ho.2.2, hL.le _ ha.1, hL.le _ ha.2.1, hL.le _ ha.2.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨hL.apart _ _ ho.1 ha.1 hoa.1.1, hL.apart _ _ ho.1 ha.2.1 hoa.1.2.1, hL.apart _ _ ho.1 ha.2.2 hoa.1.2.2⟩,
      ⟨hL.apart _ _ ho.2.1 ha.1 hoa.2.1.1, hL.apart _ _ ho.2.1 ha.2.1 hoa.2.1.2.1,
        hL.apart _ _ ho.2.1 ha.2.2 hoa.2.1.2.2⟩,
      ⟨hL.apart _ _ ho.2.2 ha.1 hoa.2.2.1, hL.apart _ _ ho.2.2 ha.2.1 hoa.2.2.2.1,
        hL.apart _ _ ho.2.2 ha.2.2 hoa.2.2.2.2⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    refine (Outs.unch ot).wordsVal (fun w hw => ?_) (by have := hL.le x hx; omega_using [this, nw])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hL.apart x _ hx ho.1 hn.1
    · exact hL.apart x _ hx ho.2.1 hn.2.1
    · exact hL.apart x _ hx ho.2.2 hn.2.2

end

/-! ## The comb's additions and doublings in place -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

theorem slA_lad {x : Nat} (hx : x ∈ ladSlots K.L) : SlA K bAt A x := .inr (.inr (.inr (.inr hx)))

theorem slA_A : ∀ x ∈ [A.x, A.y, A.z], SlA K bAt A x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))

theorem slA_Q (h : HConfigI K C P tbl st hb bAt) : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], SlA K bAt A x := by
  intro x hx
  rw [h.layout.qT] at hx
  exact slA_lad (ladPts_slots K.L x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e]))

theorem slA_R : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], SlA K bAt A x := by
  intro x hx
  exact slA_lad (ladPts_slots K.L x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e]))

/-- The temporaries and `A`. -/
theorem rcbW_A : ∀ x ∈ rcbW K.L.S A, x ∈ ladWs K.L ∨ x ∈ [A.x, A.y, A.z] := by
  intro x hx
  simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e <;> subst e <;> simp [ladWs, rcbW]

theorem ws_sl {x : Nat} (hx : x ∈ ladWs K.L ∨ x ∈ [A.x, A.y, A.z]) : SlA K bAt A x :=
  hx.elim (fun e => slA_lad (ladWs_slots K.L x e)) (slA_A x)

/-- `A`'s slots are none of the ladder's. -/
theorem A_ne_lad (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) {x y : Nat} (hx : x ∈ [A.x, A.y, A.z])
    (hy : y ∈ ladSlots K.L) : x ≠ y := fun e => by
  obtain n3 := h.modulus.n3
  rcases hA.sl x hx y hy with g | g <;> omega_using [g, e, n3]

/-- A slot not among `rcbW S p`: none of a formula's outputs there. -/
theorem notOut {ops : List FOp} {S : RcbSlots} {p : Pt} (hO : ∀ op ∈ ops, op.out ∈ rcbW S p) {x : Nat}
    (hx : x ∉ rcbW S p) : ∀ op ∈ ops, op.out ≠ x := fun op hop e => hx (e ▸ hO op hop)

theorem R_lad {x : Nat} (hx : x ∈ [K.L.R.x, K.L.R.y, K.L.R.z]) : x ∈ ladSlots K.L :=
  ladPts_slots K.L x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])

theorem R_notA (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) {x : Nat}
    (hx : x ∈ [K.L.R.x, K.L.R.y, K.L.R.z]) : x ∉ rcbW K.L.S A := by
  intro hw
  obtain hxl := R_lad hx
  obtain nd := hA.mR.nodup
  simp only [rcbW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hw with e | e | e | e | e | e | e | e | e
  iterate 6 (· subst e; rcases hx with e' | e' | e' <;> simp_all)
  all_goals exact A_ne_lad h hA (x := x) (by rw [e]; simp) hxl rfl

theorem Q_notR (hA : AccOk K bAt A) {x : Nat} (hx : x ∈ [K.Q.x, K.Q.y, K.Q.z]) : x ∉ rcbW K.L.S K.L.R :=
  hA.mR.apart x (by
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])

theorem Q_notA (hA : AccOk K bAt A) {x : Nat} (hx : x ∈ [K.Q.x, K.Q.y, K.Q.z]) : x ∉ rcbW K.L.S A :=
  hA.mA.apart x (by
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

theorem slA_W_A (x : Nat) (hx : x ∈ rcbW K.L.S A) : SlA K bAt A x := ws_sl (rcbW_A x hx)

end

/-! ## A comb's step -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- What a round keeps at every comb: the inputs, `r11 = j`, the registers
and memory but `powClob` and the comb's writes since `s₀`. -/
structure ABaseI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb st bAt : Nat)
    (A : Pt) (s₀ : State) (j : Nat) (s : State) : Prop where
  inp : HCurveInputsI K C tbl base T B hb st bAt s
  r11 : s.gpr .r11 = BitVec.ofNat 32 j
  keep : Rest powClob s₀ s
  unch : Unch base (lwA K A) s₀.mem s.mem

theorem ABaseI.next (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) {base T : Addr} {B : Nat}
    {s₀ s t : State} {j j' : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (I : ABaseI K C tbl base T B hb st bAt A s₀ j s) (k : Rest powClob s t)
    (U : Unch base (lwA K A) s.mem t.mem)
    (g : t.gpr .r11 = BitVec.ofNat 32 j') (sy : t.syms = s.syms) : ABaseI K C tbl base T B hb st bAt A s₀ j' t :=
  ⟨keepA h hA I.inp hd k (by decide) U sy, g, I.keep.trans k, unch_lwA I.unch U⟩

theorem R_ne_Q (hA : AccOk K bAt A) : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ y ∈ [K.Q.x, K.Q.y, K.Q.z], x ≠ y :=
  fun x hx y hy e => Q_notR hA hy (by
    subst e; simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_using [hx])

theorem A_ne_Q (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) :
    ∀ x ∈ [A.x, A.y, A.z], ∀ y ∈ [K.Q.x, K.Q.y, K.Q.z], x ≠ y := fun x hx y hy => by
  obtain sq := slA_Q (A := A) (bAt := bAt) h y hy
  rw [h.layout.qT] at hy
  exact A_ne_lad h hA hx (ladPts_slots K.L y (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; omega_using [hy]))

theorem A_ne3 (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) : A.x ≠ A.y ∧ A.x ≠ A.z ∧ A.y ≠ A.z := by
  obtain n3 := h.modulus.n3
  obtain ⟨xy, xz, yz⟩ := hA.ne
  exact ⟨fun e => by rcases xy with g | g <;> omega_using [g, e, n3],
    fun e => by rcases xz with g | g <;> omega_using [g, e, n3],
    fun e => by rcases yz with g | g <;> omega_using [g, e, n3]⟩

end

end VG.Proof.Weierstrass.Arm.TCombAI
