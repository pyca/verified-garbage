module

public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombHI
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombA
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
formulas run in place (`fprogI_ok`, on the ladder's slots, `b` and `A`), and
`combBI_ok` ends as `combHI_ok` does: `R = [hHi 0]P`.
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
/-! ## The formulas in place, on any slots -/

/-- `jmaddIP`, `dblJMulT` and `jtohIP` on the numbered slots of `ofN`: the
point in place at `6, 7, 8`, the entry at `14, 15, 16`. -/
def jmaddN : List FOp := jmaddIP ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩ ⟨14, 15, 16⟩
def dblN : List FOp := dblJMulT ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩
def tohN : List FOp := jtohIP ⟨9, 10, 0, 1, 2, 3, 4, 5⟩ ⟨6, 7, 8⟩

theorem jmaddN_out : ∀ op ∈ jmaddN, op.out < 9 := by decide
theorem dblN_out : ∀ op ∈ dblN, op.out < 9 := by decide
theorem tohN_out : ∀ op ∈ tohN, op.out < 9 := by decide

theorem jmaddN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps jmaddN e 6, runOps jmaddN e 7, runOps jmaddN e 8) = maddJF (e 6) (e 7) (e 8) (e 14) (e 15) := by
  simp only [jmaddN, jmaddIP, runOps, List.foldl, FOp.run, Fun.update_apply, maddJF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem dblN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps dblN e 6, runOps dblN e 7, runOps dblN e 8) = dblJF (e 6) (e 7) (e 8) := by
  simp only [dblN, dblJMulT, runOps, List.foldl, FOp.run, Fun.update_apply, dblJF, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem tohN_run {F : Type _} [Lean.Grind.CommRing F] (e : Nat → F) :
    (runOps tohN e 6, runOps tohN e 7, runOps tohN e 8) = (e 6 * e 8, e 7, e 8 * e 8 * e 8) := by
  simp only [tohN, jtohIP, runOps, List.foldl, FOp.run, Fun.update_apply, Prod.mk.injEq]
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem runOps_append {F : Type _} [Lean.Grind.CommRing F] (l₁ l₂ : List FOp) (e : Nat → F) :
    runOps (l₁ ++ l₂) e = runOps l₂ (runOps l₁ e) := by
  simp only [runOps, List.foldl_append]

section
variable {F : Type _} [Lean.Grind.CommRing F] {S : RcbSlots} {d q p : Pt}

/-- `p = p + q` in place, by `jmaddIP`, on slots as `RcbApart` has them
(`d` a point it does not read). -/
theorem jmaddIP_runA (h : RcbApart S d q p) (E : Nat → F) :
    (runOps (jmaddIP S p q) E p.x, runOps (jmaddIP S p q) E p.y, runOps (jmaddIP S p q) E p.z) =
      maddJF (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) := by
  have key := runOps_rename (rcbσ S d q p) jmaddN E fun op hop => h.inj (jmaddN_out op hop)
  show (runOps (jmaddN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 6),
      runOps (jmaddN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 7),
      runOps (jmaddN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 8)) =
    maddJF (E (rcbσ S d q p 6)) (E (rcbσ S d q p 7)) (E (rcbσ S d q p 8)) (E (rcbσ S d q p 14))
      (E (rcbσ S d q p 15))
  rw [congrFun key 6, congrFun key 7, congrFun key 8]
  exact jmaddN_run (fun y => E (rcbσ S d q p y))

/-- `p = 2 p` in place, by `dblJMulT`. -/
theorem dbl_runA (h : RcbApart S d q p) (E : Nat → F) :
    (runOps (dblJMulT S p) E p.x, runOps (dblJMulT S p) E p.y, runOps (dblJMulT S p) E p.z) =
      dblJF (E p.x) (E p.y) (E p.z) := by
  have key := runOps_rename (rcbσ S d q p) dblN E fun op hop => h.inj (dblN_out op hop)
  show (runOps (dblN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 6),
      runOps (dblN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 7),
      runOps (dblN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 8)) =
    dblJF (E (rcbσ S d q p 6)) (E (rcbσ S d q p 7)) (E (rcbσ S d q p 8))
  rw [congrFun key 6, congrFun key 7, congrFun key 8]
  exact dblN_run (fun y => E (rcbσ S d q p y))

/-- `p` to homogeneous coordinates in place, by `jtohIP`. -/
theorem toh_runA (h : RcbApart S d q p) (E : Nat → F) :
    (runOps (jtohIP S p) E p.x, runOps (jtohIP S p) E p.y, runOps (jtohIP S p) E p.z) =
      (E p.x * E p.z, E p.y, E p.z * E p.z * E p.z) := by
  have key := runOps_rename (rcbσ S d q p) tohN E fun op hop => h.inj (tohN_out op hop)
  show (runOps (tohN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 6),
      runOps (tohN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 7),
      runOps (tohN.map (FOp.rename (rcbσ S d q p))) E (rcbσ S d q p 8)) =
    (E (rcbσ S d q p 6) * E (rcbσ S d q p 8), E (rcbσ S d q p 7),
      E (rcbσ S d q p 8) * E (rcbσ S d q p 8) * E (rcbσ S d q p 8))
  rw [congrFun key 6, congrFun key 7, congrFun key 8]
  exact tohN_run (fun y => E (rcbσ S d q p y))

theorem jmaddIP_out (S : RcbSlots) (p q : Pt) : ∀ op ∈ jmaddIP S p q, op.out ∈ rcbW S p := by
  intro op hop
  simp only [jmaddIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp [rcbW, FOp.out]

theorem dbl_out (S : RcbSlots) (p : Pt) : ∀ op ∈ dblJMulT S p, op.out ∈ rcbW S p := by
  intro op hop
  simp only [dblJMulT, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> simp [rcbW, FOp.out]

theorem toh_out (S : RcbSlots) (p : Pt) : ∀ op ∈ jtohIP S p, op.out ∈ rcbW S p := by
  intro op hop
  simp only [jtohIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> simp [rcbW, FOp.out]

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

theorem slA_D : ∀ x ∈ [K.L.D.x, K.L.D.y, K.L.D.z], SlA K bAt A x := by
  intro x hx
  exact slA_lad (ladPts_slots K.L x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e]))

/-- The temporaries and `R`: the ladder's slots, which it writes. -/
theorem rcbW_R : ∀ x ∈ rcbW K.L.S K.L.R, x ∈ ladWs K.L := by
  intro x hx
  simp only [rcbW, ladWs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with e | e | e | e | e | e | e | e | e <;> simp [e]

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

theorem ab_notR (hA : AccOk K bAt A) {x : Nat} (hx : x = K.L.S.a ∨ x = K.L.S.b3) : x ∉ rcbW K.L.S K.L.R :=
  hA.dR.apart x (by rcases hx with e | e <;> simp [rcbR, e])

theorem ab_notA (hA : AccOk K bAt A) {x : Nat} (hx : x = K.L.S.a ∨ x = K.L.S.b3) : x ∉ rcbW K.L.S A :=
  hA.dA.apart x (by rcases hx with e | e <;> simp [rcbR, e])

theorem b_notR (h : HConfigI K C P tbl st hb bAt) : bAt ∉ rcbW K.L.S K.L.R := fun hw => by
  obtain n3 := h.modulus.n3
  rcases h.bSlots _ (ladWs_slots K.L _ (rcbW_R _ hw)) with g | g <;> omega_using [g, n3]

theorem b_notA (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) : bAt ∉ rcbW K.L.S A := fun hw => by
  obtain n3 := h.modulus.n3
  rcases rcbW_A _ hw with e | e
  · rcases h.bSlots _ (ladWs_slots K.L _ e) with g | g <;> omega_using [g, n3]
  · rcases hA.b _ e with g | g <;> omega_using [g, n3]

theorem A_notR' (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) {x : Nat} (hx : x ∈ [A.x, A.y, A.z]) :
    x ∉ rcbW K.L.S K.L.R := fun hw => A_ne_lad h hA hx (ladWs_slots K.L x (rcbW_R x hw)) rfl

end


section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

theorem jmaddIP_slots (S : RcbSlots) (p q : Pt) :
    ∀ op ∈ jmaddIP S p q, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p ∨ x = q.x ∨ x = q.y := by
  intro op hop x hx
  simp only [jmaddIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

theorem dbl_slots (S : RcbSlots) (p : Pt) : ∀ op ∈ dblJMulT S p, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p := by
  intro op hop x hx
  simp only [dblJMulT, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

theorem toh_slots (S : RcbSlots) (p : Pt) : ∀ op ∈ jtohIP S p, ∀ x ∈ op.out :: op.ins, x ∈ rcbW S p := by
  intro op hop x hx
  simp only [jtohIP, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with e | e | e <;> subst e <;> simp [rcbW]

theorem readsOk_appI : ∀ (a b : List FOp) (V : List Nat), readsOk a V = true →
    readsOk b (validAfter a V) = true → readsOk (a ++ b) V = true
  | [], _, _, _, hb => hb
  | op :: a, b, V, ha, hb => by
    simp only [readsOk, Bool.and_eq_true] at ha
    simp only [List.cons_append, readsOk, Bool.and_eq_true]
    exact ⟨ha.1, readsOk_appI a b _ ha.2 hb⟩

theorem slA_W_R (x : Nat) (hx : x ∈ rcbW K.L.S K.L.R) : SlA K bAt A x :=
  slA_lad (ladWs_slots K.L x (rcbW_R x hx))

theorem slA_W_A (x : Nat) (hx : x ∈ rcbW K.L.S A) : SlA K bAt A x := ws_sl (rcbW_A x hx)

/-- `R = R + Q` in place by the incomplete Jacobian mixed addition. -/
theorem jmaddRI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) (ha3 : AM3 C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X E : Point C}
    (hX : onCurve C X = true) (hE : onCurve C E = true) (jr : JAt K C base s K.L.R X) (qa : QAt K C base s E)
    (hX0 : X ≠ .infinity) (hne : X ≠ E) :
    WP isa (fprog K.F (jmaddIP K.L.S K.L.R K.Q) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PV K t.mem base A = PV K s.mem base A ∧
      JAt K C base t K.L.R (Spec.Weierstrass.add X E) := by
  refine WP.mono (fprogI_ok h hA iv _ [K.L.R.x, K.L.R.y, K.L.R.z, K.Q.x, K.Q.y]
    (fun op hop x hx => ?_) (fun x hx => ?_) (by simp [jmaddIP, readsOk, FOp.ins, FOp.out])
    (fun op hop => .inl (rcbW_R _ (jmaddIP_out _ _ _ op hop))) (fun x hx => ?_))
    fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
      PV.of_words fun x hx => ft x (slA_Q h x hx) (notOut (jmaddIP_out _ _ _) (Q_notR hA hx)),
      PV.of_words fun x hx => ft x (slA_A x hx) (notOut (jmaddIP_out _ _ _) (A_notR' h hA hx)), ?_⟩
  · rcases jmaddIP_slots _ _ _ op hop x hx with e | e | e
    · exact slA_W_R x e
    · exact slA_Q h x (by simp [e])
    · exact slA_Q h x (by simp [e])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e
    · exact slA_R x (by simp [e])
    · exact slA_R x (by simp [e])
    · exact slA_R x (by simp [e])
    · exact slA_Q h x (by simp [e])
    · exact slA_Q h x (by simp [e])
  · obtain lr := jr.1
    obtain lq := qa.1.1
    simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lr lq hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [lr.1, lr.2.1, lr.2.2, lq.1, lq.2.1]
  · obtain vR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (jmaddIP K.L.S K.L.R K.Q) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])))
    refine ⟨fun x hx => (vR x hx).1, ?_⟩
    rw [(vR _ (by simp)).2, (vR _ (by simp)).2, (vR _ (by simp)).2]
    obtain r := jmaddIP_runA hA.mR (tmv C K.L.M.n base s)
    rw [Prod.mk.injEq, Prod.mk.injEq] at r
    rw [r.1, r.2.1, r.2.2]
    obtain eE := entry_affine hC qa.2.2 qa.1.2
    subst eE
    exact InvJ.madd hC ha3 hX hE jr.2 (invJ_z_ne jr.2 hX0) hne

/-- `A = A + Q` in place by the incomplete Jacobian mixed addition. -/
theorem jmaddAI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) (ha3 : AM3 C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X E : Point C}
    (hX : onCurve C X = true) (hE : onCurve C E = true) (ja : JAt K C base s A X) (qa : QAt K C base s E)
    (hX0 : X ≠ .infinity) (hne : X ≠ E) :
    WP isa (fprog K.F (jmaddIP K.L.S A K.Q) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧ PV K t.mem base K.L.R = PV K s.mem base K.L.R ∧
      JAt K C base t A (Spec.Weierstrass.add X E) := by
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
  · obtain la := ja.1
    obtain lq := qa.1.1
    simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at la lq hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [la.1, la.2.1, la.2.2, lq.1, lq.2.1]
  · obtain vA : ∀ x ∈ [A.x, A.y, A.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (jmaddIP K.L.S A K.Q) (tmv C K.L.M.n base s) x := fun x hx =>
      vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])))
    refine ⟨fun x hx => (vA x hx).1, ?_⟩
    rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
    obtain r := jmaddIP_runA hA.mA (tmv C K.L.M.n base s)
    rw [Prod.mk.injEq, Prod.mk.injEq] at r
    rw [r.1, r.2.1, r.2.2]
    obtain eE := entry_affine hC qa.2.2 qa.1.2
    subst eE
    exact InvJ.madd hC ha3 hX hE ja.2 (invJ_z_ne ja.2 hX0) hne

end


section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- `A = 2 A` and `R = 2 R` in place. -/
theorem dblI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) (ha3 : AM3 C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X Y : Point C}
    (hX : onCurve C X = true) (hY : onCurve C Y = true) (ja : JAt K C base s A X) (jr : JAt K C base s K.L.R Y) :
    WP isa (fprog K.F (dblJMulT K.L.S A ++ dblJMulT K.L.S K.L.R) K.u) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      PV K t.mem base K.Q = PV K s.mem base K.Q ∧
      JAt K C base t A (Spec.Weierstrass.add X X) ∧ JAt K C base t K.L.R (Spec.Weierstrass.add Y Y) := by
  obtain oA := dbl_out K.L.S A
  obtain oR := dbl_out K.L.S K.L.R
  refine WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z, K.L.R.x, K.L.R.y, K.L.R.z]
    (fun op hop x hx => ?_) (fun x hx => ?_)
    (readsOk_appI _ _ _ (by simp [dblJMulT, readsOk, FOp.ins, FOp.out])
      (readsOk_mono (by simp [dblJMulT, readsOk, FOp.ins, FOp.out] : readsOk (dblJMulT K.L.S K.L.R)
        [K.L.R.x, K.L.R.y, K.L.R.z] = true) fun x hx => (mem_validAfter _ _).mpr (.inl (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e]))))
    (fun op hop => ?_) (fun x hx => ?_))
    fun t ⟨kt, ut, vt, ft⟩ => ⟨kt, ut,
      PV.of_words fun x hx => ft x (slA_Q h x hx) fun op hop => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hop with hop | hop
    · exact slA_W_A x (dbl_slots _ _ op hop x hx)
    · exact slA_W_R x (dbl_slots _ _ op hop x hx)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e | e
    iterate 3 (· exact slA_A x (by simp [e]))
    all_goals exact slA_R x (by simp [e])
  · rcases List.mem_append.mp hop with hop | hop
    · exact rcbW_A _ (oA op hop)
    · exact .inl (rcbW_R _ (oR op hop))
  · obtain la := ja.1
    obtain lr := jr.1
    simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at la lr hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [la.1, la.2.1, la.2.2, lr.1, lr.2.1, lr.2.2]
  · rcases List.mem_append.mp hop with hop | hop
    · exact notOut oA (Q_notA hA hx) op hop
    · exact notOut oR (Q_notR hA hx) op hop
  · -- `A`: the first doubling's, which the second keeps.
    obtain vA : ∀ x ∈ [A.x, A.y, A.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps (dblJMulT K.L.S A) (tmv C K.L.M.n base s) x := fun x hx => by
      obtain ⟨l, v⟩ := vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])))
      rw [runOps_append, runOps_of_not_out _ _ (notOut oR (A_notR' h hA hx))] at v
      exact ⟨l, v⟩
    refine ⟨fun x hx => (vA x hx).1, ?_⟩
    rw [(vA _ (by simp)).2, (vA _ (by simp)).2, (vA _ (by simp)).2]
    exact InvJ.dbl' hC ha3 hX ja.2 (dbl_runA hA.dA _)
  · obtain vR : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x =
          runOps (dblJMulT K.L.S K.L.R) (runOps (dblJMulT K.L.S A) (tmv C K.L.M.n base s)) x := fun x hx => by
      obtain ⟨l, v⟩ := vt x ((mem_validAfter _ _).mpr (.inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])))
      rw [runOps_append] at v
      exact ⟨l, v⟩
    refine ⟨fun x hx => (vR x hx).1, ?_⟩
    rw [(vR _ (by simp)).2, (vR _ (by simp)).2, (vR _ (by simp)).2]
    refine InvJ.dbl' hC ha3 hY ?_ (dbl_runA hA.dR _)
    rw [runOps_of_not_out _ _ (notOut oA (R_notA h hA (by simp))),
      runOps_of_not_out _ _ (notOut oA (R_notA h hA (by simp))),
      runOps_of_not_out _ _ (notOut oA (R_notA h hA (by simp)))]
    exact jr.2

theorem formSI_apart (hA : AccOk K bAt A) (f : CombForm) : RcbApart (K.formSI f bAt) A K.L.R K.L.D := by
  cases f
  · exact hA.sg
  · exact hA.s3
  · exact hA.sg

end


section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- The end: `A` and `R` to homogeneous coordinates in place, `D = A + R` by
the form's complete addition, then `R = D`. -/
theorem sumI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X Y : Point C}
    (hX : onCurve C X = true) (hY : onCurve C Y = true) (ja : JAt K C base s A X) (jr : JAt K C base s K.L.R Y)
    (hX0 : X ≠ .infinity) (hY0 : Y ≠ .infinity) :
    WP isa (.seq (fprog K.F (jtohIP K.L.S A ++ jtohIP K.L.S K.L.R ++
        (CombForm.ofA C.p C.a).ops false (K.formSI (CombForm.ofA C.p C.a) bAt) A K.L.R K.L.D) K.u)
      (.block (copyPt K.L.M.n K.L.R K.L.D))) s fun t =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
      HAt K C base t K.L.R (Spec.Weierstrass.add X Y) := by
  generalize hf : CombForm.ofA C.p C.a = f
  generalize hS' : K.formSI f bAt = S'
  obtain hp : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain ap : RcbApart S' A K.L.R K.L.D := hS' ▸ formSI_apart hA f
  obtain sa : S'.a = K.L.S.a := by rw [← hS']; exact formSI_a K _ _
  obtain sW : rcbW S' K.L.D = rcbW K.L.S K.L.D := by rw [← hS']; exact formSI_W K _ _ _
  obtain sb : S'.b3 = bAt ∨ S'.b3 = K.L.S.b3 := by rw [← hS']; exact formSI_b3 K _ _
  obtain cB := iv.coeffB
  rw [hf, hS'] at cB
  obtain cA := iv.coeffA
  obtain oA := toh_out K.L.S A
  obtain oR := toh_out K.L.S K.L.R
  obtain hN := formN_ok f false
  obtain oS : ∀ op ∈ f.ops false S' A K.L.R K.L.D, op.out ∈ rcbW K.L.S K.L.D := by
    rw [ops_eq, ← sW]; exact ofN_out hN
  obtain dW : ∀ x ∈ rcbW K.L.S K.L.D, x ∈ ladWs K.L := fun x hx =>
    by simp only [ladWs, List.mem_append]; exact .inl (.inr hx)
  obtain bSl : SlA K bAt A S'.b3 := by
    rcases sb with e | e <;> rw [e]
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact slA_lad (ladR_slots K.L _ (by simp [ladR, ladRo]))
  obtain aSl : SlA K bAt A S'.a := by rw [sa]; exact slA_lad (ladR_slots K.L _ (by simp [ladR, ladRo]))
  -- `a` and `b` are none of the conversions' writes.
  obtain abA : ∀ x, (x = S'.a ∨ x = S'.b3) → x ∉ rcbW K.L.S A := by
    intro x hx
    rcases hx with rfl | rfl
    · rw [sa]; exact ab_notA hA (.inl rfl)
    · rcases sb with e | e <;> rw [e]
      · exact b_notA h hA
      · exact ab_notA hA (.inr rfl)
  obtain abR : ∀ x, (x = S'.a ∨ x = S'.b3) → x ∉ rcbW K.L.S K.L.R := by
    intro x hx
    rcases hx with rfl | rfl
    · rw [sa]; exact ab_notR hA (.inl rfl)
    · rcases sb with e | e <;> rw [e]
      · exact b_notR h
      · exact ab_notR hA (.inr rfl)
  obtain lb : wordsVal s.mem base S'.b3 K.L.M.n < C.p := by rw [cB]; exact Nat.mod_lt _ hp
  obtain la : wordsVal s.mem base S'.a K.L.M.n < C.p := by rw [sa, cA]; exact Nat.mod_lt _ hp
  obtain hV : ∀ x ∈ [A.x, A.y, A.z, K.L.R.x, K.L.R.y, K.L.R.z, S'.a, S'.b3], SlA K bAt A x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e | e | e | e
    iterate 3 (· exact slA_A x (by simp [e]))
    iterate 3 (· exact slA_R x (by simp [e]))
    · rw [e]; exact aSl
    · rw [e]; exact bSl
  refine WP.seq (WP.mono (fprogI_ok h hA iv _ [A.x, A.y, A.z, K.L.R.x, K.L.R.y, K.L.R.z, S'.a, S'.b3]
    (fun op hop x hx => ?_) hV ?_ (fun op hop => ?_) (fun x hx => ?_)) fun v ⟨kv, uv, vv, _⟩ => ?_)
  · rcases List.mem_append.mp hop with hop | hop
    · rcases List.mem_append.mp hop with hop | hop
      · exact slA_W_A x (toh_slots _ _ op hop x hx)
      · exact slA_W_R x (toh_slots _ _ op hop x hx)
    · rw [ops_eq] at hop
      obtain hx' := ofN_slots op hop x hx
      rw [sW] at hx'
      rcases List.mem_append.mp hx' with hx' | hx'
      · exact slA_lad (ladWs_slots K.L x (dW x hx'))
      · exact hV x (by simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx' ⊢; omega_using [hx'])
  · refine readsOk_appI _ _ _ (readsOk_appI _ _ _ (by simp [jtohIP, readsOk, FOp.ins, FOp.out]) ?_) ?_
    · exact readsOk_mono (by simp [jtohIP, readsOk, FOp.ins, FOp.out] : readsOk (jtohIP K.L.S K.L.R)
        [K.L.R.x, K.L.R.y, K.L.R.z] = true) fun x hx => (mem_validAfter _ _).mpr (.inl (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_using [hx]))
    · rw [ops_eq]
      refine readsOk_mono (ofN_readsOk hN S' A K.L.R K.L.D) fun x hx => (mem_validAfter _ _).mpr (.inl ?_)
      exact (by simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_using [hx])
  · rcases List.mem_append.mp hop with hop | hop
    · rcases List.mem_append.mp hop with hop | hop
      · exact rcbW_A _ (oA op hop)
      · exact .inl (rcbW_R _ (oR op hop))
    · exact .inl (dW _ (oS op hop))
  · obtain la' := ja.1
    obtain lr := jr.1
    simp only [PLt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at la' lr hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [la'.1, la'.2.1, la'.2.2, lr.1, lr.2.1, lr.2.2, la, lb]
  -- The sum in `D`.
  obtain hD : ∀ x ∈ [K.L.D.x, K.L.D.y, K.L.D.z], wordsVal v.mem base x K.L.M.n < C.p ∧
      tmv C K.L.M.n base v x = runOps (f.ops false S' A K.L.R K.L.D)
        (runOps (jtohIP K.L.S K.L.R) (runOps (jtohIP K.L.S A) (tmv C K.L.M.n base s))) x := fun x hx => by
    obtain ⟨l, e⟩ := vv x ((mem_validAfter _ _).mpr (.inr (by
      rw [List.map_append]
      refine List.mem_append_right _ ?_
      rw [ops_eq]; exact ofN_out_mem hN hx)))
    rw [runOps_append, runOps_append] at e
    exact ⟨l, e⟩
  obtain sumD : Rep C (tmv C K.L.M.n base v K.L.D.x) (tmv C K.L.M.n base v K.L.D.y)
      (tmv C K.L.M.n base v K.L.D.z) (Spec.Weierstrass.add X Y) := by
    rw [(hD _ (by simp)).2, (hD _ (by simp)).2, (hD _ (by simp)).2, ops_eq]
    generalize hE : tmv C K.L.M.n base s = E
    obtain jA := ja.2
    obtain jR := jr.2
    rw [hE] at jA jR
    obtain tA := toh_runA hA.dA E
    rw [Prod.mk.injEq, Prod.mk.injEq] at tA
    obtain tR := toh_runA hA.dR (runOps (jtohIP K.L.S A) E)
    rw [Prod.mk.injEq, Prod.mk.injEq] at tR
    obtain kRA : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], runOps (jtohIP K.L.S A) E x = E x := fun x hx =>
      runOps_of_not_out _ _ (notOut oA (R_notA h hA hx))
    rw [kRA _ (by simp), kRA _ (by simp), kRA _ (by simp)] at tR
    obtain kAR : ∀ x ∈ [A.x, A.y, A.z], runOps (jtohIP K.L.S K.L.R) (runOps (jtohIP K.L.S A) E) x =
        runOps (jtohIP K.L.S A) E x := fun x hx => runOps_of_not_out _ _ (notOut oR (A_notR' h hA hx))
    obtain kab : ∀ x, (x = S'.a ∨ x = S'.b3) →
        runOps (jtohIP K.L.S K.L.R) (runOps (jtohIP K.L.S A) E) x = E x := fun x hx => by
      rw [runOps_of_not_out _ _ (notOut oR (abR x hx)), runOps_of_not_out _ _ (notOut oA (abA x hx))]
    generalize hE2 : runOps (jtohIP K.L.S K.L.R) (runOps (jtohIP K.L.S A) E) = E2 at kAR kab tR
    rw [show K.L.D.x = rcbσ S' A K.L.R K.L.D 6 from rfl, show K.L.D.y = rcbσ S' A K.L.R K.L.D 7 from rfl,
      show K.L.D.z = rcbσ S' A K.L.R K.L.D 8 from rfl, ofN_run hN ap, ofN_run hN ap, ofN_run hN ap]
    refine formN_rep (e := fun y => E2 (rcbσ S' A K.L.R K.L.D y)) hC (by rw [← hf]; exact formOk_ofA C)
      hX hY ?_ ?_ (fun e => absurd e (by decide)) ?_ ?_
    · show E2 S'.a = _
      rw [kab _ (.inl rfl), ← hE, sa]
      show toM _ _ _ = _
      rw [cA, toM_mont h.unit]
    · show E2 S'.b3 = _
      rw [kab _ (.inr rfl), ← hE]
      show toM _ _ _ = _
      rw [cB, toM_mont h.unit]
    · show Rep C (E2 A.x) (E2 A.y) (E2 A.z) X
      rw [kAR _ (by simp), kAR _ (by simp), kAR _ (by simp), tA.1, tA.2.1, tA.2.2]
      exact invJ_rep jA hX0
    · show Rep C (E2 K.L.R.x) (E2 K.L.R.y) (E2 K.L.R.z) Y
      rw [tR.1, tR.2.1, tR.2.2]
      exact invJ_rep jR hY0
  -- `R = D`.
  obtain hsv : Scr v base 4096 := iv.scr.of_rest kv (by decide)
  obtain ⟨rxy, rxz, ryz⟩ := h.layout.lad.rne
  refine WP.mono (copyI_ok h hA hsv (o := K.L.R) (a := K.L.D) slA_R slA_D ⟨rxy, rxz, ryz⟩
    (fun x hx y hy e => h.layout.lad.rdt x hx (by
      subst e; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; omega_using [hy])))
    fun t ⟨kt, ot, ct, _⟩ => ⟨kv.trans (kt.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob,
      VG.Proof.Mont.Arm.clob])), unch_lwA uv ((Outs.unch ot).mono fun w hw =>
        List.mem_append_left _ (List.mem_append_left _ (mem_ladW_R w hw))),
      HAt.congr (p' := K.L.D) ct ⟨fun x hx => (hD x hx).1, sumD⟩⟩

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

/-- Before comb `c` of round `i`: `A` holds `[2 hAccJ (i + 1) + hPre i c]P`
(once there is one), `R` the tops' `[2 hAccT (i + 1)]P` (below round
`st - 1`), and after round `i`'s top comb `[2 hAccT (i + 1) + hDig (J - 1) i]P`;
`Q` an affine entry after comb `0`. -/
def BInvI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (A : Pt) (s₀ : State) (i c : Nat) (s : State) : Prop :=
  ABaseI K C tbl base T B hb st bAt A s₀ (TCombCfg.hctr c i) s ∧
  ((1 ≤ c ∨ i + 1 < st) → JAt K C base s A
    (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min c (K.J - 1))) P)) ∧
  ((i + 1 < st ∨ c = K.J) → JAt K C base s K.L.R
    (zmul (2 * hAccT B K.w st K.J (i + 1) + (if c = K.J then hDig B K.w st (K.J - 1) i else 0)) P)) ∧
  (1 ≤ c → QOk K C base s)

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

/-- The top comb: `R` is loaded with the entry in round `st - 1`, and else
the entry added to it in place. -/
theorem topBI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) (hS : HSafe C K.J K.w st)
    {w : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (iw : HCurveInputsI K C tbl base T B hb st bAt w)
    (gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr (K.J - 1) i))
    (qa : QAt K C base w (zmul (hDig B K.w st (K.J - 1) i) P))
    (jr : i + 1 < st → JAt K C base w K.L.R (zmul (2 * hAccT B K.w st K.J (i + 1)) P)) :
    WP isa (.seq (.block (hIs (K.J - 1) (st - 1))) (.ite .eq (.block (copyPt K.L.M.n K.L.R K.Q))
      (fprog K.F (jmaddIP K.L.S K.L.R K.Q) K.u))) w
      fun a => Rest VG.Proof.Weierstrass.Arm.Mont.callClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧
        PV K a.mem base A = PV K w.mem base A ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a K.L.R (zmul (2 * hAccT B K.w st K.J (i + 1) + hDig B K.w st (K.J - 1) i) P) := by
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain hP := h.hamb.onP
  refine WP.seq (WP.mono_syms (hIs_ok h.encRound h.encLast (by unfold TCombCfg.hctr; omega_using [hJ8, hs10, hi])
    (by unfold TCombCfg.hctr; omega_using [hJ8, hs10, hi]) gw) fun w₂ ⟨z₂, k₂⟩ sy₂ => ?_)
  obtain m₂ : w₂.mem = w.mem := k₂.mem
  obtain iw₂ := keepA h hA iw hd k₂.keep (by decide) (by rw [m₂]; exact Unch.refl _ _ _) sy₂
  obtain e₂ : ∀ p, PV K w₂.mem base p = PV K w.mem base p := fun p => by rw [m₂]
  obtain back : ∀ a : State, Rest VG.Proof.Weierstrass.Arm.Mont.callClob w₂ a → Unch base (lwA K A) w₂.mem a.mem →
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob w a ∧ Unch base (lwA K A) w.mem a.mem := fun a ka ua =>
    ⟨(k₂.keep.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])).trans ka,
      by rw [← m₂]; exact ua⟩
  by_cases hl : i = st - 1
  · apply WP.ite true (by change some w₂.z = some true; rw [z₂, decide_eq_true (by rw [hl])])
    · intro _
      obtain ⟨rxy, rxz, ryz⟩ := h.layout.lad.rne
      refine WP.mono (copyI_ok h hA iw₂.scr (o := K.L.R) (a := K.Q) slA_R (slA_Q h) ⟨rxy, rxz, ryz⟩ (R_ne_Q hA))
        fun a ⟨ka, oa, ca, kp⟩ =>
        ⟨(back a (ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))
            ((Outs.unch oa).mono fun w hw => List.mem_append_left _ (List.mem_append_left _ (mem_ladW_R w hw)))).1,
          (back a (ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))
            ((Outs.unch oa).mono fun w hw => List.mem_append_left _ (List.mem_append_left _ (mem_ladW_R w hw)))).2,
          (PV.of_words fun x hx => kp x (slA_A x hx) fun hr =>
            A_ne_lad h hA hx (R_lad hr) rfl).trans (e₂ _),
          (PV.of_words fun x hx => kp x (slA_Q h x hx) fun hr => R_ne_Q hA x hr x hx rfl).trans (e₂ _), ?_⟩
      rw [show i + 1 = st by omega_using [hl, hi], hAccT_top, Int.mul_zero, Int.zero_add]
      exact (qa.congr (e₂ _)).jat.congr ca
    · intro e; cases e
  · apply WP.ite false (by
      change some w₂.z = some false
      rw [z₂, decide_eq_false fun e => hl (by unfold TCombCfg.hctr at e; omega_using [e, hJ8])])
    · intro e; cases e
    · intro _
      have hi1 : i + 1 < st := by omega_using [hl, hi]
      have hJ2 := h.J2
      obtain ⟨hne, -, hT0⟩ := hamb_top_ne hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd (t := K.w) (s := st)
        (nc := K.J) h.st1 (by have := h.w2; omega_using [this])
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) hi B
      refine WP.mono (jmaddRI_ok h hA hC hS.am3 iw₂ (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
        ((jr hi1).congr (e₂ _)) (qa.congr (e₂ _)) (hT0 hi1) hne)
        fun a ⟨ka, ua, qa', pa, ra⟩ =>
        ⟨(back a ka ua).1, (back a ka ua).2, pa.trans (e₂ _), qa'.trans (e₂ _), ?_⟩
      rw [← hC.add_zmul hP]; exact ra

/-- A comb below the top: `A` is loaded with the entry at round `st - 1`'s
comb `0`, and else the entry added to it in place. -/
theorem lowBI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) (hS : HSafe C K.J K.w st)
    {w : State} {base T : Addr} {B i c : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (hc : c + 1 < K.J) (iw : HCurveInputsI K C tbl base T B hb st bAt w)
    (gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (qa : QAt K C base w (zmul (hDig B K.w st c i) P))
    (jp : (1 ≤ c ∨ i + 1 < st) →
      JAt K C base w A (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i c) P)) :
    WP isa (.seq (.block (hIs 0 (st - 1))) (.ite .eq (.block (copyPt K.L.M.n A K.Q))
      (fprog K.F (jmaddIP K.L.S A K.Q) K.u))) w
      fun a => Rest VG.Proof.Weierstrass.Arm.Mont.callClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧
        PV K a.mem base K.L.R = PV K w.mem base K.L.R ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a A (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (c + 1)) P) := by
  have hJ8 := h.J8
  have hs10 := h.st10
  obtain hP := h.hamb.onP
  refine WP.seq (WP.mono_syms (hIs_ok (c := 0) h.encRound (by decide)
    (by unfold TCombCfg.hctr; omega_using [hJ8, hs10, hi, hc]) (by unfold TCombCfg.hctr; omega_using [hs10])
    gw) fun w₂ ⟨z₂, k₂⟩ sy₂ => ?_)
  obtain m₂ : w₂.mem = w.mem := k₂.mem
  obtain iw₂ := keepA h hA iw hd k₂.keep (by decide) (by rw [m₂]; exact Unch.refl _ _ _) sy₂
  obtain e₂ : ∀ p, PV K w₂.mem base p = PV K w.mem base p := fun p => by rw [m₂]
  obtain back : ∀ a : State, Rest VG.Proof.Weierstrass.Arm.Mont.callClob w₂ a → Unch base (lwA K A) w₂.mem a.mem →
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob w a ∧ Unch base (lwA K A) w.mem a.mem := fun a ka ua =>
    ⟨(k₂.keep.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob])).trans ka,
      by rw [← m₂]; exact ua⟩
  by_cases hl : c = 0 ∧ i = st - 1
  · obtain ⟨rfl, hl⟩ := hl
    apply WP.ite true (by change some w₂.z = some true; rw [z₂, decide_eq_true (by rw [hl])])
    · intro _
      obtain uA : ∀ w ∈ [(A.x, 8 * K.L.M.n), (A.y, 8 * K.L.M.n), (A.z, 8 * K.L.M.n)], w ∈ lwA K A :=
        fun w hw => List.mem_append_right _ hw
      refine WP.mono (copyI_ok h hA iw₂.scr (o := A) (a := K.Q) slA_A (slA_Q h) (A_ne3 h hA) (A_ne_Q h hA))
        fun a ⟨ka, oa, ca, kp⟩ =>
        ⟨(back a (ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))
            ((Outs.unch oa).mono uA)).1,
          (back a (ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, VG.Proof.Mont.Arm.clob]))
            ((Outs.unch oa).mono uA)).2,
          (PV.of_words fun x hx => kp x (slA_R x hx) fun ha => A_ne_lad h hA ha (R_lad hx) rfl).trans (e₂ _),
          (PV.of_words fun x hx => kp x (slA_Q h x hx) fun ha => A_ne_Q h hA x ha x hx rfl).trans (e₂ _), ?_⟩
      rw [show i + 1 = st by omega_using [hl, hi], hAccJ_top, Int.mul_zero, Int.zero_add,
        show hPre B K.w st i (0 + 1) = hDig B K.w st 0 i by simp [hPre, isum]]
      exact (qa.congr (e₂ _)).jat.congr ca
    · intro e; cases e
  · apply WP.ite false (by
      change some w₂.z = some false
      rw [z₂, decide_eq_false fun e => hl (by unfold TCombCfg.hctr at e; omega_using [e, hJ8, hc])])
    · intro e; cases e
    · intro _
      have hJ2 := h.J2
      obtain hg : 1 ≤ c ∨ i + 1 < st := by
        by_cases h0 : c = 0
        · exact .inr (by omega_using [hl, h0, hi])
        · exact .inl (by omega_using [h0])
      obtain ⟨hne, -, hA0⟩ := hamb_acc_ne (t := K.w) (s := st) (nc := K.J) hC hP h.hamb.dbl hS.nG hS.n0
        hS.cop hS.odd h.st1 (by have := h.w2; omega_using [this]) hJ2 hS.bound hi hc B
      refine WP.mono (jmaddAI_ok h hA hC hS.am3 iw₂ (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
        ((jp hg).congr (e₂ _)) (qa.congr (e₂ _)) (hA0 hg) hne) fun a ⟨ka, ua, qa', ra, pa⟩ =>
        ⟨(back a ka ua).1, (back a ka ua).2, ra.trans (e₂ _), qa'.trans (e₂ _), ?_⟩
      rw [hPre_succ, ← Int.add_assoc, ← hC.add_zmul hP]
      exact pa

end


section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- Comb `c` of round `i`: its entry, then the branch, then the counter. -/
theorem stepBI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) (hS : HSafe C K.J K.w st)
    {s₀ s : State} {base T : Addr} {B i c : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (hc : c < K.J) (I : BInvI K C P tbl base T B hb st bAt A s₀ i c s) :
    WP isa (K.stepBI hb st A) s fun t =>
      BInvI K C P tbl base T B hb st bAt A s₀ i (c + 1) t ∧ t.z = decide (c + 1 = K.J) := by
  apply WP.of_syms
  unfold TCombCfg.stepBI
  obtain ⟨Ib, Ip, Ir, -⟩ := I
  have hJ8 := h.J8
  have hJ2 := h.J2
  have hs10 := h.st10
  obtain hc8 : c < 256 := by omega_using [hc, hJ8]
  obtain hi10 : i < 1024 := by omega_using [hi, hs10]
  refine WP.seq (WP.mono_syms (hentryF_ok K h hC Ib.inp hi hc Ib.r11 hd)
    fun v ⟨kv, ov, rv, lv, pv, zv⟩ syv => ?_)
  obtain gv : v.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kv.gpr .r11 (by decide), Ib.r11]
  obtain iv := keepA h hA Ib.inp hd kv (by decide) (unch_lwA_of ov) syv
  obtain erv : PV K v.mem base K.L.R = PV K s.mem base K.L.R := PV.of_words rv
  obtain eav : PV K v.mem base A = PV K s.mem base A := PV.of_words fun x hx => by
    obtain hle := hA.le x hx
    have own := h.layout.wk.le
    have nw := Ib.inp.scr.nowrap
    exact ov.wordsVal (hA.wx x hx) (by omega_using [hle, own, nw])
  refine WP.seq (WP.mono_syms (hcIs_ok hc8 (by omega_using [hJ8]) h.encLast gv) fun w ⟨zw, kw⟩ syw => ?_)
  obtain mw : w.mem = v.mem := kw.mem
  obtain iw := keepA h hA iv hd kw.keep (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [kw.keep.gpr .r11 (by decide), gv]
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (hDig B K.w st c i) P) :=
    QAt.congr (s := v) (ewv _) ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain branch : WP isa (.ite .eq
      (.seq (.block (hIs (K.J - 1) (st - 1))) (.ite .eq (.block (copyPt K.L.M.n K.L.R K.Q))
        (fprog K.F (jmaddIP K.L.S K.L.R K.Q) K.u)))
      (.seq (.block (hIs 0 (st - 1))) (.ite .eq (.block (copyPt K.L.M.n A K.Q))
        (fprog K.F (jmaddIP K.L.S A K.Q) K.u)))) w fun a =>
      Rest VG.Proof.Weierstrass.Arm.Mont.callClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧
      PV K a.mem base K.Q = PV K w.mem base K.Q ∧
      ((1 ≤ c + 1 ∨ i + 1 < st) → JAt K C base a A
        (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min (c + 1) (K.J - 1))) P)) ∧
      ((i + 1 < st ∨ c + 1 = K.J) → JAt K C base a K.L.R
        (zmul (2 * hAccT B K.w st K.J (i + 1) +
          (if c + 1 = K.J then hDig B K.w st (K.J - 1) i else 0)) P)) := by
    by_cases ht : c = K.J - 1
    · apply WP.ite true (by change some w.z = some true; rw [zw, decide_eq_true ht])
      · intro _
        rw [ht] at gw qw
        refine WP.mono (topBI_ok h hA hC hS hd hi iw gw qw fun hi1 => ?_) fun a ⟨ka, ua, pa, qa, ra⟩ =>
          ⟨ka, ua, qa, fun _ => ?_, fun _ => ?_⟩
        · obtain j := Ir (.inl hi1)
          rw [ite_eq_right (by omega_using [ht, hJ2]), Int.add_zero] at j
          exact j.congr ((ewv _).trans erv)
        · obtain j := Ip (.inl (by omega_using [ht, hJ2]))
          rw [show min (c + 1) (K.J - 1) = min c (K.J - 1) by omega_using [ht, hJ2]]
          exact j.congr (pa.trans ((ewv _).trans eav))
        · rw [ite_eq_left (by omega_using [ht, hJ2])]
          exact ra
      · intro e; cases e
    · apply WP.ite false (by change some w.z = some false; rw [zw, decide_eq_false ht])
      · intro e; cases e
      · intro _
        refine WP.mono (lowBI_ok h hA hC hS hd hi (by omega_using [ht, hc]) iw gw qw fun hg => ?_)
          fun a ⟨ka, ua, ra, qa, pa⟩ => ⟨ka, ua, qa, fun _ => ?_, fun hg => ?_⟩
        · obtain j := Ip hg
          rw [show min c (K.J - 1) = c by omega_using [ht, hc]] at j
          exact j.congr ((ewv _).trans eav)
        · rw [show min (c + 1) (K.J - 1) = c + 1 by omega_using [ht, hc]]; exact pa
        · obtain hi1 : i + 1 < st := hg.resolve_right (by omega_using [ht, hc])
          obtain j := Ir (.inl hi1)
          rw [ite_eq_right (by omega_using [hc])] at j
          rw [ite_eq_right (by omega_using [ht, hc])]
          exact j.congr (ra.trans ((ewv _).trans erv))
  refine WP.seq (WP.mono_syms branch fun a ⟨ka, ua, qa, pa, ra⟩ sya => ?_)
  obtain ga : a.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ka.gpr .r11 (by decide), gw]
  refine WP.mono_syms (incr_ok hc hJ8 hi10 h.encJ ga) fun t ⟨gt, zt, kt⟩ syt _ => ⟨⟨?_, ?_, ?_, ?_⟩, zt⟩
  · refine Ib.next h hA hd ?_ ?_ gt (by rw [syt, sya, syw, syv])
    · exact (kv.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
        ((kw.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
        ((ka.mono (by simp [VG.Proof.Weierstrass.Arm.Mont.callClob, powClob, VG.Proof.Mont.Arm.clob])).trans
        (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))))
    · rw [kt.mem]
      exact unch_lwA (unch_lwA_of ov) (by rw [← mw]; exact ua)
  · intro g; exact (pa g).congr (by rw [kt.mem])
  · intro g; exact (ra g).congr (by rw [kt.mem])
  · intro _; exact (qw.1.congr qa).congr (by rw [kt.mem])

/-- A round's combs from the first up. -/
theorem stepLoopBI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C)
    (hS : HSafe C K.J K.w st) {s₀ s : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (hi : i < st) (I : BInvI K C P tbl base T B hb st bAt A s₀ i 0 s) :
    WP isa (.loop (K.stepBI hb st A) .ne) s fun t => BInvI K C P tbl base T B hb st bAt A s₀ i K.J t := by
  have hJ2 := h.J2
  refine countLoop_ok (Inv := fun j t => BInvI K C P tbl base T B hb st bAt A s₀ i (K.J - j) t)
    (n := K.J) (fun j t h1 h2 L => ?_) (fun t L => by rw [Nat.sub_zero] at L; exact L) (by omega_using [hJ2])
    (by rw [Nat.sub_self]; exact I)
  refine WP.mono (stepBI_ok h hA hC hS (c := K.J - j) hd hi (by omega_using [h1, h2]) L)
    fun t' ⟨I', z'⟩ => ⟨?_, ?_⟩
  · rw [show K.J - (j - 1) = K.J - j + 1 by omega_using [h1, h2]]; exact I'
  · rw [z']; exact decide_eq_decide.mpr ⟨fun e => by omega_using [e, h1, h2], fun e => by omega_using [e, h1, h2]⟩

/-- Before round `k - 1` (`r11 = 2²² k`): below round `st - 1`, `A` holds
`[hAccJ k]P`, `R` `[hAccT k]P`, and `Q` an affine entry. -/
def BRoundsI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (A : Pt) (s₀ : State) (k : Nat) (s : State) : Prop :=
  ABaseI K C tbl base T B hb st bAt A s₀ (TCombCfg.hctr 0 k) s ∧
  (k < st → JAt K C base s A (zmul (hAccJ B K.w st K.J k) P) ∧
    JAt K C base s K.L.R (zmul (hAccT B K.w st K.J k) P) ∧ QOk K C base s)

/-- Round `k - 1`: the doublings (below round `st - 1`), its combs, and the
counter. -/
theorem roundBI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C)
    (hS : HSafe C K.J K.w st) {s₀ : State} {base T : Addr} {B k : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩) (h1 : 1 ≤ k) (h2 : k ≤ st)
    {s : State} (I : BRoundsI K C P tbl base T B hb st bAt A s₀ k s) :
    WP isa (K.roundBI hb st A) s fun t =>
      BRoundsI K C P tbl base T B hb st bAt A s₀ (k - 1) t ∧ t.z = decide (k - 1 = 0) := by
  apply WP.of_syms
  unfold TCombCfg.roundBI
  obtain ⟨Ib, Ia⟩ := I
  have hJ2 := h.J2
  obtain hP := h.hamb.onP
  obtain g : s.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 (k - 1 + 1)) := by
    rw [Nat.sub_add_cancel h1]; exact Ib.r11
  refine WP.seq (WP.mono_syms (startA_ok (i := k - 1) (by omega_using [h1, h2]) h.st10 h.encRound g)
    fun u ⟨gu, zu, ku⟩ syu => ?_)
  obtain mu : u.mem = s.mem := ku.mem
  obtain eu : ∀ p, PV K u.mem base p = PV K s.mem base p := fun p => by rw [mu]
  obtain Ibu := Ib.next h hA hd (ku.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
    (by rw [mu]; exact Unch.refl _ _ _) gu syu
  obtain hI0 : WP isa (.ite .eq (.block []) (fprog K.F (dblJMulT K.L.S A ++ dblJMulT K.L.S K.L.R) K.u)) u
      fun v => v.syms = u.syms → BInvI K C P tbl base T B hb st bAt A s₀ (k - 1) 0 v := by
    by_cases hl : k - 1 = st - 1
    · apply WP.ite true (by change some u.z = some true; rw [zu, decide_eq_true hl])
      · intro _
        exact WP.block_nil fun _ => ⟨Ibu, fun g => absurd g (by omega_using [hl, h1, h2]),
          fun g => absurd g (by omega_using [hl, h1, h2, hJ2]), fun g => absurd g (by decide)⟩
      · intro e; cases e
    · apply WP.ite false (by change some u.z = some false; rw [zu, decide_eq_false hl])
      · intro e; cases e
      · intro _
        have hk : k < st := by omega_using [hl, h1, h2]
        obtain ⟨ja, jr, -⟩ := Ia hk
        refine WP.mono_syms (dblI_ok h hA hC hS.am3 Ibu.inp
          (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) (ja.congr (eu _)) (jr.congr (eu _)))
          fun v ⟨kv, uv, _, pv, rv⟩ syv _ =>
            ⟨Ibu.next h hA hd (kv.mono clob_powClob) uv
              (by rw [kv.gpr .r11 (by decide), gu]) syv, fun _ => ?_, fun _ => ?_, fun g => absurd g (by decide)⟩
        · rw [show 2 * hAccJ B K.w st K.J (k - 1 + 1) + hPre B K.w st (k - 1) (min 0 (K.J - 1)) =
              hAccJ B K.w st K.J k + hAccJ B K.w st K.J k by
            rw [Nat.sub_add_cancel h1, Nat.zero_min, show hPre B K.w st (k - 1) 0 = 0 by simp [hPre, isum]]
            omega_using [], ← hC.add_zmul hP]
          exact pv
        · rw [ite_eq_right (by omega_using [hJ2]), show 2 * hAccT B K.w st K.J (k - 1 + 1) + 0 =
              hAccT B K.w st K.J k + hAccT B K.w st K.J k by rw [Nat.sub_add_cancel h1]; omega_using [],
            ← hC.add_zmul hP]
          exact rv
  refine WP.seq (WP.mono_syms hI0 fun v Iv syv => ?_)
  refine WP.seq (WP.mono_syms (stepLoopBI_ok h hA hC hS hd (by omega_using [h1, h2]) (Iv syv))
    fun w Iw _ => ?_)
  obtain ⟨Iwb, Iwp, Iwr, Iwq⟩ := Iw
  refine WP.mono_syms (endA_ok (i := k - 1) (by have := h.st10; omega_using [h1, h2, this]) h.encJ Iwb.r11)
    fun t ⟨gt, zt, kt⟩ syt _ => ⟨⟨Iwb.next h hA hd (kt.keep.mono (by simp [powClob, VG.Proof.Mont.Arm.clob]))
      (by rw [kt.mem]; exact Unch.refl _ _ _) gt syt, fun _ => ⟨?_, ?_, ?_⟩⟩, zt⟩
  · obtain j := Iwp (.inl (by omega_using [hJ2]))
    rw [show 2 * hAccJ B K.w st K.J (k - 1 + 1) + hPre B K.w st (k - 1) (min K.J (K.J - 1)) =
      hAccJ B K.w st K.J (k - 1) by
        rw [hAccJ_step (by omega_using [h1, h2] : k - 1 < st), show min K.J (K.J - 1) = K.J - 1 by
          omega_using [hJ2]]
        omega_using []] at j
    exact j.congr (by rw [kt.mem])
  · obtain j := Iwr (.inr rfl)
    rw [ite_eq_left rfl, show 2 * hAccT B K.w st K.J (k - 1 + 1) + hDig B K.w st (K.J - 1) (k - 1) =
      hAccT B K.w st K.J (k - 1) by
        rw [hAccT_step (by omega_using [h1, h2] : k - 1 < st)]; omega_using []] at j
    exact j.congr (by rw [kt.mem])
  · exact (Iwq (by omega_using [hJ2])).congr (by rw [kt.mem])

end


/-! ## The comb -/

/-- The signed comb with incomplete additions, inlined: `R = [hHi 0]P` from
the `w st J` bits of `B` at `hb`, reduced, with only the registers of
`powClob`, `bAt`, the ladder's writes and `A` changed. -/
theorem combBI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    {A : Pt} (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt A) (hC : Law C) (hS : HSafe C K.J K.w st)
    (encTop : encodable (BitVec.ofNat 32 (4194304 * st)) = true) {s : State} {base T : Addr} {B : Nat}
    (hs : Scr s base 4096) (hf : Far s base 8192) (hM : ModOkW K.L.M 4096 C.p s.mem base)
    (ht : TableMem s T (tableWords K C tbl)) (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 4096⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combBI hb st (CombForm.ofA C.p C.a) bAt bm A) s fun t =>
      Rest powClob s t ∧ Unch base ((bAt, 8 * K.L.M.n) :: lwA K A) s.mem t.mem ∧
      ModOkW K.L.M 4096 C.p t.mem base ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combBI
  have hown := h.layout.wk.le
  have nowrap := hs.nowrap
  have hlo := h.bitsLow
  have hend := h.bitsEnd
  obtain hbL := h.bLe
  obtain ⟨lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, z, a, -⟩ := lo
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  -- For `a = -3`, `b` to `bAt`; `r11 = 2²² st`.
  obtain setup : WP isa (.block (K.formSetupI (CombForm.ofA C.p C.a) bAt bm ++
      [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * st)))])) s fun u' =>
      Rest [.r4, .r11] s u' ∧ Outside base bAt (8 * K.L.M.n) s.mem u'.mem ∧
      (CombForm.ofA C.p C.a = .m3 → wordsVal u'.mem base bAt K.L.M.n = bm) ∧
      (CombForm.ofA C.p C.a ≠ .m3 → u'.mem = s.mem) ∧
      u'.gpr .r11 = BitVec.ofNat 32 (TCombCfg.hctr 0 st) :=
    VG.Proof.X25519.Arm.WP.append (formSetupI_ok K hs _ (by omega_using [hbL, hown]) bmlt)
      fun u ⟨ku, ob, bv, bm'⟩ =>
    wp_mov (op2_imm encTop) fun u' uu => WP.block_nil
      ⟨(ku.mono (by simp)).trans (uu.rest (by simp)),
        by rw [uu.mem]; exact ob,
        fun e => by rw [uu.mem]; exact bv e,
        fun e => by rw [uu.mem]; exact bm' e,
        by rw [uu.gpr, TCombCfg.hctr, Nat.zero_add]⟩
  refine WP.seq (WP.mono_syms setup fun u' ⟨ku', ob, bv, bm', gu'⟩ syu' => ?_)
  obtain ou' : Unch base [(bAt, 8 * K.L.M.n)] s.mem u'.mem := ob.unch
  obtain apB : ∀ x, (bAt + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ bAt) →
      ∀ w ∈ [(bAt, 8 * K.L.M.n)], x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
    intro x hx w hw'
    rw [List.mem_singleton] at hw'
    subst hw'
    exact hx.symm
  obtain iu : HCurveInputsI K C tbl base T B hb st bAt u' := by
    obtain frame : Frame [⟨base, 4096⟩] s.mem u'.mem := outside_frame
      (ou'.outside (o := 0) (n := 4096) (fun w hw' => by
        rw [List.mem_singleton] at hw'; subst hw'; dsimp only; omega_using [hbL, hown])) (Nat.le_refl _)
    refine ⟨hs.of_rest ku' (by decide), hf.of_rest ku',
      ⟨hM.n0, hM.mo, hM.tmp, hM.sep, by
        rw [ou'.wordsVal (apB _ h.bMo) (by have := hM.mo; omega_using [this, nowrap])]; exact hM.val,
        hM.inv, hM.red⟩,
      ht.of_frame (by rw [ku'.rd, ku'.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd),
      by rw [syu']; exact sym, ?_, ?_, ?_, ?_⟩
    · rw [ou'.wordsVal (apB _ h.bZero) (by omega_using [z, hown]), zero]
    · intro q hq
      rw [ou'.byte (fun w hw' => by
          rw [List.mem_singleton] at hw'; subst hw'; dsimp only
          exact .inr (by omega_using [hbL, hown, hlo])) (by omega_using [hend, hq]), bits q hq]
    · rw [ou'.wordsVal (apB _ (h.bSlots _ (ladR_slots K.L _ (by simp [ladR, ladRo])))) (by omega_using [a, hown]),
        coeffA]
    · by_cases hf3 : CombForm.ofA C.p C.a = .m3
      · rw [hf3]
        show wordsVal u'.mem base bAt K.L.M.n = C.b * 2 ^ (64 * K.L.M.n) % C.p
        rw [bv hf3, hbm]
      · obtain ⟨e1, e2⟩ := formSI_b3_ne K hf3 bAt C.b
        rw [e1, e2, bm' hf3, coeffB]
  obtain I₀ : BRoundsI K C P tbl base T B hb st bAt A u' st u' :=
    ⟨⟨iu, gu', Rest.refl _ _, Unch.refl _ _ _⟩, fun g => absurd g (Nat.lt_irrefl _)⟩
  refine WP.seq (WP.mono_syms (countLoop_ok (Inv := BRoundsI K C P tbl base T B hb st bAt A u')
    (fun k t h1 h2 I => roundBI_ok h hA hC hS hd h1 h2 I) (fun t I => I) h.st1 I₀) fun t ⟨Ib, Ia⟩ syt => ?_)
  obtain ⟨ja, jr, -⟩ := Ia h.st1
  obtain hP := h.hamb.onP
  have hJ2 := h.J2
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  -- Neither accumulator is `O`.
  obtain hA0 : zmul (hAccJ B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_acc_ne (t := K.w) (s := st) (nc := K.J) (i := 0) (c := K.J - 2) hC hP
      h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd h.st1 hw1 hJ2 hS.bound h.st1 (by omega_using [hJ2]) B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_assoc, ← hPre_succ, show K.J - 2 + 1 = K.J - 1 by omega_using [hJ2], Int.add_comm,
      ← hAccJ_step (r := 0) h.st1] at e
  obtain hT0 : zmul (hAccT B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_top_ne (t := K.w) (s := st) (nc := K.J) (i := 0) hC hP h.hamb.dbl hS.nG hS.n0
      hS.cop hS.odd h.st1 hw1
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) h.st1 B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_comm, ← hAccT_step (r := 0) h.st1] at e
  refine WP.mono_syms (sumI_ok h hA hC Ib.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) ja jr hA0 hT0)
    fun t' ⟨kt, ut, rt⟩ syt' _ => ⟨(ku'.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans
      (Ib.keep.trans (kt.mono clob_powClob)),
      (ou'.trans (unch_lwA Ib.unch ut)).cover fun w hw' =>
        ⟨w, by simpa only [List.singleton_append] using hw', Nat.le_refl _, Nat.le_refl _⟩,
      (keepA h hA Ib.inp hd kt (by decide) ut (by rw [syt'])).mod, rt.1, ?_⟩
  rw [hHi_split (by omega_using [hJ2]), ← hC.add_zmul hP]
  exact rt.2

end VG.Proof.Weierstrass.Arm.TCombAI
