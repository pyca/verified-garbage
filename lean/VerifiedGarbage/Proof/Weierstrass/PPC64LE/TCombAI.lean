module

public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombHI
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombA
public import VerifiedGarbage.Proof.Weierstrass.JacIP
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Weierstrass.Env

/-!
# Hamburg's signed comb with incomplete additions, inlined, on PPC64LE

`combBI` (`Impl/Weierstrass/PPC64LE/TCombHI.lean`): `TCombA.lean`'s comb
with one Jacobian accumulator, for coordinates of more than 6 words, with
the formulas inlined on the ladder's layout (`LayoutI`). The accumulator
lies in three slots `A` apart from the ladder's (`AccOk`), which the comb
writes besides the ladder's (`wA`); the tops' accumulator is the ladder's
`R`. The formulas run in place (`fprogI_ok`, on the ladder's slots, `b` and
`A`), and `combBI_ok` ends as `combHI_ok` does: `R = [hHi 0]P`.
-/

-- separate module: the comb with incomplete additions of the curves of more than 6 words, which only their
-- signatures' generator (`Proof/Ecdsa/PPC64LE/HCombW.lean`) uses.

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE.TCombAI

open VG VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Point
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE
  VG.Proof.Weierstrass.PPC64LE.Point VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb
  VG.Proof.Weierstrass.PPC64LE.TCombH VG.Proof.Weierstrass.PPC64LE.TCombHI VG.Proof.Weierstrass.PPC64LE.TCombA
open VG.Impl.Weierstrass.PPC64LE.Mont (own)
open Spec.Weierstrass

/-! ## The accumulator's slots -/

/-- What the accumulator `A`'s three slots need: below the functions' own
working space, at multiples of 4, apart from each other, from the ladder's
slots, the modulus, its temporary area, `b`'s slot, zero, and what the
ladder writes. -/
structure AccOk (K : TCombCfg) (bAt hb : Nat) (A : Pt) : Prop where
  bits : ∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ hb
  le : ∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ own K.L.M.n
  al : ∀ x ∈ [A.x, A.y, A.z], x % 4 = 0
  ne : (A.x + 8 * K.L.M.n ≤ A.y ∨ A.y + 8 * K.L.M.n ≤ A.x) ∧
    (A.x + 8 * K.L.M.n ≤ A.z ∨ A.z + 8 * K.L.M.n ≤ A.x) ∧
    (A.y + 8 * K.L.M.n ≤ A.z ∨ A.z + 8 * K.L.M.n ≤ A.y)
  sl : ∀ x ∈ [A.x, A.y, A.z], ∀ y ∈ ladSlots K.L, x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x
  mo : ∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ K.L.M.mo ∨ K.L.M.mo + 8 * K.L.M.n ≤ x
  tmp : ∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ K.L.M.tmp ∨ K.L.M.tmp + 8 * K.L.M.n ≤ x
  b : ∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ bAt ∨ bAt + 8 * K.L.M.n ≤ x
  zero : ∀ x ∈ [A.x, A.y, A.z], x + 8 * K.L.M.n ≤ K.zero ∨ K.zero + 8 * K.L.M.n ≤ x
  wx : ∀ x ∈ [A.x, A.y, A.z], ∀ w ∈ ladWx K.L, x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x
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

/-- What the comb writes: the ladder's writes and `A`. -/
abbrev lwA (K : TCombCfg) (A : Pt) : List (Nat × Nat) := ladWx K.L ++ wA K A

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

theorem AccOk.apart (hA : AccOk K bAt hb A) (h : HConfigI K C P tbl st hb bAt) :
    ∀ x ∈ [A.x, A.y, A.z], ∀ y, (y = bAt ∨ y ∈ ladSlots K.L) → x + 8 * K.L.M.n ≤ y ∨ y + 8 * K.L.M.n ≤ x := by
  intro x hx y hy
  rcases hy with rfl | hy
  · exact hA.b x hx
  · exact hA.sl x hx y hy

theorem slA_lay (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) :
    Lay K.L.M (own K.L.M.n) (SlA K bAt A) := by
  obtain hle := hA.le
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hle
  obtain ⟨lx, ly, lz⟩ := hle
  obtain ap := hA.apart h
  obtain ⟨axy, axz, ayz⟩ := hA.ne
  obtain hmo := hA.mo
  obtain htmp := hA.tmp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hmo htmp
  obtain L0 : Lay K.L.M (own K.L.M.n) (fun x => x = bAt ∨ x ∈ ladSlots K.L) :=
    lay_cons h.layout.lad.lay.lay h.bLe h.bSlots h.bMo h.bTmp
  obtain L1 : Lay K.L.M (own K.L.M.n) (fun x => x = A.z ∨ (x = bAt ∨ x ∈ ladSlots K.L)) :=
    lay_cons L0 lz (ap A.z (by simp)) hmo.2.2 htmp.2.2
  obtain L2 : Lay K.L.M (own K.L.M.n) (fun x => x = A.y ∨ (x = A.z ∨ (x = bAt ∨ x ∈ ladSlots K.L))) :=
    lay_cons L1 ly (fun y hy => by
      rcases hy with rfl | hy
      · exact ayz
      · exact ap A.y (by simp) y hy) hmo.2.1 htmp.2.1
  exact lay_cons L2 lx (fun y hy => by
      rcases hy with rfl | rfl | hy
      · exact axy
      · exact axz
      · exact ap A.x (by simp) y hy) hmo.1 htmp.1

theorem unch_lwA {base : Addr} {m₁ m₂ m₃ : Mem} (h₁ : Unch base (lwA K A) m₁ m₂) (h₂ : Unch base (lwA K A) m₂ m₃) :
    Unch base (lwA K A) m₁ m₃ :=
  (h₁.trans h₂).cover fun w hw => ⟨w, by simpa only [List.mem_append, or_self] using hw, Nat.le_refl _,
    Nat.le_refl _⟩

theorem unch_lwA_of {base : Addr} {m m' : Mem} (h : Unch base (ladWx K.L) m m') :
    Unch base (lwA K A) m m' :=
  h.mono fun _ hw => List.mem_append_left _ hw

theorem apart_append' {W W' : List (Nat × Nat)} {x k : Nat}
    (h : ∀ w ∈ W, x + k ≤ w.1 ∨ w.1 + w.2 ≤ x) (h' : ∀ w ∈ W', x + k ≤ w.1 ∨ w.1 + w.2 ≤ x) :
    ∀ w ∈ W ++ W', x + k ≤ w.1 ∨ w.1 + w.2 ≤ x :=
  fun w hw => (List.mem_append.mp hw).elim (h w) (h' w)

/-- `HConfigI.keep` with `A` written too. -/
theorem keepAR (h : HConfigIR K C st hb bAt) (hA : AccOk K bAt hb A) {base T : Addr} {B : Nat}
    {s t : State} {rs : List Reg}
    (i : HCurveInputsI K C tbl base T B hb st bAt s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (lwA K A) s.mem t.mem)
    (syms : t.syms = s.syms) : HCurveInputsI K C tbl base T B hb st bAt t := by
  obtain ⟨hown, lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, ⟨z, -⟩, ⟨a, -⟩, -⟩ := lo
  obtain ho := own_lt K.L.M.n
  have nowrap := i.wsr.nowrap
  have hbE := h.bitsEnd
  obtain ⟨b, rb⟩ := h.formB (CombForm.ofA C.p C.a)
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
  obtain ra : ∀ w ∈ lwA K A, K.L.S.a + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.L.S.a :=
    apart_append' (h.layout.lad.apart_wx (ladR_slots K.L _ (by simp [ladR, ladRo]))
      (h.layout.lad.lay.ro _ (by simp [ladRo])))
      (apW _ fun x hx => hA.sl x hx K.L.S.a (ladR_slots K.L _ (by simp [ladR, ladRo])))
  obtain rB : ∀ w ∈ lwA K A, (K.formSI (CombForm.ofA C.p C.a) bAt).b3 + 8 * K.L.M.n ≤ w.1 ∨
      w.1 + w.2 ≤ (K.formSI (CombForm.ofA C.p C.a) bAt).b3 := by
    refine apart_append' rb (apW _ fun x hx => ?_)
    rcases formSI_b3 K (CombForm.ofA C.p C.a) bAt with e | e <;> rw [e]
    · exact hA.b x hx
    · exact hA.sl x hx K.L.S.b3 (ladR_slots K.L K.L.S.b3 (by simp [ladR, ladRo]))
  refine ⟨i.wsr.of_rk keep r3, i.table.unch (by rw [keep.rd, keep.wr]) mem (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · have := h.layout.wx w hw; omega_using [this]
      · simp only [wA, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega_using [lx, ly, lz, hown]) hd,
    by rw [syms]; exact i.symbol, ?_, ?_, ?_, ?_⟩
  · rw [mem.wordsVal (apart_append' h.layout.zeroW (apW _ fun x hx => hA.zero x hx))
      (by omega_using [z, ho]), i.zero]
  · intro j hj
    rw [mem.byte (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · rcases h.bitsApart w hw with e | e
          · exact .inl (by omega_using [e, hj])
          · exact .inr (by omega_using [e])
        · obtain hb := hA.bits
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
          simp only [wA, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> exact .inr (by dsimp only; omega_using [hb]))
      (by omega_using [hbE, hj]), i.bits j hj]
  · rw [mem.wordsVal ra (by omega_using [a, ho]), i.coeffA]
  · rw [mem.wordsVal rB (by omega_using [b, ho]), i.coeffB]

end

/-! ## Inlined formulas and copies on the comb's slots -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}


theorem keepA (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) {base T : Addr} {B : Nat}
    {s t : State} {rs : List Reg}
    (i : HCurveInputsI K C tbl base T B hb st bAt s)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (keep : Rk rs s t) (r3 : Reg.r3 ∉ rs) (mem : Unch base (lwA K A) s.mem t.mem)
    (syms : t.syms = s.syms) : HCurveInputsI K C tbl base T B hb st bAt t :=
  keepAR h.toHConfigIR hA i hd keep r3 mem syms

/-- A formula on the comb's slots (`SlA`), writing the ladder's slots and
`A`, inlined: what it reads `V` (below `p`) gives what it writes, and every
other slot is kept. -/
theorem fprogI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) {s : State} {base T : Addr}
    {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) (ops : List FOp) (V : List Nat)
    (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, SlA K bAt A x) (hV : ∀ x ∈ V, SlA K bAt A x)
    (hR : readsOk ops V = true) (hO : ∀ op ∈ ops, op.out ∈ ladWs K.L ∨ op.out ∈ [A.x, A.y, A.z])
    (hlt : ∀ x ∈ V, wordsVal s.mem base x K.L.M.n < C.p) :
    WP isa (fprog K.F ops) s fun t => Rk fnClob s t ∧
      Unch base (lwA K A) s.mem t.mem ∧
      (∀ x ∈ validAfter ops V, wordsVal t.mem base x K.L.M.n < C.p ∧
        tmv C K.L.M.n base t x = runOps ops (tmv C K.L.M.n base s) x) ∧
      (∀ x, SlA K bAt A x → (∀ op ∈ ops, op.out ≠ x) →
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n) := by
  obtain hL := slA_lay h hA
  obtain ⟨hown, -, -⟩ := h.layout.nums
  have nw := iv.wsr.nowrap
  obtain I₀ : Inv K.L.M.n base C.p (SlA K bAt A) V (tmv C K.L.M.n base s) s :=
    ⟨iv.wsr, hV, hlt, fun _ _ => rfl⟩
  obtain hk := h.fieldK
  obtain hm := h.fieldM
  generalize hF : K.F = F at hk hm ⊢
  obtain ⟨c, w, m', k', d⟩ := F
  dsimp only at hk hm
  subst hk hm
  refine WP.mono (fprog_ok (S := ⟨c, w, C.p, K.L.M.n, d⟩) h.modulus rfl hL h.unit ops I₀ hS hR)
    fun t ⟨k, I⟩ => ⟨⟨k.gpr, k.rd, k.wr, k.sp⟩, ?_, fun x hx => ⟨I.lt x hx, I.val x hx⟩, fun x hx hn => ?_⟩
  · refine (show Unch base _ s.mem t.mem from k.mem).mono fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hy
      rcases hO op hop with ho | ho
      · exact List.mem_append_left _ (mem_ladWx ho)
      · refine List.mem_append_right _ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        simp only [wA, List.mem_cons, List.not_mem_nil, or_false]
        rcases ho with e | e | e <;> rw [e] <;> simp
    · rw [List.mem_singleton] at hw; subst hw
      exact List.mem_append_left _ (own_ladWx K.L)
  · refine (show Unch base _ s.mem t.mem from k.mem).wordsVal (fun w hw => ?_)
      (by have := hL.le x hx; omega_using [this, hown])
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hy
      exact hL.apart x op.out hx (hS op hop op.out List.mem_cons_self) (fun e => hn op hop e.symm)
    · rw [List.mem_singleton] at hw; subst hw
      exact .inl (hL.le x hx)

/-- `o = a`, for points of the comb's slots at multiples of 4, `o`'s apart
from each other and from `a`'s. -/
theorem copyI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) {s : State} {base : Addr}
    (hw : WsReg s base) {o a : Pt}
    (ho : ∀ x ∈ [o.x, o.y, o.z], SlA K bAt A x) (ha : ∀ x ∈ [a.x, a.y, a.z], SlA K bAt A x)
    (h4 : ∀ d ∈ [o.x, o.y, o.z, a.x, a.y, a.z], d % 4 = 0)
    (hoo : o.x ≠ o.y ∧ o.x ≠ o.z ∧ o.y ≠ o.z)
    (hoa : ∀ x ∈ [o.x, o.y, o.z], ∀ y ∈ [a.x, a.y, a.z], x ≠ y) :
    WP isa (.block (copyPt K.L.M.n o a)) s fun t => Kp [.r4] s t ∧
      Outs base [(o.x, 8 * K.L.M.n), (o.y, 8 * K.L.M.n), (o.z, 8 * K.L.M.n)] s.mem t.mem ∧
      PV K t.mem base o = PV K s.mem base a ∧
      ∀ x, SlA K bAt A x → x ∉ [o.x, o.y, o.z] →
        wordsVal t.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := by
  obtain hL := slA_lay h hA
  obtain ⟨hown, -, -⟩ := h.layout.nums
  have nw := hw.nowrap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ho ha hoa
  obtain ⟨xy, xz, yz⟩ := hoo
  refine WP.mono (copyPt_ok hw.ws hw.at3 (n := K.L.M.n) (o := o) (a := a) h4 ?_
    ⟨hL.apart _ _ ho.1 ho.2.1 xy, hL.apart _ _ ho.1 ho.2.2 xz, hL.apart _ _ ho.2.1 ho.2.2 yz⟩ ?_)
    fun t ⟨tx, ty, tz, kt, ot⟩ => ⟨kt, ot, by simp only [PV]; rw [tx, ty, tz], fun x hx hn => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have := hL.le _ ho.1; have := hL.le _ ho.2.1; have := hL.le _ ho.2.2
    have := hL.le _ ha.1; have := hL.le _ ha.2.1; have := hL.le _ ha.2.2
    omega_arith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨hL.apart _ _ ho.1 ha.1 hoa.1.1, hL.apart _ _ ho.1 ha.2.1 hoa.1.2.1, hL.apart _ _ ho.1 ha.2.2 hoa.1.2.2⟩,
      ⟨hL.apart _ _ ho.2.1 ha.1 hoa.2.1.1, hL.apart _ _ ho.2.1 ha.2.1 hoa.2.1.2.1,
        hL.apart _ _ ho.2.1 ha.2.2 hoa.2.1.2.2⟩,
      ⟨hL.apart _ _ ho.2.2 ha.1 hoa.2.2.1, hL.apart _ _ ho.2.2 ha.2.1 hoa.2.2.2.1,
        hL.apart _ _ ho.2.2 ha.2.2 hoa.2.2.2.2⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    refine (show Unch base _ s.mem t.mem from ot).wordsVal (fun w hw => ?_)
      (by have := hL.le x hx; omega_using [this, nw, hown])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hL.apart x _ hx ho.1 hn.1
    · exact hL.apart x _ hx ho.2.1 hn.2.1
    · exact hL.apart x _ hx ho.2.2 hn.2.2

end

/-! ## The comb's slots -/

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
theorem A_ne_lad (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) {x y : Nat} (hx : x ∈ [A.x, A.y, A.z])
    (hy : y ∈ ladSlots K.L) : x ≠ y := fun e => by
  obtain n1 := h.n1
  rcases hA.sl x hx y hy with g | g <;> omega_using [g, e, n1]

/-- A slot not among `rcbW S p`: none of a formula's outputs there. -/
theorem notOut {ops : List FOp} {S : RcbSlots} {p : Pt} (hO : ∀ op ∈ ops, op.out ∈ rcbW S p) {x : Nat}
    (hx : x ∉ rcbW S p) : ∀ op ∈ ops, op.out ≠ x := fun op hop e => hx (e ▸ hO op hop)

theorem R_lad {x : Nat} (hx : x ∈ [K.L.R.x, K.L.R.y, K.L.R.z]) : x ∈ ladSlots K.L :=
  ladPts_slots K.L x (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])

theorem R_notA (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) {x : Nat}
    (hx : x ∈ [K.L.R.x, K.L.R.y, K.L.R.z]) : x ∉ rcbW K.L.S A := by
  intro hw
  obtain hxl := R_lad hx
  obtain nd := hA.mR.nodup
  simp only [rcbW, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hw with e | e | e | e | e | e | e | e | e
  iterate 6 (· subst e; rcases hx with e' | e' | e' <;> simp_all)
  all_goals exact A_ne_lad h hA (x := x) (by rw [e]; simp) hxl rfl

theorem Q_notR (hA : AccOk K bAt hb A) {x : Nat} (hx : x ∈ [K.Q.x, K.Q.y, K.Q.z]) : x ∉ rcbW K.L.S K.L.R :=
  hA.mR.apart x (by
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])

theorem Q_notA (hA : AccOk K bAt hb A) {x : Nat} (hx : x ∈ [K.Q.x, K.Q.y, K.Q.z]) : x ∉ rcbW K.L.S A :=
  hA.mA.apart x (by
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with e | e | e <;> simp [e])

theorem ab_notR (hA : AccOk K bAt hb A) {x : Nat} (hx : x = K.L.S.a ∨ x = K.L.S.b3) : x ∉ rcbW K.L.S K.L.R :=
  hA.dR.apart x (by rcases hx with e | e <;> simp [rcbR, e])

theorem ab_notA (hA : AccOk K bAt hb A) {x : Nat} (hx : x = K.L.S.a ∨ x = K.L.S.b3) : x ∉ rcbW K.L.S A :=
  hA.dA.apart x (by rcases hx with e | e <;> simp [rcbR, e])

theorem b_notR (h : HConfigI K C P tbl st hb bAt) : bAt ∉ rcbW K.L.S K.L.R := fun hw => by
  obtain n1 := h.n1
  rcases h.bSlots _ (ladWs_slots K.L _ (rcbW_R _ hw)) with g | g <;> omega_using [g, n1]

theorem b_notA (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) : bAt ∉ rcbW K.L.S A := fun hw => by
  obtain n1 := h.n1
  rcases rcbW_A _ hw with e | e
  · rcases h.bSlots _ (ladWs_slots K.L _ e) with g | g <;> omega_using [g, n1]
  · rcases hA.b _ e with g | g <;> omega_using [g, n1]

theorem A_notR' (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) {x : Nat} (hx : x ∈ [A.x, A.y, A.z]) :
    x ∉ rcbW K.L.S K.L.R := fun hw => A_ne_lad h hA hx (ladWs_slots K.L x (rcbW_R x hw)) rfl

theorem slA_W_R (x : Nat) (hx : x ∈ rcbW K.L.S K.L.R) : SlA K bAt A x :=
  slA_lad (ladWs_slots K.L x (rcbW_R x hx))

theorem slA_W_A (x : Nat) (hx : x ∈ rcbW K.L.S A) : SlA K bAt A x := ws_sl (rcbW_A x hx)

theorem R_ne_Q (hA : AccOk K bAt hb A) : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], ∀ y ∈ [K.Q.x, K.Q.y, K.Q.z], x ≠ y :=
  fun x hx y hy e => Q_notR hA hy (by
    subst e; simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_using [hx])

theorem A_ne_Q (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) :
    ∀ x ∈ [A.x, A.y, A.z], ∀ y ∈ [K.Q.x, K.Q.y, K.Q.z], x ≠ y := fun x hx y hy => by
  rw [h.layout.qT] at hy
  exact A_ne_lad h hA hx (ladPts_slots K.L y (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; omega_using [hy]))

theorem A_ne3 (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) : A.x ≠ A.y ∧ A.x ≠ A.z ∧ A.y ≠ A.z := by
  obtain n1 := h.n1
  obtain ⟨xy, xz, yz⟩ := hA.ne
  exact ⟨fun e => by rcases xy with g | g <;> omega_using [g, e, n1],
    fun e => by rcases xz with g | g <;> omega_using [g, e, n1],
    fun e => by rcases yz with g | g <;> omega_using [g, e, n1]⟩

/-- The comb's points' slots, at multiples of 4. -/
theorem al_lad (h : HConfigI K C P tbl st hb bAt) {x : Nat} (hx : x ∈ ladSlots K.L) : x % 4 = 0 :=
  h.layout.lad.al x hx

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- `R = R + Q` in place by the incomplete Jacobian mixed addition. -/
theorem jmaddRI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C) (ha3 : AM3 C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X E : Point C}
    (hX : onCurve C X = true) (hE : onCurve C E = true) (jr : JAt K C base s K.L.R X) (qa : QAt K C base s E)
    (hX0 : X ≠ .infinity) (hne : X ≠ E) :
    WP isa (fprog K.F (jmaddIP K.L.S K.L.R K.Q)) s fun t =>
      Rk fnClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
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
theorem jmaddAI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C) (ha3 : AM3 C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X E : Point C}
    (hX : onCurve C X = true) (hE : onCurve C E = true) (ja : JAt K C base s A X) (qa : QAt K C base s E)
    (hX0 : X ≠ .infinity) (hne : X ≠ E) :
    WP isa (fprog K.F (jmaddIP K.L.S A K.Q)) s fun t =>
      Rk fnClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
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
theorem dblI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C) (ha3 : AM3 C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X Y : Point C}
    (hX : onCurve C X = true) (hY : onCurve C Y = true) (ja : JAt K C base s A X) (jr : JAt K C base s K.L.R Y) :
    WP isa (fprog K.F (dblJMulT K.L.S A ++ dblJMulT K.L.S K.L.R)) s fun t =>
      Rk fnClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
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

theorem formSI_apart (hA : AccOk K bAt hb A) (f : CombForm) : RcbApart (K.formSI f bAt) A K.L.R K.L.D := by
  cases f
  · exact hA.sg
  · exact hA.s3
  · exact hA.sg

end


section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- The end: `A` and `R` to homogeneous coordinates in place, `D = A + R` by
the form's complete addition, then `R = D`. -/
theorem sumI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C)
    {s : State} {base T : Addr} {B : Nat} (iv : HCurveInputsI K C tbl base T B hb st bAt s) {X Y : Point C}
    (hX : onCurve C X = true) (hY : onCurve C Y = true) (ja : JAt K C base s A X) (jr : JAt K C base s K.L.R Y)
    (hX0 : X ≠ .infinity) (hY0 : Y ≠ .infinity) :
    WP isa (.seq (fprog K.F (jtohIP K.L.S A ++ jtohIP K.L.S K.L.R ++
        (CombForm.ofA C.p C.a).ops false (K.formSI (CombForm.ofA C.p C.a) bAt) A K.L.R K.L.D))
      (.block (copyPt K.L.M.n K.L.R K.L.D))) s fun t =>
      Rk fnClob s t ∧ Unch base (lwA K A) s.mem t.mem ∧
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
  obtain hwv : WsReg v base := iv.wsr.of_rk kv (by decide)
  obtain ⟨rxy, rxz, ryz⟩ := h.layout.lad.lay.rne
  refine WP.mono (copyI_ok h hA hwv (o := K.L.R) (a := K.L.D) slA_R slA_D (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨al_lad h (R_lad (by simp)), al_lad h (R_lad (by simp)), al_lad h (R_lad (by simp)),
        al_lad h (ladPts_slots K.L _ (by simp)), al_lad h (ladPts_slots K.L _ (by simp)),
        al_lad h (ladPts_slots K.L _ (by simp))⟩) ⟨rxy, rxz, ryz⟩
    (fun x hx y hy e => h.layout.lad.lay.rdt x hx (by
      subst e; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; omega_using [hy])))
    fun t ⟨kt, ot, ct, _⟩ => ⟨kv.trans (kt.rk (by decide)), unch_lwA uv ((show Unch base _ v.mem t.mem from ot).mono fun w hw =>
        List.mem_append_left _ (List.mem_append_left _ (mem_ladW_R w hw))),
      HAt.congr (p' := K.L.D) ct ⟨fun x hx => (hD x hx).1, sumD⟩⟩

end


/-! ## A round's combs -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- What the comb keeps at every step: the inputs, and the registers and
memory but `powClob` and the comb's writes since `s₀`. -/
structure ABaseI (K : TCombCfg) (C : Curve) (tbl : List (List (Nat × Nat))) (base T : Addr) (B hb st bAt : Nat)
    (A : Pt) (s₀ s : State) : Prop where
  inp : HCurveInputsI K C tbl base T B hb st bAt s
  keep : Rk powClob s₀ s
  unch : Unch base (lwA K A) s₀.mem s.mem

theorem ABaseI.next (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) {base T : Addr} {B : Nat}
    {s₀ s t : State} (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (I : ABaseI K C tbl base T B hb st bAt A s₀ s) (k : Rk powClob s t)
    (U : Unch base (lwA K A) s.mem t.mem) (sy : t.syms = s.syms) : ABaseI K C tbl base T B hb st bAt A s₀ t :=
  ⟨keepA h hA I.inp hd k (by decide) U sy, I.keep.trans k, unch_lwA I.unch U⟩

/-- Before comb `c` of round `i` (`r31 = c`): `A` holds
`[2 hAccJ (i + 1) + hPre i c]P` (once there is one), `R` the tops'
`[2 hAccT (i + 1)]P` (below round `st - 1`), and after round `i`'s top comb
`[2 hAccT (i + 1) + hDig (J - 1) i]P`; `Q` an affine entry after comb `0`. -/
def BInvI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (A : Pt) (s₀ : State) (i c : Nat) (s : State) : Prop :=
  ABaseI K C tbl base T B hb st bAt A s₀ s ∧ s.gpr .r31 = BitVec.ofNat 64 c ∧
  ((1 ≤ c ∨ i + 1 < st) → JAt K C base s A
    (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min c (K.J - 1))) P)) ∧
  ((i + 1 < st ∨ c = K.J) → JAt K C base s K.L.R
    (zmul (2 * hAccT B K.w st K.J (i + 1) + (if c = K.J then hDig B K.w st (K.J - 1) i else 0)) P)) ∧
  (1 ≤ c → QOk K C base s)

theorem q_al (h : HConfigI K C P tbl st hb bAt) : ∀ x ∈ [K.Q.x, K.Q.y, K.Q.z], x % 4 = 0 := by
  obtain ⟨al, -⟩ := h.layout.rq
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at al ⊢
  exact ⟨al.1, al.2.1, al.2.2.1⟩

theorem r_al (h : HConfigI K C P tbl st hb bAt) : ∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], x % 4 = 0 := by
  obtain ⟨al, -⟩ := h.layout.rq
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at al ⊢
  exact ⟨al.2.2.2.1, al.2.2.2.2.1, al.2.2.2.2.2⟩

/-- The top comb: `R` is loaded with the entry in round `st - 1`, and else
the entry added to it in place. -/
theorem topBI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C) (hS : HSafe C K.J K.w st)
    {w : State} {base T : Addr} {B i : Nat} (hi : i < st) (iw : HCurveInputsI K C tbl base T B hb st bAt w)
    (qa : QAt K C base w (zmul (hDig B K.w st (K.J - 1) i) P))
    (jr : i + 1 < st → JAt K C base w K.L.R (zmul (2 * hAccT B K.w st K.J (i + 1)) P)) :
    WP isa (if decide (i + 1 = st) then .block (copyPt K.L.M.n K.L.R K.Q)
      else fprog K.F (jmaddIP K.L.S K.L.R K.Q)) w
      fun a => Rk fnClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧
        PV K a.mem base A = PV K w.mem base A ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a K.L.R (zmul (2 * hAccT B K.w st K.J (i + 1) + hDig B K.w st (K.J - 1) i) P) := by
  obtain hP := h.hamb.onP
  by_cases hl : i + 1 = st
  · simp only [decide_eq_true hl, ↓reduceIte]
    obtain ⟨rxy, rxz, ryz⟩ := h.layout.lad.lay.rne
    obtain ra := r_al h
    obtain qa4 := q_al h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ra qa4
    refine WP.mono (copyI_ok h hA iw.wsr (o := K.L.R) (a := K.Q) slA_R (slA_Q h) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨ra.1, ra.2.1, ra.2.2, qa4.1, qa4.2.1, qa4.2.2⟩) ⟨rxy, rxz, ryz⟩ (R_ne_Q hA))
      fun a ⟨ka, oa, ca, kp⟩ =>
      ⟨ka.rk (by decide), (show Unch base _ w.mem a.mem from oa).mono fun w hw =>
          List.mem_append_left _ (List.mem_append_left _ (mem_ladW_R w hw)),
        PV.of_words fun x hx => kp x (slA_A x hx) fun hr => A_ne_lad h hA hx (R_lad hr) rfl,
        PV.of_words fun x hx => kp x (slA_Q h x hx) fun hr => R_ne_Q hA x hr x hx rfl, ?_⟩
    rw [hl, hAccT_top, Int.mul_zero, Int.zero_add]
    exact qa.jat.congr ca
  · simp only [decide_eq_false hl, Bool.false_eq_true, ↓reduceIte]
    have hi1 : i + 1 < st := by omega_using [hl, hi]
    have hJ2 := h.J2
    obtain ⟨hne, -, hT0⟩ := hamb_top_ne hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd (t := K.w) (s := st)
      (nc := K.J) h.st1 (by have := h.w2; omega_using [this])
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) hi B
    refine WP.mono (jmaddRI_ok h hA hC hS.am3 iw (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
      (jr hi1) qa (hT0 hi1) hne) fun a ⟨ka, ua, qa', pa, ra⟩ => ⟨ka, ua, pa, qa', ?_⟩
    rw [← hC.add_zmul hP]; exact ra

/-- A comb below the top: `A` is loaded with the entry at round `st - 1`'s
comb `0`, and else the entry added to it in place. -/
theorem lowBI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C) (hS : HSafe C K.J K.w st)
    {w : State} {base T : Addr} {B i c : Nat} (hi : i < st) (hc : c + 1 < K.J)
    (iw : HCurveInputsI K C tbl base T B hb st bAt w) (gw : w.gpr .r31 = BitVec.ofNat 64 c)
    (qa : QAt K C base w (zmul (hDig B K.w st c i) P))
    (jp : (1 ≤ c ∨ i + 1 < st) →
      JAt K C base w A (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i c) P)) :
    WP isa (if decide (i + 1 = st) then
        .ite (.zero .d .r31) (.block (copyPt K.L.M.n A K.Q)) (fprog K.F (jmaddIP K.L.S A K.Q))
      else fprog K.F (jmaddIP K.L.S A K.Q)) w
      fun a => Rk fnClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧
        PV K a.mem base K.L.R = PV K w.mem base K.L.R ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a A (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (c + 1)) P) := by
  obtain hP := h.hamb.onP
  have hJ2 := h.J2
  obtain jm : (1 ≤ c ∨ i + 1 < st) → WP isa (fprog K.F (jmaddIP K.L.S A K.Q)) w
      fun a => Rk fnClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧
        PV K a.mem base K.L.R = PV K w.mem base K.L.R ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
        JAt K C base a A (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (c + 1)) P) := fun hg => by
    obtain ⟨hne, -, hA0⟩ := hamb_acc_ne (t := K.w) (s := st) (nc := K.J) hC hP h.hamb.dbl hS.nG hS.n0
      hS.cop hS.odd h.st1 (by have := h.w2; omega_using [this]) hJ2 hS.bound hi hc B
    refine WP.mono (jmaddAI_ok h hA hC hS.am3 iw (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
      (jp hg) qa (hA0 hg) hne) fun a ⟨ka, ua, qa', ra, pa⟩ => ⟨ka, ua, ra, qa', ?_⟩
    rw [hPre_succ, ← Int.add_assoc, ← hC.add_zmul hP]
    exact pa
  by_cases hf : i + 1 = st
  · simp only [decide_eq_true hf, ↓reduceIte]
    apply WP.ite (decide (c = 0)) (eval_zero_ofNat gw (by omega_using [hc, h.J15]))
    · intro hc0
      obtain rfl : c = 0 := of_decide_eq_true hc0
      obtain qa4 := q_al h
      obtain aa4 := hA.al
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at qa4 aa4
      refine WP.mono (copyI_ok h hA iw.wsr (o := A) (a := K.Q) slA_A (slA_Q h) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨aa4.1, aa4.2.1, aa4.2.2, qa4.1, qa4.2.1, qa4.2.2⟩) (A_ne3 h hA) (A_ne_Q h hA))
        fun a ⟨ka, oa, ca, kp⟩ =>
        ⟨ka.rk (by decide), (show Unch base _ w.mem a.mem from oa).mono fun w hw => List.mem_append_right _ hw,
          PV.of_words fun x hx => kp x (slA_R x hx) fun ha => A_ne_lad h hA ha (R_lad hx) rfl,
          PV.of_words fun x hx => kp x (slA_Q h x hx) fun ha => A_ne_Q h hA x ha x hx rfl, ?_⟩
      rw [hf, hAccJ_top, Int.mul_zero, Int.zero_add,
        show hPre B K.w st i (0 + 1) = hDig B K.w st 0 i by simp [hPre, isum]]
      exact qa.jat.congr ca
    · intro hc0
      exact jm (.inl (Nat.pos_of_ne_zero (of_decide_eq_false hc0)))
  · simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte]
    exact jm (.inr (by omega_using [hf, hi]))

/-- Comb `c` of round `i`: its entry, then the branch, then the counter. -/
theorem stepBI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C) (hS : HSafe C K.J K.w st)
    {s₀ s : State} {base T : Addr} {B i c : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hi : i < st) (hc : c < K.J) (I : BInvI K C P tbl base T B hb st bAt A s₀ i c s) :
    WP isa (K.stepBI hb st i (decide (i + 1 = st)) A) s fun t =>
      BInvI K C P tbl base T B hb st bAt A s₀ i (c + 1) t ∧
        t.gpr .r6 = BitVec.ofNat 64 (c + 1) - BitVec.ofNat 64 K.J := by
  apply WP.of_syms
  unfold TCombCfg.stepBI
  obtain ⟨Ib, Ig, Ip, Ir, -⟩ := I
  have hJ2 := h.J2
  have hJ15 := h.J15
  obtain ⟨hown, -, -⟩ := h.layout.nums
  obtain hle := hA.le
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hle
  refine WP.seq (WP.mono_syms (hentryI_ok K h hC Ib.inp hi hc Ig hd)
    fun v ⟨kv, ov, rv, lv, pv, zv⟩ syv => ?_)
  have nwv := Ib.inp.wsr.nowrap
  obtain gv : v.gpr .r31 = BitVec.ofNat 64 c := by rw [kv.g, Ig]
  obtain iv := keepA h hA Ib.inp hd kv (by decide) (unch_lwA_of ov) syv
  obtain eav : PV K v.mem base A = PV K s.mem base A := PV.of_words fun x hx =>
    ov.wordsVal (hA.wx x hx) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega_using [hle, hown])
  obtain erv : PV K v.mem base K.L.R = PV K s.mem base K.L.R := PV.of_words rv
  refine WP.seq (WP.mono_syms (cIs_ok (v := K.J - 1) (by omega_using [hJ15]) gv) fun w ⟨zw, kw, mw⟩ syw => ?_)
  obtain iw := keepA h hA iv hd (kw.rk (rs' := fnClob)) (by decide) (by rw [mw]; exact Unch.refl _ _ _) syw
  obtain gw : w.gpr .r31 = BitVec.ofNat 64 c := by rw [kw.g, gv]
  obtain ewv : ∀ p, PV K w.mem base p = PV K v.mem base p := fun p => by rw [mw]
  obtain qw : QAt K C base w (zmul (hDig B K.w st c i) P) :=
    QAt.congr (s := v) (ewv _) ⟨⟨lv, zv⟩, ⟨lv, pv⟩⟩
  obtain branch : WP isa (.ite (.zero .d .r6)
      (if decide (i + 1 = st) then .block (copyPt K.L.M.n K.L.R K.Q)
        else fprog K.F (jmaddIP K.L.S K.L.R K.Q))
      (if decide (i + 1 = st) then
        .ite (.zero .d .r31) (.block (copyPt K.L.M.n A K.Q)) (fprog K.F (jmaddIP K.L.S A K.Q))
        else fprog K.F (jmaddIP K.L.S A K.Q))) w fun a =>
      Rk fnClob w a ∧ Unch base (lwA K A) w.mem a.mem ∧ PV K a.mem base K.Q = PV K w.mem base K.Q ∧
      ((1 ≤ c + 1 ∨ i + 1 < st) → JAt K C base a A
        (zmul (2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min (c + 1) (K.J - 1))) P)) ∧
      ((i + 1 < st ∨ c + 1 = K.J) → JAt K C base a K.L.R
        (zmul (2 * hAccT B K.w st K.J (i + 1) +
          (if c + 1 = K.J then hDig B K.w st (K.J - 1) i else 0)) P)) := by
    apply WP.ite (decide (c = K.J - 1)) (eval_zero_sub zw (by omega_using [hc, hJ15]) (by omega_using [hJ15]))
    · intro hd'
      obtain ht : c = K.J - 1 := of_decide_eq_true hd'
      rw [ht] at qw
      refine WP.mono (topBI_ok h hA hC hS hi iw qw fun hi1 => ?_) fun a ⟨ka, ua, pa, qa, ra⟩ =>
        ⟨ka, ua, qa, fun _ => ?_, fun _ => ?_⟩
      · obtain j := Ir (.inl hi1)
        rw [ite_eq_right (by omega_using [ht, hJ2]), Int.add_zero] at j
        exact j.congr ((ewv _).trans erv)
      · obtain j := Ip (.inl (by omega_using [ht, hJ2]))
        rw [show min (c + 1) (K.J - 1) = min c (K.J - 1) by omega_using [ht, hJ2]]
        exact j.congr (pa.trans ((ewv _).trans eav))
      · rw [ite_eq_left (by omega_using [ht, hJ2])]
        exact ra
    · intro hd'
      obtain ht : c ≠ K.J - 1 := of_decide_eq_false hd'
      refine WP.mono (lowBI_ok h hA hC hS hi (by omega_using [ht, hc]) iw gw qw fun hg => ?_)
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
  obtain ga : a.gpr .r31 = BitVec.ofNat 64 c := by rw [ka.g, gw]
  refine WP.mono_syms (cNext_ok hJ15 ga) fun t ⟨gt, zt, kt, mt⟩ syt _ => ⟨⟨?_, gt, ?_, ?_, ?_⟩, zt⟩
  · refine Ib.next h hA hd ?_ ?_ (by rw [syt, sya, syw, syv])
    · exact (kv.mono (by decide)).trans ((kw.rk (by decide)).trans ((ka.mono (by decide)).trans
        (kt.rk (by decide))))
    · rw [mt]
      exact unch_lwA (unch_lwA_of ov) (by rw [← mw]; exact ua)
  · intro g; exact (pa g).congr (by rw [mt])
  · intro g; exact (ra g).congr (by rw [mt])
  · intro _; exact (qw.1.congr qa).congr (by rw [mt])

/-- A round's combs from the first up. -/
theorem stepLoopBI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C)
    (hS : HSafe C K.J K.w st) {s₀ s : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (hi : i < st) (I : BInvI K C P tbl base T B hb st bAt A s₀ i 0 s) :
    WP isa (.loop (K.stepBI hb st i (decide (i + 1 = st)) A) (.nonzero .d .r6)) s
      fun t => BInvI K C P tbl base T B hb st bAt A s₀ i K.J t := by
  have hJ2 := h.J2
  exact upLoop_ok (Inv := BInvI K C P tbl base T B hb st bAt A s₀ i)
    (fun c t hc L => stepBI_ok h hA hC hS hd hi hc L) (fun t L => L) (by omega_using [hJ2])
    (by have := h.J15; omega_using [this]) I

end

/-! ## The rounds -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat} {A : Pt}

/-- Before round `k - 1`: below round `st - 1`, `A` holds `[hAccJ k]P`, `R`
`[hAccT k]P`, and `Q` an affine entry. -/
def BRoundsI (K : TCombCfg) (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (base T : Addr)
    (B hb st bAt : Nat) (A : Pt) (s₀ : State) (k : Nat) (s : State) : Prop :=
  ABaseI K C tbl base T B hb st bAt A s₀ s ∧
  (k < st → JAt K C base s A (zmul (hAccJ B K.w st K.J k) P) ∧
    JAt K C base s K.L.R (zmul (hAccT B K.w st K.J k) P) ∧ QOk K C base s)

/-- Round `i`: the doublings (below round `st - 1`), then its combs. -/
theorem roundBI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C)
    (hS : HSafe C K.J K.w st) {s₀ : State} {base T : Addr} {B i : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) (hi : i < st)
    {s : State} (I : BRoundsI K C P tbl base T B hb st bAt A s₀ (i + 1) s) :
    WP isa (K.roundBI hb st i A) s fun t => BRoundsI K C P tbl base T B hb st bAt A s₀ i t := by
  apply WP.of_syms
  unfold TCombCfg.roundBI
  obtain ⟨Ib, Ia⟩ := I
  have hJ2 := h.J2
  obtain hP := h.hamb.onP
  obtain hI0 : WP isa (if i + 1 = st then .block [] else fprog K.F (dblJMulT K.L.S A ++ dblJMulT K.L.S K.L.R))
      s fun v => v.syms = s.syms → ABaseI K C tbl base T B hb st bAt A s₀ v ∧
        (i + 1 < st → JAt K C base v A (zmul (2 * hAccJ B K.w st K.J (i + 1)) P) ∧
          JAt K C base v K.L.R (zmul (2 * hAccT B K.w st K.J (i + 1)) P) ∧ QOk K C base v) := by
    by_cases hl : i + 1 = st
    · simp only [hl, ↓reduceIte]
      exact WP.block_nil fun _ => ⟨Ib, fun g => absurd g (by omega_using [hl])⟩
    · simp only [hl, ↓reduceIte]
      have hk : i + 1 < st := by omega_using [hl, hi]
      obtain ⟨ja, jr, qo⟩ := Ia hk
      refine WP.mono_syms (dblI_ok h hA hC hS.am3 Ib.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _)
        ja jr) fun v ⟨kv, uv, qv, av, rv⟩ syv _ =>
          ⟨Ib.next h hA hd (kv.mono (by decide)) uv syv, fun _ => ⟨?_, ?_, qo.congr qv⟩⟩
      · rw [show 2 * hAccJ B K.w st K.J (i + 1) = hAccJ B K.w st K.J (i + 1) + hAccJ B K.w st K.J (i + 1) by
          omega_using [], ← hC.add_zmul hP]
        exact av
      · rw [show 2 * hAccT B K.w st K.J (i + 1) = hAccT B K.w st K.J (i + 1) + hAccT B K.w st K.J (i + 1) by
          omega_using [], ← hC.add_zmul hP]
        exact rv
  refine WP.seq (WP.mono_syms hI0 fun v Iv syv => ?_)
  obtain ⟨Ivb, Iva⟩ := Iv syv
  refine WP.seq (wp_step (exec_li (by decide)) (WP.block_nil ?_))
  generalize hu : v.write .r31 (BitVec.ofNat 64 0) = u
  obtain ku : Kp [.r31] v u := by rw [← hu]; exact Kp.write _ _ (by decide)
  obtain mu : u.mem = v.mem := by rw [← hu]; rfl
  obtain eu : ∀ p, PV K u.mem base p = PV K v.mem base p := fun p => by rw [mu]
  obtain I0 : BInvI K C P tbl base T B hb st bAt A s₀ i 0 u := by
    refine ⟨Ivb.next h hA hd (ku.rk (by decide)) (by rw [mu]; exact Unch.refl _ _ _) (by rw [← hu]; rfl),
      by rw [← hu]; simp only [write_gpr, ite_true], fun g => ?_, fun g => ?_, fun g => absurd g (by decide)⟩
    · obtain hk : i + 1 < st := g.resolve_left (by decide)
      rw [Nat.zero_min, show hPre B K.w st i 0 = 0 by simp [hPre, isum], Int.add_zero]
      exact (Iva hk).1.congr (eu _)
    · obtain hk : i + 1 < st := g.resolve_right (by omega_using [hJ2])
      rw [ite_eq_right (by omega_using [hJ2]), Int.add_zero]
      exact (Iva hk).2.1.congr (eu _)
  refine WP.mono_syms (stepLoopBI_ok h hA hC hS hd hi I0) fun w Iw _ _ => ?_
  obtain ⟨Iwb, -, Iwp, Iwr, Iwq⟩ := Iw
  refine ⟨Iwb, fun _ => ⟨?_, ?_, Iwq (by omega_using [hJ2])⟩⟩
  · obtain j := Iwp (.inl (by omega_using [hJ2]))
    rw [show 2 * hAccJ B K.w st K.J (i + 1) + hPre B K.w st i (min K.J (K.J - 1)) = hAccJ B K.w st K.J i by
        rw [hAccJ_step hi, show min K.J (K.J - 1) = K.J - 1 by omega_using [hJ2]]
        omega_using []] at j
    exact j
  · obtain j := Iwr (.inr rfl)
    rw [ite_eq_left rfl, show 2 * hAccT B K.w st K.J (i + 1) + hDig B K.w st (K.J - 1) i = hAccT B K.w st K.J i by
        rw [hAccT_step hi]; omega_using []] at j
    exact j

/-- The rounds `k - 1` down to `0`. -/
theorem roundsBI_ok (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C)
    (hS : HSafe C K.J K.w st) {s₀ : State} {base T : Addr} {B : Nat}
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩) :
    ∀ k, k ≤ st → ∀ {s : State}, BRoundsI K C P tbl base T B hb st bAt A s₀ k s →
      WP isa (K.roundsBI hb st A k) s fun t => BRoundsI K C P tbl base T B hb st bAt A s₀ 0 t
  | 0, _, _, I => WP.block_nil I
  | k + 1, hk, _, I => by
    rw [TCombCfg.roundsBI]
    exact WP.seq (WP.mono (roundBI_ok h hA hC hS hd (by omega_using [hk]) I) fun t It =>
      roundsBI_ok h hA hC hS hd k (by omega_using [hk]) It)

/-- Hamburg's signed comb with the formulas inlined and one Jacobian
accumulator `A`: `R = [hHi 0]P`, from the `w st J` bits of `B` at `hb`,
reduced, with only the registers of `powClob`, `bAt`, `A` and the ladder's
writes changed, as `combHI_ok`. -/
theorem combBI_ok (K : TCombCfg) {C : Curve} {P : Point C} {tbl : List (List (Nat × Nat))} {st hb bAt : Nat}
    {A : Pt} (h : HConfigI K C P tbl st hb bAt) (hA : AccOk K bAt hb A) (hC : Law C) (hS : HSafe C K.J K.w st)
    {s : State} {base T : Addr} {B : Nat} (hw : WsReg s base)
    (ht : TableMem s T (tableWords K C tbl)) (sym : s.syms K.tsym = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (bits : ∀ q < K.w * st * K.J, s.mem (off base (hb + q)) = if B.testBit q then 1 else 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = C.a * 2 ^ (64 * K.L.M.n) % C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * C.b) * 2 ^ (64 * K.L.M.n) % C.p)
    {bm : Nat} (hbm : bm = C.b * 2 ^ (64 * K.L.M.n) % C.p) :
    WP isa (K.combBI hb st (CombForm.ofA C.p C.a) bAt bm A) s fun t =>
      Rk powClob s t ∧ Unch base ((bAt, 8 * K.L.M.n) :: lwA K A) s.mem t.mem ∧
      (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < C.p) ∧
      Rep C (tmv C K.L.M.n base t K.L.R.x) (tmv C K.L.M.n base t K.L.R.y) (tmv C K.L.M.n base t K.L.R.z)
        (zmul (hHi B K.w st K.J 0) P) := by
  apply WP.of_syms
  unfold TCombCfg.combBI
  have nowrap := hw.nowrap
  have hbE := h.bitsEnd
  obtain ho : own K.L.M.n ≤ 4096 := Nat.sub_le _ _
  obtain hbL := h.bLe
  obtain ⟨-, lo, -⟩ := h.layout.nums
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨-, -, -, -, -, -, -, ⟨z, -⟩, ⟨a, -⟩, ⟨b, -⟩⟩ := lo
  -- For `a = -3`, `b` to `bAt`.
  obtain bmlt : bm < 2 ^ (64 * K.L.M.n) := by
    rw [hbm]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_lt h.modulus.m_lt)
  refine WP.seq (WP.mono_syms (formSetupI_ok K hw (CombForm.ofA C.p C.a)
    (by omega_using [hbL, ho]) bmlt) fun u ⟨ku, ob, bv, bm'⟩ syu => ?_)
  obtain ou : Unch base [(bAt, 8 * K.L.M.n)] s.mem u.mem := ob.unch
  obtain apB : ∀ x, (bAt + 8 * K.L.M.n ≤ x ∨ x + 8 * K.L.M.n ≤ bAt) →
      ∀ w ∈ [(bAt, 8 * K.L.M.n)], x + 8 * K.L.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
    intro x hx w hw'
    rw [List.mem_singleton] at hw'
    subst hw'
    exact hx.symm
  obtain iu : HCurveInputsI K C tbl base T B hb st bAt u := by
    refine ⟨hw.of_kp ku, ht.unch (by rw [ku.rd, ku.wr]) ou (fun w hw' => by
        rw [List.mem_singleton] at hw'; subst hw'; dsimp only; omega_using [hbL, ho]) hd,
      by rw [syu]; exact sym, ?_, ?_, ?_, ?_⟩
    · rw [ou.wordsVal (apB _ h.bZero) (by omega_using [z, ho]), zero]
    · intro q hq
      rw [ou.byte (fun w hw' => by
          rw [List.mem_singleton] at hw'; subst hw'; dsimp only
          rcases h.bBits with e | e
          · exact .inl (by omega_using [e, hq])
          · exact .inr (by omega_using [e])) (by omega_using [hbE, hq]), bits q hq]
    · rw [ou.wordsVal (apB _ (h.bSlots _ (ladR_slots K.L _ (by simp [ladR, ladRo])))) (by omega_using [a, ho]),
        coeffA]
    · by_cases hf3 : CombForm.ofA C.p C.a = .m3
      · rw [hf3]
        show wordsVal u.mem base bAt K.L.M.n = C.b * 2 ^ (64 * K.L.M.n) % C.p
        rw [bv hf3, hbm]
      · obtain ⟨e1, e2⟩ := formSI_b3_ne K hf3 bAt C.b
        rw [e1, e2, bm' hf3, coeffB]
  obtain I₀ : BRoundsI K C P tbl base T B hb st bAt A u st u :=
    ⟨⟨iu, Rk.refl _ _, Unch.refl _ _ _⟩, fun g => absurd g (Nat.lt_irrefl _)⟩
  refine WP.seq (WP.mono_syms (roundsBI_ok h hA hC hS hd st (Nat.le_refl _) I₀) fun t ⟨Ib, Ia⟩ syt => ?_)
  obtain ⟨ja, jr, -⟩ := Ia h.st1
  obtain hP := h.hamb.onP
  have hJ2 := h.J2
  obtain hw1 : 1 ≤ K.w := by have := h.w2; omega_using [this]
  -- Neither accumulator is `O`.
  obtain hA0 : zmul (hAccJ B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_acc_ne (c := K.J - 2) hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd h.st1 hw1 hJ2
      hS.bound h.st1 (by omega_using [hJ2]) B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_assoc, ← hPre_succ, show K.J - 2 + 1 = K.J - 1 by omega_using [hJ2], Int.add_comm,
      Nat.zero_add, ← hAccJ_step h.st1] at e
  obtain hT0 : zmul (hAccT B K.w st K.J 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_top_ne (nc := K.J) hC hP h.hamb.dbl hS.nG hS.n0 hS.cop hS.odd h.st1 hw1
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_using [hJ2]))) hS.bound) h.st1 B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_comm, Nat.zero_add, ← hAccT_step h.st1] at e
  refine WP.mono_syms (sumI_ok h hA hC Ib.inp (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) ja jr hA0 hT0)
    fun t' ⟨kt, ut, rt⟩ _ _ => ⟨(ku.rk (by decide)).trans (Ib.keep.trans (kt.mono (by decide))),
      (ou.trans (Ib.unch.trans ut)).cover fun w hw => ⟨w, by
        rcases List.mem_append.mp hw with h1 | h1
        · rw [List.mem_singleton] at h1; subst h1; exact List.mem_cons_self
        · rcases List.mem_append.mp h1 with h2 | h2 <;> exact List.mem_cons_of_mem _ h2,
        Nat.le_refl _, Nat.le_refl _⟩, rt.1, ?_⟩
  rw [hHi_split (by omega_using [hJ2]), ← hC.add_zmul hP]
  exact rt.2

end

end VG.Proof.Weierstrass.PPC64LE.TCombAI
