module

public import VerifiedGarbage.Impl.Ed448.AArch64.Sparse
public import VerifiedGarbage.Impl.Ed448.AArch64.VerifyWindow
public import VerifiedGarbage.Proof.Ed448.AArch64.Point56.AsFn
public import VerifiedGarbage.Proof.Ed448.AArch64.Point56.Call
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Core
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Joint
public import VerifiedGarbage.Proof.Ed448.AArch64.Sparse.Normalize
public import VerifiedGarbage.Proof.Ed448.AArch64.Window.Front
public import VerifiedGarbage.Proof.Ed448.AArch64.Window.Table
public import VerifiedGarbage.Proof.Ed448.Ref
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.X448.AArch64.Base.AddDefs
public import VerifiedGarbage.Proof.X448.AArch64.Mem
public import VerifiedGarbage.Spec.Ed448.Contract
public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.TCB.AArch64.Target
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import VerifiedGarbage.Proof.Ed448.AArch64.Point56.MulSlots
import VerifiedGarbage.Proof.Ed448.AArch64.Window.Result
import VerifiedGarbage.Proof.Ed448.AArch64.Window.TableInit
import VerifiedGarbage.Proof.Ed448.Group.Decode
import VerifiedGarbage.Proof.Ed448.Group.Projective
import VerifiedGarbage.Proof.Ed448.Scalar
import VerifiedGarbage.Proof.Ed448.WnafWide.Limit
import VerifiedGarbage.Proof.Ed448.WnafWide.Word
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.X448.AArch64.Iter

/-! ### `Ed448.AArch64.Window.Spec`, which the modules that import this one used -/

section

/-!
# Ed448 verification on AArch64: the equation, by the group law

Untrusted: everything here is checked by Lean. The group law's step from the
code's comparison of `[4]([S]B + [k](-A))` with `[4]R` to the specification's
equation (`four_iff`).
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Window

open VG.Proof.Ed448 (Rep dZ double double_rep identity_rep pointMul_rep pointAdd_rep pointEqual_rep
  decodePoint_rep baseAff basePoint_rep)
open VG.Proof.EdwardsLaw (EPoint)
open VG.Spec.Ed448 (Point)
open VG.Proof.X448 (addPt addPt_rep)

/-- `4 (x + y) = 4 z` exactly when `4 x = 4 z + 4 (-y)`. -/
theorem four_iff (x y z : EPoint dZ) :
    x + y + (x + y) + (x + y + (x + y)) = z + z + (z + z) ↔
      (4 : Nat) • x = (4 : Nat) • z + (4 : Nat) • (-y) := by
  have e1 : x + y + (x + y) + (x + y + (x + y)) = (4 : Nat) • x + (4 : Nat) • y := by abel
  have e2 : z + z + (z + z) = (4 : Nat) • z := by abel
  rw [e1, e2, smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]

end VG.Proof.Ed448.AArch64.Window

end

end

/-! Retain the existing cofactor comparison after joint scalar multiplication. -/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64 (RX RY CAN)
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.X448.AArch64 (slot ACC)
open VG.Impl.X448.AArch64.Base (constSlot)
open VG.Proof.X448.AArch64 (Scr Keeps Outside2 limbs word)
open VG.Proof.X448.AArch64.Weak (Index)
open VG.Proof.X448.AArch64.Fast (BEnv Bnd FKeep Same)
open VG.Proof.Curve448.AArch64.Fast (Mb Ib)
open VG.Proof.X448.AArch64.Base (pt zero_env constSlot_ok bnd_of_words F_of_words)
open VG.Proof.Ed448.AArch64.Window (Cross dbl2 copy3_ok copyS_ok pt_of_limbs bnd_copy
  crossClob crossClob_clob crossClob_ckeep dblEnv_345 dblPt_eq FV_of_limbs)
open VG.Proof.Ed448.AArch64.Point56 (mulOpK)
open VG.Spec.Ed448 (Point)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E
local notation "FV" => VG.Proof.X448.AArch64.Weak.F

theorem cross_ok {s:State} {base:Addr} (hs:Scr s base) (hb:BEnv s.mem base)
    (hz5:Bnd Mb s.mem base (slot 5)) (h20:EV s.mem base 20=1)
    (hrx:∀ i<8,limbs s.mem base RX i<Ib) (hry:∀ i<8,limbs s.mem base RY i<Ib) :
    WP isa cross s fun t =>
      Scr t base ∧ Keeps crossClob s t ∧ Outside2 base 64 2816 ACC 1152 s.mem t.mem ∧
      Cross (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5) ⟨FV s.mem base RX,FV s.mem base RY,1⟩ (EV t.mem base) ∧
      (∀ i:Index,12 ≤ i.val → i.val<16 → Bnd Mb t.mem base (slot i.val)):=by
  unfold cross
  -- `Q`, doubled twice.
  rw [WP.seq_iff]
  refine WP.mono (Point56.doubleCall_ok hs hb hz5) fun t3 ⟨k3, b3, s3, _, _, m3, e3, _⟩ => ?_
  obtain hs3 := k3.scr hs
  obtain one3 : EV t3.mem base 20 = 1 := by rw [Same.env s3 (i := 20) (by decide)]; exact h20
  rw [WP.seq_iff]
  refine WP.mono (Point56.doubleCall_ok hs3 b3 m3) fun t4 ⟨k4, b4, s4, _, _, _, e4, _⟩ => ?_
  obtain hs4 := k4.scr hs3
  obtain one4 : EV t4.mem base 20 = 1 := by rw [Same.env s4 (i := 20) (by decide)]; exact one3
  obtain q4 : VG.Proof.X448.AArch64.Base.pt (EV t4.mem base) 3 4 5 = dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5) := by
    rw [e4, dblEnv_345, one3, dblPt_eq, e3, dblEnv_345, h20, dblPt_eq]; rfl
  -- `Q` to slots 0–2, and `R` into slots 3–5.
  rw [WP.seq_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (copy3_ok hs4 0 3 (by decide) (by decide) (by decide)) fun t5 ⟨v5, o5, f5, k5⟩ => ?_
  obtain hs5 := hs4.of_keeps k5 (by decide)
  -- `RX` and `RY`, kept by every step so far.
  obtain mR : ∀ o, o = RX ∨ o = RY → ∀ i < 8, limbs t5.mem base o i = limbs s.mem base o i := fun o ho i hi => by
    obtain hn : o + 8 * i + 8 ≤ 8192 := by rcases ho with rfl | rfl <;> simp only [RX, RY, CAN] <;> omega_arith
    refine congrArg BitVec.toNat ?_
    rw [f5.word (Or.inr (by rcases ho with rfl | rfl <;> simp only [slot, RX, RY, CAN] <;> omega_arith)) hn,
      k4.mem.word (Or.inr (by rcases ho with rfl | rfl <;> simp only [RX, RY, CAN] <;> omega_arith))
        (Or.inr (by rcases ho with rfl | rfl <;> simp only [RX, RY, CAN, ACC] <;> omega_arith)) hn,
      k3.mem.word (Or.inr (by rcases ho with rfl | rfl <;> simp only [RX, RY, CAN] <;> omega_arith))
        (Or.inr (by rcases ho with rfl | rfl <;> simp only [RX, RY, CAN, ACC] <;> omega_arith)) hn]

  refine WP.mono (copyS_ok hs5 (o := slot 3) (a := RX) (by decide) (by decide) (by decide) (by decide) (by decide))
    fun t6 ⟨v6, o6, k6⟩ => ?_
  obtain hs6 := hs5.of_keeps k6 (by decide)
  refine WP.mono (copyS_ok hs6 (o := slot 4) (a := RY) (by decide) (by decide) (by decide) (by decide) (by decide))
    fun t7 ⟨v7, o7, k7⟩ => ?_
  obtain hs7 := hs6.of_keeps k7 (by decide)
  refine WP.mono (constSlot_ok hs7 (o := slot 5) (by decide) (by decide) 1) fun t8 ⟨v8, o8, k8⟩ => ?_
  obtain hs8 := hs7.of_keeps k8 (by decide)
  obtain keep8 : ∀ i : Index, i ≠ 3 → i ≠ 4 → i ≠ 5 → ∀ j < 8,
      limbs t8.mem base (slot i.val) j = limbs t5.mem base (slot i.val) j := fun i h3 h4 h5 j hj => by
    have := i.isLt
    obtain n3 : i.val ≠ 3 := fun e => h3 (Fin.ext e)
    obtain n4 : i.val ≠ 4 := fun e => h4 (Fin.ext e)
    obtain n5 : i.val ≠ 5 := fun e => h5 (Fin.ext e)
    rw [o8.limbs (by simp only [slot]; omega_arith) (by simp only [slot]; omega_arith) (by omega_arith),
      o7.limbs (by simp only [slot]; omega_arith) (by simp only [slot]; omega_arith) (by omega_arith),
      o6.limbs (by simp only [slot]; omega_arith) (by simp only [slot]; omega_arith) (by omega_arith)]
  obtain l3 : ∀ j < 8, limbs t8.mem base (slot 3) j = limbs s.mem base RX j := fun j hj => by
    rw [o8.limbs (by decide) (by decide) (by omega_arith), o7.limbs (by decide) (by decide) (by omega_arith), v6 j hj,
      mR _ (.inl rfl) j hj]
  obtain l4 : ∀ j < 8, limbs t8.mem base (slot 4) j = limbs s.mem base RY j := fun j hj => by
    rw [o8.limbs (by decide) (by decide) (by omega_arith), v7 j hj,
      o6.limbs (by simp only [RY, CAN]; decide) (by simp only [RY, CAN]; decide) (by omega_arith), mR _ (.inr rfl) j hj]
  obtain l0 : ∀ c < 3, ∀ j < 8, limbs t8.mem base (slot (0 + c)) j = limbs t4.mem base (slot (3 + c)) j :=
    fun c hc j hj => by
      rw [show limbs t8.mem base (slot (0 + c)) j = limbs t8.mem base (slot (⟨0 + c, by omega_arith⟩ : Index).val) j
        from rfl, keep8 _ (by intro h; simp [Fin.ext_iff] at h; omega_arith) (by intro h; simp [Fin.ext_iff] at h; omega_arith)
        (by intro h; simp [Fin.ext_iff] at h; omega_arith) j hj]
      exact v5 c hc j hj
  obtain b8 : BEnv t8.mem base := by
    intro i
    by_cases h3 : i = 3
    · subst h3; exact fun j hj => by show limbs t8.mem base (slot 3) j < Ib; rw [l3 j hj]; exact hrx j hj
    by_cases h4 : i = 4
    · subst h4; exact fun j hj => by show limbs t8.mem base (slot 4) j < Ib; rw [l4 j hj]; exact hry j hj
    by_cases h5 : i = 5
    · subst h5; exact bnd_of_words v8
    · refine fun j hj => ?_
      rw [keep8 i h3 h4 h5 j hj]
      by_cases h : i.val < 0 ∨ 0 + 3 ≤ i.val
      · rw [o5 i h j hj]; exact b4 i j hj
      · have : i.val = 0 + i.val := by omega_arith
        show limbs t5.mem base (slot i.val) j < Ib
        rw [this, v5 _ (by omega_arith) j hj]; exact b4 ⟨3 + i.val, by omega_arith⟩ j hj
  obtain e8 : ∀ i : Index, i ≠ 3 → i ≠ 4 → i ≠ 5 → EV t8.mem base i = EV t5.mem base i := fun i h3 h4 h5 =>
    congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr (keep8 i h3 h4 h5))
  obtain r8 : VG.Proof.X448.AArch64.Base.pt (EV t8.mem base) 3 4 5 = ⟨FV s.mem base RX, FV s.mem base RY, 1⟩ := by
    show (⟨FV t8.mem base (slot 3), FV t8.mem base (slot 4), FV t8.mem base (slot 5)⟩ : Point) = _
    rw [FV_of_limbs l3, FV_of_limbs l4, F_of_words v8]
  obtain q8 : VG.Proof.X448.AArch64.Base.pt (EV t8.mem base) 0 1 2 = dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5) := by
    rw [pt_of_limbs (x := 0) (y := 1) (z := 2) (x' := 3) (y' := 4) (z' := 5) l0 rfl rfl rfl rfl rfl rfl, q4]
  obtain one8 : EV t8.mem base 20 = 1 := by
    rw [e8 20 (by decide) (by decide) (by decide)]
    rw [show EV t5.mem base 20 = EV t4.mem base 20 from
      congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr (o5 20 (by decide)))]
    exact one4
  obtain z8 : Bnd Mb t8.mem base (slot (5 : Index).val) := fun j hj => by
    show (word t8.mem base (slot 5 + 8 * j)).toNat < Mb
    rw [v8 j hj]; exact Nat.lt_of_lt_of_le (VG.Proof.X448.AArch64.Base.limb_lt _ _) (by decide)
  -- `R`, doubled twice.
  rw [WP.seq_iff]
  refine WP.mono (Point56.doubleCall_ok hs8 b8 z8) fun t9 ⟨k9, b9, s9, _, _, m9, e9, _⟩ => ?_
  obtain hs9 := k9.scr hs8
  obtain one9 : EV t9.mem base 20 = 1 := by rw [Same.env s9 (i := 20) (by decide)]; exact one8
  rw [WP.seq_iff]
  refine WP.mono (Point56.doubleCall_ok hs9 b9 m9) fun t10 ⟨k10, b10, s10, _, _, _, e10, _⟩ => ?_
  obtain hs10 := k10.scr hs9
  obtain r10 : VG.Proof.X448.AArch64.Base.pt (EV t10.mem base) 3 4 5 = dbl2 ⟨FV s.mem base RX, FV s.mem base RY, 1⟩ := by
    rw [e10, dblEnv_345, one9, dblPt_eq, e9, dblEnv_345, one8, dblPt_eq, r8]; rfl
  obtain q10 : VG.Proof.X448.AArch64.Base.pt (EV t10.mem base) 0 1 2 = dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5) := by
    rw [← q8]; simp only [VG.Proof.X448.AArch64.Base.pt]
    rw [Same.env s10 (i := 0) (by decide), Same.env s10 (i := 1) (by decide), Same.env s10 (i := 2) (by decide),
      Same.env s9 (i := 0) (by decide), Same.env s9 (i := 1) (by decide), Same.env s9 (i := 2) (by decide)]
  -- The products.
  refine mulOpK hs10 b10 12 0 5 (Or.inr (by decide)) fun t11 k11 b11 m12 s11 e11 => ?_
  obtain hs11 := k11.scr hs10
  refine mulOpK hs11 b11 13 3 2 (Or.inr (by decide)) fun t12 k12 b12 m13 s12 e12 => ?_
  obtain hs12 := k12.scr hs11
  refine mulOpK hs12 b12 14 1 5 (Or.inr (by decide)) fun t13 k13 b13 m14 s13 e13 => ?_
  obtain hs13 := k13.scr hs12
  refine mulOpK hs13 b13 15 4 2 (Or.inr (by decide)) fun t k14 b14 m15 s14 e14 => WP.block_nil ?_
  obtain qx : EV t10.mem base 0 = (dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5)).X :=
    congrArg Point.X q10
  obtain qy : EV t10.mem base 1 = (dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5)).Y :=
    congrArg Point.Y q10
  obtain qz : EV t10.mem base 2 = (dbl2 (VG.Proof.X448.AArch64.Base.pt (EV s.mem base) 3 4 5)).Z :=
    congrArg Point.Z q10
  obtain rx : EV t10.mem base 3 = (dbl2 ⟨FV s.mem base RX, FV s.mem base RY, 1⟩).X := congrArg Point.X r10
  obtain ry : EV t10.mem base 4 = (dbl2 ⟨FV s.mem base RX, FV s.mem base RY, 1⟩).Y := congrArg Point.Y r10
  obtain rz : EV t10.mem base 5 = (dbl2 ⟨FV s.mem base RX, FV s.mem base RY, 1⟩).Z := congrArg Point.Z r10
  obtain kf : FKeep base t10 t := k11.trans (k12.trans (k13.trans k14))
  refine ⟨kf.scr hs10, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have ka:Keeps crossClob s t5:=((crossClob_ckeep k3).trans (crossClob_ckeep k4)).trans
      (crossClob_clob k5)
    have kb:Keeps crossClob t5 t8:=((crossClob_clob k6).trans (crossClob_clob k7)).trans
      (k8.mono (by intro r hr;simp only [List.mem_singleton] at hr;subst r;decide))
    exact ((ka.trans kb).trans ((crossClob_ckeep k9).trans (crossClob_ckeep k10))).trans
      (kf.regs.mono (by decide))
  · have o58:Outside2 base 64 2816 ACC 1152 t4.mem t8.mem:=fun x a _ => by
      rw [o8 x (by simp only [slot] at a ⊢;omega_arith),o7 x (by simp only [slot] at a ⊢;omega_arith),
        o6 x (by simp only [slot] at a ⊢;omega_arith),f5 x (by simp only [slot] at a ⊢;omega_arith)]
    exact ((((k3.mem.trans k4.mem).trans o58).trans k9.mem).trans k10.mem).trans kf.mem
  · rw [Same.env s14 (i := 12) (by decide), Same.env s13 (i := 12) (by decide), Same.env s12 (i := 12) (by decide),
      e11, Fun.update_self, qx, rz]
  · rw [Same.env s14 (i := 13) (by decide), Same.env s13 (i := 13) (by decide), e12, Fun.update_self,
      Same.env s11 (i := 3) (by decide), Same.env s11 (i := 2) (by decide), rx, qz]
  · rw [Same.env s14 (i := 14) (by decide), e13, Fun.update_self, Same.env s12 (i := 1) (by decide),
      Same.env s11 (i := 1) (by decide), Same.env s12 (i := 5) (by decide), Same.env s11 (i := 5) (by decide), qy, rz]
  · rw [e14, Fun.update_self, Same.env s13 (i := 4) (by decide), Same.env s12 (i := 4) (by decide),
      Same.env s11 (i := 4) (by decide), Same.env s13 (i := 2) (by decide), Same.env s12 (i := 2) (by decide),
      Same.env s11 (i := 2) (by decide), ry, qz]
  · intro i h1 h2
    obtain hi : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by
      rcases i with ⟨i, hlt⟩; simp only [Fin.ext_iff] at h1 h2 ⊢; omega_arith
    rcases hi with rfl | rfl | rfl | rfl
    · exact s14.bnd (by decide) (s13.bnd (by decide) (s12.bnd (by decide) m12))
    · exact s14.bnd (by decide) (s13.bnd (by decide) m13)
    · exact s14.bnd (by decide) m14
    · exact m15

end VG.Proof.Ed448.AArch64.Sparse

end

/-! Complete sparse verification: decoding, the unreduced joint equation,
cofactoring, canonical checks and restoration of every callee-saved register. -/

-- Formerly `VerifiedGarbage/Proof/Ed448/AArch64/Sparse/Equation.lean`, which only this module imported.
section

/-! Relate the jointly computed point to the original cofactored RFC equation. -/

section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG
open VG.Proof.Ed448 (Rep dZ baseAff basePoint_rep pointMul_rep pointAdd_rep double_rep
  pointEqual_rep decodePoint_rep)
open VG.Proof.EdwardsLaw (EPoint)
open VG.Spec.Ed448 (Point)

theorem equation_eq {pk sig ch:List Byte} (hpk:pk.length=57) (hsig:sig.length=114)
    (hch:ch.length=57) {a r Q:Point} (ha:Spec.Ed448.decodePoint pk=some a)
    (hr:Spec.Ed448.decodePoint (sig.take 57)=some r)
    (hq:∀ aA:EPoint dZ,Rep a aA → Rep Q
      ((Spec.Ed448.decodeLE (sig.drop 57):Int) • baseAff+
        (Spec.Ed448.decodeLE ch:Int) • (-aA))) :
    Spec.Ed448.verifyEquation pk sig ch=
      (decide (Spec.Ed448.decodeLE (sig.drop 57)<Spec.Ed448.L) &&
        Spec.Ed448.pointEqual (VG.Proof.Ed448.double (VG.Proof.Ed448.double Q))
          (VG.Proof.Ed448.double (VG.Proof.Ed448.double r))) := by
  obtain ⟨aA,hA⟩:=decodePoint_rep ha
  obtain ⟨rA,hR⟩:=decodePoint_rep hr
  have hQ:=hq aA hA
  rw [natCast_zsmul,natCast_zsmul] at hQ
  have q4:=double_rep (double_rep hQ)
  have r4:=double_rep (double_rep hR)
  have s1:=pointMul_rep 4 (pointMul_rep (Spec.Ed448.decodeLE (sig.drop 57)) basePoint_rep)
  have s2:=pointAdd_rep (pointMul_rep 4 hR)
    (pointMul_rep 4 (pointMul_rep (Spec.Ed448.decodeLE ch) hA))
  unfold Spec.Ed448.verifyEquation
  simp only [hpk,hsig,hch,bne_self_eq_false,Bool.or_false,Bool.false_eq_true,↓reduceIte,ha,hr]
  refine congrArg (decide _ && ·) (Bool.eq_iff_iff.mpr ?_)
  rw [pointEqual_rep s1 s2,pointEqual_rep q4 r4,Window.four_iff]
  simp only [smul_neg,neg_neg]

end VG.Proof.Ed448.AArch64.Sparse
end

end

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Sparse

open VG VG.AArch64
open VG.Impl.Ed448.AArch64 (RX RY CAN KB TAB)
open VG.Impl.Ed448.AArch64.Sparse
open VG.Impl.Ed448.WnafWide (scalarLimit)
open VG.Impl.X448.AArch64 (slot ACC BITS)
open VG.Proof.X448.AArch64 (Scr Keeps Outside off ofs limbs)
open VG.Proof.X448.AArch64.Weak (Index)
open VG.Proof.Curve448.AArch64.Fast (Ib)
open VG.Proof.X448.AArch64.Base (pt)
open VG.Proof.Ed448.AArch64.Window (Persist slotPt wfront_ok wfinish_ok FV_of_limbs ib_of_limbs dbl2)
open VG.Spec.Ed448 (bytesAt decodeLE)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E
local notation "FV" => VG.Proof.X448.AArch64.Weak.F

private theorem bytes_len (m:Mem) (p:Addr) (n:Nat) : (bytesAt m p n).length=n:=by
  simp [bytesAt]

private theorem bytes_take (m:Mem) (p:Addr) : (bytesAt m p 114).take 57=bytesAt m p 57:=by
  simp [bytesAt,←List.map_take,List.take_range]

private theorem bytes_drop (m:Mem) (p:Addr) :
    (bytesAt m p 114).drop 57=bytesAt m (p+BitVec.ofNat 64 57) 57:=by
  refine List.ext_getElem (by simp [bytesAt]) fun i _ _ => ?_
  simp only [bytesAt,List.getElem_drop,List.getElem_map,List.getElem_range]
  rw [Offset.add_add]

private theorem byte_scalar_bound (m:Mem) (p:Addr) : decodeLE (bytesAt m p 57)<scalarLimit:=by
  have h:=VG.Proof.Ed448.decodeLE_lt' (bytesAt m p 57)
  rw [bytes_len,←WnafWide.scalarLimit_eq] at h
  exact h

theorem correct (hA:AffineOk) (hR:VG.Proof.Ed448.RecoverOk) {s:State} {base:Addr}
    (h3:s.gpr .x3=base) (hw:(⟨base,8192⟩:Region)∈s.wr) (hn:base.toNat+8192≤2^64)
    (rpk:∀ i<50,InRegions (s.rd++s.wr) (s.gpr .x0+BitVec.ofNat 64 i) 8)
    (rsg:∀ i<107,InRegions (s.rd++s.wr) (s.gpr .x1+BitVec.ofNat 64 i) 8)
    (rch:∀ i<50,InRegions (s.rd++s.wr) (s.gpr .x2+BitVec.ofNat 64 i) 8)
    (fpk:∀ i<57,8192≤ofs base (s.gpr .x0+BitVec.ofNat 64 i))
    (fsg:∀ i<114,8192≤ofs base (s.gpr .x1+BitVec.ofNat 64 i))
    (fch:∀ i<57,8192≤ofs base (s.gpr .x2+BitVec.ofNat 64 i))
    (hbt:BaseTableAt s base (s.syms baseSym)) :
    WP isa VG.Impl.Ed448.AArch64.Sparse.verifyEquation s fun t =>
      (∀ r∈preserved,t.gpr r=s.gpr r) ∧
      (∀ r∈preservedV,(t.v r).extractLsb' 0 64=(s.v r).extractLsb' 0 64) ∧
      t.gpr .x0=(if Spec.Ed448.verifyEquation (bytesAt s.mem (s.gpr .x0) 57)
        (bytesAt s.mem (s.gpr .x1) 114) (bytesAt s.mem (s.gpr .x2) 57) then 1 else 0):=by
  let S:=decodeLE (bytesAt s.mem (s.gpr .x1+BitVec.ofNat 64 57) 57)
  let K:=decodeLE (bytesAt s.mem (s.gpr .x2) 57)
  have hS:S<scalarLimit:=byte_scalar_bound _ _
  have hK:K<scalarLimit:=byte_scalar_bound _ _
  unfold VG.Impl.Ed448.AArch64.Sparse.verifyEquation
  refine WP.seq (WP.mono_syms (wfront_ok hR h3 hw hn rpk rsg rch fpk fsg fch) fun a F asy => ?_)
  have pa:Persist base s.gpr s.v (fun i => s.mem (s.gpr .x2+BitVec.ofNat 64 i)) a.mem:=
    ⟨F.saved,F.savedX,F.savedV,F.lrs,F.kb⟩
  refine WP.seq (WP.mono_syms (normalizeKey_ok F.scr F.bnd) fun b ⟨bk,bb,bx,bsm,bp⟩ bsy => ?_)
  have pb:=pa.outside2 bk.mem
  refine WP.seq (WP.mono_syms (oddTable_ok (bk.scr F.scr) bb bx) fun c T csy => ?_)
  have pc:Persist base s.gpr s.v (fun i => s.mem (s.gpr .x2+BitVec.ofNat 64 i)) c.mem:=
    pb.of_frame fun x hx => T.mem x (by omega_using [hx]) (by simp only [ACC];omega_using [hx])
      (by simp only [RX];omega_using [hx]) (by simp only [RY,CAN];omega_using [hx])
  have cbits:∀ i<456,c.mem (off base (BITS+i))=BitVec.ofNat 8 (WnafWide.bit S i):=by
    intro i hi
    have ho:ofs base (off base (BITS+i))=BITS+i:=VG.Proof.X448.AArch64.ofs_off' base (by simp only [BITS];omega_using [hi])
    rw [T.mem _ (Or.inr (by rw [ho];simp only [BITS];omega_using []))
      (Or.inl (by rw [ho];simp only [BITS,ACC];omega_using [hi]))
      (Or.inl (by rw [ho];simp only [BITS,RX];omega_using [hi]))
      (Or.inl (by rw [ho];simp only [BITS,RY,CAN];omega_using [hi])),
      bk.mem _ (Or.inr (by rw [ho];simp only [BITS];omega_using []))
        (Or.inl (by rw [ho];simp only [BITS,ACC];omega_using [hi]))]
    have hv:=F.bits i (by omega_using [hi])
    rw [VG.Proof.X448.AArch64.Base.bit_eq] at hv
    exact hv
  have ckv:decodeLE (bytesAt c.mem (off base KB) 57)=K:=by
    congr 1
    unfold bytesAt
    apply List.map_congr_left
    intro i hi
    have hi':i<57:=List.mem_range.mp hi
    rw [Offset.add_add]
    exact pc.kb i hi'
  have cbt:BaseTableAt c base (c.syms baseSym):=by
    rw [csy,bsy,asy]
    apply hbt.of_far
    · rw [T.rd,T.wr,bk.regs.2.1,bk.regs.2.2,F.rd,F.wr]
    · intro x hx
      rw [T.mem x (Or.inr (by omega_using [hx])) (Or.inr (by simp only [ACC];omega_using [hx]))
        (Or.inr (by simp only [RX];omega_using [hx])) (Or.inr (by simp only [TAB];omega_using [hx])),
        bk.mem x (Or.inr (by omega_using [hx])) (Or.inr (by simp only [ACC];omega_using [hx])),F.mem x (Or.inr hx)]
  refine WP.seq (WP.mono (joint_ok hA T.scr T.env T.tab T.xbound cbt hS hK cbits ckv) fun d J => ?_)
  have pd:Persist base s.gpr s.v (fun i => s.mem (s.gpr .x2+BitVec.ofNat 64 i)) d.mem:=
    pc.of_frame fun x hx => J.mem x (by omega_using [hx]) (by simp only [ACC];omega_using [hx])
      (by simp only [GSAVE];omega_using [hx]) (by simp only [BITS];omega_using [hx]) (by simp only [SDIG];omega_using [hx])
  have hrx:∀ i<8,limbs d.mem base RX i=limbs a.mem base (slot 8) i:=by
    intro i hi
    show (VG.Proof.X448.AArch64.word d.mem base (RX+8*i)).toNat=_
    rw [J.mem.word (Or.inr (by simp only [RX];omega_using [])) (Or.inr (by simp only [RX,ACC];omega_using []))
      (Or.inr (by simp only [RX,GSAVE];omega_using [])) (Or.inr (by simp only [RX,BITS];omega_using []))
      (Or.inr (by simp only [RX,SDIG];omega_using [])) (by simp only [RX];omega_using [hi])]
    change limbs c.mem base RX i=_
    rw [T.rx i hi]
    change limbs b.mem base (slot (8:Index).val) i=_
    exact bsm 8 (by decide) i hi
  have hry:∀ i<8,limbs d.mem base RY i=limbs a.mem base (slot 9) i:=by
    intro i hi
    show (VG.Proof.X448.AArch64.word d.mem base (RY+8*i)).toNat=_
    rw [J.mem.word (Or.inr (by simp only [RY,CAN];omega_using [])) (Or.inr (by simp only [RY,CAN,ACC];omega_using []))
      (Or.inl (by simp only [RY,CAN,GSAVE];omega_using [hi])) (Or.inr (by simp only [RY,CAN,BITS];omega_using []))
      (Or.inl (by simp only [RY,CAN,SDIG];omega_using [hi])) (by simp only [RY,CAN];omega_using [hi])]
    change limbs c.mem base RY i=_
    rw [T.ry i hi]
    change limbs b.mem base (slot (9:Index).val) i=_
    exact bsm 9 (by decide) i hi
  refine WP.seq (WP.mono (cross_ok J.core.scr J.core.env J.core.zbound J.core.one
    (ib_of_limbs hrx (F.bnd 8)) (ib_of_limbs hry (F.bnd 9)))
    fun e ⟨es,ek,em,eq,eb⟩ => ?_)
  have pe:=pd.outside2 em
  refine WP.mono (wfinish_ok es (fun i h1 h2 j hj => Nat.lt_trans (eb i h1 h2 j hj) (by decide))
    pe.saved pe.savedX pe.lrs pe.savedV) fun t ⟨t0,t19,t20,tx,tv,t30,_,_⟩ => ⟨?_,?_,?_⟩
  · intro r hr
    simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t19
    · exact t20
    · exact tx 0 (by decide)
    · exact tx 1 (by decide)
    · exact tx 2 (by decide)
    · exact tx 3 (by decide)
    · exact tx 4 (by decide)
    · exact tx 5 (by decide)
    · exact tx 6 (by decide)
    · exact tx 7 (by decide)
    · exact t30
  · intro r hr
    simp only [preservedV, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tv 0 (by decide)
    · exact tv 1 (by decide)
    · exact tv 2 (by decide)
    · exact tv 3 (by decide)
    · exact tv 4 (by decide)
    · exact tv 5 (by decide)
    · exact tv 6 (by decide)
    · exact tv 7 (by decide)
  · obtain ⟨c0,cA,cR,hflag,hc0,hcA,hcR⟩:=F.chk
    have heflag:e.gpr .x20=0|||c0|||cA|||cR:=by
      rw [ek.1 _ (by decide),J.chk,T.chk,bk.regs.1 _ (by decide),hflag]
    rw [t0]
    refine if_congr ?_ rfl rfl
    rw [heflag,VG.Proof.Ed448.AArch64.or_eq_zero64,VG.Proof.Ed448.AArch64.or_eq_zero64,
      VG.Proof.Ed448.AArch64.or_eq_zero64]
    cases ha:Spec.Ed448.decodePoint (bytesAt s.mem (s.gpr .x0) 57) with
    | none =>
      rw [VG.Proof.Ed448.verifyEquation_none (Or.inl ha)]
      exact ⟨fun h => absurd (hcA.mp h.1.1.2) (by rw [ha];decide),fun h => absurd h (by decide)⟩
    | some A =>
      cases hr:Spec.Ed448.decodePoint (bytesAt s.mem (s.gpr .x1) 57) with
      | none =>
        rw [VG.Proof.Ed448.verifyEquation_none (Or.inr (by rw [bytes_take];exact hr))]
        exact ⟨fun h => absurd (hcR.mp h.1.2) (by rw [hr];decide),fun h => absurd h (by decide)⟩
      | some R =>
        have cA0:cA=0:=hcA.mpr (by rw [ha];rfl)
        have cR0:cR=0:=hcR.mpr (by rw [hr];rfl)
        obtain ⟨rX,rY,rZ⟩:=F.rr R hr
        have hRpt:(⟨FV d.mem base RX,FV d.mem base RY,1⟩:Spec.Ed448.Point)=R:=by
          rw [FV_of_limbs hrx,FV_of_limbs hry]
          cases R
          simp only at rX rY rZ
          rw [←rX,←rY,←rZ]
          rfl
        have hq:∀ aA:VG.Proof.EdwardsLaw.EPoint VG.Proof.Ed448.dZ,VG.Proof.Ed448.Rep A aA →
            VG.Proof.Ed448.Rep (pt (EV d.mem base) 3 4 5)
              ((decodeLE ((bytesAt s.mem (s.gpr .x1) 114).drop 57):Int) • VG.Proof.Ed448.baseAff+
                (decodeLE (bytesAt s.mem (s.gpr .x2) 57):Int) • (-aA)):=by
          intro aA hA
          have hP:VG.Proof.Ed448.Rep (slotPt b.mem base) (-aA):=by
            rw [bp,F.na A ha]
            exact hA.neg
          have hq:=J.rep (-aA) hP
          rw [bytes_drop]
          exact hq
        rw [equation_eq (bytes_len _ _ _) (bytes_len _ _ _) (bytes_len _ _ _) ha
          (by rw [bytes_take];exact hr) hq,eq.c12,eq.c13,eq.c14,eq.c15,hRpt,cA0,cR0]
        simp only [dbl2,Spec.Ed448.pointEqual,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
          true_and,and_true,hc0]
        rw [bytes_drop]
        rfl

end VG.Proof.Ed448.AArch64.Sparse
