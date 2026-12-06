module

public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointTiming
public import VerifiedGarbage.Proof.P521.X86_64.JointTiming
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointDoubler
public import VerifiedGarbage.Proof.Weierstrass.X86_64.LazyP521
import VerifiedGarbage.Proof.P521.X86_64.JointLayout
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Impl.P521.X86_64.Joint
import VerifiedGarbage.Proof.Weierstrass.X86_64.P521Literals
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointTiming
meta import VerifiedGarbage.Proof.P521.X86_64.JointTiming
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.LazyP521
meta import VerifiedGarbage.Proof.P521.X86_64.JointLayout
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Impl.P521.X86_64.Joint
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.P521Literals
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
public import VerifiedGarbage.Proof.Framework.TaintMap
public import VerifiedGarbage.Proof.Weierstrass.X86_64.NafTableTimingInit
import VerifiedGarbage.Proof.P521.X86_64.FieldTmpl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Mont.X86_64.MulPX
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Weierstrass.CombLay
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
meta import VerifiedGarbage.Proof.Framework.TaintMap
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.NafTableTimingInit
meta import VerifiedGarbage.Proof.P521.X86_64.FieldTmpl
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Mont.X86_64.MulPX
meta import VerifiedGarbage.Proof.Mont.X86_64.Wide
meta import VerifiedGarbage.Proof.Weierstrass.CombLay
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit

/-! ### `P521.X86_64.NafTableTiming`, which only this module used -/

section

/-! Baseline and ADX taint checks for P-521's verifier's odd-multiple table.

The field arithmetic is checked without its displacements, as the
templates of its operations (`FieldTmpl`), each analysed once; so is the
addition that keeps `rbx` (`KeepReg.keepsN`, which the kernel evaluates
once for each template from the same state). -/

@[expose] public section

namespace VG.Proof.P521.X86_64
open VG VG.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Proof.Weierstrass.X86_64

theorem nafTable_checks : NafTableChecks nafJacWin := by
  have hT : p521T.Ok nafJacWin.M := p521HT_ok
  constructor
  · exact hT.constantTime (Taint.ofRegs [.rdi]) rfl (fun _ _ _ _ h => h) _ (by taint_decide)
  iterate 3 exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  · constructor
    iterate 6 exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
    iterate 3 exact hT.constantTime (Taint.ofRegs [.rdi]) rfl (fun _ _ _ _ h => h) _ (by taint_decide)
    exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  · exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rdi])
      (fun _ _ _ _ h => h) (by taint_decide)
  · exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rdi,.rbx])
      (fun _ _ _ _ h => h) (by taint_decide)
  · exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rbx])
      (fun _ _ _ _ h => h) (by taint_decide)
  · rw [← KeepReg.keeps_erase, ← KeepReg.keepsN_eq]
    simp only [Jacobian.jacAdd, Code.inline, Code.erase, Code.mapBlocks, hT.fprogB_mapBlocks]
    lit_decide
  · exact instrs_noClobber (by decide +kernel)

theorem nafTable_adx_checks : NafTableChecks nafJacWinAdx := by
  have hT : p521XT.Ok nafJacWinAdx.M := p521XHT_ok
  constructor
  · exact hT.constantTime (Taint.ofRegs [.rdi]) rfl (fun _ _ _ _ h => h) _ (by taint_decide)
  iterate 3 exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  · constructor
    iterate 6 exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
    iterate 3 exact hT.constantTime (Taint.ofRegs [.rdi]) rfl (fun _ _ _ _ h => h) _ (by taint_decide)
    exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  · exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rdi])
      (fun _ _ _ _ h => h) (by taint_decide)
  · exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rdi,.rbx])
      (fun _ _ _ _ h => h) (by taint_decide)
  · exact VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.rbx])
      (fun _ _ _ _ h => h) (by taint_decide)
  · rw [← KeepReg.keeps_erase, ← KeepReg.keepsN_eq]
    simp only [Jacobian.jacAdd, Code.inline, Code.erase, Code.mapBlocks, hT.fprogB_mapBlocks]
    lit_decide
  · exact instrs_noClobber (by decide +kernel)

end VG.Proof.P521.X86_64

end

end

/-! The doubler of lazy products. -/

section

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.LazyP521
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.LazyP521
open VG.Proof.Mont VG.Proof.Mont.X86_64 Spec.Weierstrass

/-- `dblIn` of the accumulator is a doubler of the joint loop, where `check`
finds every live slot below `p` after it. -/
theorem dblIn_doubler {c : Joint.Cfg} {C : Curve} {size : Nat}
    (hL : JointAddLayout c size) (hm : UnitMod C.p (2 ^ (64 * c.K.M.n))) (hC : Law C) (ha : AM3 C)
    (hz : WinCfg.lazyOk c.K = true)
    (hck : WinCfg.lazyChecks ((jointLive c).map (·, 0)) (dblIn c.K.S c.K.R c.K.zero) ((jointLive c).map (·, 0)) = true)
    (hct : ScratchCT (prog c.K.M (dblIn c.K.S c.K.R c.K.zero)).inline) :
    JointDoubler c C size (prog c.K.M (dblIn c.K.S c.K.R c.K.zero)) := by
  obtain ⟨hnd, -, hred, ht, -, -⟩ := lazyOk_spec hz
  replace hnd : [c.K.S.t0, c.K.S.t1, c.K.S.t2, c.K.S.t3, c.K.R.x, c.K.R.y, c.K.R.z, c.K.zero].Nodup := hnd.sublist
    (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _
      (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.refl _)))))))))))))))
  obtain ⟨L, hc, hl⟩ := lazyChecks_spec hck
  have outs : ∀ x ∈ (dblIn c.K.S c.K.R c.K.zero).map LOp.out, x ∈ rcbW c.K.S c.K.R := by
    intro x hx
    simp only [dblIn, List.map_append, List.mem_append] at hx
    rcases hx with (h | h) | h
    · simp only [List.map_cons, List.map_nil, LOp.out, List.mem_singleton] at h
      subst h; simp [rcbW]
    · exact dbl_outs _ _ x h
    · simp only [List.map_cons, List.map_nil, LOp.out, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;> subst h <;> simp [rcbW]
  have wk : ∀ x ∈ rcbW c.K.S c.K.R, x ∈ jointWork c := by
    intro x hx
    simp only [jointWork, winOther, rcbW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at *
    grind
  have ws : ∀ x ∈ jointWork c, x ∈ jointSlots c := by
    intro x hx
    simp only [jointWork, jointSlots, nafSlots, List.mem_append] at *
    grind
  have key : ∀ {base : Addr} {E : Nat → Fe C} {s : State},
      Inv c.K.M base size C.p (· ∈ jointSlots c) (jointLive c) E s →
      WP isa (prog c.K.M (dblIn c.K.S c.K.R c.K.zero)).inline s fun t => ProgKeep c.K.M base (jointWork c) s t ∧
        Inv c.K.M base size C.p (· ∈ jointSlots c) (jointLive c) (runs (dblIn c.K.S c.K.R c.K.zero) E) t := by
    intro base E s h
    refine WP.mono (prog_ok hL.lookup.layout.lay hm hred ht _ (E := E) (L := (jointLive c).map (·, 0))
      (LInv.of_mem h.scr h.mod fun p hp => ?_)
      (fun op hop => ws _ (wk _ (outs _ (List.mem_map_of_mem hop)))) hc) fun t ⟨k, I⟩ =>
        ⟨k.mono fun x hx => wk _ (outs x hx), I.scr, I.mod, h.sl, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact ⟨h.sl x hx, Bd.of_lt (h.lt x hx), h.val x hx⟩
    · exact (I.bd x 0 (hl (x, 0) (List.mem_map.mpr ⟨x, hx, rfl⟩))).lt
    · exact I.val x 0 (hl (x, 0) (List.mem_map.mpr ⟨x, hx, rfl⟩))
  constructor
  · intro base u v Q A External s hExt hA h
    refine WP.mono_syms (key h.field) fun t ⟨k, I⟩ st => ?_
    have hp9 : C.p + 1 = 512 * (2 ^ 64) ^ 8 := (p521_of_red hred h.field.mod.red).2
    exact ⟨k, h.next hL.lookup.layout k I
      (InvJ.dbl' hC ha hA h.point (dblIn_run hp9 c.K.S c.K.R _ hnd h.stable.zero)) (hExt s t k st h.external)⟩
  · intro base E
    exact (fieldProgram_relCT hct fun _ hi => WP.mono (key hi) fun _ ht => ht.2).mono (fun _ _ h => h)
      (fun _ _ h => ⟨_, h⟩)

end VG.Proof.Weierstrass.X86_64.LazyP521

end

end

/-! Concrete timing checks and the doubler of P-521's baseline and ADX joint verification. -/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521
open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.P521.X86_64 VG.Impl.Weierstrass.X86_64
open VG.Impl.Ecdsa.Verify.X86_64
open VG.Proof.P521.X86_64 VG.Proof.Weierstrass.X86_64 VG.Proof.Ecdsa.X86_64 VG.Proof.Mont

theorem joint_mul_checks : JointMulChecks p521v publicJoint :=
  ⟨joint_cached_checks,joint_fixed_checks,nafTable_checks,nafCacheTable_ct,
    joint_infinity_ct,joint_counter_ct,fastGenerator16_checks,fastPeer_checks⟩

theorem joint_adx_mul_checks : JointMulChecks p521vx publicJointAdx :=
  ⟨joint_adx_cached_checks,joint_adx_fixed_checks,nafTable_adx_checks,nafCacheTable_adx_ct,
    joint_adx_infinity_ct,joint_adx_counter_ct,fastGenerator16_adx_checks,fastPeer_adx_checks⟩

theorem joint_doubler (hc : CfgOk p521v) (hC : Weierstrass.Law p521v.C) :
    JointDoubler publicJoint p521v.C 16384 (Joint.jacDouble publicJoint.K) :=
  jacDouble_doubler joint_add_layout (Weierstrass.unitMod_pow_two hc.p_odd _) hC hc.am3
    jointDouble_ct joint_cached_checks.copy

theorem joint_adx_doubler (hc : CfgOk p521vx) (hC : Weierstrass.Law p521vx.C) :
    JointDoubler publicJointAdx p521vx.C 16384 jointDoubleP521Adx :=
  LazyP521.dblIn_doubler joint_adx_add_layout (Weierstrass.unitMod_pow_two hc.p_odd _) hC hc.am3
    (by decide +kernel) (by decide +kernel) jointDouble_adx_ct

/-- `jointPrefix p521v` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def jointPrefixErased : Prog isa := Code.erase (jointPrefix p521v true)

materialize_shared jointPrefixErased

theorem joint_before_ct : ConstantTime isa (fun _ => True)
    (X86_64.Taint.Agree (Taint.ofRegs [.rdi,.rsi,.rdx,.rcx])) (jointPrefix p521v true) :=
  VG.Taint.constantTime_mapBlocks (c' := jointPrefixErased) taint_eraseInv (Taint.ofRegs [.rdi,.rsi,.rdx,.rcx])
    rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

/-- `(Cfg.jointTail p521v).inline` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def jointTailErased : Prog isa := Code.erase (Impl.Ecdsa.Verify.X86_64.Cfg.jointTail p521v).inline

materialize_shared jointTailErased

theorem joint_after_ct : ScratchCT (Impl.Ecdsa.Verify.X86_64.Cfg.jointTail p521v).inline :=
  VG.Taint.constantTime_mapBlocks (c' := jointTailErased) taint_eraseInv (Taint.ofRegs [.rdi])
    rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

/-- `jointPrefix p521vx` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def jointPrefixAdxErased : Prog isa := Code.erase (jointPrefix p521vx true)

materialize_shared jointPrefixAdxErased

theorem joint_adx_before_ct : ConstantTime isa (fun _ => True)
    (X86_64.Taint.Agree (Taint.ofRegs [.rdi,.rsi,.rdx,.rcx])) (jointPrefix p521vx true) :=
  VG.Taint.constantTime_mapBlocks (c' := jointPrefixAdxErased) taint_eraseInv (Taint.ofRegs [.rdi,.rsi,.rdx,.rcx])
    rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

/-- `(Cfg.jointTail p521vx).inline` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def jointTailAdxErased : Prog isa := Code.erase (Impl.Ecdsa.Verify.X86_64.Cfg.jointTail p521vx).inline

materialize_shared jointTailAdxErased

theorem joint_adx_after_ct : ScratchCT (Impl.Ecdsa.Verify.X86_64.Cfg.jointTail p521vx).inline :=
  VG.Taint.constantTime_mapBlocks (c' := jointTailAdxErased) taint_eraseInv (Taint.ofRegs [.rdi])
    rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

end VG.Proof.Ecdsa.Verify.X86_64.P521
