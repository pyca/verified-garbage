module

public import VerifiedGarbage.Proof.X448.AArch64.Fast.Setup
public import VerifiedGarbage.Proof.Ed448.AArch64.Point56.MulSlots
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.X448.AArch64.Finish
import VerifiedGarbage.Proof.X448.Bytes
public import VerifiedGarbage.Impl.X448.AArch64.Weak
public import VerifiedGarbage.Proof.X448.AArch64.Setup
public import VerifiedGarbage.Proof.X448.AArch64.Weak.Env
public import VerifiedGarbage.Proof.Framework.Mem

/-!
# X448 on AArch64: the result, and restoring the callee-saved registers

Untrusted: everything here is checked by Lean.
-/

@[expose] public section

namespace VG.Proof.X448.AArch64.Fast

open VG VG.AArch64
open VG.Impl.X448.AArch64 (ld st slot X2 T7 SWAP BITS ACC)
open VG.Impl.X448.AArch64.Fast (SAVE VSAVE saved save restore)
open VG.Proof.X448.AArch64 (Keeps Scr word off Outside Outside2 limbs FieldMem ofs Slot Saved Op freeze_ok
  output_ok output_word restore_ok)
open VG.Proof.X448.AArch64.Weak (Index Env)
open VG.Proof.Curve448.AArch64.Fast (Mb Ib ld_ok)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

def finishRegs : List Reg := .x19 :: .x20 :: fclob

/-- `vg_gf448_r56_reduce_x2`'s code: `X2` (limbs below `2^118`) fully reduced. -/
theorem reduceFn_ok {s : State} {base : Addr} (hs : Scr s base) (hc : ∀ j < 8, limbs s.mem base X2 j < 2 ^ 118) :
    WP isa Impl.X448.AArch64.Fast.reduceFn s fun t =>
      VG.Proof.X448.AArch64.Bounded t.mem base X2 ∧
      VG.Proof.X448.AArch64.fe t.mem base X2 = (VG.Proof.Curve448.AArch64.F s.mem base X2).val ∧
      FieldMem base X2 s.mem t.mem ∧ Keeps VG.Proof.X448.AArch64.workRegs s t := by
  rw [Impl.X448.AArch64.Fast.reduceFn, WP.block_append_iff]
  refine WP.mono (VG.Proof.Curve448.AArch64.toLegacy_ok' hs (o := X2) (by decide) (by decide) hc)
    fun v ⟨vk, vb, vf⟩ => ?_
  refine WP.mono (freeze_ok (hs.of_keeps vk.1 (by decide)) vb) fun t ⟨tb, tv, tm, tk⟩ => ?_
  refine ⟨tb, ?_, vk.2.trans tm, (vk.1.mono (fun r hr => List.mem_cons_of_mem _ hr)).trans tk⟩
  rw [tv, ← vf]
  exact (VG.Proof.X448.toFe_val _).symm

/-- The registers a call of it may change. -/
def reduceRegs : List Reg := .x17 :: VG.Proof.X448.AArch64.workRegs

def reduceK (base : Addr) : Contract isa where
  pre t := Scr t base ∧ ∀ j < 8, limbs t.mem base X2 j < 2 ^ 118
  post s t := VG.Proof.X448.AArch64.Bounded t.mem base X2 ∧
    VG.Proof.X448.AArch64.fe t.mem base X2 = (VG.Proof.Curve448.AArch64.F s.mem base X2).val ∧
    FieldMem base X2 s.mem t.mem ∧ Keeps VG.Proof.X448.AArch64.workRegs s t
  pub _ _ := True

theorem reduceFn_keepsV : Impl.X448.AArch64.Fast.reduceFn.allInstrs keepsV = true := by decide +kernel

theorem reduceK_verified (base : Addr) :
    ∀ t, (reduceK base).pre t → ∃ tr t', Exec isa Impl.X448.AArch64.Fast.reduceFn t tr t' ∧ abiPreserved t t' ∧
      (reduceK base).post t t' := by
  intro t ⟨hs, hc⟩
  obtain ⟨tr, t', he, hp, hv⟩ := WP.preservedV (reduceFn_ok hs hc) reduceFn_keepsV
  exact ⟨tr, t', he, ⟨fun r hr => hp.2.2.2.1 r (by revert hr; revert r; decide), Exec.sp he, hv⟩, hp⟩

theorem reduceFn_noV26 : ∀ i ∈ instrs (.call "vg_gf448_r56_reduce_x2" Impl.X448.AArch64.Fast.reduceFn : Prog isa),
    vdstOf i ≠ some .v26 := fun i hi => by
  have h : (.call "vg_gf448_r56_reduce_x2" Impl.X448.AArch64.Fast.reduceFn : Prog isa).allInstrs
      (fun i => vdstOf i != some .v26) = true := by decide +kernel
  rw [Code.allInstrs_eq] at h
  simpa using List.all_eq_true.mp h i hi

/-- A call of `vg_gf448_r56_reduce_x2`. -/
theorem reduceCall_ok {s : State} {base : Addr} (hs : Scr s base) (hc : ∀ j < 8, limbs s.mem base X2 j < 2 ^ 118) :
    WP isa Impl.X448.AArch64.Fast.reduceCall s fun t =>
      VG.Proof.X448.AArch64.Bounded t.mem base X2 ∧
      VG.Proof.X448.AArch64.fe t.mem base X2 = (VG.Proof.Curve448.AArch64.F s.mem base X2).val ∧
      FieldMem base X2 s.mem t.mem ∧ Keeps reduceRegs s t := by
  rw [Impl.X448.AArch64.Fast.reduceCall, WP.seq_iff]
  refine WP.mono (insOf_ok [(.x30, .v26, 0)] s (by decide) (by decide))
    fun t₁ ⟨g₁, m₁, r₁, w₁, _, l₁, _⟩ => ?_
  have hs₁ : Scr t₁ base := hs.of_keeps (rs := []) ⟨fun r _ => by rw [g₁], r₁, w₁⟩ (by decide)
  have he₁ : Scr t₁.callEntry base :=
    ⟨by rw [State.callEntry_gpr _ (by decide)]; exact hs₁.x3,
      by rw [State.callEntry_gpr _ (by decide)]; exact hs₁.mask, hs₁.wr, hs₁.nowrap⟩
  rw [WP.seq_iff]
  obtain ⟨tr, t, he, hk, hp⟩ : WP isa (.call "vg_gf448_r56_reduce_x2" Impl.X448.AArch64.Fast.reduceFn) t₁
      fun t => Keeps VG.Proof.X448.AArch64.workRegs t₁.callEntry t ∧ (reduceK base).post t₁.callEntry t :=
    WP.callV (k := reduceK base) (rd := t₁.rd) (wr := t₁.wr) (reduceK_verified base)
      ⟨he₁, fun j hj => by
        have e : (t₁.callEntry.withRegions t₁.rd t₁.wr).mem = s.mem := m₁
        rw [e]; exact hc j hj⟩
      (Covers.refl _) (Covers.refl _) fun t hr hw _ _ _ _ _ hp =>
        ⟨⟨hp.2.2.2.1, hr, hw⟩, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hr, hw⟩
  refine ⟨tr, t, he, ?_⟩
  refine WP.mono (umovOf_ok [(.x30, .v26, 0)] t (by decide) (by decide))
    fun u ⟨um, ur, uw, _, ul, uo⟩ => ?_
  have hv : t.v .v26 = t₁.v .v26 := Exec.vec reduceFn_noV26 he
  have l30 : u.gpr .x30 = s.gpr .x30 := by
    rw [ul _ List.mem_cons_self, laneOf, hv, ← laneOf, l₁ _ List.mem_cons_self]
  have em : t₁.callEntry.mem = s.mem := m₁
  refine ⟨by rw [um]; exact hp.1, by rw [um, hp.2.1, em], by rw [um, ← em]; exact hp.2.2.1,
    fun r hr => ?_, by rw [ur, hk.2.1]; exact r₁, by rw [uw, hk.2.2]; exact w₁⟩
  by_cases h30 : r = .x30
  · rw [h30]; exact l30
  · rw [uo r (by simpa using h30), hk.1 r (fun h => hr (List.mem_cons_of_mem _ h)),
      State.callEntry_gpr _ (fun h => by
        simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> first | exact h30 rfl | exact hr (by decide)), g₁]

theorem finish_ok {s : State} {base p : Addr} (hs : Scr s base) (hb : BEnv s.mem base)
    (hp : s.gpr .x1 = p) (hw : ∀ j < 56, InRegions s.wr (off p j) 1)
    (hfar : ∀ j < 8192, 56 ≤ ofs p (off base j)) {g : Reg → BitVec 64} (sv : Saved base g s.mem)
    (svx : SavedX base g s.mem) {gv : VReg → BitVec 128} (svV : SavedV base gv s.mem) :
    WP isa Impl.X448.AArch64.Fast.finish s fun t =>
      t.gpr .x19 = g .x19 ∧ t.gpr .x20 = g .x20 ∧ (∀ k < 8, t.gpr (saved k) = g (saved k)) ∧
      (∀ k < 8, (t.v (VG.Impl.Curve448.AArch64.Neon.V (8 + k))).extractLsb' 0 64 =
        (gv (VG.Impl.Curve448.AArch64.Neon.V (8 + k))).extractLsb' 0 64) ∧
      Keeps finishRegs s t ∧ Frame [⟨base, 8192⟩, ⟨p, 56⟩] s.mem t.mem ∧
      Spec.X448.bytesAt t.mem p 56 = Spec.X448.encodeUCoordinate (EV s.mem base 1 * EV s.mem base 21) := by
  rw [Impl.X448.AArch64.Fast.finish, WP.seq_iff]
  refine WP.mono (VG.Proof.Ed448.AArch64.Point56.mulCallKE hs hb 1 1 21 (by decide))
    fun u ⟨uk, ub, um, us, ue⟩ => ?_
  have us₀ := uk.scr hs
  have uv : VG.Proof.Curve448.AArch64.F u.mem base X2 = EV s.mem base 1 * EV s.mem base 21 := by
    change EV u.mem base 1 = _
    rw [ue]; simp only [VG.Proof.X448.AArch64.opMul, Fun.update_self]
  rw [WP.seq_iff]
  refine WP.mono (reduceCall_ok us₀ (fun i hi => Nat.lt_trans (um i hi) (by decide)))
    fun v ⟨vb, vv, vm, vk⟩ => ?_
  have vs := us₀.of_keeps vk (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (output_ok vs vb ((vk.1 _ (by decide)).trans
    ((uk.regs.1 _ (by decide)).trans hp))
    (by intro j hj; rw [vk.2.2, uk.regs.2.2]; exact hw j hj) hfar) fun w ⟨wv, wm, wk⟩ => ?_
  have ws := vs.of_keeps wk (by decide)
  have svv := (sv.outside2 uk.mem (by decide) (by decide)).field vm (by decide)
  have svw : Saved base g w.mem :=
    ⟨(output_word wm (by decide) (by decide) hfar).trans svv.1,
      (output_word wm (by decide) (by decide) hfar).trans svv.2⟩
  have sxv : SavedX base g v.mem := by
    intro k hk
    have hS : SAVE = 2880 := rfl
    rw [vm.word (Or.inr (by simp only [X2, VG.Impl.X448.AArch64.slot]; omega_using [hS])) (by simp only [ACC]; omega_using [hk, hS]),
      uk.mem.word (Or.inr (by omega_using [hS])) (Or.inl (by simp only [ACC]; omega_using [hk, hS])) (by omega_using [hk, hS])]
    exact svx k hk
  have sxw : SavedX base g w.mem := fun k hk =>
    (output_word wm (by decide) (by simp only [SAVE]; omega_using [hk]) hfar).trans (sxv k hk)
  rw [WP.block_append_iff]
  refine WP.mono (restore_ok ws svw) fun t ⟨tb, tr, tm, tk⟩ => ?_
  have tsx : SavedX base g t.mem := by rw [tm]; exact sxw
  have ts := ws.of_keeps tk (by decide)
  have hV : VSAVE = 4736 := rfl
  have vsw : SavedV base gv w.mem :=
    (((svV.outside2 uk.mem (by decide) (by decide)).field
      vm (by simp only [X2, VG.Impl.X448.AArch64.slot]; omega_using [hV])).output wm (by decide) hfar)
  rw [WP.block_append_iff]
  refine WP.mono (restoreX_ok ts tsx) fun z ⟨zv, zm, zk⟩ => ?_
  have zs := ts.of_keeps zk (by decide)
  refine WP.mono (vrestore_ok zs (v := gv) (by rw [zm, tm]; exact vsw)) fun z' ⟨zvv, zm', zg', zr', zw'⟩ => ?_
  have zk' : Keeps [] z z' := ⟨fun r _ => congrFun zg' r, zr', zw'⟩
  refine ⟨(zg' ▸ zk.1 _ (by decide)).trans tb, (zg' ▸ zk.1 _ (by decide)).trans tr, fun k hk => zg' ▸ zv k hk, zvv,
    (uk.regs.mono ?_).trans ((vk.mono ?_).trans ((wk.mono ?_).trans
      ((tk.mono ?_).trans ((zk.mono ?_).trans (zk'.mono ?_))))), ?_, ?_⟩
  all_goals try (intro r hr; revert r; decide)
  · rw [zm', zm, tm]
    exact ((((uk.mem.whole (by decide) (by decide)).trans (vm.whole (by decide))).frame.mono (by simp)).trans (wm.frame.mono (by simp)))
  · rw [zm', zm, tm, wv, vv, VG.Proof.X448.encodeUCoordinate_eq]
    refine congrArg (VG.Proof.X25519.leBytes 56) ?_
    exact congrArg Fin.val uv

end VG.Proof.X448.AArch64.Fast
