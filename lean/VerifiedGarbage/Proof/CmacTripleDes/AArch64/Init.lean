module
public import VerifiedGarbage.Impl.CmacTripleDes.AArch64
public import VerifiedGarbage.Proof.CmacTripleDes.AArch64.Block
public import VerifiedGarbage.Proof.CmacTripleDes.AArch64.Contract
public import VerifiedGarbage.Proof.CmacTripleDes.Cmac

import VerifiedGarbage.Proof.CmacTripleDes.AArch64.Update
import VerifiedGarbage.Proof.Cmac.Spec
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.AArch64.Clears
public import VerifiedGarbage.Proof.TripleDes.AArch64.Key.Correct
import VerifiedGarbage.Proof.TripleDes.AArch64.Key.Verified
import VerifiedGarbage.Proof.TripleDes.AArch64.FunctionsLit
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.CmacTripleDes.AArch64.RoundLit
import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# TDEA-CMAC on AArch64: `vg_cmac_triple_des_init`

The call of `vg_triple_des_expand_key` writes the key schedule (`keys_ok`);
the zero block is encrypted with it and doubled twice into the subkeys.
-/

@[expose] public section

namespace VG.Proof.CmacTripleDes.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Straight VG.Impl.CmacTripleDes.AArch64 VG.Proof.CmacTripleDes
  VG.Proof.Cmac

section
variable (s₀ : State)

abbrev K : Addr := s₀.gpr .x0
abbrev Kl : Nat := (s₀.gpr .x1).toNat
abbrev O : Addr := s₀.gpr .x2
abbrev Sc : Addr := s₀.gpr .x3

/-- The key's bytes. -/
abbrev keyB : List Byte := Spec.Aes.bytesAt s₀.mem (K s₀) (Kl s₀)

end

/-- The precondition, by name. -/
structure IPre (s₀ : State) : Prop where
  rd : s₀.rd = [⟨K s₀, Kl s₀⟩]
  wr : s₀.wr = [⟨O s₀, 400⟩, ⟨Sc s₀, 640⟩]
  key_out : (⟨K s₀, Kl s₀⟩ : Region).Disjoint ⟨O s₀, 400⟩
  key_scr : (⟨K s₀, Kl s₀⟩ : Region).Disjoint ⟨Sc s₀, 640⟩
  out_scr : (⟨O s₀, 400⟩ : Region).Disjoint ⟨Sc s₀, 640⟩
  key_wrap : (K s₀).toNat + Kl s₀ ≤ 2 ^ 64
  out_wrap : (O s₀).toNat + 400 ≤ 2 ^ 64
  scr_wrap : (Sc s₀).toNat + 640 ≤ 2 ^ 64
  valid : Kl s₀ = 16 ∨ Kl s₀ = 24

theorem IPre.of {s₀ : State} (h : initAArch64.pre s₀) : IPre s₀ :=
  let ⟨a, b, c, d, e, f, g, h, i⟩ := h
  ⟨a, b, c, d, e, f, g, h, i⟩

section
variable {s₀ : State} (hp : IPre s₀)
include hp

theorem IPre.inOut {d n : Nat} (h : d + n ≤ 400) : InRegions s₀.wr (O s₀ + BitVec.ofNat 64 d) n := by
  rw [hp.wr]; exact in_rw (r := ⟨O s₀, 400⟩) (by simp) (Offset.contains_base _ h (by have := hp.out_wrap; omega_arith))

end

/-! ## The key schedule -/

/-- After the call of the key expansion. -/
structure KPost (s₀ s : State) : Prop where
  x15 : s.gpr .x15 = Sc s₀
  x2 : s.gpr .x2 = O s₀
  sp : s.sp = s₀.sp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sched : Spec.TripleDes.scheduleAt s.mem (O s₀) = Spec.TripleDes.expandKey (keyB s₀)
  saved : ∀ r ∈ savedRegs, s.gpr r = s₀.gpr r
  frame : Frame [⟨O s₀, 384⟩] s₀.mem s.mem

theorem expandKey_correct (s : State) (hs : VG.Proof.TripleDes.AArch64.Key.contract.pre s) :
    ∃ t s', Exec isa Impl.TripleDes.AArch64.Fn.expandKey s t s' ∧ abiPreserved s s' ∧
      VG.Proof.TripleDes.AArch64.Key.contract.post s s' :=
  VG.AArch64.Clears.correct_withClears VG.Proof.TripleDes.AArch64.Key.correct (fun h hm _ => by
    simp only [VG.Proof.TripleDes.AArch64.Key.contract] at h ⊢; rw [hm]; exact h) 
    (cl := VG.Impl.Scrub.AArch64.clears [.x4, .x5, .x6]
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19] none) (by decide) s hs

theorem expandKey_leaf : CallLink.Leaf [.x9] Impl.TripleDes.AArch64.Fn.expandKey :=
  ⟨by lit_decide, by lit_decide⟩

theorem keys_ok {s₀ : State} (hp : IPre s₀) {s : State} (h15 : s.gpr .x15 = Sc s₀)
    (hg : ∀ r, r ≠ .x15 → s.gpr r = s₀.gpr r) (hm : s.mem = s₀.mem) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr)
    (hsp : s.sp = s₀.sp) :
    WP isa (VG.Impl.CallLink.AArch64.viaReg .x9 "vg_triple_des_expand_key" Impl.TripleDes.AArch64.Fn.expandKey) s
      (KPost s₀) := by
  let b := (s.write .x .x9 (s.gpr .x30)).callEntry
  obtain bg : ∀ r, r ≠ .x9 → r ≠ .x15 → r ∉ linkRegs → b.gpr r = s₀.gpr r := fun r h9 hf hl => by
    rw [State.callEntry_gpr _ hl, gpr_write_of_ne _ _ _ h9, hg r hf]
  obtain b15 : b.gpr .x15 = Sc s₀ := by
    rw [State.callEntry_gpr _ (by decide), gpr_write_of_ne _ _ _ (by decide), h15]
  obtain b0 : b.gpr .x0 = K s₀ := bg _ (by decide) (by decide) (by decide)
  obtain b1 : b.gpr .x1 = s₀.gpr .x1 := bg _ (by decide) (by decide) (by decide)
  obtain b2 : b.gpr .x2 = O s₀ := bg _ (by decide) (by decide) (by decide)
  have bm : b.mem = s₀.mem := hm
  have brd : b.rd = [⟨K s₀, Kl s₀⟩] := hrd.trans hp.rd
  have bwr : b.wr = [⟨O s₀, 400⟩, ⟨Sc s₀, 640⟩] := hwr.trans hp.wr
  obtain sub : Region.Sub ⟨O s₀, 384⟩ ⟨O s₀, 400⟩ := Region.sub_prefix (by decide)
  obtain cw : Covers [⟨O s₀, 384⟩] b.wr := by
    rw [bwr]
    exact Covers.of_sub fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨_, List.mem_cons_self, 0, (BitVec.add_zero _).symm, by show 0 + 384 ≤ 400; decide⟩
  obtain pre : VG.Proof.TripleDes.AArch64.Key.contract.pre (b.withRegions [⟨K s₀, Kl s₀⟩] [⟨O s₀, 384⟩]) := by
    simp only [VG.Proof.TripleDes.AArch64.Key.contract, State.withRegions_gpr, State.withRegions_rd,
      State.withRegions_wr, b0, b1, b2]
    exact ⟨trivial, trivial, hp.key_out.sub_right sub, hp.valid⟩
  obtain w : WP isa Impl.TripleDes.AArch64.Fn.expandKey b fun u =>
      u.rd = b.rd ∧ u.wr = b.wr ∧ u.sp = b.sp ∧ Frame [⟨O s₀, 384⟩] b.mem u.mem ∧
      (∀ r ∈ preserved, u.gpr r = b.gpr r) ∧
      Spec.TripleDes.scheduleAt u.mem (O s₀) = Spec.TripleDes.expandKey (keyB s₀) := by
    refine WP.narrow (P := fun u => abiPreserved (b.withRegions _ _) u ∧
        VG.Proof.TripleDes.AArch64.Key.contract.post (b.withRegions _ _) u)
      (let ⟨t, u, e, a, p⟩ := expandKey_correct _ pre; ⟨t, u, e, a, p⟩) ?_ cw
      (fun u h₁ h₂ h₃ h₄ ⟨a, p⟩ => ⟨h₁, h₂, h₃, h₄, a.1, ?_⟩) (by lit_decide)
    · rw [brd, bwr]
      exact Covers.of_sub fun r hr => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨_, List.mem_cons_self, 0, (BitVec.add_zero _).symm, Nat.le_of_eq (Nat.zero_add _)⟩
        · exact ⟨⟨O s₀, 400⟩, by simp, 0, (BitVec.add_zero _).symm, by show 0 + 384 ≤ 400; decide⟩
    · simp only [VG.Proof.TripleDes.AArch64.Key.contract, State.withRegions_gpr, State.withRegions_mem, b0, b1, b2,
        bm] at p
      exact p
  refine CallLink.viaReg_wp expandKey_leaf (by decide)
    (WP.gprs w (rs := [.x2, .x15]) (by lit_decide) (by lit_decide)) fun u ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, g⟩ =>
      ⟨?_, ?_, h₃.trans hsp, h₁.trans hrd, h₂.trans hwr, h₆, fun r hr => ?_, ?_⟩
  · rw [gpr_write_of_ne _ _ _ (by decide), g _ (by simp), b15]
  · rw [gpr_write_of_ne _ _ _ (by decide), g _ (by simp), b2]
  · obtain n : ∀ r ∈ savedRegs, r ≠ .x30 ∧ r ∈ preserved ∧ r ≠ .x9 ∧ r ≠ .x15 ∧ r ∉ linkRegs := by decide
    obtain ⟨n1, n2, n3, n4, n5⟩ := n r hr
    rw [gpr_write_of_ne _ _ _ n1, h₅ r n2, bg r n3 n4 n5]
  · rw [bm] at h₄
    exact h₄

/-! ## The subkeys -/

theorem dbl64_eq' (y : BitVec 64) :
    (y + y) ^^^ (((BitVec.setWidth 64 (0 : BitVec 16) <<< (16 * 0)) - (y >>> 63)) &&&
      (BitVec.setWidth 64 (0x1b : BitVec 16) <<< (16 * 0))) = dbl64 y := by
  rw [← dbl64_eq]; rfl

theorem dbl_ok (s : State) (d : Nat) (hd : d % 8 = 0 ∧ d < 32768)
    (w : InRegions s.wr (s.gpr .x2 + BitVec.ofNat 64 d) 8) :
    ∃ s', runBlock isa (dbl d) s = some s' ∧
      s'.gpr .x5 = dbl64 (s.gpr .x5) ∧
      s'.mem = s.mem.writeW (s.gpr .x2 + BitVec.ofNat 64 d) (byteRev64 (dbl64 (s.gpr .x5))) ∧
      (∀ r, r ∉ [Reg.x5, .x6, .x7, .x11] → s'.gpr r = s.gpr r) ∧
      s'.sp = s.sp ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp (config := {decide := true}) only [dbl, runBlock_cons, runStep_some, runBlock_nil, exec, addr,
      State.store, Size.bits, Size.bytes, State.read, gpr_write, mem_write, wr_write, ite_true, ite_false,
      Option.bind_some, BitVec.setWidth_eq, hd, w]
    rfl, ?_⟩
  refine ⟨?_, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · simp only [gpr_write, ite_true, ite_false, reduceCtorEq, BitVec.setWidth_eq]
    exact dbl64_eq' _
  · simp only [BitVec.setWidth_eq, Mem.writeW, rev64_eq, dbl64_eq']
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [gpr_write, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]

theorem init_wp {s₀ : State} (h0 : initAArch64.pre s₀) :
    WP isa init s₀ fun s' => initAArch64.post s₀ s' ∧ ∀ r ∈ savedRegs, s'.gpr r = s₀.gpr r := by
  obtain hp := IPre.of h0
  have sw := hp.scr_wrap
  have ow := hp.out_wrap
  let s₁ := s₀.write .x .x15 (s₀.gpr .x3)
  refine WP.seq (WP.of_runBlock ⟨s₁, by rw [runBlock_cons, exec_mov, runStep_some, runBlock_nil], ?_⟩)
  refine WP.seq (WP.mono (keys_ok hp (s := s₁) (by rw [gpr_write_self, BitVec.setWidth_eq])
    (fun r hr => gpr_write_of_ne _ _ _ hr) rfl rfl rfl rfl) fun s₂ h₂ => ?_)
  let a₁ := s₂.write .x .x14 (s₂.gpr .x2)
  let a₂ := a₁.write .x .x2 (a₁.read .x .x2 + BitVec.ofNat _ 384)
  let s₃ := a₂.write .x .x5 ((0 : BitVec 16).setWidth 64 <<< (16 * 0))
  refine WP.seq (WP.of_runBlock ⟨s₃, by
    rw [runBlock_cons, exec_mov, runStep_some, runBlock_cons, exec_addImm_x (by decide), runStep_some,
      runBlock_cons, exec_movz_x (by decide), runStep_some, runBlock_nil], ?_⟩)
  obtain g₃ : ∀ r, r ≠ .x2 → r ≠ .x5 → r ≠ .x14 → s₃.gpr r = s₂.gpr r := fun r h₀ h₁ h₂ => by
    simp only [s₃, a₂, a₁, gpr_write_of_ne _ _ _ h₀, gpr_write_of_ne _ _ _ h₁, gpr_write_of_ne _ _ _ h₂]
  obtain x14₃ : s₃.gpr .x14 = O s₀ := by
    simp only [s₃, a₂, a₁, gpr_write_of_ne _ _ _ (by decide : Reg.x14 ≠ .x5),
      gpr_write_of_ne _ _ _ (by decide : Reg.x14 ≠ .x2), gpr_write_self, BitVec.setWidth_eq, h₂.x2]
  obtain x2₃ : s₃.gpr .x2 = O s₀ + BitVec.ofNat 64 384 := by
    simp only [s₃, a₂, a₁, gpr_write_of_ne _ _ _ (by decide : Reg.x2 ≠ .x5), gpr_write_self, State.read,
      gpr_write_of_ne _ _ _ (by decide : Reg.x2 ≠ .x14), BitVec.setWidth_eq, h₂.x2]
  obtain x15₃ : s₃.gpr .x15 = Sc s₀ := by rw [g₃ _ (by decide) (by decide) (by decide), h₂.x15]
  obtain ax₃ : s₃.gpr .x5 = 0 := by simp only [s₃, gpr_write_self]; decide
  obtain bp : BlockPre s₃ :=
    { sched := ⟨⟨O s₀, 400⟩, by
          show _ ∈ s₂.rd ++ s₂.wr
          rw [h₂.rd, h₂.wr, hp.rd, hp.wr]; simp, by rw [x14₃],
        by show 384 ≤ 400; decide, by show 400 < 2 ^ 64; decide⟩
      scr := ⟨⟨Sc s₀, 640⟩, by show _ ∈ s₂.wr; rw [h₂.wr, hp.wr]; simp, by rw [x15₃], by show 456 ≤ 640; decide,
        by show 640 < 2 ^ 64; decide⟩
      disj := by
        rw [x14₃, x15₃]
        exact (hp.out_scr.symm.sub_left (Region.sub_prefix (by decide))).sub_right (Region.sub_prefix (by decide)) }
  refine WP.seq (WP.mono (block_ok bp) fun s₄ ⟨same₄, x14₄, ax₄, sv₄⟩ => ?_)
  -- The key schedule.
  obtain f₄ : Frame [⟨Sc s₀, 456⟩] s₂.mem s₄.mem := by rw [← x15₃]; exact same₄.frame
  obtain outX : ∀ r ∈ [(⟨Sc s₀, 456⟩ : Region)], (⟨O s₀, 384⟩ : Region).Disjoint r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (hp.out_scr.sub_left (Region.sub_prefix (by decide))).sub_right (Region.sub_prefix (by decide))
  obtain hsch₄ : Spec.TripleDes.scheduleAt s₄.mem (O s₀) = Spec.TripleDes.expandKey (keyB s₀) := by
    rw [scheduleAt_frame f₄ outX, h₂.sched]
  rw [WP.block_append_iff]
  obtain x2₄ : s₄.gpr .x2 = O s₀ + BitVec.ofNat 64 384 := by
    rw [same₄.keep .x2 (by simp [outer]), x2₃]
  obtain wr₄ : s₄.wr = [⟨O s₀, 400⟩, ⟨Sc s₀, 640⟩] := by rw [same₄.wr, ← hp.wr, ← h₂.wr]; rfl
  obtain ⟨s₅, run₅, ax₅, m₅, g₅, sp₅, rd₅, wr₅⟩ := dbl_ok s₄ 0 (by decide) (by
    rw [wr₄, x2₄, Offset.add_add]; rw [← hp.wr]; exact hp.inOut (by decide))
  refine WP.of_runBlock ⟨s₅, run₅, ?_⟩
  obtain x2₅ : s₅.gpr .x2 = O s₀ + BitVec.ofNat 64 384 := by rw [g₅ _ (by decide), x2₄]
  obtain ⟨s₆, run₆, ax₆, m₆, g₆, sp₆, rd₆, wr₆⟩ := dbl_ok s₅ 8 (by decide) (by
    rw [wr₅, wr₄, x2₅, Offset.add_add]; rw [← hp.wr]; exact hp.inOut (by decide))
  refine WP.of_runBlock ⟨s₆, run₆, ?_⟩
  -- Memory.
  obtain c8 : (⟨O s₀ + BitVec.ofNat 64 384, 16⟩ : Region).Contains (O s₀ + BitVec.ofNat 64 384 + BitVec.ofNat 64 8)
      (64 / 8) := Offset.contains_base _ (by decide) (by decide)
  obtain c0 : (⟨O s₀ + BitVec.ofNat 64 384, 16⟩ : Region).Contains (O s₀ + BitVec.ofNat 64 384 + BitVec.ofNat 64 0)
      (64 / 8) := Offset.contains_base _ (by decide) (by decide)
  obtain f₆ : Frame [⟨O s₀ + BitVec.ofNat 64 384, 16⟩] s₄.mem s₆.mem := by
    rw [m₆, m₅, x2₅, x2₄]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ c0).writeW (List.mem_singleton_self _) _ c8
  refine ⟨⟨?_, ?_⟩, fun r hr => ?_⟩
  · show Spec.TripleDes.scheduleAt s₆.mem (O s₀) = Spec.TripleDes.expandKey (keyB s₀)
    rw [scheduleAt_frame f₆ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.base_disjoint _ (by decide) (by omega_arith)), hsch₄]
  · show Spec.Aes.bytesAt s₆.mem (O s₀ + BitVec.ofNat 64 384) 16 =
      (Spec.Cmac.subkeys (Spec.Cmac.tdesWith (Spec.TripleDes.expandKey (keyB s₀))) 8).1 ++
        (Spec.Cmac.subkeys (Spec.Cmac.tdesWith (Spec.TripleDes.expandKey (keyB s₀))) 8).2
    obtain hk : sch s₃ = Spec.TripleDes.expandKey (keyB s₀) := by rw [sch, x14₃]; exact h₂.sched
    rw [subkeys_tdes, m₆, x2₅, ax₅, m₅, x2₄, ax₄, ax₃, hk,
      show O s₀ + BitVec.ofNat 64 384 + BitVec.ofNat 64 0 = O s₀ + BitVec.ofNat 64 384 from BitVec.add_zero _]
    exact bytesAt_store2 _ _ _ _
  · obtain ⟨i, hi, e⟩ := mem_savedRegs hr
    subst e
    have : ∀ i < 9, savedReg i ∉ [Reg.x5, .x6, .x7, .x11] ∧ savedReg i ≠ .x2 ∧ savedReg i ≠ .x5 ∧
        savedReg i ≠ .x14 := by
      decide
    rw [g₆ _ (this i hi).1, g₅ _ (this i hi).1, sv₄ i hi, g₃ _ (this i hi).2.1 (this i hi).2.2.1 (this i hi).2.2.2,
      h₂.saved _ hr]

end VG.Proof.CmacTripleDes.AArch64
