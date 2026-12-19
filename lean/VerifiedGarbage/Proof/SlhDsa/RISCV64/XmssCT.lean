module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.XmssMain
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.WotsCT
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.LevelsCT
public import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Omega
public meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.XmssMain
public meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.WotsCT
public meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.LevelsCT
public meta import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V: `xmssTree`, constant time and verified

As on AArch64 (`Proof/SlhDsa/AArch64/XmssCT.lean`): two runs of `xmssTree`
from states of its precondition that agree on its public data (`scratch`,
`sig` and `sp`; not `idx`, the seeds or the message) leak the same trace
(`xmss_ct`). Each run's state satisfies, at every point of the code, the
invariants of its correctness proof (`Proof/SlhDsa/RISCV64/XmssMain.lean`),
at the same group `j` of leaves, so two runs agree on the registers that
address memory (`s2`, `s4`) and that count the groups (`s5`); the blocks are
constant time by the taint analysis from those registers, for each of the
three sizes (and the heights' block and the leaves' counter for each `h′`
from 2 to 9); the calls of `wotsLeaves4` and
`levels` by their contracts (`RelCT.call`), whose public arguments are the
same in both runs; and the loop's condition agrees since each run's counter
is the same. With a state that satisfies the precondition, it is `Verified`
(`xmss_verified`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.XmssTree

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa.RISCV64.Levels (Lays lays_of)

/-! ## The blocks, by the taint analysis -/

section
variable {L : Layout} (hL : Lays L) {P : State → State → Prop}
include hL

theorem ct_entry (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.a0, .a2], x.gpr r = y.gpr r) :
    RelCT isa P (.seq (.block Xmss.pro) (.seq (Xmss.digits L) (.block [.li .s5 0]))) fun _ _ => True := by
  rcases hL with rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_final (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2], x.gpr r = y.gpr r) :
    RelCT isa P (.block (lea .t2 .s2 Layout.oN ++ copyWords .s2 Layout.oMsg .t2 0 (L.n / 8) ++
      restoreRegs 1 Xmss.saved)) fun _ _ => True := by
  rcases hL with rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_hb {hp : Nat} (hH : 2 ≤ hp) (hH9 : hp ≤ 9)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2, .s4], x.gpr r = y.gpr r) :
    RelCT isa P (.block (lea .t2 .s4 (L.len * L.n) ++ zeroBytesU .t2 0 (hp * L.n) ++
      Tree.setParams (.imm 0) (.imm 0) (.imm 2) (.imm 0) ++
      ([Thash4.mov .a0 .s2] : List Instr) ++ lea .a1 .s2 Layout.oN ++ movV .a2 (2 ^ hp) ++
      ([.li .a3 0, Thash4.mov .a4 .t2, Thash4.mov .a5 .s3] : List Instr))) fun _ _ => True := by
  rcases hL with rfl | rfl | rfl <;>
    rcases (show hp = 2 ∨ hp = 3 ∨ hp = 4 ∨ hp = 5 ∨ hp = 6 ∨ hp = 7 ∨ hp = 8 ∨ hp = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

end

theorem ct_args {P : State → State → Prop}
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2, .s4, .s5], x.gpr r = y.gpr r) :
    RelCT isa P (.block [Thash4.mov .a0 .s2, Thash4.mov .a1 .s5, Thash4.mov .a2 .s3, Thash4.mov .a3 .s4])
      fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_tail {P : State → State → Prop} {hp : Nat} (hH : 2 ≤ hp) (hH9 : hp ≤ 9)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s5], x.gpr r = y.gpr r) :
    RelCT isa P (.block [.addi .s5 .s5 4, .addi .t0 .s5 (-((2 ^ hp : Nat) : Int))]) fun _ _ => True := by
  rcases (show hp = 2 ∨ hp = 3 ∨ hp = 4 ∨ hp = 5 ∨ hp = 6 ∨ hp = 7 ∨ hp = 8 ∨ hp = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

/-! ## Two runs of the same `scratch` and `sig` -/

section
variable {p : Params} {t4 : Prog isa} {σ₁ σ₂ : State} {S sig : Addr} {pk₁ a₁ sk₁ M₁ pk₂ a₂ sk₂ M₂ : List Byte}

/-- A call of `wotsLeaves4`: it keeps `s5` and the stack pointer. -/
theorem wcall_wp (hz : Sz p) (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
    (hd : sdepth t4 ≤ t4Stack) (t4name wn : String) {σ : State} {j : Nat} {v : State}
    (c : Call1 p σ S sig j v) {Q : State → Prop} (k : ∀ s', s'.gpr .s5 = v.gpr .s5 → s'.sp = v.sp → Q s') :
    WP isa (.call wn (Wots.wotsLeaves4 ⟨p.n, p.len⟩ t4name t4)) v Q :=
  WP.callAny (k := wots4Contract p) (Wots4.wots4_correct hz hV.1 hd t4name) c.pre c.c₁ c.c₂
    (fun s' _ _ h₃ _ h₅ _ => k s' (h₅ _ (by decide)) h₃)
    (by rw [Wots4.wots4_sdepth]; unfold t4Stack at hd; omega)

/-- A group of leaves, in two runs at the same group `j`. -/
theorem body_rel (hz : Sz p) (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
    (hd : sdepth t4 ≤ t4Stack) (t4name wn : String) (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9)
    (hR₁ : Regions σ₁ S [] ⟨sig, p.xmssSigLen⟩) (hR₂ : Regions σ₂ S [] ⟨sig, p.xmssSigLen⟩)
    (hidx₁ : (σ₁.gpr .a1).toNat < 2 ^ 32) (hidx₂ : (σ₂.gpr .a1).toNat < 2 ^ 32) (hsp : σ₁.sp = σ₂.sp)
    {j : Nat} (hj : 4 * (j + 1) ≤ 2 ^ p.hp) :
    RelCT isa (fun a b => LInv p σ₁ S sig pk₁ a₁ sk₁ M₁ j a ∧ LInv p σ₂ S sig pk₂ a₂ sk₂ M₂ j b)
      (Xmss.leafBody ⟨p.n, p.len⟩ p.hp t4name wn t4) fun _ _ => True := by
  unfold Xmss.leafBody
  refine relSeq (B₁ := fun v => Call1 p σ₁ S sig j v ∧ v.gpr .s5 = BitVec.ofNat 64 (4 * j) ∧ v.sp = σ₁.sp)
    (B₂ := fun v => Call1 p σ₂ S sig j v ∧ v.gpr .s5 = BitVec.ofNat 64 (4 * j) ∧ v.sp = σ₂.sp)
    (ct_args fun a b ⟨ha, hb⟩ => ⟨by rw [ha.sp, hb.sp, hsp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [ha.s2, hb.s2]
      · rw [ha.s4, hb.s4]
      · rw [ha.s5, hb.s5]⟩)
    (fun a ha => WP.mono (args_ok hz hhp9 hR₁ hidx₁ hj ha) fun v ⟨c, O⟩ =>
      ⟨c, by rw [O.get _ (by decide), ha.s5], by rw [O.sp, ha.sp]⟩)
    (fun b hb => WP.mono (args_ok hz hhp9 hR₂ hidx₂ hj hb) fun v ⟨c, O⟩ =>
      ⟨c, by rw [O.get _ (by decide), hb.s5], by rw [O.sp, hb.sp]⟩) ?_
  refine relSeq (B₁ := fun s' => s'.gpr .s5 = BitVec.ofNat 64 (4 * j) ∧ s'.sp = σ₁.sp)
    (B₂ := fun s' => s'.gpr .s5 = BitVec.ofNat 64 (4 * j) ∧ s'.sp = σ₂.sp)
    (RelCT.call (Wots4.wots4_correct hz hV.1 hd t4name) (Wots4.wots4_ct hz hV.1 hd hV.2.1 t4name) [] _
      fun a b ⟨⟨c₁, _, s₁⟩, ⟨c₂, _, s₂⟩⟩ => ⟨c₁.pre, c₂.pre,
        ⟨by rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), c₁.a0, c₂.a0],
          by rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), c₁.a1, c₂.a1],
          by rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), c₁.a3, c₂.a3],
          by simp only [State.withRegions_sp, State.callEntry_sp]; rw [s₁, s₂, hsp]⟩,
        c₁.c₁, c₁.c₂, c₂.c₁, c₂.c₂⟩)
    (fun v ⟨c, h5, hs⟩ => wcall_wp hz hV hd t4name wn c fun s' e5 esp => ⟨by rw [e5, h5], by rw [esp, hs]⟩)
    (fun v ⟨c, h5, hs⟩ => wcall_wp hz hV hd t4name wn c fun s' e5 esp => ⟨by rw [e5, h5], by rw [esp, hs]⟩) ?_
  exact ct_tail hhp hhp9 fun a b ⟨ha, hb⟩ => ⟨by rw [ha.2, hb.2, hsp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [ha.1, hb.1]⟩

/-- The leaves' loop, in two runs. -/
theorem leaves_rel (hz : Sz p) (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
    (hd : sdepth t4 ≤ t4Stack) (t4name wn : String) (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9)
    (hR₁ : Regions σ₁ S [] ⟨sig, p.xmssSigLen⟩) (hR₂ : Regions σ₂ S [] ⟨sig, p.xmssSigLen⟩)
    (hidx₁ : (σ₁.gpr .a1).toNat < 2 ^ 32) (hidx₂ : (σ₂.gpr .a1).toNat < 2 ^ 32) (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (fun a b => LInv p σ₁ S sig pk₁ a₁ sk₁ M₁ 0 a ∧ LInv p σ₂ S sig pk₂ a₂ sk₂ M₂ 0 b)
      (.loop (Xmss.leafBody ⟨p.n, p.len⟩ p.hp t4name wn t4) (.nonzero .t0))
      fun a b => LInv p σ₁ S sig pk₁ a₁ sk₁ M₁ (2 ^ (p.hp - 2)) a ∧
        LInv p σ₂ S sig pk₂ a₂ sk₂ M₂ (2 ^ (p.hp - 2)) b := by
  have h4 := pow_hp hhp
  refine RelCT.mono (relLoop (I₁ := LI p σ₁ S sig pk₁ a₁ sk₁ M₁) (I₂ := LI p σ₂ S sig pk₂ a₂ sk₂ M₂)
    (fun m => !decide (m = 1)) (fun m => m - 1) (fun m => ?_)
    (leaves_step hz hV hd t4name wn hhp hhp9 hR₁ hidx₁) (leaves_step hz hV hd t4name wn hhp hhp9 hR₂ hidx₂)
    (2 ^ (p.hp - 2))) (fun a b ⟨ha, hb⟩ => ⟨⟨0, by omega, Nat.one_le_two_pow, ha⟩,
      ⟨0, by omega, Nat.one_le_two_pow, hb⟩⟩) fun _ _ h => h
  refine RelCT.mono (RelCT.exists_ (P := fun j a b => j < 2 ^ (p.hp - 2) ∧
      LInv p σ₁ S sig pk₁ a₁ sk₁ M₁ j a ∧ LInv p σ₂ S sig pk₂ a₂ sk₂ M₂ j b) fun j => ?_)
    (fun a b ⟨⟨j, hm, hj, ha⟩, ⟨j', hm', _, hb⟩⟩ => ⟨j, hj, ha, by
      obtain rfl : j' = j := by omega
      exact hb⟩) fun _ _ h => h
  by_cases hj : j < 2 ^ (p.hp - 2)
  · exact RelCT.mono (body_rel hz hV hd t4name wn hhp hhp9 hR₁ hR₂ hidx₁ hidx₂ hsp (by omega))
      (fun _ _ h => h.2) fun _ _ h => h
  · exact RelCT.of_false fun _ _ h => hj h.1

/-- The heights, in two runs. -/
theorem heights_rel (hz : Sz p) (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
    (hd : sdepth t4 ≤ t4Stack) (t4name ln : String) (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9)
    (hR₁ : Regions σ₁ S [] ⟨sig, p.xmssSigLen⟩) (hR₂ : Regions σ₂ S [] ⟨sig, p.xmssSigLen⟩)
    (hidx₁ : (σ₁.gpr .a1).toNat < 2 ^ 32) (hidx₂ : (σ₂.gpr .a1).toNat < 2 ^ 32) (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (fun a b => LInv p σ₁ S sig pk₁ a₁ sk₁ M₁ (2 ^ (p.hp - 2)) a ∧
        LInv p σ₂ S sig pk₂ a₂ sk₂ M₂ (2 ^ (p.hp - 2)) b)
      (Xmss.heights ⟨p.n, p.len⟩ p.hp t4name ln t4) fun _ _ => True := by
  have hfS : S.toNat + 65536 ≤ 2 ^ 64 := by have := hR₁.scr_fit; simpa [scratchLen] using this
  have h512 : 2 ^ p.hp ≤ 512 :=
    calc 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp9
      _ = 512 := rfl
  obtain ⟨AU, hAU⟩ : ∃ AU, AU = sig + BitVec.ofNat 64 (p.len * p.n) := ⟨_, rfl⟩
  unfold Xmss.heights
  refine relSeq (B₁ := fun v => ∃ u, LInv p σ₁ S sig pk₁ a₁ sk₁ M₁ (2 ^ (p.hp - 2)) u ∧ HB p u v S AU)
    (B₂ := fun v => ∃ u, LInv p σ₂ S sig pk₂ a₂ sk₂ M₂ (2 ^ (p.hp - 2)) u ∧ HB p u v S AU)
    (ct_hb (lays_of hz) hhp hhp9 fun a b ⟨ha, hb⟩ => ⟨by rw [ha.sp, hb.sp, hsp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [ha.s2, hb.s2]
      · rw [ha.s4, hb.s4]⟩)
    (fun u hu => hblock_ok hz hhp9 hu.s2 hu.s4 (by rw [hu.wr]; exact regions_scr hR₁)
      (by rw [hu.wr]; exact regions_out hR₁) hfS hR₁.scr_al hR₁.out_scr fun v hv => ⟨u, hu, by rw [hAU]; exact hv⟩)
    (fun u hu => hblock_ok hz hhp9 hu.s2 hu.s4 (by rw [hu.wr]; exact regions_scr hR₂)
      (by rw [hu.wr]; exact regions_out hR₂) hfS hR₂.scr_al hR₂.out_scr fun v hv => ⟨u, hu, by rw [hAU]; exact hv⟩)
    (RelCT.call (Levels.levels_correct hz hV hd t4name) (Levels.levels_ct hz hV hd t4name) []
      [⟨S, scratchLen⟩, ⟨AU, p.hp * p.n⟩]
      fun a b ⟨⟨u₁, hu₁, hv₁⟩, ⟨u₂, hu₂, hv₂⟩⟩ => ?_)
  obtain ⟨q₁, c₁, w₁⟩ := levels_pre hz (by omega) hhp9 hR₁ hAU hv₁ (by rw [hv₁.a5, hu₁.s3]; exact hidx₁)
    (by rw [hv₁.keep.wr, hu₁.wr]) (by rw [hv₁.keep.sp, hu₁.sp]) (hb_env hz hR₁ hAU hu₁.env hv₁)
  obtain ⟨q₂, c₂, w₂⟩ := levels_pre hz (by omega) hhp9 hR₂ hAU hv₂ (by rw [hv₂.a5, hu₂.s3]; exact hidx₂)
    (by rw [hv₂.keep.wr, hu₂.wr]) (by rw [hv₂.keep.sp, hu₂.sp]) (hb_env hz hR₂ hAU hu₂.env hv₂)
  refine ⟨q₁, q₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂⟩
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hv₁.a0, hv₂.a0]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hv₁.a1, hv₂.a1]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hv₁.a2, hv₂.a2]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hv₁.a3, hv₂.a3]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hv₁.a4, hv₂.a4]
  · simp only [State.withRegions_sp, State.callEntry_sp]
    rw [hv₁.keep.sp, hv₂.keep.sp, hu₁.sp, hu₂.sp, hsp]

/-- `xmssTree`, in two runs from states of its precondition that agree on
its public data. -/
theorem xmss_rel (hz : Sz p) (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
    (hd : sdepth t4 ≤ t4Stack) (t4name wn ln : String) (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9)
    (hS₁ : σ₁.gpr .a0 = S) (hS₂ : σ₂.gpr .a0 = S) (hg₁ : σ₁.gpr .a2 = sig) (hg₂ : σ₂.gpr .a2 = sig)
    (hR₁ : Regions σ₁ S [] ⟨sig, p.xmssSigLen⟩) (hR₂ : Regions σ₂ S [] ⟨sig, p.xmssSigLen⟩)
    (hE₁ : Env p σ₁.mem S pk₁ a₁) (hE₂ : Env p σ₂.mem S pk₂ a₂)
    (hidx₁ : (σ₁.gpr .a1).toNat < 2 ^ 32) (hidx₂ : (σ₂.gpr .a1).toNat < 2 ^ 32) (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (Xmss.xmssTree ⟨p.n, p.len⟩ p.hp t4name wn ln t4) fun _ _ => True := by
  unfold Xmss.xmssTree
  refine relSeq
    (B₁ := LInv p σ₁ S sig pk₁ a₁ (bytesAt σ₁.mem (at' S Layout.oSkSeed) p.n)
      (bytesAt σ₁.mem (at' S Layout.oMsg) p.n) 0)
    (B₂ := LInv p σ₂ S sig pk₂ a₂ (bytesAt σ₂.mem (at' S Layout.oSkSeed) p.n)
      (bytesAt σ₂.mem (at' S Layout.oMsg) p.n) 0)
    (ct_entry (lays_of hz) fun a b ⟨e₁, e₂⟩ => by
      subst e₁ e₂
      refine ⟨hsp, fun r hr => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hS₁, hS₂]
      · rw [hg₁, hg₂])
    (fun _ e => by
      subst e
      have := entry_ok hz hS₁ (by rw [hg₁]; exact hR₁) hE₁ rfl
      rwa [hg₁] at this)
    (fun _ e => by
      subst e
      have := entry_ok hz hS₂ (by rw [hg₂]; exact hR₂) hE₂ rfl
      rwa [hg₂] at this) ?_
  refine relSeq (B₁ := LInv p σ₁ S sig pk₁ a₁ (bytesAt σ₁.mem (at' S Layout.oSkSeed) p.n)
      (bytesAt σ₁.mem (at' S Layout.oMsg) p.n) (2 ^ (p.hp - 2)))
    (B₂ := LInv p σ₂ S sig pk₂ a₂ (bytesAt σ₂.mem (at' S Layout.oSkSeed) p.n)
      (bytesAt σ₂.mem (at' S Layout.oMsg) p.n) (2 ^ (p.hp - 2)))
    (RelCT.mono (leaves_rel hz hV hd t4name wn hhp hhp9 hR₁ hR₂ hidx₁ hidx₂ hsp) (fun _ _ h => h) fun _ _ _ => trivial)
    (fun _ h => leaves_ok hz hV hd t4name wn hhp hhp9 hR₁ hidx₁ h)
    (fun _ h => leaves_ok hz hV hd t4name wn hhp hhp9 hR₂ hidx₂ h) ?_
  refine relSeq (B₁ := HPost p σ₁ S sig pk₁ a₁ (bytesAt σ₁.mem (at' S Layout.oSkSeed) p.n)
      (bytesAt σ₁.mem (at' S Layout.oMsg) p.n))
    (B₂ := HPost p σ₂ S sig pk₂ a₂ (bytesAt σ₂.mem (at' S Layout.oSkSeed) p.n)
      (bytesAt σ₂.mem (at' S Layout.oMsg) p.n))
    (heights_rel hz hV hd t4name ln hhp hhp9 hR₁ hR₂ hidx₁ hidx₂ hsp)
    (fun _ h => heights_ok hz hV hd t4name ln hhp hhp9 hR₁ hidx₁ h)
    (fun _ h => heights_ok hz hV hd t4name ln hhp hhp9 hR₂ hidx₂ h) ?_
  exact ct_final (lays_of hz) fun a b ⟨ha, hb⟩ => ⟨by rw [ha.sp, hb.sp, hsp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [ha.s2, hb.s2]⟩

end

/-- `xmssTree` is constant time, calling `wotsLeaves4` and `levels` with a
`thash` of four lanes that meets its contract within `t4Stack` bytes of
stack. -/
theorem xmss_ct {p : Params} (hz : Sz p) {t4 : Prog isa}
    (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack)
    (t4name wn ln : String) (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9) :
    ConstantTime isa (xmssContract p).pre (xmssContract p).pub
      (Xmss.xmssTree ⟨p.n, p.len⟩ p.hp t4name wn ln t4) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  obtain ⟨hR₁, ⟨pk₁, a₁, hE₁⟩, hidx₁⟩ := h₁
  obtain ⟨hR₂, ⟨pk₂, a₂, hE₂⟩, hidx₂⟩ := h₂
  obtain ⟨p0, p2, psp⟩ := hp
  rw [← p0, ← p2] at hR₂
  rw [← p0] at hE₂
  exact (xmss_rel hz hV hd t4name wn ln hhp hhp9 rfl p0.symm rfl p2.symm hR₁ hR₂ hE₁ hE₂ hidx₁ hidx₂ psp
    _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-- `xmssTree` meets `xmssContract`, for every `thash` of four lanes that
meets `thash4Contract (famOf p) 4 p.n` within `t4Stack` bytes of stack,
given a state of the precondition. -/
theorem xmss_verified {p : Params} (hz : Sz p) {t4 : Prog isa}
    (hV : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack)
    (t4name wn ln : String) (hhp : 2 ≤ p.hp) (hhp9 : p.hp ≤ 9) (hsat : ∃ s, (xmssContract p).pre s) :
    Verified RISCV64.target (Xmss.xmssTree ⟨p.n, p.len⟩ p.hp t4name wn ln t4) (xmssContract p) :=
  ⟨xmss_correct hz hV hd t4name wn ln hhp hhp9, xmss_ct hz hV hd t4name wn ln hhp hhp9, hsat⟩

end VG.Proof.SlhDsa.RISCV64.XmssTree
