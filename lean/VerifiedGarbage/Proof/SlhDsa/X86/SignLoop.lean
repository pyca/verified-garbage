module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignTail
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `sign`: the hypertree

Untrusted: everything here is checked by Lean. The loop over the `d`
layers (`layerBody`): after `k` layers (`LI k`), `esi` is `k`, `edi` the
next XMSS signature, the `k` XMSS signatures are written (`hsSig`), the
root of the last tree is at `oMsg` and the indices of the next one are in
frame 3's variables (`hsFold`). A layer: the lanes' addresses (`la_wp`), the
call of `xmssTree` (`xmss_piece`), the next indices (`lc_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Shake (treeLanes nextIdx var aSig)
open VG.Proof.MlKem.X86 (P0 E0 Piece)
open VG.Proof.SlhDsa (layerTree forsAdrs treeAdrs)
open VG.Proof.SlhDsa.X86_64.SignTop (hsFold hsSig hsStep hsFold_succ hsFold_zero hsFold_leaf)

section
variable (p : Params) (s₀ : State)

/-- The state of the hypertree after `k` layers. -/
abbrev HY (k : Nat) : List Byte × Nat × Nat :=
  hsFold p (PKF p s₀) (SKc p s₀ 0) (SKc p s₀ 2) (T0 p s₀) (L0 p s₀) k
/-- Layer `j`'s XMSS signature. -/
abbrev HS (j : Nat) : List Byte := hsSig p (PKF p s₀) (SKc p s₀ 0) (SKc p s₀ 2) (T0 p s₀) (L0 p s₀) j
/-- Where it is in the signature. -/
abbrev oL (j : Nat) : Nat := p.n + p.forsSigLen + j * p.xmssSigLen

end

/-- The signature and the root after `k` layers. -/
structure LM (p : Params) (s₀ : State) (k : Nat) (m : Mem) : Prop where
  r : bytesAt m (SIGA s₀) p.n = Rv p s₀
  sf : bytesAt m (SIGA s₀ + BitVec.ofNat 64 p.n) p.forsSigLen = sigF p s₀
  hs : ∀ j < k, bytesAt m (SIGA s₀ + BitVec.ofNat 64 (oL p j)) p.xmssSigLen = HS p s₀ j
  msg : bytesAt m (at' (SA s₀) Layout.oMsg) p.n = (HY p s₀ k).1

/-- After `k` layers. -/
structure LI (p : Params) (stack : Nat) (k : Nat) (s₀ s : State) : Prop where
  ctx : Ctx p stack s₀ s
  esi : s.gpr .esi = BitVec.ofNat 32 k
  edi : s.gpr .edi = arg s₀ 6 + BitVec.ofNat 32 (oL p k)
  lm : LM p s₀ k s.mem
  vars : Vars s.mem (SA s₀) (HY p s₀ k).2.1 (HY p s₀ k).2.2

/-- Layer `k`, before the call. -/
structure LA (p : Params) (stack : Nat) (k : Nat) (s₀ s : State) : Prop where
  li : LI p stack k s₀ s
  adA : ∀ j < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA j + p.n)) 16 = layerTree k (HY p s₀ k).2.1
  adB : ∀ j < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneB j + p.n)) 16 = layerTree k (HY p s₀ k).2.1
  eax : s.gpr .eax = arg s₀ 6 + BitVec.ofNat 32 (oL p k)
  ecx : s.gpr .ecx = BitVec.ofNat 32 (HY p s₀ k).2.2

/-- Layer `k`, after the call. -/
structure LB (p : Params) (stack : Nat) (k : Nat) (s₀ s : State) : Prop where
  ctx : Ctx p stack s₀ s
  esi : s.gpr .esi = BitVec.ofNat 32 k
  edi : s.gpr .edi = arg s₀ 6 + BitVec.ofNat 32 (oL p k)
  lm : LM p s₀ (k + 1) s.mem
  vars : Vars s.mem (SA s₀) (HY p s₀ k).2.1 (HY p s₀ k).2.2

section
variable {p : Params} {stack : Nat} {s₀ : State}

theorem oL_le (hP : PF p) {j : Nat} (hj : j < p.d) : oL p j + p.xmssSigLen ≤ p.sigLen := by
  have h := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ p.d from hj)
  rw [Nat.succ_mul] at h
  have := hP.sl
  show p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen ≤ p.sigLen
  omega_arith

theorem oL_succ (j : Nat) : oL p (j + 1) = oL p j + p.xmssSigLen := by
  show p.n + p.forsSigLen + (j + 1) * p.xmssSigLen = p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen
  rw [Nat.succ_mul]; omega_arith

theorem HF_leaf (hP : PF p) (k : Nat) : (HY p s₀ k).2.2 < 2 ^ p.hp := hsFold_leaf p (L0_lt hP s₀) k

/-- A frame in `scratch` apart from `oMsg` keeps `LM`. -/
theorem LM.keep (hP : PF p) (he : Ent p stack s₀) {k : Nat} (hk : k ≤ p.d) {m m' : Mem} (h : LM p s₀ k m)
    {rs : List Region} (hf : Frame rs m m') (hsub : ∀ r ∈ rs, Region.Sub r (SC s₀))
    (hmsg : ∀ r ∈ rs, Region.Disjoint ⟨at' (SA s₀) Layout.oMsg, p.n⟩ r) : LM p s₀ k m' := by
  have hsl := hP.sl
  refine ⟨?_, ?_, fun j hj => ?_, ?_⟩
  · have := scr_keepSig he hf hsub (e := 0) (k := p.n) (by omega_arith)
    rw [BitVec.add_zero] at this; rw [this, h.r]
  · rw [scr_keepSig he hf hsub (by omega_arith), h.sf]
  · rw [scr_keepSig he hf hsub (oL_le hP (by omega_arith)), h.hs j hj]
  · rw [bytesAt_frame hf hmsg (by have := hP.n32; omega_arith), h.msg]

theorem toNat_k (hP : PF p) {k : Nat} (hk : k ≤ p.d) : (BitVec.ofNat 32 k).toNat = k := by
  have := hP.d22; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_arith)

end

/-! ## The lanes' addresses -/

abbrev laC (p : Params) : List Instr := treeLanes p .esi ++ [.mov .eax (.reg .edi), .mov .ecx (.mem (var 2))]

theorem la_wp {p : Params} (hP : PF p) {stack : Nat} {s₀ : State} (he : Ent p stack s₀) {k : Nat} (hk : k < p.d)
    {s : State} (h : LI p stack k s₀ s) : WP isa (.block (laC p)) s (LA p stack k s₀) := by
  have hn := hP.n32
  have hc := h.ctx
  refine lanes_ok hP he hc.ebx (sc_wr he hc) h.vars (lr := .esi) (by decide) fun s₃ g₃ r₃ w₃ f₃ l₃ => ?_
  rw [h.esi, toNat_k hP (Nat.le_of_lt hk)] at l₃
  have hc₃ : Ctx p stack s₀ s₃ := hc.keep he hn r₃ w₃ (g₃ _ (by decide)) (g₃ _ (by decide)) f₃
    (fun r hr => adrs_free hP r hr)
  have v₃ : Vars s₃.mem (SA s₀) (HY p s₀ k).2.1 (HY p s₀ k).2.2 :=
    h.vars.keep f₃ (adrs_above hn (SA s₀) (by decide))
  have m₃ : LM p s₀ k s₃.mem := h.lm.keep hP he (Nat.le_of_lt hk) f₃ (adrs_sub hn (SA s₀))
    (adrs_below hn (SA s₀) (by decide) (by have : Layout.oMsg = 30496 := rfl; omega_arith))
  refine wp_mov fun s₄ u₄ => ?_
  have hb₄ : s₄.gpr .ebx = arg s₀ 7 := by rw [u₄.other _ (by decide), hc₃.ebx]
  have ea : addr (arg s₀ 7) (Layout.oVar 3 2) = at' (SA s₀) (Layout.oVar 3 2) := scr_ea he (by decide)
  refine wp_ldm hb₄ (by
      rw [ea, u₄.rd, u₄.wr]
      exact ⟨SC s₀, List.mem_append_right _ (sc_wr he hc₃), Offset.contains_base _ (by decide) (by decide)⟩)
    fun s₅ u₅ => WP.block_nil ?_
  have m₅ : s₅.mem = s₃.mem := by rw [u₅.mem, u₄.mem]
  have g₅ : ∀ r, r ≠ .eax → r ≠ .ecx → s₅.gpr r = s.gpr r := fun r h1 h2 => by
    rw [u₅.other _ h2, u₄.other _ h1, g₃ _ h1]
  refine ⟨⟨hc₃.regs (by rw [u₅.rd, u₄.rd]) (by rw [u₅.wr, u₄.wr]) m₅
      (by rw [u₅.other _ (by decide), u₄.other _ (by decide)]) (by rw [u₅.other _ (by decide), hb₄, hc₃.ebx]),
      by rw [g₅ _ (by decide) (by decide), h.esi], by rw [g₅ _ (by decide) (by decide), h.edi],
      by rw [m₅]; exact m₃, by rw [m₅]; exact v₃⟩,
    fun j hj => by rw [m₅]; exact (l₃ j hj).1, fun j hj => by rw [m₅]; exact (l₃ j hj).2, ?_, ?_⟩
  · rw [u₅.other _ (by decide), u₄.gpr, g₃ _ (by decide), h.edi]
  · rw [u₅.gpr, ea, u₄.mem]; exact v₃.v2

/-! ## The next indices -/

abbrev lcC (p : Params) : List Instr :=
  nextIdx p ++ [.alu .add .edi (.imm (BitVec.ofNat 32 p.xmssSigLen)), .alu .add .esi (.imm 1),
    .alu .cmp .esi (.imm (BitVec.ofNat 32 p.d))]

theorem lc_wp {p : Params} (hP : PF p) {stack : Nat} {s₀ : State} (he : Ent p stack s₀) {k : Nat} (hk : k < p.d)
    {s : State} (h : LB p stack k s₀ s) :
    WP isa (.block (lcC p)) s fun s' => LI p stack (k + 1) s₀ s' ∧ isa.eval .ne s' = some (decide (k + 1 < p.d)) := by
  have hn := hP.n32
  have hc := h.ctx
  have hd := hP.d22
  refine next_ok hP he hc.ebx (sc_wr he hc) h.vars fun s₁ g₁ r₁ w₁ f₁ v₁ => ?_
  have hsV : ∀ r ∈ [VARS (SA s₀)], Region.Sub r (SC s₀) := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact Ent.scr_sub (by decide)
  have hc₁ : Ctx p stack s₀ s₁ := hc.keep he hn r₁ w₁ (g₁ _ (by decide) (by decide) (by decide))
    (g₁ _ (by decide) (by decide) (by decide)) f₁ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact free_off hn (freeO_low (by decide))
  have m₁ : LM p s₀ (k + 1) s₁.mem := h.lm.keep hP he hk f₁ hsV fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint _ (.inr (by decide)) (by have : Layout.oMsg = 30496 := rfl; omega_arith) (by decide)
  refine wp_addi fun s₂ u₂ => wp_addi fun s₃ u₃ => wp_cmpi fun s₄ u₄ _ z₄ => WP.block_nil ⟨?_, ?_⟩
  · have g₄ : ∀ r, r ≠ .esi → r ≠ .edi → s₄.gpr r = s₁.gpr r := fun r h1 h2 => by
      rw [u₄.gpr, u₃.other _ h1, u₂.other _ h2]
    have m₄ : s₄.mem = s₁.mem := by rw [u₄.mem, u₃.mem, u₂.mem]
    refine ⟨hc₁.regs (by rw [u₄.rd, u₃.rd, u₂.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr]) m₄
        (g₄ _ (by decide) (by decide)) (g₄ _ (by decide) (by decide)), ?_, ?_, by rw [m₄]; exact m₁, ?_⟩
    · rw [u₄.gpr, u₃.gpr, u₂.other _ (by decide), g₁ _ (by decide) (by decide) (by decide), h.esi,
        show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.ofNat_add_ofNat]
    · rw [u₄.gpr, u₃.other _ (by decide), u₂.gpr, g₁ _ (by decide) (by decide) (by decide), h.edi, BitVec.add_assoc,
        BitVec.ofNat_add_ofNat, oL_succ]
    · rw [m₄, show HY p s₀ (k + 1) = hsStep p (SKc p s₀ 0) (SKc p s₀ 2) (HY p s₀ k) k from hsFold_succ ..]
      exact v₁
  · show s₄.zf.map (!·) = _
    rw [z₄, u₃.gpr, u₂.other _ (by decide), g₁ _ (by decide) (by decide) (by decide), h.esi,
      show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.ofNat_add_ofNat, Option.map_some,
      Proof.MlKem.X86.sub_beq_zero, toNat_k hP (show k + 1 ≤ p.d by omega_arith), toNat_k hP (Nat.le_refl _)]
    by_cases hl : k + 1 < p.d
    · rw [decide_eq_true hl, decide_eq_false (by omega_arith)]; rfl
    · rw [decide_eq_false hl, decide_eq_true (by omega_arith)]; rfl


/-! ## The call of `xmssTree` -/

theorem xmss_piece {p : Params} (hP : PF p) {stack : Nat} {f : Impl.SlhDsa.X86.Shake.Fns} {stkX : Nat}
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode p f) (xmssContract p stkX))
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f))
    (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ stkX) (hst : stkX + 28 ≤ stack) {k : Nat} (hk : k < p.d) :
    Piece (Ent p stack) (SPub p) (LA p stack k) (LB p stack k)
      (Impl.MlKem.X86.callWith [.ecx, .eax] f.xmssName (Impl.SlhDsa.X86.Shake.xmssCode p f)) := by
  have hn := hP.n32
  have hdl := oL_le hP hk
  have hsl := hP.sl
  have eoL : oL p k = p.n + p.forsSigLen + k * p.xmssSigLen := rfl
  have hsig := hP.sig
  have hp9 := hP.hp9
  have hI : ∀ s₀ : State, (HY p s₀ k).2.2 < 2 ^ 32 := fun s₀ =>
    Nat.lt_of_lt_of_le (HF_leaf hP k) (Nat.pow_le_pow_right (by decide) (by omega_arith))
  have ekp : ∀ {s₀ s : State} (he : Ent p stack s₀) (h : LA p stack k s₀ s),
      (arg (cT s₀ (oL p k) p.xmssSigLen s) 1).toNat = (HY p s₀ k).2.2 := fun he h => by
    rw [cT_arg1 he h.li.ctx, h.ecx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hI _)]
  refine tcall_piece hvX.1 hvX.2.1 hspX hsuX hst hdl hP.xsl0 (fun _ _ _ h => ⟨h.li.ctx, h.eax⟩)
    (fun s₀ s he h hR => ⟨hR, ⟨_, _, by rw [cT_scrA h.li.ctx]; exact env_cT hP he h.li.ctx h.adA h.adB⟩, by
      rw [ekp he h]
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le (HF_leaf hP k) (Nat.pow_le_pow_right (by decide) (by omega_arith)))⟩)
    (fun _ _ a b c => ⟨a, b, c⟩) fun s₀ s s' he h e₁ e₂ e₃ ⟨s₂, F2, post⟩ => ?_
  have hc := h.li.ctx
  obtain ⟨-, hroot, hsig, hfr⟩ := post (SKc p s₀ 2) (layerTree k (HY p s₀ k).2.1) (SKc p s₀ 0)
    (by rw [cT_scrA hc]; exact env_cT hP he hc h.adA h.adB) (by rw [cT_scrA hc]; exact sk_cT hP he hc)
  have FL := cT_frame he hc h.eax (by have := hP.xsl0; omega_arith) hfr F2
  have F2' : Frame [below (E1 s₀) 8] s₂.mem s'.mem := by rw [hc.esp] at F2; exact F2
  have hO : Layout.oMsg + p.n ≤ scrLen := by
    have : Layout.oMsg = 30496 := rfl; have : scrLen = 65536 := rfl; omega_arith
  have eM : bytesAt (cT s₀ (oL p k) p.xmssSigLen s).mem (at' (SA s₀) Layout.oMsg) p.n = (HY p s₀ k).1 := by
    rw [stk_keepScr he (cT_mem he hc) (by decide) hO]; exact h.li.lm.msg
  rw [cT_scrA hc, ekp he h, eM] at hsig
  rw [cT_scrA hc] at hroot
  rw [cT_arg0 he hc, h.eax, sig32 he (by have := hP.xsl0; omega_arith)] at hsig
  have hsg := hsig (HF_leaf hP k)
  have lm := h.li.lm
  refine ⟨hc.keep he hn e₁ e₂ (e₃ _ (by decide)) (e₃ _ (by decide)) FL (flt_free he hP hdl hst),
    by rw [e₃ _ (by decide)]; exact h.li.esi, by rw [e₃ _ (by decide)]; exact h.li.edi, ⟨?_, ?_, fun j hj => ?_, ?_⟩,
    h.li.vars.keep FL (flt_scr he hP hdl hst (fun q hq => changesO_vars hP q hq) (by decide))⟩
  · have := bytesAt_frame FL (flt_sig he hP hdl hst (e := 0) (k := p.n) (.inl (by omega_arith))
      (by omega_arith)) (by omega_arith)
    rw [BitVec.add_zero] at this; rw [this, lm.r]
  · rw [bytesAt_frame FL (flt_sig he hP hdl hst (.inl (by omega_arith)) (by omega_arith)) (by omega_arith), lm.sf]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have eoJ : oL p j = p.n + p.forsSigLen + j * p.xmssSigLen := rfl
      have hj' : oL p j + p.xmssSigLen ≤ oL p k := by
        have := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ k from hj)
        rw [Nat.succ_mul] at this; omega_arith
      rw [bytesAt_frame FL (flt_sig he hP hdl hst (.inl hj') (by omega_arith)) (by omega_arith), lm.hs j hj]
    · rw [stk_keepSig he F2' (by decide) hdl, hsg]; rfl
  · rw [stk_keepScr he F2' (by decide) hO, hroot,
      show HY p s₀ (k + 1) = hsStep p (SKc p s₀ 0) (SKc p s₀ 2) (HY p s₀ k) k from hsFold_succ ..]
    rfl


/-! ## The tail, as a piece -/

/-- The block before the loop. -/
abbrev preC (p : Params) : List Instr :=
  [.mov .esi (.imm 0), .mov .edi (.mem aSig), .alu .add .edi (.imm (BitVec.ofNat 32 (p.n + p.forsSigLen)))]

/-- The taint checks of the tail's blocks. -/
structure TT (p : Params) : Prop where
  a : ∃ hc, (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (blkA p)) hc).isSome = true
  pre : ∃ hc, (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (preC p)) hc).isSome = true
  la : ∃ hc, (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (laC p)) hc).isSome = true
  lc : ∃ hc, (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (lcC p)) hc).isSome = true
  fin : ∃ hc, (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block [.mov .eax (.imm 1)]) hc).isSome = true

/-- The end of the tail. -/
structure Fin (p : Params) (stack : Nat) (s₀ s : State) : Prop where
  ctx : Ctx p stack s₀ s
  eax : s.gpr .eax = 1
  lm : LM p s₀ p.d s.mem

section
variable {p : Params} {stack : Nat}

theorem ctx_regs {s₀ s₀' s s' : State} (hq : SPub p s₀ s₀') (h : Ctx p stack s₀ s) (h' : Ctx p stack s₀' s') :
    ∀ r ∈ [Reg.esp, .ebx], s.gpr r = s'.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [h.esp, h'.esp, E1, E1, E0, E0, hq.esp]
  · rw [h.ebx, h'.ebx, hq.args 7 (by decide)]

theorem pre_wp {s₀ s : State} (he : Ent p stack s₀) (h : F1 p stack s₀ s) :
    WP isa (.block (preC p)) s (LI p stack 0 s₀) := by
  have hc := h.ctx
  refine wp_movi fun s₁ u₁ => wp_ldm rfl ?_ fun s₂ u₂ => wp_addi fun s₃ u₃ => WP.block_nil ?_
  · rw [u₁.rd, u₁.wr, u₁.other _ (by decide)]; exact hc.argIn he (i := 6) (by decide)
  have m₃ : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  refine ⟨hc.regs (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr]) m₃
      (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
      (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)]),
    by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl, ?_,
    ⟨by rw [m₃]; exact h.r, by rw [m₃]; exact h.sf, fun j hj => absurd hj (Nat.not_lt_zero _),
      by rw [m₃]; exact h.pk⟩, by rw [m₃]; exact h.vars⟩
  rw [u₃.gpr, u₂.gpr, u₁.mem, u₁.other _ (by decide), hc.argV (by decide),
    show oL p 0 = p.n + p.forsSigLen by simp only [oL, Nat.zero_mul, Nat.add_zero]]

theorem fin_wp {s₀ s : State} (h : LI p stack p.d s₀ s) :
    WP isa (.block [.mov .eax (.imm 1)]) s (Fin p stack s₀) :=
  wp_movi fun s₁ u₁ => WP.block_nil ⟨h.ctx.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide))
    (u₁.other _ (by decide)), u₁.gpr, by rw [u₁.mem]; exact h.lm⟩

/-- The loop over the layers. -/
theorem loop_piece (hP : PF p) (tt : TT p) {f : Impl.SlhDsa.X86.Shake.Fns} {stkX : Nat}
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode p f) (xmssContract p stkX))
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f))
    (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ stkX) (hst : stkX + 28 ≤ stack) :
    Piece (Ent p stack) (SPub p) (LI p stack 0) (LI p stack p.d)
      (.loop (Impl.SlhDsa.X86.Shake.layerBody p f) .ne) := by
  obtain ⟨_, ta⟩ := tt.la
  obtain ⟨_, tc⟩ := tt.lc
  refine Piece.loop (fun k => LI p stack k) hP.d22.1 fun k hk => ?_
  exact Piece.seq (pieceSse [.esp, .ebx] (fun s₀ s he h => la_wp hP he hk h)
      (fun _ _ _ _ _ _ hq h h' => ctx_regs hq h.ctx h'.ctx) ta)
    (Piece.seq (xmss_piece hP hvX hspX hsuX hst hk)
      (pieceSse [.esp, .ebx] (fun s₀ s he h => lc_wp hP he hk h)
        (fun _ _ _ _ _ _ hq h h' => ctx_regs hq h.ctx h'.ctx) tc))

/-- Everything after the digest. -/
theorem signTail_piece (hP : PF p) (tt : TT p) {f : Impl.SlhDsa.X86.Shake.Fns} {stkF stkX : Nat}
    (hvF : Verified X86.target (Impl.SlhDsa.X86.Shake.forsCode p f) (forsContract p stkF))
    (hspF : NoSp (Impl.SlhDsa.X86.Shake.forsCode p f))
    (hsuF : stackUse (Impl.SlhDsa.X86.Shake.forsCode p f) ≤ stkF) (hstF : stkF + 28 ≤ stack)
    (hvX : Verified X86.target (Impl.SlhDsa.X86.Shake.xmssCode p f) (xmssContract p stkX))
    (hspX : NoSp (Impl.SlhDsa.X86.Shake.xmssCode p f))
    (hsuX : stackUse (Impl.SlhDsa.X86.Shake.xmssCode p f) ≤ stkX) (hstX : stkX + 28 ≤ stack) :
    Piece (Ent p stack) (SPub p) (HD p stack) (Fin p stack) (Impl.SlhDsa.X86.Shake.signTail p f) := by
  obtain ⟨_, ta⟩ := tt.a
  obtain ⟨_, tp⟩ := tt.pre
  obtain ⟨_, tf⟩ := tt.fin
  exact Piece.seq (pieceSse [.esp, .ebx] (fun s₀ s he h => blkA_wp hP he h)
      (fun _ _ _ _ _ _ hq h h' => ctx_regs hq h.1 h'.1) ta)
    (Piece.seq (fors_piece hP hvF hspF hsuF hstF)
      (Piece.seq (pieceSse [.esp, .ebx] (fun s₀ s he h => pre_wp he h)
          (fun _ _ _ _ _ _ hq h h' => ctx_regs hq h.ctx h'.ctx) tp)
        (Piece.seq (loop_piece hP tt hvX hspX hsuX hstX)
          (pieceSse [.esp, .ebx] (fun s₀ s _ h => fin_wp h)
            (fun _ _ _ _ _ _ hq h h' => ctx_regs hq h.ctx h'.ctx) tf))))

end

end VG.Proof.SlhDsa.X86.Sign
