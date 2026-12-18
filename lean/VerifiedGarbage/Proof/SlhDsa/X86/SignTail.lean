module

public import VerifiedGarbage.Proof.SlhDsa.X86.SignTCall
public import VerifiedGarbage.Proof.SlhDsa.X86.SignHash
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.SlhDsa.X86.XmssTBase
import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Contract

-- separate module: the indices and FORS, built apart from the hypertree's loop

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `sign`: the indices and FORS

Untrusted: everything here is checked by Lean. After the digest (`HD`): the
indices to frame 3's variables, layer 0's tree address in every lane, and
`forsSign`'s arguments (`blkA_wp`, `F0`); the call of `forsSign` on the
signature after `R` (`fors_piece`, `F1`), which leaves the FORS public key
at `oMsg`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sign

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Shake (parseIdx treeLanes var aSig)
open VG.Proof.MlKem.X86 (P0 E0 Piece)
open VG.Proof.SlhDsa (layerTree forsAdrs treeAdrs)

/-! ## The values -/

section
variable (p : Params) (s₀ : State)

abbrev SKc (c : Nat) : List Byte := chunk (SKb p s₀) p.n c
abbrev T0 : Nat := (splitDigest p (Dv p s₀)).2.1
abbrev L0 : Nat := (splitDigest p (Dv p s₀)).2.2
abbrev MD : List Byte := (splitDigest p (Dv p s₀)).1
abbrev sigF : List Byte :=
  forsSign p (MD p s₀) (SKc p s₀ 0) (SKc p s₀ 2) (forsAdrs (layerTree 0 (T0 p s₀)) (L0 p s₀))
abbrev PKF : List Byte :=
  forsPkFromSig p (sigF p s₀) (MD p s₀) (SKc p s₀ 2) (forsAdrs (layerTree 0 (T0 p s₀)) (L0 p s₀))

end

/-- After the digest. -/
abbrev HD (p : Params) (stack : Nat) (s₀ s : State) : Prop :=
  Ctx p stack s₀ s ∧ bytesAt s.mem (SIGA s₀) p.n = Rv p s₀ ∧
    bytesAt s.mem (at' (SA s₀) Layout.oDigest) p.m = Dv p s₀

/-- Before the call of `forsSign`. -/
structure F0 (p : Params) (stack : Nat) (s₀ s : State) : Prop where
  ctx : Ctx p stack s₀ s
  r : bytesAt s.mem (SIGA s₀) p.n = Rv p s₀
  dig : bytesAt s.mem (at' (SA s₀) Layout.oDigest) p.m = Dv p s₀
  vars : Vars s.mem (SA s₀) (T0 p s₀) (L0 p s₀)
  adA : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA k + p.n)) 16 = layerTree 0 (T0 p s₀)
  adB : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneB k + p.n)) 16 = layerTree 0 (T0 p s₀)
  eax : s.gpr .eax = arg s₀ 6 + BitVec.ofNat 32 p.n
  ecx : s.gpr .ecx = BitVec.ofNat 32 (L0 p s₀)

/-- After it. -/
structure F1 (p : Params) (stack : Nat) (s₀ s : State) : Prop where
  ctx : Ctx p stack s₀ s
  r : bytesAt s.mem (SIGA s₀) p.n = Rv p s₀
  vars : Vars s.mem (SA s₀) (T0 p s₀) (L0 p s₀)
  sf : bytesAt s.mem (SIGA s₀ + BitVec.ofNat 64 p.n) p.forsSigLen = sigF p s₀
  pk : bytesAt s.mem (at' (SA s₀) Layout.oMsg) p.n = PKF p s₀

/-! ## Frames in `scratch` -/

section
variable {p : Params} {stack : Nat} {s₀ : State} (he : Ent p stack s₀)
include he

/-- A frame within `scratch` keeps the signature. -/
theorem scr_keepSig {rs : List Region} {m m' : Mem} (hf : Frame rs m m') (hrs : ∀ r ∈ rs, Region.Sub r (SC s₀))
    {e k : Nat} (hk : e + k ≤ p.sigLen) :
    bytesAt m' (SIGA s₀ + BitVec.ofNat 64 e) k = bytesAt m (SIGA s₀ + BitVec.ofNat 64 e) k :=
  bytesAt_frame hf (fun r hr => (he.sig_sc.sub_left (sig_part hk)).sub_right (hrs r hr))
    (by have := he.nSig; omega_arith)

/-- A frame in the stack the calls use keeps `scratch` and the signature. -/
theorem stk_keepScr {m m' : Mem} {a : Nat}
    (hf : Frame [below (E1 s₀) a] m m') (ha : a ≤ 12) {o k : Nat} (hk : o + k ≤ scrLen) :
    bytesAt m' (at' (SA s₀) o) k = bytesAt m (at' (SA s₀) o) k := by
  refine bytesAt_frame hf (fun r hr => ?_) (by have : scrLen = 65536 := rfl; omega_arith)
  simp only [List.mem_singleton] at hr; subst hr
  exact ((he.stk_sc.sub_left (fun x hx => stk12 he x (below_sub (sp := E1 s₀) ha (by have := e40 he; omega_arith) x hx))).sub_right
    (Ent.scr_sub hk)).symm

theorem stk_keepTab {m m' : Mem} {a : Nat}
    (hf : Frame [below (E1 s₀) a] m m') (ha : a ≤ 12) {pk : List Byte} (h : (famOf p).Tab pk m (SA s₀)) :
    (famOf p).Tab pk m' (SA s₀) :=
  (famOf p).tab_frame h hf fun q _ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ((he.stk_sc.sub_left (fun x hx => stk12 he x (below_sub (sp := E1 s₀) ha (by have := e40 he; omega_arith) x hx))).sub_right
      (Ent.scr_sub (o := q) (l := 1) (by have : scrLen = 65536 := rfl; omega_arith))).symm

theorem stk_keepSig {m m' : Mem} {a : Nat}
    (hf : Frame [below (E1 s₀) a] m m') (ha : a ≤ 12) {e k : Nat} (hk : e + k ≤ p.sigLen) :
    bytesAt m' (SIGA s₀ + BitVec.ofNat 64 e) k = bytesAt m (SIGA s₀ + BitVec.ofNat 64 e) k := by
  refine bytesAt_frame hf (fun r hr => ?_) (by have := he.nSig; omega_arith)
  simp only [List.mem_singleton] at hr; subst hr
  exact ((he.stk_sig.sub_left (fun x hx => stk12 he x (below_sub (sp := E1 s₀) ha (by have := e40 he; omega_arith) x hx))).sub_right
    (sig_part hk)).symm

end

/-- The lanes' addresses lie above `o + k`. -/
theorem adrs_above {n : Nat} (hn : n ≤ 32) (S : Addr) {o k : Nat} (h : o + k ≤ 3296) :
    ∀ r ∈ ADRS n S, Region.Disjoint ⟨at' S o, k⟩ r := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  simp only [adrsO, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨j, hj, rfl | rfl⟩ := hq
  · exact Offset.disjoint _ (.inl (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_arith))
      (by omega_arith) (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_arith)
  · exact Offset.disjoint _ (.inl (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega_arith))
      (by omega_arith) (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega_arith)

/-- And below `o`. -/
theorem adrs_below {n : Nat} (hn : n ≤ 32) (S : Addr) {o k : Nat} (h : 10496 ≤ o) (h' : o + k ≤ 65536) :
    ∀ r ∈ ADRS n S, Region.Disjoint ⟨at' S o, k⟩ r := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  simp only [adrsO, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨j, hj, rfl | rfl⟩ := hq
  · exact Offset.disjoint _ (.inr (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_arith))
      (by omega_arith) (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_arith)
  · exact Offset.disjoint _ (.inr (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega_arith))
      (by omega_arith) (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega_arith)

theorem adrs_sub {n : Nat} (hn : n ≤ 32) (S : Addr) : ∀ r ∈ ADRS n S, Region.Sub r ⟨S, scrLen⟩ := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  simp only [adrsO, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨j, hj, rfl | rfl⟩ := hq
  · exact Offset.sub_base _ (by simp only [Layout.laneA, Layout.oA, Layout.strideA, scrLen, scratchWords]; omega_arith)
  · exact Offset.sub_base _ (by simp only [Layout.laneB, Layout.oB, Layout.strideB, scrLen, scratchWords]; omega_arith)

/-! ## The indices and the lanes -/

/-- The first block of `signTail`. -/
abbrev blkA (p : Params) : List Instr :=
  parseIdx p ++ ([.mov .esi (.imm 0)] ++ (treeLanes p .esi ++
    [.mov .eax (.mem aSig), .alu .add .eax (.imm (BitVec.ofNat 32 p.n)), .mov .ecx (.mem (var 2))]))

set_option linter.unusedSimpArgs false in
theorem blkA_wp {p : Params} (hP : PF p) {stack : Nat} {s₀ s : State} (he : Ent p stack s₀)
    (h : HD p stack s₀ s) : WP isa (.block (blkA p)) s (F0 p stack s₀) := by
  obtain ⟨hc, hr, hd⟩ := h
  have hn := hP.n32
  have hs : scrLen = 65536 := rfl
  have hV : Layout.oVar 3 0 = 2784 := rfl
  have hDg : Layout.oDigest = 30304 := rfl
  have hm := hP.m64
  refine parse_ok hP he hc.ebx ⟨_, sc_wr he hc, rfl⟩ fun s₁ g₁ r₁ w₁ f₁ v₁ => ?_
  rw [tc_eq hP hd, lc_eq hP hd] at v₁
  have fV : ∀ r ∈ [VARS (SA s₀)], Region.Sub r (SC s₀) := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact Ent.scr_sub (by decide)
  have hc₁ : Ctx p stack s₀ s₁ := hc.keep he hn r₁ w₁ (g₁ _ (by decide) (by decide) (by decide))
    (g₁ _ (by decide) (by decide) (by decide)) f₁ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact free_off hn (freeO_low (by decide))
  have hr₁ : bytesAt s₁.mem (SIGA s₀) p.n = Rv p s₀ := by
    have := scr_keepSig he f₁ fV (e := 0) (k := p.n) (by have := hP.sigN; omega_arith)
    rw [BitVec.add_zero] at this; rw [this, hr]
  refine wp_movi fun s₂ u₂ => ?_
  have hc₂ : Ctx p stack s₀ s₂ := hc₁.regs u₂.rd u₂.wr u₂.mem (u₂.other _ (by decide)) (u₂.other _ (by decide))
  refine lanes_ok hP he hc₂.ebx (sc_wr he hc₂) (by rw [u₂.mem]; exact v₁) (lr := .esi) (by decide)
    fun s₃ g₃ r₃ w₃ f₃ l₃ => ?_
  rw [u₂.gpr] at l₃
  have hc₃ : Ctx p stack s₀ s₃ := hc₂.keep he hn r₃ w₃ (g₃ _ (by decide)) (g₃ _ (by decide)) f₃
    (fun r hr => adrs_free hP r hr)
  have v₃ : Vars s₃.mem (SA s₀) (T0 p s₀) (L0 p s₀) :=
    (show Vars s₂.mem (SA s₀) (T0 p s₀) (L0 p s₀) by rw [u₂.mem]; exact v₁).keep f₃
      (adrs_above hn (SA s₀) (by decide))
  have hr₃ : bytesAt s₃.mem (SIGA s₀) p.n = Rv p s₀ := by
    have := scr_keepSig he f₃ (adrs_sub hn (SA s₀)) (e := 0) (k := p.n) (by have := hP.sigN; omega_arith)
    rw [BitVec.add_zero] at this; rw [this, u₂.mem, hr₁]
  have hd₃ : bytesAt s₃.mem (at' (SA s₀) Layout.oDigest) p.m = Dv p s₀ := by
    rw [bytesAt_frame f₃ (adrs_below hn (SA s₀) (by decide) (by omega_arith)) (by omega_arith), u₂.mem,
      bytesAt_frame f₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint _ (.inr (by decide)) (by omega_arith) (by decide)) (by omega_arith), hd]
  simp only [List.cons_append, List.nil_append]
  refine wp_ldm rfl (hc₃.argIn he (i := 6) (by decide)) fun s₄ u₄ => wp_addi fun s₅ u₅ => ?_
  have hb₅ : s₅.gpr .ebx = arg s₀ 7 := by rw [u₅.other _ (by decide), u₄.other _ (by decide), hc₃.ebx]
  have ea : addr (arg s₀ 7) (Layout.oVar 3 2) = at' (SA s₀) (Layout.oVar 3 2) := scr_ea he (by decide)
  refine wp_ldm hb₅ (by
      rw [ea, u₅.rd, u₅.wr, u₄.rd, u₄.wr]
      exact ⟨SC s₀, List.mem_append_right _ (sc_wr he hc₃), Offset.contains_base _ (by decide) (by decide)⟩)
    fun s₆ u₆ => WP.block_nil ?_
  have m₆ : s₆.mem = s₃.mem := by rw [u₆.mem, u₅.mem, u₄.mem]
  refine ⟨hc₃.regs (by rw [u₆.rd, u₅.rd, u₄.rd]) (by rw [u₆.wr, u₅.wr, u₄.wr]) m₆
    (by rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide)])
    (by rw [u₆.other _ (by decide), hb₅, hc₃.ebx]), by rw [m₆]; exact hr₃, by rw [m₆]; exact hd₃, by rw [m₆]; exact v₃,
    fun k hk => by rw [m₆]; exact (l₃ k hk).1, fun k hk => by rw [m₆]; exact (l₃ k hk).2, ?_, ?_⟩
  · rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr, hc₃.argV (by decide)]
  · rw [u₆.gpr, ea, u₅.mem, u₄.mem]; exact v₃.v2


/-! ## The call of `forsSign` -/

section
variable {p : Params} {stack : Nat} {s₀ : State}

/-- What the callees need in `scratch`, in the callee's entry state. -/
theorem env_cT (hP : PF p) (he : Ent p stack s₀) {s : State} (hc : Ctx p stack s₀ s) {d l : Nat} {a16 : List Byte}
    (hA : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneA k + p.n)) 16 = a16)
    (hB : ∀ k < 4, bytesAt s.mem (at' (SA s₀) (Layout.laneB k + p.n)) 16 = a16) :
    Env p (cT s₀ d l s).mem (SA s₀) (SKc p s₀ 2) a16 := by
  have hn := hP.n32
  have f := cT_mem (d := d) (l := l) he hc
  refine ⟨stk_keepTab he f (by decide) hc.tab, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_⟩
  · rw [stk_keepScr he f (by decide) (Ctx.laneA_le hk hn)]; exact hc.seedA k hk
  · rw [stk_keepScr he f (by decide) (Ctx.laneB_le hk hn)]; exact hc.seedB k hk
  · rw [stk_keepScr he f (by decide) (by simp only [Layout.laneA, Layout.oA, Layout.strideA, scrLen, scratchWords]; omega_arith)]
    exact hA k hk
  · rw [stk_keepScr he f (by decide) (by simp only [Layout.laneB, Layout.oB, Layout.strideB, scrLen, scratchWords]; omega_arith)]
    exact hB k hk

theorem sk_cT (hP : PF p) (he : Ent p stack s₀) {s : State} (hc : Ctx p stack s₀ s) {d l : Nat} :
    SkAt p (cT s₀ d l s).mem (SA s₀) (SKc p s₀ 0) := by
  have hn := hP.n32
  show bytesAt _ (at' _ Layout.oSkSeed) p.n = _
  rw [show Layout.oSkSeed = Layout.oKeys + 32 * 0 from rfl,
    stk_keepScr he (cT_mem he hc) (by decide) (by simp only [Layout.oKeys, scrLen, scratchWords]; omega_arith)]
  exact hc.keys 0 (by decide)

end


section
variable {p : Params} {stack : Nat}

theorem L0_lt (hP : PF p) (s₀ : State) : L0 p s₀ < 2 ^ p.hp := by
  simp only [L0, splitDigest, hP.par.hd]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem L0_lt32 (hP : PF p) (s₀ : State) : L0 p s₀ < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (L0_lt hP s₀) (Nat.pow_le_pow_right (by decide) (by have := hP.hp9; omega_arith))

/-- `md`, in the callee's entry state. -/
theorem md_cT (hP : PF p) {s₀ : State} (he : Ent p stack s₀) {s : State} (hc : Ctx p stack s₀ s) {d l : Nat}
    (hd : bytesAt s.mem (at' (SA s₀) Layout.oDigest) p.m = Dv p s₀) :
    mdAt p (cT s₀ d l s).mem (SA s₀) = MD p s₀ := by
  have hm := hP.mdl
  have hm' := hP.m64
  have hO : Layout.oDigest + p.mdLen ≤ scrLen := by
    have : Layout.oDigest = 30304 := rfl; have : scrLen = 65536 := rfl; omega_arith
  show bytesAt _ _ p.mdLen = _
  rw [stk_keepScr he (cT_mem he hc) (by decide) hO, ← bytesAt_take8 _ _ (show p.mdLen ≤ p.m by omega_arith), hd]
  rfl

/-- The call of `forsSign`. -/
theorem fors_piece (hP : PF p) {f : Impl.SlhDsa.X86.Shake.Fns} {stkF : Nat}
    (hvF : Verified X86.target (Impl.SlhDsa.X86.Shake.forsCode p f) (forsContract p stkF))
    (hspF : NoSp (Impl.SlhDsa.X86.Shake.forsCode p f))
    (hsuF : stackUse (Impl.SlhDsa.X86.Shake.forsCode p f) ≤ stkF) (hst : stkF + 28 ≤ stack) :
    Piece (Ent p stack) (SPub p) (F0 p stack) (F1 p stack)
      (Impl.MlKem.X86.callWith [.ecx, .eax] f.forsName (Impl.SlhDsa.X86.Shake.forsCode p f)) := by
  have hn := hP.n32
  have hdl : p.n + p.forsSigLen ≤ p.sigLen := by have := hP.sl; omega_arith
  refine tcall_piece hvF.1 hvF.2.1 hspF hsuF hst hdl hP.fsl0 (fun _ _ _ h => ⟨h.ctx, h.eax⟩)
    (fun s₀ s he h hR => ⟨hR, _, _, by rw [cT_scrA h.ctx]; exact env_cT hP he h.ctx h.adA h.adB⟩)
    (fun _ _ a b c => ⟨a, b, c⟩) fun s₀ s s' he h e₁ e₂ e₃ ⟨s₂, F2, post⟩ => ?_
  have hc := h.ctx
  obtain ⟨-, hsig, hmsg, hfr⟩ := post (SKc p s₀ 2) (layerTree 0 (T0 p s₀)) (SKc p s₀ 0)
    (by rw [cT_scrA hc]; exact env_cT hP he hc h.adA h.adB) (by rw [cT_scrA hc]; exact sk_cT hP he hc)
  have FL := cT_frame he hc h.eax (by have := hP.fsl0; omega_arith) hfr F2
  have F2' : Frame [below (E1 s₀) 8] s₂.mem s'.mem := by rw [hc.esp] at F2; exact F2
  have ekp : (arg (cT s₀ p.n p.forsSigLen s) 1).toNat = L0 p s₀ := by
    rw [cT_arg1 he hc, h.ecx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (L0_lt32 hP s₀)]
  rw [cT_scrA hc, md_cT hP he hc h.dig, ekp] at hsig hmsg
  rw [cT_arg0 he hc, h.eax, sig32 he (by have := hP.fsl0; omega_arith)] at hsig
  refine ⟨hc.keep he hn e₁ e₂ (e₃ _ (by decide)) (e₃ _ (by decide)) FL (flt_free he hP hdl hst), ?_, ?_, ?_, ?_⟩
  · have := bytesAt_frame FL (flt_sig he hP hdl hst (e := 0) (k := p.n) (.inl (by omega_arith))
      (by omega_arith)) (by omega_arith)
    rw [BitVec.add_zero] at this; rw [this, h.r]
  · exact h.vars.keep FL (flt_scr he hP hdl hst (fun q hq => changesO_vars hP q hq) (by decide))
  · rw [stk_keepSig he F2' (by decide) hdl, hsig]
  · have hO : Layout.oMsg + p.n ≤ scrLen := by
      have : Layout.oMsg = 30496 := rfl; have : scrLen = 65536 := rfl; omega_arith
    rw [stk_keepScr he F2' (by decide) hO, hmsg]

end

end VG.Proof.SlhDsa.X86.Sign
