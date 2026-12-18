module

-- separate module: the calls and the hypertree's layers, rebuilt only when xmssTree's or forsSign's contracts change

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.SignTop
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.ForsCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on RISC-V, `sign`: the calls and the hypertree's layers

What signing needs of its parameter set and functions (`SgOk`); the calls
of `forsSign` and `xmssTree` from a state of `Ctx` (`forsCall_ok`,
`xmssCall_ok`), which keep it, as what the internal functions change is
free (`changes_free`); the lanes' addresses of a layer (`lblock_ok`); one
layer (`layer_ok`), the layers (`loop_ok`) and the epilogue (`epi_ok`), as
on AArch64 (`Proof/SlhDsa/AArch64/SignCalls.lean`, `SignLoop.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Sign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks VG.Proof.SlhDsa.RISCV64.Top
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (topSaved)
open VG.Proof.SlhDsa (layerTree treeAdrs forsAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.X86_64.SignTop (hsFold hsSig hsFold_succ hsFold_leaf)

/-- What signing needs of its parameter set and functions: the facts of
the parameter set, `thash` with four lanes and one verified with the stack
they take, and `prepCall`. -/
structure SgOk (p : Params) (f : Shake.Fns) : Prop where
  vp : VPar p
  sz : Sz p
  hp2 : 2 ≤ p.hp
  asn : ForsSign.AsN p
  t4 : Verified RISCV64.target f.t4 (thash4Contract (famOf p) 4 p.n)
  t4d : sdepth f.t4 ≤ t4Stack
  t1 : Verified RISCV64.target f.t1 (thash4Contract (famOf p) 1 p.n)
  t1d : sdepth f.t1 ≤ t4Stack
  prep : PrepOk p f
  pct : PrepCT f

section
variable {p : Params} {f : Shake.Fns}

theorem SgOk.xmssV (h : SgOk p f) : ∀ s, (xmssContract p).pre s → ∃ t s',
    Exec isa (Shake.xmssCode p f) s t s' ∧ abiPreserved s s' ∧ (xmssContract p).post s s' :=
  XmssTree.xmss_correct h.sz h.t4 h.t4d f.t4name f.wotsName f.levelsName h.hp2 h.vp.hp9

theorem SgOk.xmssCT (h : SgOk p f) :
    ConstantTime isa (xmssContract p).pre (xmssContract p).pub (Shake.xmssCode p f) :=
  XmssTree.xmss_ct h.sz h.t4 h.t4d f.t4name f.wotsName f.levelsName h.hp2 h.vp.hp9

theorem SgOk.xmssD (h : SgOk p f) : sdepth (Shake.xmssCode p f) ≤ t4Stack := by
  show sdepth (Xmss.xmssTree _ _ _ _ _ _) ≤ _
  rw [XmssTree.xmss_sdepth]; exact h.t4d

theorem SgOk.forsV (h : SgOk p f) : ∀ s, (forsContract p).pre s → ∃ t s',
    Exec isa (Shake.forsCode p f) s t s' ∧ abiPreserved s s' ∧ (forsContract p).post s s' :=
  ForsSign.fors_correct h.sz h.asn.as h.t4 h.t4d h.t1 h.t1d f.t4name f.t1name f.levelsName

theorem SgOk.forsCT (h : SgOk p f) :
    ConstantTime isa (forsContract p).pre (forsContract p).pub (Shake.forsCode p f) :=
  ForsSign.fors_ct h.sz h.asn h.t4 h.t4d h.t1 h.t1d f.t4name f.t1name f.levelsName

theorem SgOk.forsD (h : SgOk p f) : sdepth (Shake.forsCode p f) ≤ t4Stack := by
  show sdepth (Fors.forsSign _ _ _ _ _ _ _ _) ≤ _
  rw [ForsSign.fors_sdepth]; exact Nat.max_le.mpr ⟨h.t4d, h.t1d⟩

end

/-! ## The calls -/

section
variable {p : Params} {W : Nat}

theorem scr_in (σ : State) {o l : Nat} (h₁ : o + l ≤ 65536) (h₂ : o + l ≤ Layout.oTop ∨ Layout.oTop + 256 ≤ o)
    (hfit : (σ.gpr .a7).toNat + 65536 ≤ 2 ^ 64) :
    Region.Sub ⟨at' (σ.gpr .a7) o, l⟩ ⟨σ.gpr .a7, 65536⟩ ∧ Region.Disjoint (PROT σ) ⟨at' (σ.gpr .a7) o, l⟩ :=
  ⟨Offset.sub_base _ h₁, Offset.disjoint _ (by simp only [Layout.oTop] at h₂ ⊢; omega_using [h₂])
    (by simp only [Layout.oTop]; omega_using [hfit]) (by omega_using [h₁, hfit])⟩

theorem changes_in (hz : Sz p) {σ : State} (hK : SG p W σ) : ∀ r ∈ changes p (σ.gpr .a7),
    Region.Sub r ⟨σ.gpr .a7, 65536⟩ ∧ Region.Disjoint (PROT σ) r := by
  have hn := hz.n32
  have hfit := hK.f_scr
  have e1 : Layout.oW = 2048 := rfl
  have e2 : workUsed = 1392 := rfl
  have e3 : Layout.oVars = 0 := rfl
  have e4 : Layout.frameLen = 128 := rfl
  have e5 : ∀ k, Layout.laneA k = 1024 + 128 * k := fun _ => rfl
  have e6 : ∀ k, Layout.laneB k = 3488 + 2208 * k := fun _ => rfl
  have e7 : Layout.strideA = 128 := rfl
  have e8 : Layout.strideB = 2208 := rfl
  have e9 : Layout.oDigits = 832 := rfl
  have e10 : Layout.oN = 12320 := rfl
  have e11 : Layout.nodeSlots = 520 := rfl
  have e12 : Layout.oRoots = 28960 := rfl
  have e13 : Layout.oMsg = 960 := rfl
  have e14 : Layout.oFidx = 1536 := rfl
  have eT : Layout.oTop = 512 := rfl
  intro r hr
  simp only [changes, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((h | h) | ⟨k, hk, h | h⟩) | (h | h | h | h | h) <;> subst h <;>
    exact scr_in σ (by simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14] at *; omega)
      (by simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, eT] at *; omega) hfit

theorem changes_free (hz : Sz p) {σ : State} (hK : SG p W σ) : ∀ r ∈ changes p (σ.gpr .a7), Free p W σ r :=
  fun r hr => ⟨(changes_in hz hK r hr).2, .inl (changes_in hz hK r hr).1⟩

/-- A part of `sig` is free. -/
theorem free_sig {σ : State} (hK : SG p W σ) {off l : Nat} (hl : off + l ≤ p.sigLen) :
    Free p W σ ⟨σ.gpr .a6 + BitVec.ofNat 64 off, l⟩ :=
  ⟨(hK.sig_scr.sub_left (Offset.sub_base _ hl)).symm.sub_left (Offset.sub_base _ (show Layout.oTop + 256 ≤ 65536 by decide)),
    .inr (.inl (Offset.sub_base _ hl))⟩

/-- The stack below `σ`'s stack pointer, as the calls take it, is free. -/
theorem free_stk {σ : State} (hK : SG p W σ) {d : Nat} (hd : d ≤ W) : Free p W σ (below σ.sp d) := by
  have hs : Region.Sub (below σ.sp d) (below σ.sp W) :=
    VG.RISCV64.below_sub hd (by have h1 := σ.sp.isLt; have h2 := hK.sp; omega_using [h1, h2])
  exact ⟨(hK.stk_scr.sub_left hs).symm.sub_left (Offset.sub_base _ (show Layout.oTop + 256 ≤ 65536 by decide)),
    .inr (.inr hs)⟩

/-- The regions of a call writing a part of `sig`, and the callee's
precondition on them. -/
theorem call_regions (hW : t4Stack ≤ W) {σ u : State} (hK : SG p W σ) (hc : Ctx p W σ u) {off l : Nat}
    (hoff : off + l ≤ p.sigLen) (hl0 : 0 < l) :
    Regions (u.callEntry.withRegions [] [⟨σ.gpr .a7, scratchLen⟩, ⟨σ.gpr .a6 + BitVec.ofNat 64 off, l⟩])
      (σ.gpr .a7) [] ⟨σ.gpr .a6 + BitVec.ofNat 64 off, l⟩ ∧
    Covers ([] ++ [⟨σ.gpr .a7, scratchLen⟩, ⟨σ.gpr .a6 + BitVec.ofNat 64 off, l⟩]) (u.rd ++ u.wr) ∧
    Covers [⟨σ.gpr .a7, scratchLen⟩, ⟨σ.gpr .a6 + BitVec.ofNat 64 off, l⟩] u.wr := by
  have hf := hK.f_sig
  have hsub : Region.Sub ⟨σ.gpr .a6 + BitVec.ofNat 64 off, l⟩ ⟨σ.gpr .a6, p.sigLen⟩ := Offset.sub_base _ hoff
  have hst : Region.Sub (below σ.sp t4Stack) (below σ.sp W) :=
    VG.RISCV64.below_sub hW (by have h1 := σ.sp.isLt; have h2 := hK.sp; omega_using [h1, h2])
  have esp : (u.callEntry.withRegions [] [⟨σ.gpr .a7, scratchLen⟩, ⟨σ.gpr .a6 + BitVec.ofNat 64 off, l⟩]).sp = σ.sp := by
    rw [State.withRegions_sp, State.callEntry_sp, hc.sp]
  have hw : Covers [⟨σ.gpr .a7, scratchLen⟩, ⟨σ.gpr .a6 + BitVec.ofNat 64 off, l⟩] u.wr := by
    rw [hc.wr, hK.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), 0, by simp, show 0 + 65536 ≤ 65536 by decide⟩
    · exact ⟨_, List.mem_cons_self .., off, rfl, hoff⟩
  refine ⟨⟨rfl, rfl, hK.f_scr, hK.al_scr, by rw [esp]; exact hK.sp_al, ?_,
    (hK.sig_scr.sub_left hsub).sub_right (Region.sub_prefix (show Layout.oSigTmp ≤ 65536 by decide)),
    fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil, by rw [esp]; have := hK.sp; omega_using [this, hW],
    by rw [esp]; exact hK.stk_scr.sub_left hst, by rw [esp]; exact (hK.stk_sig.sub_left hst).sub_right hsub,
    fun _ h => absurd h List.not_mem_nil⟩, by rw [List.nil_append]; exact Covers.right hw, hw⟩
  show (σ.gpr .a6 + BitVec.ofNat 64 off).toNat + l ≤ 2 ^ 64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega_using [hf, hoff, hl0]),
    Nat.mod_eq_of_lt (by omega_using [hf, hoff, hl0])]
  omega_using [hf, hoff]

theorem Ctx.skAt {σ t : State} (hc : Ctx p W σ t) :
    SkAt p t.mem (σ.gpr .a7) (bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * 0)) p.n) := hc.keys 0 (by decide)

/-- After a call: `Ctx`, from the callee's frame. -/
theorem ctx_call (hz : Sz p) (hW : t4Stack ≤ W) {σ u s' : State} (hK : SG p W σ) (hc : Ctx p W σ u) {off l : Nat}
    (hoff : off + l ≤ p.sigLen) (hrd : s'.rd = u.rd) (hwr : s'.wr = u.wr) (hsp : s'.sp = u.sp)
    (hpres : ∀ r ∈ preserved, s'.gpr r = u.gpr r)
    (hF : Frame (changes p (σ.gpr .a7) ++ [⟨σ.gpr .a6 + BitVec.ofNat 64 off, l⟩, below σ.sp t4Stack]) u.mem s'.mem) :
    Ctx p W σ s' :=
  hc.of_frame hz.n32 hrd hwr hsp (fun r hr => hpres r (by revert hr; revert r; decide)) hF fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact changes_free hz hK r hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact free_sig hK hoff
      · exact free_stk hK hW

theorem xmssCall_ok {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W) {σ u : State} (hK : SG p W σ)
    (hc : Ctx p W σ u) (h0 : u.gpr .a0 = σ.gpr .a7) (h1 : (u.gpr .a1).toNat < 2 ^ 32)
    {off : Nat} (h2 : u.gpr .a2 = σ.gpr .a6 + BitVec.ofNat 64 off) (hoff : off + p.xmssSigLen ≤ p.sigLen)
    {pkSeed a16 : List Byte} (henv : Env p u.mem (σ.gpr .a7) pkSeed a16) {Q : State → Prop}
    (k : ∀ s', Ctx p W σ s' → (∀ r ∈ preserved, s'.gpr r = u.gpr r) → Env p s'.mem (σ.gpr .a7) pkSeed a16 →
      bytesAt s'.mem (at' (σ.gpr .a7) Layout.oMsg) p.n =
        xmssNode p (bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * 0)) p.n) 0 p.hp pkSeed (treeAdrs a16) →
      ((u.gpr .a1).toNat < 2 ^ p.hp → bytesAt s'.mem (σ.gpr .a6 + BitVec.ofNat 64 off) p.xmssSigLen =
        xmssSign p (bytesAt u.mem (at' (σ.gpr .a7) Layout.oMsg) p.n)
          (bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * 0)) p.n) (u.gpr .a1).toNat pkSeed (treeAdrs a16)) →
      Frame (changes p (σ.gpr .a7) ++ [⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.xmssSigLen⟩, below σ.sp t4Stack])
        u.mem s'.mem → Q s') :
    WP isa (.call f.xmssName (Shake.xmssCode p f)) u Q := by
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [] [⟨σ.gpr .a7, scratchLen⟩,
      ⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.xmssSigLen⟩]).gpr r = u.gpr r := fun r hr => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ hr]
  obtain ⟨hR, hcv, hcw⟩ := call_regions hW hK hc hoff h.vp.xpos
  refine WP.callAny (k := xmssContract p) h.xmssV
    ⟨by rw [g .a0 (by decide), g .a2 (by decide), h0, h2]; exact hR,
      ⟨pkSeed, a16, by simp only [State.withRegions_mem, State.callEntry_mem]; rw [g .a0 (by decide), h0]; exact henv⟩,
      by rw [g .a1 (by decide)]; exact h1⟩ hcv hcw ?_
    (by have := h.xmssD; unfold t4Stack at this; omega_using [this])
  intro s' hrd hwr' hsp _ hpres hpost
  simp only [xmssContract] at hpost
  rw [g .a0 (by decide), g .a1 (by decide), g .a2 (by decide), h0, h2] at hpost
  simp only [State.withRegions_mem, State.callEntry_mem, State.withRegions_sp, State.callEntry_sp, hc.sp] at hpost
  obtain ⟨he, hroot, hsig, hF⟩ := hpost _ _ _ henv hc.skAt
  exact k s' (ctx_call h.sz hW hK hc hoff hrd hwr' hsp hpres hF) hpres he hroot hsig hF

theorem forsCall_ok {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W) {σ u : State} (hK : SG p W σ)
    (hc : Ctx p W σ u) (h0 : u.gpr .a0 = σ.gpr .a7) (h2 : (u.gpr .a2).toNat < 2 ^ 32)
    {off : Nat} (h1 : u.gpr .a1 = σ.gpr .a6 + BitVec.ofNat 64 off) (hoff : off + p.forsSigLen ≤ p.sigLen)
    {pkSeed a16 : List Byte} (henv : Env p u.mem (σ.gpr .a7) pkSeed a16) {Q : State → Prop}
    (k : ∀ s', Ctx p W σ s' → (∀ r ∈ preserved, s'.gpr r = u.gpr r) → Env p s'.mem (σ.gpr .a7) pkSeed a16 →
      bytesAt s'.mem (σ.gpr .a6 + BitVec.ofNat 64 off) p.forsSigLen =
        forsSign p (mdAt p u.mem (σ.gpr .a7)) (bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * 0)) p.n) pkSeed
          (forsAdrs a16 (u.gpr .a2).toNat) →
      bytesAt s'.mem (at' (σ.gpr .a7) Layout.oMsg) p.n =
        forsPkFromSig p (forsSign p (mdAt p u.mem (σ.gpr .a7)) (bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 (p.n * 0)) p.n)
          pkSeed (forsAdrs a16 (u.gpr .a2).toNat)) (mdAt p u.mem (σ.gpr .a7)) pkSeed (forsAdrs a16 (u.gpr .a2).toNat) →
      Frame (changes p (σ.gpr .a7) ++ [⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.forsSigLen⟩, below σ.sp t4Stack])
        u.mem s'.mem → Q s') :
    WP isa (.call f.forsName (Shake.forsCode p f)) u Q := by
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [] [⟨σ.gpr .a7, scratchLen⟩,
      ⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.forsSigLen⟩]).gpr r = u.gpr r := fun r hr => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ hr]
  obtain ⟨hR, hcv, hcw⟩ := call_regions hW hK hc hoff h.vp.fpos
  refine WP.callAny (k := forsContract p) h.forsV
    ⟨by rw [g .a0 (by decide), g .a1 (by decide), h0, h1]; exact hR,
      ⟨pkSeed, a16, by simp only [State.withRegions_mem, State.callEntry_mem]; rw [g .a0 (by decide), h0]; exact henv⟩,
      by rw [g .a2 (by decide)]; exact h2⟩ hcv hcw ?_
    (by have := h.forsD; unfold t4Stack at this; omega_using [this])
  intro s' hrd hwr' hsp _ hpres hpost
  simp only [forsContract] at hpost
  rw [g .a0 (by decide), g .a1 (by decide), g .a2 (by decide), h0, h1] at hpost
  simp only [State.withRegions_mem, State.callEntry_mem, State.withRegions_sp, State.callEntry_sp, hc.sp] at hpost
  obtain ⟨he, hsig, hpk, hF⟩ := hpost _ _ _ henv hc.skAt
  exact k s' (ctx_call h.sz hW hK hc hoff hrd hwr' hsp hpres hF) hpres he hsig hpk hF

/-- `xmssTree`'s precondition and regions at the call, for the runs in two states. -/
theorem xmss_pre {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W) {σ u : State} (hK : SG p W σ)
    (hc : Ctx p W σ u) (h0 : u.gpr .a0 = σ.gpr .a7) (h1 : (u.gpr .a1).toNat < 2 ^ 32)
    {off : Nat} (h2 : u.gpr .a2 = σ.gpr .a6 + BitVec.ofNat 64 off) (hoff : off + p.xmssSigLen ≤ p.sigLen)
    {pkSeed a16 : List Byte} (henv : Env p u.mem (σ.gpr .a7) pkSeed a16) :
    (xmssContract p).pre (u.callEntry.withRegions [] [⟨σ.gpr .a7, scratchLen⟩,
      ⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.xmssSigLen⟩]) ∧
    Covers ([] ++ [⟨σ.gpr .a7, scratchLen⟩, ⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.xmssSigLen⟩]) (u.rd ++ u.wr) ∧
    Covers [⟨σ.gpr .a7, scratchLen⟩, ⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.xmssSigLen⟩] u.wr := by
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [] [⟨σ.gpr .a7, scratchLen⟩,
      ⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.xmssSigLen⟩]).gpr r = u.gpr r := fun r hr => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ hr]
  obtain ⟨hR, hcv, hcw⟩ := call_regions hW hK hc hoff h.vp.xpos
  exact ⟨⟨by rw [g .a0 (by decide), g .a2 (by decide), h0, h2]; exact hR,
      ⟨pkSeed, a16, by simp only [State.withRegions_mem, State.callEntry_mem]; rw [g .a0 (by decide), h0]; exact henv⟩,
      by rw [g .a1 (by decide)]; exact h1⟩, hcv, hcw⟩

theorem fors_pre {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W) {σ u : State} (hK : SG p W σ)
    (hc : Ctx p W σ u) (h0 : u.gpr .a0 = σ.gpr .a7) (h2 : (u.gpr .a2).toNat < 2 ^ 32)
    {off : Nat} (h1 : u.gpr .a1 = σ.gpr .a6 + BitVec.ofNat 64 off) (hoff : off + p.forsSigLen ≤ p.sigLen)
    {pkSeed a16 : List Byte} (henv : Env p u.mem (σ.gpr .a7) pkSeed a16) :
    (forsContract p).pre (u.callEntry.withRegions [] [⟨σ.gpr .a7, scratchLen⟩,
      ⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.forsSigLen⟩]) ∧
    Covers ([] ++ [⟨σ.gpr .a7, scratchLen⟩, ⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.forsSigLen⟩]) (u.rd ++ u.wr) ∧
    Covers [⟨σ.gpr .a7, scratchLen⟩, ⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.forsSigLen⟩] u.wr := by
  have g : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [] [⟨σ.gpr .a7, scratchLen⟩,
      ⟨σ.gpr .a6 + BitVec.ofNat 64 off, p.forsSigLen⟩]).gpr r = u.gpr r := fun r hr => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ hr]
  obtain ⟨hR, hcv, hcw⟩ := call_regions hW hK hc hoff h.vp.fpos
  exact ⟨⟨by rw [g .a0 (by decide), g .a1 (by decide), h0, h1]; exact hR,
      ⟨pkSeed, a16, by simp only [State.withRegions_mem, State.callEntry_mem]; rw [g .a0 (by decide), h0]; exact henv⟩,
      by rw [g .a2 (by decide)]; exact h2⟩, hcv, hcw⟩

/-! ## The lanes' addresses -/

theorem adrs_in (hn : p.n ≤ 32) {σ : State} (hK : SG p W σ) : ∀ r ∈ adrsRegions p.n (σ.gpr .a7),
    Region.Sub r ⟨σ.gpr .a7, 65536⟩ ∧ Region.Disjoint (PROT σ) r := by
  intro r hr
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
  obtain ⟨k, hk, b, hb, rfl⟩ := hr
  have := laneAdrs_lt (n := p.n) hn hk hb
  exact scr_in σ (by omega) (.inr (by simp only [Layout.oTop]; omega)) hK.f_scr

theorem adrs_free (hn : p.n ≤ 32) {σ : State} (hK : SG p W σ) :
    ∀ r ∈ adrsRegions p.n (σ.gpr .a7), Free p W σ r :=
  fun r hr => ⟨(adrs_in hn hK r hr).2, .inl (adrs_in hn hK r hr).1⟩

/-- `Env` with the lanes' addresses rewritten. -/
theorem env_lanes (hn : p.n ≤ 32) {m m' : Mem} {S : Addr} (hfit : S.toNat + 65536 ≤ 2 ^ 64) {pk a a' : List Byte}
    (he : Env p m S pk a) (hf : Frame (adrsRegions p.n S) m m')
    (ha : ∀ k < 4, ∀ b < 2, bytesAt m' (at' S (laneAdrs p.n k b)) 16 = a') : Env p m' S pk a' := by
  refine env_of (fun k hk => ⟨?_, ?_⟩) ha (ready_frame' he.ready hf (adrsRegions_disj hn hfit (by decide)
    (fun k hk b hb => by simp only [laneAdrs, laneA_eq, laneB_eq, Layout.oW, Thash4Sha2.oMid]; split <;> omega)))
  · rw [bytesAt_frame hf (adrsRegions_disj hn hfit (by rw [laneA_eq]; omega)
      (fun k' hk' b hb => by simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> omega)) (by omega)]
    exact he.seedA k hk
  · rw [bytesAt_frame hf (adrsRegions_disj hn hfit (by rw [laneB_eq]; omega)
      (fun k' hk' b hb => by simp only [laneAdrs, laneA_eq, laneB_eq]; split <;> omega)) (by omega)]
    exact he.seedB k hk

/-- The block before a layer's call: the lanes' addresses and the call's arguments. -/
theorem lblock_ok (hz : Sz p) {σ t : State} (hK : SG p W σ) (hc : Ctx p W σ t) {pk a : List Byte}
    (he : Env p t.mem (σ.gpr .a7) pk a) {Q : State → Prop}
    (k : ∀ u, Ctx p W σ u → Env p u.mem (σ.gpr .a7) pk (layerTree (t.gpr .s4).toNat (t.gpr .s5).toNat) →
      (∀ r ∈ preserved, u.gpr r = t.gpr r) → u.gpr .a0 = σ.gpr .a7 →
      u.gpr .a1 = t.gpr .s6 → u.gpr .a2 = t.gpr .s3 →
      Frame (adrsRegions p.n (σ.gpr .a7)) t.mem u.mem → Q u) :
    WP isa (.block (Shake.treeLanes p .s4 .s5 ++
      ([Thash4.mov .a0 .s2, Thash4.mov .a1 .s6, Thash4.mov .a2 .s3] : List Instr))) t Q := by
  have hw : (⟨σ.gpr .a7, 65536⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp
  refine treeLanes_ok (p := p) hz.nv (by decide) (by decide) hc.s2 hw hK.f_scr hK.al_scr fun u₁ k₁ f₁ a₁ => ?_
  refine wp_mv fun u₂ e₂ => wp_mv fun u₃ e₃ => wp_mv fun u₄ e₄ => WP.block_nil ?_
  have k₄ : Keep [.t0, .t1, .t2, .a0, .a1, .a2] t u₄ :=
    (k₁.trans ((upd_only e₂).trans ((upd_only e₃).trans (upd_only e₄))).keep).mono (by simp)
  have hm : u₄.mem = u₁.mem := by rw [e₄.mem, e₃.mem, e₂.mem]
  have gp : ∀ r ∈ preserved, u₄.gpr r = t.gpr r := fun r hr => k₄.get r (by revert hr; revert r; decide)
  refine k u₄ ?_ ?_ gp ?_ ?_ ?_ (by rw [hm]; exact f₁)
  · exact hc.of_frame hz.n32 k₄.rd k₄.wr k₄.sp (fun r hr => gp r (by revert hr; revert r; decide))
      (by rw [hm]; exact f₁) (adrs_free hz.n32 hK)
  · rw [hm]; exact env_lanes hz.n32 hK.f_scr he f₁ a₁
  · rw [e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr, k₁.get _ (by decide), hc.s2]
  · rw [e₄.other _ (by decide), e₃.gpr, e₂.other _ (by decide), k₁.get _ (by decide)]
  · rw [e₄.gpr, e₃.other _ (by decide), e₂.other _ (by decide), k₁.get _ (by decide)]

/-! ## The layers -/

theorem hsFold_tree {M skSeed pkSeed : List Byte} {T I : Nat} :
    ∀ j, (hsFold p M skSeed pkSeed T I j).2.1 ≤ T
  | 0 => Nat.le_refl _
  | j + 1 => by
    rw [hsFold_succ]
    exact Nat.le_trans (Nat.shiftRight_le _ _) (hsFold_tree j)

/-- Before layer `j`, from the entry state `σ`, with FORS's public key `M₀`, the
indices `T₀` and `I₀`, and the signature so far `pre` (`R` and FORS's). -/
structure LI (p : Params) (W : Nat) (σ : State) (pre M₀ : List Byte) (T₀ I₀ j : Nat) (t : State) : Prop where
  ctx : Ctx p W σ t
  s3 : t.gpr .s3 = σ.gpr .a6 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  s4 : t.gpr .s4 = BitVec.ofNat 64 j
  s5 : t.gpr .s5 = BitVec.ofNat 64 (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).2.1
  s6 : t.gpr .s6 = BitVec.ofNat 64 (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).2.2
  msg : bytesAt t.mem (at' (σ.gpr .a7) Layout.oMsg) p.n =
    (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).1
  sig : bytesAt t.mem (σ.gpr .a6) (p.n + p.forsSigLen + j * p.xmssSigLen) =
    pre ++ (List.range j).flatMap (hsSig p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀)
  env : ∃ a16, Env p t.mem (σ.gpr .a7) (chunk (skB p σ) p.n 2) a16

theorem and_mask (x : BitVec 64) {k : Nat} (hk : k ≤ 9) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk; omega_using [this])]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- The block after a layer's XMSS signature. -/
theorem next_ok (hp : VPar p) {u : State} {is : List Instr} {Q : State → Prop}
    (k : ∀ t, Only [.t2, .s3, .t3, .s6, .s5, .s4, .t0] u t → t.gpr .s3 = u.gpr .s3 + BitVec.ofNat 64 p.xmssSigLen →
      (t.gpr .s6).toNat = (u.gpr .s5).toNat % 2 ^ p.hp → t.gpr .s5 = u.gpr .s5 >>> p.hp →
      t.gpr .s4 = u.gpr .s4 + BitVec.ofNat 64 1 → t.gpr .t0 = u.gpr .s4 + BitVec.ofNat 64 1 - BitVec.ofNat 64 p.d →
      WP isa (.block is) t Q) :
    WP isa (.block ((movV .t2 p.xmssSigLen ++ ([.add .s3 .s3 .t2] : List Instr) ++ movV .t3 (2 ^ p.hp - 1) ++
      ([.logic .and .s6 .s5 .t3, .shift .srl .d .s5 .s5 p.hp, .addi .s4 .s4 1, .addi .t0 .s4 (-(p.d : Int))] :
        List Instr)) ++ is)) u Q := by
  have hp9 := hp.hp9
  have hm : 2 ^ p.hp - 1 < 2 ^ 31 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hp9; omega_using [this]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine movV_ok hp.xsl fun t₁ o₁ e₁ => wp_add fun t₂ u₂ => movV_ok hm fun t₃ o₃ e₃ => wp_and fun t₄ u₄ =>
    wp_srl (by omega_using [hp9]) fun t₅ u₅ => wp_addi (imm := 1) (by decide) fun t₆ u₆ =>
    wp_subi (imm := p.d) (by have := hp.d22; omega_using [this]) fun t₇ u₇ =>
    k t₇ ((((((o₁.trans (upd_only u₂)).trans o₃).trans (upd_only u₄)).trans (upd_only u₅)).trans
      (upd_only u₆)).trans (upd_only u₇) |>.mono (by simp)) ?_ ?_ ?_ ?_ ?_
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      o₃.get _ (by decide), u₂.gpr, e₁, o₁.get _ (by decide)]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, e₃, o₃.get _ (by decide),
      u₂.other _ (by decide), o₁.get _ (by decide), and_mask _ hp9]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), o₃.get _ (by decide),
      u₂.other _ (by decide), o₁.get _ (by decide)]
  · rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide),
      u₂.other _ (by decide), o₁.get _ (by decide)]
  · rw [u₇.gpr, u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), o₃.get _ (by decide),
      u₂.other _ (by decide), o₁.get _ (by decide)]

/-- One layer. -/
theorem layer_ok {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W) {σ t : State} (hK : SG p W σ)
    {pre M₀ : List Byte} {T₀ I₀ j : Nat} (hT : T₀ < 2 ^ 64) (hI : I₀ < 2 ^ p.hp)
    (hj : j < p.d) (hL : LI p W σ pre M₀ T₀ I₀ j t) :
    WP isa (Shake.layerBody p f) t fun w =>
      LI p W σ pre M₀ T₀ I₀ (j + 1) w ∧ w.gpr .t0 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 p.d := by
  have hz := h.sz
  have hp := h.vp
  have hn := hz.n32
  have hd := hp.d22
  have hsl := hp.sigLt
  obtain ⟨a, he⟩ := hL.env
  have hT' : (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).2.1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (hsFold_tree j) hT
  have hI' := hsFold_leaf p (M := M₀) (skSeed := chunk (skB p σ) p.n 0) (pkSeed := chunk (skB p σ) p.n 2)
    (idxTree := T₀) hI j
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  have hoff : p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen ≤ p.sigLen := by
    rw [hp.sigLen]; have := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ p.d by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hstW : Region.Sub (below σ.sp t4Stack) (below σ.sp W) :=
    VG.RISCV64.below_sub hW (by have h1 := σ.sp.isLt; have h2 := hK.sp; omega_using [h1, h2])
  unfold Shake.layerBody
  refine WP.seq (lblock_ok hz hK hL.ctx he fun u hcu heu hgu h0 h1 h2 hfu => ?_)
  rw [hL.s4, hL.s5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt hT'] at heu
  have hu1 : (u.gpr .a1).toNat < 2 ^ p.hp := by rw [h1, hL.s6, BitVec.toNat_ofNat]; omega
  refine WP.seq (xmssCall_ok h hW hK hcu h0 (by omega) (off := p.n + p.forsSigLen + j * p.xmssSigLen)
    (by rw [h2, hL.s3]) hoff heu fun s' hcs hpres he' hroot hsig hF => ?_)
  have g : ∀ r ∈ [Reg.s3, .s4, .s5, .s6], s'.gpr r = t.gpr r := fun r hr => by
    rw [hpres r (by revert hr; revert r; decide), hgu r (by revert hr; revert r; decide)]
  rw [← List.append_nil (movV .t2 p.xmssSigLen ++ ([.add .s3 .s3 .t2] : List Instr) ++ movV .t3 (2 ^ p.hp - 1) ++
    ([.logic .and .s6 .s5 .t3, .shift .srl .d .s5 .s5 p.hp, .addi .s4 .s4 1, .addi .t0 .s4 (-(p.d : Int))] :
      List Instr))]
  refine next_ok (is := []) hp fun w o e3 e6 e5 e4 e0 => WP.block_nil ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hcs.of_frame hn o.rd o.wr o.sp (fun r hr => o.get r (by revert hr; revert r; decide)) (rs := [])
      (by rw [o.mem]; exact Frame.refl _ _) (fun _ h => absurd h List.not_mem_nil)
  · rw [e3, g .s3 (by decide), hL.s3, Blocks.addr_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · rw [e4, g .s4 (by decide), hL.s4, BitVec.ofNat_add]
  · rw [e5, g .s5 (by decide), hL.s5, hsFold_succ]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, X86_64.SignTop.hsStep, Nat.mod_eq_of_lt hT',
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hT')]
  · rw [hsFold_succ]
    apply BitVec.eq_of_toNat_eq
    have hmod := Nat.mod_lt (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).2.1
      (Nat.two_pow_pos p.hp)
    rw [e6, g .s5 (by decide), hL.s5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT']
    simp only [X86_64.SignTop.hsStep]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [o.mem, hroot, hsFold_succ, key_chunk p σ (by decide)]
    rfl
  · have hsg1 : bytesAt s'.mem (σ.gpr .a6) (p.n + p.forsSigLen + j * p.xmssSigLen) =
        pre ++ (List.range j).flatMap (hsSig p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀) := by
      have hsub : Region.Sub ⟨σ.gpr .a6, p.n + p.forsSigLen + j * p.xmssSigLen⟩ ⟨σ.gpr .a6, p.sigLen⟩ :=
        Region.sub_prefix (by omega)
      rw [bytesAt_frame hF (fun r hr => ?_) (by omega)]
      · rw [bytesAt_frame hfu (fun r hr => (hK.sig_scr.sub_left hsub).sub_right (adrs_in hn hK r hr).1) (by omega)]
        exact hL.sig
      rcases List.mem_append.mp hr with hr | hr
      · exact (hK.sig_scr.sub_left hsub).sub_right (changes_in hz hK r hr).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Offset.base_disjoint _ (by omega) (by omega)
        · exact ((hK.stk_sig.sub_left hstW).sub_right hsub).symm
    have hsg2 : bytesAt s'.mem (σ.gpr .a6 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)) p.xmssSigLen =
        hsSig p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j := by
      have hmu : bytesAt u.mem (at' (σ.gpr .a7) Layout.oMsg) p.n =
          (hsFold p M₀ (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2) T₀ I₀ j).1 := by
        rw [bytesAt_frame hfu (adrsRegions_disj hn hK.f_scr (by simp only [Layout.oMsg]; omega)
          (fun k hk b hb => by simp only [laneAdrs, laneA_eq, laneB_eq, Layout.oMsg]; split <;> omega)) (by omega)]
        exact hL.msg
      rw [hsig hu1, h1, hL.s6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), key_chunk p σ (by decide), hmu]
      rfl
    rw [o.mem, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Top.bytesAt_add, hsg1, hsg2, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  · exact ⟨_, by rw [o.mem]; exact he'⟩
  · rw [e0, g .s4 (by decide), hL.s4, BitVec.ofNat_add]

end

end VG.Proof.SlhDsa.RISCV64.Sign
