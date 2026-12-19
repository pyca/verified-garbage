module

-- separate module: FORS's block and call, rebuilt only when forsPk's contract or the lanes' blocks change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyTopCtx
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignCalls
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignLoop
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopIdx
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on PPC64LE, `verify`: FORS

The block after the digest: `PK.seed` to the lanes, the digest's indices
and layer 0's tree address in the lanes, and `forsPk`'s arguments
(`fblock_ok`, to `FPre`); the call of `forsPk` (`fors_ok`), from its
correctness (a hypothesis), which leaves FORS's public key `pkF` at `oMsg`
(`FP`); and the free regions the callees write (`changes_free'`,
`adrs_free`, `seed_free`). As AArch64's
(`Proof/SlhDsa/AArch64/VerifyTopFors.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.VerifyTop

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.SlhDsa (layerTree treeAdrs forsAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.PPC64LE.Sign (SCR PROT)
open VG.Proof.X25519.PPC64LE (Upd wp_li wp_addi)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_mov bytesAt_frame)
open VG.Proof.SlhDsa.PPC64LE.Top (seedRegions adrsRegions laneAdrs laneAdrs_lt seedLanes_ok treeLanes_ok parseIdx_ok)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (laneA_eq laneB_eq)
open VG.Proof.SlhDsa.PPC64LE.KeyGen (stk0)

theorem Sz.of_vpar {p : Params} (hp : VPar p) : Sz p := ⟨hp.n, hp.len, hp.w4, hp.fam⟩

/-! ## Free regions -/

/-- What a callee on `scratch` changes, the stack `thash4` uses included. -/
theorem changes_free' {p : Params} (hz : Sz p) {σ : State} :
    ∀ r ∈ changes p (σ.gpr .r10) ++ [below σ.sp t4Stack], Free σ r := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · exact .inl (Sign.changes_in hz r hr)
  · simp only [List.mem_singleton] at hr; subst hr; exact .inr (below_sub (by decide) (by decide))

/-- A lane's part `[o, o + l)`, with `3216 ≤ o` and `o + l ≤ 11000`, is free. -/
theorem lane_free (σ : State) {o l : Nat} (h₁ : 3216 ≤ o) (h₂ : o + l ≤ 11000) : Free σ ⟨at' (σ.gpr .r10) o, l⟩ :=
  .inl ⟨Offset.sub_base _ (by simp only [scratchLen]; omega),
    Offset.disjoint _ (by simp only [Layout.oTop]; omega) (by omega) (by simp only [Layout.oTop]; omega)⟩

theorem seed_free {n : Nat} (hn : n ≤ 32) (σ : State) : ∀ r ∈ seedRegions n (σ.gpr .r10), Free σ r := by
  intro r hr
  simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨j, hj, rfl | rfl⟩ := hr
  · exact lane_free σ (by rw [laneA_eq]; omega) (by rw [laneA_eq]; omega)
  · exact lane_free σ (by rw [laneB_eq]; omega) (by rw [laneB_eq]; omega)

theorem adrs_free {n : Nat} (hn : n ≤ 32) (σ : State) : ∀ r ∈ adrsRegions n (σ.gpr .r10), Free σ r := by
  intro r hr
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
  obtain ⟨k, hk, b, hb, rfl⟩ := hr
  have := laneAdrs_lt (n := n) hn hk hb
  exact lane_free σ (by omega) (by omega)

/-- What lies below `oA` in `scratch` is apart from the lanes. -/
theorem lane_disj {n : Nat} (hn : n ≤ 32) {S : Addr} {r : Region} (h : r ∈ seedRegions n S ∨ r ∈ adrsRegions n S)
    {o l : Nat} (hl : o + l ≤ 3216) : Region.Disjoint ⟨at' S o, l⟩ r := by
  rcases h with hr | hr
  · simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨j, hj, rfl | rfl⟩ := hr
    · exact Offset.disjoint S (by rw [laneA_eq]; omega) (by omega) (by rw [laneA_eq]; omega)
    · exact Offset.disjoint S (by rw [laneB_eq]; omega) (by omega) (by rw [laneB_eq]; omega)
  · simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
    obtain ⟨k, hk, b, hb, rfl⟩ := hr
    have := laneAdrs_lt (n := n) hn hk hb
    exact Offset.disjoint S (by omega) (by omega) (by omega)

/-! ## The block after the digest -/

/-- The block after the digest. -/
abbrev fblock (p : Params) : List Instr :=
  Impl.SlhDsa.PPC64LE.Shake.seedLanes p ++ Impl.SlhDsa.PPC64LE.Shake.parseIdx p ++
    ([.li .r10 0] : List Instr) ++ Impl.SlhDsa.PPC64LE.Shake.treeLanes p .r10 .r22 ++
    ([Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r19, .addi .r4 .r24 p.n, Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r23] :
      List Instr)

/-- What holds at `forsPk`'s call. -/
structure FPre (p : Params) (σ u : State) : Prop where
  ctx : Ctx p σ u
  env : Env p u.mem (σ.gpr .r10) (PKs p σ) (layerTree 0 (Tv p σ))
  r3 : u.gpr .r3 = σ.gpr .r10
  r4 : u.gpr .r4 = σ.gpr .r8 + BitVec.ofNat 64 p.n
  r5 : u.gpr .r5 = BitVec.ofNat 64 (Iv p σ)
  r22 : u.gpr .r22 = BitVec.ofNat 64 (Tv p σ)
  r23 : u.gpr .r23 = BitVec.ofNat 64 (Iv p σ)
  dig : bytesAt u.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ

theorem Tv_lt {p : Params} (hp : VPar p) (σ : State) : Tv p σ < 2 ^ 64 := by
  have := hp.tb; have := hp.tb'; simp only [Tv, splitDigest]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))

theorem Iv_lt {p : Params} (hp : VPar p) (σ : State) : Iv p σ < 2 ^ p.hp := by
  simp only [Iv, splitDigest, hp.hd]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem fblock_ok {p : Params} (hp : VPar p) {σ t : State} (hK : VG p σ) (hc : Ctx p σ t)
    (hD : bytesAt t.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ)
    (htab : (famOf p).Tab (bytesAt σ.mem (σ.gpr .r3) p.n) t.mem (σ.gpr .r10)) :
    WP isa (.block (fblock p)) t (FPre p σ) := by
  have hz := Sz.of_vpar hp
  have hn := hz.n32
  have hw : (⟨σ.gpr .r10, scratchLen⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp
  have hm := hp.m64
  have sD : ∀ r, (r ∈ seedRegions p.n (σ.gpr .r10) ∨ r ∈ adrsRegions p.n (σ.gpr .r10)) →
      Region.Disjoint ⟨at' (σ.gpr .r10) Layout.oDigest, p.m⟩ r := fun r h =>
    lane_disj hn h (by simp only [Layout.oDigest]; omega)
  simp only [fblock, List.append_assoc, List.cons_append, List.nil_append]
  refine seedLanes_ok (p := p) hz.nv hc.r19 hw fun s₁ i₁ => ?_
  have c₁ : Ctx p σ s₁ := hc.of_frame hn hK i₁.keep.rd i₁.keep.wr i₁.keep.sp (i₁.keep.gpr .r19 (by decide))
    (i₁.keep.gpr .r24 (by decide)) (i₁.keep.gpr .r28 (by decide)) (fun r hr => i₁.keep.gpr r (by revert r; decide))
    i₁.frame (seed_free hn σ)
  refine parseIdx_ok hp c₁.r19 (by rw [c₁.wr, hK.wr]; simp) fun s₂ o₂ e22 e23 => ?_
  rw [bytesAt_frame i₁.frame (fun r hr => sD r (.inl hr)) (by omega), hD] at e22 e23
  refine wp_li (by decide) fun s₃ u₃ => ?_
  have hT := Tv_lt hp σ
  refine treeLanes_ok (p := p) hz.nv (by decide) (by decide)
    (by rw [u₃.other _ (by decide), o₂.get .r19 (by decide), c₁.r19])
    (by rw [u₃.wr, o₂.wr, c₁.wr, hK.wr]; simp) (by rw [u₃.gpr]; decide) fun s₄ k₄ f₄ a₄ => ?_
  rw [u₃.gpr, u₃.other _ (by decide), e22] at a₄
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hT] at a₄
  refine wp_mov (by decide) fun s₅ u₅ => wp_addi (by decide) (by omega) fun s₆ u₆ =>
    wp_mov (by decide) fun s₇ u₇ => WP.block_nil ?_
  have k₇ : Keep [.r9, .r10, .r22, .r11, .r23, .r7, .r3, .r4, .r5] s₁ s₇ :=
    ((o₂.keep.mono (by decide)).trans ((u₃.rest (by decide)).trans ((k₄.mono (by decide)).trans
      ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans (u₇.rest (by decide)))))))
  have hm₇ : s₇.mem = s₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
  have hm₃ : s₃.mem = s₁.mem := by rw [u₃.mem, o₂.mem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact c₁.of_frame hn hK k₇.rd k₇.wr k₇.sp (k₇.gpr .r19 (by decide)) (k₇.gpr .r24 (by decide))
      (k₇.gpr .r28 (by decide)) (fun r hr => k₇.gpr r (by revert r; decide)) (by rw [hm₇, ← hm₃]; exact f₄)
      (adrs_free hn σ)
  · rw [hm₇]
    have hk0 := hc.keys 0 (by decide)
    rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at hk0
    refine Sign.env_adrs hn (fun k hk => ?_) (fun k hk => ?_) ?_ f₄ a₄
    rotate_left 2
    · rw [hm₃]
      exact (famOf p).tab_frame htab i₁.frame fun r hr =>
        lane_disj hn (.inl hr) (o := tabOff) (l := tabLen) (by simp only [tabOff, tabLen]; omega)
    · rw [hm₃, (i₁.lanes k hk).1, hk0]
    · rw [hm₃, (i₁.lanes k hk).2, hk0]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, k₄.gpr .r19 (by decide), u₃.other _ (by decide),
      o₂.get .r19 (by decide), c₁.r19]
  · rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), k₄.gpr .r24 (by decide), u₃.other _ (by decide),
      o₂.get .r24 (by decide), c₁.r24]
  · rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), k₄.gpr .r23 (by decide), u₃.other _ (by decide), e23]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), k₄.gpr .r22 (by decide),
      u₃.other _ (by decide), e22]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), k₄.gpr .r23 (by decide),
      u₃.other _ (by decide), e23]
  · rw [hm₇, bytesAt_frame f₄ (fun r hr => sD r (.inr hr)) (by omega), hm₃,
      bytesAt_frame i₁.frame (fun r hr => sD r (.inl hr)) (by omega), hD]

/-- `Fns.prep`: `thash4`'s table of `PK.seed`, keeping the context and the digest. -/
theorem prep_step {p : Params} (hn : p.n ≤ 32) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (hprep : TreeBase.PrepOk p f.prep)
    {σ t : State} (hK : VG p σ) (hc : Ctx p σ t)
    (hD : bytesAt t.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ) (hm : p.m ≤ 64) :
    WP isa f.prep t fun t' => Ctx p σ t' ∧ bytesAt t'.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ ∧
      (famOf p).Tab (bytesAt σ.mem (σ.gpr .r3) p.n) t'.mem (σ.gpr .r10) := by
  have hw : (⟨σ.gpr .r10, 65536⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp [scratchLen]
  have hfit : (σ.gpr .r10).toNat + 65536 ≤ 2 ^ 64 := by have := hK.f_scr; simpa [scratchLen] using this
  refine WP.mono (hprep t _ hc.r19 hw hfit) fun t' ⟨hrd, hwr, hsp, hcs, _, htab, hf⟩ => ?_
  have hfree : ∀ r ∈ [(⟨σ.gpr .r10, 1024⟩ : Region), ⟨at' (σ.gpr .r10) tabOff, 64⟩], Free σ r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl ⟨Region.sub_prefix (by simp only [scratchLen]; omega),
        (Offset.disjoint_base (σ.gpr .r10) (d := Layout.oTop) (n := 256) (k := 1024) (by simp only [Layout.oTop]; omega)
          (by simp only [Layout.oTop]; omega)).symm⟩
    · exact .inl ⟨Offset.sub_base (σ.gpr .r10) (d := tabOff) (n := 64) (k := scratchLen)
          (by simp only [scratchLen, tabOff]; omega),
        Offset.disjoint (σ.gpr .r10) (d := tabOff) (n := 64) (e := Layout.oTop) (k := 256)
          (by simp only [Layout.oTop, tabOff]; omega) (by simp only [tabOff]; omega)
          (by simp only [Layout.oTop]; omega)⟩
  refine ⟨hc.of_frame hn hK hrd hwr hsp (hcs _ (by decide)) (hcs _ (by decide)) (hcs _ (by decide))
      (fun r hr => hcs r (by revert r; decide)) hf hfree, ?_, ?_⟩
  · rw [bytesAt_frame hf (fun r hr => ?_) (by omega), hD]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint_base _ (by simp only [Layout.oDigest]; omega) (by simp only [Layout.oDigest]; omega)
    · exact Offset.disjoint _ (by simp only [Layout.oDigest, tabOff]; omega) (by simp only [Layout.oDigest]; omega)
        (by simp only [tabOff]; omega)
  · have hk0 := hc.keys 0 (by decide)
    rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at hk0
    rw [hk0] at htab
    exact htab

/-! ## The call of `forsPk` -/

theorem empty_disj (S : Addr) (r : Region) : Region.Disjoint ⟨S, 0⟩ r := fun _ h _ => by
  simp [Region.Contains] at h

/-- A part of the signature, as a read-only region of a callee with `scratch`. -/
theorem part_ok {p : Params} {σ u : State} (hK : VG p σ) (hc : Ctx p σ u) (hsl : (σ.gpr .r9).toNat = p.sigLen)
    {off l : Nat} (hl : off + l ≤ p.sigLen) (hl0 : 0 < l) :
    Covers ([⟨σ.gpr .r8 + BitVec.ofNat 64 off, l⟩] ++ [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩]) (u.rd ++ u.wr) ∧
      Covers [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩] u.wr ∧
      (σ.gpr .r8 + BitVec.ofNat 64 off).toNat + l ≤ 2 ^ 64 ∧
      Region.Disjoint ⟨σ.gpr .r8 + BitVec.ofNat 64 off, l⟩ ⟨σ.gpr .r10, scratchLen⟩ := by
  have hf := hK.f_sig
  rw [hsl] at hf
  have hw : Covers [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩] u.wr := by
    rw [hc.wr, hK.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., 0, by simp, by simp⟩
    · exact ⟨_, List.mem_cons_self .., 0, by simp, by simp only [scratchLen]; omega⟩
  refine ⟨?_, hw, ?_, hK.sig_scr.sub_left (Offset.sub_base _ (by rw [hsl]; omega))⟩
  · refine Covers.of_sub fun r hr => ?_
    rw [hc.rd, hc.wr, hK.rd, hK.wr]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨⟨σ.gpr .r8, (σ.gpr .r9).toNat⟩, by simp, off, rfl, by simp only; omega⟩
    · exact ⟨⟨σ.gpr .r10, scratchLen⟩, by simp, 0, by simp, by simp⟩
    · exact ⟨⟨σ.gpr .r10, scratchLen⟩, by simp, 0, by simp, by simp only [scratchLen]; omega⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- The precondition of a callee on `scratch` and a part of the signature,
read-only, as `forsPk` and `xmssPk` have. -/
theorem regions_ok {p : Params} {σ u : State} (hK : VG p σ) (hc : Ctx p σ u) (hsl : (σ.gpr .r9).toNat = p.sigLen)
    {off l : Nat} (hl : off + l ≤ p.sigLen) (hl0 : 0 < l) {a b : Reg} (ha : a ∉ linkRegs) (hb : b ∉ linkRegs)
    (hua : u.gpr a = σ.gpr .r10) (hub : u.gpr b = σ.gpr .r8 + BitVec.ofNat 64 off) :
    Regions (u.callEntry.withRegions [⟨σ.gpr .r8 + BitVec.ofNat 64 off, l⟩] [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩])
      ((u.callEntry.withRegions [⟨σ.gpr .r8 + BitVec.ofNat 64 off, l⟩]
        [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩]).gpr a)
      [⟨(u.callEntry.withRegions [⟨σ.gpr .r8 + BitVec.ofNat 64 off, l⟩]
        [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩]).gpr b, l⟩]
      ⟨(u.callEntry.withRegions [⟨σ.gpr .r8 + BitVec.ofNat 64 off, l⟩]
        [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩]).gpr a, 0⟩ := by
  obtain ⟨-, -, hfo, hdo⟩ := part_ok hK hc hsl hl hl0
  have ga : (u.callEntry.withRegions [⟨σ.gpr .r8 + BitVec.ofNat 64 off, l⟩]
      [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩]).gpr a = σ.gpr .r10 := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ ha, hua]
  have gb : (u.callEntry.withRegions [⟨σ.gpr .r8 + BitVec.ofNat 64 off, l⟩]
      [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩]).gpr b = σ.gpr .r8 + BitVec.ofNat 64 off := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ hb, hub]
  rw [ga, gb]
  exact ⟨rfl, rfl, hK.f_scr, by have := hK.f_scr; simp only [scratchLen] at this; simp; omega, empty_disj _ _,
    fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hfo,
    fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hdo,
    Nat.zero_le _, stk0 _ _, stk0 _ _, fun _ _ => stk0 _ _⟩

/-- After `forsPk`. -/
structure FP (p : Params) (σ s' : State) : Prop where
  ctx : Ctx p σ s'
  r22 : s'.gpr .r22 = BitVec.ofNat 64 (Tv p σ)
  r23 : s'.gpr .r23 = BitVec.ofNat 64 (Iv p σ)
  msg : bytesAt s'.mem (at' (σ.gpr .r10) Layout.oMsg) p.n = pkF p σ
  env : ∃ a16, Env p s'.mem (σ.gpr .r10) (PKs p σ) a16

theorem fsl_le {p : Params} (hp : VPar p) : p.n + p.forsSigLen ≤ p.sigLen := by rw [hp.sigLen]; omega

/-- The call of `forsPk`: its precondition, narrowed to the signature's part
and `scratch`. -/
theorem fors_pre {p : Params} (hp : VPar p) {σ u : State} (hK : VG p σ) (hsl : (σ.gpr .r9).toNat = p.sigLen)
    (hu : FPre p σ u) :
    (forsPkContract p).pre (u.callEntry.withRegions [⟨σ.gpr .r8 + BitVec.ofNat 64 p.n, p.forsSigLen⟩]
      [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩]) ∧
    Covers ([⟨σ.gpr .r8 + BitVec.ofNat 64 p.n, p.forsSigLen⟩] ++ [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩])
      (u.rd ++ u.wr) ∧
    Covers [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩] u.wr := by
  have hI := Iv_lt hp σ
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  obtain ⟨hcv, hcw, -, -⟩ := part_ok hK hu.ctx hsl (off := p.n) (l := p.forsSigLen) (fsl_le hp) hp.fpos
  have hg : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [⟨σ.gpr .r8 + BitVec.ofNat 64 p.n, p.forsSigLen⟩]
      [⟨σ.gpr .r10, scratchLen⟩, ⟨σ.gpr .r10, 0⟩]).gpr r = u.gpr r :=
    fun r h => by rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  exact ⟨⟨regions_ok hK hu.ctx hsl (fsl_le hp) hp.fpos (by decide) (by decide) hu.r3 hu.r4,
    ⟨_, _, by rw [hg _ (by decide), hu.r3]; exact hu.env⟩,
    by rw [hg _ (by decide), hu.r5, BitVec.toNat_ofNat]; omega⟩, hcv, hcw⟩

/-- FORS's signature, at the call of `forsPk`. -/
theorem fors_sig {p : Params} (hp : VPar p) {σ u : State} (hK : VG p σ) (hsl : (σ.gpr .r9).toNat = p.sigLen)
    (hu : FPre p σ u) : bytesAt u.mem (σ.gpr .r8 + BitVec.ofNat 64 p.n) p.forsSigLen = sigF p σ := by
  have hsl31 := hp.sigLt
  have hfsl := fsl_le hp
  obtain ⟨-, -, -, hdo⟩ := part_ok hK hu.ctx hsl (off := p.n) (l := p.forsSigLen) hfsl hp.fpos
  exact hu.ctx.bytes_out (by omega) hdo (hK.stk_sig.sub_right (Offset.sub_base _ (by rw [hsl]; exact hfsl))).symm

/-- `forsPk` makes no frames, if its `thash4` makes none. -/
theorem forsPk_noFrames (p : Params) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (h : f.t4.noFrames = true) :
    (Impl.SlhDsa.PPC64LE.Verify.forsPk p f).noFrames = true := by
  simp [Impl.SlhDsa.PPC64LE.Verify.forsPk, Impl.SlhDsa.PPC64LE.Verify.forsGroup,
    Impl.SlhDsa.PPC64LE.Verify.forsLeaves, Impl.SlhDsa.PPC64LE.Verify.forsUp,
    Impl.SlhDsa.PPC64LE.Verify.forsUpLane, Impl.SlhDsa.PPC64LE.Fors.pkFors, Impl.SlhDsa.PPC64LE.Fors.indices,
    Impl.SlhDsa.PPC64LE.thashCall,
    Code.noFrames, h]

/-- The call of `forsPk`, from its correctness. -/
theorem fors_ok {p : Params} (hp : VPar p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hfp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) (forsPkContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Verify.forsPk p f).noFrames = true)
    (fn : String) {σ u : State} (hK : VG p σ) (hsl : (σ.gpr .r9).toNat = p.sigLen) (hu : FPre p σ u) :
    WP isa (.call fn (Impl.SlhDsa.PPC64LE.Verify.forsPk p f)) u (FP p σ) := by
  have hz := Sz.of_vpar hp
  have hn := hz.n32
  have hI := Iv_lt hp σ
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  obtain ⟨hpre, hcv, hcw⟩ := fors_pre hp hK hsl hu
  refine WP.call hfp.1 hpre hcv hcw (fun s' hrd hwr hsp hfr hpres _ hpost => ?_) hfn
  dsimp only [forsPkContract] at hpost
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem,
    State.callEntry_gpr _ (show Reg.r3 ∉ linkRegs by decide), State.callEntry_gpr _ (show Reg.r4 ∉ linkRegs by decide),
    State.callEntry_gpr _ (show Reg.r5 ∉ linkRegs by decide), hu.r3, hu.r4, hu.r5,
    State.withRegions_sp, State.callEntry_sp, hu.ctx.sp] at hpost
  obtain ⟨he, hpk, hF⟩ := hpost _ _ hu.env
  have hmd : mdAt p u.mem (σ.gpr .r10) = (splitDigest p (Dv p σ)).1 := by
    simp only [mdAt, splitDigest]
    rw [← hu.dig, bytesAt_take _ _ (by rw [hp.m]; omega)]
  rw [hmd, fors_sig hp hK hsl hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hpk
  refine ⟨hu.ctx.of_cs hn hK hrd hwr hsp hpres hF (changes_free' hz),
    by rw [hpres _ (by decide), hu.r22], by rw [hpres _ (by decide), hu.r23], hpk, ⟨_, he⟩⟩

end VG.Proof.SlhDsa.PPC64LE.VerifyTop
