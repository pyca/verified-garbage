module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignLoop
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignHash
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopIdx
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHAKE) on PPC64LE, `sign`: the body

The block after the hashes: `PK.seed` to the lanes, the digest's indices
and layer 0's tree address in the lanes, and FORS's arguments (`fblock_ok`);
then the body as a whole, for any hashes `hR` and `hD` that compute `R` and
the digest keeping `Ctx` (`bodyWith_ok`, which SHA2's signing can reuse), and
with SHAKE's (`body_ok`): `slh_sign_internal` of the formatted message to
`sig` (`SignTopSpec.signInternal_eq`), and 1. As AArch64's
(`Proof/SlhDsa/AArch64/SignBody.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Sign

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.SlhDsa (layerTree treeAdrs forsAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar VParS)
open VG.Proof.X25519.PPC64LE (Upd wp_li wp_addi)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_mov bytesAt_frame)
open VG.Proof.SlhDsa.PPC64LE.Top (seedRegions adrsRegions laneAdrs laneAdrs_lt seedLanes_ok treeLanes_ok
  parseIdx_ok)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (laneA_eq laneB_eq)

/-- The digest's indices. -/
abbrev Tv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.1
abbrev Iv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.2

/-- The block after the hashes. -/
abbrev fblock (p : Params) : List Instr :=
  Impl.SlhDsa.PPC64LE.Shake.seedLanes p ++ Impl.SlhDsa.PPC64LE.Shake.parseIdx p ++
    ([.li .r10 0] : List Instr) ++ Impl.SlhDsa.PPC64LE.Shake.treeLanes p .r10 .r22 ++
    ([Impl.SlhDsa.PPC64LE.Thash4.mov .r3 .r19, .addi .r4 .r25 p.n, Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r23] :
      List Instr)

/-- What holds at FORS's call. -/
structure FPre (p : Params) (σ u : State) : Prop where
  ctx : Ctx p σ u
  env : Env p u.mem (σ.gpr .r10) (chunk (skB p σ) p.n 2) (layerTree 0 (Tv p σ))
  r3 : u.gpr .r3 = σ.gpr .r10
  r4 : u.gpr .r4 = σ.gpr .r9 + BitVec.ofNat 64 p.n
  r5 : u.gpr .r5 = BitVec.ofNat 64 (Iv p σ)
  r22 : u.gpr .r22 = BitVec.ofNat 64 (Tv p σ)
  r23 : u.gpr .r23 = BitVec.ofNat 64 (Iv p σ)
  r25 : u.gpr .r25 = σ.gpr .r9
  r : bytesAt u.mem (σ.gpr .r9) p.n = Rv p σ
  dig : bytesAt u.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ

theorem seed_free {p : Params} (hn : p.n ≤ 32) (σ : State) : ∀ r ∈ seedRegions p.n (σ.gpr .r10), Free p σ r := by
  intro r hr
  simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨k, hk, rfl | rfl⟩ := hr
  · exact .inl ⟨Offset.sub_base _ (by rw [laneA_eq]; simp only [scratchLen]; omega),
      Offset.disjoint _ (by rw [laneA_eq]; simp only [Layout.oTop]; omega) (by rw [laneA_eq]; omega)
        (by simp only [Layout.oTop]; omega)⟩
  · exact .inl ⟨Offset.sub_base _ (by rw [laneB_eq]; simp only [scratchLen]; omega),
      Offset.disjoint _ (by rw [laneB_eq]; simp only [Layout.oTop]; omega) (by rw [laneB_eq]; omega)
        (by simp only [Layout.oTop]; omega)⟩

/-- The lanes' regions lie between `oA` and `oN`. -/
theorem lane_regions {n : Nat} (hn : n ≤ 32) {S : Addr} {r : Region} (h : r ∈ seedRegions n S ∨ r ∈ adrsRegions n S) :
    ∃ e k, r = ⟨at' S e, k⟩ ∧ Layout.oA ≤ e ∧ e + k ≤ Layout.oN := by
  rcases h with h | h
  · simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨k, hk, rfl | rfl⟩ := h
    · exact ⟨_, _, rfl, by rw [laneA_eq]; simp only [Layout.oA]; omega, by rw [laneA_eq]; simp only [Layout.oN]; omega⟩
    · exact ⟨_, _, rfl, by rw [laneB_eq]; simp only [Layout.oA]; omega, by rw [laneB_eq]; simp only [Layout.oN]; omega⟩
  · simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨k, hk, b, hb, rfl⟩ := h
    have := laneAdrs_lt (n := n) hn hk hb
    exact ⟨_, _, rfl, by simp only [Layout.oA]; omega, by simp only [Layout.oN]; omega⟩

/-- What lies below `oA` in `scratch`, or in `sig`, is apart from the lanes. -/
theorem lane_disj {p : Params} {σ : State} (hK : SG p σ) {r : Region}
    (h : r ∈ seedRegions p.n (σ.gpr .r10) ∨ r ∈ adrsRegions p.n (σ.gpr .r10)) (hn : p.n ≤ 32) :
    (∀ {o l : Nat}, o + l ≤ Layout.oA → Region.Disjoint ⟨at' (σ.gpr .r10) o, l⟩ r) ∧
      ∀ {off l : Nat}, off + l ≤ p.sigLen → Region.Disjoint ⟨σ.gpr .r9 + BitVec.ofNat 64 off, l⟩ r := by
  obtain ⟨e, k, rfl, h1, h2⟩ := lane_regions hn h
  refine ⟨fun {o l} hl => Offset.disjoint _ (by omega) (by simp only [Layout.oA] at hl; omega)
    (by simp only [Layout.oN] at h2; omega), fun {off l} hl => ?_⟩
  exact (hK.sig_scr.sub_left (Offset.sub_base _ hl)).sub_right
    (Offset.sub_base _ (by simp only [Layout.oN, scratchLen] at h2 ⊢; omega))

theorem Tv_lt {p : Params} (hp : VPar p) (σ : State) : Tv p σ < 2 ^ 64 := by
  have := hp.tb; have := hp.tb'; simp only [Tv, splitDigest]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))

theorem Iv_lt {p : Params} (hp : VPar p) (σ : State) : Iv p σ < 2 ^ p.hp := by
  simp only [Iv, splitDigest, hp.hd]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem fblock_ok {p : Params} (hp : VPar p) {σ t : State} (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t)
    (hR : bytesAt t.mem (σ.gpr .r9) p.n = Rv p σ)
    (hD : bytesAt t.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ)
    (htab : (famOf p).Tab (chunk (skB p σ) p.n 2) t.mem (σ.gpr .r10)) :
    WP isa (.block (fblock p)) t (FPre p σ) := by
  have hz : Sz p := ⟨hp.n, hp.len, hp.w4, hp.fam⟩
  have hn := hz.n32
  have hw : (⟨σ.gpr .r10, scratchLen⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp
  have hsig := sig_n (p := p)
  have hsc : scratchLen = 65536 := rfl
  have hm := hp.m64
  have sD : ∀ r, (r ∈ seedRegions p.n (σ.gpr .r10) ∨ r ∈ adrsRegions p.n (σ.gpr .r10)) →
      Region.Disjoint ⟨at' (σ.gpr .r10) Layout.oDigest, p.m⟩ r := fun r h =>
    (lane_disj hK h hn).1 (by simp only [Layout.oDigest, Layout.oA]; omega)
  have sR : ∀ r, (r ∈ seedRegions p.n (σ.gpr .r10) ∨ r ∈ adrsRegions p.n (σ.gpr .r10)) →
      Region.Disjoint ⟨σ.gpr .r9, p.n⟩ r := fun r h => by
    have := (lane_disj hK h hn).2 (off := 0) (l := p.n) (by omega); simpa using this
  simp only [fblock, List.append_assoc]
  refine seedLanes_ok (p := p) hz.nv hc.r19 hw fun s₁ i₁ => ?_
  have c₁ : Ctx p σ s₁ := hc.of_frame hn hK i₁.keep.rd i₁.keep.wr i₁.keep.sp (i₁.keep.gpr .r19 (by decide))
    (i₁.keep.gpr .r28 (by decide)) (fun r hr => i₁.keep.gpr r (by revert r; decide)) i₁.frame (seed_free hn σ)
  refine parseIdx_ok hp c₁.r19 (by rw [c₁.wr, hK.wr]; simp) fun s₂ o₂ e22 e23 => ?_
  rw [bytesAt_frame i₁.frame (fun r hr => sD r (.inl hr)) (by omega), hD] at e22 e23
  refine wp_li (by decide) fun s₃ u₃ => ?_
  have hT := Tv_lt hp σ
  have hI := Iv_lt hp σ
  refine treeLanes_ok (p := p) hz.nv (by decide) (by decide)
    (by rw [u₃.other _ (by decide), o₂.get .r19 (by decide), c₁.r19])
    (by rw [u₃.wr, o₂.wr, c₁.wr, hK.wr]; simp) (by rw [u₃.gpr]; decide) fun s₄ k₄ f₄ a₄ => ?_
  rw [u₃.gpr, u₃.other _ (by decide), e22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.mod_eq_of_lt (show (splitDigest p (Dv p σ)).2.1 < 2 ^ 64 from hT)] at a₄
  refine wp_mov (by decide) fun s₅ u₅ => wp_addi (by decide) (by omega) fun s₆ u₆ =>
    wp_mov (by decide) fun s₇ u₇ => WP.block_nil ?_
  have k₇ : Keep [.r9, .r10, .r22, .r11, .r23, .r7, .r3, .r4, .r5] s₁ s₇ :=
    ((o₂.keep.mono (by decide)).trans ((u₃.rest (by decide)).trans ((k₄.mono (by decide)).trans
      ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans (u₇.rest (by decide)))))))
  have hm₇ : s₇.mem = s₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
  have hm₃ : s₃.mem = s₁.mem := by rw [u₃.mem, o₂.mem]
  have g : ∀ r ∈ [Reg.r19, .r25], s₇.gpr r = t.gpr r := fun r hr => by
    rw [k₇.gpr r (by revert r; decide), i₁.keep.gpr r (by revert r; decide)]
  have hlow : ∀ {a : Addr} {l : Nat}, l ≤ 2 ^ 64 →
      (∀ r, (r ∈ seedRegions p.n (σ.gpr .r10) ∨ r ∈ adrsRegions p.n (σ.gpr .r10)) → Region.Disjoint ⟨a, l⟩ r) →
      bytesAt s₇.mem a l = bytesAt t.mem a l := fun hl h => by
    rw [hm₇, bytesAt_frame f₄ (fun r hr => h r (.inr hr)) hl, hm₃, bytesAt_frame i₁.frame (fun r hr => h r (.inl hr)) hl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine c₁.of_frame hn hK k₇.rd k₇.wr k₇.sp (k₇.gpr .r19 (by decide)) (k₇.gpr .r28 (by decide))
      (fun r hr => k₇.gpr r (by revert r; decide)) (by rw [hm₇, ← hm₃]; exact f₄) (adrs_free hn σ)
  · rw [hm₇]
    refine env_adrs hn (fun k hk => ?_) (fun k hk => ?_) ?_ f₄ a₄
    rotate_left 2
    · rw [hm₃]
      refine (famOf p).tab_frame htab i₁.frame fun r hr => ?_
      obtain ⟨e, k, rfl, h1, h2⟩ := lane_regions hn (.inl hr)
      exact Offset.disjoint _ (by simp only [Layout.oA, tabOff, tabLen] at h1 ⊢; omega)
        (by simp only [tabOff, tabLen]; omega) (by simp only [Layout.oN] at h2; omega)
    · rw [hm₃, (i₁.lanes k hk).1, show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl, hc.keys 2 (by decide),
        key_chunk p σ (by decide)]
    · rw [hm₃, (i₁.lanes k hk).2, show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl, hc.keys 2 (by decide),
        key_chunk p σ (by decide)]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, k₄.gpr .r19 (by decide), u₃.other _ (by decide),
      o₂.get .r19 (by decide), c₁.r19]
  · rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), k₄.gpr .r25 (by decide), u₃.other _ (by decide),
      o₂.get .r25 (by decide), i₁.keep.gpr .r25 (by decide), hr.r25]
  · rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), k₄.gpr .r23 (by decide), u₃.other _ (by decide), e23]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), k₄.gpr .r22 (by decide),
      u₃.other _ (by decide), e22]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), k₄.gpr .r23 (by decide),
      u₃.other _ (by decide), e23]
  · rw [g .r25 (by decide), hr.r25]
  · rw [hlow (by omega) fun r h => sR r h, hR]
  · rw [hlow (by omega) fun r h => sD r h, hD]

theorem bytesAt_take (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  apply List.ext_getElem (by simp [bytesAt]; omega)
  intro i h₁ h₂
  simp [bytesAt]

/-- `Fns.prep`: `thash4`'s table of `PK.seed`, keeping what the body's
hashes left. -/
theorem prep_step {p : Params} (hn : p.n ≤ 32) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (hprep : TreeBase.PrepOk p f.prep)
    {σ t : State} (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t) (hR : bytesAt t.mem (σ.gpr .r9) p.n = Rv p σ)
    (hD : bytesAt t.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ) (hm : p.m ≤ 64) :
    WP isa f.prep t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .r9) p.n = Rv p σ ∧
      bytesAt t'.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ ∧
      (famOf p).Tab (chunk (skB p σ) p.n 2) t'.mem (σ.gpr .r10) := by
  have hw : (⟨σ.gpr .r10, 65536⟩ : Region) ∈ t.wr := by rw [hc.wr, hK.wr]; simp [scratchLen]
  have hfit : (σ.gpr .r10).toNat + 65536 ≤ 2 ^ 64 := by have := hK.f_scr; simpa [scratchLen] using this
  refine WP.mono (hprep t _ hc.r19 hw hfit) fun t' ⟨hrd, hwr, hsp, hcs, _, htab, hf⟩ => ?_
  have hfree : ∀ r ∈ [(⟨σ.gpr .r10, 1024⟩ : Region), ⟨at' (σ.gpr .r10) tabOff, 64⟩], Free p σ r := fun r hr => by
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
  have keepS : ∀ {o l : Nat}, 1024 ≤ o → o + l ≤ tabOff ∨ tabOff + 64 ≤ o → o + l ≤ 65536 →
      bytesAt t'.mem (at' (σ.gpr .r10) o) l = bytesAt t.mem (at' (σ.gpr .r10) o) l := fun {o l} h₁ h₂ h₃ =>
    bytesAt_frame hf (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.disjoint_base _ h₁ (by omega)
      · exact Offset.disjoint _ (by simp only [tabOff] at h₂ ⊢; omega) (by omega) (by simp only [tabOff]; omega))
      (by omega)
  refine ⟨hc.of_frame hn hK hrd hwr hsp (hcs _ (by decide)) (hcs _ (by decide))
      (fun r hr => hcs r (by revert r; decide)) hf hfree, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hcs _ (by decide), hr.r20]
  · rw [hcs _ (by decide), hr.r21]
  · rw [hcs _ (by decide), hr.r22]
  · rw [hcs _ (by decide), hr.r23]
  · rw [hcs _ (by decide), hr.r24]
  · rw [hcs _ (by decide), hr.r25]
  · rw [bytesAt_frame hf (fun r hr => ?_) (by omega), hR]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hsig : p.n ≤ p.sigLen := by simp only [Params.sigLen]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hs : Region.Disjoint ⟨σ.gpr .r9, p.n⟩ ⟨σ.gpr .r10, scratchLen⟩ :=
      hK.sig_scr.sub_left (Region.sub_prefix hsig)
    rcases hr with rfl | rfl
    · exact hs.sub_right (Region.sub_prefix (by simp only [scratchLen]; omega))
    · exact hs.sub_right (Offset.sub_base (σ.gpr .r10) (d := tabOff) (n := 64) (k := scratchLen)
        (by simp only [scratchLen, tabOff]; omega))
  · rw [keepS (by simp only [Layout.oDigest]; omega) (.inl (by simp only [Layout.oDigest, tabOff]; omega))
      (by simp only [Layout.oDigest]; omega), hD]
  · rw [show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl, hc.keys 2 (by decide), key_chunk p σ (by decide)] at htab
    exact htab

theorem signBodyWith_eq (p : Params) (f : Impl.SlhDsa.PPC64LE.Shake.Fns) (hR hD : Prog isa) :
    Impl.SlhDsa.PPC64LE.Shake.signBodyWith p f hR hD =
      .seq (.block (proCode p)) (.seq hR (.seq hD (.seq f.prep
          (.seq (.block (fblock p))
            (.seq (.call f.forsName (Impl.SlhDsa.PPC64LE.Shake.forsCode p f))
              (.seq (.block (([.li .r21 0] : List Instr) ++ Impl.SlhDsa.PPC64LE.lea .r20 .r25 (p.n + p.forsSigLen)))
                (.seq (.loop (Impl.SlhDsa.PPC64LE.Shake.layerBody p f) (.nonzero .d .r9))
                  (.block (Impl.SlhDsa.PPC64LE.restoreRegsAt Layout.oTop Impl.SlhDsa.PPC64LE.Shake.topSaved ++
                    ([.li .r3 1] : List Instr)))))))))) := by
  simp only [Impl.SlhDsa.PPC64LE.Shake.signBodyWith, fblock, List.append_assoc]

/-- FORS's signature and public key, of the entry state `σ`. -/
abbrev sigFv (p : Params) (σ : State) : List Byte :=
  forsSign p (splitDigest p (Dv p σ)).1 (chunk (skB p σ) p.n 0) (chunk (skB p σ) p.n 2)
    (forsAdrs (layerTree 0 (Tv p σ)) (Iv p σ))
abbrev pkFv (p : Params) (σ : State) : List Byte :=
  forsPkFromSig p (sigFv p σ) (splitDigest p (Dv p σ)).1 (chunk (skB p σ) p.n 2) (forsAdrs (layerTree 0 (Tv p σ)) (Iv p σ))

/-- After FORS. -/
structure FP (p : Params) (σ s' : State) : Prop where
  ctx : Ctx p σ s'
  r22 : s'.gpr .r22 = BitVec.ofNat 64 (Tv p σ)
  r23 : s'.gpr .r23 = BitVec.ofNat 64 (Iv p σ)
  r25 : s'.gpr .r25 = σ.gpr .r9
  msg : bytesAt s'.mem (at' (σ.gpr .r10) Layout.oMsg) p.n = pkFv p σ
  sig : bytesAt s'.mem (σ.gpr .r9) (p.n + p.forsSigLen) = Rv p σ ++ sigFv p σ
  env : ∃ a16, Env p s'.mem (σ.gpr .r10) (chunk (skB p σ) p.n 2) a16

/-- The call of FORS. -/
theorem fors_ok {p : Params} (hp : VPar p) (hP : LP p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hf : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Shake.forsCode p f).noFrames = true)
    {σ u : State} (hK : SG p σ) (hu : FPre p σ u) :
    WP isa (.call f.forsName (Impl.SlhDsa.PPC64LE.Shake.forsCode p f)) u (FP p σ) := by
  have hz := hP.sz
  have hn := hz.n32
  have hsl := hP.sigLt
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [hP.sigLen]; omega
  have hI := Iv_lt hp σ
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hP.hp9
  refine forsCall_ok hz (by omega) hf hfn hK hu.ctx hu.r3 (by rw [hu.r5, BitVec.toNat_ofNat]; omega) hu.r4
    (by omega) hp.fpos hu.env fun s' hcs hpres he hsig hpk hF => ?_
  have g : ∀ r ∈ [Reg.r19, .r22, .r23, .r25], s'.gpr r = u.gpr r := fun r hr =>
    hpres r (by revert r; decide)
  have hmd : mdAt p u.mem (σ.gpr .r10) = (splitDigest p (Dv p σ)).1 := by
    simp only [mdAt, splitDigest]
    rw [← hu.dig, bytesAt_take _ _ (by rw [hp.m]; omega)]
  rw [hmd, hu.r5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), key_chunk p σ (by decide)] at hsig hpk
  have hR' : bytesAt s'.mem (σ.gpr .r9) p.n = Rv p σ := by
    rw [bytesAt_frame hF (fun r hr => ?_) (by omega), hu.r]
    rcases List.mem_append.mp hr with hr | hr
    · exact (hK.sig_scr.sub_left (Region.sub_prefix (base := σ.gpr .r9) (len := p.n) (len' := p.sigLen) (by omega))).sub_right
        (changes_in hz r hr).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Offset.base_disjoint _ (Nat.le_refl _) (by omega)
      · exact (KeyGen.stk0 _ _).symm
  exact ⟨hcs, by rw [g .r22 (by decide), hu.r22], by rw [g .r23 (by decide), hu.r23], by rw [g .r25 (by decide), hu.r25],
    hpk, by rw [KeyGen.bytesAt_add', hR', hsig], ⟨_, he⟩⟩

/-- The block after FORS. -/
theorem init_wp {p : Params} (hP : LP p) {σ t : State} (hK : SG p σ) (ht : FP p σ t) :
    WP isa (.block (([.li .r21 0] : List Instr) ++ Impl.SlhDsa.PPC64LE.lea .r20 .r25 (p.n + p.forsSigLen))) t
      (LI p σ (Rv p σ ++ sigFv p σ) (pkFv p σ) (Tv p σ) (Iv p σ) 0) := by
  have hsl := hP.sigLt
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [hP.sigLen]; omega
  rw [← List.append_nil (([.li .r21 0] : List Instr) ++ Impl.SlhDsa.PPC64LE.lea .r20 .r25 (p.n + p.forsSigLen))]
  refine init_ok (p := p) (is := []) (by omega) fun w o e21 e20 => WP.block_nil ?_
  exact ⟨ht.ctx.of_frame hP.sz.n32 hK o.rd o.wr o.sp (o.get .r19 (by decide)) (o.get .r28 (by decide))
      (fun r hr => o.get r (by revert r; decide))
      (rs := []) (fun x _ => by rw [o.mem]) (fun _ h => absurd h List.not_mem_nil),
    by rw [e20, ht.r25, Nat.zero_mul, Nat.add_zero], by rw [e21]; rfl,
    by rw [o.get .r22 (by decide), ht.r22]; rfl, by rw [o.get .r23 (by decide), ht.r23]; rfl,
    by rw [o.mem, ht.msg]; rfl,
    by rw [o.mem, Nat.zero_mul, Nat.add_zero, ht.sig]; simp,
    by obtain ⟨a, he⟩ := ht.env; exact ⟨a, by rw [o.mem]; exact he⟩⟩

/-- The body of `sign` with the hashes `hR` and `hD`, for any `forsSign` and
`xmssTree` verified against their contracts. -/
theorem bodyWith_ok {p : Params} (hp : VPar p) (hP : LP p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true)
    (hf : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Shake.forsCode p f).noFrames = true)
    (hprep : TreeBase.PrepOk p f.prep)
    {σ s : State} (hK : SG p σ) (h7 : (σ.gpr .r7).toNat < 256) (hs : Only [.r11] σ s) (hlr : s.lr = σ.lr)
    {hR hD : Prog isa}
    (hRok : ∀ t, Ctx p σ t → HRegs σ t →
      WP isa hR t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .r9) p.n = Rv p σ)
    (hDok : ∀ t, Ctx p σ t → HRegs σ t → bytesAt t.mem (σ.gpr .r9) p.n = Rv p σ →
      WP isa hD t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .r9) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ) :
    WP isa (Impl.SlhDsa.PPC64LE.Shake.signBodyWith p f hR hD) s (BodyPost p σ) := by
  have hz := hP.sz
  rw [signBodyWith_eq]
  refine WP.seq (WP.mono (pro_ok hz hK h7 hs hlr) fun t₁ ⟨c₁, r₁⟩ => ?_)
  refine WP.seq (WP.mono (hRok t₁ c₁ r₁) fun t₂ ⟨c₂, r₂, R₂⟩ => ?_)
  refine WP.seq (WP.mono (hDok t₂ c₂ r₂ R₂) fun t₃ ⟨c₃, r₃, R₃, D₃⟩ => ?_)
  refine WP.seq (WP.mono (prep_step hz.n32 hprep hK c₃ r₃ R₃ D₃ hp.m64) fun t₄ ⟨c₄, r₄, R₄, D₄, T₄⟩ => ?_)
  refine WP.seq (WP.mono (fblock_ok hp hK c₄ r₄ R₄ D₄ T₄) fun u hu => ?_)
  refine WP.seq (WP.mono (fors_ok hp hP hf hfn hK hu) fun s' hs' => ?_)
  refine WP.seq (WP.mono (init_wp hP hK hs') fun w hw => ?_)
  refine WP.seq (WP.mono (loop_ok hP hx hxn hp.d1 hK (Tv_lt hp σ) (Iv_lt hp σ) hw) fun t₄ h₄ => ?_)
  refine WP.mono (epi_ok hK h₄.ctx) fun w ⟨habi, hret, hm⟩ => ⟨habi, hret, ?_⟩
  rw [hm, hP.sigLen, h₄.sig, X86_64.SignTop.signInternal_eq hp]

/-- The body of `sign` (SHAKE), for any `forsSign` and `xmssTree` verified against their contracts. -/
theorem body_ok {p : Params} (hp : VParS p) (hP : LP p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (hpr : f.prep = .block [])
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true)
    (hf : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Shake.forsCode p f).noFrames = true)
    {σ s : State} (hK : SG p σ) (h7 : (σ.gpr .r7).toNat < 256) (hs : Only [.r11] σ s) (hlr : s.lr = σ.lr) :
    WP isa (Impl.SlhDsa.PPC64LE.Shake.signBody p f) s (BodyPost p σ) :=
  bodyWith_ok hp.toVPar hP hx hxn hf hfn (by rw [hpr]; exact TreeBase.prepOk_shake hp.shake) hK h7 hs hlr
    (fun _ c r => hashR_ok hP.sz hp.shake hK c r)
    (fun _ c r R => hashD_ok hP.sz hp.shake hp.m64 hK c r R)

end VG.Proof.SlhDsa.PPC64LE.Sign
