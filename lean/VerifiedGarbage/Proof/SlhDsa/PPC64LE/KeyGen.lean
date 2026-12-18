module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGenPro
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.Fld

/-!
# SLH-DSA (SHAKE) on PPC64LE: key generation, correct

`keygen(seeds = r3, sk = r4, pk = r5, scratch = r6)`
(`Impl.SlhDsa.PPC64LE.Shake.keyGen`): the prologue (`pro_ok`), the call of
`xmssTree` on the top layer's tree with no key pair to sign with, whose root
is `PK.root`, then the keys copied out and the return address and the
caller's registers restored (`tail_ok`): `slh_keygen_internal`
(Algorithm 18), as `kgK` states it (`keyGen_wp`), for any implementation of
`xmssTree` verified against its contract. As AArch64's
(`Proof/SlhDsa/AArch64/KeyGen.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.KeyGen

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Impl.SlhDsa.PPC64LE.Shake (topSaved)
open VG.Proof.SlhDsa.PPC64LE.Blocks (bytesAt_frame)

/-! ## The contract, as the proof uses it -/

/-- `keyGenContract`'s precondition, a fact at a time. -/
structure KG (p : Params) (s : State) : Prop where
  rd : s.rd = [⟨s.gpr .r3, 3 * p.n⟩]
  wr : s.wr = [⟨s.gpr .r4, p.skLen⟩, ⟨s.gpr .r5, p.pkLen⟩, ⟨s.gpr .r6, scratchLen⟩]
  d_seed_sk : Region.Disjoint ⟨s.gpr .r3, 3 * p.n⟩ ⟨s.gpr .r4, p.skLen⟩
  d_seed_pk : Region.Disjoint ⟨s.gpr .r3, 3 * p.n⟩ ⟨s.gpr .r5, p.pkLen⟩
  d_seed_scr : Region.Disjoint ⟨s.gpr .r3, 3 * p.n⟩ ⟨s.gpr .r6, scratchLen⟩
  d_sk_pk : Region.Disjoint ⟨s.gpr .r4, p.skLen⟩ ⟨s.gpr .r5, p.pkLen⟩
  d_sk_scr : Region.Disjoint ⟨s.gpr .r4, p.skLen⟩ ⟨s.gpr .r6, scratchLen⟩
  d_pk_scr : Region.Disjoint ⟨s.gpr .r5, p.pkLen⟩ ⟨s.gpr .r6, scratchLen⟩
  f_seed : (s.gpr .r3).toNat + 3 * p.n ≤ 2 ^ 64
  f_sk : (s.gpr .r4).toNat + p.skLen ≤ 2 ^ 64
  f_pk : (s.gpr .r5).toNat + p.pkLen ≤ 2 ^ 64
  f_scr : (s.gpr .r6).toNat + scratchLen ≤ 2 ^ 64

/-- The keys of `slh_keygen_internal` of the seeds at `r3`. -/
abbrev kgOut (p : Params) (s : State) : List Byte × List Byte :=
  let x := bytesAt s.mem (s.gpr .r3) (3 * p.n)
  keyGenInternal p (chunk x p.n 0) (chunk x p.n 1) (chunk x p.n 2)

def kgK (p : Params) : Contract isa where
  pre s := KG p s
  post s s' := (bytesAt s'.mem (s.gpr .r4) p.skLen, bytesAt s'.mem (s.gpr .r5) p.pkLen) = kgOut p s
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
    s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.sp = s₂.sp

/-! ## Bytes -/

/-- `S + o` reads as a number. -/
theorem toNat_at {S : Addr} {o : Nat} (h : S.toNat + o < 2 ^ 64) : (at' S o).toNat = S.toNat + o := by
  rw [at', BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

/-- No byte is in the empty stack the internal functions use. -/
theorem stk0 (sp : Addr) (r : Region) : (below sp t4Stack).Disjoint r := fun a h _ => by
  simp only [Region.Contains, t4Stack] at h; omega

/-! ## The call of `xmssTree` -/

/-- The SHAKE parameter sets the code is built for: the heights of their trees. -/
abbrev Hps (hp : Nat) : Prop := hp = 3 ∨ hp = 4 ∨ hp = 8 ∨ hp = 9

theorem sigLen_le {p : Params} (hz : Sz p) (hh : Hps p.hp) : p.xmssSigLen ≤ 2432 := by
  rcases hz.nv with e | e | e <;> rcases hh with h | h | h | h <;>
    (simp only [Params.xmssSigLen, hz.len, e, h]; decide)

/-- The regions of the call: `scratch` and the signature it discards. -/
abbrev callW (p : Params) (S : Addr) : List Region :=
  [⟨S, scratchLen⟩, ⟨at' S Layout.oSigTmp, p.xmssSigLen⟩]

theorem call_pre {p : Params} (hz : Sz p) (hh : Hps p.hp) {σ u : State} {S X : Addr} (hK : KG p σ)
    (hS : σ.gpr .r6 = S) (hu : KPro p σ S X u)
    (htab : (famOf p).Tab (bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n) u.mem S) :
    (xmssContract p).pre (u.callEntry.withRegions [] (callW p S)) ∧
      Covers ([] ++ callW p S) (u.rd ++ u.wr) ∧ Covers (callW p S) u.wr := by
  have hL := sigLen_le hz hh
  have eT : Layout.oSigTmp = 30224 := rfl
  have fS : S.toNat + scratchLen ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hsc : scratchLen = 65536 := rfl
  have hg : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [] (callW p S)).gpr r = u.gpr r :=
    fun r h => by rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  have hcov : VG.Covers (callW p S) u.wr := by
    rw [hu.wr, hK.wr, hS]
    refine VG.Covers.cons (VG.Covers.one ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      by simp [scratchLen, Region.contains_self]⟩) (VG.Covers.cons (VG.Covers.one ⟨_,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        Offset.contains_base _ (by omega) (by omega)⟩) VG.Covers.nil)
  refine ⟨⟨?_, ⟨bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n, Proof.SlhDsa.layerTree (p.d - 1) 0, ?_⟩, ?_⟩,
    by rw [List.nil_append]; exact VG.Covers.right hcov, hcov⟩
  · rw [hg _ (by decide), hg _ (by decide), hu.r3, hu.r5]
    refine ⟨rfl, rfl, fS, ?_, Offset.disjoint_base S (by omega) (by omega), fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, Nat.zero_le _, stk0 _ _, stk0 _ _, fun _ _ => stk0 _ _⟩
    show (at' S Layout.oSigTmp).toNat + p.xmssSigLen ≤ 2 ^ 64
    rw [toNat_at (by omega)]; omega
  · rw [hg _ (by decide), hu.r3, State.withRegions_mem, State.callEntry_mem]
    exact hu.env.env htab
  · rw [hg _ (by decide), hu.r4]; decide

/-- The root of the top layer's tree, at the address the code sets. -/
theorem root_adrs (p : Params) (skSeed pkSeed : List Byte) :
    xmssNode p skSeed 0 p.hp pkSeed (treeAdrs (Proof.SlhDsa.layerTree (p.d - 1) 0)) =
      xmssNode p skSeed 0 p.hp pkSeed (setLayerAddress adrsZero (p.d - 1)) := by
  refine Proof.SlhDsa.xmssNode_congr (p := p) skSeed pkSeed ?_ ?_ ?_ p.hp 0
  · simp [treeAdrs, Proof.SlhDsa.layerTree, toByte]
  · simp [setLayerAddress, setBytes, adrsZero, toByte]
  · simp [treeAdrs, Proof.SlhDsa.layerTree, setLayerAddress, setBytes, adrsZero, Proof.SlhDsa.toByte_zero,
      Proof.SlhDsa.toByte_length]

/-- The keys and `oTop` are outside what the internal functions change. -/
theorem keys_disj {p : Params} (hz : Sz p) (S : Addr) {o l : Nat}
    (h₁ : Layout.oTop ≤ o) (h₂ : o + l ≤ Layout.oDigest) : ∀ r ∈ changes p S, Region.Disjoint ⟨at' S o, l⟩ r := by
  have hn := hz.n32
  have eT : Layout.oTop = 1536 := rfl
  have eD : Layout.oDigest = 1792 := rfl
  have hsc : scratchLen = 65536 := rfl
  intro r hr
  simp only [changes, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((h | h) | ⟨k, hk, h | h⟩) | (h | h | h | h | h) <;> subst h
  · exact (Offset.disjoint_base S (d := o) (k := workUsed) (by simp only [workUsed]; omega) (by omega))
  · exact Offset.disjoint S (by simp only [Layout.oVars, Layout.frameLen]; omega) (by omega)
      (by simp only [Layout.oVars, Layout.frameLen]; omega)
  · exact Offset.disjoint S (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega) (by omega)
      (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
  · exact Offset.disjoint S (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega) (by omega)
      (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)
  · exact Offset.disjoint S (by simp only [Layout.oDigits]; omega) (by omega) (by simp only [Layout.oDigits]; omega)
  · exact Offset.disjoint S (by simp only [Layout.oN]; omega) (by omega)
      (by simp only [Layout.oN, Layout.nodeSlots]; omega)
  · exact Offset.disjoint S (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots]; omega) (by omega)
      (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots]; omega)
  · exact Offset.disjoint S (by simp only [Layout.oMsg]; omega) (by omega) (by simp only [Layout.oMsg]; omega)
  · exact Offset.disjoint S (by simp only [Layout.oFidx]; omega) (by omega) (by simp only [Layout.oFidx]; omega)

/-! ## The function -/

/-- `KPro` past `Fns.prep`, which computes `thash4`'s table. -/
theorem kpro_prep {p : Params} (hz : Sz p) {σ u t : State} {S X : Addr} (hu : KPro p σ S X u)
    (hrd : t.rd = u.rd) (hwr : t.wr = u.wr) (hsp : t.sp = u.sp) (hcs : ∀ r ∈ preserved, t.gpr r = u.gpr r)
    (h345 : ∀ r ∈ [Reg.r3, .r4, .r5], t.gpr r = u.gpr r)
    (htab : (famOf p).Tab (bytesAt u.mem (at' S Layout.oPkSeed) p.n) t.mem S)
    (hf : Frame [⟨S, 1024⟩, ⟨at' S tabOff, 64⟩] u.mem t.mem) :
    KPro p σ S X t ∧ (famOf p).Tab (bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n) t.mem S := by
  have hn := hz.n32
  have dj : ∀ {o l : Nat}, 1024 ≤ o → o + l ≤ tabOff ∨ tabOff + 64 ≤ o → o + l ≤ 65536 →
      ∀ r ∈ [(⟨S, 1024⟩ : Region), ⟨at' S tabOff, 64⟩], Region.Disjoint ⟨at' S o, l⟩ r := fun {o l} h₁ h₂ h₃ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint_base S h₁ (by omega)
    · exact Offset.disjoint S (by simp only [tabOff] at h₂ ⊢; omega) (by omega) (by simp only [tabOff]; omega)
  have hpk : bytesAt u.mem (at' S Layout.oPkSeed) p.n = bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 2)) p.n := by
    have := hu.keys 2 (by decide); exact this
  refine ⟨⟨by rw [hcs _ (by decide), hu.r19], by rw [hcs _ (by decide), hu.r20],
    by rw [hcs _ (by decide), hu.r21], by rw [h345 _ (by decide), hu.r3], by rw [h345 _ (by decide), hu.r4],
    by rw [h345 _ (by decide), hu.r5], fun r hr => by rw [hcs r (by revert r; decide), hu.keep r hr],
    by rw [hsp, hu.sp], by rw [hrd, hu.rd], by rw [hwr, hu.wr],
    fun i hi => ?_, ?_, fun c hc => ?_, ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩,
    hu.frame.trans (hf.sub fun r hr => ?_)⟩, by rw [← hpk]; exact htab⟩
  · rw [Frame.readW hf (r := ⟨at' S (Layout.oTop + 8 * i), 8⟩) (Region.contains_self _ _)
      (dj (by simp only [Layout.oTop]; omega) (.inl (by simp only [Layout.oTop, tabOff]; omega)) (by simp only [Layout.oTop]; omega))
      (by decide)]
    exact hu.saved i hi
  · rw [Frame.readW hf (r := ⟨at' S (Layout.oTop + 64), 8⟩) (Region.contains_self _ _)
      (dj (by simp only [Layout.oTop]; omega) (.inl (by simp only [Layout.oTop, tabOff]; omega)) (by simp only [Layout.oTop]; omega))
      (by decide)]
    exact hu.lr
  · rw [bytesAt_frame hf (dj (by simp only [Layout.oKeys]; omega) (.inl (by simp only [Layout.oKeys, tabOff]; omega))
      (by simp only [Layout.oKeys]; omega)) (by omega)]
    exact hu.keys c hc
  · rw [bytesAt_frame hf (dj (by rw [TreeBase.laneA_eq]; omega) (.inr (by rw [TreeBase.laneA_eq]; simp only [tabOff]; omega))
      (by rw [TreeBase.laneA_eq]; omega)) (by omega)]
    exact hu.env.seedA k hk
  · rw [bytesAt_frame hf (dj (by rw [TreeBase.laneB_eq]; omega) (.inr (by rw [TreeBase.laneB_eq]; simp only [tabOff]; omega))
      (by rw [TreeBase.laneB_eq]; omega)) (by omega)]
    exact hu.env.seedB k hk
  · rw [bytesAt_frame hf (dj (by rw [TreeBase.laneA_eq]; omega) (.inr (by rw [TreeBase.laneA_eq]; simp only [tabOff]; omega))
      (by rw [TreeBase.laneA_eq]; omega)) (by omega)]
    exact hu.env.adrsA k hk
  · rw [bytesAt_frame hf (dj (by rw [TreeBase.laneB_eq]; omega) (.inr (by rw [TreeBase.laneB_eq]; simp only [tabOff]; omega))
      (by rw [TreeBase.laneB_eq]; omega)) (by omega)]
    exact hu.env.adrsB k hk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by simp only [scratchLen]; omega)⟩
    · exact ⟨_, List.mem_singleton_self _, Offset.sub_base S (by simp only [scratchLen, tabOff]; omega)⟩

/-- `Impl.SlhDsa.PPC64LE.Shake.keyGen` from `kgK`'s precondition: its
postcondition and the calling convention, for any `xmssTree` verified
against its contract. -/
theorem keyGen_wp {p : Params} (hz : Sz p) (hh : Hps p.hp) (hd : p.d - 1 < 2 ^ 15)
    {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode p f).noFrames = true) (hprep : TreeBase.PrepOk p f.prep)
    {σ : State} (hK : KG p σ) :
    WP isa (Impl.SlhDsa.PPC64LE.Shake.keyGen p f) σ fun s' => abiPreserved σ s' ∧ (kgK p).post σ s' := by
  have hn32 := hz.n32
  have hsc : scratchLen = 65536 := rfl
  obtain ⟨S, hS⟩ : ∃ S, σ.gpr .r6 = S := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, σ.gpr .r3 = X := ⟨_, rfl⟩
  have fS : S.toNat + scratchLen ≤ 2 ^ 64 := by rw [← hS]; exact hK.f_scr
  have hw : (⟨S, scratchLen⟩ : Region) ∈ σ.wr := by rw [hK.wr, hS]; simp
  have hr : (⟨X, 3 * p.n⟩ : Region) ∈ σ.rd := by rw [hK.rd, hX]; simp
  have hdis : Region.Disjoint ⟨X, 3 * p.n⟩ ⟨S, scratchLen⟩ := by rw [← hX, ← hS]; exact hK.d_seed_scr
  rw [keyGen_eq]
  refine WP.seq (WP.mono (pro_ok hz hd hS hX hw hr (by rw [← hX]; exact hK.f_seed) fS hdis) fun u₀ hu₀ => ?_)
  refine WP.seq (WP.mono (hprep u₀ S hu₀.r19 (by rw [hu₀.wr]; exact hw) fS)
    fun u ⟨hrd, hwr, hsp, hcs, h345, htab, hf⟩ => ?_)
  obtain ⟨hu, htab'⟩ := kpro_prep hz hu₀ hrd hwr hsp hcs h345 htab hf
  obtain ⟨hpre, hc, hw'⟩ := call_pre hz hh hK hS hu htab'
  refine WP.seq (WP.call hx.1 hpre hc hw' (fun s' hrd hwr hsp hfr hpres _ hpost => ?_) hxn)
  have hvx0 : (u.callEntry.withRegions [] (callW p S)).gpr .r3 = S := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hu.r3]
  dsimp only [xmssContract] at hpost
  rw [hvx0] at hpost
  obtain ⟨-, hroot, -, hF⟩ := hpost _ _ _ (hu.env.env htab') rfl
  simp only [State.withRegions_mem, State.callEntry_mem, State.withRegions_gpr, State.withRegions_sp,
    State.callEntry_sp, hu.sp] at hF hroot
  -- what the call keeps
  have hkd : ∀ {o l : Nat}, Layout.oTop ≤ o → o + l ≤ Layout.oDigest →
      ∀ r ∈ changes p S ++ [⟨u.gpr .r5, p.xmssSigLen⟩, below σ.sp t4Stack], Region.Disjoint ⟨at' S o, l⟩ r :=
      fun {o l} h₁ h₂ r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact keys_disj hz S h₁ h₂ r hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      swap
      · exact (stk0 _ _).symm
      rw [hu.r5]
      have eS : Layout.oSigTmp = 30224 := rfl
      have eD : Layout.oDigest = 1792 := rfl
      have := sigLen_le hz hh
      exact Offset.disjoint S (d := o) (n := l) (e := Layout.oSigTmp) (k := p.xmssSigLen) (by omega) (by omega)
        (by omega)
  rw [State.callEntry_gpr _ (by decide)] at hF
  have hkeys : ∀ c < 3, bytesAt s'.mem (at' S (Layout.oKeys + 32 * c)) p.n =
      bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * c)) p.n := fun c hc => by
    rw [bytesAt_frame hF (hkd (by simp only [Layout.oKeys, Layout.oTop]; omega)
      (by simp only [Layout.oKeys, Layout.oDigest]; omega)) (by omega)]
    exact hu.keys c hc
  have hsv : ∀ i < 8, s'.mem.readW (at' S (Layout.oTop + 8 * i)) 64 = σ.gpr (topSaved.getD i .r19) := fun i hi => by
    rw [Frame.readW hF (r := ⟨at' S (Layout.oTop + 8 * i), 8⟩) (Region.contains_self _ _)
      (hkd (by omega) (by simp only [Layout.oTop, Layout.oDigest]; omega)) (by decide)]
    exact hu.saved i hi
  have hlr : s'.mem.readW (at' S (Layout.oTop + 64)) 64 = σ.lr := by
    rw [Frame.readW hF (r := ⟨at' S (Layout.oTop + 64), 8⟩) (Region.contains_self _ _)
      (hkd (by omega) (by simp only [Layout.oTop, Layout.oDigest]; omega)) (by decide)]
    exact hu.lr
  have hb' : s'.gpr .r19 = S := by rw [hpres _ (by decide), hu.r19]
  have h20 : s'.gpr .r20 = σ.gpr .r4 := by rw [hpres _ (by decide), hu.r20]
  have h21 : s'.gpr .r21 = σ.gpr .r5 := by rw [hpres _ (by decide), hu.r21]
  have hwS : (⟨S, scratchLen⟩ : Region) ∈ s'.wr := by rw [hwr, hu.wr]; exact hw
  have hsk : (⟨σ.gpr .r4, 4 * p.n⟩ : Region) ∈ s'.wr := by rw [hwr, hu.wr, hK.wr]; simp [Params.skLen]
  have hpk : (⟨σ.gpr .r5, 2 * p.n⟩ : Region) ∈ s'.wr := by rw [hwr, hu.wr, hK.wr]; simp [Params.pkLen]
  have dsk : Region.Disjoint ⟨σ.gpr .r4, 4 * p.n⟩ ⟨S, scratchLen⟩ := by rw [← hS]; exact hK.d_sk_scr
  have dpk : Region.Disjoint ⟨σ.gpr .r5, 2 * p.n⟩ ⟨S, scratchLen⟩ := by rw [← hS]; exact hK.d_pk_scr
  have hsk0 : bytesAt u.mem (at' S Layout.oSkSeed) p.n = bytesAt σ.mem (X + BitVec.ofNat 64 (p.n * 0)) p.n :=
    hu.keys 0 (by decide)
  refine WP.mono (tail_ok hz hb' h20 h21 hwS hsk hpk dsk dpk hK.d_sk_pk hsv hlr) fun t ht => ?_
  refine ⟨⟨fun r hr => ?_, by rw [ht.sp, hsp, hu.sp], ht.lr⟩, ?_⟩
  · rcases preserved_split r hr with hr' | hu'
    · exact ht.cs r hr'
    · rw [ht.keep r hu', hpres r hr, hu.keep r hu']
  · show (bytesAt t.mem (σ.gpr .r4) (4 * p.n), bytesAt t.mem (σ.gpr .r5) (2 * p.n)) = kgOut p σ
    have k0 := hkeys 0 (by decide)
    have k1 := hkeys 1 (by decide)
    have k2 := hkeys 2 (by decide)
    rw [show Layout.oKeys + 32 * 0 = Layout.oKeys from rfl] at k0
    rw [show Layout.oKeys + 32 * 1 = Layout.oKeys + 32 from rfl] at k1
    rw [show Layout.oKeys + 32 * 2 = Layout.oKeys + 64 from rfl] at k2
    rw [ht.sk, ht.pk, k0, k1, k2, hroot, hsk0, root_adrs]
    simp only [kgOut, hX, keyGenInternal]
    rw [chunk_bytesAt _ _ (c := 3) (by decide), chunk_bytesAt _ _ (c := 3) (by decide),
      chunk_bytesAt _ _ (c := 3) (by decide)]

end VG.Proof.SlhDsa.PPC64LE.KeyGen
