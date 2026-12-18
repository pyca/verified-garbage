module

-- separate module: the calls of forsSign and xmssTree, rebuilt only when their contracts or Ctx change

public import VerifiedGarbage.Proof.SlhDsa.Arm.SignCtx
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `sign`: the calls of `forsSign` and `xmssTree`

Each from a state of `Ctx` where `r0 = scratch`, its output (`r1` for
`forsSign`, `r2` for `xmssTree`) a part of `sig`, and the lanes hold `Env`:
the call keeps `Ctx`, as what the internal functions change is free
(`changes_free`), and the callee-saved registers but `lr`; its postcondition
gives the rest (`forsCall_ok`, `xmssCall_ok`). Neither uses the stack. As
AArch64's (`Proof/SlhDsa/AArch64/SignCalls.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sign

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.Arm (at' scratchLen changes laneTails Env SkAt xmssContract forsContract mdAt workUsed)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks (addr_at' bytesAt_frame)

theorem changes_in {p : Params} (hn : p.n ≤ 32) {σ : State} :
    ∀ r ∈ changes p (scrB σ), Region.Sub r (SCR σ) ∧ r.Disjoint (PROT σ) := by
  intro r hr
  have hd := top_disj hn (scrB σ) (o := Layout.oTop) (l := 192) (.inl ⟨Nat.le_refl _, by
    rw [oTop_eq, oDigits_eq]; omega_using []⟩) r hr
  refine ⟨?_, hd.symm⟩
  have sub : ∀ {o l : Nat}, o + l ≤ 65536 → Region.Sub ⟨at' (scrB σ) o, l⟩ (SCR σ) := fun h => Scr.sub _ h
  simp only [changes, laneTails, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hr
  rcases hr with ((e | e) | ⟨k, hk, e | e⟩) | (e | e | e | e | e) <;> subst e
  · exact Region.sub_prefix (by simp only [workUsed, scratchLen]; omega_using [])
  · exact sub (by simp only [Layout.oVars, Layout.frameLen]; omega_using [])
  · exact sub (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega_using [hk, hn])
  · exact sub (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega_using [hk, hn])
  · exact sub (by rw [oDigits_eq]; omega_using [])
  · exact sub (by simp only [Layout.oN, Layout.nodeSlots]; omega_using [])
  · exact sub (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots]; omega_using [])
  · exact sub (by rw [oMsg_eq]; omega_using [])
  · exact sub (by simp only [Layout.oFidx]; omega_using [])

theorem changes_free {p : Params} (hn : p.n ≤ 32) {σ : State} : ∀ r ∈ changes p (scrB σ), Free p σ r :=
  fun r hr => .inl (changes_in hn r hr)

theorem addr_toNat (a : BitVec 32) : (State.addr a).toNat = a.toNat := by
  simp only [State.addr, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (by decide))

/-- A part of `sig`, at `sig + off`. -/
theorem part_addr {p : Params} {σ : State} (hK : SG p σ) {off l : Nat} (hl : off + l ≤ p.sigLen) (hl0 : 0 < l) :
    State.addr (sigB σ + BitVec.ofNat 32 off) = at' (sigB σ) off :=
  addr_at' (by have := hK.f_sig; omega_using [this, hl, hl0])

/-- The regions of a call writing `l` bytes at `sig + off`. -/
abbrev callW (σ : State) (off l : Nat) : List Region :=
  [SCR σ, ⟨at' (sigB σ) off, l⟩]

theorem call_covers {p : Params} {σ t : State} (hK : SG p σ) (hc : Ctx p σ t) {off l : Nat}
    (hl : off + l ≤ p.sigLen) :
    Covers ([] ++ callW σ off l) (t.rd ++ t.wr) ∧ Covers (callW σ off l) t.wr := by
  have hw : Covers (callW σ off l) t.wr := by
    rw [hc.wr, hK.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), 0, by simp, by simp⟩
    · exact ⟨_, List.mem_cons_self .., off, rfl, hl⟩
  exact ⟨by rw [List.nil_append]; exact Covers.right hw, hw⟩

/-- The `Regions` of a call writing `l` bytes at `sig + off`, from the state `u` of `Ctx`. -/
theorem call_regions {p : Params} {σ u : State} (hK : SG p σ) {off l : Nat}
    (hl : off + l ≤ p.sigLen) (hl0 : 0 < l) {o : Reg} (h0 : u.gpr .r0 = scrB σ)
    (ho : u.gpr o = sigB σ + BitVec.ofNat 32 off) (hor : o ∉ linkRegs) :
    Proof.SlhDsa.Arm.Regions (u.callEntry.withRegions [] (callW σ off l))
      ((u.callEntry.withRegions [] (callW σ off l)).gpr .r0) []
      ⟨State.addr ((u.callEntry.withRegions [] (callW σ off l)).gpr o), l⟩ := by
  have hg : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [] (callW σ off l)).gpr r = u.gpr r :=
    fun r h => by rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  have hf := hK.f_sig
  have hS := hK.f_scr
  rw [hg .r0 (by decide), hg o hor, h0, ho, part_addr hK hl hl0]
  refine ⟨rfl, rfl, hS, ?_, ?_, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  · show (State.addr (sigB σ) + BitVec.ofNat 64 off).toNat + l ≤ 2 ^ 32
    have ha := addr_toNat (sigB σ)
    have hs := (sigB σ).isLt
    rw [BitVec.toNat_add, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega_using [hl, hf, hs]),
      Nat.mod_eq_of_lt (by omega_using [hl, hf, hs])]
    omega_using [hl, hf]
  · exact (hK.sig_scr.sub_left (Offset.sub_base _ hl)).sub_right (Region.sub_prefix (by
      rw [oSigTmp_eq, scratchLen_eq]; omega_using []))

theorem callView_gpr (u : State) (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (u.callEntry.withRegions rd wr).gpr r = u.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ h]

theorem Ctx.skAt {p : Params} {σ t : State} (hc : Ctx p σ t) : SkAt p t.mem (scrB σ) (chunk (skB p σ) p.n 0) :=
  hc.keys 0 (by decide)

section
variable {p : Params} {σ u : State}

theorem xmss_pre (hK : SG p σ) (hc : Ctx p σ u) (h0 : u.gpr .r0 = scrB σ) (h1 : (u.gpr .r1).toNat < 2 ^ 31)
    {off : Nat} (h2 : u.gpr .r2 = sigB σ + BitVec.ofNat 32 off) (hoff : off + p.xmssSigLen ≤ p.sigLen)
    (hxp : 0 < p.xmssSigLen) {pkSeed a16 : List Byte} (henv : Env p u.mem (scrB σ) pkSeed a16) :
    (xmssContract p).pre (u.callEntry.withRegions [] (callW σ off p.xmssSigLen)) ∧
      Covers ([] ++ callW σ off p.xmssSigLen) (u.rd ++ u.wr) ∧ Covers (callW σ off p.xmssSigLen) u.wr :=
  ⟨⟨call_regions hK hoff hxp h0 h2 (by decide), ⟨pkSeed, a16, by
      rw [State.withRegions_mem, State.callEntry_mem, callView_gpr _ _ _ (by decide), h0]; exact henv⟩,
      by rw [callView_gpr _ _ _ (by decide)]; exact h1⟩, call_covers hK hc hoff⟩

theorem fors_pre (hK : SG p σ) (hc : Ctx p σ u) (h0 : u.gpr .r0 = scrB σ)
    {off : Nat} (h1 : u.gpr .r1 = sigB σ + BitVec.ofNat 32 off) (hoff : off + p.forsSigLen ≤ p.sigLen)
    (hfp : 0 < p.forsSigLen) {pkSeed a16 : List Byte} (henv : Env p u.mem (scrB σ) pkSeed a16) :
    (forsContract p).pre (u.callEntry.withRegions [] (callW σ off p.forsSigLen)) ∧
      Covers ([] ++ callW σ off p.forsSigLen) (u.rd ++ u.wr) ∧ Covers (callW σ off p.forsSigLen) u.wr :=
  ⟨⟨call_regions hK hoff hfp h0 h1 (by decide), ⟨pkSeed, a16, by
      rw [State.withRegions_mem, State.callEntry_mem, callView_gpr _ _ _ (by decide), h0]; exact henv⟩⟩,
    call_covers hK hc hoff⟩

/-- A call's frame within what `Ctx` allows. -/
theorem call_free (hn : p.n ≤ 32) {off l : Nat} (hoff : off + l ≤ p.sigLen) :
    ∀ r ∈ changes p (scrB σ) ++ [⟨at' (sigB σ) off, l⟩], Free p σ r := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · exact changes_free hn r hr
  · simp only [List.mem_singleton] at hr; subst hr
    exact .inr (.inl (Offset.sub_base _ hoff))

/-- The call of `xmssTree`, for any implementation verified against its contract. -/
theorem xmssCall_ok (hn : p.n ≤ 32) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    (hK : SG p σ) (hc : Ctx p σ u) (h0 : u.gpr .r0 = scrB σ) (h1 : (u.gpr .r1).toNat < 2 ^ 31)
    {off : Nat} (h2 : u.gpr .r2 = sigB σ + BitVec.ofNat 32 off) (hoff : off + p.xmssSigLen ≤ p.sigLen)
    (hxp : 0 < p.xmssSigLen) {pkSeed a16 : List Byte} (henv : Env p u.mem (scrB σ) pkSeed a16) {Q : State → Prop}
    (k : ∀ s', Ctx p σ s' → (∀ r ∈ preserved, r ≠ .lr → s'.gpr r = u.gpr r) →
      Env p s'.mem (scrB σ) pkSeed a16 →
      bytesAt s'.mem (at' (scrB σ) Layout.oMsg) p.n = xmssNode p (chunk (skB p σ) p.n 0) 0 p.hp pkSeed (treeAdrs a16) →
      ((u.gpr .r1).toNat < 2 ^ p.hp → bytesAt s'.mem (at' (sigB σ) off) p.xmssSigLen =
        xmssSign p (bytesAt u.mem (at' (scrB σ) Layout.oMsg) p.n) (chunk (skB p σ) p.n 0) (u.gpr .r1).toNat pkSeed
          (treeAdrs a16)) →
      Frame (changes p (scrB σ) ++ [⟨at' (sigB σ) off, p.xmssSigLen⟩]) u.mem s'.mem → Q s') :
    WP isa (.call f.xmssName (Impl.SlhDsa.Arm.Shake.xmssCode p f)) u Q := by
  obtain ⟨hpre, hcv, hcw⟩ := xmss_pre hK hc h0 h1 h2 hoff hxp henv
  refine WP.callCalls hx.1 hpre hcv hcw (fun s' hrd hwr hsp _ hpres _ hpost => ?_) hxn
  simp only [xmssContract, State.withRegions_mem, State.callEntry_mem] at hpost
  rw [callView_gpr _ _ _ (show Reg.r0 ∉ linkRegs by decide), callView_gpr _ _ _ (show Reg.r1 ∉ linkRegs by decide),
    callView_gpr _ _ _ (show Reg.r2 ∉ linkRegs by decide), h0, h2, part_addr hK hoff hxp] at hpost
  obtain ⟨he, hroot, hsig, hF⟩ := hpost _ _ _ henv hc.skAt
  exact k s' (hc.of_frame hn hK hrd hwr hsp (hpres _ (by decide) (by decide)) (hpres _ (by decide) (by decide)) hF
    (call_free hn hoff)) hpres he hroot hsig hF

/-- The call of `forsSign`, for any implementation verified against its contract. -/
theorem forsCall_ok (hn : p.n ≤ 32) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode p f) (forsContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.forsCode p f).noFrames = true)
    (hK : SG p σ) (hc : Ctx p σ u) (h0 : u.gpr .r0 = scrB σ)
    {off : Nat} (h1 : u.gpr .r1 = sigB σ + BitVec.ofNat 32 off) (hoff : off + p.forsSigLen ≤ p.sigLen)
    (hfp : 0 < p.forsSigLen) {pkSeed a16 : List Byte} (henv : Env p u.mem (scrB σ) pkSeed a16) {Q : State → Prop}
    (k : ∀ s', Ctx p σ s' → (∀ r ∈ preserved, r ≠ .lr → s'.gpr r = u.gpr r) →
      Env p s'.mem (scrB σ) pkSeed a16 →
      bytesAt s'.mem (at' (sigB σ) off) p.forsSigLen =
        forsSign p (mdAt p u.mem (scrB σ)) (chunk (skB p σ) p.n 0) pkSeed (forsAdrs a16 (u.gpr .r2).toNat) →
      bytesAt s'.mem (at' (scrB σ) Layout.oMsg) p.n =
        forsPkFromSig p (forsSign p (mdAt p u.mem (scrB σ)) (chunk (skB p σ) p.n 0) pkSeed
          (forsAdrs a16 (u.gpr .r2).toNat)) (mdAt p u.mem (scrB σ)) pkSeed (forsAdrs a16 (u.gpr .r2).toNat) →
      Frame (changes p (scrB σ) ++ [⟨at' (sigB σ) off, p.forsSigLen⟩]) u.mem s'.mem → Q s') :
    WP isa (.call f.forsName (Impl.SlhDsa.Arm.Shake.forsCode p f)) u Q := by
  obtain ⟨hpre, hcv, hcw⟩ := fors_pre hK hc h0 h1 hoff hfp henv
  refine WP.callCalls hx.1 hpre hcv hcw (fun s' hrd hwr hsp _ hpres _ hpost => ?_) hxn
  simp only [forsContract, State.withRegions_mem, State.callEntry_mem] at hpost
  rw [callView_gpr _ _ _ (show Reg.r0 ∉ linkRegs by decide), callView_gpr _ _ _ (show Reg.r1 ∉ linkRegs by decide),
    callView_gpr _ _ _ (show Reg.r2 ∉ linkRegs by decide), h0, h1, part_addr hK hoff hfp] at hpost
  obtain ⟨he, hsig, hpk, hF⟩ := hpost _ _ _ henv hc.skAt
  exact k s' (hc.of_frame hn hK hrd hwr hsp (hpres _ (by decide) (by decide)) (hpres _ (by decide) (by decide)) hF
    (call_free hn hoff)) hpres he hsig hpk hF

end

end VG.Proof.SlhDsa.Arm.Sign
