module

-- separate module: the block after the digest and FORS's call, rebuilt only when forsPk's contract or the lanes' blocks change

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTopCtx
public import VerifiedGarbage.Proof.SlhDsa.Arm.SignIdx
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `verify`: FORS

The block after the digest: `PK.seed` to the lanes, the digest's indices
(`idx_tree` in `r8:r7`, `idx_leaf` in `r9`), layer 0's tree address in the
lanes, and `forsPk`'s arguments (`fblock_ok`, to `FPre`); the call of
`forsPk`, for any implementation verified against its contract
(`fors_ok`), which leaves FORS's public key `pkF` at `oMsg` (`FP`); and the
free regions the callees write (`changes_free`). What a call of a function
of verification on `scratch` and a part of the signature needs
(`part_ok`, `call_pre`). The SHAKE and SHA2 parameter sets share it (`VS`).
As AArch64's (`Proof/SlhDsa/AArch64/VerifyTopFors.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyTop

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa (layerTree treeAdrs forsAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.Arm (at' scratchLen changes laneTails Env forsPkContract mdAt workUsed famOf)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.Sign (msgA msgL ctxA ctxL scrB SCR ARGS STK PROT pairOf)

/-! ## The parameter sets -/

/-- What verification's proofs need of a parameter set. -/
structure VS (p : Params) : Prop where
  vp : VPar p
  tb33 : 33 ≤ p.h - p.hp
  tb64 : p.h - p.hp < 64

theorem VS.ip {p : Params} (h : VS p) : Sign.IP p := ⟨h.vp, h.tb33, h.tb64⟩

theorem VS.nv {p : Params} (h : VS p) : NOk p.n := h.vp.n

/-- The parameter sets on ARMv7. -/
theorem vs_of {p : Params} (hp : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s) : VS p := by
  have hv : VPar p := by
    rcases hp with rfl | rfl | rfl | rfl
    · exact X86_64.VerifyTop.S6.par (.inl rfl)
    · exact X86_64.VerifyTop.S6.par (.inr (.inl rfl))
    · exact X86_64.VerifyTop.S6.par (.inr (.inr (.inr (.inr (.inl rfl)))))
    · exact ⟨by decide, .inr rfl, rfl, by unfold X86_64.ForsCT.P6; decide, ⟨by decide, .inr rfl, by decide,
        by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide⟩
  refine ⟨hv, ?_, ?_⟩ <;> rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem enc_n {n : Nat} (hn : NOk n) : encodable (BitVec.ofNat 32 n) = true := by
  rcases hn with rfl | rfl | rfl <;> decide

/-! ## Free regions -/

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

theorem changes_free {p : Params} (hn : p.n ≤ 32) {σ : State} : ∀ r ∈ changes p (scrB σ), Free σ r :=
  fun r hr => .inl (changes_in hn r hr)

/-- A region of the lanes' `PK.seed` or addresses is free. -/
theorem lane_free {o l : Nat} (h₁ : Layout.oA ≤ o) (h₂ : o + l ≤ 65536) (σ : State) : Free σ ⟨at' (scrB σ) o, l⟩ :=
  .inl ⟨Scr.sub _ h₂, Offset.disjoint _ (by rw [oA_eq, oTop_eq] at *; omega_using [h₁]) (by omega_using [h₂])
    (by rw [oTop_eq]; omega_using [])⟩

theorem seed_free {n : Nat} (hn : n ≤ 32) (σ : State) : ∀ r ∈ seedRegions n (scrB σ), Free σ r := by
  intro r hr
  simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨k, hk, rfl | rfl⟩ := hr
  · exact lane_free (by rw [laneA_eq, oA_eq]; omega_using []) (by rw [laneA_eq]; omega_using [hn, hk]) σ
  · exact lane_free (by rw [laneB_eq, oA_eq]; omega_using []) (by rw [laneB_eq]; omega_using [hn, hk]) σ

theorem adrs_free {n : Nat} (hn : n ≤ 32) (σ : State) : ∀ r ∈ adrsRegions n (scrB σ), Free σ r := by
  intro r hr
  simp only [adrsRegions, List.mem_flatMap, List.mem_range, List.mem_map] at hr
  obtain ⟨k, hk, b, hb, rfl⟩ := hr
  have := laneAdrs_lt (b := b) hn hk hb
  have h1 : Layout.oA ≤ laneAdrs n k b := by
    simp only [laneAdrs, laneA_eq, laneB_eq, oA_eq]; split <;> omega_using []
  exact lane_free h1 (by omega_using [this]) σ

/-! ## The block after the digest -/

/-- The block after the digest. -/
abbrev fblock (p : Params) : Prog isa := Impl.SlhDsa.Arm.Shake.forsArgs p

/-- What holds at `forsPk`'s call. -/
structure FPre (p : Params) (σ u : State) : Prop where
  ctx : Ctx p σ u
  env : Env p u.mem (scrB σ) (PKs p σ) (layerTree 0 (Tv p σ))
  r0 : u.gpr .r0 = scrB σ
  r1 : u.gpr .r1 = sigV σ + BitVec.ofNat 32 p.n
  r2 : u.gpr .r2 = BitVec.ofNat 32 (Iv p σ)
  pair : pairOf u = Tv p σ
  r9 : u.gpr .r9 = BitVec.ofNat 32 (Iv p σ)
  r10 : u.gpr .r10 = sigV σ
  dig : bytesAt u.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ

theorem Iv_lt {p : Params} (hp : VPar p) (σ : State) : Iv p σ < 2 ^ p.hp := by
  simp only [Iv, splitDigest, hp.hd]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem Tv_lt {p : Params} (hp : VS p) (σ : State) : Tv p σ < 2 ^ 64 := by
  have h1 := hp.vp.tb'; have h2 := hp.tb64; simp only [Tv, splitDigest]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (by omega_using [h1, h2]))

theorem Iv_val {p : Params} (hp : VPar p) (σ : State) : (BitVec.ofNat 32 (Iv p σ)).toNat = Iv p σ := by
  have h1 := Iv_lt hp σ
  have h2 : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h1, h2])]

/-- `PK.seed` at `oPkSeed`, as `Ctx` has it. -/
theorem Ctx.pks {p : Params} {σ t : State} (hc : Ctx p σ t) :
    bytesAt t.mem (at' (scrB σ) Layout.oPkSeed) p.n = PKs p σ := by
  have h := hc.keys 0 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, at', BitVec.add_zero] at h
  exact h

/-- What `thash4` needs at `oMid` with `PK.seed`, in the state `t` of the
entry `σ`: what the digest's block leaves (SHA2's computes it). -/
abbrev MidV (p : Params) (σ t : State) : Prop :=
  (famOf p).Mid (bytesAt t.mem (at' (scrB σ) Layout.oMid) 32) (PKs p σ)

theorem fblock_ok {p : Params} (hp : VS p) {σ t : State} (hK : VG p σ) (hc : Ctx p σ t) (hr : HRegs σ t)
    (hD : bytesAt t.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ) (hM : MidV p σ t) :
    WP isa (fblock p) t (FPre p σ) := by
  have hn := hp.nv
  have hn32 := hn.le
  have hm := hp.vp.m64
  have hS := hc.scr hK
  have sD : ∀ r, (r ∈ seedRegions p.n (scrB σ) ∨ r ∈ adrsRegions p.n (scrB σ)) →
      Region.Disjoint ⟨at' (scrB σ) Layout.oDigest, p.m⟩ r := fun r h => by
    rcases h with h | h
    · exact seedRegions_disj hn32 _ (by rw [oDigest_eq, oA_eq]; omega_using [hm]) r h
    · exact adrsRegions_disj hn32 _ (by rw [oDigest_eq, oA_eq]; omega_using [hm]) r h
  simp only [fblock, Impl.SlhDsa.Arm.Shake.forsArgs]
  refine WP.seq (WP.mono (seedLanes_ok hn hS) fun s₁ i₁ => ?_)
  have hS₁ : Scr s₁ (scrB σ) := hS.kp (i₁.gpr _ (by decide) (by decide) (by decide) (by decide)) i₁.keep
  refine WP.seq ?_
  refine Sign.parseIdx_ok hp.ip hS₁ fun s₂ o₂ e₂ e₉ => ?_
  rw [bytesAt_frame i₁.frame (fun r hr => sD r (.inl hr)) (by omega_using [hm]), hD] at e₂ e₉
  refine wp_mov (eval_imm (by decide)) fun s₃ u₃ => WP.block_nil ?_
  have hS₃ : Scr s₃ (scrB σ) := hS₁.keep (by rw [u₃.other _ (by decide), o₂.gpr _ (by decide)])
    ((o₂.keep).trans (upd_keep u₃))
  refine WP.seq (WP.mono (treeLanes_ok hn (by decide) (by decide) (by decide) hS₃) fun s₄ k₄ => ?_)
  refine wp_movr fun s₅ u₅ => wp_dp (eval_imm (enc_n hn)) fun s₆ u₆ => wp_movr fun s₇ u₇ => WP.block_nil ?_
  -- registers along the way
  have g₂ : ∀ r, r ∉ [Reg.r0, .r1, .r2, .r7, .r8, .r9] → r ≠ .r12 → s₂.gpr r = t.gpr r := fun r h h12 => by
    rw [o₂.gpr r (fun hm => h (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with rfl | rfl | rfl | rfl <;> simp)), i₁.gpr r (fun e => h (by rw [e]; decide))
      (fun e => h (by rw [e]; decide)) (fun e => h (by rw [e]; decide)) h12]
  have g₄ : ∀ r, r ∉ [Reg.r0, .r1, .r2, .r3, .r12, .lr] → s₄.gpr r = s₃.gpr r := fun r h =>
    k₄.gpr r (fun e => h (by rw [e]; decide)) (fun e => h (by rw [e]; decide)) (fun e => h (by rw [e]; decide))
      (fun e => h (by rw [e]; decide)) (fun e => h (by rw [e]; decide)) (fun e => h (by rw [e]; decide))
  have g₇ : ∀ r, r ∉ [Reg.r0, .r1, .r2] → s₇.gpr r = s₄.gpr r := fun r h => by
    rw [u₇.other r (fun e => h (by rw [e]; decide)), u₆.other r (fun e => h (by rw [e]; decide)),
      u₅.other r (fun e => h (by rw [e]; decide))]
  have h7 : s₇.gpr .r7 = s₂.gpr .r7 := by rw [g₇ _ (by decide), g₄ _ (by decide), u₃.other _ (by decide)]
  have h8 : s₇.gpr .r8 = s₂.gpr .r8 := by rw [g₇ _ (by decide), g₄ _ (by decide), u₃.other _ (by decide)]
  have h9 : s₄.gpr .r9 = s₂.gpr .r9 := by rw [g₄ _ (by decide), u₃.other _ (by decide)]
  have h4 : s₄.gpr .r4 = scrB σ := by rw [g₄ _ (by decide), u₃.other _ (by decide), g₂ _ (by decide) (by decide), hc.r4]
  have h10 : s₄.gpr .r10 = sigV σ := by
    rw [g₄ _ (by decide), u₃.other _ (by decide), g₂ _ (by decide) (by decide), hr.r10]
  have e9 : s₂.gpr .r9 = BitVec.ofNat 32 (Iv p σ) := by
    apply BitVec.eq_of_toNat_eq; rw [e₉, Iv_val hp.vp]
  have e6 : s₃.gpr .r6 = 0 := u₃.gpr
  have hm₃ : s₃.mem = s₁.mem := by rw [u₃.mem, o₂.mem]
  have hm₇ : s₇.mem = s₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
  have k₇ : Kp t s₇ := i₁.keep.trans ((Kp.of (o₂.keep.trans (upd_keep u₃))).trans (k₄.keep.trans
    (Kp.of ((upd_keep u₅).trans ((upd_keep u₆).trans (upd_keep u₇))))))
  have c₁ : Ctx p σ s₁ := hc.of_frame hn32 hK i₁.keep.rd i₁.keep.wr i₁.keep.sp
    (i₁.gpr _ (by decide) (by decide) (by decide) (by decide))
    i₁.frame (seed_free hn32 σ)
  have c₇ : Ctx p σ s₇ := by
    refine c₁.of_frame hn32 hK (by rw [k₇.rd, i₁.keep.rd]) (by rw [k₇.wr, i₁.keep.wr]) (by rw [k₇.sp, i₁.keep.sp])
      (by rw [g₇ _ (by decide), h4, ← hS₁.r4]) (by rw [hm₇, ← hm₃]; exact k₄.frame) (adrs_free hn32 σ)
  refine ⟨c₇, ?_, by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, h4],
    by rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), h10]; rfl, by rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), h9, e9],
    by simp only [pairOf]; rw [h7, h8]; exact e₂,
    by rw [g₇ _ (by decide), h9, e9], by rw [g₇ _ (by decide), h10], ?_⟩
  · rw [hm₇]
    refine env_of hn (m₁ := s₃.mem) (fun k hk => ?_) ?_ k₄.frame (fun k hk b hb => ?_)
    · rw [hm₃, (i₁.lanes k hk).1, (i₁.lanes k hk).2, hc.pks]; exact ⟨rfl, rfl⟩
    · rw [hm₃, bytesAt_frame i₁.frame (seedRegions_disj hn32 _ (by simp only [Layout.oMid, oA_eq]; omega_using []))
        (by decide)]
      exact hM
    · rw [k₄.lanes k hk b hb, e6, u₃.other _ (by decide), u₃.other _ (by decide)]
      show layerTree 0 (pairOf s₂) = _
      rw [e₂]
  · rw [hm₇, bytesAt_frame k₄.frame (fun r hr => sD r (.inr hr)) (by omega_using [hm]), hm₃,
      bytesAt_frame i₁.frame (fun r hr => sD r (.inl hr)) (by omega_using [hm]), hD]

/-! ## Calls of verification's functions -/

theorem empty_disj (S : Addr) (r : Region) : Region.Disjoint ⟨S, 0⟩ r := fun _ h _ => by
  simp [Region.Contains] at h

theorem addr_toNat (a : BitVec 32) : (State.addr a).toNat = a.toNat := by
  simp only [State.addr, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (by decide))

/-- The writable regions of a callee on `scratch`. -/
abbrev wrs (σ : State) : List Region := [⟨State.addr (scrB σ), scratchLen⟩, ⟨State.addr (scrB σ), 0⟩]

/-- A part of the signature, as the read-only region of a callee on `scratch`. -/
theorem part_ok {p : Params} {σ u : State} (hK : VG p σ) (hc : Ctx p σ u) (hsl : sigL σ = p.sigLen)
    {off l : Nat} (hl : off + l ≤ p.sigLen) (hl0 : 0 < l) :
    Covers ([⟨at' (sigV σ) off, l⟩] ++ wrs σ) (u.rd ++ u.wr) ∧ Covers (wrs σ) u.wr ∧
      (at' (sigV σ) off).toNat + l ≤ 2 ^ 32 ∧
      Region.Disjoint ⟨at' (sigV σ) off, l⟩ ⟨State.addr (scrB σ), scratchLen⟩ ∧
      State.addr (sigV σ + BitVec.ofNat 32 off) = at' (sigV σ) off ∧
      (STK σ).Disjoint ⟨at' (sigV σ) off, l⟩ := by
  have hf := hK.f_sig
  rw [hsl] at hf
  have hw : Covers (wrs σ) u.wr := by
    rw [hc.wr, hK.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., 0, by simp, by simp⟩
    · exact ⟨_, List.mem_cons_self .., 0, by simp, by simp only [scratchLen]; omega_using []⟩
  have hsub : Region.Sub ⟨at' (sigV σ) off, l⟩ (SIGV σ) := Offset.sub_base _ (by rw [hsl]; exact hl)
  refine ⟨?_, hw, ?_, hK.sig_scr.sub_left hsub, addr_at' (by omega_using [hf, hl, hl0]), hK.stk_sig.sub_right hsub⟩
  · refine Covers.of_sub fun r hr => ?_
    rw [hc.rd, hc.wr, hK.rd, hK.wr]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨SIGV σ, by simp, off, rfl, by show off + l ≤ sigL σ; rw [hsl]; omega_using [hl]⟩
    · exact ⟨SCR σ, by simp, 0, by simp, by simp⟩
    · exact ⟨SCR σ, by simp, 0, by simp, by simp only [scratchLen]; omega_using []⟩
  · rw [← addr_at' (by omega_using [hf, hl, hl0]), addr_toNat, toNat_lea (by omega_using [hf, hl, hl0])]
    omega_using [hf, hl]

/-- A callee's `Regions`, on `scratch` and a part of the signature, from the
state `u` of the call: its first argument `scratch`, its signature's
argument `a`. -/
theorem regions_of {p : Params} {σ u : State} (hK : VG p σ) (hc : Ctx p σ u) (hsl : sigL σ = p.sigLen)
    {off l : Nat} (hl : off + l ≤ p.sigLen) (hl0 : 0 < l) {a : BitVec 32} (ha : a = sigV σ + BitVec.ofNat 32 off) :
    Proof.SlhDsa.Arm.Regions (u.callEntry.withRegions [⟨at' (sigV σ) off, l⟩] (wrs σ)) (scrB σ)
      [⟨State.addr a, l⟩] ⟨State.addr (scrB σ), 0⟩ := by
  obtain ⟨-, -, hfo, hdo, hao, -⟩ := part_ok hK hc hsl hl hl0
  have fS := hK.f_scr
  simp only [scratchLen] at fS
  have hof : (State.addr (scrB σ)).toNat + 0 ≤ 2 ^ 32 := by rw [addr_toNat]; omega_using [fS]
  refine ⟨by rw [State.withRegions_rd, ha, hao], rfl, hK.f_scr, hof, empty_disj _ _, fun r hr => ?_, fun r hr => ?_⟩ <;>
    (simp only [List.mem_singleton] at hr; subst hr; rw [ha, hao])
  · exact hfo
  · exact hdo

/-! ## The call of `forsPk` -/

theorem fsl_le {p : Params} (hp : VPar p) : p.n + p.forsSigLen ≤ p.sigLen := by
  have := hp.sigLen; omega_using [this]

/-- The call of `forsPk`: its precondition, narrowed to its part of the
signature and `scratch`. -/
theorem fors_pre {p : Params} (hp : VS p) {σ u : State} (hK : VG p σ) (hsl : sigL σ = p.sigLen)
    (hu : FPre p σ u) :
    (forsPkContract p).pre (u.callEntry.withRegions [⟨at' (sigV σ) p.n, p.forsSigLen⟩] (wrs σ)) ∧
      Covers ([⟨at' (sigV σ) p.n, p.forsSigLen⟩] ++ wrs σ) (u.rd ++ u.wr) ∧ Covers (wrs σ) u.wr := by
  have hg : ∀ r, r ∉ linkRegs → (u.callEntry.withRegions [⟨at' (sigV σ) p.n, p.forsSigLen⟩] (wrs σ)).gpr r =
      u.gpr r := fun r h => by rw [State.withRegions_gpr, State.callEntry_gpr _ h]
  obtain ⟨hcv, hcw, -⟩ := part_ok hK hu.ctx hsl (fsl_le hp.vp) hp.vp.fpos
  refine ⟨⟨?_, ⟨_, _, by rw [State.withRegions_mem, State.callEntry_mem, hg _ (by decide), hu.r0]; exact hu.env⟩⟩,
    hcv, hcw⟩
  rw [hg _ (by decide), hu.r0]
  exact regions_of hK hu.ctx hsl (fsl_le hp.vp) hp.vp.fpos (by rw [hg _ (by decide), hu.r1])

/-- FORS's signature, at the call of `forsPk`. -/
theorem fors_sig {p : Params} (hp : VS p) {σ u : State} (hK : VG p σ) (hsl : sigL σ = p.sigLen)
    (hu : FPre p σ u) : bytesAt u.mem (State.addr (u.gpr .r1)) p.forsSigLen = sigF p σ := by
  have hsl31 := hp.vp.fsl
  obtain ⟨-, -, -, hdo, hao, hst⟩ := part_ok hK hu.ctx hsl (fsl_le hp.vp) hp.vp.fpos
  rw [hu.r1, hao, hu.ctx.bytes_out (by omega_using [hsl31]) hdo hst.symm]

/-- The message digest `md`, at the call of `forsPk`. -/
theorem fors_md {p : Params} (hp : VS p) {σ u : State} (hu : FPre p σ u) :
    mdAt p u.mem (scrB σ) = (splitDigest p (Dv p σ)).1 := by
  have h1 := hp.vp.m; have h2 := hp.vp.ti7
  simp only [mdAt, splitDigest]
  rw [← hu.dig, bytesAt_take _ _ (by omega_using [h1, h2])]

/-- After `forsPk`. -/
structure FP (p : Params) (σ s' : State) : Prop where
  ctx : Ctx p σ s'
  pair : pairOf s' = Tv p σ
  r9 : s'.gpr .r9 = BitVec.ofNat 32 (Iv p σ)
  r10 : s'.gpr .r10 = sigV σ
  msg : bytesAt s'.mem (at' (scrB σ) Layout.oMsg) p.n = pkF p σ
  env : ∃ a16, Env p s'.mem (scrB σ) (PKs p σ) a16

/-- The call of `forsPk`, for any implementation verified against its contract. -/
theorem fors_ok {p : Params} (hp : VS p) {c : Prog isa} (hv : Verified Arm.target c (forsPkContract p))
    (hcn : c.noFrames = true) (fn : String) {σ u : State} (hK : VG p σ) (hsl : sigL σ = p.sigLen)
    (hu : FPre p σ u) : WP isa (.call fn c) u (FP p σ) := by
  have hn32 := hp.nv.le
  obtain ⟨hpre, hcv, hcw⟩ := fors_pre hp hK hsl hu
  refine WP.callCalls hv.1 hpre hcv hcw (fun s' hrd hwr hsp _ hpres _ hpost => ?_) hcn
  simp only [forsPkContract, State.withRegions_mem, State.callEntry_mem, State.withRegions_gpr] at hpost
  rw [State.callEntry_gpr u (r := .r0) (by decide), State.callEntry_gpr u (r := .r1) (by decide),
    State.callEntry_gpr u (r := .r2) (by decide), hu.r0] at hpost
  obtain ⟨he, hpk, hF⟩ := hpost _ _ hu.env
  rw [fors_sig hp hK hsl hu, fors_md hp hu, hu.r2, Iv_val hp.vp] at hpk
  have g : ∀ r ∈ [Reg.r4, .r7, .r8, .r9, .r10], s'.gpr r = u.gpr r := fun r hr =>
    hpres r (by revert r; decide) (by revert r; decide)
  refine ⟨hu.ctx.of_frame hn32 hK hrd hwr hsp (g .r4 (by decide)) hF (changes_free hn32),
    by simp only [pairOf]; rw [g .r7 (by decide), g .r8 (by decide)]; exact hu.pair,
    by rw [g .r9 (by decide), hu.r9], by rw [g .r10 (by decide), hu.r10], hpk, ⟨_, he⟩⟩

end VG.Proof.SlhDsa.Arm.VerifyTop
