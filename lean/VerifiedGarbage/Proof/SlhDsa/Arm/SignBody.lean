module

-- separate module: the body's correctness for any hashes, which SHA2 signing will share through SignCT

public import VerifiedGarbage.Proof.SlhDsa.Arm.SignLoop
public import VerifiedGarbage.Proof.SlhDsa.Arm.SignPro
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `sign`: the body

The block after the hashes: `PK.seed` to the lanes, the digest's indices
and layer 0's tree address in the lanes, and FORS's arguments (`fblock_ok`);
the call of FORS (`fors_ok`); the hypertree's first signature's place and
layer (`init_wp`); then the body as a whole (`bodyWith_ok`), for any hashes
`hR` and `hD` that write `R` and the digest keeping `Ctx`: `slh_sign_internal`
of the formatted message to `sig` (`SignTopSpec.signInternal_eq`), and 1. The
SHAKE body (`body_ok`) with the hashes of `SignHash`. As AArch64's
(`Proof/SlhDsa/AArch64/SignBody.lean`); the SHA2 body (`Impl/SlhDsa/Arm/Sha2.lean`)
is `signBodyWith` with SHA-256's hashes.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sign

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout mov addI)
open VG.Proof.SlhDsa (layerTree treeAdrs forsAdrs)
open VG.Proof.SlhDsa.Arm (at' scratchLen changes Env xmssContract forsContract mdAt famOf)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.X86_64.SignTop (hsFold hsSig)

/-- The digest's indices. -/
abbrev Tv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.1
abbrev Iv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.2

theorem LP.of {p : Params} (vp : VPar p) : LP p :=
  ⟨vp.n, vp.hp1, vp.hp9, vp.d1, vp.d22, vp.xpos, vp.sigLen, vp.sigLt⟩

theorem enc_d {p : Params} (vp : VPar p) : encodable (BitVec.ofNat 32 p.d) = true :=
  enc_small (by have := vp.d22; omega_using [this])

theorem enc_n {p : Params} (vp : VPar p) : encodable (BitVec.ofNat 32 p.n) = true :=
  enc_small (by have := vp.n; omega_using [this])

/-- What `thash4` needs at `oMid` with `PK.seed`, in the state `t` of the
entry `σ`: what the digest's block leaves (SHA2's computes it). -/
abbrev MidS (p : Params) (σ t : State) : Prop :=
  (famOf p).Mid (bytesAt t.mem (at' (scrB σ) Layout.oMid) 32) (pk2 p σ)

/-- The block after the hashes. -/
abbrev fblock (p : Params) : Prog isa := Impl.SlhDsa.Arm.Shake.forsArgs p

/-- What holds at FORS's call. -/
structure FPre (p : Params) (σ u : State) : Prop where
  ctx : Ctx p σ u
  env : Env p u.mem (scrB σ) (pk2 p σ) (layerTree 0 (Tv p σ))
  r0 : u.gpr .r0 = scrB σ
  r1 : u.gpr .r1 = sigB σ + BitVec.ofNat 32 p.n
  r2 : (u.gpr .r2).toNat = Iv p σ
  pair : pairOf u = Tv p σ
  r9 : (u.gpr .r9).toNat = Iv p σ
  r10 : u.gpr .r10 = sigB σ
  r : bytesAt u.mem (State.addr (sigB σ)) p.n = Rv p σ
  dig : bytesAt u.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ

theorem seed_sub {p : Params} (hn : p.n ≤ 32) (σ : State) : ∀ r ∈ seedRegions p.n (scrB σ), Region.Sub r (SCR σ) := by
  intro r hr
  simp only [seedRegions, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨k, hk, rfl | rfl⟩ := hr
  · exact Scr.sub _ (by rw [laneA_eq]; omega_using [hk, hn])
  · exact Scr.sub _ (by rw [laneB_eq]; omega_using [hk, hn])

theorem seed_free {p : Params} (hn : p.n ≤ 32) (σ : State) : ∀ r ∈ seedRegions p.n (scrB σ), Free p σ r :=
  fun r hr => .inl ⟨seed_sub hn σ r hr,
    (seedRegions_disj hn _ (o := Layout.oTop) (l := 192) (by rw [oTop_eq, oA_eq]; omega_using []) r hr).symm⟩

section
variable {p : Params} {σ t : State}

/-- `R`, apart from the lanes. -/
theorem r_lanes (hK : SG p σ) {rs : List Region} (hs : ∀ r ∈ rs, Region.Sub r (SCR σ)) :
    ∀ r ∈ rs, Region.Disjoint ⟨State.addr (sigB σ), p.n⟩ r := fun r hr =>
  (hK.sig_scr.sub_left (Region.sub_prefix (n_sig p))).sub_right (hs r hr)

theorem fblock_ok (hp : IP p) (hK : SG p σ) (hc : Ctx p σ t) (hr : HRegs σ t)
    (hR : bytesAt t.mem (State.addr (sigB σ)) p.n = Rv p σ)
    (hD : bytesAt t.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ) (hM : MidS p σ t) :
    WP isa (fblock p) t (FPre p σ) := by
  have vp := hp.vp
  have hn := vp.n
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hm := vp.m64
  simp only [fblock, Impl.SlhDsa.Arm.Shake.forsArgs]
  refine WP.seq (WP.mono (seedLanes_ok hn (hc.scr hK)) fun s₁ i₁ => ?_)
  have c₁ : Ctx p σ s₁ := hc.of_frame hn32 hK i₁.keep.rd i₁.keep.wr i₁.keep.sp
    (i₁.gpr _ (by decide) (by decide) (by decide) (by decide))
    (i₁.gpr _ (by decide) (by decide) (by decide) (by decide)) i₁.frame (seed_free hn32 σ)
  have hD₁ : bytesAt s₁.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ := by
    rw [bytesAt_frame i₁.frame (seedRegions_disj hn32 _ (by rw [oDigest_eq, oA_eq]; omega_using [hm]))
      (by omega_using [hm]), hD]
  refine WP.seq ?_
  refine parseIdx_ok hp (c₁.scr hK) fun s₂ o₂ e₂ e₂' => ?_
  rw [hD₁] at e₂ e₂'
  refine wp_mov (eval_imm (by decide)) fun s₃ u₃ => WP.block_nil ?_
  have c₃ : Ctx p σ s₃ := c₁.of_regs (by rw [u₃.rd, o₂.keep.rd]) (by rw [u₃.wr, o₂.keep.wr])
    (by rw [u₃.sp, o₂.keep.sp]) (by rw [u₃.other _ (by decide), o₂.gpr _ (by decide)])
    (by rw [u₃.other _ (by decide), o₂.gpr _ (by decide)]) (by rw [u₃.mem, o₂.mem])
  refine WP.seq (WP.mono (treeLanes_ok hn (layer := .r6) (hi := .r8) (lo := .r7) (by decide) (by decide) (by decide)
    (c₃.scr hK)) fun s₄ t₄ => ?_)
  refine wp_movr fun s₅ u₅ => wp_dp (op := .add) (eval_imm (enc_n vp)) fun s₆ u₆ => wp_movr fun s₇ u₇ => WP.block_nil ?_
  have hm₇ : s₇.mem = s₄.mem := by rw [u₇.mem, u₆.mem, u₅.mem]
  have g : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .r12 → r ≠ .lr → s₇.gpr r = s₃.gpr r :=
    fun r h0 h1 h2 h3 h12 hl => by rw [u₇.other _ h2, u₆.other _ h1, u₅.other _ h0, t₄.gpr r h0 h1 h2 h3 h12 hl]
  have kk : Kp s₃ s₇ := t₄.keep.trans (Kp.of ((upd_keep u₅).trans ((upd_keep u₆).trans (upd_keep u₇))))
  have hm₃ : s₃.mem = s₁.mem := by rw [u₃.mem, o₂.mem]
  have hp₃ : pairOf s₃ = Tv p σ := by
    simp only [pairOf]; rw [u₃.other _ (by decide), u₃.other _ (by decide)]; exact e₂
  have hT : layerTree (s₃.gpr .r6).toNat ((s₃.gpr .r8).toNat * 2 ^ 32 + (s₃.gpr .r7).toNat) = layerTree 0 (Tv p σ) := by
    rw [u₃.gpr, ← pairOf, hp₃]; rfl
  rw [hT] at t₄
  -- the lanes' `PK.seed`
  have hpk : ∀ k < 4, bytesAt s₃.mem (at' (scrB σ) (Layout.laneA k)) p.n = pk2 p σ ∧
      bytesAt s₃.mem (at' (scrB σ) (Layout.laneB k)) p.n = pk2 p σ := fun k hk => by
    rw [hm₃, (i₁.lanes k hk).1, (i₁.lanes k hk).2, show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl,
      hc.keys 2 (by decide)]
    exact ⟨rfl, rfl⟩
  have low : ∀ {a : Addr} {l : Nat}, l ≤ 2 ^ 64 →
      (∀ r ∈ seedRegions p.n (scrB σ), Region.Disjoint ⟨a, l⟩ r) →
      (∀ r ∈ adrsRegions p.n (scrB σ), Region.Disjoint ⟨a, l⟩ r) →
      bytesAt s₇.mem a l = bytesAt t.mem a l := fun hl h₁ h₂ => by
    rw [hm₇, bytesAt_frame t₄.frame h₂ hl, hm₃, bytesAt_frame i₁.frame h₁ hl]
  refine ⟨c₃.of_frame hn32 hK kk.rd kk.wr kk.sp (g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by rw [hm₇]; exact t₄.frame)
      (adrs_free hn32 σ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm₇]
    refine env_of hn hpk ?_ t₄.frame t₄.lanes
    rw [hm₃, bytesAt_frame i₁.frame (seedRegions_disj hn32 _ (by simp only [Layout.oMid, oA_eq]; omega_using []))
      (by decide)]
    exact hM
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, t₄.gpr _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), c₃.r4]
  · rw [u₇.other _ (by decide), u₆.gpr]
    simp only [dpAp]
    rw [u₅.other _ (by decide), t₄.gpr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      u₃.other _ (by decide), o₂.gpr _ (by decide), i₁.gpr _ (by decide) (by decide) (by decide) (by decide), hr.r10]
  · rw [u₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), t₄.gpr _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), u₃.other _ (by decide)]
    exact e₂'
  · rw [show pairOf s₇ = pairOf s₃ by
      simp only [pairOf, g .r7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        g .r8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)], hp₃]
  · rw [g .r9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), u₃.other _ (by decide)]; exact e₂'
  · rw [g .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), u₃.other _ (by decide),
      o₂.gpr _ (by decide), i₁.gpr _ (by decide) (by decide) (by decide) (by decide), hr.r10]
  · rw [low (by omega_using [hn32]) (r_lanes hK (seed_sub hn32 σ)) (r_lanes hK (adrs_sub hn32 σ)), hR]
  · rw [low (by omega_using [hm]) (seedRegions_disj hn32 _ (by rw [oDigest_eq, oA_eq]; omega_using [hm]))
      (adrsRegions_disj hn32 _ (by rw [oDigest_eq, oA_eq]; omega_using [hm])), hD]

end

/-! ## FORS and the hypertree -/

/-- FORS's signature and public key, of the entry state `σ`. -/
abbrev sigFv (p : Params) (σ : State) : List Byte :=
  forsSign p (splitDigest p (Dv p σ)).1 (sk0 p σ) (pk2 p σ) (forsAdrs (layerTree 0 (Tv p σ)) (Iv p σ))
abbrev pkFv (p : Params) (σ : State) : List Byte :=
  forsPkFromSig p (sigFv p σ) (splitDigest p (Dv p σ)).1 (pk2 p σ) (forsAdrs (layerTree 0 (Tv p σ)) (Iv p σ))

/-- After FORS. -/
structure FP (p : Params) (σ s' : State) : Prop where
  ctx : Ctx p σ s'
  pair : pairOf s' = Tv p σ
  r9 : (s'.gpr .r9).toNat = Iv p σ
  r10 : s'.gpr .r10 = sigB σ
  msg : bytesAt s'.mem (at' (scrB σ) Layout.oMsg) p.n = pkFv p σ
  sig : bytesAt s'.mem (State.addr (sigB σ)) (p.n + p.forsSigLen) = Rv p σ ++ sigFv p σ
  env : ∃ a16, Env p s'.mem (scrB σ) (pk2 p σ) a16

theorem bytesAt_take (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  apply List.ext_getElem (by simp [bytesAt]; omega_using [h])
  intro i h₁ h₂
  simp [bytesAt]

section
variable {p : Params} {σ : State}

/-- The call of FORS. -/
theorem fors_ok (hp : IP p) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode p f).noFrames = true)
    {u : State} (hK : SG p σ) (hu : FPre p σ u) :
    WP isa (.call f.forsName (Impl.SlhDsa.Arm.Shake.forsCode p f)) u (FP p σ) := by
  have vp := hp.vp
  have hn32 : p.n ≤ 32 := by have := vp.n; omega_using [this]
  have hsl := vp.sigLt
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [vp.sigLen]; omega_using []
  refine forsCall_ok hn32 hf hfn hK hu.ctx hu.r0 hu.r1 hfsl vp.fpos hu.env fun s' hcs hpres he hsig hpk hF => ?_
  have g : ∀ r ∈ [Reg.r7, .r8, .r9, .r10], s'.gpr r = u.gpr r := fun r hr =>
    hpres r (by revert r; decide) (by revert r; decide)
  have hmd : mdAt p u.mem (scrB σ) = (splitDigest p (Dv p σ)).1 := by
    simp only [mdAt, splitDigest]
    rw [← hu.dig, bytesAt_take _ _ (by rw [vp.m]; omega_using [])]
  rw [hmd, hu.r2] at hsig hpk
  have hR' : bytesAt s'.mem (State.addr (sigB σ)) p.n = Rv p σ := by
    rw [bytesAt_frame hF (fun r hr => ?_) (by omega_using [hn32]), hu.r]
    rcases List.mem_append.mp hr with hr | hr
    · exact (hK.sig_scr.sub_left (Region.sub_prefix (n_sig p))).sub_right (changes_in hn32 r hr).1
    · simp only [List.mem_singleton] at hr; subst hr
      exact Offset.base_disjoint _ (Nat.le_refl _) (by omega_using [hfsl, hsl])
  exact ⟨hcs, by simp only [pairOf, g .r7 (by decide), g .r8 (by decide)]; exact hu.pair,
    by rw [g .r9 (by decide)]; exact hu.r9, by rw [g .r10 (by decide)]; exact hu.r10, hpk,
    by rw [bytesAt_add, hR']; exact congrArg _ hsig, ⟨_, he⟩⟩

/-- The block after FORS. -/
theorem init_wp {t : State} (ht : FP p σ t) :
    WP isa (.block (([.mov .r6 (.imm 0), mov .r5 .r10] : List Instr) ++ addI .r5 (p.n + p.forsSigLen) .r0)) t
      (LI p σ (Rv p σ ++ sigFv p σ) (pkFv p σ) (Tv p σ) (Iv p σ) 0) := by
  rw [List.cons_append, List.cons_append, List.nil_append, ← List.append_nil (addI .r5 (p.n + p.forsSigLen) .r0)]
  refine wp_mov (eval_imm (by decide)) fun s₁ u₁ => wp_movr fun s₂ u₂ => addI_ok (by decide) fun s₃ a₃ =>
    WP.block_nil ?_
  have kk : Keep t s₃ := (upd_keep u₁).trans ((upd_keep u₂).trans a₃.keep)
  have g : ∀ r, r ≠ .r0 → r ≠ .r5 → r ≠ .r6 → s₃.gpr r = t.gpr r := fun r h0 h5 h6 => by
    rw [a₃.other _ h5 h0, u₂.other _ h5, u₁.other _ h6]
  have hm : s₃.mem = t.mem := by rw [a₃.mem, u₂.mem, u₁.mem]
  refine ⟨ht.ctx.of_regs kk.rd kk.wr kk.sp (g _ (by decide) (by decide) (by decide))
      (g _ (by decide) (by decide) (by decide)) hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a₃.gpr, u₂.gpr, u₁.other _ (by decide), ht.r10, Nat.zero_mul, Nat.add_zero]
  · rw [a₃.other _ (by decide) (by decide), u₂.other _ (by decide), u₁.gpr]; rfl
  · rw [show pairOf s₃ = pairOf t by
      simp only [pairOf, g .r7 (by decide) (by decide) (by decide), g .r8 (by decide) (by decide) (by decide)],
      ht.pair]; rfl
  · rw [g .r9 (by decide) (by decide) (by decide), ht.r9]; rfl
  · rw [hm, ht.msg]; rfl
  · rw [hm, Nat.zero_mul, Nat.add_zero, ht.sig]; simp
  · obtain ⟨a, he⟩ := ht.env; exact ⟨a, by rw [hm]; exact he⟩

end

/-! ## The body -/

theorem signBodyWith_eq (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (hR hD : Prog isa) :
    Impl.SlhDsa.Arm.Shake.signBodyWith p f hR hD =
      .seq (.block (Impl.SlhDsa.Arm.Shake.signPro p 4)) (.seq hR (.seq hD
        (.seq (fblock p)
          (.seq (.call f.forsName (Impl.SlhDsa.Arm.Shake.forsCode p f))
            (.seq (.block (([.mov .r6 (.imm 0), mov .r5 .r10] : List Instr) ++ addI .r5 (p.n + p.forsSigLen) .r0))
              (.seq (.loop (Impl.SlhDsa.Arm.Shake.layerBody p f) .ne)
                (.block (Impl.SlhDsa.Arm.restoreRegsAt Layout.oTop Impl.SlhDsa.Arm.Shake.topSaved ++
                  ([.mov .r0 (.imm 1)] : List Instr))))))))) := rfl

/-- The body of `sign` with the hashes `hR` and `hD`, for any `forsSign` and
`xmssTree` verified against their contracts. -/
theorem bodyWith_ok {p : Params} (hp : IP p) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode p f).noFrames = true)
    {σ s : State} (hK : SG p σ) (hs : Only12 σ s) {hR hD : Prog isa}
    (hRok : ∀ t, Ctx p σ t → HRegs σ t →
      WP isa hR t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ)
    (hDok : ∀ t, Ctx p σ t → HRegs σ t → bytesAt t.mem (State.addr (sigB σ)) p.n = Rv p σ →
      WP isa hD t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ ∧ MidS p σ t') :
    WP isa (Impl.SlhDsa.Arm.Shake.signBodyWith p f hR hD) s (BodyPost p σ) := by
  have vp := hp.vp
  have hP := LP.of vp
  rw [signBodyWith_eq]
  refine WP.seq (WP.mono (pro_ok vp.n hK hs) fun t₁ ⟨c₁, r₁⟩ => ?_)
  refine WP.seq (WP.mono (hRok t₁ c₁ r₁) fun t₂ ⟨c₂, r₂, R₂⟩ => ?_)
  refine WP.seq (WP.mono (hDok t₂ c₂ r₂ R₂) fun t₃ ⟨c₃, r₃, R₃, D₃, M₃⟩ => ?_)
  refine WP.seq (WP.mono (fblock_ok hp hK c₃ r₃ R₃ D₃ M₃) fun u hu => ?_)
  refine WP.seq (WP.mono (fors_ok hp hf hfn hK hu) fun s' hs' => ?_)
  refine WP.seq (WP.mono (init_wp hs') fun w hw => ?_)
  have hI : Iv p σ < 2 ^ p.hp := by simp only [Iv, splitDigest, vp.hd]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  refine WP.seq (WP.mono (loop_ok hP (enc_d vp) hx hxn hK hI hw) fun t₄ h₄ => ?_)
  refine WP.mono (epi_ok hK h₄.ctx) fun w ⟨habi, hret, hm⟩ => ⟨habi, hret, ?_⟩
  rw [hm, vp.sigLen, h₄.sig, X86_64.SignTop.signInternal_eq vp]

end VG.Proof.SlhDsa.Arm.Sign
