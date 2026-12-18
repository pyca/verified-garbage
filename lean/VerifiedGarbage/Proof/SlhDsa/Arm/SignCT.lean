module

-- separate module: signing for any hashes, which SHAKE's (SignShake) and SHA2's signing both use

public import VerifiedGarbage.Proof.SlhDsa.Arm.SignBody
public import VerifiedGarbage.Proof.SlhDsa.Arm.TopTaint
public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `sign`: constant time, and `Verified`

Two runs of signing whose pointers and lengths agree (`PubE`) leak the same:
the blocks by the taint analysis (`TopTaint`), from the registers that hold
the same public values in both runs, and the test of `ctx_len` and the
prologue also from the stack arguments (`agreeA`); the hashes by their own
two runs (hypotheses `hRct`, `hDct`, for any hashes); the calls of
`forsSign` and `xmssTree` by their contracts (`RelCT.call`), whose public data
are pointers; each from the states the correctness proofs describe
(`Hash.relSeq`). `bodyWith_ct` is the body's, for any hashes;
`signWith_verified` joins the correctness and constant time of a body with
the test of `ctx_len`, against `signContract` (`sg_implies`). As AArch64's
(`Proof/SlhDsa/AArch64/SignCT.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sign

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout mov addI)
open VG.Proof.SlhDsa (layerTree)
open VG.Proof.SlhDsa.Arm (at' scratchLen Env xmssContract forsContract)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.TopTaint (Ck CkA τA Set4)
open VG.Proof.SlhDsa.Arm.Hash (relSeq taintR)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)

/-! ## The stack arguments, public -/

/-- Byte `k` of the stack arguments. -/
theorem arg_byte {p : Params} {σ : State} (hK : SG p σ) {k : Nat} (hk : k < 16) :
    σ.mem (State.addr σ.sp + BitVec.ofNat 64 k) = (stackArg σ (k / 4)).extractLsb' (8 * (k % 4)) 8 := by
  rw [show State.addr σ.sp + BitVec.ofNat 64 k = stackArgAddr σ (k / 4) + BitVec.ofNat 64 (k % 4) by
    rw [argAddr hK (by omega_using [hk]), at', ofNat_add']; congr 2; omega_using []]
  exact Mem.readW_byte _ _ (Nat.mod_lt _ (by decide))

/-- States of the entry's stack and memory, agreeing on `rs`: the taint with
the stack arguments public. -/
theorem agreeA {p : Params} (rs : List Reg) {σ₁ σ₂ a b : State} (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂)
    (ha : Only12 σ₁ a) (hb : Only12 σ₂ b) (hr : ∀ r ∈ rs, a.gpr r = b.gpr r) : VG.Arm.Taint.Agree (τA rs) a b := by
  have wf : ∀ {σ s : State}, SG p σ → Only12 σ s → VG.Arm.Taint.Wf (τA rs) s := fun {σ s} hK hs =>
    ⟨fun h => (h rfl).elim, fun _ h => (List.not_mem_nil h).elim, fun _ => ⟨by rw [hs.sp]; exact hK.spf, by
      show ∀ r ∈ s.wr, Region.Disjoint ⟨State.addr s.sp, 16⟩ r
      rw [hs.wr, hK.wr, hs.sp, ← args_eq]
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hK.sig_args.symm
      · exact hK.scr_args.symm⟩, fun _ h => (List.not_mem_nil h).elim⟩
  refine ⟨⟨fun r hr' => hr r (RegSet.mem_ofList.mp hr'), fun h => nomatch h⟩, fun h => (h rfl).elim, wf hK₁ ha,
    wf hK₂ hb, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ => by rw [ha.sp, hb.sp, hE.sp], fun k hk => ?_⟩
  have hk' : k < 16 := hk
  simp only [VG.Arm.Taint.argByte]
  rw [ha.mem, hb.mem, ha.sp, hb.sp, arg_byte hK₁ hk', arg_byte hK₂ hk']
  have : k / 4 = 0 ∨ k / 4 = 1 ∨ k / 4 = 2 ∨ k / 4 = 3 := by omega_using [hk']
  rcases this with h | h | h | h <;> rw [h]
  · rw [hE.a0]
  · rw [hE.a1]
  · rw [hE.a2]
  · rw [hE.a3]

theorem taintA {P : State → State → Prop} {c : Prog isa} (rs : List Reg) (hP : ∀ x y, P x y → VG.Arm.Taint.Agree (τA rs) x y)
    (h : CkA rs c) : RelCT isa P c fun _ _ => True := by
  obtain ⟨_, h⟩ := h
  exact RelCT.taint (A := taint) (τA rs) hP h

theorem only12_refl (σ : State) : Only12 σ σ := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-! ## The layers -/

/-- Before a layer's call. -/
structure LB (p : Params) (σ : State) (j : Nat) (u : State) : Prop where
  ctx : Ctx p σ u
  env : ∃ pk a16, Env p u.mem (scrB σ) pk a16
  r0 : u.gpr .r0 = scrB σ
  r1 : (u.gpr .r1).toNat < 2 ^ 31
  r2 : u.gpr .r2 = sigB σ + BitVec.ofNat 32 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r5 : u.gpr .r5 = sigB σ + BitVec.ofNat 32 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r6 : u.gpr .r6 = BitVec.ofNat 32 j

/-- After a layer's call. -/
structure LC (p : Params) (σ : State) (j : Nat) (u : State) : Prop where
  sp : u.sp = σ.sp
  r5 : u.gpr .r5 = sigB σ + BitVec.ofNat 32 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r6 : u.gpr .r6 = BitVec.ofNat 32 j

theorem callW_eq {σ₁ σ₂ : State} (hE : PubE σ₁ σ₂) (off l : Nat) : callW σ₂ off l = callW σ₁ off l := by
  simp only [callW, SCR, scrB, sigB, hE.a2, hE.a3]

section
variable {p : Params}

theorem lb_wp (hP : LP p) {σ t : State} (hK : SG p σ) {pre M₀ : List Byte} {T₀ I₀ j : Nat}
    (hI : I₀ < 2 ^ p.hp) (hL : LI p σ pre M₀ T₀ I₀ j t) :
    WP isa (.block (Impl.SlhDsa.Arm.Shake.treeLanes p .r6 .r8 .r7 ++ [mov .r0 .r4, mov .r1 .r9, mov .r2 .r5])) t
      (LB p σ j) := by
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hP.hp9
  have hI' := X86_64.SignTop.hsFold_leaf p (M := M₀) (skSeed := sk0 p σ) (pkSeed := pk2 p σ) (idxTree := T₀) hI j
  obtain ⟨a, he⟩ := hL.env
  exact lblock_ok hP.nv hK hL.ctx he fun u hcu heu hgu h0 h1 h2 _ => ⟨hcu, ⟨_, _, heu⟩, h0,
    by rw [h1, hL.r9]; omega_using [hI', hpow], by rw [h2, hL.r5],
    by rw [hgu .r5 (by decide) (by decide) (by decide) (by decide) (by decide), hL.r5],
    by rw [hgu .r6 (by decide) (by decide) (by decide) (by decide) (by decide), hL.r6]⟩

theorem layer_ct (hS : Set4 p) (hP : LP p) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    {σ₁ σ₂ : State} (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂)
    {pre₁ M₁ pre₂ M₂ : List Byte} {T₁ I₁ T₂ I₂ j : Nat} (hI₁ : I₁ < 2 ^ p.hp) (hI₂ : I₂ < 2 ^ p.hp)
    (hj : j < p.d) :
    RelCT isa (fun a b => LI p σ₁ pre₁ M₁ T₁ I₁ j a ∧ LI p σ₂ pre₂ M₂ T₂ I₂ j b)
      (Impl.SlhDsa.Arm.Shake.layerBody p f) fun _ _ => True := by
  have hoff : p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen ≤ p.sigLen := by
    rw [hP.sigLen]; have := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ p.d by omega_using [hj])
    rw [Nat.add_mul, Nat.one_mul] at this; omega_using [this]
  unfold Impl.SlhDsa.Arm.Shake.layerBody
  refine relSeq (taintR [.r4, .r5, .r6] (fun x y ⟨hx', hy'⟩ r hr => ?_) (TopTaint.ck_lblock hS))
    (fun a ha => lb_wp hP hK₁ hI₁ ha) (fun b hb => lb_wp hP hK₂ hI₂ hb) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hx'.ctx.r4, hy'.ctx.r4]; exact hE.a3
    · rw [hx'.r5, hy'.r5]; simp only [sigB, hE.a2]
    · rw [hx'.r6, hy'.r6]
  have cwp : ∀ {σ : State}, SG p σ → ∀ u, LB p σ j u →
      WP isa (.call f.xmssName (Impl.SlhDsa.Arm.Shake.xmssCode p f)) u (LC p σ j) := fun hK u hu => by
    obtain ⟨pk, a, he⟩ := hu.env
    exact xmssCall_ok hP.nv.le hx hxn hK hu.ctx hu.r0 hu.r1 hu.r2 hoff hP.xpos he
      fun s' hcs hpres _ _ _ _ => ⟨hcs.sp, by rw [hpres .r5 (by decide) (by decide), hu.r5],
        by rw [hpres .r6 (by decide) (by decide), hu.r6]⟩
  refine relSeq (RelCT.call hx.1 hx.2.1 [] (callW σ₁ (p.n + p.forsSigLen + j * p.xmssSigLen) p.xmssSigLen)
      fun a b ⟨ha, hb⟩ => ?_)
    (cwp hK₁) (cwp hK₂) (taintR [.r5, .r6] (fun x y ⟨hx', hy'⟩ r hr => ?_) (TopTaint.ck_next hS))
  · obtain ⟨pk₁, a₁, he₁⟩ := ha.env
    obtain ⟨pk₂, a₂, he₂⟩ := hb.env
    obtain ⟨q₁, c₁, w₁⟩ := xmss_pre hK₁ ha.ctx ha.r0 ha.r1 ha.r2 hoff hP.xpos he₁
    obtain ⟨q₂, c₂, w₂⟩ := xmss_pre hK₂ hb.ctx hb.r0 hb.r1 hb.r2 hoff hP.xpos he₂
    rw [callW_eq hE] at q₂ c₂ w₂
    refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
    show _ ∧ _ ∧ _
    rw [callView_gpr _ _ _ (by decide), callView_gpr _ _ _ (by decide), callView_gpr _ _ _ (by decide),
      callView_gpr _ _ _ (by decide), ha.r0, hb.r0, ha.r2, hb.r2]
    exact ⟨hE.a3, by simp only [sigB, hE.a2], by
      simp only [State.withRegions_sp, State.callEntry_sp]; rw [ha.ctx.sp, hb.ctx.sp, hE.sp]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hx'.r5, hy'.r5]; simp only [sigB, hE.a2]
    · rw [hx'.r6, hy'.r6]

theorem loop_ct (hS : Set4 p) (hP : LP p) (hd : encodable (BitVec.ofNat 32 p.d) = true)
    {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    {σ₁ σ₂ : State} (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂)
    {pre₁ M₁ pre₂ M₂ : List Byte} {T₁ I₁ T₂ I₂ : Nat} (hI₁ : I₁ < 2 ^ p.hp) (hI₂ : I₂ < 2 ^ p.hp) :
    RelCT isa (fun a b => LI p σ₁ pre₁ M₁ T₁ I₁ 0 a ∧ LI p σ₂ pre₂ M₂ T₂ I₂ 0 b)
      (.loop (Impl.SlhDsa.Arm.Shake.layerBody p f) .ne) fun _ _ => True := by
  have hd1 := hP.d1
  refine RelCT.mono (RelCT.loop (I := fun n a b => ∃ j, j < p.d ∧ n = p.d - j ∧
      LI p σ₁ pre₁ M₁ T₁ I₁ j a ∧ LI p σ₂ pre₂ M₂ T₂ I₂ j b) (fun n => RelCT.exists_ fun j => ?_) p.d)
    (fun a b ⟨h₁, h₂⟩ => ⟨0, by omega_using [hd1], by omega_using [], h₁, h₂⟩) fun _ _ h => h
  by_cases hjn : j < p.d ∧ n = p.d - j
  · obtain ⟨hj, hn⟩ := hjn
    refine RelCT.mono (RelCT.wp (layer_ct hS hP hx hxn hK₁ hK₂ hE hI₁ hI₂ hj) (F₁ := fun (w : State) =>
        LI p σ₁ pre₁ M₁ T₁ I₁ (j + 1) w ∧ w.z = decide (j + 1 = p.d))
      (F₂ := fun (w : State) => LI p σ₂ pre₂ M₂ T₂ I₂ (j + 1) w ∧ w.z = decide (j + 1 = p.d))
      fun a b ⟨ha, hb⟩ => ⟨layer_ok hP hd hx hxn hK₁ hI₁ hj ha, layer_ok hP hd hx hxn hK₂ hI₂ hj hb⟩)
      (fun a b h => ⟨h.2.2.1, h.2.2.2⟩) fun a b ⟨_, ⟨ha, hza⟩, ⟨hb, hzb⟩⟩ => ?_
    refine ⟨show some (!a.z) = some (!b.z) by rw [hza, hzb], fun _ => trivial, fun h => ⟨p.d - (j + 1), ?_, j + 1,
      ?_, rfl, ha, hb⟩⟩ <;>
    · have h' : (!a.z) = true := Option.some.inj h
      by_cases e : j + 1 = p.d
      · rw [hza, decide_eq_true e] at h'; cases h'
      · omega_using [hn, hj, e]
  · exact RelCT.of_false fun a b ⟨h, h', _⟩ => hjn ⟨h, h'⟩

end

/-! ## The body -/

/-- Two runs of the body of `sign` with the hashes `hR` and `hD`, given the
hashes' own two runs and what each hash does from an entry state with the
first run's `ctx_len` (which SHA2's hashes need, to bound the length of `M′`). -/
theorem bodyWith_ct_of {p : Params} (hS : Set4 p) (hp : IP p) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode p f).noFrames = true)
    {σ₁ σ₂ : State} (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂) {hR hD : Prog isa}
    (hRok : ∀ σ t, SG p σ → ctxL σ = ctxL σ₁ → Ctx p σ t → HRegs σ t →
      WP isa hR t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ)
    (hDok : ∀ σ t, SG p σ → ctxL σ = ctxL σ₁ → Ctx p σ t → HRegs σ t →
      bytesAt t.mem (State.addr (sigB σ)) p.n = Rv p σ →
      WP isa hD t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ ∧ MidS p σ t')
    (hRct : RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p σ₂ b ∧ HRegs σ₂ b)) hR fun _ _ => True)
    (hDct : RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a ∧ bytesAt a.mem (State.addr (sigB σ₁)) p.n = Rv p σ₁) ∧
      (Ctx p σ₂ b ∧ HRegs σ₂ b ∧ bytesAt b.mem (State.addr (sigB σ₂)) p.n = Rv p σ₂)) hD fun _ _ => True) :
    RelCT isa (fun a b => Only12 σ₁ a ∧ Only12 σ₂ b) (Impl.SlhDsa.Arm.Shake.signBodyWith p f hR hD)
      fun _ _ => True := by
  have vp := hp.vp
  have hP := LP.of vp
  have hsl := vp.sigLt
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [vp.sigLen]; omega_using []
  rw [signBodyWith_eq]
  -- the first block
  refine relSeq (taintA [.r0, .r1, .r2, .r3] (fun x y ⟨hx', hy'⟩ => agreeA _ hK₁ hK₂ hE hx' hy' fun r hr => ?_)
      (TopTaint.ck_pro hS))
    (fun a ha => pro_ok vp.n hK₁ ha) (fun b hb => pro_ok vp.n hK₂ hb) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hx'.gpr _ (by decide), hy'.gpr _ (by decide)]; exact hE.r0
    · rw [hx'.gpr _ (by decide), hy'.gpr _ (by decide)]; exact hE.r1
    · rw [hx'.gpr _ (by decide), hy'.gpr _ (by decide)]; exact hE.r2
    · rw [hx'.gpr _ (by decide), hy'.gpr _ (by decide)]; exact hE.r3
  -- the hashes
  have hl₂ : ctxL σ₂ = ctxL σ₁ := by simp only [ctxL, hE.a0]
  refine relSeq hRct (fun a ⟨ca, ra⟩ => hRok σ₁ a hK₁ rfl ca ra) (fun b ⟨cb, rb⟩ => hRok σ₂ b hK₂ hl₂ cb rb) ?_
  refine relSeq hDct (fun a ⟨ca, ra, Ra⟩ => hDok σ₁ a hK₁ rfl ca ra Ra)
    (fun b ⟨cb, rb, Rb⟩ => hDok σ₂ b hK₂ hl₂ cb rb Rb) ?_
  -- the indices and the lanes
  refine relSeq (taintR [.r4, .r10] (fun x y ⟨⟨cx, rx, _⟩, ⟨cy, ry, _⟩⟩ r hr => ?_) (TopTaint.ck_fblock hS))
    (fun a ⟨ca, ra, Ra, Da, Ma⟩ => fblock_ok hp hK₁ ca ra Ra Da Ma)
    (fun b ⟨cb, rb, Rb, Db, Mb⟩ => fblock_ok hp hK₂ cb rb Rb Db Mb) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [cx.r4, cy.r4]; exact hE.a3
    · rw [rx.r10, ry.r10]; exact hE.a2
  -- FORS
  have hI : ∀ σ, Iv p σ < 2 ^ p.hp := fun σ => by
    simp only [Iv, splitDigest, vp.hd]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  refine relSeq (RelCT.call hf.1 hf.2.1 [] (callW σ₁ p.n p.forsSigLen) fun a b ⟨ha, hb⟩ => ?_)
    (fun a ha => fors_ok hp hf hfn hK₁ ha) (fun b hb => fors_ok hp hf hfn hK₂ hb) ?_
  · obtain ⟨q₁, c₁, w₁⟩ := fors_pre hK₁ ha.ctx ha.r0 ha.r1 hfsl vp.fpos ha.env
    obtain ⟨q₂, c₂, w₂⟩ := fors_pre hK₂ hb.ctx hb.r0 hb.r1 hfsl vp.fpos hb.env
    rw [callW_eq hE] at q₂ c₂ w₂
    refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
    show _ ∧ _ ∧ _
    rw [callView_gpr _ _ _ (by decide), callView_gpr _ _ _ (by decide), callView_gpr _ _ _ (by decide),
      callView_gpr _ _ _ (by decide), ha.r0, hb.r0, ha.r1, hb.r1]
    exact ⟨hE.a3, by simp only [sigB, hE.a2], by
      simp only [State.withRegions_sp, State.callEntry_sp]; rw [ha.ctx.sp, hb.ctx.sp, hE.sp]⟩
  -- the layers
  refine relSeq (taintR [.r10] (fun x y ⟨hx', hy'⟩ r hr => ?_) (TopTaint.ck_init hS))
    (fun a ha => init_wp ha) (fun b hb => init_wp hb) ?_
  · simp only [List.mem_singleton] at hr; subst hr; rw [hx'.r10, hy'.r10]; exact hE.a2
  refine relSeq (loop_ct hS hP (enc_d vp) hx hxn hK₁ hK₂ hE (hI σ₁) (hI σ₂))
    (fun a ha => loop_ok hP (enc_d vp) hx hxn hK₁ (hI σ₁) ha)
    (fun b hb => loop_ok hP (enc_d vp) hx hxn hK₂ (hI σ₂) hb) ?_
  exact taintR [.r4] (fun x y ⟨hx', hy'⟩ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx'.ctx.r4, hy'.ctx.r4]; exact hE.a3) TopTaint.ck_epi

/-- Two runs of the body of `sign` with the hashes `hR` and `hD`, given the
hashes' own two runs. -/
theorem bodyWith_ct {p : Params} (hS : Set4 p) (hp : IP p) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode p f).noFrames = true)
    {σ₁ σ₂ : State} (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂) {hR hD : Prog isa}
    (hRok : ∀ σ t, SG p σ → Ctx p σ t → HRegs σ t →
      WP isa hR t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ)
    (hDok : ∀ σ t, SG p σ → Ctx p σ t → HRegs σ t → bytesAt t.mem (State.addr (sigB σ)) p.n = Rv p σ →
      WP isa hD t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ ∧ MidS p σ t')
    (hRct : RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p σ₂ b ∧ HRegs σ₂ b)) hR fun _ _ => True)
    (hDct : RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a ∧ bytesAt a.mem (State.addr (sigB σ₁)) p.n = Rv p σ₁) ∧
      (Ctx p σ₂ b ∧ HRegs σ₂ b ∧ bytesAt b.mem (State.addr (sigB σ₂)) p.n = Rv p σ₂)) hD fun _ _ => True) :
    RelCT isa (fun a b => Only12 σ₁ a ∧ Only12 σ₂ b) (Impl.SlhDsa.Arm.Shake.signBodyWith p f hR hD)
      fun _ _ => True :=
  bodyWith_ct_of hS hp hx hxn hf hfn hK₁ hK₂ hE (fun σ t hK _ => hRok σ t hK) (fun σ t hK _ => hDok σ t hK) hRct hDct

/-! ## The function -/

/-- `sign` with the body `b` is constant time, given the body's two runs. -/
theorem signWith_ct {p : Params} {b : Prog isa}
    (hb : ∀ σ₁ σ₂, SG p σ₁ → SG p σ₂ → PubE σ₁ σ₂ → ctxL σ₁ < 256 →
      RelCT isa (fun a b => Only12 σ₁ a ∧ Only12 σ₂ b) b fun _ _ => True) :
    ConstantTime isa (sgK p).pre (sgK p).pub (Impl.SlhDsa.Arm.Shake.signWith b) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  have hK₁ : SG p s₁ := h₁
  have hK₂ : SG p s₂ := h₂
  have hE : PubE s₁ s₂ := hpub
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Impl.SlhDsa.Arm.Shake.signWith b) fun _ _ => True := by
    unfold Impl.SlhDsa.Arm.Shake.signWith
    refine relSeq (taintA [] (fun x y ⟨hx', hy'⟩ => by
        subst hx' hy'; exact agreeA [] hK₁ hK₂ hE (only12_refl _) (only12_refl _) fun _ h => absurd h List.not_mem_nil)
        TopTaint.ck_branch)
      (fun a ha => by rw [ha]; exact branch_ok hK₁) (fun b hb => by rw [hb]; exact branch_ok hK₂) ?_
    have hl : ctxL s₁ = ctxL s₂ := by simp only [ctxL, hE.a0]
    refine RelCT.ite (fun a b ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ => show some (!a.z) = some (!b.z) by rw [ha, hb, hl])
      (taintR [] (fun _ _ _ _ h => absurd h List.not_mem_nil) TopTaint.ck_ret2) ?_
    by_cases hc : ctxL s₁ < 256
    · exact RelCT.mono (hb s₁ s₂ hK₁ hK₂ hE hc) (fun a b ⟨⟨⟨oa, _⟩, ⟨ob, _⟩⟩, _⟩ => ⟨oa, ob⟩) fun _ _ h => h
    · exact RelCT.of_false fun a b ⟨⟨⟨_, ha⟩, _⟩, hcc⟩ => by
        have h' : (!a.z) = false := Option.some.inj hcc
        rw [ha, decide_eq_false hc] at h'; cases h'
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## The contract -/

/-- A state of `signContract`'s precondition: the stack arguments `0`,
`0x4000`, `0x100000` and `0x200000`. -/
def sgSat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | .r3 => 0x3000 | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem a := if a = 0x80005 then 0x40 else if a = 0x8000A then 0x10 else if a = 0x8000E then 0x20 else 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, p.n⟩, ⟨0x80000, 16⟩]
  wr := [⟨0x100000, p.sigLen⟩, ⟨0x200000, scratchWords * 8⟩]

theorem sg_implies {p : Params} (hS : Set4 p) :
    (sgK p).Implies (Spec.SlhDsa.signContract p Arm.abi 16) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ?_⟩
  · sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
      List.range, List.range.loop] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23,
      a24, a25, a26, a27, h⟩
  · sig_post [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
      List.range, List.range.loop]
    exact h
  · sig_pub [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
      List.range, List.range.loop] at h
    obtain ⟨hsp, -, h0, h1, h2, h3, a0, a1, a2, a3⟩ := h
    exact ⟨hsp, h0, h1, h2, h3, a0, a1, a2, a3⟩
  · rcases hS with rfl | rfl | rfl | rfl
    · sig_implies_sat [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
        List.range, List.range.loop] [sgSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using sgSat shake_128s
    · sig_implies_sat [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
        List.range, List.range.loop] [sgSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using sgSat shake_128f
    · sig_implies_sat [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
        List.range, List.range.loop] [sgSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using sgSat shake_256s
    · sig_implies_sat [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
        List.range, List.range.loop] [sgSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using sgSat sha2_128s

/-! ## `Verified` -/

/-- The parameter sets' facts the indices need. -/
theorem set4_ip {p : Params} (hS : Set4 p) : IP p := by
  rcases hS with rfl | rfl | rfl | rfl
  · exact ⟨X86_64.VerifyTop.S6.par (.inl rfl), by decide, by decide⟩
  · exact ⟨X86_64.VerifyTop.S6.par (.inr (.inl rfl)), by decide, by decide⟩
  · exact ⟨X86_64.VerifyTop.S6.par (.inr (.inr (.inr (.inr (.inl rfl))))), by decide, by decide⟩
  · exact ⟨⟨by decide, .inr rfl, rfl, by unfold X86_64.ForsCT.P6; decide, ⟨by decide, .inr rfl, by decide,
      by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      by decide, by decide⟩

/-- `sign` with the body `b` meets `signContract` in constant time, given the
body's correctness and its two runs. -/
theorem signWith_verified {p : Params} (hS : Set4 p) {b : Prog isa}
    (hbody : ∀ σ s, SG p σ → ctxL σ < 256 → Only12 σ s → WP isa b s (BodyPost p σ))
    (hb : ∀ σ₁ σ₂, SG p σ₁ → SG p σ₂ → PubE σ₁ σ₂ → ctxL σ₁ < 256 →
      RelCT isa (fun a b => Only12 σ₁ a ∧ Only12 σ₂ b) b fun _ _ => True) :
    Verified Arm.target (Impl.SlhDsa.Arm.Shake.signWith b) (Spec.SlhDsa.signContract p Arm.abi 16) :=
  Verified.of_correct (k := sgK p) (fun _ h => by
      obtain ⟨t, s', e, hq⟩ := signWith_wp hbody h
      exact ⟨t, s', e, hq.1, hq.2⟩)
    (signWith_ct hb) (sg_implies hS)

/-- `sign` with the body `signBodyWith p f hR hD`, for hashes `hR` and `hD`
that write `R` and the digest keeping `Ctx` and leak the same in two runs,
over any `forsSign` and `xmssTree` verified against their contracts, meets
`signContract` in constant time: what SHAKE's and SHA2's signing share. -/
theorem signBodyWith_verified {p : Params} (hS : Set4 p) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode p f).noFrames = true) {hR hD : Prog isa}
    (hRok : ∀ σ t, SG p σ → Ctx p σ t → HRegs σ t →
      WP isa hR t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ)
    (hDok : ∀ σ t, SG p σ → Ctx p σ t → HRegs σ t → bytesAt t.mem (State.addr (sigB σ)) p.n = Rv p σ →
      WP isa hD t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ ∧ MidS p σ t')
    (hRct : ∀ σ₁ σ₂, SG p σ₁ → SG p σ₂ → PubE σ₁ σ₂ →
      RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p σ₂ b ∧ HRegs σ₂ b)) hR fun _ _ => True)
    (hDct : ∀ σ₁ σ₂, SG p σ₁ → SG p σ₂ → PubE σ₁ σ₂ →
      RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a ∧ bytesAt a.mem (State.addr (sigB σ₁)) p.n = Rv p σ₁) ∧
        (Ctx p σ₂ b ∧ HRegs σ₂ b ∧ bytesAt b.mem (State.addr (sigB σ₂)) p.n = Rv p σ₂)) hD fun _ _ => True) :
    Verified Arm.target (Impl.SlhDsa.Arm.Shake.signWith (Impl.SlhDsa.Arm.Shake.signBodyWith p f hR hD))
      (Spec.SlhDsa.signContract p Arm.abi 16) :=
  signWith_verified hS
    (fun σ _ hK _ hs => bodyWith_ok (set4_ip hS) hx hxn hf hfn hK hs (hRok σ · hK) (hDok σ · hK))
    fun σ₁ σ₂ hK₁ hK₂ hE _ => bodyWith_ct hS (set4_ip hS) hx hxn hf hfn hK₁ hK₂ hE hRok hDok
      (hRct σ₁ σ₂ hK₁ hK₂ hE) (hDct σ₁ σ₂ hK₁ hK₂ hE)

/-- `signBodyWith_verified`, for hashes that need `ctx_len < 256`, which
`sign` tests before its body (SHA2's, which bound the length of `M′`). -/
theorem signBodyWith_verified_of {p : Params} (hS : Set4 p) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode p f) (forsContract p))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode p f).noFrames = true) {hR hD : Prog isa}
    (hRok : ∀ σ t, SG p σ → ctxL σ < 256 → Ctx p σ t → HRegs σ t →
      WP isa hR t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ)
    (hDok : ∀ σ t, SG p σ → ctxL σ < 256 → Ctx p σ t → HRegs σ t →
      bytesAt t.mem (State.addr (sigB σ)) p.n = Rv p σ →
      WP isa hD t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ ∧ MidS p σ t')
    (hRct : ∀ σ₁ σ₂, SG p σ₁ → SG p σ₂ → PubE σ₁ σ₂ → ctxL σ₁ < 256 →
      RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p σ₂ b ∧ HRegs σ₂ b)) hR fun _ _ => True)
    (hDct : ∀ σ₁ σ₂, SG p σ₁ → SG p σ₂ → PubE σ₁ σ₂ → ctxL σ₁ < 256 →
      RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a ∧ bytesAt a.mem (State.addr (sigB σ₁)) p.n = Rv p σ₁) ∧
        (Ctx p σ₂ b ∧ HRegs σ₂ b ∧ bytesAt b.mem (State.addr (sigB σ₂)) p.n = Rv p σ₂)) hD fun _ _ => True) :
    Verified Arm.target (Impl.SlhDsa.Arm.Shake.signWith (Impl.SlhDsa.Arm.Shake.signBodyWith p f hR hD))
      (Spec.SlhDsa.signContract p Arm.abi 16) :=
  signWith_verified hS
    (fun σ _ hK h4 hs => bodyWith_ok (set4_ip hS) hx hxn hf hfn hK hs (hRok σ · hK h4) (hDok σ · hK h4))
    fun σ₁ σ₂ hK₁ hK₂ hE h4 => bodyWith_ct_of hS (set4_ip hS) hx hxn hf hfn hK₁ hK₂ hE
      (fun σ t hK e => hRok σ t hK (e ▸ h4)) (fun σ t hK e => hDok σ t hK (e ▸ h4))
      (hRct σ₁ σ₂ hK₁ hK₂ hE h4) (hDct σ₁ σ₂ hK₁ hK₂ hE h4)

end VG.Proof.SlhDsa.Arm.Sign
