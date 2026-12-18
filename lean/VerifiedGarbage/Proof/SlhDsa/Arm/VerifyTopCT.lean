module

-- separate module: verify's constant-time proof, kept apart from the correctness proof of the body

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTopBody
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTopTaint
public import VerifiedGarbage.Proof.Framework.Arm.ArgTaint
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `verify`: constant time

Two runs whose public data agree (`vgK`'s `pub`), with a signature of
`sigLen` bytes, have the same values (`Same`): the digest, its indices,
FORS's public key, the layers' roots and the result. So they test `ctx_len`
and `sig_len` alike and return 0 alike or run the body (`verifyWith_ct_of`),
whose runs leak the same (`bodyWith_ct`, for any digest's hash whose two
runs leak the same): the blocks by the taint analysis (`TopTaint`,
`VerifyTopTaint`; those that read the stack arguments with them public,
`argTaint`), and the calls of `forsPk` and `xmssPk` by their contracts
(`RelCT.call`), whose public data, the arguments, the signature's part and
the digest or the root at `oMsg`, are the same values of the inputs in both
runs, as the correctness proofs' states say (`VerifyTopFors`,
`VerifyTopLoop`). As AArch64's (`Proof/SlhDsa/AArch64/VerifyTopCTMain.lean`);
the SHAKE and SHA2 parameter sets share it.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyTop

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout mov)
open VG.Proof.SlhDsa (layerTree)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.Arm (at' scratchLen forsPkContract xmssPkContract)
open VG.Proof.SlhDsa.Arm.Top
open VG.Proof.SlhDsa.Arm.Blocks (bytesAt_frame ofNat_add')
open VG.Proof.SlhDsa.Arm.Sign (msgA msgL ctxA ctxL scrB SCR ARGS STK mPrime Only12 PubE pairOf)
open VG.Proof.SlhDsa.Arm.TopTaint (Set4)

/-- Code the taint analysis proves constant time from the registers `rs`,
public in both runs. -/
theorem taintR {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r) (h : TopTaint.Ck rs c) : RelCT isa P c fun _ _ => True := by
  obtain ⟨_, h⟩ := h
  exact RelCT.taint (A := taint) (Taint.ofRegs rs) (fun x y hp => Taint.agree_ofRegs (hr x y hp)) h

/-- Two runs of `c₁` then `c₂`, from the states each run's correctness
proof describes. -/
theorem relSeq {A₁ A₂ B₁ B₂ : State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa c₁ a B₁) (h₂ : ∀ b, A₂ b → WP isa c₁ b B₂)
    (hr : RelCT isa (fun a b => B₁ a ∧ B₂ b) c₂ Q) : RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) Q :=
  RelCT.seq (RelCT.mono (RelCT.wp hct fun a b h => ⟨h₁ a h.1, h₂ b h.2⟩) (fun _ _ h => h) fun _ _ h => h.2) hr

/-! ## Two runs' values -/

/-- Two runs' entry states whose public data agree, with a signature of
`sigLen` bytes. -/
structure Same (p : Params) (σ₁ σ₂ : State) : Prop where
  pub : PubE σ₁ σ₂
  pk : pkI p σ₁ = pkI p σ₂
  msg : msgI σ₁ = msgI σ₂
  ctx : ctxI σ₁ = ctxI σ₂
  sig : sigI σ₁ = sigI σ₂
  sl : sigL σ₁ = p.sigLen

theorem Same.of_pub {p : Params} {σ₁ σ₂ : State} (h : (vgK p).pub σ₁ σ₂) (hsl : sigL σ₁ = p.sigLen) :
    Same p σ₁ σ₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hsl⟩

theorem sub_eq {m₁ m₂ : Mem} {a₁ a₂ : Addr} {L : Nat} (h : bytesAt m₁ a₁ L = bytesAt m₂ a₂ L) (ea : a₁ = a₂)
    {o k : Nat} (hk : o + k ≤ L) : bytesAt m₁ (a₁ + BitVec.ofNat 64 o) k = bytesAt m₂ (a₂ + BitVec.ofNat 64 o) k := by
  subst ea
  have e := congrArg (fun l => (l.drop o).take k) h
  rw [bytesAt_drop _ _ (show o ≤ L by omega_using [hk]), bytesAt_drop _ _ (show o ≤ L by omega_using [hk]),
    bytesAt_take _ _ (show k ≤ L - o by omega_using [hk]), bytesAt_take _ _ (show k ≤ L - o by omega_using [hk])] at e
  exact e

section
variable {p : Params} (hp : VPar p) {σ₁ σ₂ : State} (h : Same p σ₁ σ₂)
include hp h

omit hp in
theorem Same.sl₂ : sigL σ₂ = p.sigLen := by
  rw [← h.sl]; show (stackArg σ₂ 2).toNat = (stackArg σ₁ 2).toNat; rw [h.pub.a2]

omit hp in
theorem Same.sig' {o k : Nat} (hk : o + k ≤ p.sigLen) :
    bytesAt σ₁.mem (sigA σ₁ + BitVec.ofNat 64 o) k = bytesAt σ₂.mem (sigA σ₂ + BitVec.ofNat 64 o) k := by
  have e := h.sig
  simp only [sigI] at e
  rw [show sigL σ₂ = sigL σ₁ by rw [h.sl₂, h.sl], h.sl] at e
  exact sub_eq e (by simp only [sigA, sigV, h.pub.a1]) hk

theorem Same.pks : PKs p σ₁ = PKs p σ₂ := by
  have e := sub_eq (o := 0) (k := p.n) h.pk (by simp only [pkA, h.pub.r0]) (by rw [hp.pk]; omega_using [])
  simp only [BitVec.add_zero] at e
  exact e

theorem Same.pkr : PKr p σ₁ = PKr p σ₂ :=
  sub_eq (o := p.n) (k := p.n) h.pk (by simp only [pkA, h.pub.r0]) (by rw [hp.pk]; omega_using [])

theorem Same.rv : Rv p σ₁ = Rv p σ₂ := by
  have e := h.sig' (o := 0) (k := p.n) (by rw [hp.sigLen]; omega_using [])
  simp only [BitVec.add_zero] at e
  exact e

omit hp in
theorem Same.mp : mPrime σ₁ = mPrime σ₂ := by
  have ec : ctxI σ₁ = ctxI σ₂ := h.ctx
  have em : msgI σ₁ = msgI σ₂ := h.msg
  simp only [ctxI, msgI] at ec em
  simp only [mPrime]
  rw [ec, em, show ctxL σ₁ = ctxL σ₂ by simp only [ctxL, h.pub.a0]]

theorem Same.dv : Dv p σ₁ = Dv p σ₂ := by
  simp only [Dv, h.rv hp, h.pks hp, h.pkr hp, h.mp]

theorem Same.tv : Tv p σ₁ = Tv p σ₂ := by
  show (splitDigest p (Dv p σ₁)).2.1 = (splitDigest p (Dv p σ₂)).2.1
  rw [h.dv hp]

theorem Same.iv : Iv p σ₁ = Iv p σ₂ := by
  show (splitDigest p (Dv p σ₁)).2.2 = (splitDigest p (Dv p σ₂)).2.2
  rw [h.dv hp]

theorem Same.sigf : sigF p σ₁ = sigF p σ₂ := h.sig' (by rw [hp.sigLen]; omega_using [])

theorem Same.sigh : sigH p σ₁ = sigH p σ₂ := h.sig' (Nat.le_of_eq hp.sigLen.symm)

theorem Same.pkf : pkF p σ₁ = pkF p σ₂ := by
  simp only [pkF, h.sigf hp, h.dv hp, h.pks hp, h.tv hp, h.iv hp]

theorem Same.htv (j : Nat) : htV p σ₁ j = htV p σ₂ j := by
  simp only [htV, h.pkf hp, h.sigh hp, h.pks hp, h.tv hp, h.iv hp]

end

/-! ## The stack arguments -/

/-- The stack arguments, public in both runs from states that keep the
entry's memory, stack pointer and writable regions. -/
theorem agreeA {p : Params} {σ₁ σ₂ s₁ s₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hp : PubE σ₁ σ₂)
    (o₁ : Only12 σ₁ s₁) (o₂ : Only12 σ₂ s₂) {rs : List Reg} (hrs : Reg.r12 ∉ rs)
    (hr : ∀ r ∈ rs, σ₁.gpr r = σ₂.gpr r) : VG.Arm.Taint.Agree (argTaint rs 16) s₁ s₂ := by
  have wfA : ∀ {σ s : State}, VG p σ → Only12 σ s →
      s.sp.toNat + 16 ≤ 2 ^ 32 ∧ ∀ r ∈ s.wr, Region.Disjoint ⟨State.addr s.sp, 16⟩ r := fun hK o => by
    refine ⟨by rw [o.sp]; exact hK.spf, fun r hr => ?_⟩
    rw [o.wr, hK.wr, List.mem_singleton] at hr; subst hr
    rw [o.sp, ← Sign.args_eq]; exact hK.scr_args.symm
  refine agree_argTaint (fun r h => by rw [o₁.gpr r (fun e => hrs (e ▸ h)), o₂.gpr r (fun e => hrs (e ▸ h)), hr r h])
    (by rw [o₁.sp, o₂.sp, hp.sp]) (wfA hK₁ o₁) (wfA hK₂ o₂) ?_
  refine argMem_of (j := 4) (by rw [o₁.sp, o₂.sp, hp.sp]) (by rw [o₁.sp]; exact hK₁.spf) fun i hi => ?_
  rw [o₁.stackArg, o₂.stackArg]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega_using [hi]) with rfl | rfl | rfl | rfl
  exacts [hp.a0, hp.a1, hp.a2, hp.a3]

theorem only12_refl (σ : State) : Only12 σ σ := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-! ## The tests of the lengths -/

/-- `verify` in constant time, from its body's: two runs whose public data
agree test the lengths alike, and return 0 alike or run the body. -/
theorem verifyWith_ct_of {p : Params} (hS : Set4 p) (hp : VPar p) {b : Prog isa}
    (hbody : ∀ {σ₁ σ₂ : State}, VG p σ₁ → VG p σ₂ → Same p σ₁ σ₂ → ctxL σ₁ < 256 →
      RelCT isa (fun a b => Only12 σ₁ a ∧ Only12 σ₂ b) b fun _ _ => True) :
    ConstantTime isa (vgK p).pre (vgK p).pub (Impl.SlhDsa.Arm.Verify.verifyWith p b) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  have hK₁ : VG p s₁ := h₁
  have hK₂ : VG p s₂ := h₂
  have hP : PubE s₁ s₂ := hpub.1
  have hsl := hp.sigLt
  have eC : ctxL s₁ = ctxL s₂ := by simp only [ctxL, hP.a0]
  have eL : sigL s₁ = sigL s₂ := by simp only [sigL, hP.a2]
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Impl.SlhDsa.Arm.Verify.verifyWith p b) fun _ _ => True := by
    unfold Impl.SlhDsa.Arm.Verify.verifyWith
    refine relSeq (RelCT.mono (rel_agree (argTaint [] 16) (fun x y hx hy => by
        subst hx hy; exact agreeA hK₁ hK₂ hP (only12_refl _) (only12_refl _) (by decide) (fun _ h => nomatch h))
        TopTaint.ck_branch (fun a ha => by rw [ha]; exact chk1_ok hK₁) (fun b hb => by rw [hb]; exact chk1_ok hK₂))
        (fun _ _ h => h) fun _ _ _ => trivial)
      (fun a ha => by rw [ha]; exact chk1_ok hK₁) (fun b hb => by rw [hb]; exact chk1_ok hK₂) ?_
    refine RelCT.ite (fun a b ⟨⟨_, za⟩, ⟨_, zb⟩⟩ => by
        show some (!a.z) = some (!b.z); rw [za, zb, eC])
      (taintR [] (fun _ _ _ _ h => nomatch h) ck_ret0) ?_
    by_cases hc : ctxL s₁ < 256
    · refine RelCT.mono (P := fun (a b : State) => (Only12 s₁ a ∧ a.z = decide (ctxL s₁ < 256)) ∧
        (Only12 s₂ b ∧ b.z = decide (ctxL s₂ < 256))) ?_ (fun a b h => h.1) fun _ _ h => h
      refine relSeq (RelCT.mono (rel_agree (argTaint [] 16) (fun x y ⟨hx, _⟩ ⟨hy, _⟩ =>
          agreeA hK₁ hK₂ hP hx hy (by decide) (fun _ h => nomatch h)) (ck_chk2 hS)
          (fun a ⟨ha, _⟩ => chk2_ok (by omega_using [hsl]) hK₁ ha)
          (fun b ⟨hb, _⟩ => chk2_ok (by omega_using [hsl]) hK₂ hb)) (fun _ _ h => h) fun _ _ _ => trivial)
        (fun a ⟨ha, _⟩ => chk2_ok (by omega_using [hsl]) hK₁ ha)
        (fun b ⟨hb, _⟩ => chk2_ok (by omega_using [hsl]) hK₂ hb) ?_
      refine RelCT.ite (fun a b ⟨⟨_, za⟩, ⟨_, zb⟩⟩ => by
          show some (!a.z) = some (!b.z); rw [za, zb, eL])
        (taintR [] (fun _ _ _ _ h => nomatch h) ck_ret0) ?_
      by_cases hl : sigL s₁ = p.sigLen
      · exact RelCT.mono (hbody hK₁ hK₂ (Same.of_pub hpub hl) hc) (fun a b ⟨⟨⟨oa, _⟩, ⟨ob, _⟩⟩, _⟩ => ⟨oa, ob⟩)
          fun _ _ h => h
      · refine RelCT.of_false fun a b ⟨⟨⟨_, za⟩, _⟩, hz⟩ => hl ?_
        change some (!a.z) = some false at hz
        rw [za] at hz
        by_contra h; rw [decide_eq_false h] at hz; cases hz
    · refine RelCT.of_false fun a b ⟨⟨⟨_, za⟩, _⟩, hz⟩ => hc ?_
      change some (!a.z) = some false at hz
      rw [za] at hz
      by_contra h; rw [decide_eq_false h] at hz; cases hz
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## The calls -/

theorem ce_gpr (u : State) (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (u.callEntry.withRegions rd wr).gpr r = u.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ h]

theorem ce_mem (u : State) (rd wr : List Region) : (u.callEntry.withRegions rd wr).mem = u.mem := by
  rw [State.withRegions_mem, State.callEntry_mem]

theorem ce_sp (u v : State) (rd wr rd' wr' : List Region) (h : u.sp = v.sp) :
    (u.callEntry.withRegions rd wr).sp = (v.callEntry.withRegions rd' wr').sp := by
  simp only [State.withRegions_sp, State.callEntry_sp]; exact h

theorem wrs_eq {σ₁ σ₂ : State} (hP : PubE σ₁ σ₂) : wrs σ₂ = wrs σ₁ := by
  simp only [wrs, scrB, hP.a3]

/-- Two runs' calls of `forsPk` leak the same. -/
theorem fors_ct {p : Params} (hp : VS p) {c : Prog isa} (hv : Verified Arm.target c (forsPkContract p)) (fn : String)
    {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) :
    RelCT isa (fun a b => FPre p σ₁ a ∧ FPre p σ₂ b) (.call fn c) fun _ _ => True := by
  have hsl₁ := hS.sl
  have hsl₂ := hS.sl₂
  have hmd : p.mdLen + 2 ≤ p.m := by have h1 := hp.vp.m; have h2 := hp.vp.ti7; omega_using [h1, h2]
  refine RelCT.call hv.1 hv.2.1 [⟨at' (sigV σ₁) p.n, p.forsSigLen⟩] (wrs σ₁) fun a b ⟨ha, hb⟩ => ?_
  obtain ⟨q₁, c₁, w₁⟩ := fors_pre hp hK₁ hsl₁ ha
  obtain ⟨q₂, c₂, w₂⟩ := fors_pre hp hK₂ hsl₂ hb
  rw [show sigV σ₂ = sigV σ₁ from hS.pub.a1.symm, wrs_eq hS.pub] at q₂ c₂
  rw [wrs_eq hS.pub] at w₂
  refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
  have dg : ∀ {σ u : State}, FPre p σ u →
      bytesAt u.mem (at' (scrB σ) Layout.oDigest) (p.mdLen + 2) = (Dv p σ).take (p.mdLen + 2) :=
    fun hu => by rw [← hu.dig, bytesAt_take _ _ hmd]
  refine ⟨?_, ?_, ?_, ce_sp _ _ _ _ _ _ (by rw [ha.ctx.sp, hb.ctx.sp, hS.pub.sp]), ?_, ?_⟩
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.r0, hb.r0]; exact hS.pub.a3
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.r1, hb.r1]; simp only [sigV, hS.pub.a1]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.r2, hb.r2, hS.iv hp.vp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem,
      fors_sig hp hK₁ hsl₁ ha, fors_sig hp hK₂ hsl₂ hb, hS.sigf hp.vp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem, ha.r0, hb.r0, dg ha, dg hb,
      hS.dv hp.vp]

/-- Two runs' calls of `xmssPk` leak the same. -/
theorem xmss_ct {p : Params} (hp : VS p) {c : Prog isa} (hv : Verified Arm.target c (xmssPkContract p)) (fn : String)
    {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) {j : Nat} (hj : j < p.d) :
    RelCT isa (fun a b => LB p σ₁ j a ∧ LB p σ₂ j b) (.call fn c) fun _ _ => True := by
  have hsl₁ := hS.sl
  have hsl₂ := hS.sl₂
  refine RelCT.call hv.1 hv.2.1 [⟨at' (sigV σ₁) (p.n + p.forsSigLen + j * p.xmssSigLen), p.xmssSigLen⟩] (wrs σ₁)
    fun a b ⟨ha, hb⟩ => ?_
  obtain ⟨q₁, c₁, w₁⟩ := xmss_pre hp hK₁ hsl₁ hj ha
  obtain ⟨q₂, c₂, w₂⟩ := xmss_pre hp hK₂ hsl₂ hj hb
  rw [show sigV σ₂ = sigV σ₁ from hS.pub.a1.symm, wrs_eq hS.pub] at q₂ c₂
  rw [wrs_eq hS.pub] at w₂
  refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
  refine ⟨?_, ?_, ?_, ce_sp _ _ _ _ _ _ (by rw [ha.ctx.sp, hb.ctx.sp, hS.pub.sp]), ?_, ?_⟩
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.r0, hb.r0]; exact hS.pub.a3
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide)]
    apply BitVec.eq_of_toNat_eq; rw [ha.r1, hb.r1, hS.htv hp.vp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.r2, hb.r2]; simp only [sigV, hS.pub.a1]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem,
      xmss_sig hp hK₁ hsl₁ hj ha, xmss_sig hp hK₂ hsl₂ hj hb, hS.sigh hp.vp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem, ha.r0, hb.r0, ha.msg, hb.msg,
      hS.htv hp.vp]

/-! ## The layers -/

theorem layer_ct {p : Params} (hS4 : Set4 p) (hp : VS p)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns) (hF : VFnsOk p f)
    {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) {j : Nat} (hj : j < p.d) :
    RelCT isa (fun a b => LI p σ₁ j a ∧ LI p σ₂ j b) (Impl.SlhDsa.Arm.Verify.layerBody p f g)
      fun _ _ => True := by
  have hsl₁ := hS.sl
  have hsl₂ := hS.sl₂
  unfold Impl.SlhDsa.Arm.Verify.layerBody
  refine relSeq (taintR _ (fun x y ⟨hx, hy⟩ r hr => ?_) (TopTaint.ck_lblock hS4))
    (fun a ha => lb_ok hp hK₁ hj ha) (fun b hb => lb_ok hp hK₂ hj hb) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hx.ctx.r4, hy.ctx.r4]; exact hS.pub.a3
    · rw [hx.r5, hy.r5]; simp only [sigV, hS.pub.a1]
    · rw [hx.r6, hy.r6]
  refine relSeq (xmss_ct hp hF.xmss g.xmssPkName hK₁ hK₂ hS hj)
    (fun a ha => xmss_ok hp hF.xmss hF.xmssN _ hK₁ hsl₁ hj ha) (fun b hb => xmss_ok hp hF.xmss hF.xmssN _ hK₂ hsl₂ hj hb)
    (taintR _ (fun x y ⟨hx, hy⟩ r hr => ?_) (TopTaint.ck_next hS4))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [hx.r5, hy.r5]; simp only [sigV, hS.pub.a1]
  · rw [hx.r6, hy.r6]

theorem loop_ct {p : Params} (hS4 : Set4 p) (hp : VS p) (hd : encodable (BitVec.ofNat 32 p.d) = true)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns) (hF : VFnsOk p f)
    {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) :
    RelCT isa (fun a b => LI p σ₁ 0 a ∧ LI p σ₂ 0 b)
      (.loop (Impl.SlhDsa.Arm.Verify.layerBody p f g) .ne) fun _ _ => True := by
  have hd1 := hp.vp.d1
  have hsl₁ := hS.sl
  have hsl₂ := hS.sl₂
  refine RelCT.mono (RelCT.loop (I := fun n a b => ∃ j, j < p.d ∧ n = p.d - j ∧
      LI p σ₁ j a ∧ LI p σ₂ j b) (fun n => RelCT.exists_ fun j => ?_) p.d)
    (fun a b ⟨h₁, h₂⟩ => ⟨0, by omega_using [hd1], by omega_using [], h₁, h₂⟩) fun _ _ h => h
  by_cases hjn : j < p.d ∧ n = p.d - j
  · obtain ⟨hj, hn⟩ := hjn
    refine RelCT.mono (RelCT.wp (layer_ct hS4 hp g hF hK₁ hK₂ hS hj)
      (F₁ := fun (w : State) => LI p σ₁ (j + 1) w ∧ w.z = decide (j + 1 = p.d))
      (F₂ := fun (w : State) => LI p σ₂ (j + 1) w ∧ w.z = decide (j + 1 = p.d))
      fun a b ⟨ha, hb⟩ => ⟨layer_ok hp hd g hF.xmss hF.xmssN hK₁ hsl₁ hj ha,
        layer_ok hp hd g hF.xmss hF.xmssN hK₂ hsl₂ hj hb⟩)
      (fun a b h => ⟨h.2.2.1, h.2.2.2⟩) fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ?_
    refine ⟨by show some (!a.z) = some (!b.z); rw [za, zb], fun _ => trivial, fun h => ?_⟩
    have e : j + 1 ≠ p.d := by
      intro e; change some (!a.z) = some true at h; rw [za, decide_eq_true e] at h; cases h
    exact ⟨p.d - (j + 1), by omega_using [hn, hj, e], j + 1, by omega_using [hj, e], rfl, ha, hb⟩
  · exact RelCT.of_false fun a b ⟨h, h', _⟩ => hjn ⟨h, h'⟩

/-! ## The body -/

/-- Two runs of the body with the digest's hash `hD`, from entry states with
the same public data, leak the same, given the hash's two runs and what it
does from an entry state with the first run's `ctx_len` (which SHA2's needs). -/
theorem bodyWith_ct_of {p : Params} (hS4 : Set4 p) (hp : VS p) (hd : encodable (BitVec.ofNat 32 p.d) = true)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns) (hF : VFnsOk p f)
    {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) {hD : Prog isa}
    (hDok : ∀ σ t, VG p σ → sigL σ = p.sigLen → ctxL σ = ctxL σ₁ → Ctx p σ t → HRegs σ t →
      WP isa hD t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ ∧
        MidV p σ t')
    (hDct : RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p σ₂ b ∧ HRegs σ₂ b)) hD fun _ _ => True) :
    RelCT isa (fun a b => Only12 σ₁ a ∧ Only12 σ₂ b)
      (Impl.SlhDsa.Arm.Verify.verifyBodyWith p f g hD) fun _ _ => True := by
  have hsl₁ := hS.sl
  have hsl₂ := hS.sl₂
  rw [verifyBodyWith_eq]
  -- the first block
  refine relSeq (RelCT.mono (rel_agree (argTaint [.r0, .r1, .r2, .r3] 16) (fun x y hx hy =>
      agreeA hK₁ hK₂ hS.pub hx hy (by decide) fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        exacts [hS.pub.r0, hS.pub.r1, hS.pub.r2, hS.pub.r3]) (ck_vpro hS4)
      (fun a ha => pro_ok hp.nv hK₁ ha) (fun b hb => pro_ok hp.nv hK₂ hb)) (fun _ _ h => h) fun _ _ _ => trivial)
    (fun a ha => pro_ok hp.nv hK₁ ha) (fun b hb => pro_ok hp.nv hK₂ hb) ?_
  -- the digest
  have hl₂ : ctxL σ₂ = ctxL σ₁ := by simp only [ctxL, hS.pub.a0]
  refine relSeq hDct (fun a ⟨ca, ra⟩ => hDok σ₁ a hK₁ hsl₁ rfl ca ra)
    (fun b ⟨cb, rb⟩ => hDok σ₂ b hK₂ hsl₂ hl₂ cb rb) ?_
  -- the indices and the lanes
  refine relSeq (taintR _ (fun x y ⟨⟨cx, rx, _⟩, ⟨cy, ry, _⟩⟩ r hr => ?_) (TopTaint.ck_fblock hS4))
    (fun a ⟨ca, ra, da, ma⟩ => fblock_ok hp hK₁ ca ra da ma) (fun b ⟨cb, rb, db, mb⟩ => fblock_ok hp hK₂ cb rb db mb) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [cx.r4, cy.r4]; exact hS.pub.a3
    · rw [rx.r10, ry.r10]; simp only [sigV, hS.pub.a1]
  -- FORS
  refine relSeq (fors_ct hp hF.fors g.forsPkName hK₁ hK₂ hS)
    (fun a ha => fors_ok hp hF.fors hF.forsN _ hK₁ hsl₁ ha) (fun b hb => fors_ok hp hF.fors hF.forsN _ hK₂ hsl₂ hb) ?_
  -- the layers
  refine relSeq (taintR _ (fun x y ⟨hx, hy⟩ r hr => ?_) (TopTaint.ck_init hS4))
    (fun a ha => init_ok hp ha) (fun b hb => init_ok hp hb) ?_
  · simp only [List.mem_singleton] at hr; subst hr; rw [hx.r10, hy.r10]; simp only [sigV, hS.pub.a1]
  refine relSeq (loop_ct hS4 hp hd g hF hK₁ hK₂ hS)
    (fun a ha => loop_ok hp hd g hF.xmss hF.xmssN hK₁ hsl₁ ha)
    (fun b hb => loop_ok hp hd g hF.xmss hF.xmssN hK₂ hsl₂ hb) ?_
  exact taintR _ (fun x y ⟨hx, hy⟩ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx.ctx.r4, hy.ctx.r4]; exact hS.pub.a3) (ck_vtail hS4)

/-- Two runs of the body of `verify` with the digest's hash `hD`, given the
hash's own two runs. -/
theorem bodyWith_ct {p : Params} (hS4 : Set4 p) (hp : VS p) (hd : encodable (BitVec.ofNat 32 p.d) = true)
    {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns) (hF : VFnsOk p f)
    {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) {hD : Prog isa}
    (hDok : ∀ σ t, VG p σ → sigL σ = p.sigLen → Ctx p σ t → HRegs σ t →
      WP isa hD t fun t' => Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (at' (scrB σ) Layout.oDigest) p.m = Dv p σ ∧
        MidV p σ t')
    (hDct : RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p σ₂ b ∧ HRegs σ₂ b)) hD fun _ _ => True) :
    RelCT isa (fun a b => Only12 σ₁ a ∧ Only12 σ₂ b)
      (Impl.SlhDsa.Arm.Verify.verifyBodyWith p f g hD) fun _ _ => True :=
  bodyWith_ct_of hS4 hp hd g hF hK₁ hK₂ hS (fun σ t hK hsl _ => hDok σ t hK hsl) hDct

end VG.Proof.SlhDsa.Arm.VerifyTop
