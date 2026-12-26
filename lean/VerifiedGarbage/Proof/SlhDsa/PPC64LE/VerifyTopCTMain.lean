module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyTopBody
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyTopCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec

/-!
# SLH-DSA on PPC64LE, `verify`: constant time, and verified

Two runs whose public data agree (`vgK`'s `pub`), with a signature of
`sigLen` bytes, have the same values (`Same`): the digest, its indices, FORS's
public key, the layers' roots and the result. So they test `ctx_len` and
`sig_len` alike and return 0 alike or run the body (`verifyWith_ct_of`),
whose runs leak the same (`bodyWith_ct`, for any digest's hash `hD` whose
two runs leak the same, which SHA2's verification reuses; `body_ct`, SHAKE's):
the blocks by the taint analysis (`VerifyTopCT`), the digest by
`Top.hashM_ct`, and the calls of `forsPk` and `xmssPk` by their contracts
(`RelCT.call`), whose public data, the arguments, the signature's part and
the digest or the root at `oMsg`, are the same values of the inputs in both
runs, as the correctness proofs' states say (`VerifyTopFors`,
`VerifyTopLoop`). Then `verify_ct`, against `vgK`, and `verify_verified`,
against `verifyContract` (`vg_implies`), given that `forsPk` and `xmssPk`
are verified against their contracts and have no frames. As AArch64's
(`Proof/SlhDsa/AArch64/VerifyTopCTMain.lean`, `ScrubVerify.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.VerifyTop

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Impl.Sha3.PPC64LE.Pieces (Piece)
open VG.Proof.SlhDsa (layerTree)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.PPC64LE.KeyGen (Shake6 Set7)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (relSeq)
open VG.Proof.X25519.PPC64LE (eval_nonzero)

/-! ## Two runs' values -/

/-- Two runs' entry states whose public data agree, with a signature of
`sigLen` bytes. -/
structure Same (p : Params) (σ₁ σ₂ : State) : Prop where
  r3 : σ₁.gpr .r3 = σ₂.gpr .r3
  r4 : σ₁.gpr .r4 = σ₂.gpr .r4
  r5 : σ₁.gpr .r5 = σ₂.gpr .r5
  r6 : σ₁.gpr .r6 = σ₂.gpr .r6
  r7 : σ₁.gpr .r7 = σ₂.gpr .r7
  r8 : σ₁.gpr .r8 = σ₂.gpr .r8
  r9 : σ₁.gpr .r9 = σ₂.gpr .r9
  r10 : σ₁.gpr .r10 = σ₂.gpr .r10
  sp : σ₁.sp = σ₂.sp
  pk : pkI p σ₁ = pkI p σ₂
  msg : msgI σ₁ = msgI σ₂
  ctx : ctxI σ₁ = ctxI σ₂
  sig : sigI σ₁ = sigI σ₂
  sl : (σ₁.gpr .r9).toNat = p.sigLen

theorem Same.of_pub {p : Params} {σ₁ σ₂ : State} (h : (vgK p).pub σ₁ σ₂) (hsl : (σ₁.gpr .r9).toNat = p.sigLen) :
    Same p σ₁ σ₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2, hsl⟩

theorem sub_eq {m₁ m₂ : Mem} {a₁ a₂ : Addr} {L : Nat} (h : bytesAt m₁ a₁ L = bytesAt m₂ a₂ L) (ea : a₁ = a₂)
    {o k : Nat} (hk : o + k ≤ L) : bytesAt m₁ (a₁ + BitVec.ofNat 64 o) k = bytesAt m₂ (a₂ + BitVec.ofNat 64 o) k := by
  subst ea
  have e := congrArg (fun l => (l.drop o).take k) h
  rw [bytesAt_drop _ _ (show o ≤ L by omega), bytesAt_drop _ _ (show o ≤ L by omega),
    bytesAt_take _ _ (show k ≤ L - o by omega), bytesAt_take _ _ (show k ≤ L - o by omega)] at e
  exact e

section
variable {p : Params} (hp : VPar p) {σ₁ σ₂ : State} (h : Same p σ₁ σ₂)
include hp h

omit hp in
theorem Same.sig' {o k : Nat} (hk : o + k ≤ p.sigLen) :
    bytesAt σ₁.mem (σ₁.gpr .r8 + BitVec.ofNat 64 o) k = bytesAt σ₂.mem (σ₂.gpr .r8 + BitVec.ofNat 64 o) k := by
  have e := h.sig
  simp only [sigI] at e
  rw [← h.r9, h.sl] at e
  exact sub_eq e h.r8 hk

theorem Same.pks : PKs p σ₁ = PKs p σ₂ := by
  have e := sub_eq (o := 0) (k := p.n) h.pk h.r3 (by rw [hp.pk]; omega)
  simp only [BitVec.add_zero] at e
  exact e

theorem Same.pkr : PKr p σ₁ = PKr p σ₂ :=
  sub_eq (o := p.n) (k := p.n) h.pk h.r3 (by rw [hp.pk]; omega)

theorem Same.rv : Rv p σ₁ = Rv p σ₂ := by
  have e := h.sig' (o := 0) (k := p.n) (by rw [hp.sigLen]; omega)
  simp only [BitVec.add_zero] at e
  exact e

omit hp in
theorem Same.mp : Sign.mPrime σ₁ = Sign.mPrime σ₂ := by
  have ec : ctxI σ₁ = ctxI σ₂ := h.ctx
  have em : msgI σ₁ = msgI σ₂ := h.msg
  simp only [ctxI, msgI] at ec em
  simp only [Sign.mPrime]
  rw [ec, em, h.r7]

theorem Same.dv : Dv p σ₁ = Dv p σ₂ := by
  simp only [Dv, h.rv hp, h.pks hp, h.pkr hp, h.mp]

theorem Same.tv : Tv p σ₁ = Tv p σ₂ := by
  show (splitDigest p (Dv p σ₁)).2.1 = (splitDigest p (Dv p σ₂)).2.1
  rw [h.dv hp]

theorem Same.iv : Iv p σ₁ = Iv p σ₂ := by
  show (splitDigest p (Dv p σ₁)).2.2 = (splitDigest p (Dv p σ₂)).2.2
  rw [h.dv hp]

theorem Same.sigf : sigF p σ₁ = sigF p σ₂ := h.sig' (by rw [hp.sigLen]; omega)

theorem Same.sigh : sigH p σ₁ = sigH p σ₂ := h.sig' (Nat.le_of_eq hp.sigLen.symm)

theorem Same.pkf : pkF p σ₁ = pkF p σ₂ := by
  simp only [pkF, h.sigf hp, h.dv hp, h.pks hp, h.tv hp, h.iv hp]

theorem Same.htv (j : Nat) : htV p σ₁ j = htV p σ₂ j := by
  simp only [htV, h.pkf hp, h.sigh hp, h.pks hp, h.tv hp, h.iv hp]

theorem Same.vok : vOk p σ₁ = vOk p σ₂ := by
  simp only [vOk, h.htv hp, h.pkr hp]

end

/-! ## The test of the lengths -/

theorem chk_zero {x7 x9 : BitVec 64} {L : Nat} (h : (x7 >>> 8 ||| (x9 - BitVec.ofNat 64 L)) = 0) :
    x7.toNat < 256 ∧ x9 = BitVec.ofNat 64 L := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.mp h
  refine ⟨?_, ?_⟩
  · have := congrArg BitVec.toNat h1
    rw [Proof.X25519.PPC64LE.toNat_shr, BitVec.toNat_zero] at this
    omega
  · have := BitVec.sub_add_cancel x9 (BitVec.ofNat 64 L)
    rw [h2, BitVec.zero_add] at this
    exact this.symm

/-- `verify` in constant time, from its body's: two runs whose public data
agree test the lengths alike, and return 0 alike or run the body. -/
theorem verifyWith_ct_of {p : Params} (hS : Set7 p) {b : Prog isa}
    (hbody : ∀ {σ₁ σ₂ : State}, VG p σ₁ → VG p σ₂ → Same p σ₁ σ₂ → (σ₁.gpr .r7).toNat < 256 →
      RelCT isa (fun a b => (Only [.r11, .r12] σ₁ a ∧ a.lr = σ₁.lr) ∧ (Only [.r11, .r12] σ₂ b ∧ b.lr = σ₂.lr)) b
        fun _ _ => True) :
    ConstantTime isa (vgK p).pre (vgK p).pub (Impl.SlhDsa.PPC64LE.Verify.verifyWith p b) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  have hsl : p.sigLen < 2 ^ 31 := by rcases hS with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> decide
  have e7 : s₁.gpr .r7 = s₂.gpr .r7 := hpub.2.2.2.2.1
  have e9 : s₁.gpr .r9 = s₂.gpr .r9 := hpub.2.2.2.2.2.2.1
  have esp : s₁.sp = s₂.sp := hpub.2.2.2.2.2.2.2.2.1
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Impl.SlhDsa.PPC64LE.Verify.verifyWith p b) fun _ _ => True := by
    unfold Impl.SlhDsa.PPC64LE.Verify.verifyWith
    refine relSeq (ct_chk hS fun x y ⟨hx, hy⟩ => ⟨by rw [hx, hy, esp], fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hx hy; rcases hr with rfl | rfl
        · exact e7
        · exact e9⟩)
      (fun a ha => by rw [ha]; exact chk_wp (by omega) s₁) (fun b hb => by rw [hb]; exact chk_wp (by omega) s₂) ?_
    refine RelCT.ite (fun a b ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ => by
        rw [eval_nonzero, eval_nonzero, ha, hb, e7, e9])
      (ct_ret0 fun x y ⟨⟨⟨ox, _⟩, ⟨oy, _⟩⟩, _⟩ => ⟨by rw [ox.sp, oy.sp, esp], fun _ h => absurd h List.not_mem_nil⟩) ?_
    by_cases hl : (s₁.gpr .r7).toNat < 256 ∧ s₁.gpr .r9 = BitVec.ofNat 64 p.sigLen
    · have h9 : (s₁.gpr .r9).toNat = p.sigLen := by rw [hl.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact RelCT.mono (hbody h₁ h₂ (Same.of_pub hpub h9) hl.1)
        (fun a b ⟨⟨⟨oa, la, _⟩, ⟨ob, lb, _⟩⟩, _⟩ => ⟨⟨oa, la⟩, ⟨ob, lb⟩⟩) fun _ _ h => h
    · refine RelCT.of_false fun a b ⟨⟨⟨_, _, ha⟩, _⟩, hc⟩ => hl (chk_zero ?_)
      rw [eval_nonzero, ha, Option.some.injEq, bne_eq_false_iff_eq] at hc
      exact hc
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

theorem ce_gpr (u : State) (rd wr : List Region) {r : Reg} (h : r ∉ linkRegs) :
    (u.callEntry.withRegions rd wr).gpr r = u.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ h]

theorem ce_mem (u : State) (rd wr : List Region) : (u.callEntry.withRegions rd wr).mem = u.mem := by
  rw [State.withRegions_mem, State.callEntry_mem]

theorem ce_sp (u v : State) (rd wr rd' wr' : List Region) (h : u.sp = v.sp) :
    (u.callEntry.withRegions rd wr).sp = (v.callEntry.withRegions rd' wr').sp := by
  rw [State.withRegions_sp, State.withRegions_sp, State.callEntry_sp, State.callEntry_sp, h]

/-! ## `forsPk` -/

/-- Two runs' calls of `forsPk` leak the same. -/
theorem fors_ct {p : Params} (hp : VPar p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hfp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) (forsPkContract p))
    (fn : String) {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) :
    RelCT isa (fun a b => FPre p σ₁ a ∧ FPre p σ₂ b) (.call fn (Impl.SlhDsa.PPC64LE.Verify.forsPk p f))
      fun _ _ => True := by
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .r9).toNat = p.sigLen := by rw [← hS.r9]; exact hsl₁
  have hmd : p.mdLen + 2 ≤ p.m := by have := hp.m; have := hp.ti7; omega
  refine RelCT.call hfp.1 hfp.2.1 [⟨σ₁.gpr .r8 + BitVec.ofNat 64 p.n, p.forsSigLen⟩]
    [⟨σ₁.gpr .r10, scratchLen⟩, ⟨σ₁.gpr .r10, 0⟩] fun a b ⟨ha, hb⟩ => ?_
  obtain ⟨q₁, c₁, w₁⟩ := fors_pre hp hK₁ hsl₁ ha
  obtain ⟨q₂, c₂, w₂⟩ := fors_pre hp hK₂ hsl₂ hb
  rw [← hS.r8, ← hS.r10] at q₂ c₂
  rw [← hS.r10] at w₂
  refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
  have dg : ∀ {σ u : State}, FPre p σ u →
      bytesAt u.mem (at' (σ.gpr .r10) Layout.oDigest) (p.mdLen + 2) = (Dv p σ).take (p.mdLen + 2) :=
    fun hu => by rw [← hu.dig, bytesAt_take _ _ hmd]
  refine ⟨?_, ?_, ?_, ce_sp _ _ _ _ _ _ (by rw [ha.ctx.sp, hb.ctx.sp, hS.sp]), ?_, ?_⟩
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.r3, hb.r3, hS.r10]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.r4, hb.r4, hS.r8]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.r5, hb.r5, hS.iv hp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem, ha.r4, hb.r4,
      fors_sig hp hK₁ hsl₁ ha, fors_sig hp hK₂ hsl₂ hb, hS.sigf hp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem, ha.r3, hb.r3, dg ha, dg hb, hS.dv hp]

/-! ## The layers -/

/-- After a layer's call of `xmssPk`. -/
structure LC (p : Params) (σ : State) (j : Nat) (w : State) : Prop where
  sp : w.sp = σ.sp
  r20 : w.gpr .r20 = σ.gpr .r8 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  r21 : w.gpr .r21 = BitVec.ofNat 64 j

theorem xmss_wp {p : Params} (hp : VPar p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true) (fn : String)
    {σ u : State} (hK : VG p σ) (hsl : (σ.gpr .r9).toNat = p.sigLen) {j : Nat} (hj : j < p.d) (hu : LB p σ j u) :
    WP isa (.call fn (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f)) u (LC p σ j) := by
  obtain ⟨q, c, w⟩ := xmss_pre hp hK hsl hj hu
  exact WP.call hxp.1 q c w (fun s' _ _ hsp _ hpres _ _ =>
    ⟨by rw [hsp, hu.ctx.sp], by rw [hpres .r20 (by decide), hu.r20], by rw [hpres .r21 (by decide), hu.r21]⟩) hxn

/-- Two runs' calls of `xmssPk` leak the same. -/
theorem xmss_ct {p : Params} (hp : VPar p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p)) (fn : String)
    {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) {j : Nat} (hj : j < p.d) :
    RelCT isa (fun a b => LB p σ₁ j a ∧ LB p σ₂ j b) (.call fn (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f))
      fun _ _ => True := by
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .r9).toNat = p.sigLen := by rw [← hS.r9]; exact hsl₁
  refine RelCT.call hxp.1 hxp.2.1
    [⟨σ₁.gpr .r8 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen), p.xmssSigLen⟩]
    [⟨σ₁.gpr .r10, scratchLen⟩, ⟨σ₁.gpr .r10, 0⟩] fun a b ⟨ha, hb⟩ => ?_
  obtain ⟨q₁, c₁, w₁⟩ := xmss_pre hp hK₁ hsl₁ hj ha
  obtain ⟨q₂, c₂, w₂⟩ := xmss_pre hp hK₂ hsl₂ hj hb
  rw [← hS.r8, ← hS.r10] at q₂ c₂
  rw [← hS.r10] at w₂
  refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
  refine ⟨?_, ?_, ?_, ce_sp _ _ _ _ _ _ (by rw [ha.ctx.sp, hb.ctx.sp, hS.sp]), ?_, ?_⟩
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.r3, hb.r3, hS.r10]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.r4, hb.r4, hS.htv hp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.r5, hb.r5, hS.r8]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem, ha.r5, hb.r5,
      xmss_sig hp hK₁ hsl₁ hj ha, xmss_sig hp hK₂ hsl₂ hj hb, hS.sigh hp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem, ha.r3, hb.r3, ha.msg, hb.msg,
      hS.htv hp]

theorem layer_ct {p : Params} (hS7 : Set7 p) (hp : VPar p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns) {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂)
    {j : Nat} (hj : j < p.d) :
    RelCT isa (fun a b => LI p σ₁ j a ∧ LI p σ₂ j b) (Impl.SlhDsa.PPC64LE.Verify.layerBody p f g)
      fun _ _ => True := by
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .r9).toNat = p.sigLen := by rw [← hS.r9]; exact hsl₁
  unfold Impl.SlhDsa.PPC64LE.Verify.layerBody
  refine relSeq (ct_lblock hS7 fun x y ⟨hx, hy⟩ => ⟨by rw [hx.ctx.sp, hy.ctx.sp, hS.sp], fun r hr => ?_⟩)
    (fun a ha => lb_wp hp hK₁ hj ha) (fun b hb => lb_wp hp hK₂ hj hb) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hx.ctx.r19, hy.ctx.r19, hS.r10]
    · rw [hx.r20, hy.r20, hS.r8]
    · rw [hx.r21, hy.r21]
  refine relSeq (xmss_ct hp hxp g.xmssPkName hK₁ hK₂ hS hj)
    (fun a ha => xmss_wp hp hxp hxn _ hK₁ hsl₁ hj ha) (fun b hb => xmss_wp hp hxp hxn _ hK₂ hsl₂ hj hb)
    (ct_next hS7 fun x y ⟨hx, hy⟩ => ⟨by rw [hx.sp, hy.sp, hS.sp], fun r hr => ?_⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [hx.r20, hy.r20, hS.r8]
  · rw [hx.r21, hy.r21]

theorem loop_ct {p : Params} (hS7 : Set7 p) (hp : VPar p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns) {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) :
    RelCT isa (fun a b => LI p σ₁ 0 a ∧ LI p σ₂ 0 b)
      (.loop (Impl.SlhDsa.PPC64LE.Verify.layerBody p f g) (.nonzero .d .r9)) fun _ _ => True := by
  have hd := hp.d22
  have hd1 := hp.d1
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .r9).toNat = p.sigLen := by rw [← hS.r9]; exact hsl₁
  refine RelCT.mono (RelCT.loop (I := fun n a b => ∃ j, j < p.d ∧ n = p.d - j ∧
      LI p σ₁ j a ∧ LI p σ₂ j b) (fun n => RelCT.exists_ fun j => ?_) p.d)
    (fun a b ⟨h₁, h₂⟩ => ⟨0, by omega, by omega, h₁, h₂⟩) fun _ _ h => h
  by_cases hjn : j < p.d ∧ n = p.d - j
  · obtain ⟨hj, hn⟩ := hjn
    refine RelCT.mono (RelCT.wp (layer_ct hS7 hp hxp hxn g hK₁ hK₂ hS hj) (F₁ := fun (w : State) =>
        LI p σ₁ (j + 1) w ∧ w.gpr .r9 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 p.d)
      (F₂ := fun (w : State) => LI p σ₂ (j + 1) w ∧ w.gpr .r9 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 p.d)
      fun a b ⟨ha, hb⟩ => ⟨layer_ok hp hxp hxn g hK₁ hsl₁ hj ha, layer_ok hp hxp hxn g hK₂ hsl₂ hj hb⟩)
      (fun a b h => ⟨h.2.2.1, h.2.2.2⟩) fun a b ⟨_, ⟨ha, h9a⟩, ⟨hb, h9b⟩⟩ => ?_
    rw [eval_nonzero, eval_nonzero, h9a, h9b]
    refine ⟨rfl, fun _ => trivial, fun h => ⟨p.d - (j + 1), ?_, j + 1, ?_, rfl, ha, hb⟩⟩ <;>
    · by_cases e : j + 1 = p.d
      · rw [e, BitVec.sub_self] at h; simp at h
      · omega
  · exact RelCT.of_false fun a b ⟨h, h', _⟩ => hjn ⟨h, h'⟩

/-! ## The body -/

theorem not1112 : ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10], r ∉ [Reg.r11, .r12] := by decide

/-- Two runs of the body with the digest's hash `hD`, from entry states with
the same public data, leak the same, given the hash's two runs. -/
theorem bodyWith_ct {p : Params} (hS7 : Set7 p) (hp : VPar p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hfp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) (forsPkContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Verify.forsPk p f).noFrames = true)
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns)
    {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) {hD : Prog isa}
    (hDok : ∀ σ t, VG p σ → (σ.gpr .r9).toNat = p.sigLen → Ctx p σ t → HRegs σ t →
      WP isa hD t fun t' => Ctx p σ t' ∧ bytesAt t'.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ)
    (hDct : RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p σ₂ b ∧ HRegs σ₂ b)) hD fun _ _ => True)
    (hprep : TreeBase.PrepOk p f.prep) (hpct : TreeBase.PrepCT f.prep) :
    RelCT isa (fun a b => (Only [.r11, .r12] σ₁ a ∧ a.lr = σ₁.lr) ∧ (Only [.r11, .r12] σ₂ b ∧ b.lr = σ₂.lr))
      (Impl.SlhDsa.PPC64LE.Verify.verifyBodyWith p f g hD) fun _ _ => True := by
  have hz := Sz.of_vpar hp
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .r9).toNat = p.sigLen := by rw [← hS.r9]; exact hsl₁
  have e : ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10], σ₁.gpr r = σ₂.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hS.r3, hS.r4, hS.r5, hS.r6, hS.r7, hS.r8, hS.r9, hS.r10]
  rw [verifyBodyWith_eq]
  -- the first block
  refine relSeq (ct_pro hS7 fun x y ⟨hx, hy⟩ => ⟨by rw [hx.1.sp, hy.1.sp, hS.sp], fun r hr => by
      rw [hx.1.get r (not1112 r hr), hy.1.get r (not1112 r hr), e r hr]⟩)
    (fun a ha => pro_ok hz hK₁ ha.1 ha.2) (fun b hb => pro_ok hz hK₂ hb.1 hb.2) ?_
  -- the digest
  refine relSeq hDct (fun a ⟨ca, ra⟩ => hDok σ₁ a hK₁ hsl₁ ca ra) (fun b ⟨cb, rb⟩ => hDok σ₂ b hK₂ hsl₂ cb rb) ?_
  -- `thash4`'s table
  have hfit : (σ₁.gpr .r10).toNat + 65536 ≤ 2 ^ 64 := by have := hK₁.f_scr; simpa [scratchLen] using this
  refine relSeq (hpct (S := σ₁.gpr .r10) (sp := σ₁.sp) hfit
      (fun a ⟨ca, _⟩ => ⟨ca.r19, ca.sp, by rw [ca.wr, hK₁.wr]; simp [scratchLen]⟩)
      (fun b ⟨cb, _⟩ => ⟨by rw [cb.r19, hS.r10], by rw [cb.sp, hS.sp],
        by rw [cb.wr, hK₂.wr, ← hS.r10]; simp [scratchLen]⟩))
    (fun a ⟨ca, da⟩ => prep_step hz.n32 hprep hK₁ ca da hp.m64)
    (fun b ⟨cb, db⟩ => prep_step hz.n32 hprep hK₂ cb db hp.m64) ?_
  -- the indices and the lanes
  refine relSeq (ct_fblock hS7 fun x y ⟨⟨cx, _⟩, ⟨cy, _⟩⟩ => ⟨by rw [cx.sp, cy.sp, hS.sp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [cx.r19, cy.r19, hS.r10]
      · rw [cx.r24, cy.r24, hS.r8]⟩)
    (fun a ⟨ca, da, ta⟩ => fblock_ok hp hK₁ ca da ta) (fun b ⟨cb, db, tb⟩ => fblock_ok hp hK₂ cb db tb) ?_
  -- FORS
  refine relSeq (fors_ct hp hfp g.forsPkName hK₁ hK₂ hS)
    (fun a ha => fors_ok hp hfp hfn _ hK₁ hsl₁ ha) (fun b hb => fors_ok hp hfp hfn _ hK₂ hsl₂ hb) ?_
  -- the layers
  refine relSeq (ct_init hS7 fun x y ⟨hx, hy⟩ => ⟨by rw [hx.ctx.sp, hy.ctx.sp, hS.sp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hx.ctx.r24, hy.ctx.r24, hS.r8]⟩)
    (fun a ha => init_wp hp hK₁ ha) (fun b hb => init_wp hp hK₂ hb) ?_
  refine relSeq (loop_ct hS7 hp hxp hxn g hK₁ hK₂ hS)
    (fun a ha => loop_ok hp hxp hxn g hK₁ hsl₁ ha) (fun b hb => loop_ok hp hxp hxn g hK₂ hsl₂ hb) ?_
  exact ct_tail hS7 fun x y ⟨hx, hy⟩ => ⟨by rw [hx.ctx.sp, hy.ctx.sp, hS.sp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx.ctx.r19, hy.ctx.r19, hS.r10]⟩

/-- The registers SHAKE's digest reads. -/
theorem hashRegs_sub (p : Params) :
    ∀ r ∈ Proof.Sha3.PPC64LE.Pieces.hashRegs .r28 .r19 (dPieces p ++ Top.mPieces),
      r ∈ [Reg.r19, .r20, .r21, .r22, .r23, .r24, .r28] := by
  intro r hr
  simp only [Proof.Sha3.PPC64LE.Pieces.hashRegs, dPieces, Impl.SlhDsa.PPC64LE.Shake.piece, Top.mPieces,
    List.cons_append, List.nil_append, List.flatMap_cons, Piece.regs, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Two runs of the body (SHAKE) from entry states with the same public data leak the same. -/
theorem body_ct {p : Params} (hS7 : Set7 p) (hp : VPar p) (hsh : p.family = .shake)
    {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hfp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) (forsPkContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Verify.forsPk p f).noFrames = true)
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns) (hpr : f.prep = .block [])
    {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) :
    RelCT isa (fun a b => (Only [.r11, .r12] σ₁ a ∧ a.lr = σ₁.lr) ∧ (Only [.r11, .r12] σ₂ b ∧ b.lr = σ₂.lr))
      (Impl.SlhDsa.PPC64LE.Verify.verifyBody p f g) fun _ _ => True := by
  have hz := Sz.of_vpar hp
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .r9).toNat = p.sigLen := by rw [← hS.r9]; exact hsl₁
  refine bodyWith_ct hS7 hp hfp hfn hxp hxn g hK₁ hK₂ hS
    (fun _ _ hK hsl c r => hash_ok hz hsh hp.m64 hK hsl c r) ?_
    (by rw [hpr]; exact TreeBase.prepOk_shake hsh) (by rw [hpr]; exact KeyGen.prepCT_shake)
  refine Top.hashM_ct fun a b ⟨⟨ca, ra⟩, ⟨cb, rb⟩⟩ =>
    ⟨hashIn hz hp.m64 hK₁ hsl₁ ca ra, hashIn hz hp.m64 hK₂ hsl₂ cb rb, by rw [ca.sp, cb.sp, hS.sp],
      fun r hr => ?_⟩
  have hm := hashRegs_sub p r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ca.r19, cb.r19, hS.r10]
  · rw [ra.r20, rb.r20, hS.r4]
  · rw [ra.r21, rb.r21, hS.r5]
  · rw [ra.r22, rb.r22, hS.r6]
  · rw [ra.r23, rb.r23, hS.r7]
  · rw [ca.r24, cb.r24, hS.r8]
  · rw [ca.r28, cb.r28, hS.r10]

/-- `verify` is constant time, given that `forsPk` and `xmssPk` are: its
timing depends only on its public data, the pointers, the lengths and the
bytes of its inputs. -/
theorem verify_ct {p : Params} (hS7 : Set7 p) (hp : VPar p) (hsh : p.family = .shake)
    {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hfp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) (forsPkContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Verify.forsPk p f).noFrames = true)
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns) (hpr : f.prep = .block []) :
    ConstantTime isa (vgK p).pre (vgK p).pub (Impl.SlhDsa.PPC64LE.Verify.verify p f g) :=
  verifyWith_ct_of hS7 fun hK₁ hK₂ hS _ => body_ct hS7 hp hsh hfp hfn hxp hxn g hpr hK₁ hK₂ hS

/-! ## The contract -/

/-- A state of `verifyContract`'s precondition. -/
def verifySat (p : Params) : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r6 => 0x3000 | .r8 => 0x4000 | .r10 => 0x100000000 | _ => 0
  lr := 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.pkLen⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩]
  wr := [⟨0x100000000, scratchWords * 8⟩]

theorem verifySat_pre {p : Params} (hz : Sz p) :
    (Spec.SlhDsa.verifyContract p PPC64LE.abi 48).pre (verifySat p) := by
  have hn := hz.n32
  have hpk : p.pkLen ≤ 64 := by simp only [Params.pkLen]; omega
  sig_pre [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, PPC64LE.abi, VG.PPC64LE.argRegs, verifySat]
  sig_and_intros
  all_goals first
    | rfl
    | omega
    | (simp only [BitVec.reduceToNat]; omega)
    | (simp only [scratchWords, BitVec.reduceToNat]; omega)
    | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
    | (apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [scratchWords, BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [scratchWords, BitVec.reduceToNat] <;> omega)
    | (apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [scratchWords, BitVec.reduceAdd, BitVec.reduceToNat] <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
        simp only [BitVec.reduceAdd, BitVec.reduceToNat] <;> omega)

theorem vleak_inj : ∀ {a b : List Byte}, leakBytes a = leakBytes b → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [leakBytes, List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, vleak_inj h.2]
  | [], _ :: _, h => by simp [leakBytes] at h
  | _ :: _, [], h => by simp [leakBytes] at h

theorem vg_implies {p : Params} (hz : Sz p) : (vgK p).Implies (verifyContract p PPC64LE.abi 48) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨verifySat p, verifySat_pre hz⟩⟩
  · sig_pre [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, PPC64LE.abi, VG.PPC64LE.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 _ _ _ _ _ a13 a14 a15 a16
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, h⟩
  · sig_post [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, PPC64LE.abi, VG.PPC64LE.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, PPC64LE.abi, VG.PPC64LE.argRegs] at h
    obtain ⟨hsp, elk, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    have e := vleak_inj elk
    rw [← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9] at e
    obtain ⟨e3, eSig⟩ := List.append_inj e (by simp [bytesAt])
    obtain ⟨e2, eCtx⟩ := List.append_inj e3 (by simp [bytesAt])
    obtain ⟨ePk, eMsg⟩ := List.append_inj e2 (by simp [bytesAt])
    refine ⟨h3, h4, h5, h6, h7, h8, h9, h10, hsp, ?_, ?_, ?_, ?_⟩
    · show bytesAt _ _ _ = bytesAt _ _ _
      rw [ePk, h3]
    · show bytesAt _ _ _ = bytesAt _ _ _
      rw [eMsg, h4, h5]
    · show bytesAt _ _ _ = bytesAt _ _ _
      rw [eCtx, h6, h7]
    · show bytesAt _ _ _ = bytesAt _ _ _
      rw [eSig, h8, h9]

/-! ## `Verified` -/

/-- `vg_slhdsa_shake_*_verify` for a SHAKE parameter set `p`, over any
`forsPk` and `xmssPk` verified against their contracts (and without frames),
meets `verifyContract` in constant time. -/
theorem verify_verified {p : Params} (hS : Shake6 p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hfp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) (forsPkContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Verify.forsPk p f).noFrames = true)
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns) (hpr : f.prep = .block []) :
    Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.verify p f g) (Spec.SlhDsa.verifyContract p PPC64LE.abi 48) :=
  have hp : VPar p := X86_64.VerifyTop.S6.par hS
  Verified.of_correct (verify_correct hp hS.shake hfp hfn hxp hxn g hpr)
    (verify_ct (.inl hS) hp hS.shake hfp hfn hxp hxn g hpr) (vg_implies (Sz.of_vpar hp))

end VG.Proof.SlhDsa.PPC64LE.VerifyTop
