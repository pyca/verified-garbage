module

-- separate module: verify's hash of the message, over sign's SHA2 assembly and verify's body proofs

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyTopCTMain
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignSha2
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sha2Mid
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA-SHA2-128s on PPC64LE: `verify`

The digest's hash (`Proof/SlhDsa/PPC64LE/Sha2Hash.lean`) in the context of
`verify`'s body (`verifyEnv`, from both runs' entry states), as
`bodyWith_ok` takes it (`hashDv_ok`) and in two runs (`hashDv_ct`); then
`verifySha2_verified`, against `verifyContract`. As AArch64's
(`Proof/SlhDsa/AArch64/VerifySha2.lean`).

SHA-256's message length must fit its counter, so the hash needs
`ctx_len < 256`, which `verifyWith` tests before the body: `bodyWith_ct`'s
hypothesis on the hash is for every entry state, so the body's two runs are
restated here from the two entry states' hashes (`bodyWith_ct2`), as
`bodyWith_ct` proves them.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.VerifyTop

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Impl.SlhDsa.PPC64LE.Sha2 (oKp oHs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.PPC64LE.KeyGen (Set7 untouched)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (relSeq)
open VG.Proof.SlhDsa.PPC64LE.Sha2Hash (HEnv)
open VG.Proof.SlhDsa.PPC64LE.Sign (hsrc hMsg_sha2 len_add_le par_128s covers_of_mem SCR PROT)

/-! ## The context of `verify`'s hash -/

section
variable {p : Params} {σ₁ σ₂ : State}

theorem Same.e (hS : Same p σ₁ σ₂) : ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10], σ₂.gpr r = σ₁.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hS.r3.symm, hS.r4.symm, hS.r5.symm, hS.r6.symm, hS.r7.symm, hS.r8.symm, hS.r9.symm, hS.r10.symm]

/-- The entry state's one run: the same public data. -/
theorem Same.refl (σ : State) (hsl : (σ.gpr .r9).toNat = p.sigLen) : Same p σ σ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsl⟩

theorem vfree_eq (hS : Same p σ₁ σ₂) : Free σ₂ = Free σ₁ := by
  funext r; simp only [Free, SCR, PROT, hS.r10, hS.sp]

theorem vregs_val {σ t : State} (hc : Ctx p σ t) (hr : HRegs σ t) :
    ∀ r ∈ [Reg.r20, .r21, .r22, .r23, .r24], t.gpr r = σ.gpr (hsrc r) := by
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  exacts [hr.r20, hr.r21, hr.r22, hr.r23, hc.r24]

theorem vhsrc_mem : ∀ r ∈ [Reg.r20, .r21, .r22, .r23, .r24], hsrc r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10] := by
  decide

theorem vhregs_call {σ t t' : State} (hr : HRegs σ t) (hcs : ∀ r ∈ preserved, t'.gpr r = t.gpr r) : HRegs σ t' :=
  ⟨by rw [hcs .r20 (by decide), hr.r20], by rw [hcs .r21 (by decide), hr.r21],
    by rw [hcs .r22 (by decide), hr.r22], by rw [hcs .r23 (by decide), hr.r23]⟩

/-- A region of `scratch` past `PROT` is free. -/
theorem vfree_scr (σ : State) {o l : Nat} (h₁ : Layout.oTop + 256 ≤ o) (h₂ : o + l ≤ 65536) :
    Free σ ⟨at' (σ.gpr .r10) o, l⟩ :=
  .inl ⟨Offset.sub_base _ (by simp only [scratchLen]; omega),
    Offset.disjoint _ (.inr h₁) (by omega) (by simp only [Layout.oTop]; omega)⟩

/-- The context of the digest's hash in two runs of `verify`, from the entry
states `σ₁` and `σ₂` (or one, `σ₁ = σ₂`). -/
def verifyEnv (hz : Sz p) (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) : HEnv where
  S := σ₁.gpr .r10
  SP := σ₁.sp
  C t := (Ctx p σ₁ t ∧ HRegs σ₁ t) ∨ (Ctx p σ₂ t ∧ HRegs σ₂ t)
  Free := Free σ₁
  R := [.r20, .r21, .r22, .r23, .r24]
  val r := σ₁.gpr (hsrc r)
  sp := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.sp
    · rw [c.sp, hS.sp]
  r19 := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.r19
    · rw [c.r19, hS.r10]
  cst := fun h r hr => by
    rcases h with ⟨c, h⟩ | ⟨c, h⟩
    · exact vregs_val c h r hr
    · rw [vregs_val c h r hr, hS.e _ (vhsrc_mem r hr)]
  call := fun h hrd hwr hsp hcs hf hfr => by
    rcases h with ⟨c, r⟩ | ⟨c, r⟩
    · exact .inl ⟨c.of_cs hz.n32 hK₁ hrd hwr hsp hcs hf hfr, vhregs_call r hcs⟩
    · exact .inr ⟨c.of_cs hz.n32 hK₂ hrd hwr hsp hcs hf (by rw [vfree_eq hS]; exact hfr), vhregs_call r hcs⟩
  wk := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.wr, hK₁.wr]; simp [scratchLen]
    · rw [c.wr, hK₂.wr, ← hS.r10]; simp [scratchLen]
  workFree := fun h₁ h₂ => vfree_scr σ₁ (by rw [Sha2Hash.HEnv.oKp_eq] at h₁; simp only [Layout.oTop]; omega)
    (by rw [Sha2Hash.HEnv.oHs_eq] at h₂; omega)
  stkFree := .inr fun _ h => h
  stkScr := hK₁.stk_scr
  sp48 := hK₁.sp

variable (hz : Sz p) (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂)

theorem venv_val (r : Reg) : (verifyEnv hz hK₁ hK₂ hS).val r = σ₁.gpr (hsrc r) := rfl
theorem venv_S : (verifyEnv hz hK₁ hK₂ hS).S = σ₁.gpr .r10 := rfl

theorem venv_R : ∀ r ∈ [Reg.r20, .r21, .r22, .r23, .r24], r ∈ (verifyEnv hz hK₁ hK₂ hS).R := fun _ h => h

include hK₁ hK₂ hS in
/-- Both runs' regions are the same. -/
theorem vregs_eq : σ₂.rd ++ σ₂.wr = σ₁.rd ++ σ₁.wr := by
  rw [hK₁.rd, hK₂.rd, hK₁.wr, hK₂.wr, ← hS.r3, ← hS.r4, ← hS.r5, ← hS.r6, ← hS.r7, ← hS.r8, ← hS.r9, ← hS.r10]

/-- A piece the hash reads: in the entry states' regions, apart from
`scratch` and the stack. -/
theorem venv_piece {a : Addr} {l : Nat} (hl : l < 2 ^ 64) (h₁ : PPC64LE.Covers [⟨a, l⟩] (σ₁.rd ++ σ₁.wr))
    (hd : Region.Disjoint ⟨a, l⟩ ⟨σ₁.gpr .r10, scratchLen⟩) (hs : (below σ₁.sp 48).Disjoint ⟨a, l⟩) :
    (verifyEnv hz hK₁ hK₂ hS).Piece a l :=
  ⟨fun t h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.rd, c.wr]; exact h₁
    · rw [c.rd, c.wr, vregs_eq hK₁ hK₂ hS]; exact h₁,
    hd.sub_right (Offset.sub_base _ (by rw [Sha2Hash.HEnv.oHs_eq]; simp only [scratchLen]; omega)), hs, hl⟩

theorem venv_ctx (h7 : (σ₁.gpr .r7).toNat < 256) :
    (verifyEnv hz hK₁ hK₂ hS).Piece ((verifyEnv hz hK₁ hK₂ hS).val .r22) ((verifyEnv hz hK₁ hK₂ hS).val .r23).toNat :=
  venv_piece hz hK₁ hK₂ hS (by show (σ₁.gpr .r7).toNat < 2 ^ 64; omega)
    (covers_of_mem (by rw [hK₁.rd]; simp [verifyEnv, hsrc])) hK₁.ctx_scr hK₁.stk_ctx

theorem venv_msg :
    (verifyEnv hz hK₁ hK₂ hS).Piece ((verifyEnv hz hK₁ hK₂ hS).val .r20) ((verifyEnv hz hK₁ hK₂ hS).val .r21).toNat :=
  venv_piece hz hK₁ hK₂ hS (BitVec.isLt _)
    (covers_of_mem (by rw [hK₁.rd]; simp [verifyEnv, hsrc])) hK₁.msg_scr hK₁.stk_msg

/-- `R`, the signature's first 16 bytes. -/
theorem vsig_sub (h16 : 16 ≤ (σ₁.gpr .r9).toNat) :
    Region.Sub ⟨σ₁.gpr .r8, 16⟩ ⟨σ₁.gpr .r8, (σ₁.gpr .r9).toNat⟩ := Region.sub_prefix h16

theorem venv_R16 (h16 : 16 ≤ (σ₁.gpr .r9).toNat) :
    (verifyEnv hz hK₁ hK₂ hS).Piece ((verifyEnv hz hK₁ hK₂ hS).val .r24) 16 :=
  venv_piece hz hK₁ hK₂ hS (by decide)
    (PPC64LE.Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨(⟨σ₁.gpr .r8, (σ₁.gpr .r9).toNat⟩ : Region), by rw [hK₁.rd]; simp, 0, by simp [verifyEnv, hsrc],
        by simp only [Nat.zero_add]; exact h16⟩)
    (hK₁.sig_scr.sub_left (vsig_sub h16)) (hK₁.stk_sig.sub_right (vsig_sub h16))

/-- `M′`'s length, with the 50 bytes the hash puts before it. -/
theorem vmsg_len (hK : VG p σ₁) (h7 : (σ₁.gpr .r7).toNat < 256) :
    50 + (σ₁.gpr .r7).toNat + (σ₁.gpr .r5).toNat < 2 ^ 64 := by
  by_cases h0 : (σ₁.gpr .r5).toNat = 0
  · omega
  · have := len_add_le hK.msg_scr hK.f_msg hK.f_scr (by simp only [scratchLen]; omega) (by omega)
    simp only [scratchLen] at this; omega

end

/-! ## The digest -/

section
variable {p : Params} {σ t : State}

/-- The digest's room is free. -/
theorem vdigest_free (σ : State) : Free σ ⟨at' (σ.gpr .r10) Layout.oDigest, 32⟩ :=
  vfree_scr σ (by simp only [Layout.oTop, Layout.oDigest]; omega) (by simp only [Layout.oDigest]; omega)

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`. -/
theorem hashDv_ok (hp : p = sha2_128s) (hK : VG p σ) (h7 : (σ.gpr .r7).toNat < 256)
    (hsl : (σ.gpr .r9).toNat = p.sigLen) (hc : Ctx p σ t) (hr : HRegs σ t) :
    WP isa (Impl.SlhDsa.PPC64LE.Sha2.hashD p .r24) t fun t' =>
      Ctx p σ t' ∧ bytesAt t'.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ := by
  subst hp
  have hz : Sz sha2_128s := Set7.sz (.inr rfl)
  have h16 : 16 ≤ (σ.gpr .r9).toNat := by rw [hsl]; decide
  have hS := Same.refl σ hsl
  have hRe := venv_R hz hK hK hS
  refine (verifyEnv hz hK hK hS).hashD_ok (p := sha2_128s) rfl (hRe _ (by decide)) (hRe _ (by decide))
    (hRe _ (by decide)) (hRe _ (by decide)) (r := .r24) (hRe _ (by decide)) (by decide) (by decide)
    (venv_R16 hz hK hK hS h16) (hK.sig_scr.sub_left (vsig_sub h16)) (venv_ctx hz hK hK hS h7) (venv_msg hz hK hK hS)
    (vmsg_len hK h7) (vdigest_free σ) (.inl ⟨hc, hr⟩) fun t' c' hd _ => ?_
  have cr : Ctx sha2_128s σ t' := by rcases c' with h | h <;> exact h.1
  refine ⟨cr, ?_⟩
  simp only [venv_val, venv_S, hsrc] at hd
  have kR : bytesAt t.mem (σ.gpr .r8) 16 = Rv sha2_128s σ :=
    hc.bytes_out (by decide) (hK.sig_scr.sub_left (vsig_sub h16)) (hK.stk_sig.sub_right (vsig_sub h16)).symm
  have k0 : bytesAt t.mem (at' (σ.gpr .r10) Layout.oPkSeed) 16 = PKs sha2_128s σ := by
    have := hc.keys 0 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [BitVec.add_zero] at this
    exact this
  have k1 : bytesAt t.mem (at' (σ.gpr .r10) Layout.oPkRoot) 16 = PKr sha2_128s σ := by
    have := hc.keys 1 (by decide)
    simp only [Nat.mul_one] at this
    exact this
  have hm : bytesAt t.mem (at' (σ.gpr .r10) Layout.oHdr) 2 ++ bytesAt t.mem (σ.gpr .r6) (σ.gpr .r7).toNat ++
      bytesAt t.mem (σ.gpr .r4) (σ.gpr .r5).toNat = Sign.mPrime σ := by
    rw [hc.hdr, hc.bytes_out (by have := hK.f_ctx; omega) hK.ctx_scr hK.stk_ctx.symm,
      hc.bytes_out (by have := hK.f_msg; omega) hK.msg_scr hK.stk_msg.symm]
  rw [← bytesAt_take _ _ (show sha2_128s.m ≤ 32 by decide), hd, Dv, hMsg_sha2 rfl rfl (by decide), ← hm, kR, k0, k1]
  simp only [List.append_assoc]

end

/-- The digest's hash, in two runs. -/
theorem hashDv_ct {σ₁ σ₂ : State} (hK₁ : VG sha2_128s σ₁) (hK₂ : VG sha2_128s σ₂) (hS : Same sha2_128s σ₁ σ₂)
    (h7 : (σ₁.gpr .r7).toNat < 256) :
    RelCT isa (fun a b => (Ctx sha2_128s σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx sha2_128s σ₂ b ∧ HRegs σ₂ b))
      (Impl.SlhDsa.PPC64LE.Sha2.hashD sha2_128s .r24) fun _ _ => True := by
  have hz : Sz sha2_128s := Set7.sz (.inr rfl)
  have h16 : 16 ≤ (σ₁.gpr .r9).toNat := by rw [hS.sl]; decide
  have hRe := venv_R hz hK₁ hK₂ hS
  exact RelCT.mono ((verifyEnv hz hK₁ hK₂ hS).hashD_ct (p := sha2_128s) rfl (hRe _ (by decide)) (hRe _ (by decide))
      (hRe _ (by decide)) (hRe _ (by decide)) (r := .r24) (hRe _ (by decide)) (.inl rfl)
      (venv_R16 hz hK₁ hK₂ hS h16) (hK₁.sig_scr.sub_left (vsig_sub h16)) (venv_ctx hz hK₁ hK₂ hS h7)
      (venv_msg hz hK₁ hK₂ hS) (vmsg_len hK₁ h7))
    (fun a b ⟨ha, hb⟩ => ⟨.inl ha, .inr hb⟩) fun _ _ h => h

/-! ## `verify` -/

/-- `bodyWith_ct`, from the two entry states' hashes only. -/
theorem bodyWith_ct2 {p : Params} (hS7 : Set7 p) (hp : VPar p) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
    (hfp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk p f) (forsPkContract p))
    (hfn : (Impl.SlhDsa.PPC64LE.Verify.forsPk p f).noFrames = true)
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f) (xmssPkContract p))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk p f).noFrames = true)
    (g : Impl.SlhDsa.PPC64LE.Verify.VFns)
    {σ₁ σ₂ : State} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) {hD : Prog isa}
    (hD₁ : ∀ t, Ctx p σ₁ t → HRegs σ₁ t →
      WP isa hD t fun t' => Ctx p σ₁ t' ∧ bytesAt t'.mem (at' (σ₁.gpr .r10) Layout.oDigest) p.m = Dv p σ₁)
    (hD₂ : ∀ t, Ctx p σ₂ t → HRegs σ₂ t →
      WP isa hD t fun t' => Ctx p σ₂ t' ∧ bytesAt t'.mem (at' (σ₂.gpr .r10) Layout.oDigest) p.m = Dv p σ₂)
    (hDct : RelCT isa (fun a b => (Ctx p σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p σ₂ b ∧ HRegs σ₂ b)) hD fun _ _ => True)
    (hprep : TreeBase.PrepOk p f.prep) (hpct : TreeBase.PrepCT f.prep) :
    RelCT isa (fun a b => (Only [.r11, .r12] σ₁ a ∧ a.lr = σ₁.lr) ∧ (Only [.r11, .r12] σ₂ b ∧ b.lr = σ₂.lr))
      (Impl.SlhDsa.PPC64LE.Verify.verifyBodyWith p f g hD) fun _ _ => True := by
  have hz := Sz.of_vpar hp
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .r9).toNat = p.sigLen := by rw [← hS.r9]; exact hsl₁
  have e : ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10], σ₁.gpr r = σ₂.gpr r := fun r hr =>
    (hS.e r hr).symm
  rw [verifyBodyWith_eq]
  refine relSeq (ct_pro hS7 fun x y ⟨hx, hy⟩ => ⟨by rw [hx.1.sp, hy.1.sp, hS.sp], fun r hr => by
      rw [hx.1.get r (not1112 r hr), hy.1.get r (not1112 r hr), e r hr]⟩)
    (fun a ha => pro_ok hz hK₁ ha.1 ha.2) (fun b hb => pro_ok hz hK₂ hb.1 hb.2) ?_
  refine relSeq hDct (fun a ⟨ca, ra⟩ => hD₁ a ca ra) (fun b ⟨cb, rb⟩ => hD₂ b cb rb) ?_
  have hfit : (σ₁.gpr .r10).toNat + 65536 ≤ 2 ^ 64 := by have := hK₁.f_scr; simpa [scratchLen] using this
  refine relSeq (hpct (S := σ₁.gpr .r10) (sp := σ₁.sp) hfit
      (fun a ⟨ca, _⟩ => ⟨ca.r19, ca.sp, by rw [ca.wr, hK₁.wr]; simp [scratchLen]⟩)
      (fun b ⟨cb, _⟩ => ⟨by rw [cb.r19, hS.r10], by rw [cb.sp, hS.sp],
        by rw [cb.wr, hK₂.wr, ← hS.r10]; simp [scratchLen]⟩))
    (fun a ⟨ca, da⟩ => prep_step hz.n32 hprep hK₁ ca da hp.m64)
    (fun b ⟨cb, db⟩ => prep_step hz.n32 hprep hK₂ cb db hp.m64) ?_
  refine relSeq (ct_fblock hS7 fun x y ⟨⟨cx, _⟩, ⟨cy, _⟩⟩ => ⟨by rw [cx.sp, cy.sp, hS.sp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [cx.r19, cy.r19, hS.r10]
      · rw [cx.r24, cy.r24, hS.r8]⟩)
    (fun a ⟨ca, da, ta⟩ => fblock_ok hp hK₁ ca da ta) (fun b ⟨cb, db, tb⟩ => fblock_ok hp hK₂ cb db tb) ?_
  refine relSeq (fors_ct hp hfp g.forsPkName hK₁ hK₂ hS)
    (fun a ha => fors_ok hp hfp hfn _ hK₁ hsl₁ ha) (fun b hb => fors_ok hp hfp hfn _ hK₂ hsl₂ hb) ?_
  refine relSeq (ct_init hS7 fun x y ⟨hx, hy⟩ => ⟨by rw [hx.ctx.sp, hy.ctx.sp, hS.sp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hx.ctx.r24, hy.ctx.r24, hS.r8]⟩)
    (fun a ha => init_wp hp hK₁ ha) (fun b hb => init_wp hp hK₂ hb) ?_
  refine relSeq (loop_ct hS7 hp hxp hxn g hK₁ hK₂ hS)
    (fun a ha => loop_ok hp hxp hxn g hK₁ hsl₁ ha) (fun b hb => loop_ok hp hxp hxn g hK₂ hsl₂ hb) ?_
  exact ct_tail hS7 fun x y ⟨hx, hy⟩ => ⟨by rw [hx.ctx.sp, hy.ctx.sp, hS.sp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx.ctx.r19, hy.ctx.r19, hS.r10]⟩

/-- `vg_slhdsa_sha2_128s_verify`, over any `forsPk` and `xmssPk` verified
against their contracts (and without frames), meets `verifyContract` in
constant time. -/
theorem verifySha2_verified (f : Impl.SlhDsa.PPC64LE.Shake.Fns) (g : Impl.SlhDsa.PPC64LE.Verify.VFns)
    (hpc : f.prep = Impl.SlhDsa.PPC64LE.Thash4Sha2.prep Impl.SlhDsa.PPC64LE.Layout.oPkSeed)
    (hfp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.forsPk sha2_128s f) (forsPkContract sha2_128s))
    (hfn : (Impl.SlhDsa.PPC64LE.Verify.forsPk sha2_128s f).noFrames = true)
    (hxp : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Verify.xmssPk sha2_128s f) (xmssPkContract sha2_128s))
    (hxn : (Impl.SlhDsa.PPC64LE.Verify.xmssPk sha2_128s f).noFrames = true) :
    Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Sha2.verify Spec.SlhDsa.sha2_128s f g)
      (Spec.SlhDsa.verifyContract Spec.SlhDsa.sha2_128s PPC64LE.abi 48) :=
  Verified.of_correct
    (fun _ h => by
      obtain ⟨t, s', e, hq⟩ := verifyWith_wp par_128s (fun _ _ hK h7 h9 hs hl =>
        bodyWith_ok par_128s hfp hfn hxp hxn g (hpc ▸ Sha2Mid.prep_ok rfl rfl) hK h9 hs hl
          fun _ c r => hashDv_ok rfl hK h7 h9 c r) h
      exact ⟨t, s', e, hq.1, hq.2⟩)
    (verifyWith_ct_of (.inr rfl) fun hK₁ hK₂ hS h7 => bodyWith_ct2 (.inr rfl) par_128s hfp hfn hxp hxn g hK₁ hK₂ hS
      (fun _ c r => hashDv_ok rfl hK₁ h7 hS.sl c r)
      (fun _ c r => hashDv_ok rfl hK₂ (by rw [← hS.r7]; exact h7) (by rw [← hS.r9]; exact hS.sl) c r)
      (hashDv_ct hK₁ hK₂ hS h7) (hpc ▸ Sha2Mid.prep_ok rfl rfl) (hpc ▸ Sha2Mid.prep_ct))
    (vg_implies (Sz.of_vpar par_128s))

end VG.Proof.SlhDsa.PPC64LE.VerifyTop
