module

-- separate module: verify's hash of the message, rebuilt apart from the cleanups' kernel evaluations in `ScrubSha2`

public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyTopCTMain
public import VerifiedGarbage.Proof.SlhDsa.AArch64.SignSha2
public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyTopBody
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA-SHA2-128s on AArch64: `verify`

The digest's hash (`Proof/SlhDsa/AArch64/Sha2Hash.lean`) in the context of
`verify`'s body (`verifyEnv`, from both runs' entry states), as
`bodyWith_ok` and `bodyWith_ct` take it (`hashDv_ok`, `hashDv_ct`); then
`verify`'s correctness and constant time.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.VerifyTop

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.AArch64.KeyGen (Set7)
open VG.Proof.SlhDsa.AArch64.Sha2Hash (HEnv)
open VG.Proof.SlhDsa.AArch64.Sign (hsOf hs_S hs_F hs_D hs_Wb hs_hash hsrc hMsg_sha2 len_add_le par_128s)
open VG.Proof.Pbkdf2.Md.AArch64.Calls (VecKept)
open VG.Proof.SlhDsa.AArch64.Sign (SCR PROT untouched)

section
variable {p : Params} {σ₁ σ₂ : State}

theorem Same.e0 (hS : Same p σ₁ σ₂) : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7], σ₂.gpr r = σ₁.gpr r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hS.x0.symm, hS.x1.symm, hS.x2.symm, hS.x3.symm, hS.x4.symm, hS.x5.symm, hS.x6.symm, hS.x7.symm]

theorem vfree_eq (hS : Same p σ₁ σ₂) : Free σ₂ = Free σ₁ := by
  funext r; simp only [Free, SCR, PROT, hS.x7, hS.sp]

theorem vregs_val {σ t : State} (hc : Ctx p σ t) (hr : HRegs σ t) :
    ∀ r ∈ [Reg.x20, .x21, .x22, .x23, .x24], t.gpr r = σ.gpr (hsrc r) := by
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  exacts [hr.x20, hr.x21, hr.x22, hr.x23, hc.x24]

theorem vctx_call (hn : p.n ≤ 32) {σ t t' : State} (hK : VG p σ) (hc : Ctx p σ t) {rs : List Region}
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp)
    (hcs : ∀ r ∈ preserved, r ≠ .x30 → t'.gpr r = t.gpr r) (hv : VecKept t t') (hf : Frame rs t.mem t'.mem)
    (hfr : ∀ r ∈ rs, Free σ r) : Ctx p σ t' :=
  hc.of_frame hn hK hrd hwr hsp (hcs .x19 (by decide) (by decide)) (hcs .x24 (by decide) (by decide))
    (fun r hr => hcs r (by revert r; decide) (by revert r; decide)) hv hf hfr

theorem vhregs_call {σ t t' : State} (hr : HRegs σ t) (hcs : ∀ r ∈ preserved, r ≠ .x30 → t'.gpr r = t.gpr r) :
    HRegs σ t' :=
  ⟨by rw [hcs .x20 (by decide) (by decide), hr.x20], by rw [hcs .x21 (by decide) (by decide), hr.x21],
    by rw [hcs .x22 (by decide) (by decide), hr.x22], by rw [hcs .x23 (by decide) (by decide), hr.x23]⟩

/-- The context of the digest's hash in two runs of `verify`, from the entry
states `σ₁` and `σ₂` (or one, `σ₁ = σ₂`). -/
def verifyEnv (hz : Sz p) (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂) : HEnv where
  S := σ₁.gpr .x7
  SP := σ₁.sp
  C t := (Ctx p σ₁ t ∧ HRegs σ₁ t) ∨ (Ctx p σ₂ t ∧ HRegs σ₂ t)
  Free := Free σ₁
  R := [.x20, .x21, .x22, .x23, .x24]
  val r := σ₁.gpr (hsrc r)
  sp := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.sp
    · rw [c.sp, hS.sp]
  x19 := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.x19
    · rw [c.x19, hS.x7]
  cst := fun h r hr => by
    rcases h with ⟨c, h⟩ | ⟨c, h⟩
    · exact vregs_val c h r hr
    · rw [vregs_val c h r hr, hS.e0 _ (by revert r; decide)]
  call := fun h hrd hwr hsp hcs hv hf hfr => by
    rcases h with ⟨c, r⟩ | ⟨c, r⟩
    · exact .inl ⟨vctx_call hz.n32 hK₁ c hrd hwr hsp hcs hv hf hfr, vhregs_call r hcs⟩
    · exact .inr ⟨vctx_call hz.n32 hK₂ c hrd hwr hsp hcs hv hf (by rw [vfree_eq hS]; exact hfr), vhregs_call r hcs⟩
  wk := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.wr, hK₁.wr]; simp [scratchLen]
    · rw [c.wr, hK₂.wr, ← hS.x7]; simp [scratchLen]
  workFree := fun h₁ h₂ => .inl ⟨Offset.sub_base _ (by rw [Sha2Hash.HEnv.oHs_eq] at h₂; simp only [scratchLen]; omega),
    Offset.disjoint _ (.inr (by rw [Sha2Hash.HEnv.oKp_eq] at h₁; simp only [Layout.oTop]; omega))
      (by rw [Sha2Hash.HEnv.oHs_eq] at h₂; omega) (by simp only [Layout.oTop]; omega)⟩
  stkFree := .inr (below_sub (by decide) (by decide))
  stkScr := hK₁.stk_scr.sub_left (below_sub (by decide) (by decide))
  sp16 := by have := hK₁.sp; omega
  nS := hK₁.f_scr

variable (hz : Sz p) (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hS : Same p σ₁ σ₂)

theorem venv_val (r : Reg) : (verifyEnv hz hK₁ hK₂ hS).val r = σ₁.gpr (hsrc r) := rfl
theorem venv_S : (verifyEnv hz hK₁ hK₂ hS).S = σ₁.gpr .x7 := rfl

theorem venv_R : ∀ r ∈ [Reg.x20, .x21, .x22, .x23, .x24], r ∈ (verifyEnv hz hK₁ hK₂ hS).R := fun _ h => h

theorem venv_piece {a : Addr} {l : Nat} (hl : l < 2 ^ 64) (h₁ : Covers [⟨a, l⟩] (σ₁.rd ++ σ₁.wr))
    (h₂ : Covers [⟨a, l⟩] (σ₂.rd ++ σ₂.wr)) (hd : Region.Disjoint ⟨a, l⟩ ⟨σ₁.gpr .x7, scratchLen⟩)
    (hs : (below σ₁.sp 64).Disjoint ⟨a, l⟩) : (verifyEnv hz hK₁ hK₂ hS).Piece a l :=
  ⟨fun t h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.rd, c.wr]; exact h₁
    · rw [c.rd, c.wr]; exact h₂,
    hd.sub_right (Offset.sub_base _ (by rw [Sha2Hash.HEnv.oHs_eq]; simp only [scratchLen]; omega)),
    hs.sub_left (below_sub (by decide) (by decide)), hl⟩

theorem vmsg_len (hK : VG p σ₁) (h4 : (σ₁.gpr .x4).toNat < 256) :
    82 + (σ₁.gpr .x4).toNat + (σ₁.gpr .x2).toNat < 2 ^ 64 := by
  by_cases h0 : (σ₁.gpr .x2).toNat = 0
  · omega
  · have := len_add_le hK.msg_scr hK.f_msg hK.f_scr (by simp only [scratchLen]; omega) (by omega)
    simp only [scratchLen] at this; omega

theorem covR (hK : VG p σ₁) (hsl : (σ₁.gpr .x6).toNat = p.sigLen) (h16 : 16 ≤ p.sigLen) :
    Covers [⟨σ₁.gpr .x5, 16⟩] (σ₁.rd ++ σ₁.wr) := by
  rw [hK.rd]
  exact Covers.left (Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨⟨σ₁.gpr .x5, (σ₁.gpr .x6).toNat⟩, by simp, 0, by simp, by simp only; omega⟩)

theorem rdIn (hK : VG p σ₁) {a : Addr} {l : Nat} (h : (⟨a, l⟩ : Region) ∈ [⟨σ₁.gpr .x1, (σ₁.gpr .x2).toNat⟩,
    ⟨σ₁.gpr .x3, (σ₁.gpr .x4).toNat⟩]) : Covers [⟨a, l⟩] (σ₁.rd ++ σ₁.wr) := by
  rw [hK.rd]
  refine Covers.left (Covers.of_mem fun r hr => ?_)
  simp only [List.mem_singleton] at hr; subst hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h <;> simp [h]

end

section
variable {p : Params} {σ t : State}

theorem same_refl (p : Params) {σ : State} (hsl : (σ.gpr .x6).toNat = p.sigLen) : Same p σ σ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsl⟩

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`. -/
theorem hashDv_ok (hp : p = sha2_128s) (C : Proof.Sha256.AArch64.Compress) {f : Impl.SlhDsa.AArch64.Sha2.Fns}
    (hf : f.hs = hsOf C) (hK : VG p σ) (h4 : (σ.gpr .x4).toNat < 256) (hsl : (σ.gpr .x6).toNat = p.sigLen)
    (hc : Ctx p σ t) (hr : HRegs σ t) :
    WP isa (Impl.SlhDsa.AArch64.Sha2.hashD p f .x24) t fun t' =>
      Ctx p σ t' ∧ bytesAt t'.mem (at' (σ.gpr .x7) Layout.oDigest) p.m = Dv p σ := by
  subst hp
  have hz : Sz sha2_128s := (Set7.sz (.inr rfl))
  have hsig : 16 ≤ sha2_128s.sigLen := by decide
  have hRe := venv_R hz hK hK (same_refl _ hsl)
  have hsR : Region.Sub ⟨σ.gpr .x5, 16⟩ ⟨σ.gpr .x5, (σ.gpr .x6).toNat⟩ := Region.sub_prefix (by omega)
  have hl := vmsg_len hK h4
  refine (verifyEnv hz hK hK (same_refl _ hsl)).hashD_ok (Proof.Pbkdf2.Md.AArch64.Sha256.streamOK C) (hs_S C)
    (hs_Wb C) (p := sha2_128s) rfl hf (hs_F C) (hs_D C) (hs_hash C) (hRe _ (by decide)) (hRe _ (by decide))
    (hRe _ (by decide)) (hRe _ (by decide)) (r := .x24) (hRe _ (by decide)) (by decide)
    (venv_piece hz hK hK _ (show 16 < 2 ^ 64 by decide) (covR hK hsl hsig) (covR hK hsl hsig)
      (hK.sig_scr.sub_left hsR) (hK.stk_sig.sub_right hsR)) (hK.sig_scr.sub_left hsR)
    (venv_piece hz hK hK _ (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h4)) (by decide))
      (rdIn hK (by simp [venv_val, hsrc])) (rdIn hK (by simp [venv_val, hsrc])) hK.ctx_scr hK.stk_ctx)
    (venv_piece hz hK hK _ (BitVec.isLt _) (rdIn hK (by simp [venv_val, hsrc])) (rdIn hK (by simp [venv_val, hsrc]))
      hK.msg_scr hK.stk_msg) (by simp only [venv_val, hsrc]; omega)
    (.inl ⟨Offset.sub_base _ (by simp only [scratchLen, Layout.oDigest]; omega),
      Offset.disjoint _ (.inr (by simp only [Layout.oTop, Layout.oDigest]; omega)) (by simp only [Layout.oDigest]; omega)
        (by simp only [Layout.oTop]; omega)⟩)
    (.inl ⟨hc, hr⟩) fun t' c' hd _ => ?_
  have cr : Ctx sha2_128s σ t' := by rcases c' with h | h <;> exact h.1
  refine ⟨cr, ?_⟩
  rw [← bytesAt_take _ _ (show sha2_128s.m ≤ 32 by decide)]
  change (bytesAt t'.mem (at' (verifyEnv hz hK hK (same_refl _ hsl)).S Layout.oDigest) 32).take sha2_128s.m = _
  rw [hd, Dv, hMsg_sha2 rfl rfl (by decide), ← mprime_eq hK hc hr, hr.x20, hr.x21, hr.x22, hr.x23]
  simp only [venv_val, venv_S, hsrc]
  change List.take sha2_128s.m (Spec.Sha256.hash (bytesAt t.mem (σ.gpr .x5) 16 ++
    bytesAt t.mem (at' (σ.gpr .x7) Layout.oPkSeed) 16 ++ _ ++ _)) = _
  have k0 : bytesAt t.mem (at' (σ.gpr .x7) Layout.oPkSeed) 16 = PKs sha2_128s σ := by
    have := hc.keys 0 (by decide); simp only [Nat.mul_zero, BitVec.add_zero] at this
    exact this
  have k1 : bytesAt t.mem (at' (σ.gpr .x7) Layout.oPkRoot) 16 = PKr sha2_128s σ := by
    have := hc.keys 1 (by decide); simp only [Nat.mul_one] at this
    exact this
  have r0 : bytesAt t.mem (σ.gpr .x5) 16 = Rv sha2_128s σ :=
    hc.bytes_out (by decide) (hK.sig_scr.sub_left hsR) (hK.stk_sig.sub_right hsR).symm
  rw [k0, k1, r0]
  simp only [List.append_assoc]

end

section
variable (C : Proof.Sha256.AArch64.Compress) {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hf : f.hs = hsOf C)

include hf in
/-- The digest's hash of SLH-DSA-SHA2-128s's `verify`, in two runs. -/
theorem hashDv_ct {σ₁ σ₂ : State} (hK₁ : VG sha2_128s σ₁) (hK₂ : VG sha2_128s σ₂) (hS : Same sha2_128s σ₁ σ₂)
    (h4 : (σ₁.gpr .x4).toNat < 256) :
    RelCT isa (fun a b => (Ctx sha2_128s σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx sha2_128s σ₂ b ∧ HRegs σ₂ b))
      (Impl.SlhDsa.AArch64.Sha2.hashD sha2_128s f .x24) (fun _ _ => True) := by
  have hz : Sz sha2_128s := (Set7.sz (.inr rfl))
  have hsig : 16 ≤ sha2_128s.sigLen := by decide
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .x6).toNat = sha2_128s.sigLen := by rw [← hS.x6]; exact hsl₁
  have hRe := venv_R hz hK₁ hK₂ hS
  have hsR : Region.Sub ⟨σ₁.gpr .x5, 16⟩ ⟨σ₁.gpr .x5, (σ₁.gpr .x6).toNat⟩ := Region.sub_prefix (by omega)
  have hl := vmsg_len hK₁ h4
  have r2 : ∀ {a : Addr} {l : Nat}, (⟨a, l⟩ : Region) ∈ [⟨σ₁.gpr .x1, (σ₁.gpr .x2).toNat⟩,
      ⟨σ₁.gpr .x3, (σ₁.gpr .x4).toNat⟩] → Covers [⟨a, l⟩] (σ₂.rd ++ σ₂.wr) := fun h =>
    rdIn hK₂ (by rw [← hS.x1, ← hS.x2, ← hS.x3, ← hS.x4]; exact h)
  refine RelCT.mono ((verifyEnv hz hK₁ hK₂ hS).hashD_ct (Proof.Pbkdf2.Md.AArch64.Sha256.streamOK C) (hs_S C)
      (hs_Wb C) hf (hs_F C) (hs_D C) (hs_hash C) (hRe _ (by decide)) (hRe _ (by decide)) (hRe _ (by decide))
      (hRe _ (by decide)) (r := .x24) (hRe _ (by decide)) (.inl rfl)
      (venv_piece hz hK₁ hK₂ hS (show 16 < 2 ^ 64 by decide) (covR hK₁ hsl₁ hsig)
        (by show Covers [⟨σ₁.gpr .x5, 16⟩] _; rw [hS.x5]; exact covR hK₂ hsl₂ hsig)
        (hK₁.sig_scr.sub_left hsR) (hK₁.stk_sig.sub_right hsR)) (hK₁.sig_scr.sub_left hsR)
      (venv_piece hz hK₁ hK₂ hS (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h4)) (by decide))
        (rdIn hK₁ (by simp [venv_val, hsrc])) (r2 (by simp [venv_val, hsrc])) hK₁.ctx_scr hK₁.stk_ctx)
      (venv_piece hz hK₁ hK₂ hS (BitVec.isLt _) (rdIn hK₁ (by simp [venv_val, hsrc])) (r2 (by simp [venv_val, hsrc]))
        hK₁.msg_scr hK₁.stk_msg) (by simp only [venv_val, hsrc]; omega))
    (fun _ _ ⟨ha, hb⟩ => ⟨.inl ha, .inr hb⟩) fun _ _ h => h

theorem hh_128s : sha2_128s.hp = 3 ∨ sha2_128s.hp = 4 ∨ sha2_128s.hp = 8 ∨ sha2_128s.hp = 9 := by decide

include hf in
/-- `verify` of SLH-DSA-SHA2-128s meets `vgK`, for any `thash4` (`T`). -/
theorem verify2_correct (T : Thash4Impl sha2_128s.family sha2_128s.n) (ht : f.t4 = T.code) (ht1 : f.t1 = T.t1)
    (g : Impl.SlhDsa.AArch64.Verify.VFns)
    (hpc : f.prep = Impl.SlhDsa.AArch64.Thash4Sha2.prep Impl.SlhDsa.AArch64.Layout.oPkSeed C.name C.code) :
    ∀ s, (vgK sha2_128s).pre s → ∃ t s', Exec isa (Impl.SlhDsa.AArch64.Sha2.verify sha2_128s f g) s t s' ∧
      abiPreserved s s' ∧ (vgK sha2_128s).post s s' := fun _ h => by
  obtain ⟨t, s', e, hq⟩ := verifyWith_wp par_128s (fun _ _ hK h4 h6 hs => bodyWith_ok par_128s hh_128s T ht ht1 g
    (hpc ▸ Sha2Mid.prep_ok C rfl rfl) hK h6 hs
    fun _ c r => hashDv_ok rfl C hf hK h4 h6 c r) h
  exact ⟨t, s', e, hq.1, hq.2⟩

include hf in
/-- `verify` of SLH-DSA-SHA2-128s is constant time. -/
theorem verify2_ct (T : Thash4Impl sha2_128s.family sha2_128s.n) (ht : f.t4 = T.code) (ht1 : f.t1 = T.t1)
    (g : Impl.SlhDsa.AArch64.Verify.VFns)
    (hpc : f.prep = Impl.SlhDsa.AArch64.Thash4Sha2.prep Impl.SlhDsa.AArch64.Layout.oPkSeed C.name C.code) :
    ConstantTime isa (vgK sha2_128s).pre (vgK sha2_128s).pub (Impl.SlhDsa.AArch64.Sha2.verify sha2_128s f g) :=
  verifyWith_ct_of (.inr rfl) fun hK₁ hK₂ hS h4 => bodyWith_ct (.inr rfl) par_128s hh_128s T ht ht1 g hK₁ hK₂ hS h4
    (fun _ _ hK h4 hsl c r => hashDv_ok rfl C hf hK h4 hsl c r) (hashDv_ct C hf hK₁ hK₂ hS h4)
    (hpc ▸ Sha2Mid.prep_ok C rfl rfl) (hpc ▸ Sha2Hash.prep_ct C)

end

end VG.Proof.SlhDsa.AArch64.VerifyTop
