module

-- separate module: SHA2 signing and deterministic signing, which only their registration file uses

public import VerifiedGarbage.Impl.SlhDsa.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.SlhDsa.Arm.Sha2Hash
public import VerifiedGarbage.Proof.SlhDsa.Arm.SignCT
public import VerifiedGarbage.Proof.SlhDsa.Local
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MdStream.Arm.ShaScrub
import VerifiedGarbage.Proof.SlhDsa.Arm.Blocks
import VerifiedGarbage.Proof.SlhDsa.Arm.Sha2HashCT
import VerifiedGarbage.Proof.SlhDsa.Arm.Sha2Mid
import VerifiedGarbage.Proof.SlhDsa.Arm.SignDet
import VerifiedGarbage.Proof.SlhDsa.Arm.SignShake
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# SLH-DSA-SHA2-128s on ARMv7: signing and deterministic signing

The hashes of the message (`Proof/SlhDsa/Arm/Sha2Hash.lean`) in the context
of `sign`'s body (`signEnv`, from both runs' entry states, `R = r5`–`r10`):
`R` (`hashR2_ok`), then the digest (`hashD2_ok`), and their two runs
(`hashes_ct`), as `Sign.signBodyWith_verified_of` takes them, with the
length of `M′` bounded by `ctx_len < 256` and the message's region, apart
from `scratch` (`msgL_le`): `signSha2_verified`, against `signContract`. As
emitted (`Impl.SlhDsa.Arm.Fn.signSha2`, `scrubAll 32 16`), its frames are
the 16 and 8 bytes of SHA-256's `update` and `finalize` (`signSha2_codeOk`):
`signSha2_scrubbed`; deterministic signing, a call of it
(`SignDet.signDet_verified`): `signDetSha2_scrubbed`. As AArch64's
(`Proof/SlhDsa/AArch64/SignSha2.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.SignSha2

open VG VG.Arm VG.Arm.Scrub
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Impl.SlhDsa.Arm.Sha2 (oKp oHs)
open VG.Proof.SlhDsa.Arm (at' scratchLen xmssContract forsContract)
open VG.Proof.SlhDsa.Arm.Sign (SG Ctx HRegs Free PubE Rv Dv mPrime skB rndB sigB scrB ctxL msgL ctxA msgA rndA
  SCR SIG STK PROT ARGS skA)
open VG.Proof.SlhDsa.Arm.Sha2Hash (HEnv hashW prfMsg_sha2 hMsg_sha2)

/-! ## Lengths -/

/-- Two regions apart within the first `N ≤ 2⁶⁴` bytes are at most `N` long together. -/
theorem len_add_le {a b : Addr} {n m N : Nat} (hd : Region.Disjoint ⟨a, n⟩ ⟨b, m⟩) (ha : a.toNat + n ≤ N)
    (hb : b.toNat + m ≤ N) (hN : N ≤ 2 ^ 64) (hm : 0 < m) (hn : 0 < n) : n + m ≤ N := by
  refine Classical.byContradiction fun h => ?_
  rcases Nat.le_total a.toNat b.toNat with hab | hab
  · refine hd b ?_ ?_
    · show (b - a).toNat + 1 ≤ n
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]; omega
    · show (b - b).toNat + 1 ≤ m
      simp only [BitVec.sub_self, BitVec.toNat_zero]; omega
  · refine hd a ?_ ?_
    · show (a - a).toNat + 1 ≤ n
      simp only [BitVec.sub_self, BitVec.toNat_zero]; omega
    · show (a - b).toNat + 1 ≤ m
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]; omega

theorem addr_toNat (a : BitVec 32) : (State.addr a).toNat = a.toNat := by
  simp only [State.addr, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (by decide))

/-- A region apart from `scratch` leaves room for it in the address space. -/
theorem len_le_scr {x S : BitVec 32} {l : Nat} (hd : Region.Disjoint ⟨State.addr x, l⟩ ⟨State.addr S, 65536⟩)
    (hx : x.toNat + l ≤ 2 ^ 32) (hS : S.toNat + 65536 ≤ 2 ^ 32) : l + 65536 ≤ 2 ^ 32 ∨ l = 0 := by
  by_cases h0 : l = 0
  · exact .inr h0
  · exact .inl (len_add_le hd (by rw [addr_toNat]; exact hx) (by rw [addr_toNat]; exact hS) (by decide) (by decide)
      (Nat.pos_of_ne_zero h0))

/-! ## The context of the hashes -/

/-- The value of the entry state `σ` a register of the body holds. -/
def hval (σ : State) : Reg → BitVec 32
  | .r5 => σ.gpr .r1
  | .r6 => σ.gpr .r2
  | .r7 => σ.gpr .r3
  | .r8 => stackArg σ 0
  | .r9 => stackArg σ 1
  | _ => sigB σ

section
variable {σ₁ σ₂ : State}

theorem hregs_val {σ t : State} (hr : HRegs σ t) :
    ∀ r ∈ [Reg.r5, .r6, .r7, .r8, .r9, .r10], t.gpr r = hval σ r := by
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hr.r5, hr.r6, hr.r7, hr.r8, hr.r9, hr.r10]

theorem hval_eq (hE : PubE σ₁ σ₂) : ∀ r ∈ [Reg.r5, .r6, .r7, .r8, .r9, .r10], hval σ₂ r = hval σ₁ r := by
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hE.r1.symm, hE.r2.symm, hE.r3.symm, hE.a0.symm, hE.a1.symm, hE.a2.symm]

theorem pubE_refl (σ : State) : PubE σ σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem free_eq {p : Params} (hE : PubE σ₁ σ₂) : Free p σ₂ = Free p σ₁ := by
  funext r
  simp only [Free, SCR, SIG, PROT, STK, VG.Proof.MlKem.Arm.below, scrB, sigB, hE.a2, hE.a3, hE.sp]

theorem rd_eq {p : Params} (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂) : σ₂.rd = σ₁.rd := by
  rw [hK₁.rd, hK₂.rd]
  simp only [skA, msgA, msgL, ctxA, ctxL, rndA, ARGS, stackArgAddr, hE.r0, hE.r1, hE.r2, hE.r3, hE.a0, hE.a1,
    hE.sp]

theorem wr_eq {p : Params} (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂) : σ₂.wr = σ₁.wr := by
  rw [hK₁.wr, hK₂.wr]
  simp only [SIG, SCR, sigB, scrB, hE.a2, hE.a3]

/-- The context of the hashes of the message in two runs of `sign`, from the
entry states `σ₁` and `σ₂` (or one, `σ₁ = σ₂`). -/
def signEnv (hK₁ : SG sha2_128s σ₁) (hK₂ : SG sha2_128s σ₂) (hE : PubE σ₁ σ₂) : HEnv where
  S := scrB σ₁
  SP := σ₁.sp
  C t := (Ctx sha2_128s σ₁ t ∧ HRegs σ₁ t) ∨ (Ctx sha2_128s σ₂ t ∧ HRegs σ₂ t)
  Free := Free sha2_128s σ₁
  R := [.r5, .r6, .r7, .r8, .r9, .r10]
  val := hval σ₁
  sp := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.sp
    · rw [c.sp, hE.sp]
  r4 := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.r4
    · exact c.r4.trans (show scrB σ₂ = scrB σ₁ from hE.a3.symm)
  cst := fun h r hr => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact hregs_val h r hr
    · rw [hregs_val h r hr, hval_eq hE r hr]
  call := fun h hrd hwr hsp hcs hf hfr => by
    rcases h with ⟨c, r⟩ | ⟨c, r⟩
    · exact .inl ⟨c.of_frame (by decide) hK₁ hrd hwr hsp (hcs .r4 (by decide) (by decide))
        (hcs .r11 (by decide) (by decide)) hf hfr, r.of fun x hx => hcs x (by revert x; decide) (by revert x; decide)⟩
    · exact .inr ⟨c.of_frame (by decide) hK₂ hrd hwr hsp (hcs .r4 (by decide) (by decide))
        (hcs .r11 (by decide) (by decide)) hf (by rw [free_eq hE]; exact hfr),
        r.of fun x hx => hcs x (by revert x; decide) (by revert x; decide)⟩
  wk := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.wr, hK₁.wr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · rw [c.wr, wr_eq hK₁ hK₂ hE, hK₁.wr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  workFree := fun h₁ h₂ => .inl ⟨Offset.sub_base _ (by
      rw [Sha2Hash.oHs_eq] at h₂; simp only [scratchLen]; omega_using [h₂]),
    Offset.disjoint _ (.inr (by rw [Sha2Hash.oKp_eq] at h₁; rw [Top.oTop_eq]; omega_using [h₁]))
      (by rw [Sha2Hash.oHs_eq] at h₂; omega_using [h₂]) (by rw [Top.oTop_eq]; omega_using [])⟩
  stkFree := .inr (.inr fun _ h => h)
  stkScr := hK₁.stk_scr
  sp16 := hK₁.sp
  nS := hK₁.f_scr

variable (hK₁ : SG sha2_128s σ₁) (hK₂ : SG sha2_128s σ₂) (hE : PubE σ₁ σ₂)

theorem env_R : ∀ r ∈ [Reg.r5, .r6, .r7, .r8, .r9, .r10], r ∈ (signEnv hK₁ hK₂ hE).R := fun _ h => h

/-- The regions of a state of the context are the first entry state's. -/
theorem env_regions {t : State} (h : (signEnv hK₁ hK₂ hE).C t) : t.rd = σ₁.rd ∧ t.wr = σ₁.wr := by
  rcases h with ⟨c, _⟩ | ⟨c, _⟩
  · exact ⟨c.rd, c.wr⟩
  · exact ⟨c.rd.trans (rd_eq hK₁ hK₂ hE), c.wr.trans (wr_eq hK₁ hK₂ hE)⟩

/-- A piece the hashes read: in the first entry state's regions, apart from
`scratch` and the stack. -/
theorem env_piece {A : BitVec 32} {l : Nat} (hl : l < 2 ^ 32) (hf : A.toNat + l ≤ 2 ^ 32)
    (hin : Covers [⟨State.addr A, l⟩] (σ₁.rd ++ σ₁.wr)) (hd : Region.Disjoint ⟨State.addr A, l⟩ (SCR σ₁))
    (hs : (STK σ₁).Disjoint ⟨State.addr A, l⟩) : (signEnv hK₁ hK₂ hE).Piece A l :=
  ⟨fun _ h => by rw [(env_regions hK₁ hK₂ hE h).1, (env_regions hK₁ hK₂ hE h).2]; exact hin,
    hd.sub_right (Offset.sub_base _ (by simp only [scratchLen]; rw [Sha2Hash.oHs_eq]; omega_using [])), hs, hf, hl⟩

theorem sig_cov {p : Params} {σ : State} (hK : SG p σ) {k : Nat} (hk : k ≤ p.sigLen) :
    Covers [⟨State.addr (sigB σ), k⟩] σ.wr := by
  rw [hK.wr]
  exact Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self .., 0, by simp, by simp only [Nat.zero_add]; exact hk⟩

theorem sig_sub (σ : State) {k : Nat} (hk : k ≤ 32) : Region.Sub ⟨State.addr (sigB σ), k⟩ (SIG sha2_128s σ) :=
  Region.sub_prefix (Nat.le_trans hk (by decide))

theorem env_msgRegs (h4 : ctxL σ₁ < 256) : (signEnv hK₁ hK₂ hE).MsgRegs :=
  ⟨env_R hK₁ hK₂ hE _ (by decide), env_R hK₁ hK₂ hE _ (by decide), env_R hK₁ hK₂ hE _ (by decide),
    env_R hK₁ hK₂ hE _ (by decide),
    env_piece hK₁ hK₂ hE (Nat.lt_trans h4 (by decide)) hK₁.f_ctx
      (Covers.left (Covers.of_mem fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hK₁.rd]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      hK₁.ctx_scr hK₁.stk_ctx,
    env_piece hK₁ hK₂ hE (BitVec.isLt _) hK₁.f_msg
      (Covers.left (Covers.of_mem fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hK₁.rd]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      hK₁.msg_scr hK₁.stk_msg⟩

/-- `M′`'s length, with the 82 bytes the hashes put before it. -/
theorem env_len (h4 : ctxL σ₁ < 256) :
    82 + ((signEnv hK₁ hK₂ hE).val .r8).toNat + ((signEnv hK₁ hK₂ hE).val .r6).toNat < 2 ^ 32 := by
  show 82 + ctxL σ₁ + msgL σ₁ < 2 ^ 32
  rcases len_le_scr hK₁.msg_scr hK₁.f_msg hK₁.f_scr with h | h <;> omega_using [h, h4]

/-- `R`'s 32 bytes, at the start of `sig`, where `finalize` writes them. -/
theorem env_outR : (signEnv hK₁ hK₂ hE).Out ((signEnv hK₁ hK₂ hE).val .r10) :=
  ⟨fun _ h => by rw [(env_regions hK₁ hK₂ hE h).2]; exact sig_cov hK₁ (by decide),
    (hK₁.sig_scr.sub_left (sig_sub σ₁ (Nat.le_refl _))).sub_right
      (Offset.sub_base _ (by simp only [scratchLen]; rw [Sha2Hash.oHs_eq]; omega_using [])),
    hK₁.stk_sig.sub_right (sig_sub σ₁ (Nat.le_refl _)), .inr (.inl (sig_sub σ₁ (Nat.le_refl _))),
    Nat.le_trans (Nat.add_le_add_left (by decide) _) hK₁.f_sig⟩

/-- `R`'s 16 bytes, which the digest's hash reads. -/
theorem env_pieceR : (signEnv hK₁ hK₂ hE).Piece ((signEnv hK₁ hK₂ hE).val .r10) 16 :=
  env_piece hK₁ hK₂ hE (by decide) (Nat.le_trans (Nat.add_le_add_left (by decide) _) hK₁.f_sig)
    (Covers.right (sig_cov hK₁ (by decide))) (hK₁.sig_scr.sub_left (sig_sub σ₁ (by decide)))
    (hK₁.stk_sig.sub_right (sig_sub σ₁ (by decide)))

theorem env_extR : (signEnv hK₁ hK₂ hE).Ext ⟨State.addr ((signEnv hK₁ hK₂ hE).val .r10), 16⟩ :=
  ⟨hK₁.sig_scr.sub_left (sig_sub σ₁ (by decide)), hK₁.stk_sig.sub_right (sig_sub σ₁ (by decide)), show (16 : Nat) ≤ 2 ^ 64 by decide⟩

theorem env_digest : (signEnv hK₁ hK₂ hE).Free ⟨at' (signEnv hK₁ hK₂ hE).S Layout.oDigest, 32⟩ :=
  .inl ⟨Offset.sub_base _ (by simp only [scratchLen, Layout.oDigest]; omega_using []),
    Offset.disjoint _ (.inr (by simp only [Layout.oTop, Layout.oDigest]; omega_using []))
      (by simp only [Layout.oDigest]; omega_using []) (by simp only [Layout.oTop]; omega_using [])⟩

theorem env_pieceRnd : (signEnv hK₁ hK₂ hE).Piece ((signEnv hK₁ hK₂ hE).val .r9) 16 :=
  env_piece hK₁ hK₂ hE (by decide) hK₁.f_rnd
    (Covers.left (Covers.of_mem fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hK₁.rd]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    hK₁.rnd_scr hK₁.stk_rnd

end

/-! ## The hashes -/

section
variable {σ t : State}

theorem env_mPrime (hK : SG sha2_128s σ) (hc : Ctx sha2_128s σ t) :
    (signEnv hK hK (pubE_refl σ)).mPrime t.mem = mPrime σ := by
  show bytesAt t.mem (at' (scrB σ) Layout.oHdr) 2 ++ bytesAt t.mem (ctxA σ) (ctxL σ) ++
    bytesAt t.mem (msgA σ) (msgL σ) = _
  rw [hc.hdr, hc.bytes_out (by have := hK.f_ctx; omega_using [this]) hK.ctx_scr hK.ctx_sig hK.stk_ctx.symm,
    hc.bytes_out (by have := hK.f_msg; omega_using [this]) hK.msg_scr hK.msg_sig hK.stk_msg.symm]

theorem key_eq (hc : Ctx sha2_128s σ t) {c : Nat} (h : c < 4) :
    bytesAt t.mem (at' (scrB σ) (Layout.oKeys + 32 * c)) 16 = chunk (skB sha2_128s σ) sha2_128s.n c :=
  hc.keys c h

theorem ctx_of (h : (Ctx sha2_128s σ t ∧ HRegs σ t) ∨ (Ctx sha2_128s σ t ∧ HRegs σ t)) :
    Ctx sha2_128s σ t ∧ HRegs σ t := by
  rcases h with h | h <;> exact h

/-- `R`, HMAC-SHA-256 of `M′`, to the signature's first `n` bytes. -/
theorem hashR2_ok (hK : SG sha2_128s σ) (h4 : ctxL σ < 256) (hc : Ctx sha2_128s σ t) (hr : HRegs σ t) :
    WP isa (Impl.SlhDsa.Arm.Sha2.hashR sha2_128s) t fun t' =>
      Ctx sha2_128s σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) sha2_128s.n = Rv sha2_128s σ := by
  have hE := pubE_refl σ
  refine (signEnv hK hK hE).hashR_ok (p := sha2_128s) rfl (env_msgRegs hK hK hE h4) (env_R hK hK hE _ (by decide))
    (env_R hK hK hE _ (by decide)) (env_pieceRnd hK hK hE)
    ⟨hK.rnd_scr, hK.stk_rnd, show (16 : Nat) ≤ 2 ^ 64 by decide⟩ ⟨hK.ctx_scr, hK.stk_ctx, by show ctxL σ ≤ 2 ^ 64; have := hK.f_ctx; omega_using [this]⟩
    ⟨hK.msg_scr, hK.stk_msg, by show msgL σ ≤ 2 ^ 64; have := hK.f_msg; omega_using [this]⟩ (env_len hK hK hE h4) (env_outR hK hK hE)
    (.inl ⟨hc, hr⟩) fun t' c' hb _ => ?_
  obtain ⟨c₁, r₁⟩ := ctx_of c'
  refine ⟨c₁, r₁, ?_⟩
  rw [← Sign.bytesAt_take _ _ (show sha2_128s.n ≤ 32 by decide)]
  change (bytesAt t'.mem (State.addr ((signEnv hK hK hE).val .r10)) 32).take 16 = _
  rw [hb, Rv, prfMsg_sha2 rfl rfl, env_mPrime hK hc, show Layout.oSkPrf = Layout.oKeys + 32 * 1 from rfl]
  change (Spec.Hmac.hmac Spec.Hmac.sha256 (bytesAt t.mem (at' (scrB σ) (Layout.oKeys + 32 * 1)) 16)
    (bytesAt t.mem (rndA σ) sha2_128s.n ++ mPrime σ)).take sha2_128s.n = _
  rw [key_eq hc (by decide), hc.bytes_out (l := sha2_128s.n) (by decide) hK.rnd_scr hK.rnd_sig hK.stk_rnd.symm]

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`. -/
theorem hashD2_ok (hK : SG sha2_128s σ) (h4 : ctxL σ < 256) (hc : Ctx sha2_128s σ t) (hr : HRegs σ t)
    (hR : bytesAt t.mem (State.addr (sigB σ)) sha2_128s.n = Rv sha2_128s σ) :
    WP isa (Impl.SlhDsa.Arm.Sha2.hashD sha2_128s .r10) t fun t' =>
      Ctx sha2_128s σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) sha2_128s.n = Rv sha2_128s σ ∧
        bytesAt t'.mem (at' (scrB σ) Layout.oDigest) sha2_128s.m = Dv sha2_128s σ := by
  have hE := pubE_refl σ
  have hsR : Region.Sub ⟨State.addr (sigB σ), 16⟩ (SIG sha2_128s σ) := sig_sub σ (by decide)
  refine (signEnv hK hK hE).hashD_ok (p := sha2_128s) rfl (env_msgRegs hK hK hE h4) (r := .r10)
    (env_R hK hK hE _ (by decide)) (by decide) (env_pieceR hK hK hE) (env_extR hK hK hE)
    (by have := env_len hK hK hE h4; omega_using [this]) (env_digest hK hK hE) (.inl ⟨hc, hr⟩)
    fun t' c' hd hf' => ?_
  obtain ⟨c₁, r₁⟩ := ctx_of c'
  refine ⟨c₁, r₁, ?_, ?_⟩
  · rw [Blocks.bytesAt_frame hf' (fun q hq => ?_) (by decide), hR]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (hK.sig_scr.sub_left hsR).sub_right
        (Offset.sub_base _ (by rw [Sha2Hash.oKp_eq]; simp only [scratchLen]; omega_using []))
    · exact (hK.sig_scr.sub_left hsR).sub_right
        (Offset.sub_base _ (by simp only [scratchLen, Layout.oDigest]; omega_using []))
    · exact (hK.stk_sig.sub_right hsR).symm
  · rw [← Sign.bytesAt_take _ _ (show sha2_128s.m ≤ 32 by decide)]
    change (bytesAt t'.mem (at' (scrB σ) Layout.oDigest) 32).take sha2_128s.m = _
    have hd' : bytesAt t'.mem (at' (scrB σ) Layout.oDigest) 32 = _ := hd
    rw [hd', Dv, hMsg_sha2 rfl rfl (by decide), env_mPrime hK hc]
    change (Spec.Sha256.hash (bytesAt t.mem (State.addr (sigB σ)) 16 ++
      bytesAt t.mem (at' (scrB σ) (Layout.oKeys + 32 * 2)) 16 ++
      Spec.Sha256.hash (bytesAt t.mem (State.addr (sigB σ)) 16 ++
        bytesAt t.mem (at' (scrB σ) (Layout.oKeys + 32 * 2)) 16 ++
        bytesAt t.mem (at' (scrB σ) (Layout.oKeys + 32 * 3)) 16 ++ mPrime σ) ++ [0, 0, 0, 0])).take sha2_128s.m = _
    have hR' : bytesAt t.mem (State.addr (sigB σ)) 16 = Rv sha2_128s σ := hR
    rw [hR', key_eq hc (by decide), key_eq hc (by decide)]

/-- The hash value after `PK.seed`'s block, to `oMid`, keeping what the
hashes left. -/
theorem mid_ok (hK : SG sha2_128s σ) (hc : Ctx sha2_128s σ t) (hr : HRegs σ t)
    (hR : bytesAt t.mem (State.addr (sigB σ)) sha2_128s.n = Rv sha2_128s σ)
    (hD : bytesAt t.mem (at' (scrB σ) Layout.oDigest) sha2_128s.m = Dv sha2_128s σ) :
    WP isa Impl.SlhDsa.Arm.Thash4Sha2.midInit t fun t' =>
      Ctx sha2_128s σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) sha2_128s.n = Rv sha2_128s σ ∧
        bytesAt t'.mem (at' (scrB σ) Layout.oDigest) sha2_128s.m = Dv sha2_128s σ ∧ Sign.MidS sha2_128s σ t' := by
  refine WP.mono (Sha2Mid.midInit_ok (hc.scr hK)) fun t' h => ?_
  have hW : Region.Sub ⟨State.addr (scrB σ), Proof.SlhDsa.Arm.workLen⟩ (SCR σ) := Region.sub_prefix (by decide)
  have hw : ∀ r ∈ [(⟨State.addr (scrB σ), Proof.SlhDsa.Arm.workLen⟩ : Region)], Free sha2_128s σ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact .inl ⟨hW, (Offset.disjoint_base _ (by rw [Top.oTop_eq]; decide) (by rw [Top.oTop_eq]; decide)).symm⟩
  have hsR : Region.Sub ⟨State.addr (sigB σ), sha2_128s.n⟩ (SIG sha2_128s σ) := sig_sub σ (by decide)
  refine ⟨hc.of_frame (by decide) hK h.rd h.wr h.sp (h.gpr _ (by decide) (by decide))
      (h.gpr _ (by decide) (by decide)) h.frame hw,
    hr.of fun r hr' => h.gpr r (by revert r; decide) (by revert r; decide), ?_, ?_, ?_⟩
  · rw [Blocks.bytesAt_frame h.frame (Top.disj_one ((hK.sig_scr.sub_left hsR).sub_right hW)) (by decide), hR]
  · have hd : Region.Disjoint ⟨at' (scrB σ) Layout.oDigest, sha2_128s.m⟩ ⟨State.addr (scrB σ), Proof.SlhDsa.Arm.workLen⟩ :=
      Offset.disjoint_base _ (by decide) (by decide)
    rw [Blocks.bytesAt_frame h.frame (Top.disj_one hd) (by decide), hD]
  · show bytesAt t'.mem _ 32 = Proof.SlhDsa.Arm.sha2Mid _
    rw [h.mid, show Layout.oPkSeed = Layout.oKeys + 32 * 2 from rfl]
    exact congrArg Proof.SlhDsa.Arm.sha2Mid (hc.keys 2 (by decide))

/-- The digest, then the hash value after `PK.seed`'s block. -/
theorem hashDMid_ok (hK : SG sha2_128s σ) (h4 : ctxL σ < 256) (hc : Ctx sha2_128s σ t) (hr : HRegs σ t)
    (hR : bytesAt t.mem (State.addr (sigB σ)) sha2_128s.n = Rv sha2_128s σ) :
    WP isa (Impl.SlhDsa.Arm.Sha2.hashDMid sha2_128s) t fun t' =>
      Ctx sha2_128s σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (State.addr (sigB σ)) sha2_128s.n = Rv sha2_128s σ ∧
        bytesAt t'.mem (at' (scrB σ) Layout.oDigest) sha2_128s.m = Dv sha2_128s σ ∧ Sign.MidS sha2_128s σ t' :=
  WP.seq (WP.mono (hashD2_ok hK h4 hc hr hR) fun _ ⟨c, r, R, D⟩ => mid_ok hK c r R D)

end

/-- The hashes of `sign`, in two runs. -/
theorem hashes_ct {σ₁ σ₂ : State} (hK₁ : SG sha2_128s σ₁) (hK₂ : SG sha2_128s σ₂) (hE : PubE σ₁ σ₂)
    (h4 : ctxL σ₁ < 256) :
    RelCT isa (fun a b => (Ctx sha2_128s σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx sha2_128s σ₂ b ∧ HRegs σ₂ b))
      (Impl.SlhDsa.Arm.Sha2.hashR sha2_128s) (fun _ _ => True) ∧
    RelCT isa (fun a b =>
        (Ctx sha2_128s σ₁ a ∧ HRegs σ₁ a ∧ bytesAt a.mem (State.addr (sigB σ₁)) sha2_128s.n = Rv sha2_128s σ₁) ∧
        (Ctx sha2_128s σ₂ b ∧ HRegs σ₂ b ∧ bytesAt b.mem (State.addr (sigB σ₂)) sha2_128s.n = Rv sha2_128s σ₂))
      (Impl.SlhDsa.Arm.Sha2.hashDMid sha2_128s) (fun _ _ => True) := by
  have hM := env_msgRegs hK₁ hK₂ hE h4
  have hl := env_len hK₁ hK₂ hE h4
  refine ⟨RelCT.mono ((signEnv hK₁ hK₂ hE).hashR_ct hM (env_R hK₁ hK₂ hE _ (by decide))
      (env_R hK₁ hK₂ hE _ (by decide)) (env_pieceRnd hK₁ hK₂ hE) hl (env_outR hK₁ hK₂ hE))
    (fun a b ⟨ha, hb⟩ => ⟨.inl ha, .inr hb⟩) fun _ _ h => h, ?_⟩
  have h4₂ : ctxL σ₂ < 256 := by rw [show ctxL σ₂ = ctxL σ₁ by simp only [ctxL, hE.a0]]; exact h4
  refine Sha2Mid.relSeq (RelCT.mono ((signEnv hK₁ hK₂ hE).hashD_ct hM (env_R hK₁ hK₂ hE _ (by decide))
      (env_pieceR hK₁ hK₂ hE) (env_extR hK₁ hK₂ hE) (by omega_using [hl]) (env_digest hK₁ hK₂ hE))
    (fun a b ⟨⟨ca, ra, _⟩, ⟨cb, rb, _⟩⟩ => ⟨.inl ⟨ca, ra⟩, .inr ⟨cb, rb⟩⟩) fun _ _ h => h)
    (fun a ⟨ca, ra, Ra⟩ => hashD2_ok hK₁ h4 ca ra Ra) (fun b ⟨cb, rb, Rb⟩ => hashD2_ok hK₂ h4₂ cb rb Rb) ?_
  exact Sha2Mid.midInit_ct (S := scrB σ₁) (fun a ha => ha.1.scr hK₁)
    (fun b hb => by have := hb.1.scr hK₂; rwa [show scrB σ₂ = scrB σ₁ from hE.a3.symm] at this)

/-! ## `Verified` -/

/-- `vg_slhdsa_sha2_128s_sign`, over any `forsSign` and `xmssTree` verified
against their contracts and without frames, meets `signContract` in constant
time. -/
theorem signSha2_verified {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s f) (xmssContract sha2_128s))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode sha2_128s f) (forsContract sha2_128s))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode sha2_128s f).noFrames = true) :
    Verified Arm.target (Impl.SlhDsa.Arm.Sha2.sign sha2_128s f) (Spec.SlhDsa.signContract sha2_128s Arm.abi 16) :=
  Sign.signBodyWith_verified_of (.inr (.inr (.inr rfl))) hx hxn hf hfn
    (fun _ _ hK h4 hc hr => hashR2_ok hK h4 hc hr) (fun _ _ hK h4 hc hr hR => hashDMid_ok hK h4 hc hr hR)
    (fun _ _ hK₁ hK₂ hE h4 => (hashes_ct hK₁ hK₂ hE h4).1) (fun _ _ hK₁ hK₂ hE h4 => (hashes_ct hK₁ hK₂ hE h4).2)

/-! ## The frames -/

theorem init_codeOk : CodeOk Impl.SlhDsa.Arm.Sha2.sInit 16 :=
  CodeOk.seq (Sign.blk_codeOk _) (CodeOk.call ((CodeOk.block _).mono (Nat.zero_le _)))

theorem upd_codeOk (cnt src len : Impl.SlhDsa.Arm.Shake.Arg) :
    CodeOk (Impl.SlhDsa.Arm.Sha2.sUpd cnt src len) 16 := by
  unfold Impl.SlhDsa.Arm.Sha2.sUpd Impl.SlhDsa.Arm.Shake.callA
  exact (CodeOk.alloc (n := 0) (CodeOk.seq (CodeOk.block _) (CodeOk.call MdStream.Arm.ShaScrub.sha256_update))).mono
    (by simp)

theorem fin_codeOk (cnt dst : Impl.SlhDsa.Arm.Shake.Arg) : CodeOk (Impl.SlhDsa.Arm.Sha2.sFin cnt dst) 16 := by
  unfold Impl.SlhDsa.Arm.Sha2.sFin Impl.SlhDsa.Arm.Shake.callA
  exact (CodeOk.alloc (n := 0) (CodeOk.seq (CodeOk.block _) (CodeOk.call MdStream.Arm.ShaScrub.sha256_finalize))).mono
    (by simp)

theorem pieces_codeOk : ∀ (c : Nat) (ps : List (Impl.SlhDsa.Arm.Shake.Arg × Nat)) {k : Prog isa},
    CodeOk k 16 → CodeOk (Impl.SlhDsa.Arm.Sha2.sPieces c ps k) 16
  | _, [], _, h => h
  | _, _ :: ps, _, h => CodeOk.seq (upd_codeOk _ _ _) (pieces_codeOk _ ps h)

theorem hashM_codeOk (ps : List (Impl.SlhDsa.Arm.Shake.Arg × Nat)) (dst : Impl.SlhDsa.Arm.Shake.Arg) :
    CodeOk (Impl.SlhDsa.Arm.Sha2.hashM ps dst) 16 :=
  CodeOk.seq init_codeOk (pieces_codeOk _ _ (CodeOk.seq (upd_codeOk _ _ _) (CodeOk.seq (upd_codeOk _ _ _)
    (CodeOk.seq (upd_codeOk _ _ _) (fin_codeOk _ _)))))

theorem hashR_codeOk (p : Params) : CodeOk (Impl.SlhDsa.Arm.Sha2.hashR p) 16 :=
  CodeOk.seq (Sign.blk_codeOk _) (CodeOk.seq (hashM_codeOk _ _) (CodeOk.seq (Sign.blk_codeOk _)
    (CodeOk.seq init_codeOk (CodeOk.seq (upd_codeOk _ _ _) (CodeOk.seq (upd_codeOk _ _ _) (fin_codeOk _ _))))))

theorem hashD_codeOk (p : Params) (r : Reg) : CodeOk (Impl.SlhDsa.Arm.Sha2.hashD p r) 16 :=
  CodeOk.seq (hashM_codeOk _ _) (CodeOk.seq (Sign.blk_codeOk _) (CodeOk.seq init_codeOk
    (CodeOk.seq (upd_codeOk _ _ _) (fin_codeOk _ _))))

theorem hashDMid_codeOk (p : Params) : CodeOk (Impl.SlhDsa.Arm.Sha2.hashDMid p) 16 :=
  CodeOk.seq (hashD_codeOk p _) (Sha2Mid.midInit_codeOk.mono (Nat.zero_le _))

/-- SHA2 signing's frames are its hashes' (16 bytes) and its callees'. -/
theorem signSha2_codeOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : CodeOk f.t4 0) :
    CodeOk (Impl.SlhDsa.Arm.Sha2.sign p f) 16 :=
  Sign.signBodyWith_codeOk p f (hashR_codeOk p) (hashDMid_codeOk p) (Sign.xmss_codeOk p f h) (Sign.fors_codeOk p f h)

/-- Signing as emitted keeps its frames within its 40 bytes. -/
theorem signSha2Fn_recordOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : CodeOk f.t4 0) :
    Rec.RecordOk (Impl.SlhDsa.Arm.Fn.signSha2 p f) 40 :=
  SignDet.framed4_recordOk (CodeOk.seq (signSha2_codeOk p f h) (CodeOk.seq SignDet.wipe16_codeOk (Sign.blk_codeOk _)))

/-! ## Without secret residue -/

/-- `vg_slhdsa_sha2_128s_sign` as emitted, over any `forsSign` and
`xmssTree` verified against their contracts and without frames, and a
`thash4` without frames or indirect calls, meets its contract in constant
time and returns without secret residue. -/
theorem signSha2_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s f) (xmssContract sha2_128s))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode sha2_128s f) (forsContract sha2_128s))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode sha2_128s f).noFrames = true) (ht : CodeOk f.t4 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.signSha2 sha2_128s f) (signSha2_128sApi.contract Arm.abi (16 + 24)) 32 :=
  Rec.framedAll (api := signSha2_128sApi)
    { code := Impl.SlhDsa.Arm.Sha2.sign sha2_128s f, verified := signSha2_verified hx hxn hf hfn }
    (Sign.signOut sha2_128s) (scrubSideF_of (signSha2_codeOk sha2_128s f ht) Sign.frameOk_16 _)
    (Proof.SlhDsa.sign_local sha2_128s _)
    (by arm_frame_sat)
    (hm := rfl) (hp := rfl)

/-- `vg_slhdsa_sha2_128s_sign_deterministic` as emitted, a call of
`vg_slhdsa_sha2_128s_sign` as emitted, over any `forsSign` and `xmssTree`
verified against their contracts and without frames, and a `thash4` without
frames or indirect calls, meets its contract in constant time and returns
without secret residue. -/
theorem signDetSha2_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s f) (xmssContract sha2_128s))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode sha2_128s f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode sha2_128s f) (forsContract sha2_128s))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode sha2_128s f).noFrames = true) (ht : CodeOk f.t4 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.signDeterministicSha2 sha2_128s f "128s")
      (signDeterministicSha2_128sApi.contract Arm.abi (64 + 24)) 32 :=
  Rec.framedAll_of (api := signDeterministicSha2_128sApi)
    { code := Impl.SlhDsa.Arm.Fn.signDetBody sha2_128s "vg_slhdsa_sha2_128s_sign"
        (Impl.SlhDsa.Arm.Fn.signSha2 sha2_128s f)
      verified := SignDet.signDet_verified (.inr (.inr (.inr rfl))) (signSha2_scrubbed hx hxn hf hfn ht).verified
        (signSha2Fn_recordOk sha2_128s f ht).depth }
    (SignDet.signDetOut sha2_128s)
    (SignDet.signDetBody_recordOk sha2_128s _ (signSha2Fn_recordOk sha2_128s f ht)) SignDet.frameOk_64
    (Proof.SlhDsa.signDet_local sha2_128s _)
    (by arm_frame_sat)
    (hm := rfl) (hp := rfl)

end VG.Proof.SlhDsa.Arm.SignSha2
