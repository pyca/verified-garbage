module

-- separate module: SHA2 verification, which only its registration file uses

public import VerifiedGarbage.Impl.SlhDsa.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.SlhDsa.Arm.Sha2Hash
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTopCT
public import VerifiedGarbage.Proof.SlhDsa.Local
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MdStream.Arm.ShaScrub
import VerifiedGarbage.Proof.SlhDsa.Arm.Blocks
import VerifiedGarbage.Proof.SlhDsa.Arm.Sha2HashCT
import VerifiedGarbage.Proof.SlhDsa.Arm.Sha2Mid
import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyTopScrub
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# SLH-DSA-SHA2-128s on ARMv7: verification

The digest's hash (`Proof/SlhDsa/Arm/Sha2Hash.lean`, `hashD`) in the
context of `verify`'s body (`verifyEnv`, from both runs' entry states,
`R = r5`–`r8`, `r10`): the digest, `H_msg(R, PK.seed, PK.root, M′)` with `R`
the signature's first `n` bytes (`hashD2_ok`), and its two runs (`hashD2_ct`),
with the length of `M′` bounded by `ctx_len < 256` and the message's region,
apart from `scratch` (`len_le_scr`); with the generic body
(`VerifyTop.bodyWith_ok`, `bodyWith_ct_of`), `verify` meets
`verifyContract` in constant time (`verifySha2_verified`). As emitted
(`Impl.SlhDsa.Arm.Fn.verifySha2`, `scrubAll 32 16` in a frame with a frame record), its frames are the 16
and 8 bytes of SHA-256's `update` and `finalize` (`verifySha2_codeOk`):
`verifySha2_scrubbed`. As AArch64's (`Proof/SlhDsa/AArch64/VerifySha2.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifySha2

open VG VG.Arm VG.Arm.Scrub
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.Arm (at' scratchLen)
open VG.Proof.SlhDsa.Arm.Sign (PubE ctxL msgL ctxA msgA scrB SCR STK PROT ARGS mPrime)
open VG.Proof.SlhDsa.Arm.VerifyTop (VG Ctx HRegs Free Same VFnsOk Dv Rv PKs PKr pkA sigV sigA sigL PK SIGV)
open VG.Proof.SlhDsa.Arm.Sha2Hash (HEnv hMsg_sha2)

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

/-! ## The context of the hash -/

/-- The value of the entry state `σ` a register of the body holds. -/
def vval (σ : State) : Reg → BitVec 32
  | .r5 => σ.gpr .r1
  | .r6 => σ.gpr .r2
  | .r7 => σ.gpr .r3
  | .r8 => stackArg σ 0
  | _ => sigV σ

section
variable {σ₁ σ₂ : State}

theorem hregs_val {σ t : State} (hr : HRegs σ t) : ∀ r ∈ [Reg.r5, .r6, .r7, .r8, .r10], t.gpr r = vval σ r := by
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  exacts [hr.r5, hr.r6, hr.r7, hr.r8, hr.r10]

theorem vval_eq (hE : PubE σ₁ σ₂) : ∀ r ∈ [Reg.r5, .r6, .r7, .r8, .r10], vval σ₂ r = vval σ₁ r := by
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  exacts [hE.r1.symm, hE.r2.symm, hE.r3.symm, hE.a0.symm, hE.a1.symm]

theorem pubE_refl (σ : State) : PubE σ σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem free_eq (hE : PubE σ₁ σ₂) : Free σ₂ = Free σ₁ := by
  funext r
  simp only [Free, SCR, PROT, STK, VG.Proof.MlKem.Arm.below, scrB, hE.a3, hE.sp]

theorem rd_eq {p : Params} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hE : PubE σ₁ σ₂) : σ₂.rd = σ₁.rd := by
  rw [hK₁.rd, hK₂.rd]
  simp only [PK, pkA, msgA, msgL, ctxA, ctxL, SIGV, sigA, sigV, sigL, ARGS, stackArgAddr, hE.r0, hE.r1, hE.r2,
    hE.r3, hE.a0, hE.a1, hE.a2, hE.sp]

theorem wr_eq {p : Params} (hK₁ : VG p σ₁) (hK₂ : VG p σ₂) (hE : PubE σ₁ σ₂) : σ₂.wr = σ₁.wr := by
  rw [hK₁.wr, hK₂.wr]
  simp only [SCR, scrB, hE.a3]

/-- The context of the digest's hash in two runs of `verify`, from the entry
states `σ₁` and `σ₂` (or one, `σ₁ = σ₂`). -/
def verifyEnv (hK₁ : VG sha2_128s σ₁) (hK₂ : VG sha2_128s σ₂) (hE : PubE σ₁ σ₂) : HEnv where
  S := scrB σ₁
  SP := σ₁.sp
  C t := (Ctx sha2_128s σ₁ t ∧ HRegs σ₁ t) ∨ (Ctx sha2_128s σ₂ t ∧ HRegs σ₂ t)
  Free := Free σ₁
  R := [.r5, .r6, .r7, .r8, .r10]
  val := vval σ₁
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
    · rw [hregs_val h r hr, vval_eq hE r hr]
  call := fun h hrd hwr hsp hcs hf hfr => by
    rcases h with ⟨c, r⟩ | ⟨c, r⟩
    · exact .inl ⟨c.of_frame (by decide) hK₁ hrd hwr hsp (hcs .r4 (by decide) (by decide)) hf hfr,
        r.of fun x hx => hcs x (by revert x; decide) (by revert x; decide)⟩
    · exact .inr ⟨c.of_frame (by decide) hK₂ hrd hwr hsp (hcs .r4 (by decide) (by decide)) hf
        (by rw [free_eq hE]; exact hfr), r.of fun x hx => hcs x (by revert x; decide) (by revert x; decide)⟩
  wk := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.wr, hK₁.wr]; exact List.mem_cons_self ..
    · rw [c.wr, wr_eq hK₁ hK₂ hE, hK₁.wr]; exact List.mem_cons_self ..
  workFree := fun h₁ h₂ => .inl ⟨Offset.sub_base _ (by
      rw [Sha2Hash.oHs_eq] at h₂; simp only [scratchLen]; omega_using [h₂]),
    Offset.disjoint _ (.inr (by rw [Sha2Hash.oKp_eq] at h₁; rw [Top.oTop_eq]; omega_using [h₁]))
      (by rw [Sha2Hash.oHs_eq] at h₂; omega_using [h₂]) (by rw [Top.oTop_eq]; omega_using [])⟩
  stkFree := .inr fun _ h => h
  stkScr := hK₁.stk_scr
  sp16 := hK₁.sp
  nS := hK₁.f_scr

variable (hK₁ : VG sha2_128s σ₁) (hK₂ : VG sha2_128s σ₂) (hE : PubE σ₁ σ₂)

theorem env_R : ∀ r ∈ [Reg.r5, .r6, .r7, .r8, .r10], r ∈ (verifyEnv hK₁ hK₂ hE).R := fun _ h => h

/-- The regions of a state of the context are the first entry state's. -/
theorem env_regions {t : State} (h : (verifyEnv hK₁ hK₂ hE).C t) : t.rd = σ₁.rd ∧ t.wr = σ₁.wr := by
  rcases h with ⟨c, _⟩ | ⟨c, _⟩
  · exact ⟨c.rd, c.wr⟩
  · exact ⟨c.rd.trans (rd_eq hK₁ hK₂ hE), c.wr.trans (wr_eq hK₁ hK₂ hE)⟩

/-- A piece the hash reads: in the first entry state's regions, apart from
`scratch` and the stack. -/
theorem env_piece {A : BitVec 32} {l : Nat} (hl : l < 2 ^ 32) (hf : A.toNat + l ≤ 2 ^ 32)
    (hin : (⟨State.addr A, l⟩ : Region) ∈ σ₁.rd) (hd : Region.Disjoint ⟨State.addr A, l⟩ (SCR σ₁))
    (hs : (STK σ₁).Disjoint ⟨State.addr A, l⟩) : (verifyEnv hK₁ hK₂ hE).Piece A l :=
  ⟨fun _ h => by
    rw [(env_regions hK₁ hK₂ hE h).1, (env_regions hK₁ hK₂ hE h).2]
    exact Covers.left (Covers.of_mem fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hin),
    hd.sub_right (Offset.sub_base _ (by simp only [scratchLen]; rw [Sha2Hash.oHs_eq]; omega_using [])), hs, hf, hl⟩

theorem env_msgRegs (h4 : ctxL σ₁ < 256) : (verifyEnv hK₁ hK₂ hE).MsgRegs :=
  ⟨env_R hK₁ hK₂ hE _ (by decide), env_R hK₁ hK₂ hE _ (by decide), env_R hK₁ hK₂ hE _ (by decide),
    env_R hK₁ hK₂ hE _ (by decide),
    env_piece hK₁ hK₂ hE (Nat.lt_trans h4 (by decide)) hK₁.f_ctx
      (by rw [hK₁.rd]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      hK₁.ctx_scr hK₁.stk_ctx,
    env_piece hK₁ hK₂ hE (BitVec.isLt _) hK₁.f_msg
      (by rw [hK₁.rd]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      hK₁.msg_scr hK₁.stk_msg⟩

/-- `M′`'s length, with the 50 bytes the hash puts before it. -/
theorem env_len (h4 : ctxL σ₁ < 256) :
    50 + ((verifyEnv hK₁ hK₂ hE).val .r8).toNat + ((verifyEnv hK₁ hK₂ hE).val .r6).toNat < 2 ^ 32 := by
  show 50 + ctxL σ₁ + msgL σ₁ < 2 ^ 32
  rcases len_le_scr hK₁.msg_scr hK₁.f_msg hK₁.f_scr with h | h <;> omega_using [h, h4]

theorem sig_sub {σ : State} (hsl : sigL σ = sha2_128s.sigLen) : Region.Sub ⟨sigA σ, 16⟩ (SIGV σ) :=
  Region.sub_prefix (by rw [hsl]; decide)

/-- `R`'s 16 bytes, at the start of the signature, which the hash reads. -/
theorem env_pieceR (hsl : sigL σ₁ = sha2_128s.sigLen) :
    (verifyEnv hK₁ hK₂ hE).Piece ((verifyEnv hK₁ hK₂ hE).val .r10) 16 :=
  ⟨fun _ h => by
    rw [(env_regions hK₁ hK₂ hE h).1, (env_regions hK₁ hK₂ hE h).2, hK₁.rd]
    exact Covers.left (Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
        0, by show sigA σ₁ = sigA σ₁ + BitVec.ofNat 64 0; simp, by show 0 + 16 ≤ sigL σ₁; rw [hsl]; decide⟩),
    (hK₁.sig_scr.sub_left (sig_sub hsl)).sub_right
      (Offset.sub_base _ (by simp only [scratchLen]; rw [Sha2Hash.oHs_eq]; omega_using [])),
    hK₁.stk_sig.sub_right (sig_sub hsl),
    by have := hK₁.f_sig; rw [hsl] at this; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) this,
    by decide⟩

theorem env_extR (hsl : sigL σ₁ = sha2_128s.sigLen) :
    (verifyEnv hK₁ hK₂ hE).Ext ⟨State.addr ((verifyEnv hK₁ hK₂ hE).val .r10), 16⟩ :=
  ⟨hK₁.sig_scr.sub_left (sig_sub hsl), hK₁.stk_sig.sub_right (sig_sub hsl), show (16 : Nat) ≤ 2 ^ 64 by decide⟩

theorem env_digest : (verifyEnv hK₁ hK₂ hE).Free ⟨at' (verifyEnv hK₁ hK₂ hE).S Layout.oDigest, 32⟩ :=
  .inl ⟨Offset.sub_base _ (by simp only [scratchLen, Layout.oDigest]; omega_using []),
    Offset.disjoint _ (.inr (by simp only [Layout.oTop, Layout.oDigest]; omega_using []))
      (by simp only [Layout.oDigest]; omega_using []) (by simp only [Layout.oTop]; omega_using [])⟩

end

/-! ## The digest -/

section
variable {σ t : State}

theorem env_mPrime (hK : VG sha2_128s σ) (hc : Ctx sha2_128s σ t) :
    (verifyEnv hK hK (pubE_refl σ)).mPrime t.mem = mPrime σ := by
  show bytesAt t.mem (at' (scrB σ) Layout.oHdr) 2 ++ bytesAt t.mem (ctxA σ) (ctxL σ) ++
    bytesAt t.mem (msgA σ) (msgL σ) = _
  rw [hc.hdr, hc.bytes_out (by have := hK.f_ctx; omega_using [this]) hK.ctx_scr hK.stk_ctx.symm,
    hc.bytes_out (by have := hK.f_msg; omega_using [this]) hK.msg_scr hK.stk_msg.symm]

theorem ctx_of (h : (Ctx sha2_128s σ t ∧ HRegs σ t) ∨ (Ctx sha2_128s σ t ∧ HRegs σ t)) :
    Ctx sha2_128s σ t ∧ HRegs σ t := by
  rcases h with h | h <;> exact h

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`. -/
theorem hashD2_ok (hK : VG sha2_128s σ) (hsl : sigL σ = sha2_128s.sigLen) (h4 : ctxL σ < 256)
    (hc : Ctx sha2_128s σ t) (hr : HRegs σ t) :
    WP isa (Impl.SlhDsa.Arm.Sha2.hashD sha2_128s .r10) t fun t' =>
      Ctx sha2_128s σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (at' (scrB σ) Layout.oDigest) sha2_128s.m = Dv sha2_128s σ := by
  have hE := pubE_refl σ
  refine (verifyEnv hK hK hE).hashD_ok (p := sha2_128s) rfl (env_msgRegs hK hK hE h4) (r := .r10)
    (env_R hK hK hE _ (by decide)) (by decide) (env_pieceR hK hK hE hsl) (env_extR hK hK hE hsl)
    (env_len hK hK hE h4) (env_digest hK hK hE) (.inl ⟨hc, hr⟩) fun t' c' hd _ => ?_
  obtain ⟨c₁, r₁⟩ := ctx_of c'
  refine ⟨c₁, r₁, ?_⟩
  rw [← VerifyTop.bytesAt_take _ _ (show sha2_128s.m ≤ 32 by decide)]
  have hd' : bytesAt t'.mem (at' (scrB σ) Layout.oDigest) 32 = _ := hd
  rw [hd', Dv, hMsg_sha2 rfl rfl (by decide), env_mPrime hK hc]
  change (Spec.Sha256.hash (bytesAt t.mem (sigA σ) sha2_128s.n ++
    bytesAt t.mem (at' (scrB σ) (Layout.oPkSeed + 32 * 0)) sha2_128s.n ++
    Spec.Sha256.hash (bytesAt t.mem (sigA σ) sha2_128s.n ++
      bytesAt t.mem (at' (scrB σ) (Layout.oPkSeed + 32 * 0)) sha2_128s.n ++
      bytesAt t.mem (at' (scrB σ) (Layout.oPkSeed + 32 * 1)) sha2_128s.n ++ mPrime σ) ++ [0, 0, 0, 0])).take
      sha2_128s.m = _
  rw [hc.bytes_out (a := sigA σ) (l := sha2_128s.n) (by decide) (hK.sig_scr.sub_left (sig_sub hsl)) (hK.stk_sig.sub_right (sig_sub hsl)).symm,
    hc.keys 0 (by decide), hc.keys 1 (by decide)]
  simp only [Nat.mul_zero, Nat.mul_one, at', BitVec.add_zero]

/-- The hash value after `PK.seed`'s block, to `oMid`, keeping what the
digest's hash left. -/
theorem mid_ok (hK : VG sha2_128s σ) (hc : Ctx sha2_128s σ t) (hr : HRegs σ t)
    (hD : bytesAt t.mem (at' (scrB σ) Layout.oDigest) sha2_128s.m = Dv sha2_128s σ) :
    WP isa Impl.SlhDsa.Arm.Thash4Sha2.midInit t fun t' =>
      Ctx sha2_128s σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (at' (scrB σ) Layout.oDigest) sha2_128s.m = Dv sha2_128s σ ∧
        VerifyTop.MidV sha2_128s σ t' := by
  refine WP.mono (Sha2Mid.midInit_ok (hc.scr hK)) fun t' h => ?_
  have hW : Region.Sub ⟨State.addr (scrB σ), Proof.SlhDsa.Arm.workLen⟩ (SCR σ) := Region.sub_prefix (by decide)
  have hw : ∀ r ∈ [(⟨State.addr (scrB σ), Proof.SlhDsa.Arm.workLen⟩ : Region)], Free σ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact .inl ⟨hW, (Offset.disjoint_base _ (by rw [Top.oTop_eq]; decide) (by rw [Top.oTop_eq]; decide)).symm⟩
  refine ⟨hc.of_frame (by decide) hK h.rd h.wr h.sp (h.gpr _ (by decide) (by decide)) h.frame hw,
    hr.of fun r hr' => h.gpr r (by revert r; decide) (by revert r; decide), ?_, ?_⟩
  · have hd : Region.Disjoint ⟨at' (scrB σ) Layout.oDigest, sha2_128s.m⟩ ⟨State.addr (scrB σ), Proof.SlhDsa.Arm.workLen⟩ :=
      Offset.disjoint_base _ (by decide) (by decide)
    rw [Blocks.bytesAt_frame h.frame (Top.disj_one hd) (by decide), hD]
  · show bytesAt t'.mem _ 32 = Proof.SlhDsa.Arm.sha2Mid _
    rw [h.mid]
    exact congrArg Proof.SlhDsa.Arm.sha2Mid hc.pks

/-- The digest, then the hash value after `PK.seed`'s block. -/
theorem hashDMid_ok (hK : VG sha2_128s σ) (hsl : sigL σ = sha2_128s.sigLen) (h4 : ctxL σ < 256)
    (hc : Ctx sha2_128s σ t) (hr : HRegs σ t) :
    WP isa (Impl.SlhDsa.Arm.Sha2.hashDMid sha2_128s) t fun t' =>
      Ctx sha2_128s σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (at' (scrB σ) Layout.oDigest) sha2_128s.m = Dv sha2_128s σ ∧
        VerifyTop.MidV sha2_128s σ t' :=
  WP.seq (WP.mono (hashD2_ok hK hsl h4 hc hr) fun _ ⟨c, r, D⟩ => mid_ok hK c r D)

end

/-- The digest's hash, in two runs. -/
theorem hashD2_ct {σ₁ σ₂ : State} (hK₁ : VG sha2_128s σ₁) (hK₂ : VG sha2_128s σ₂) (hE : PubE σ₁ σ₂)
    (hsl : sigL σ₁ = sha2_128s.sigLen) (h4 : ctxL σ₁ < 256) :
    RelCT isa (fun a b => (Ctx sha2_128s σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx sha2_128s σ₂ b ∧ HRegs σ₂ b))
      (Impl.SlhDsa.Arm.Sha2.hashDMid sha2_128s) (fun _ _ => True) := by
  have h4₂ : ctxL σ₂ < 256 := by rw [show ctxL σ₂ = ctxL σ₁ by simp only [ctxL, hE.a0]]; exact h4
  have hsl₂ : sigL σ₂ = sha2_128s.sigLen := by rw [show sigL σ₂ = sigL σ₁ by simp only [sigL, hE.a2]]; exact hsl
  refine Sha2Mid.relSeq (RelCT.mono ((verifyEnv hK₁ hK₂ hE).hashD_ct (env_msgRegs hK₁ hK₂ hE h4)
      (env_R hK₁ hK₂ hE _ (by decide)) (env_pieceR hK₁ hK₂ hE hsl) (env_extR hK₁ hK₂ hE hsl)
      (env_len hK₁ hK₂ hE h4) (env_digest hK₁ hK₂ hE))
    (fun a b ⟨ha, hb⟩ => ⟨.inl ha, .inr hb⟩) fun _ _ h => h)
    (fun a ⟨ca, ra⟩ => hashD2_ok hK₁ hsl h4 ca ra) (fun b ⟨cb, rb⟩ => hashD2_ok hK₂ hsl₂ h4₂ cb rb) ?_
  exact Sha2Mid.midInit_ct (S := scrB σ₁) (fun a ha => ha.1.scr hK₁)
    (fun b hb => by have := hb.1.scr hK₂; rwa [show scrB σ₂ = scrB σ₁ from hE.a3.symm] at this)

/-! ## `Verified` -/

theorem set4 : TopTaint.Set4 sha2_128s := .inr (.inr (.inr rfl))

/-- `vg_slhdsa_sha2_128s_verify`, over any `forsPk` and `xmssPk` verified
against their contracts (and without frames), meets `verifyContract` in
constant time. -/
theorem verifySha2_verified {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns)
    (hF : VFnsOk sha2_128s f) :
    Verified Arm.target (Impl.SlhDsa.Arm.Sha2.verify sha2_128s f g)
      (Spec.SlhDsa.verifyContract sha2_128s Arm.abi 16) := by
  have hp := VerifyTop.vs_of set4
  have hd := VerifyTop.enc_d set4
  refine Verified.of_correct (k := VerifyTop.vgK sha2_128s) (fun s h => ?_)
    (VerifyTop.verifyWith_ct_of set4 hp.vp fun hK₁ hK₂ hS h4 =>
      VerifyTop.bodyWith_ct_of set4 hp hd g hF hK₁ hK₂ hS
        (fun _ _ hK hsl e c r => hashDMid_ok hK hsl (e ▸ h4) c r) (hashD2_ct hK₁ hK₂ hS.pub hS.sl h4))
    (VerifyTop.vg_implies set4)
  obtain ⟨t, s', e, hq⟩ := VerifyTop.verifyWith_wp hp.vp (fun σ s hK h4 hsl hs =>
    VerifyTop.bodyWith_ok hp hd g hF hK hsl hs (by lit_decide) fun _ c r => hashDMid_ok hK hsl h4 c r) h
  exact ⟨t, s', e, hq.1, hq.2⟩

/-! ## The frames -/

theorem init_codeOk : CodeOk Impl.SlhDsa.Arm.Sha2.sInit 8 :=
  CodeOk.seq (VerifyTop.blk8 _) (CodeOk.call ((CodeOk.block _).mono (Nat.zero_le _)))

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

theorem hashD_codeOk (p : Params) (r : Reg) : CodeOk (Impl.SlhDsa.Arm.Sha2.hashD p r) 16 := by
  have hi : CodeOk Impl.SlhDsa.Arm.Sha2.sInit 16 := init_codeOk.mono (by decide)
  exact CodeOk.seq (CodeOk.seq hi (pieces_codeOk _ _ (CodeOk.seq (upd_codeOk _ _ _) (CodeOk.seq (upd_codeOk _ _ _)
    (CodeOk.seq (upd_codeOk _ _ _) (fin_codeOk _ _)))))) (CodeOk.seq ((CodeOk.block _).mono (Nat.zero_le _))
    (CodeOk.seq hi (CodeOk.seq (upd_codeOk _ _ _) (fin_codeOk _ _))))

/-- SHA2 verification's frames are its hash's (16 bytes), given that `forsPk`
and `xmssPk` use none; it calls nothing indirectly. -/
theorem verifySha2_codeOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (g : Impl.SlhDsa.Arm.Verify.VFns)
    (hfc : CodeOk (Impl.SlhDsa.Arm.Verify.forsPk p f) 0) (hxc : CodeOk (Impl.SlhDsa.Arm.Verify.xmssPk p f) 0) :
    CodeOk (Impl.SlhDsa.Arm.Sha2.verify p f g) 16 := by
  have b16 : ∀ is (_ : fpOk (.block is) = true := by block_fp), CodeOk (.block is) 16 :=
    fun is h => (CodeOk.block is h).mono (Nat.zero_le _)
  have layer : CodeOk (Impl.SlhDsa.Arm.Verify.layerBody p f g) 16 :=
    CodeOk.seq (VerifyTop.lanes_codeOkVerify p (fun is h => b16 is h)).2 (CodeOk.seq (CodeOk.call (hxc.mono (Nat.zero_le _))) (b16 _))
  have body : CodeOk (Impl.SlhDsa.Arm.Verify.verifyBodyWith p f g (Impl.SlhDsa.Arm.Sha2.hashDMid p)) 16 :=
    CodeOk.seq (b16 _) (CodeOk.seq (CodeOk.seq (hashD_codeOk p _) (Sha2Mid.midInit_codeOk.mono (Nat.zero_le _)))
      (CodeOk.seq (VerifyTop.lanes_codeOkVerify p (fun is h => b16 is h)).1
      (CodeOk.seq (CodeOk.call (hfc.mono (Nat.zero_le _))) (CodeOk.seq (b16 _) (CodeOk.seq (CodeOk.loop layer)
        (b16 _))))))
  have sub := VerifyTop.subChunks_leaves
  exact CodeOk.seq (b16 _) (CodeOk.ite (b16 _) (CodeOk.seq (b16 _) (CodeOk.ite (b16 _) body)))

/-! ## Without secret residue -/

/-- `vg_slhdsa_sha2_128s_verify` as emitted (`Impl.SlhDsa.Arm.Fn.verifySha2`,
`scrubAll 32 16` in a frame with a frame record), over any `forsPk` and `xmssPk` without frames, verified
against their contracts and using no stack, meets its contract in constant
time and returns without secret residue. -/
theorem verifySha2_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns} (g : Impl.SlhDsa.Arm.Verify.VFns)
    (hF : VFnsOk sha2_128s f) (hfc : CodeOk (Impl.SlhDsa.Arm.Verify.forsPk sha2_128s f) 0)
    (hxc : CodeOk (Impl.SlhDsa.Arm.Verify.xmssPk sha2_128s f) 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.verifySha2 sha2_128s f g)
      (verifySha2_128sApi.contract Arm.abi (16 + 24)) 32 :=
  Rec.framedAll (api := verifySha2_128sApi)
    { code := Impl.SlhDsa.Arm.Sha2.verify sha2_128s f g, verified := verifySha2_verified g hF }
    (VerifyTop.verify_postOut sha2_128s) (scrubSideF_of (verifySha2_codeOk sha2_128s f g hfc hxc)
      VerifyTop.frameOk_16 _)
    (Proof.SlhDsa.verify_local sha2_128s _)
    (by arm_frame_sat)
    (hm := rfl) (hp := rfl)

end VG.Proof.SlhDsa.Arm.VerifySha2
