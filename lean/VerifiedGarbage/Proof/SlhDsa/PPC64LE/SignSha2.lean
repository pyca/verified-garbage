module

-- separate module: sign's hashes of the message, built beside verify's body proofs, which it does not import

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignCT
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sha2HashCT
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sha2Mid
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA-SHA2-128s on PPC64LE: `sign`

The hashes of the message (`Proof/SlhDsa/PPC64LE/Sha2Hash.lean`) in the
context of `sign`'s body (`signEnv`, from both runs' entry states): `R`
(`hashR2_ok`), then the digest (`hashD2_ok`), as `bodyWith_ok` and
`bodyWith_ct` take them; then `signSha2_verified`, against `signContract`.
As AArch64's (`Proof/SlhDsa/AArch64/SignSha2.lean`). What `verify`'s hash
of the message shares with them (the SHA2 hashes of the specification,
`hsrc`, `len_add_le`, `par_128s`) is stated apart from `sign`'s context.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Sign

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Impl.SlhDsa.PPC64LE.Sha2 (oKp oHs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.PPC64LE.KeyGen (Set7)
open VG.Proof.SlhDsa.PPC64LE.Sha2Hash (HEnv hashW)
open VG.Proof.SlhDsa.PPC64LE.Blocks (bytesAt_frame)

/-! ## What `sign` and `verify` share -/

theorem prfMsg_sha2 {p : Params} (hf : p.family = .sha2) (hc : p.category = 1) (K rnd M : List Byte) :
    prfMsg p K rnd M = (Spec.Hmac.hmac Spec.Hmac.sha256 K (rnd ++ M)).take p.n := by
  simp only [prfMsg, hf, hc, ite_true]

theorem hMsg_sha2 {p : Params} (hf : p.family = .sha2) (hc : p.category = 1) (hm : 0 < p.m ∧ p.m ≤ 32)
    (R PK ROOT M : List Byte) :
    hMsg p R PK ROOT M =
      (Spec.Sha256.hash (R ++ PK ++ Spec.Sha256.hash (R ++ PK ++ ROOT ++ M) ++ [0, 0, 0, 0])).take p.m := by
  simp only [hMsg, hf, hc, ite_true, Spec.Mgf1.mgf1, Spec.Mgf1.sha256]
  rw [show (p.m + 32 - 1) / 32 = 1 by omega]
  simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

/-- Two disjoint regions within the address space are at most as long as it. -/
theorem len_add_le {a b : Addr} {n m : Nat} (hd : Region.Disjoint ⟨a, n⟩ ⟨b, m⟩) (ha : a.toNat + n ≤ 2 ^ 64)
    (hb : b.toNat + m ≤ 2 ^ 64) (hm : 0 < m) (hn : 0 < n) : n + m ≤ 2 ^ 64 := by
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

/-- The register of the entry state a register of the body holds
(`msg`, `msg_len`, `ctx`, `ctx_len`, `addrnd`, `sig`). -/
def hsrc : Reg → Reg
  | .r20 => .r4 | .r21 => .r5 | .r22 => .r6 | .r23 => .r7 | .r24 => .r8 | _ => .r9

theorem hsrc_mem : ∀ r ∈ [Reg.r20, .r21, .r22, .r23, .r24, .r25],
    hsrc r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10] := by
  decide

/-- A region in the regions `rs`. -/
theorem covers_of_mem {r : Region} {rs : List Region} (h : r ∈ rs) : PPC64LE.Covers [r] rs :=
  fun _ _ ⟨q, hq, hc⟩ => ⟨r, h, by simp only [List.mem_singleton] at hq; subst hq; exact hc⟩

theorem par_128s : VPar sha2_128s :=
  ⟨by decide, .inr rfl, rfl, by unfold VG.Proof.SlhDsa.X86_64.ForsCT.P6; decide, ⟨by decide, .inr rfl, by decide,
    by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## The context of `sign`'s hashes -/

section
variable {p : Params} {σ₁ σ₂ : State}

theorem PubE.e {r : Reg} (hE : PubE σ₁ σ₂) (hr : r ∈ [Reg.r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10] := by decide) :
    σ₂.gpr r = σ₁.gpr r := (hE.regs r hr).symm

theorem pubE_refl (σ : State) : PubE σ σ := ⟨fun _ _ => rfl, rfl⟩

theorem free_eq (hE : PubE σ₁ σ₂) : Free p σ₂ = Free p σ₁ := by
  funext r; simp only [Free, SCR, SIG, PROT, hE.e (r := .r9), hE.e (r := .r10), hE.sp]

theorem hregs_call {σ t t' : State} (hr : HRegs σ t) (hcs : ∀ r ∈ preserved, t'.gpr r = t.gpr r) :
    HRegs σ t' :=
  ⟨by rw [hcs .r20 (by decide), hr.r20], by rw [hcs .r21 (by decide), hr.r21],
    by rw [hcs .r22 (by decide), hr.r22], by rw [hcs .r23 (by decide), hr.r23],
    by rw [hcs .r24 (by decide), hr.r24], by rw [hcs .r25 (by decide), hr.r25]⟩

theorem hregs_val {σ t : State} (hr : HRegs σ t) : ∀ r ∈ [Reg.r20, .r21, .r22, .r23, .r24, .r25],
    t.gpr r = σ.gpr (hsrc r) := by
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hr.r20, hr.r21, hr.r22, hr.r23, hr.r24, hr.r25]

/-- `scratch` from `oKp` on, which the hashes use, is free. -/
theorem work_free (σ : State) {o l : Nat} (h₁ : oKp ≤ o) (h₂ : o + l ≤ oHs + 256) :
    Free p σ ⟨at' (σ.gpr .r10) o, l⟩ :=
  .inl ⟨Offset.sub_base _ (by rw [Sha2Hash.HEnv.oHs_eq] at h₂; simp only [scratchLen]; omega),
    Offset.disjoint _ (.inr (by rw [Sha2Hash.HEnv.oKp_eq] at h₁; simp only [Layout.oTop]; omega))
      (by rw [Sha2Hash.HEnv.oHs_eq] at h₂; omega) (by simp only [Layout.oTop]; omega)⟩

/-- The context of the hashes of the message in two runs of `sign`, from the
entry states `σ₁` and `σ₂` (or one, `σ₁ = σ₂`). -/
def signEnv (hz : Sz p) (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂) : HEnv where
  S := σ₁.gpr .r10
  SP := σ₁.sp
  C t := (Ctx p σ₁ t ∧ HRegs σ₁ t) ∨ (Ctx p σ₂ t ∧ HRegs σ₂ t)
  Free := Free p σ₁
  R := [.r20, .r21, .r22, .r23, .r24, .r25]
  val r := σ₁.gpr (hsrc r)
  sp := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.sp
    · rw [c.sp, hE.sp]
  r19 := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.r19
    · rw [c.r19, hE.e]
  cst := fun h r hr => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact hregs_val h r hr
    · rw [hregs_val h r hr, hE.e (hsrc_mem r hr)]
  call := fun h hrd hwr hsp hcs hf hfr => by
    rcases h with ⟨c, r⟩ | ⟨c, r⟩
    · exact .inl ⟨c.of_cs hz.n32 hK₁ hrd hwr hsp hcs hf hfr, hregs_call r hcs⟩
    · exact .inr ⟨c.of_cs hz.n32 hK₂ hrd hwr hsp hcs hf (by rw [free_eq hE]; exact hfr), hregs_call r hcs⟩
  wk := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.wr, hK₁.wr]; simp [scratchLen]
    · rw [c.wr, hK₂.wr, hE.e (r := .r10)]; simp [scratchLen]
  workFree := work_free σ₁
  stkFree := .inr (.inr fun _ h => h)
  stkScr := hK₁.stk_scr
  sp48 := hK₁.sp

variable (hz : Sz p) (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂)

theorem env_val (r : Reg) : (signEnv hz hK₁ hK₂ hE).val r = σ₁.gpr (hsrc r) := rfl
theorem env_S : (signEnv hz hK₁ hK₂ hE).S = σ₁.gpr .r10 := rfl
theorem env_SP : (signEnv hz hK₁ hK₂ hE).SP = σ₁.sp := rfl

theorem env_R : ∀ r ∈ [Reg.r20, .r21, .r22, .r23, .r24, .r25], r ∈ (signEnv hz hK₁ hK₂ hE).R := fun _ h => h

/-- A piece the hashes read: in both entry states' regions, apart from
`scratch` and the stack. -/
theorem env_piece' {a : Addr} {l : Nat} (hl : l < 2 ^ 64) (h₁ : PPC64LE.Covers [⟨a, l⟩] (σ₁.rd ++ σ₁.wr))
    (h₂ : PPC64LE.Covers [⟨a, l⟩] (σ₂.rd ++ σ₂.wr)) (hd : Region.Disjoint ⟨a, l⟩ ⟨σ₁.gpr .r10, scratchLen⟩)
    (hs : (below σ₁.sp 48).Disjoint ⟨a, l⟩) : (signEnv hz hK₁ hK₂ hE).Piece a l :=
  ⟨fun t h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.rd, c.wr]; exact h₁
    · rw [c.rd, c.wr]; exact h₂,
    hd.sub_right (Offset.sub_base _ (by rw [Sha2Hash.HEnv.oHs_eq]; simp only [scratchLen]; omega)), hs, hl⟩

include hK₁ hK₂ hE in
/-- Both runs' regions are the same. -/
theorem regs_eq : σ₂.rd ++ σ₂.wr = σ₁.rd ++ σ₁.wr := by
  rw [hK₁.rd, hK₂.rd, hK₁.wr, hK₂.wr, hE.e (r := .r3), hE.e (r := .r4), hE.e (r := .r5), hE.e (r := .r6),
    hE.e (r := .r7), hE.e (r := .r8), hE.e (r := .r9), hE.e (r := .r10)]

theorem env_piece {a : Addr} {l : Nat} (hl : l < 2 ^ 64) (h₁ : PPC64LE.Covers [⟨a, l⟩] (σ₁.rd ++ σ₁.wr))
    (hd : Region.Disjoint ⟨a, l⟩ ⟨σ₁.gpr .r10, scratchLen⟩)
    (hs : (below σ₁.sp 48).Disjoint ⟨a, l⟩) : (signEnv hz hK₁ hK₂ hE).Piece a l :=
  env_piece' hz hK₁ hK₂ hE hl h₁ (by rw [regs_eq hK₁ hK₂ hE]; exact h₁) hd hs

/-- The pieces of `M′` and `addrnd`. -/
theorem env_ctx (h7 : (σ₁.gpr .r7).toNat < 256) :
    (signEnv hz hK₁ hK₂ hE).Piece ((signEnv hz hK₁ hK₂ hE).val .r22) ((signEnv hz hK₁ hK₂ hE).val .r23).toNat :=
  env_piece hz hK₁ hK₂ hE (by show (σ₁.gpr .r7).toNat < 2 ^ 64; omega)
    (covers_of_mem (by rw [hK₁.rd]; simp [signEnv, hsrc])) hK₁.ctx_scr hK₁.stk_ctx

theorem env_msg :
    (signEnv hz hK₁ hK₂ hE).Piece ((signEnv hz hK₁ hK₂ hE).val .r20) ((signEnv hz hK₁ hK₂ hE).val .r21).toNat :=
  env_piece hz hK₁ hK₂ hE (BitVec.isLt _)
    (covers_of_mem (by rw [hK₁.rd]; simp [signEnv, hsrc])) hK₁.msg_scr hK₁.stk_msg

theorem env_rnd (hn : p.n = 16) : (signEnv hz hK₁ hK₂ hE).Piece ((signEnv hz hK₁ hK₂ hE).val .r24) 16 :=
  env_piece hz hK₁ hK₂ hE (by decide)
    (covers_of_mem (by rw [hK₁.rd, ← hn]; simp [signEnv, hsrc])) (by rw [← hn]; exact hK₁.rnd_scr)
    (by rw [← hn]; exact hK₁.stk_rnd)

/-- The first `k ≤ 32` bytes of `sig`. -/
theorem sig_sub (hsig : 32 ≤ p.sigLen) {k : Nat} (hk : k ≤ 32) : Region.Sub ⟨σ₁.gpr .r9, k⟩ (SIG p σ₁) :=
  Region.sub_prefix (Nat.le_trans hk hsig)

theorem sig_cov (hsig : 32 ≤ p.sigLen) {k : Nat} (hk : k ≤ 32) {σ : State} (hK : SG p σ) (h9 : σ.gpr .r9 = σ₁.gpr .r9) :
    PPC64LE.Covers [⟨σ₁.gpr .r9, k⟩] σ.wr := by
  rw [hK.wr, ← h9]
  exact PPC64LE.Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self .., 0, by simp, by simp only [Nat.zero_add]; omega⟩

theorem env_sigR (hsig : 32 ≤ p.sigLen) : (signEnv hz hK₁ hK₂ hE).Piece ((signEnv hz hK₁ hK₂ hE).val .r25) 16 :=
  env_piece hz hK₁ hK₂ hE (by decide) (Sha2Hash.covers_wr (s := σ₁) (sig_cov hsig (by decide) hK₁ rfl))
    (hK₁.sig_scr.sub_left (sig_sub hsig (by decide))) (hK₁.stk_sig.sub_right (sig_sub hsig (by decide)))

/-- `M′`'s length, with the 82 bytes the hashes put before it. -/
theorem msg_len (hK : SG p σ₁) (h7 : (σ₁.gpr .r7).toNat < 256) :
    82 + (σ₁.gpr .r7).toNat + (σ₁.gpr .r5).toNat < 2 ^ 64 := by
  by_cases h0 : (σ₁.gpr .r5).toNat = 0
  · omega
  · have := len_add_le hK.msg_scr hK.f_msg hK.f_scr (by simp only [scratchLen]; omega) (by omega)
    simp only [scratchLen] at this; omega

end

/-! ## The hashes of one run -/

section
variable {p : Params} {σ t : State}

theorem sha2_n : sha2_128s.n = 16 := rfl

/-- `SK.prf`, at `oSkPrf`. -/
theorem skPrf_eq (hc : Ctx p σ t) (hn : p.n = 16) :
    bytesAt t.mem (at' (σ.gpr .r10) Layout.oSkPrf) 16 = chunk (skB p σ) p.n 1 := by
  rw [show Layout.oSkPrf = Layout.oKeys + 32 * 1 from rfl, ← hn]
  exact (hc.keys 1 (by decide)).trans (key_chunk _ σ (by decide))

/-- `M′` and `addrnd`, as the hashes read them. -/
theorem mprime_bytes (hK : SG p σ) (hc : Ctx p σ t) :
    bytesAt t.mem (at' (σ.gpr .r10) Layout.oHdr) 2 ++ bytesAt t.mem (σ.gpr .r6) (σ.gpr .r7).toNat ++
      bytesAt t.mem (σ.gpr .r4) (σ.gpr .r5).toNat = mPrime σ := by
  rw [hc.hdr, hc.bytes_out (by have := hK.f_ctx; omega) hK.ctx_scr hK.ctx_sig hK.stk_ctx.symm,
    hc.bytes_out (by have := hK.f_msg; omega) hK.msg_scr hK.msg_sig hK.stk_msg.symm]

theorem rnd_bytes (hK : SG p σ) (hc : Ctx p σ t) : bytesAt t.mem (σ.gpr .r8) p.n = rndB p σ :=
  hc.bytes_out (by have := hK.f_rnd; omega) hK.rnd_scr hK.rnd_sig hK.stk_rnd.symm

/-- `R`, HMAC-SHA-256 of `M′`, to the signature's first `n` bytes. -/
theorem hashR2_ok (hp : p = sha2_128s) (hK : SG p σ) (h7 : (σ.gpr .r7).toNat < 256) (hc : Ctx p σ t)
    (hr : HRegs σ t) :
    WP isa (Impl.SlhDsa.PPC64LE.Sha2.hashR p) t fun t' =>
      Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .r9) p.n = Rv p σ := by
  subst hp
  have hz : Sz sha2_128s := Set7.sz (.inr rfl)
  have hsig : 32 ≤ sha2_128s.sigLen := by decide
  have hR := env_R hz hK hK (pubE_refl σ)
  refine (signEnv hz hK hK (pubE_refl σ)).hashR_ok (p := sha2_128s) rfl (hR _ (by decide)) (hR _ (by decide))
    (hR _ (by decide)) (hR _ (by decide)) (hR _ (by decide)) (hR _ (by decide))
    (env_rnd hz hK hK _ rfl) hK.rnd_scr (env_ctx hz hK hK _ h7) hK.ctx_scr (env_msg hz hK hK _) hK.msg_scr
    (msg_len hK h7)
    (fun t h => by rcases h with ⟨c, _⟩ | ⟨c, _⟩ <;> (rw [c.wr]; exact sig_cov hsig (by decide) hK rfl))
    (hK.sig_scr.sub_left (sig_sub hsig (Nat.le_refl _))) (hK.stk_sig.sub_right (sig_sub hsig (Nat.le_refl _)))
    (.inr (.inl (sig_sub hsig (Nat.le_refl _)))) (.inl ⟨hc, hr⟩) (skPrf_eq hc rfl) fun t' c' hb _ => ?_
  have cr : Ctx sha2_128s σ t' ∧ HRegs σ t' := by rcases c' with h | h <;> exact h
  refine ⟨cr.1, cr.2, ?_⟩
  rw [← bytesAt_take _ _ (show sha2_128s.n ≤ 32 by decide)]
  rw [show σ.gpr .r9 = (signEnv hz hK hK (pubE_refl σ)).val .r25 from rfl, hb, Rv,
    prfMsg_sha2 rfl rfl]
  simp only [env_val, env_S, hsrc]
  rw [← mprime_bytes hK hc, ← rnd_bytes hK hc, sha2_n]
  simp only [List.append_assoc]

/-- `scratch`'s digest, which the digest's hash writes, is free. -/
theorem digest_free (σ : State) : Free p σ ⟨at' (σ.gpr .r10) Layout.oDigest, 32⟩ :=
  .inl ⟨Offset.sub_base _ (by simp only [scratchLen, Layout.oDigest]; omega),
    Offset.disjoint _ (.inr (by simp only [Layout.oTop, Layout.oDigest]; omega)) (by simp only [Layout.oDigest]; omega)
      (by simp only [Layout.oTop]; omega)⟩

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`. -/
theorem hashD2_ok (hp : p = sha2_128s) (hK : SG p σ) (h7 : (σ.gpr .r7).toNat < 256) (hc : Ctx p σ t)
    (hr : HRegs σ t) (hR : bytesAt t.mem (σ.gpr .r9) p.n = Rv p σ) :
    WP isa (Impl.SlhDsa.PPC64LE.Sha2.hashD p .r25) t fun t' =>
      Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .r9) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (σ.gpr .r10) Layout.oDigest) p.m = Dv p σ := by
  subst hp
  have hz : Sz sha2_128s := Set7.sz (.inr rfl)
  have hsig : 32 ≤ sha2_128s.sigLen := by decide
  have hRe := env_R hz hK hK (pubE_refl σ)
  have hsR : Region.Sub ⟨σ.gpr .r9, 16⟩ (SIG sha2_128s σ) := sig_sub hsig (by decide)
  refine (signEnv hz hK hK (pubE_refl σ)).hashD_ok (p := sha2_128s) rfl (hRe _ (by decide)) (hRe _ (by decide))
    (hRe _ (by decide)) (hRe _ (by decide)) (r := .r25) (hRe _ (by decide)) (by decide) (by decide)
    (env_sigR hz hK hK _ hsig) (hK.sig_scr.sub_left hsR) (env_ctx hz hK hK _ h7) (env_msg hz hK hK _)
    (by simp only [env_val, hsrc]; have := msg_len hK h7; omega) (digest_free σ)
    (.inl ⟨hc, hr⟩) fun t' c' hd hf' => ?_
  have cr : Ctx sha2_128s σ t' ∧ HRegs σ t' := by rcases c' with h | h <;> exact h
  refine ⟨cr.1, cr.2, ?_, ?_⟩
  · rw [bytesAt_frame hf' (fun q hq => ?_) (by decide), hR]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (hK.sig_scr.sub_left hsR).sub_right
        (Offset.sub_base _ (by rw [Sha2Hash.HEnv.oKp_eq]; simp only [scratchLen]; omega))
    · exact (hK.sig_scr.sub_left hsR).sub_right (Offset.sub_base _ (by simp only [scratchLen, Layout.oDigest]; omega))
    · exact (hK.stk_sig.sub_right hsR).symm
  · simp only [env_val, env_S, hsrc] at hd
    have hR' : bytesAt t.mem (σ.gpr .r9) 16 = Rv sha2_128s σ := hR
    have k2 : bytesAt t.mem (at' (σ.gpr .r10) Layout.oPkSeed) 16 = chunk (skB sha2_128s σ) sha2_128s.n 2 :=
      (hc.keys 2 (by decide)).trans (key_chunk _ σ (by decide))
    have k3 : bytesAt t.mem (at' (σ.gpr .r10) Layout.oPkRoot) 16 = chunk (skB sha2_128s σ) sha2_128s.n 3 :=
      (hc.keys 3 (by decide)).trans (key_chunk _ σ (by decide))
    rw [← bytesAt_take _ _ (show sha2_128s.m ≤ 32 by decide), hd, Dv, hMsg_sha2 rfl rfl (by decide),
      ← mprime_bytes hK hc, hR', k2, k3]
    simp only [List.append_assoc]

end

/-! ## `sign` -/

section
variable {σ₁ σ₂ : State}

/-- The hashes of SLH-DSA-SHA2-128s's `sign`, in two runs. -/
theorem hashes_ct (hK₁ : SG sha2_128s σ₁) (hK₂ : SG sha2_128s σ₂) (hE : PubE σ₁ σ₂)
    (h7 : (σ₁.gpr .r7).toNat < 256) :
    RelCT isa (fun a b => (Ctx sha2_128s σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx sha2_128s σ₂ b ∧ HRegs σ₂ b))
      (Impl.SlhDsa.PPC64LE.Sha2.hashR sha2_128s) (fun _ _ => True) ∧
    RelCT isa (fun a b => (Ctx sha2_128s σ₁ a ∧ HRegs σ₁ a ∧ bytesAt a.mem (σ₁.gpr .r9) sha2_128s.n = Rv sha2_128s σ₁) ∧
      (Ctx sha2_128s σ₂ b ∧ HRegs σ₂ b ∧ bytesAt b.mem (σ₂.gpr .r9) sha2_128s.n = Rv sha2_128s σ₂))
      (Impl.SlhDsa.PPC64LE.Sha2.hashD sha2_128s .r25) (fun _ _ => True) := by
  have hz : Sz sha2_128s := Set7.sz (.inr rfl)
  have hsig : 32 ≤ sha2_128s.sigLen := by decide
  have hRe := env_R hz hK₁ hK₂ hE
  have hl := msg_len hK₁ h7
  refine ⟨RelCT.mono ((signEnv hz hK₁ hK₂ hE).hashR_ct (p := sha2_128s) rfl (hRe _ (by decide))
      (hRe _ (by decide)) (hRe _ (by decide)) (hRe _ (by decide)) (hRe _ (by decide)) (hRe _ (by decide))
      (env_rnd hz hK₁ hK₂ hE rfl) (env_ctx hz hK₁ hK₂ hE h7) (env_msg hz hK₁ hK₂ hE) hl
      (fun t h => by
        rcases h with ⟨c, _⟩ | ⟨c, _⟩
        · rw [c.wr]; exact sig_cov hsig (by decide) hK₁ rfl
        · rw [c.wr]; exact sig_cov hsig (by decide) hK₂ hE.e)
      (hK₁.sig_scr.sub_left (sig_sub hsig (Nat.le_refl _))) (hK₁.stk_sig.sub_right (sig_sub hsig (Nat.le_refl _))))
    (fun a b ⟨ha, hb⟩ => ⟨.inl ha, .inr hb⟩) fun _ _ h => h, ?_⟩
  refine RelCT.mono ((signEnv hz hK₁ hK₂ hE).hashD_ct (p := sha2_128s) rfl (hRe _ (by decide)) (hRe _ (by decide))
      (hRe _ (by decide)) (hRe _ (by decide)) (r := .r25) (hRe _ (by decide)) (.inr rfl)
      (env_sigR hz hK₁ hK₂ hE hsig) (hK₁.sig_scr.sub_left (sig_sub hsig (by decide)))
      (env_ctx hz hK₁ hK₂ hE h7) (env_msg hz hK₁ hK₂ hE) (by simp only [env_val, hsrc]; omega))
    (fun a b ⟨⟨ca, ra, _⟩, ⟨cb, rb, _⟩⟩ => ⟨.inl ⟨ca, ra⟩, .inr ⟨cb, rb⟩⟩) fun _ _ h => h

end

/-- `vg_slhdsa_sha2_128s_sign`, over any `forsSign` and `xmssTree` verified
against their contracts (and without frames), meets `signContract` in
constant time. -/
theorem signSha2_verified (f : Impl.SlhDsa.PPC64LE.Shake.Fns)
    (hpc : f.prep = Impl.SlhDsa.PPC64LE.Thash4Sha2.prep Impl.SlhDsa.PPC64LE.Layout.oPkSeed)
    (hx : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.xmssCode sha2_128s f) (xmssContract sha2_128s))
    (hxn : (Impl.SlhDsa.PPC64LE.Shake.xmssCode sha2_128s f).noFrames = true)
    (hf : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Shake.forsCode sha2_128s f) (forsContract sha2_128s))
    (hfn : (Impl.SlhDsa.PPC64LE.Shake.forsCode sha2_128s f).noFrames = true) :
    Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Sha2.sign Spec.SlhDsa.sha2_128s f)
      (Spec.SlhDsa.signContract Spec.SlhDsa.sha2_128s PPC64LE.abi 48) :=
  signWith_verified (Set7.sz (.inr rfl)) (by decide)
    (fun _ _ hK h7 hs hl => bodyWith_ok par_128s (Set7.lp (.inr rfl)) hx hxn hf hfn (hpc ▸ Sha2Mid.prep_ok rfl rfl)
      hK h7 hs hl
      (fun _ c r => hashR2_ok rfl hK h7 c r) (fun _ c r R => hashD2_ok rfl hK h7 c r R))
    fun _ _ hK₁ hK₂ hE h7₁ h7₂ => bodyWith_ct (.inr rfl) par_128s (Set7.lp (.inr rfl)) hx hxn hf hfn
      (hpc ▸ Sha2Mid.prep_ok rfl rfl) (hpc ▸ Sha2Mid.prep_ct) hK₁ hK₂ hE
      h7₁ h7₂ (fun _ _ hK h7 c r => hashR2_ok rfl hK h7 c r) (fun _ _ hK h7 c r R => hashD2_ok rfl hK h7 c r R)
      (hashes_ct hK₁ hK₂ hE h7₁).1 (hashes_ct hK₁ hK₂ hE h7₁).2

end VG.Proof.SlhDsa.PPC64LE.Sign
