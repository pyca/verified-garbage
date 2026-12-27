module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.ScrubSign
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Sha2HashCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.LitHidden
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Lit
import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Lit
meta import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
meta import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fn
meta import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved

/-!
# SLH-DSA-SHA2-128s on RISC-V: `sign`

The hashes of the message (`Proof/SlhDsa/RISCV64/Sha2Hash.lean`) in the
context of `sign`'s body (`signEnv`, from both runs' entry states): `R`
(`hashR2_ok`), then the digest (`hashD2_ok`), as `bodyWith_ok` and
`bodyWith_ct` take them, as on AArch64 (`Proof/SlhDsa/AArch64/SignSha2.lean`);
then `signSha2_verified`, against `signContract` with 608 bytes of stack,
and the function as emitted, with its cleanup (`signSha2_128s_scrubbed`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Sign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks VG.Proof.SlhDsa.RISCV64.Top
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Sha2 (oKp oHs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.RISCV64.Sha2Hash (HEnv hashW)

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

/-- The register of the entry state a register of the body holds. -/
def hsrc : Reg → Reg
  | .s3 => .a1 | .s4 => .a2 | .s5 => .a3 | .s6 => .a4 | .s7 => .a5 | _ => .a6

section
variable {p : Params} {σ₁ σ₂ : State}

theorem PubE.e {r : Reg} (hE : PubE σ₁ σ₂) (hr : r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7] := by decide) :
    σ₂.gpr r = σ₁.gpr r := (hE.regs r hr).symm

theorem free_eq (hE : PubE σ₁ σ₂) : Free p 608 σ₂ = Free p 608 σ₁ := by
  funext r; simp only [Free, PROT, hE.e (r := .a6), hE.e (r := .a7), hE.sp]

theorem hregs_val {σ t : State} (hc : Ctx p 608 σ t) (hr : HRegs σ t) :
    ∀ r ∈ [Reg.s3, .s4, .s5, .s6, .s7, .s8], t.gpr r = σ.gpr (hsrc r) := by
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hr.s3, hr.s4, hr.s5, hr.s6, hr.s7, hc.s8]

theorem hsrc_mem : ∀ r ∈ [Reg.s3, .s4, .s5, .s6, .s7, .s8], hsrc r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7] := by
  decide

theorem stk144 (hK : SG p 608 σ₁) : Region.Sub (below σ₁.sp 144) (below σ₁.sp 608) :=
  VG.RISCV64.below_sub (by decide) (by have h1 := σ₁.sp.isLt; have h2 := hK.sp; omega_using [h1, h2])

/-- The context of the hashes of the message in two runs of `sign`, from the
entry states `σ₁` and `σ₂` (or one, `σ₁ = σ₂`). -/
def signEnv (hz : Sz p) (hK₁ : SG p 608 σ₁) (hK₂ : SG p 608 σ₂) (hE : PubE σ₁ σ₂) : HEnv where
  S := σ₁.gpr .a7
  SP := σ₁.sp
  C t := (Ctx p 608 σ₁ t ∧ HRegs σ₁ t) ∨ (Ctx p 608 σ₂ t ∧ HRegs σ₂ t)
  Free := Free p 608 σ₁
  R := [.s3, .s4, .s5, .s6, .s7, .s8]
  val r := σ₁.gpr (hsrc r)
  sp := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.sp
    · rw [c.sp, hE.sp]
  s2 := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.s2
    · rw [c.s2, hE.e]
  cst := fun h r hr => by
    rcases h with ⟨c, h⟩ | ⟨c, h⟩
    · exact hregs_val c h r hr
    · rw [hregs_val c h r hr, hE.e (hsrc_mem r hr)]
  call := fun h hrd hwr hsp hcs hf hfr => by
    rcases h with ⟨c, r⟩ | ⟨c, r⟩
    · exact .inl ⟨c.of_frame hz.n32 hrd hwr hsp (fun r hr => hcs r (by revert hr; revert r; decide)) hf hfr,
        r.of_keep hcs⟩
    · exact .inr ⟨c.of_frame hz.n32 hrd hwr hsp (fun r hr => hcs r (by revert hr; revert r; decide)) hf
        (by rw [free_eq hE]; exact hfr), r.of_keep hcs⟩
  wk := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.wr, hK₁.wr]; simp
    · rw [c.wr, hK₂.wr, hE.e (r := .a7)]; simp
  workFree := fun h₁ h₂ => free_scr σ₁ (by rw [Sha2Hash.HEnv.oHs_eq] at h₂; omega)
    (.inr (by rw [Sha2Hash.HEnv.oKp_eq] at h₁; simp only [Layout.oTop]; omega)) hK₁.f_scr
  stkFree := free_stk hK₁ (by decide)
  stkScr := hK₁.stk_scr.sub_left (stk144 hK₁)
  sp144 := by have := hK₁.sp; omega
  spAl := hK₁.sp_al
  nS := hK₁.f_scr
  al := hK₁.al_scr

variable (hz : Sz p) (hK₁ : SG p 608 σ₁) (hK₂ : SG p 608 σ₂) (hE : PubE σ₁ σ₂)

theorem env_val (r : Reg) : (signEnv hz hK₁ hK₂ hE).val r = σ₁.gpr (hsrc r) := rfl
theorem env_S : (signEnv hz hK₁ hK₂ hE).S = σ₁.gpr .a7 := rfl

theorem env_R : ∀ r ∈ [Reg.s3, .s4, .s5, .s6, .s7, .s8], r ∈ (signEnv hz hK₁ hK₂ hE).R := fun _ h => h

/-- A piece the hashes read: in both entry states' regions, apart from
`scratch` and the stack. -/
theorem env_piece' {a : Addr} {l : Nat} (hl : l < 2 ^ 64) (h₁ : Covers [⟨a, l⟩] (σ₁.rd ++ σ₁.wr))
    (h₂ : Covers [⟨a, l⟩] (σ₂.rd ++ σ₂.wr)) (hd : Region.Disjoint ⟨a, l⟩ ⟨σ₁.gpr .a7, 65536⟩)
    (hs : (below σ₁.sp 608).Disjoint ⟨a, l⟩) : (signEnv hz hK₁ hK₂ hE).Piece a l :=
  ⟨fun t h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.rd, c.wr]; exact h₁
    · rw [c.rd, c.wr]; exact h₂,
    hd.sub_right (Offset.sub_base _ (by rw [Sha2Hash.HEnv.oHs_eq]; omega)),
    hs.sub_left (stk144 hK₁), hl⟩

theorem env_piece {a : Addr} {l : Nat} (hl : l < 2 ^ 64) (h₁ : (⟨a, l⟩ : Region) ∈ σ₁.rd ++ σ₁.wr)
    (h₂ : (⟨a, l⟩ : Region) ∈ σ₂.rd ++ σ₂.wr) (hd : Region.Disjoint ⟨a, l⟩ ⟨σ₁.gpr .a7, 65536⟩)
    (hs : (below σ₁.sp 608).Disjoint ⟨a, l⟩) : (signEnv hz hK₁ hK₂ hE).Piece a l :=
  env_piece' hz hK₁ hK₂ hE hl (Covers.of_mem fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact h₁)
    (Covers.of_mem fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact h₂) hd hs

end

section
variable {p : Params} {σ t : State}

/-- `M′`'s length, with the 82 bytes the hashes put before it. -/
theorem msg_len (hK : SG p 608 σ) (h4 : (σ.gpr .a4).toNat < 256) :
    82 + (σ.gpr .a4).toNat + (σ.gpr .a2).toNat < 2 ^ 64 := by
  by_cases h0 : (σ.gpr .a2).toNat = 0
  · omega
  · have := len_add_le hK.msg_scr hK.f_msg hK.f_scr (by omega) (by omega)
    omega

theorem pubE_refl (σ : State) : PubE σ σ := ⟨fun _ _ => rfl, rfl⟩

/-- `R`, HMAC-SHA-256 of `M′`, to the signature's first `n` bytes. -/
theorem hashR2_ok (hp : p = sha2_128s) (hK : SG p 608 σ) (h4 : (σ.gpr .a4).toNat < 256) (hc : Ctx p 608 σ t)
    (hr : HRegs σ t) :
    WP isa (Sha2.hashR p) t fun t' =>
      Ctx p 608 σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .a6) p.n = Rv p σ := by
  subst hp
  have hz : Sz sha2_128s := ⟨by decide, by decide, by decide, .inr rfl⟩
  have hsig : 32 ≤ sha2_128s.sigLen := by decide
  have hK' : bytesAt t.mem (at' (σ.gpr .a7) Layout.oSkPrf) 16 = chunk (skB sha2_128s σ) sha2_128s.n 1 := by
    rw [show Layout.oSkPrf = Layout.oKeys + 32 * 1 from rfl]
    exact (hc.keys 1 (by decide)).trans (key_chunk _ σ (by decide))
  have hR := env_R hz hK hK (pubE_refl σ)
  have hsR : Region.Sub ⟨σ.gpr .a6, 32⟩ ⟨σ.gpr .a6, sha2_128s.sigLen⟩ := Region.sub_prefix hsig
  refine (signEnv hz hK hK (pubE_refl σ)).hashR_ok (p := sha2_128s) rfl (hR _ (by decide)) (hR _ (by decide))
    (hR _ (by decide)) (hR _ (by decide)) (hR _ (by decide)) (hR _ (by decide))
    (env_piece hz hK hK _ (show 16 < 2 ^ 64 by decide)
      (by rw [hK.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl])
      (by rw [hK.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl]) hK.rnd_scr hK.stk_rnd) hK.rnd_scr
    (env_piece hz hK hK _ (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h4)) (by decide))
      (by rw [hK.rd]; simp [env_val, hsrc]) (by rw [hK.rd]; simp [env_val, hsrc]) hK.ctx_scr hK.stk_ctx) hK.ctx_scr
    (env_piece hz hK hK _ (BitVec.isLt _) (by rw [hK.rd]; simp [env_val, hsrc]) (by rw [hK.rd]; simp [env_val, hsrc])
      hK.msg_scr hK.stk_msg)
    hK.msg_scr (msg_len hK h4)
    (fun t h => by
      rcases h with ⟨c, _⟩ | ⟨c, _⟩ <;>
      · rw [c.wr, hK.wr]
        exact Covers.of_sub fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact ⟨_, List.mem_cons_self .., 0, by simp [env_val, hsrc], hsig⟩)
    (hK.sig_scr.sub_left hsR) ((hK.stk_sig.sub_right hsR).sub_left (stk144 hK))
    (show Free sha2_128s 608 σ ⟨σ.gpr .a6, 32⟩ from ⟨(hK.sig_scr.sub_left hsR).symm.sub_left
      (Offset.sub_base _ (show Layout.oTop + 256 ≤ 65536 by decide)), .inr (.inl hsR)⟩)
    (.inl ⟨hc, hr⟩) hK' fun t' c' hb _ => ?_
  have cr : Ctx sha2_128s 608 σ t' ∧ HRegs σ t' := by rcases c' with h | h <;> exact h
  refine ⟨cr.1, cr.2, ?_⟩
  rw [← bytesAt_take _ _ (show sha2_128s.n ≤ 32 by decide)]
  change (bytesAt t'.mem (σ.gpr .a6) 32).take 16 = _
  rw [show σ.gpr .a6 = (signEnv hz hK hK (pubE_refl σ)).val .s8 from rfl, hb, Rv,
    prfMsg_sha2 rfl rfl, ← mprime_eq hK hc hr, hr.s3, hr.s4, hr.s5, hr.s6]
  simp only [env_val, hsrc, env_S]
  rw [rndB, show sha2_128s.n = 16 from rfl, hc.bytes_in (l := 16) (by decide) hK.rnd_scr hK.rnd_sig hK.stk_rnd.symm]
  simp only [List.append_assoc]

/-- `R`'s 16 bytes, at the start of `sig`, as the digest's hash reads them. -/
theorem sigR_cov {σ' : State} (hK : SG p 608 σ') (hsig : 16 ≤ p.sigLen) :
    Covers [⟨σ'.gpr .a6, 16⟩] (σ'.rd ++ σ'.wr) := by
  rw [hK.wr]
  exact Covers.right (Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self .., 0, by simp, hsig⟩)

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`. -/
theorem hashD2_ok (hp : p = sha2_128s) (hK : SG p 608 σ) (h4 : (σ.gpr .a4).toNat < 256) (hc : Ctx p 608 σ t)
    (hr : HRegs σ t) (hR : bytesAt t.mem (σ.gpr .a6) p.n = Rv p σ) :
    WP isa (Sha2.hashD p .s8) t fun t' =>
      Ctx p 608 σ t' ∧ bytesAt t'.mem (σ.gpr .a6) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (σ.gpr .a7) Layout.oDigest) p.m = Dv p σ := by
  subst hp
  have hz : Sz sha2_128s := ⟨by decide, by decide, by decide, .inr rfl⟩
  have hsig : 16 ≤ sha2_128s.sigLen := by decide
  have hRe := env_R hz hK hK (pubE_refl σ)
  have hsR : Region.Sub ⟨σ.gpr .a6, 16⟩ ⟨σ.gpr .a6, sha2_128s.sigLen⟩ := Region.sub_prefix hsig
  have hl := msg_len hK h4
  refine (signEnv hz hK hK (pubE_refl σ)).hashD_ok (p := sha2_128s) rfl (hRe _ (by decide)) (hRe _ (by decide))
    (hRe _ (by decide)) (hRe _ (by decide)) (r := .s8) (hRe _ (by decide)) (by decide)
    (env_piece' hz hK hK _ (show 16 < 2 ^ 64 by decide) (sigR_cov hK hsig) (sigR_cov hK hsig)
      (hK.sig_scr.sub_left hsR) (hK.stk_sig.sub_right hsR)) (hK.sig_scr.sub_left hsR)
    (env_piece hz hK hK _ (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h4)) (by decide))
      (by rw [hK.rd]; simp [env_val, hsrc]) (by rw [hK.rd]; simp [env_val, hsrc]) hK.ctx_scr hK.stk_ctx)
    (env_piece hz hK hK _ (BitVec.isLt _) (by rw [hK.rd]; simp [env_val, hsrc]) (by rw [hK.rd]; simp [env_val, hsrc])
      hK.msg_scr hK.stk_msg) (by simp only [env_val, hsrc]; omega)
    (free_scr σ (by simp only [Layout.oDigest]; omega) (.inr (by simp only [Layout.oTop, Layout.oDigest]; omega))
      hK.f_scr)
    (.inl ⟨hc, hr⟩) fun t' c' hd hf' => ?_
  have cr : Ctx sha2_128s 608 σ t' ∧ HRegs σ t' := by rcases c' with h | h <;> exact h
  refine ⟨cr.1, ?_, ?_⟩
  · rw [bytesAt_frame hf' (fun q hq => ?_) (by decide), hR]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (hK.sig_scr.sub_left hsR).sub_right (Offset.sub_base _ (by rw [Sha2Hash.HEnv.oKp_eq]; omega))
    · exact (hK.sig_scr.sub_left hsR).sub_right (Offset.sub_base _ (by simp only [Layout.oDigest]; omega))
    · exact ((hK.stk_sig.sub_right hsR).sub_left (stk144 hK)).symm
  · rw [← bytesAt_take _ _ (show sha2_128s.m ≤ 32 by decide)]
    change (bytesAt t'.mem (at' (signEnv hz hK hK (pubE_refl σ)).S Layout.oDigest) 32).take sha2_128s.m = _
    rw [hd, Dv, hMsg_sha2 rfl rfl (by decide), ← mprime_eq hK hc hr, hr.s3, hr.s4, hr.s5, hr.s6]
    simp only [env_val, hsrc, env_S]
    have hR' : bytesAt t.mem (σ.gpr .a6) 16 = Rv sha2_128s σ := hR
    have k2 : bytesAt t.mem (at' (σ.gpr .a7) Layout.oPkSeed) 16 = chunk (skB sha2_128s σ) sha2_128s.n 2 :=
      (hc.keys 2 (by decide)).trans (key_chunk _ σ (by decide))
    have k3 : bytesAt t.mem (at' (σ.gpr .a7) Layout.oPkRoot) 16 = chunk (skB sha2_128s σ) sha2_128s.n 3 :=
      (hc.keys 3 (by decide)).trans (key_chunk _ σ (by decide))
    rw [hR', k2, k3]
    simp only [List.append_assoc]

end

/-! ## `sign` -/

theorem par_128s : VPar sha2_128s :=
  ⟨by decide, .inr rfl, rfl, by unfold VG.Proof.SlhDsa.X86_64.ForsCT.P6; decide, ⟨by decide, .inr rfl, by decide,
    by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem sgOk_sha2 (set : String) : SgOk sha2_128s (Fn.sha2Fns sha2_128s set) :=
  ⟨par_128s, ⟨by decide, by decide, by decide, .inr rfl⟩, by decide, by unfold ForsSign.AsN; decide,
    thashSha2_verified 4 (.inr rfl),
    by show sdepth (Thash4Sha2.thash 4) ≤ t4Stack; rw [thashSha2_sdepth 4 (.inr rfl)]; decide,
    thashSha2_verified 1 (.inl rfl),
    by show sdepth (Thash4Sha2.thash 1) ≤ t4Stack; rw [thashSha2_sdepth 1 (.inl rfl)]; decide,
    prepOk_sha2 set, prepCT_sha2 set⟩

/-- The hashes of SLH-DSA-SHA2-128s's `sign`, in two runs. -/
theorem hashes_ct {σ₁ σ₂ : State} (hK₁ : SG sha2_128s 608 σ₁) (hK₂ : SG sha2_128s 608 σ₂) (hE : PubE σ₁ σ₂)
    (h4 : (σ₁.gpr .a4).toNat < 256) :
    RelCT isa (fun a b => (Ctx sha2_128s 608 σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx sha2_128s 608 σ₂ b ∧ HRegs σ₂ b))
      (Sha2.hashR sha2_128s) (fun _ _ => True) ∧
    RelCT isa (fun a b => (Ctx sha2_128s 608 σ₁ a ∧ HRegs σ₁ a ∧ bytesAt a.mem (σ₁.gpr .a6) sha2_128s.n =
      Rv sha2_128s σ₁) ∧ (Ctx sha2_128s 608 σ₂ b ∧ HRegs σ₂ b ∧ bytesAt b.mem (σ₂.gpr .a6) sha2_128s.n =
      Rv sha2_128s σ₂)) (Sha2.hashD sha2_128s .s8) (fun _ _ => True) := by
  have hz : Sz sha2_128s := ⟨by decide, by decide, by decide, .inr rfl⟩
  have hsig : 32 ≤ sha2_128s.sigLen := by decide
  have hRe := env_R hz hK₁ hK₂ hE
  have hsR : ∀ {k}, k ≤ 32 → Region.Sub ⟨σ₁.gpr .a6, k⟩ ⟨σ₁.gpr .a6, sha2_128s.sigLen⟩ := fun h =>
    Region.sub_prefix (Nat.le_trans h hsig)
  have e0 : σ₂.gpr .a0 = σ₁.gpr .a0 := hE.e
  have e1 : σ₂.gpr .a1 = σ₁.gpr .a1 := hE.e
  have e2 : σ₂.gpr .a2 = σ₁.gpr .a2 := hE.e
  have e3 : σ₂.gpr .a3 = σ₁.gpr .a3 := hE.e
  have e4 : σ₂.gpr .a4 = σ₁.gpr .a4 := hE.e
  have e5 : σ₂.gpr .a5 = σ₁.gpr .a5 := hE.e
  have e6 : σ₂.gpr .a6 = σ₁.gpr .a6 := hE.e
  have m2 : ∀ {a : Addr} {l : Nat}, (⟨a, l⟩ : Region) ∈ σ₁.rd → (⟨a, l⟩ : Region) ∈ σ₂.rd ++ σ₂.wr := fun h => by
    rw [hK₂.rd, e0, e1, e2, e3, e4, e5]; rw [hK₁.rd] at h; exact List.mem_append_left _ h
  have pC := env_piece hz hK₁ hK₂ hE (a := σ₁.gpr .a3) (l := (σ₁.gpr .a4).toNat)
    (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h4)) (by decide))
    (by rw [hK₁.rd]; simp) (m2 (by rw [hK₁.rd]; simp)) hK₁.ctx_scr hK₁.stk_ctx
  have pM := env_piece hz hK₁ hK₂ hE (a := σ₁.gpr .a1) (l := (σ₁.gpr .a2).toNat) (BitVec.isLt _)
    (by rw [hK₁.rd]; simp) (m2 (by rw [hK₁.rd]; simp)) hK₁.msg_scr hK₁.stk_msg
  have hl := msg_len hK₁ h4
  have cov : ∀ {k}, k ≤ 32 → ∀ {σ' : State}, SG sha2_128s 608 σ' → σ'.gpr .a6 = σ₁.gpr .a6 →
      Covers [⟨σ₁.gpr .a6, k⟩] σ'.wr := fun hk σ' hK h6 => by
    rw [hK.wr, h6]
    exact Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., 0, by simp, by simp only [Nat.zero_add]; omega⟩
  refine ⟨RelCT.mono ((signEnv hz hK₁ hK₂ hE).hashR_ct (p := sha2_128s) rfl (hRe _ (by decide))
      (hRe _ (by decide)) (hRe _ (by decide)) (hRe _ (by decide)) (hRe _ (by decide)) (hRe _ (by decide))
      (env_piece hz hK₁ hK₂ hE (show 16 < 2 ^ 64 by decide)
        (by rw [hK₁.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl])
        (m2 (by rw [hK₁.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl])) hK₁.rnd_scr hK₁.stk_rnd)
      pC pM (by simp only [env_val, hsrc]; omega)
      (fun t h => by
        rcases h with ⟨c, _⟩ | ⟨c, _⟩
        · rw [c.wr]; exact cov (by decide) hK₁ rfl
        · rw [c.wr]; exact cov (by decide) hK₂ e6)
      (hK₁.sig_scr.sub_left (hsR (by decide))) ((hK₁.stk_sig.sub_right (hsR (by decide))).sub_left (stk144 hK₁)))
    (fun a b ⟨ha, hb⟩ => ⟨.inl ha, .inr hb⟩) fun _ _ h => h, ?_⟩
  refine RelCT.mono ((signEnv hz hK₁ hK₂ hE).hashD_ct (p := sha2_128s) rfl (hRe _ (by decide)) (hRe _ (by decide))
      (hRe _ (by decide)) (hRe _ (by decide)) (r := .s8) (hRe _ (by decide)) (.inr rfl)
      (env_piece' hz hK₁ hK₂ hE (show 16 < 2 ^ 64 by decide) (sigR_cov hK₁ (by decide))
        (by show Covers [⟨σ₁.gpr .a6, 16⟩] _; rw [← e6]; exact sigR_cov hK₂ (by decide))
        (hK₁.sig_scr.sub_left (hsR (by decide))) (hK₁.stk_sig.sub_right (hsR (by decide))))
      (hK₁.sig_scr.sub_left (hsR (by decide))) pC pM (by simp only [env_val, hsrc]; omega))
    (fun a b ⟨⟨ca, ra, _⟩, ⟨cb, rb, _⟩⟩ => ⟨.inl ⟨ca, ra⟩, .inr ⟨cb, rb⟩⟩) fun _ _ h => h

/-- `vg_slhdsa_sha2_128s_sign` meets `signContract` with 608 bytes of stack
in constant time. -/
theorem signSha2_verified (set : String) :
    Verified RISCV64.target (Sha2.sign sha2_128s (Fn.sha2Fns sha2_128s set))
      (signContract sha2_128s RISCV64.abi 608) :=
  signWith_verified (sg_implies608 (sg_sat608 ⟨by decide, by decide, by decide, .inr rfl⟩ (by decide)))
    (fun _ _ hK h4 hs => bodyWith_ok (sgOk_sha2 set) (by decide) hK hs
      (fun _ c r => hashR2_ok rfl hK h4 c r) (fun _ c r R => hashD2_ok rfl hK h4 c r R))
    fun _ _ hK₁ hK₂ hE h4 => bodyWith_ct (.inr (.inr (.inr rfl))) (sgOk_sha2 set) (by decide) hK₁ hK₂ hE h4
      (fun _ _ hK h4 c r => hashR2_ok rfl hK h4 c r) (fun _ _ hK h4 c r R => hashD2_ok rfl hK h4 c r R)
      (hashes_ct hK₁ hK₂ hE h4).1 (hashes_ct hK₁ hK₂ hE h4).2

open VG.RISCV64.Scrub in
/-- What `framedScrubbedAll` needs of the code of signing with the functions `F`, of `sign`, which calls it, and
of `sign_deterministic` (`SignDet.lean`), which does too. -/
structure Sha2Sides (p : Params) (F : Shake.Fns) : Prop where
  core : scrubSide (Sha2.sign p F) 608 32 [] = true
  sign : scrubSide (Impl.CallRa.RISCV64.callRa F.signName (Sha2.sign p F)) 624 32 [] = true
  signDet : scrubSide (Impl.SlhDsa.RISCV64.Fn.signDetBody p F.signName (Sha2.sign p F)) 624 32 [] = true

/-- `Sha2Sides` in one kernel evaluation (`lit_decide_all`), which walks the code that they share once. -/
theorem sha2Sides : Sha2Sides sha2_128s (Fn.sha2Fns sha2_128s "128s") := by lit_decide_all

open VG.RISCV64.Scrub in
theorem signSha2_128s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.signSha2 sha2_128s (Fn.sha2Fns sha2_128s "128s"))
      (signSha2_128sApi.contract RISCV64.abi (624 + 16)) 32 :=
  framedScrubbedAll (api := signSha2_128sApi)
    { code := Impl.CallRa.RISCV64.callRa (Fn.sha2Fns sha2_128s "128s").signName (Sha2.sign sha2_128s (Fn.sha2Fns sha2_128s "128s"))
      contract := signSha2_128sApi.contract RISCV64.abi 624
      verified := signCall_verified (signSha2_verified _)
        (sdepth_le sha2Sides.core)
        (by frame_sat) _ }
    (signOut _ 624) sha2Sides.sign
    (hsat := by frame_sat)

end VG.Proof.SlhDsa.RISCV64.Sign
