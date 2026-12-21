module

-- separate module: sign's hashes of the message, built beside verify's body proofs, which it does not import

public import VerifiedGarbage.Proof.SlhDsa.AArch64.SignCT
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Sha2HashCT
public import VerifiedGarbage.Proof.Pbkdf2.Md.AArch64.Hashes.Sha256
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA-SHA2-128s on AArch64: `sign`

The hashes of the message (`Proof/SlhDsa/AArch64/Sha2Hash.lean`) in the
context of `sign`'s body (`signEnv`, from both runs' entry states): `R`
(`hashR2_ok`), then the digest (`hashD2_ok`), as `bodyWith_ok` and
`bodyWith_ct` take them; then `sign2_verified`, against `signContract`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Sign

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Impl.SlhDsa.AArch64.Sha2 (oKp oHs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.AArch64.KeyGen (Set7)
open VG.Proof.SlhDsa.AArch64.Sha2Hash (HEnv hashW)
open VG.Proof.Pbkdf2.Md.AArch64.Calls (StreamOK VecKept)

/-- SHA-256's streaming functions over the compression function `C`. -/
abbrev hsOf (C : Proof.Sha256.AArch64.Compress) : Impl.Pbkdf2.Md.AArch64.Stream :=
  (Proof.Pbkdf2.Md.AArch64.Sha256.hash C).stream

theorem hs_S (C : Proof.Sha256.AArch64.Compress) : (hsOf C).S = 96 := rfl
theorem hs_F (C : Proof.Sha256.AArch64.Compress) : (hsOf C).F = 32 := rfl
theorem hs_D (C : Proof.Sha256.AArch64.Compress) : (hsOf C).D = 32 := rfl
theorem hs_Wb (C : Proof.Sha256.AArch64.Compress) : (Proof.Pbkdf2.Md.AArch64.Sha256.streamOK C).Wb ≤ 160 :=
  Nat.le_refl _
theorem hs_hash (C : Proof.Sha256.AArch64.Compress) (x : List Byte) :
    (Proof.Pbkdf2.Md.AArch64.Sha256.streamOK C).SH.H.hash x = Spec.Sha256.hash x := rfl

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
  | .x20 => .x1 | .x21 => .x2 | .x22 => .x3 | .x23 => .x4 | .x24 => .x5 | _ => .x6

section
variable {p : Params} {σ₁ σ₂ : State}

theorem PubE.e {r : Reg} (hE : PubE σ₁ σ₂) (hr : r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7] := by decide) :
    σ₂.gpr r = σ₁.gpr r := (hE.regs r hr).symm

theorem free_eq (hE : PubE σ₁ σ₂) : Free p σ₂ = Free p σ₁ := by
  funext r; simp only [Free, SCR, SIG, PROT, hE.e (r := .x6), hE.e (r := .x7), hE.sp]

theorem hregs_call {σ t t' : State} (hr : HRegs σ t) (hcs : ∀ r ∈ preserved, r ≠ .x30 → t'.gpr r = t.gpr r) :
    HRegs σ t' :=
  ⟨by rw [hcs .x20 (by decide) (by decide), hr.x20], by rw [hcs .x21 (by decide) (by decide), hr.x21],
    by rw [hcs .x22 (by decide) (by decide), hr.x22], by rw [hcs .x23 (by decide) (by decide), hr.x23],
    by rw [hcs .x24 (by decide) (by decide), hr.x24], by rw [hcs .x25 (by decide) (by decide), hr.x25]⟩

theorem ctx_call (hn : p.n ≤ 32) {σ t t' : State} (hK : SG p σ) (hc : Ctx p σ t) {rs : List Region}
    (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr) (hsp : t'.sp = t.sp)
    (hcs : ∀ r ∈ preserved, r ≠ .x30 → t'.gpr r = t.gpr r) (hv : VecKept t t') (hf : Frame rs t.mem t'.mem)
    (hfr : ∀ r ∈ rs, Free p σ r) : Ctx p σ t' :=
  hc.of_frame hn hK hrd hwr hsp (hcs .x19 (by decide) (by decide))
    (fun r hr => hcs r (by revert r; decide) (by revert r; decide)) hv hf hfr

theorem hregs_val {σ t : State} (hr : HRegs σ t) : ∀ r ∈ [Reg.x20, .x21, .x22, .x23, .x24, .x25],
    t.gpr r = σ.gpr (hsrc r) := by
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hr.x20, hr.x21, hr.x22, hr.x23, hr.x24, hr.x25]

theorem hsrc_mem : ∀ r ∈ [Reg.x20, .x21, .x22, .x23, .x24, .x25], hsrc r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7] := by
  decide

/-- The context of the hashes of the message in two runs of `sign`, from the
entry states `σ₁` and `σ₂` (or one, `σ₁ = σ₂`). -/
def signEnv (hz : Sz p) (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂) : HEnv where
  S := σ₁.gpr .x7
  SP := σ₁.sp
  C t := (Ctx p σ₁ t ∧ HRegs σ₁ t) ∨ (Ctx p σ₂ t ∧ HRegs σ₂ t)
  Free := Free p σ₁
  R := [.x20, .x21, .x22, .x23, .x24, .x25]
  val r := σ₁.gpr (hsrc r)
  sp := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.sp
    · rw [c.sp, hE.sp]
  x19 := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · exact c.x19
    · rw [c.x19, hE.e]
  cst := fun h r hr => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact hregs_val h r hr
    · rw [hregs_val h r hr, hE.e (hsrc_mem r hr)]
  call := fun h hrd hwr hsp hcs hv hf hfr => by
    rcases h with ⟨c, r⟩ | ⟨c, r⟩
    · exact .inl ⟨ctx_call hz.n32 hK₁ c hrd hwr hsp hcs hv hf hfr, hregs_call r hcs⟩
    · exact .inr ⟨ctx_call hz.n32 hK₂ c hrd hwr hsp hcs hv hf (by rw [free_eq hE]; exact hfr), hregs_call r hcs⟩
  wk := fun h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.wr, hK₁.wr]; simp [scratchLen]
    · rw [c.wr, hK₂.wr, hE.e (r := .x7)]; simp [scratchLen]
  workFree := fun h₁ h₂ => .inl ⟨Offset.sub_base _ (by rw [Sha2Hash.HEnv.oHs_eq] at h₂; simp only [scratchLen]; omega),
    Offset.disjoint _ (.inr (by rw [Sha2Hash.HEnv.oKp_eq] at h₁; simp only [Layout.oTop]; omega))
      (by rw [Sha2Hash.HEnv.oHs_eq] at h₂; omega) (by simp only [Layout.oTop]; omega)⟩
  stkFree := .inr (.inr (below_sub (by decide) (by decide)))
  stkScr := hK₁.stk_scr.sub_left (below_sub (by decide) (by decide))
  sp16 := by have := hK₁.sp; omega
  nS := hK₁.f_scr

variable (hz : Sz p) (hK₁ : SG p σ₁) (hK₂ : SG p σ₂) (hE : PubE σ₁ σ₂)

theorem env_val (r : Reg) : (signEnv hz hK₁ hK₂ hE).val r = σ₁.gpr (hsrc r) := rfl
theorem env_S : (signEnv hz hK₁ hK₂ hE).S = σ₁.gpr .x7 := rfl
theorem env_SP : (signEnv hz hK₁ hK₂ hE).SP = σ₁.sp := rfl

theorem env_R : ∀ r ∈ [Reg.x20, .x21, .x22, .x23, .x24, .x25], r ∈ (signEnv hz hK₁ hK₂ hE).R := fun _ h => h

/-- A piece the hashes read: in both entry states' regions, apart from
`scratch` and the stack. -/
theorem env_piece' {a : Addr} {l : Nat} (hl : l < 2 ^ 64) (h₁ : Covers [⟨a, l⟩] (σ₁.rd ++ σ₁.wr))
    (h₂ : Covers [⟨a, l⟩] (σ₂.rd ++ σ₂.wr)) (hd : Region.Disjoint ⟨a, l⟩ ⟨σ₁.gpr .x7, scratchLen⟩)
    (hs : (below σ₁.sp 64).Disjoint ⟨a, l⟩) : (signEnv hz hK₁ hK₂ hE).Piece a l :=
  ⟨fun t h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.rd, c.wr]; exact h₁
    · rw [c.rd, c.wr]; exact h₂,
    hd.sub_right (Offset.sub_base _ (by rw [Sha2Hash.HEnv.oHs_eq]; simp only [scratchLen]; omega)),
    hs.sub_left (below_sub (by decide) (by decide)), hl⟩

theorem env_piece {a : Addr} {l : Nat} (hl : l < 2 ^ 64) (h₁ : (⟨a, l⟩ : Region) ∈ σ₁.rd ++ σ₁.wr)
    (h₂ : (⟨a, l⟩ : Region) ∈ σ₂.rd ++ σ₂.wr) (hd : Region.Disjoint ⟨a, l⟩ ⟨σ₁.gpr .x7, scratchLen⟩)
    (hs : (below σ₁.sp 64).Disjoint ⟨a, l⟩) : (signEnv hz hK₁ hK₂ hE).Piece a l :=
  ⟨fun t h => by
    rcases h with ⟨c, _⟩ | ⟨c, _⟩
    · rw [c.rd, c.wr]; exact Covers.of_mem fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact h₁
    · rw [c.rd, c.wr]; exact Covers.of_mem fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact h₂,
    hd.sub_right (Offset.sub_base _ (by rw [Sha2Hash.HEnv.oHs_eq]; simp only [scratchLen]; omega)),
    hs.sub_left (below_sub (by decide) (by decide)), hl⟩

/-- `M′`'s length, with the 82 bytes the hashes put before it. -/
theorem msg_len (hK : SG p σ₁) (h4 : (σ₁.gpr .x4).toNat < 256) :
    82 + (σ₁.gpr .x4).toNat + (σ₁.gpr .x2).toNat < 2 ^ 64 := by
  by_cases h0 : (σ₁.gpr .x2).toNat = 0
  · omega
  · have := len_add_le hK.msg_scr hK.f_msg hK.f_scr (by simp only [scratchLen]; omega) (by omega)
    simp only [scratchLen] at this; omega

end

section
variable {p : Params} {σ t : State}

theorem pubE_refl (σ : State) : PubE σ σ := ⟨fun _ _ => rfl, rfl⟩

/-- `R`, HMAC-SHA-256 of `M′`, to the signature's first `n` bytes. -/
theorem hashR2_ok (hp : p = sha2_128s) (C : Proof.Sha256.AArch64.Compress) {f : Impl.SlhDsa.AArch64.Sha2.Fns}
    (hf : f.hs = hsOf C) (hK : SG p σ) (h4 : (σ.gpr .x4).toNat < 256) (hc : Ctx p σ t) (hr : HRegs σ t) :
    WP isa (Impl.SlhDsa.AArch64.Sha2.hashR p f) t fun t' =>
      Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .x6) p.n = Rv p σ := by
  subst hp
  have hz : Sz sha2_128s := (Set7.sz (.inr rfl))
  have hsig : 32 ≤ sha2_128s.sigLen := by decide
  have hK' : bytesAt t.mem (at' (σ.gpr .x7) Layout.oSkPrf) 16 = chunk (skB sha2_128s σ) sha2_128s.n 1 := by
    rw [show Layout.oSkPrf = Layout.oKeys + 32 * 1 from rfl]
    exact (hc.keys 1 (by decide)).trans (key_chunk _ σ (by decide))
  have hR := env_R hz hK hK (pubE_refl σ)
  have hsR : Region.Sub ⟨σ.gpr .x6, 32⟩ (SIG sha2_128s σ) := Region.sub_prefix hsig
  refine (signEnv hz hK hK (pubE_refl σ)).hashR_ok (Proof.Pbkdf2.Md.AArch64.Sha256.streamOK C) (hs_S C) (hs_Wb C)
    (p := sha2_128s) rfl hf (hs_F C) (hs_D C) (hs_hash C) (hR _ (by decide)) (hR _ (by decide)) (hR _ (by decide))
    (hR _ (by decide)) (hR _ (by decide)) (hR _ (by decide))
    (env_piece hz hK hK _ (show 16 < 2 ^ 64 by decide) (by rw [hK.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl]) (by rw [hK.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl]) hK.rnd_scr
      hK.stk_rnd) hK.rnd_scr
    (env_piece hz hK hK _ (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h4)) (by decide))
      (by rw [hK.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl]) (by rw [hK.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl]) hK.ctx_scr hK.stk_ctx) hK.ctx_scr
    (env_piece hz hK hK _ (BitVec.isLt _) (by rw [hK.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl]) (by rw [hK.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl]) hK.msg_scr hK.stk_msg)
    hK.msg_scr (msg_len hK h4)
    (fun t h => by
      rcases h with ⟨c, _⟩ | ⟨c, _⟩ <;>
      · rw [c.wr, hK.wr]
        exact Covers.of_sub fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact ⟨_, List.mem_cons_self .., 0, by simp [env_val, hsrc], hsig⟩)
    (hK.sig_scr.sub_left hsR) (hK.stk_sig.sub_right hsR |>.sub_left (below_sub (by decide) (by decide)))
    (.inr (.inl hsR)) (.inl ⟨hc, hr⟩) hK' fun t' c' hb _ => ?_
  have cr : Ctx sha2_128s σ t' ∧ HRegs σ t' := by rcases c' with h | h <;> exact h
  refine ⟨cr.1, cr.2, ?_⟩
  rw [← bytesAt_take _ _ (show sha2_128s.n ≤ 32 by decide)]
  change (bytesAt t'.mem (σ.gpr .x6) 32).take 16 = _
  rw [show σ.gpr .x6 = (signEnv hz hK hK (pubE_refl σ)).val .x25 from rfl, hb, Rv,
    prfMsg_sha2 rfl rfl, ← mprime_eq hK hc hr, hr.x20, hr.x21, hr.x22, hr.x23]
  simp only [env_val, hsrc, env_S]
  rw [rndB, show sha2_128s.n = 16 from rfl, hc.bytes_out (l := 16) (by decide) hK.rnd_scr hK.rnd_sig hK.stk_rnd.symm]
  simp only [List.append_assoc]

/-- `R`'s 16 bytes, at the start of `sig`, as the digest's hash reads them. -/
theorem sigR_cov {p : Params} {σ' : State} (hK : SG p σ') (hsig : 16 ≤ p.sigLen) :
    Covers [⟨σ'.gpr .x6, 16⟩] (σ'.rd ++ σ'.wr) := by
  rw [hK.wr]
  exact Covers.right (Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_cons_self .., 0, by simp, hsig⟩)

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`. -/
theorem hashD2_ok (hp : p = sha2_128s) (C : Proof.Sha256.AArch64.Compress) {f : Impl.SlhDsa.AArch64.Sha2.Fns}
    (hf : f.hs = hsOf C) (hK : SG p σ) (h4 : (σ.gpr .x4).toNat < 256) (hc : Ctx p σ t) (hr : HRegs σ t)
    (hR : bytesAt t.mem (σ.gpr .x6) p.n = Rv p σ) :
    WP isa (Impl.SlhDsa.AArch64.Sha2.hashD p f .x25) t fun t' =>
      Ctx p σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .x6) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (σ.gpr .x7) Layout.oDigest) p.m = Dv p σ := by
  subst hp
  have hz : Sz sha2_128s := (Set7.sz (.inr rfl))
  have hsig : 16 ≤ sha2_128s.sigLen := by decide
  have hRe := env_R hz hK hK (pubE_refl σ)
  have hsR : Region.Sub ⟨σ.gpr .x6, 16⟩ (SIG sha2_128s σ) := Region.sub_prefix hsig
  have l23 : (σ.gpr .x4).toNat < 256 := h4
  have hl := msg_len hK h4
  refine (signEnv hz hK hK (pubE_refl σ)).hashD_ok (Proof.Pbkdf2.Md.AArch64.Sha256.streamOK C) (hs_S C) (hs_Wb C)
    (p := sha2_128s) rfl hf (hs_F C) (hs_D C) (hs_hash C) (hRe _ (by decide)) (hRe _ (by decide))
    (hRe _ (by decide)) (hRe _ (by decide)) (r := .x25) (hRe _ (by decide)) (by decide)
    (env_piece' hz hK hK _ (show 16 < 2 ^ 64 by decide) (sigR_cov hK hsig) (sigR_cov hK hsig)
      (hK.sig_scr.sub_left hsR) (hK.stk_sig.sub_right hsR)) (hK.sig_scr.sub_left hsR)
    (env_piece hz hK hK _ (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h4)) (by decide))
      (by rw [hK.rd]; simp [env_val, hsrc]) (by rw [hK.rd]; simp [env_val, hsrc]) hK.ctx_scr hK.stk_ctx)
    (env_piece hz hK hK _ (BitVec.isLt _) (by rw [hK.rd]; simp [env_val, hsrc]) (by rw [hK.rd]; simp [env_val, hsrc])
      hK.msg_scr hK.stk_msg) (by simp only [env_val, hsrc]; omega)
    (.inl ⟨Offset.sub_base _ (by simp only [scratchLen, Layout.oDigest]; omega),
      Offset.disjoint _ (.inr (by simp only [Layout.oTop, Layout.oDigest]; omega)) (by simp only [Layout.oDigest]; omega)
        (by simp only [Layout.oTop]; omega)⟩)
    (.inl ⟨hc, hr⟩) fun t' c' hd hf' => ?_
  have cr : Ctx sha2_128s σ t' ∧ HRegs σ t' := by rcases c' with h | h <;> exact h
  refine ⟨cr.1, cr.2, ?_, ?_⟩
  · rw [bytesAt_frame hf' (fun q hq => ?_) (by decide), hR]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (hK.sig_scr.sub_left hsR).sub_right (Offset.sub_base _ (by rw [Sha2Hash.HEnv.oKp_eq]; simp only [scratchLen]; omega))
    · exact (hK.sig_scr.sub_left hsR).sub_right (Offset.sub_base _ (by simp only [scratchLen, Layout.oDigest]; omega))
    · exact (hK.stk_sig.sub_right hsR |>.sub_left (below_sub (by decide) (by decide))).symm
  · rw [← bytesAt_take _ _ (show sha2_128s.m ≤ 32 by decide)]
    change (bytesAt t'.mem (at' (signEnv hz hK hK (pubE_refl σ)).S Layout.oDigest) 32).take sha2_128s.m = _
    rw [hd, Dv, hMsg_sha2 rfl rfl (by decide), ← mprime_eq hK hc hr, hr.x20, hr.x21, hr.x22, hr.x23]
    simp only [env_val, hsrc, env_S]
    have hR' : bytesAt t.mem (σ.gpr .x6) 16 = Rv sha2_128s σ := hR
    have k2 : bytesAt t.mem (at' (σ.gpr .x7) Layout.oPkSeed) 16 = chunk (skB sha2_128s σ) sha2_128s.n 2 :=
      (hc.keys 2 (by decide)).trans (key_chunk _ σ (by decide))
    have k3 : bytesAt t.mem (at' (σ.gpr .x7) Layout.oPkRoot) 16 = chunk (skB sha2_128s σ) sha2_128s.n 3 :=
      (hc.keys 3 (by decide)).trans (key_chunk _ σ (by decide))
    rw [hR', k2, k3]
    simp only [List.append_assoc]

end

/-! ## `sign` -/

theorem par_128s : VG.Proof.SlhDsa.X86_64.VerifyTop.VPar sha2_128s :=
  ⟨by decide, .inr rfl, rfl, by unfold VG.Proof.SlhDsa.X86_64.ForsCT.P6; decide, ⟨by decide, .inr rfl, by decide,
    by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem lp_128s : LP sha2_128s :=
  ⟨⟨by decide, by decide, by decide, .inr rfl⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

section
variable (C : Proof.Sha256.AArch64.Compress) {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hf : f.hs = hsOf C)

include hf in
/-- The hashes of SLH-DSA-SHA2-128s's `sign`, in two runs. -/
theorem hashes_ct {σ₁ σ₂ : State} (hK₁ : SG sha2_128s σ₁) (hK₂ : SG sha2_128s σ₂) (hE : PubE σ₁ σ₂)
    (h4 : (σ₁.gpr .x4).toNat < 256) :
    RelCT isa (fun a b => (Ctx sha2_128s σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx sha2_128s σ₂ b ∧ HRegs σ₂ b))
      (Impl.SlhDsa.AArch64.Sha2.hashR sha2_128s f) (fun _ _ => True) ∧
    RelCT isa (fun a b => (Ctx sha2_128s σ₁ a ∧ HRegs σ₁ a ∧ bytesAt a.mem (σ₁.gpr .x6) sha2_128s.n = Rv sha2_128s σ₁) ∧
      (Ctx sha2_128s σ₂ b ∧ HRegs σ₂ b ∧ bytesAt b.mem (σ₂.gpr .x6) sha2_128s.n = Rv sha2_128s σ₂))
      (Impl.SlhDsa.AArch64.Sha2.hashD sha2_128s f .x25) (fun _ _ => True) := by
  have hz : Sz sha2_128s := (Set7.sz (.inr rfl))
  have hsig : 32 ≤ sha2_128s.sigLen := by decide
  have hRe := env_R hz hK₁ hK₂ hE
  have hsR : ∀ {k}, k ≤ 32 → Region.Sub ⟨σ₁.gpr .x6, k⟩ (SIG sha2_128s σ₁) := fun h =>
    Region.sub_prefix (Nat.le_trans h hsig)
  have e0 : σ₂.gpr .x0 = σ₁.gpr .x0 := hE.e
  have e1 : σ₂.gpr .x1 = σ₁.gpr .x1 := hE.e
  have e2 : σ₂.gpr .x2 = σ₁.gpr .x2 := hE.e
  have e3 : σ₂.gpr .x3 = σ₁.gpr .x3 := hE.e
  have e4 : σ₂.gpr .x4 = σ₁.gpr .x4 := hE.e
  have e5 : σ₂.gpr .x5 = σ₁.gpr .x5 := hE.e
  have e6 : σ₂.gpr .x6 = σ₁.gpr .x6 := hE.e
  have m2 : ∀ {a : Addr} {l : Nat}, (⟨a, l⟩ : Region) ∈ σ₁.rd → (⟨a, l⟩ : Region) ∈ σ₂.rd ++ σ₂.wr := fun h => by
    rw [hK₂.rd, e0, e1, e2, e3, e4, e5]; rw [hK₁.rd] at h; exact List.mem_append_left _ h
  have pC := env_piece hz hK₁ hK₂ hE (a := σ₁.gpr .x3) (l := (σ₁.gpr .x4).toNat)
    (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h4)) (by decide))
    (by rw [hK₁.rd]; simp) (m2 (by rw [hK₁.rd]; simp)) hK₁.ctx_scr hK₁.stk_ctx
  have pM := env_piece hz hK₁ hK₂ hE (a := σ₁.gpr .x1) (l := (σ₁.gpr .x2).toNat) (BitVec.isLt _)
    (by rw [hK₁.rd]; simp) (m2 (by rw [hK₁.rd]; simp)) hK₁.msg_scr hK₁.stk_msg
  have hl := msg_len hK₁ h4
  have cov : ∀ {k}, k ≤ 32 → ∀ {σ' : State}, SG sha2_128s σ' → σ'.gpr .x6 = σ₁.gpr .x6 →
      Covers [⟨σ₁.gpr .x6, k⟩] σ'.wr := fun hk σ' hK h6 => by
    rw [hK.wr, h6]
    exact Covers.of_sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., 0, by simp, by simp only [Nat.zero_add]; omega⟩
  have up : ∀ {a b : State} {A B : Prop}, (Ctx sha2_128s σ₁ a ∧ HRegs σ₁ a) ∧ A → (Ctx sha2_128s σ₂ b ∧ HRegs σ₂ b) ∧ B →
      (signEnv hz hK₁ hK₂ hE).C a ∧ (signEnv hz hK₁ hK₂ hE).C b := fun ha hb => ⟨.inl ha.1, .inr hb.1⟩
  refine ⟨RelCT.mono ((signEnv hz hK₁ hK₂ hE).hashR_ct (Proof.Pbkdf2.Md.AArch64.Sha256.streamOK C) (hs_S C)
      (hs_Wb C) hf (hs_F C) (hs_D C) (hs_hash C) (hRe _ (by decide)) (hRe _ (by decide)) (hRe _ (by decide))
      (hRe _ (by decide)) (hRe _ (by decide)) (hRe _ (by decide))
      (env_piece hz hK₁ hK₂ hE (show 16 < 2 ^ 64 by decide) (by rw [hK₁.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl])
        (m2 (by rw [hK₁.rd]; simp [env_val, hsrc, show sha2_128s.n = 16 from rfl])) hK₁.rnd_scr hK₁.stk_rnd)
      pC pM (by simp only [env_val, hsrc]; omega)
      (fun t h => by
        rcases h with ⟨c, _⟩ | ⟨c, _⟩
        · rw [c.wr]; exact cov (by decide) hK₁ rfl
        · rw [c.wr]; exact cov (by decide) hK₂ e6)
      (hK₁.sig_scr.sub_left (hsR (by decide))) (hK₁.stk_sig.sub_right (hsR (by decide)) |>.sub_left
        (below_sub (by decide) (by decide))))
    (fun a b ⟨ha, hb⟩ => ⟨.inl ha, .inr hb⟩) fun _ _ h => h, ?_⟩
  refine RelCT.mono ((signEnv hz hK₁ hK₂ hE).hashD_ct (Proof.Pbkdf2.Md.AArch64.Sha256.streamOK C) (hs_S C)
      (hs_Wb C) hf (hs_F C) (hs_D C) (hs_hash C) (hRe _ (by decide)) (hRe _ (by decide)) (hRe _ (by decide))
      (hRe _ (by decide)) (r := .x25) (hRe _ (by decide)) (.inr rfl)
      (env_piece' hz hK₁ hK₂ hE (show 16 < 2 ^ 64 by decide) (sigR_cov hK₁ (by decide))
        (by show Covers [⟨σ₁.gpr .x6, 16⟩] _; rw [← e6]; exact sigR_cov hK₂ (by decide))
        (hK₁.sig_scr.sub_left (hsR (by decide))) (hK₁.stk_sig.sub_right (hsR (by decide))))
      (hK₁.sig_scr.sub_left (hsR (by decide))) pC pM (by simp only [env_val, hsrc]; omega))
    (fun a b ⟨⟨ca, ra, _⟩, ⟨cb, rb, _⟩⟩ => ⟨.inl ⟨ca, ra⟩, .inr ⟨cb, rb⟩⟩) fun _ _ h => h

include hf in
/-- `vg_slhdsa_sha2_128s_sign`, over any `forsSign` and `xmssTree` verified
against their contracts and SHA-256's streaming functions over `C`, meets
`signContract` in constant time. -/
theorem sign2_verified
    (hpc : f.prep = Impl.SlhDsa.AArch64.Thash4Sha2.prep Impl.SlhDsa.AArch64.Layout.oPkSeed C.name C.code)
    (hx : Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.xmssCode sha2_128s f.toFns) (xmssContract sha2_128s))
    (hxn : (Impl.SlhDsa.AArch64.Shake.xmssCode sha2_128s f.toFns).aarch64Depth ≤ 3)
    (hF : Verified AArch64.target (Impl.SlhDsa.AArch64.Shake.forsCode sha2_128s f.toFns) (forsContract sha2_128s))
    (hfn : (Impl.SlhDsa.AArch64.Shake.forsCode sha2_128s f.toFns).aarch64Depth ≤ 3) :
    Verified AArch64.target (Impl.SlhDsa.AArch64.Sha2.sign sha2_128s f)
      (Spec.SlhDsa.signContract sha2_128s AArch64.abi 64) :=
  signWith_verified lp_128s (by decide)
    (fun _ _ hK h4 hs => bodyWith_ok par_128s lp_128s hx hxn hF hfn (hpc ▸ Sha2Mid.prep_ok C rfl rfl) hK h4 hs
      (fun _ c r => hashR2_ok rfl C hf hK h4 c r) (fun _ c r R => hashD2_ok rfl C hf hK h4 c r R))
    fun _ _ hK₁ hK₂ hE h4₁ h4₂ => bodyWith_ct (.inr rfl) par_128s lp_128s hx hxn hF hfn
      (hpc ▸ Sha2Mid.prep_ok C rfl rfl) (hpc ▸ Sha2Hash.prep_ct C) hK₁ hK₂ hE h4₁ h4₂
      (fun _ _ hK h4 c r => hashR2_ok rfl C hf hK h4 c r) (fun _ _ hK h4 c r R => hashD2_ok rfl C hf hK h4 c r R)
      (hashes_ct C hf hK₁ hK₂ hE h4₁).1 (hashes_ct C hf hK₁ hK₂ hE h4₁).2

end

end VG.Proof.SlhDsa.AArch64.Sign
