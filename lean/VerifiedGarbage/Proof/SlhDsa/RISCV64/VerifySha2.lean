module

-- separate module: verify's hash of the message (SHA2), rebuilt apart from the cleanups' kernel evaluations

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopCTMain
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Sha2HashCT
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Impls
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fn
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA-SHA2-128s on RISC-V: `verify`

The digest's hash (`Proof/SlhDsa/RISCV64/Sha2Hash.lean`) in the context of
`verify`'s body (`verifyEnv`, from both runs' entry states), as
`bodyWith_ok` and `bodyWith_ct` take it (`hashDv_ok`, `hashDv_ct`); then
`verify`'s correctness and constant time, with `thash`'s 608 bytes of stack
(`verify2_correct`, `verify2_ct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.VerifyTop

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.RISCV64.Sha2Hash (HEnv)

theorem hMsg_sha2' {p : Params} (hf : p.family = .sha2) (hc : p.category = 1) (hm : 0 < p.m ∧ p.m ≤ 32)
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

theorem par_128s : VPar sha2_128s :=
  ⟨by decide, .inr rfl, rfl, by unfold X86_64.ForsCT.P6; decide,
    ⟨by decide, .inr rfl, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

section
variable {p : Params} {σ₁ σ₂ : State}

theorem free_sp {σ σ' : State} {W : Nat} {S : Addr} (h : σ.sp = σ'.sp) : Free σ W S = Free σ' W S := by
  funext r; simp only [Free, h]

theorem vregs_val {σ t : State} {W : Nat} {S : Addr} (hc : Ctx p W σ S t) :
    ∀ r ∈ [Reg.s3, .s4, .s5, .s6, .s7], t.gpr r = σ.gpr (hsrc r) := by
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  exacts [hc.s3, hc.s4, hc.s5, hc.s6, hc.s7]

/-- The context of the digest's hash in two runs of `verify`, from the entry
states `σ₁` and `σ₂` (or one, `σ₁ = σ₂`), with 608 bytes of stack. -/
def verifyEnv (hn : p.n ≤ 32) (hK₁ : VG p 608 σ₁) (hK₂ : VG p 608 σ₂) (hS : Same p σ₁ σ₂) : HEnv where
  S := σ₁.gpr .a7
  SP := σ₁.sp
  C t := Ctx p 608 σ₁ (σ₁.gpr .a7) t ∨ Ctx p 608 σ₂ (σ₁.gpr .a7) t
  Free := Free σ₁ 608 (σ₁.gpr .a7)
  R := [.s3, .s4, .s5, .s6, .s7]
  val r := σ₁.gpr (hsrc r)
  sp := fun h => by
    rcases h with c | c
    · exact c.sp
    · rw [c.sp, hS.sp]
  s2 := fun h => by rcases h with c | c <;> exact c.s2
  cst := fun h r hr => by
    rcases h with c | c
    · exact vregs_val c r hr
    · rw [vregs_val c r hr]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [hS.a1.symm, hS.a2.symm, hS.a3.symm, hS.a4.symm, hS.a5.symm]
  call := fun h hrd hwr hsp hcs hf hfr => by
    rcases h with c | c
    · exact .inl (c.of_frame hn hrd hwr hsp hcs hf hfr)
    · exact .inr (c.of_frame hn hrd hwr hsp hcs hf (by rw [free_sp hS.sp.symm]; exact hfr))
  wk := fun h => by
    rcases h with c | c
    · rw [c.wr, hK₁.wr]; simp
    · rw [c.wr, hK₂.wr, ← hS.a7]; simp
  workFree := fun h₁ h₂ => ⟨Offset.disjoint _ (.inl (by
      rw [Sha2Hash.HEnv.oKp_eq] at h₁; simp only [Layout.oTop]; omega)) (by decide)
      (by rw [Sha2Hash.HEnv.oHs_eq] at h₂; omega),
    .inl (Offset.sub_base _ (by rw [Sha2Hash.HEnv.oHs_eq] at h₂; omega))⟩
  stkFree := ⟨((hK₁.stk_scr.sub_left (below_sub (by decide) (by decide))).sub_right
      (Offset.sub_base _ (by decide))).symm, .inr (below_sub (by decide) (by decide))⟩
  stkScr := hK₁.stk_scr.sub_left (below_sub (by decide) (by decide))
  sp144 := by have := hK₁.sp; omega
  spAl := hK₁.sp_al
  nS := hK₁.f_scr
  al := hK₁.al_scr

end

section
variable {p : Params} {σ₁ σ₂ : State} (hn : p.n ≤ 32) (hK₁ : VG p 608 σ₁) (hK₂ : VG p 608 σ₂) (hS : Same p σ₁ σ₂)

theorem venv_val (r : Reg) : (verifyEnv hn hK₁ hK₂ hS).val r = σ₁.gpr (hsrc r) := rfl
theorem venv_S : (verifyEnv hn hK₁ hK₂ hS).S = σ₁.gpr .a7 := rfl

theorem venv_R : ∀ r ∈ [Reg.s3, .s4, .s5, .s6, .s7], r ∈ (verifyEnv hn hK₁ hK₂ hS).R := fun _ h => h

theorem venv_piece {a : Addr} {l : Nat} (hl : l < 2 ^ 64) (h₁ : Covers [⟨a, l⟩] (σ₁.rd ++ σ₁.wr))
    (h₂ : Covers [⟨a, l⟩] (σ₂.rd ++ σ₂.wr)) (hd : Region.Disjoint ⟨a, l⟩ ⟨σ₁.gpr .a7, 65536⟩)
    (hs : (below σ₁.sp 608).Disjoint ⟨a, l⟩) : (verifyEnv hn hK₁ hK₂ hS).Piece a l :=
  ⟨fun t h => by
    rcases h with c | c
    · rw [c.rd, c.wr]; exact h₁
    · rw [c.rd, c.wr]; exact h₂,
    hd.sub_right (Offset.sub_base _ (by rw [Sha2Hash.HEnv.oHs_eq]; omega)),
    hs.sub_left (below_sub (by decide) (by decide)), hl⟩

end

section
variable {p : Params} {σ : State}

theorem vmsg_len (hK : VG p 608 σ) (h4 : (σ.gpr .a4).toNat < 256) :
    50 + (σ.gpr .a4).toNat + (σ.gpr .a2).toNat < 2 ^ 64 := by
  by_cases h0 : (σ.gpr .a2).toNat = 0
  · omega
  · have := len_add_le hK.msg_scr hK.f_msg hK.f_scr (by omega) (by omega)
    omega

theorem covR (hK : VG p 608 σ) (hsl : (σ.gpr .a6).toNat = p.sigLen) (h16 : 16 ≤ p.sigLen) :
    Covers [⟨σ.gpr .a5, 16⟩] (σ.rd ++ σ.wr) := by
  rw [hK.rd]
  exact Covers.left (Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨⟨σ.gpr .a5, (σ.gpr .a6).toNat⟩, by simp, 0, by simp, by simp only; omega⟩)

theorem rdIn (hK : VG p 608 σ) {a : Addr} {l : Nat} (h : (⟨a, l⟩ : Region) ∈ [⟨σ.gpr .a1, (σ.gpr .a2).toNat⟩,
    ⟨σ.gpr .a3, (σ.gpr .a4).toNat⟩]) : Covers [⟨a, l⟩] (σ.rd ++ σ.wr) := by
  rw [hK.rd]
  refine Covers.left (Covers.of_mem fun r hr => ?_)
  simp only [List.mem_singleton] at hr; subst hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h <;> simp [h]

theorem same_refl (p : Params) {σ : State} (hsl : (σ.gpr .a6).toNat = p.sigLen) : Same p σ σ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsl⟩

/-- The digest, `H_msg(R, PK.seed, PK.root, M′)`, to `oDigest`. -/
theorem hashDv_ok (hK : VG sha2_128s 608 σ) (h4 : (σ.gpr .a4).toNat < 256)
    (hsl : (σ.gpr .a6).toNat = sha2_128s.sigLen) {t : State} (hc : Ctx sha2_128s 608 σ (σ.gpr .a7) t) :
    WP isa (Sha2.hashD sha2_128s .s7) t (DB sha2_128s 608 σ (σ.gpr .a7)) := by
  have hn : sha2_128s.n ≤ 32 := by decide
  have hsig : 16 ≤ sha2_128s.sigLen := by decide
  have hRe := venv_R hn hK hK (same_refl _ hsl)
  have hsR : Region.Sub ⟨σ.gpr .a5, 16⟩ ⟨σ.gpr .a5, (σ.gpr .a6).toNat⟩ := Region.sub_prefix (by omega)
  have hl := vmsg_len hK h4
  refine (verifyEnv hn hK hK (same_refl _ hsl)).hashD_ok (p := sha2_128s) rfl (hRe _ (by decide)) (hRe _ (by decide))
    (hRe _ (by decide)) (hRe _ (by decide)) (r := .s7) (hRe _ (by decide)) (by decide)
    (venv_piece hn hK hK _ (show 16 < 2 ^ 64 by decide) (covR hK hsl hsig) (covR hK hsl hsig)
      (hK.sig_scr.sub_left hsR) (hK.stk_sig.sub_right hsR)) (hK.sig_scr.sub_left hsR)
    (venv_piece hn hK hK _ (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h4)) (by decide))
      (rdIn hK (by simp [venv_val, hsrc])) (rdIn hK (by simp [venv_val, hsrc])) hK.ctx_scr hK.stk_ctx)
    (venv_piece hn hK hK _ (BitVec.isLt _) (rdIn hK (by simp [venv_val, hsrc])) (rdIn hK (by simp [venv_val, hsrc]))
      hK.msg_scr hK.stk_msg) (by simp only [venv_val, hsrc]; omega)
    ⟨Offset.disjoint _ (.inl (by decide)) (by decide) (by decide), .inl (Offset.sub_base _ (by decide))⟩
    (.inl hc) fun t' c' hd _ => ?_
  have cr : Ctx sha2_128s 608 σ (σ.gpr .a7) t' := by rcases c' with h | h <;> exact h
  refine ⟨cr.toBase, ?_⟩
  rw [← bytesAt_take' _ _ (show sha2_128s.m ≤ 32 by decide)]
  change (bytesAt t'.mem (at' (verifyEnv hn hK hK (same_refl _ hsl)).S Layout.oDigest) 32).take sha2_128s.m = _
  rw [hd, Dv, hMsg_sha2' rfl rfl (by decide)]
  simp only [venv_val, venv_S, hsrc]
  have k0 : bytesAt t.mem (at' (σ.gpr .a7) Layout.oPkSeed) 16 = PKs sha2_128s σ := by
    have := hc.keys 0 (by decide); simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at this
    exact this
  have k1 : bytesAt t.mem (at' (σ.gpr .a7) Layout.oPkRoot) 16 = PKr sha2_128s σ := by
    have := hc.keys 1 (by decide)
    rw [show Layout.oPkSeed + 32 * 1 = Layout.oPkRoot from rfl, Nat.mul_one] at this
    exact this
  have dS : ∀ {a : Addr} {L : Nat}, Region.Disjoint ⟨a, L⟩ ⟨σ.gpr .a7, 65536⟩ → Region.Disjoint ⟨a, L⟩ ⟨σ.gpr .a7, 65536⟩ :=
    fun h => h
  have r0 : bytesAt t.mem (σ.gpr .a5) 16 = Rv sha2_128s σ :=
    hc.bytes_in (by decide) (hK.sig_scr.sub_left hsR) (hK.stk_sig.symm.sub_left hsR)
  have c0 : bytesAt t.mem (σ.gpr .a3) (σ.gpr .a4).toNat = bytesAt σ.mem (σ.gpr .a3) (σ.gpr .a4).toNat :=
    hc.bytes_in (by omega) hK.ctx_scr hK.stk_ctx.symm
  have m0 : bytesAt t.mem (σ.gpr .a1) (σ.gpr .a2).toNat = bytesAt σ.mem (σ.gpr .a1) (σ.gpr .a2).toNat :=
    hc.bytes_in (by omega) hK.msg_scr hK.stk_msg.symm
  rw [k0, k1, r0, hc.hdr, c0, m0]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end

section
variable {σ₁ σ₂ : State}

/-- The digest's hash of SLH-DSA-SHA2-128s's `verify`, in two runs. -/
theorem hashDv_ct (hK₁ : VG sha2_128s 608 σ₁) (hK₂ : VG sha2_128s 608 σ₂) (hS : Same sha2_128s σ₁ σ₂)
    (h4 : (σ₁.gpr .a4).toNat < 256) :
    RelCT isa (fun a b => Ctx sha2_128s 608 σ₁ (σ₁.gpr .a7) a ∧ Ctx sha2_128s 608 σ₂ (σ₁.gpr .a7) b)
      (Sha2.hashD sha2_128s .s7) (fun _ _ => True) := by
  have hn : sha2_128s.n ≤ 32 := by decide
  have hsig : 16 ≤ sha2_128s.sigLen := by decide
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .a6).toNat = sha2_128s.sigLen := by rw [← hS.a6]; exact hsl₁
  have hRe := venv_R hn hK₁ hK₂ hS
  have hsR : Region.Sub ⟨σ₁.gpr .a5, 16⟩ ⟨σ₁.gpr .a5, (σ₁.gpr .a6).toNat⟩ := Region.sub_prefix (by omega)
  have hl := vmsg_len hK₁ h4
  have r2 : ∀ {a : Addr} {l : Nat}, (⟨a, l⟩ : Region) ∈ [⟨σ₁.gpr .a1, (σ₁.gpr .a2).toNat⟩,
      ⟨σ₁.gpr .a3, (σ₁.gpr .a4).toNat⟩] → Covers [⟨a, l⟩] (σ₂.rd ++ σ₂.wr) := fun h =>
    rdIn hK₂ (by rw [← hS.a1, ← hS.a2, ← hS.a3, ← hS.a4]; exact h)
  refine RelCT.mono ((verifyEnv hn hK₁ hK₂ hS).hashD_ct (p := sha2_128s) rfl (hRe _ (by decide)) (hRe _ (by decide))
      (hRe _ (by decide)) (hRe _ (by decide)) (r := .s7) (hRe _ (by decide)) (.inl rfl)
      (venv_piece hn hK₁ hK₂ hS (show 16 < 2 ^ 64 by decide) (covR hK₁ hsl₁ hsig)
        (by show Covers [⟨σ₁.gpr .a5, 16⟩] _; rw [hS.a5]; exact covR hK₂ hsl₂ hsig)
        (hK₁.sig_scr.sub_left hsR) (hK₁.stk_sig.sub_right hsR)) (hK₁.sig_scr.sub_left hsR)
      (venv_piece hn hK₁ hK₂ hS (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h4)) (by decide))
        (rdIn hK₁ (by simp [venv_val, hsrc])) (r2 (by simp [venv_val, hsrc])) hK₁.ctx_scr hK₁.stk_ctx)
      (venv_piece hn hK₁ hK₂ hS (BitVec.isLt _) (rdIn hK₁ (by simp [venv_val, hsrc])) (r2 (by simp [venv_val, hsrc]))
        hK₁.msg_scr hK₁.stk_msg) (by simp only [venv_val, hsrc]; omega))
    (fun _ _ ⟨ha, hb⟩ => ⟨.inl ha, .inr hb⟩) fun _ _ h => h

end

/-! ## `verify` -/

theorem vOk_sha2 (set : String) : VOk sha2_128s (Fn.sha2Fns sha2_128s set) :=
  ⟨par_128s, ⟨by decide, by decide, by decide, .inr rfl⟩, by unfold ForsPk.FA; decide, by decide,
    thashSha2_verified 4 (.inr rfl),
    by show sdepth (Thash4Sha2.thash 4) ≤ 608; rw [thashSha2_sdepth 4 (.inr rfl)]; decide,
    thashSha2_verified 1 (.inl rfl),
    by show sdepth (Thash4Sha2.thash 1) ≤ 608; rw [thashSha2_sdepth 1 (.inl rfl)]; decide,
    Top.prepOk_sha2 set⟩

/-- `verify` of SLH-DSA-SHA2-128s meets `vgK` with `thash`'s 608 bytes of stack. -/
theorem verify2_correct (set : String) (g : Verify.VFns) :
    ∀ s, (vgK sha2_128s 608).pre s → ∃ t s', Exec isa (Sha2.verify sha2_128s (Fn.sha2Fns sha2_128s set) g) s t s' ∧
      abiPreserved s s' ∧ (vgK sha2_128s 608).post s s' := fun _ h => by
  obtain ⟨t, s', e, hq⟩ := verifyWith_wp par_128s (fun _ _ hK h4 h6 hs => bodyWith_ok (vOk_sha2 set) g
    (by decide) (by decide) hK h6 hs fun _ c => hashDv_ok hK h4 h6 c) h
  exact ⟨t, s', e, hq.1, hq.2⟩

/-- `verify` of SLH-DSA-SHA2-128s is constant time. -/
theorem verify2_ct (set : String) (g : Verify.VFns) :
    ConstantTime isa (vgK sha2_128s 608).pre (vgK sha2_128s 608).pub
      (Sha2.verify sha2_128s (Fn.sha2Fns sha2_128s set) g) :=
  verifyWith_ct_of (.inr (.inr (.inr rfl))) fun {σ₁ σ₂} hK₁ hK₂ hS h4 => bodyWith_ct (vOk_sha2 set) (.inr (.inr (.inr rfl)))
    (Top.prepCT_sha2 set) g (by decide) (by decide) hK₁ hK₂ hS
    (fun _ c => hashDv_ok hK₁ h4 hS.sl c)
    (fun _ c => by
      rw [hS.a7] at c ⊢
      exact hashDv_ok hK₂ (by rw [← hS.a4]; exact h4) (by rw [← hS.a6]; exact hS.sl) c)
    (hashDv_ct hK₁ hK₂ hS h4)

end VG.Proof.SlhDsa.RISCV64.VerifyTop
