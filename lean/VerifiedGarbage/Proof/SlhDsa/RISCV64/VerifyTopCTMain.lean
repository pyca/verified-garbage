module

-- separate module: verify's constant-time proof, kept apart from the scrub and registration's kernel evaluation of the code

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopCT
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopBody
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyForsCT
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyXmssCT
public import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on RISC-V, `verify`: constant time

As on AArch64 (`Proof/SlhDsa/AArch64/VerifyTopCTMain.lean`): two runs whose
public data agree (`vgK`'s `pub`), with a signature of `sigLen` bytes, have
the same values (`Same`): the digest, its indices, FORS's public key, the
layers' roots and the result. So they test `ctx_len` and `sig_len` alike and
return 0 alike or run the body (`verifyWith_ct_of`), whose runs leak the
same (`bodyWith_ct`): the blocks by the taint analysis (`VerifyTopCT`), the
digest by its hash's two runs, `prepCall` by `PrepCT`, and the calls of
`forsPk` and `xmssPk` by their contracts (`RelCT.call`), whose public data,
the arguments, the signature's part and the digest or the root at `oMsg`, are
the same values of the inputs in both runs, as the correctness proofs'
states say. SHAKE's digest leaks the same by `Sponge.hashM_ct`
(`verify_ct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.VerifyTop

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa (layerTree)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.RISCV64.Top (PrepCT)

/-! ## Two runs' values -/

/-- Two runs' entry states whose public data agree, with a signature of
`sigLen` bytes. -/
structure Same (p : Params) (σ₁ σ₂ : State) : Prop where
  a0 : σ₁.gpr .a0 = σ₂.gpr .a0
  a1 : σ₁.gpr .a1 = σ₂.gpr .a1
  a2 : σ₁.gpr .a2 = σ₂.gpr .a2
  a3 : σ₁.gpr .a3 = σ₂.gpr .a3
  a4 : σ₁.gpr .a4 = σ₂.gpr .a4
  a5 : σ₁.gpr .a5 = σ₂.gpr .a5
  a6 : σ₁.gpr .a6 = σ₂.gpr .a6
  a7 : σ₁.gpr .a7 = σ₂.gpr .a7
  sp : σ₁.sp = σ₂.sp
  pk : pkI p σ₁ = pkI p σ₂
  msg : msgI σ₁ = msgI σ₂
  ctx : ctxI σ₁ = ctxI σ₂
  sig : sigI σ₁ = sigI σ₂
  sl : (σ₁.gpr .a6).toNat = p.sigLen

theorem Same.of_pub {p : Params} {W : Nat} {σ₁ σ₂ : State} (h : (vgK p W).pub σ₁ σ₂)
    (hsl : (σ₁.gpr .a6).toNat = p.sigLen) : Same p σ₁ σ₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2, hsl⟩

theorem sub_eq {m₁ m₂ : Mem} {a₁ a₂ : Addr} {L : Nat} (h : bytesAt m₁ a₁ L = bytesAt m₂ a₂ L) (ea : a₁ = a₂)
    {o k : Nat} (hk : o + k ≤ L) : bytesAt m₁ (a₁ + BitVec.ofNat 64 o) k = bytesAt m₂ (a₂ + BitVec.ofNat 64 o) k := by
  subst ea
  have e := congrArg (fun l => (l.drop o).take k) h
  rw [bytesAt_drop_take _ _ hk, bytesAt_drop_take _ _ hk] at e
  exact e

section
variable {p : Params} (hp : VPar p) {σ₁ σ₂ : State} (h : Same p σ₁ σ₂)
include hp h

omit hp in
theorem Same.sig' {o k : Nat} (hk : o + k ≤ p.sigLen) :
    bytesAt σ₁.mem (σ₁.gpr .a5 + BitVec.ofNat 64 o) k = bytesAt σ₂.mem (σ₂.gpr .a5 + BitVec.ofNat 64 o) k := by
  have e := h.sig
  simp only [sigI] at e
  rw [← h.a6, h.sl] at e
  exact sub_eq e h.a5 hk

theorem Same.pks : PKs p σ₁ = PKs p σ₂ := by
  have e := sub_eq (o := 0) (k := p.n) h.pk h.a0 (by rw [hp.pk]; omega)
  simp only [BitVec.add_zero] at e
  exact e

theorem Same.pkr : PKr p σ₁ = PKr p σ₂ :=
  sub_eq (o := p.n) (k := p.n) h.pk h.a0 (by rw [hp.pk]; omega)

theorem Same.rv : Rv p σ₁ = Rv p σ₂ := by
  have e := h.sig' (o := 0) (k := p.n) (by rw [hp.sigLen]; omega)
  simp only [BitVec.add_zero] at e
  exact e

omit hp in
theorem Same.mp : mPrime σ₁ = mPrime σ₂ := by
  have ec : ctxI σ₁ = ctxI σ₂ := h.ctx
  have em : msgI σ₁ = msgI σ₂ := h.msg
  simp only [ctxI, msgI] at ec em
  simp only [mPrime]
  rw [ec, em, h.a4]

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

end

/-! ## The test of the lengths -/

theorem chk_zero {x4 x6 : BitVec 64} {L : Nat} (h : (x4 >>> 8 ||| (x6 - BitVec.ofNat 64 L)) = 0) :
    x4.toNat < 256 ∧ x6 = BitVec.ofNat 64 L := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.mp h
  refine ⟨?_, ?_⟩
  · have := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero] at this
    omega
  · have := BitVec.sub_add_cancel x6 (BitVec.ofNat 64 L)
    rw [h2, BitVec.zero_add] at this
    exact this.symm

/-- `verify` in constant time, from its body's: two runs whose public data
agree test the lengths alike, and return 0 alike or run the body. -/
theorem verifyWith_ct_of {p : Params} (hS : VSet p) {W : Nat} {b : Prog isa}
    (hbody : ∀ {σ₁ σ₂ : State}, VG p W σ₁ → VG p W σ₂ → Same p σ₁ σ₂ → (σ₁.gpr .a4).toNat < 256 →
      RelCT isa (fun a b => Only [.t0, .t2] σ₁ a ∧ Only [.t0, .t2] σ₂ b) b fun _ _ => True) :
    ConstantTime isa (vgK p W).pre (vgK p W).pub (Verify.verifyWith p b) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  have hsl : p.sigLen < 2 ^ 31 := by rcases hS with rfl | rfl | rfl | rfl <;> decide
  have e4 : s₁.gpr .a4 = s₂.gpr .a4 := hpub.2.2.2.2.1
  have e6 : s₁.gpr .a6 = s₂.gpr .a6 := hpub.2.2.2.2.2.2.1
  have esp : s₁.sp = s₂.sp := hpub.2.2.2.2.2.2.2.2.1
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Verify.verifyWith p b) fun _ _ => True := by
    unfold Verify.verifyWith
    refine relSeq (ct_chk hS fun x y ⟨hx, hy⟩ => ⟨by rw [hx, hy, esp], fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hx hy; rcases hr with rfl | rfl
        · exact e4
        · exact e6⟩)
      (fun a ha => by rw [ha]; exact chk_wp hsl s₁) (fun b hb => by rw [hb]; exact chk_wp hsl s₂) ?_
    refine RelCT.ite (fun a b ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ => by
        rw [eval_nonzero, eval_nonzero, ha, hb, e4, e6])
      (ct_ret0 fun x y ⟨⟨⟨ox, _⟩, ⟨oy, _⟩⟩, _⟩ => ⟨by rw [ox.sp, oy.sp, esp], fun _ h => absurd h List.not_mem_nil⟩) ?_
    by_cases hl : (s₁.gpr .a4).toNat < 256 ∧ s₁.gpr .a6 = BitVec.ofNat 64 p.sigLen
    · have h6 : (s₁.gpr .a6).toNat = p.sigLen := by rw [hl.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact RelCT.mono (hbody h₁ h₂ (Same.of_pub hpub h6) hl.1)
        (fun a b ⟨⟨⟨oa, _⟩, ⟨ob, _⟩⟩, _⟩ => ⟨oa, ob⟩) fun _ _ h => h
    · refine RelCT.of_false fun a b ⟨⟨⟨_, ha⟩, _⟩, hc⟩ => hl (chk_zero ?_)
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

/-! ## The calls -/

section
variable {p : Params} {W : Nat} {σ₁ σ₂ : State} {S : Addr}

/-- Two runs' calls of `forsPk` leak the same. -/
theorem fors_ct {f : Shake.Fns} (h : VOk p f) (fn : String) (hW : 608 ≤ W) (hK₁ : VG p W σ₁)
    (hK₂ : VG p W σ₂) (hS : Same p σ₁ σ₂) (hS₁ : σ₁.gpr .a7 = S) (hS₂ : σ₂.gpr .a7 = S) :
    RelCT isa (fun a b => FPre p W σ₁ S a ∧ FPre p W σ₂ S b) (.call fn (Verify.forsPk p f)) fun _ _ => True := by
  have hp := h.par
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .a6).toNat = p.sigLen := by rw [← hS.a6]; exact hsl₁
  have hmd : p.mdLen + 2 ≤ p.m := by have := hp.m; have := hp.ti7; omega
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [hp.sigLen]; omega
  have hsl31 := hp.sigLt
  refine RelCT.call (ForsPk.forsPk_correct h.sz h.fa h.t4 h.t4d h.t1 h.t1d)
    (ForsPk.forsPk_ct h.sz h.fa h.t4 h.t4d h.t1 h.t1d) [⟨σ₁.gpr .a5 + BitVec.ofNat 64 p.n, p.forsSigLen⟩]
    [⟨S, 65536⟩, ⟨S, 0⟩] fun a b ⟨ha, hb⟩ => ?_
  obtain ⟨q₁, c₁, w₁⟩ := fors_pre h hK₁ hW hS₁ hsl₁ ha
  obtain ⟨q₂, c₂, w₂⟩ := fors_pre h hK₂ hW hS₂ hsl₂ hb
  rw [← hS.a5] at q₂ c₂
  refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
  have dg : ∀ {σ u : State}, FPre p W σ S u →
      bytesAt u.mem (at' S Layout.oDigest) (p.mdLen + 2) = (Dv p σ).take (p.mdLen + 2) :=
    fun hu => by rw [← hu.db.dig, bytesAt_take' _ _ hmd]
  have sg : ∀ {σ u : State}, VG p W σ → σ.gpr .a7 = S → (σ.gpr .a6).toNat = p.sigLen → FPre p W σ S u →
      bytesAt u.mem (σ.gpr .a5 + BitVec.ofNat 64 p.n) p.forsSigLen = sigF p σ := fun hK hS' hsl hu => by
    obtain ⟨-, -, -, hdo, hso⟩ := part_ok hK hS' hu.db.toBase hsl (off := p.n) (l := p.forsSigLen) hfsl
    exact hu.db.bytes_in (by omega) hdo hso.symm
  refine ⟨?_, ?_, ?_, ce_sp _ _ _ _ _ _ (by rw [ha.db.sp, hb.db.sp, hS.sp]), ?_, ?_⟩
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.a0, hb.a0]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.a1, hb.a1, hS.a5]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.a2, hb.a2, hS.iv hp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem, ha.a1, hb.a1,
      sg hK₁ hS₁ hsl₁ ha, sg hK₂ hS₂ hsl₂ hb, hS.sigf hp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem, ha.a0, hb.a0, dg ha, dg hb, hS.dv hp]

/-- Two runs' calls of `xmssPk` leak the same. -/
theorem xmss_ct {f : Shake.Fns} (h : VOk p f) (fn : String) (hW : 608 ≤ W) (hW' : W < 2 ^ 64)
    (hK₁ : VG p W σ₁) (hK₂ : VG p W σ₂) (hS : Same p σ₁ σ₂) (hS₁ : σ₁.gpr .a7 = S) (hS₂ : σ₂.gpr .a7 = S)
    {j : Nat} (hj : j < p.d) :
    RelCT isa (fun a b => LB p W σ₁ S j a ∧ LB p W σ₂ S j b) (.call fn (Verify.xmssPk p f)) fun _ _ => True := by
  have hp := h.par
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .a6).toNat = p.sigLen := by rw [← hS.a6]; exact hsl₁
  refine RelCT.call (XmssPk.xmssPk_correct h.sz h.t1 h.t1d hp.hp1 hp.hp9) (XmssPk.xmssPk_ct h.sz h.t1 h.t1d h.hh)
    (xrd p σ₁ j) [⟨S, 65536⟩, ⟨S, 0⟩] fun a b ⟨ha, hb⟩ => ?_
  obtain ⟨q₁, c₁, w₁⟩ := xmss_pre hp hK₁ hW hW' hS₁ hsl₁ hj ha
  obtain ⟨q₂, c₂, w₂⟩ := xmss_pre hp hK₂ hW hW' hS₂ hsl₂ hj hb
  simp only [xrd] at q₂ c₂ ⊢
  rw [← hS.a5] at q₂ c₂
  refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
  refine ⟨?_, ?_, ?_, ce_sp _ _ _ _ _ _ (by rw [ha.db.sp, hb.db.sp, hS.sp]), ?_, ?_⟩
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.a0, hb.a0]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.a1, hb.a1, hS.htv hp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ha.a2, hb.a2, hS.a5]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem, ha.a2, hb.a2,
      xmss_sig hp hK₁ hS₁ hsl₁ hj ha, xmss_sig hp hK₂ hS₂ hsl₂ hj hb, hS.sigh hp]
  · rw [ce_gpr _ _ _ (by decide), ce_gpr _ _ _ (by decide), ce_mem, ce_mem, ha.a0, hb.a0, ha.msg, hb.msg,
      hS.htv hp]

/-! ## The layers -/

theorem layer_ct {f : Shake.Fns} (h : VOk p f) (hV : VSet p) (g : Verify.VFns) (hW : 608 ≤ W) (hW' : W < 2 ^ 64)
    (hK₁ : VG p W σ₁) (hK₂ : VG p W σ₂) (hS : Same p σ₁ σ₂) (hS₁ : σ₁.gpr .a7 = S) (hS₂ : σ₂.gpr .a7 = S)
    {j : Nat} (hj : j < p.d) :
    RelCT isa (fun a b => LI p W σ₁ S j a ∧ LI p W σ₂ S j b) (Verify.layerBody p f g) fun _ _ => True := by
  have hp := h.par
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .a6).toNat = p.sigLen := by rw [← hS.a6]; exact hsl₁
  unfold Verify.layerBody
  refine relSeq (B₁ := LB p W σ₁ S j) (B₂ := LB p W σ₂ S j)
    (ct_lblock hV fun x y ⟨hx, hy⟩ => ⟨by rw [hx.db.sp, hy.db.sp, hS.sp], fun r hr => ?_⟩)
    (fun a ha => lb_wp hp hK₁ hS₁ hj ha) (fun b hb => lb_wp hp hK₂ hS₂ hj hb) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hx.db.s2, hy.db.s2]
    · rw [hx.s3, hy.s3, hS.a5]
    · rw [hx.s4, hy.s4]
  refine relSeq (B₁ := LC p W σ₁ S j) (B₂ := LC p W σ₂ S j) (xmss_ct h g.xmssPkName hW hW' hK₁ hK₂ hS hS₁ hS₂ hj)
    (fun a ha => xmss_wp h _ hK₁ hW hW' hS₁ hsl₁ hj ha) (fun b hb => xmss_wp h _ hK₂ hW hW' hS₂ hsl₂ hj hb)
    (ct_nblock hV fun x y ⟨hx, hy⟩ => ⟨by rw [hx.db.sp, hy.db.sp, hS.sp], fun r hr => ?_⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [hx.s3, hy.s3, hS.a5]
  · rw [hx.s4, hy.s4]

theorem loop_ct {f : Shake.Fns} (h : VOk p f) (hV : VSet p) (g : Verify.VFns) (hW : 608 ≤ W) (hW' : W < 2 ^ 64)
    (hK₁ : VG p W σ₁) (hK₂ : VG p W σ₂) (hS : Same p σ₁ σ₂) (hS₁ : σ₁.gpr .a7 = S) (hS₂ : σ₂.gpr .a7 = S) :
    RelCT isa (fun a b => LI p W σ₁ S 0 a ∧ LI p W σ₂ S 0 b) (.loop (Verify.layerBody p f g) (.nonzero .t0))
      fun _ _ => True := by
  have hp := h.par
  have hd := hp.d22
  have hd1 := hp.d1
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .a6).toNat = p.sigLen := by rw [← hS.a6]; exact hsl₁
  refine RelCT.mono (RelCT.loop (I := fun n a b => ∃ j, j < p.d ∧ n = p.d - j ∧
      LI p W σ₁ S j a ∧ LI p W σ₂ S j b) (fun n => RelCT.exists_ fun j => ?_) p.d)
    (fun a b ⟨h₁, h₂⟩ => ⟨0, by omega, by omega, h₁, h₂⟩) fun _ _ h => h
  by_cases hjn : j < p.d ∧ n = p.d - j
  · obtain ⟨hj, hn⟩ := hjn
    refine RelCT.mono (RelCT.wp (layer_ct h hV g hW hW' hK₁ hK₂ hS hS₁ hS₂ hj) (F₁ := fun (w : State) =>
        LI p W σ₁ S (j + 1) w ∧ w.gpr .t0 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 p.d)
      (F₂ := fun (w : State) => LI p W σ₂ S (j + 1) w ∧ w.gpr .t0 = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 p.d)
      fun a b ⟨ha, hb⟩ => ⟨layer_ok h g hK₁ hW hW' hS₁ hsl₁ hj ha, layer_ok h g hK₂ hW hW' hS₂ hsl₂ hj hb⟩)
      (fun a b h => ⟨h.2.2.1, h.2.2.2⟩) fun a b ⟨_, ⟨ha, h9a⟩, ⟨hb, h9b⟩⟩ => ?_
    rw [eval_nonzero, eval_nonzero, h9a, h9b]
    refine ⟨rfl, fun _ => trivial, fun h => ⟨p.d - (j + 1), ?_, j + 1, ?_, rfl, ha, hb⟩⟩ <;>
    · by_cases e : j + 1 = p.d
      · rw [e, BitVec.sub_self] at h; simp at h
      · omega
  · exact RelCT.of_false fun a b ⟨h, h', _⟩ => hjn ⟨h, h'⟩

/-! ## The body -/

theorem notT : ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7], r ∉ [Reg.t0, .t2] := by decide

/-- Two runs of the body with the digest's hash `hD`, from entry states with
the same public data, leak the same, given the hash's two runs. -/
theorem bodyWith_ct {f : Shake.Fns} (h : VOk p f) (hV : VSet p) (hpct : PrepCT f) (g : Verify.VFns)
    (hW : 608 ≤ W) (hW' : W < 2 ^ 64) (hK₁ : VG p W σ₁) (hK₂ : VG p W σ₂) (hS : Same p σ₁ σ₂) {hD : Prog isa}
    (hDok₁ : ∀ t, Ctx p W σ₁ (σ₁.gpr .a7) t → WP isa hD t (DB p W σ₁ (σ₁.gpr .a7)))
    (hDok₂ : ∀ t, Ctx p W σ₂ (σ₁.gpr .a7) t → WP isa hD t (DB p W σ₂ (σ₁.gpr .a7)))
    (hDct : RelCT isa (fun a b => Ctx p W σ₁ (σ₁.gpr .a7) a ∧ Ctx p W σ₂ (σ₁.gpr .a7) b) hD fun _ _ => True) :
    RelCT isa (fun a b => Only [.t0, .t2] σ₁ a ∧ Only [.t0, .t2] σ₂ b) (Verify.verifyBodyWith p f g hD)
      fun _ _ => True := by
  have hp := h.par
  have hz := h.sz
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .a6).toNat = p.sigLen := by rw [← hS.a6]; exact hsl₁
  obtain ⟨S, hS₁⟩ : ∃ S, σ₁.gpr .a7 = S := ⟨_, rfl⟩
  have hS₂ : σ₂.gpr .a7 = S := by rw [← hS.a7, hS₁]
  rw [hS₁] at hDct
  have e : ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7], σ₁.gpr r = σ₂.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hS.a0, hS.a1, hS.a2, hS.a3, hS.a4, hS.a5, hS.a6, hS.a7]
  have pro : ∀ {σ a : State}, VG p W σ → σ.gpr .a7 = S → Only [.t0, .t2] σ a →
      WP isa (.block (proCode p)) a (Ctx p W σ S) := fun {σ a} hK hS' ha =>
    WP.mono (pro_ok hz (hK.of_only ha)) fun t c => by
      rw [show a.gpr .a7 = S by rw [ha.get _ (by decide), hS']] at c
      exact c.of_only ha
  unfold Verify.verifyBodyWith
  -- the first block
  refine relSeq (B₁ := Ctx p W σ₁ S) (B₂ := Ctx p W σ₂ S)
    (ct_pro hV fun x y ⟨hx, hy⟩ => ⟨by rw [hx.sp, hy.sp, hS.sp], fun r hr => by
      rw [hx.get r (notT r hr), hy.get r (notT r hr), e r hr]⟩)
    (fun a ha => pro hK₁ hS₁ ha) (fun b hb => pro hK₂ hS₂ hb) ?_
  -- the digest
  refine relSeq (B₁ := DB p W σ₁ S) (B₂ := DB p W σ₂ S) hDct
    (fun a ca => by rw [← hS₁]; exact hDok₁ a (by rw [hS₁]; exact ca))
    (fun b cb => by rw [← hS₁]; exact hDok₂ b (by rw [hS₁]; exact cb)) ?_
  -- `prepCall`
  refine relSeq (B₁ := fun t => DB p W σ₁ S t ∧ (famOf p).Ready t.mem (at' S Layout.oW) (PKs p σ₁))
    (B₂ := fun t => DB p W σ₂ S t ∧ (famOf p).Ready t.mem (at' S Layout.oW) (PKs p σ₂))
    (hpct fun x y ⟨hx, hy⟩ => ⟨by rw [hx.sp, hy.sp, hS.sp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hx.s2, hy.s2]⟩)
    (fun a da => prep_step hz hp.m64 h.prep hK₁ hS₁ da) (fun b db => prep_step hz hp.m64 h.prep hK₂ hS₂ db) ?_
  -- the indices and the lanes
  refine relSeq (B₁ := FPre p W σ₁ S) (B₂ := FPre p W σ₂ S)
    (ct_fblock hV fun x y ⟨⟨dx, _⟩, ⟨dy, _⟩⟩ => ⟨by rw [dx.sp, dy.sp, hS.sp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [dx.s2, dy.s2]
      · rw [dx.s7, dy.s7, hS.a5]⟩)
    (fun a ⟨da, ra⟩ => fblock_ok hp hK₁ hS₁ da ra) (fun b ⟨db, rb⟩ => fblock_ok hp hK₂ hS₂ db rb) ?_
  -- FORS
  refine relSeq (B₁ := FP p W σ₁ S) (B₂ := FP p W σ₂ S) (fors_ct h g.forsPkName hW hK₁ hK₂ hS hS₁ hS₂)
    (fun a ha => fors_ok h _ hK₁ hW hW' hS₁ hsl₁ ha) (fun b hb => fors_ok h _ hK₂ hW hW' hS₂ hsl₂ hb) ?_
  -- the layers
  refine relSeq (B₁ := LI p W σ₁ S 0) (B₂ := LI p W σ₂ S 0)
    (ct_init hV fun x y ⟨hx, hy⟩ => ⟨by rw [hx.db.sp, hy.db.sp, hS.sp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hx.db.s7, hy.db.s7, hS.a5]⟩)
    (fun a ha => init_wp hp ha) (fun b hb => init_wp hp hb) ?_
  refine relSeq (B₁ := LI p W σ₁ S p.d) (B₂ := LI p W σ₂ S p.d) (loop_ct h hV g hW hW' hK₁ hK₂ hS hS₁ hS₂)
    (fun a ha => loop_ok h g hK₁ hW hW' hS₁ hsl₁ ha) (fun b hb => loop_ok h g hK₂ hW hW' hS₂ hsl₂ hb) ?_
  exact ct_tail hV fun x y ⟨hx, hy⟩ => ⟨by rw [hx.db.sp, hy.db.sp, hS.sp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx.db.s2, hy.db.s2]⟩

end

/-! ## SHAKE -/

/-- Two runs of the body (SHAKE) from entry states with the same public data leak the same. -/
theorem body_ct {p : Params} (hsh : p.family = .shake) {f : Shake.Fns} (h : VOk p f) (hV : VSet p)
    (hpct : PrepCT f) (g : Verify.VFns) {σ₁ σ₂ : State} (hK₁ : VG p 1168 σ₁) (hK₂ : VG p 1168 σ₂)
    (hS : Same p σ₁ σ₂) :
    RelCT isa (fun a b => Only [.t0, .t2] σ₁ a ∧ Only [.t0, .t2] σ₂ b) (Verify.verifyBody p f g) fun _ _ => True := by
  have hz := h.sz
  have hn := hz.n32
  have hm := h.par.m64
  have hsl₁ := hS.sl
  have hsl₂ : (σ₂.gpr .a6).toNat = p.sigLen := by rw [← hS.a6]; exact hsl₁
  have hS₂ : σ₂.gpr .a7 = σ₁.gpr .a7 := hS.a7.symm
  refine bodyWith_ct h hV hpct g (by decide) (by decide) hK₁ hK₂ hS
    (fun _ c => WP.mono (hash_ok hz hsh hm hK₁ rfl hsl₁ c) fun _ ⟨b, d⟩ => ⟨b, d⟩)
    (fun _ c => WP.mono (hash_ok hz hsh hm hK₂ hS₂ hsl₂ c) fun _ ⟨b, d⟩ => ⟨b, d⟩) ?_
  refine Sponge.hashM_ct p hn (S := σ₁.gpr .a7) fun a b ⟨ca, cb⟩ =>
      ⟨hashIn hz hm hK₁ rfl hsl₁ ca, hashIn hz hm hK₂ hS₂ hsl₂ cb,
        ⟨by rw [ca.sp, cb.sp, hS.sp], by rw [ca.s3, cb.s3, hS.a1], by rw [ca.s4, cb.s4, hS.a2],
          by rw [ca.s5, cb.s5, hS.a3], by rw [ca.s6, cb.s6, hS.a4], fun x hx => ?_,
          by simp only [Sponge.argVal, ca.s2, cb.s2]⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · show a.gpr .s7 = b.gpr .s7; rw [ca.s7, cb.s7, hS.a5]
  · simp only [Sponge.argVal, ca.s2, cb.s2]
  · simp only [Sponge.argVal, ca.s2, cb.s2]

/-- `verify` (SHAKE) is constant time: its timing depends only on its public
data, the pointers, the lengths and the bytes of its inputs. -/
theorem verify_ct {p : Params} (hsh : p.family = .shake) {f : Shake.Fns} (h : VOk p f) (hV : VSet p)
    (hpct : PrepCT f) (g : Verify.VFns) :
    ConstantTime isa (vgK p 1168).pre (vgK p 1168).pub (Verify.verify p f g) :=
  verifyWith_ct_of hV fun hK₁ hK₂ hS _ => body_ct hsh h hV hpct g hK₁ hK₂ hS

end VG.Proof.SlhDsa.RISCV64.VerifyTop
