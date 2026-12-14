module

-- separate module: the contract and the length checks, which the body's proofs do not change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignTop
public import VerifiedGarbage.Proof.SlhDsa.VerifyTopSpec
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Verify
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGenPro
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on PPC64LE, `verify`, correct

`verify(pk = r3, msg = r4, msg_len = r5, ctx = r6, ctx_len = r7, sig = r8,
sig_len = r9, scratch = r10)` (`Impl.SlhDsa.PPC64LE.Verify.verifyWith`):
`(ctx_len ≫ 8) ∨ (sig_len - sigLen)` in `r11`, which keeps the link
register (`chk_wp`); if it is not zero, 0; otherwise the body, which returns
1 if the root the signature gives is `PK.root` and 0 if not (`BodyPost`,
`vOk`): `verifyWith_wp`, against `vgK`, the contract spelled out a fact at a
time. The values of a run are functions of its entry state `σ` (`PKs`,
`PKr`, `Rv`, `Dv`, `Tv`, `Iv`, `sigF`, `pkF`, `sigH`), and `vOk σ` is
`slh_verify` of its inputs (`verify_eq`). As AArch64's
(`Proof/SlhDsa/AArch64/VerifyTop.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.VerifyTop

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa (layerTree forsAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar htFold)
open VG.Proof.SlhDsa.PPC64LE.Sign (mPrime)
open VG.Proof.X25519.PPC64LE (Upd WP.cons wp_sub wp_lsr eval_nonzero)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_or)

/-! ## The contract, as the proof uses it -/

/-- `verifyContract`'s precondition, a fact at a time. -/
structure VG (p : Params) (s : State) : Prop where
  sp : 48 ≤ s.sp.toNat
  rd : s.rd = [⟨s.gpr .r3, p.pkLen⟩, ⟨s.gpr .r4, (s.gpr .r5).toNat⟩, ⟨s.gpr .r6, (s.gpr .r7).toNat⟩,
    ⟨s.gpr .r8, (s.gpr .r9).toNat⟩]
  wr : s.wr = [⟨s.gpr .r10, scratchLen⟩]
  pk_scr : Region.Disjoint ⟨s.gpr .r3, p.pkLen⟩ ⟨s.gpr .r10, scratchLen⟩
  msg_scr : Region.Disjoint ⟨s.gpr .r4, (s.gpr .r5).toNat⟩ ⟨s.gpr .r10, scratchLen⟩
  ctx_scr : Region.Disjoint ⟨s.gpr .r6, (s.gpr .r7).toNat⟩ ⟨s.gpr .r10, scratchLen⟩
  sig_scr : Region.Disjoint ⟨s.gpr .r8, (s.gpr .r9).toNat⟩ ⟨s.gpr .r10, scratchLen⟩
  stk_pk : (below s.sp 48).Disjoint ⟨s.gpr .r3, p.pkLen⟩
  stk_msg : (below s.sp 48).Disjoint ⟨s.gpr .r4, (s.gpr .r5).toNat⟩
  stk_ctx : (below s.sp 48).Disjoint ⟨s.gpr .r6, (s.gpr .r7).toNat⟩
  stk_sig : (below s.sp 48).Disjoint ⟨s.gpr .r8, (s.gpr .r9).toNat⟩
  stk_scr : (below s.sp 48).Disjoint ⟨s.gpr .r10, scratchLen⟩
  f_pk : (s.gpr .r3).toNat + p.pkLen ≤ 2 ^ 64
  f_msg : (s.gpr .r4).toNat + (s.gpr .r5).toNat ≤ 2 ^ 64
  f_ctx : (s.gpr .r6).toNat + (s.gpr .r7).toNat ≤ 2 ^ 64
  f_sig : (s.gpr .r8).toNat + (s.gpr .r9).toNat ≤ 2 ^ 64
  f_scr : (s.gpr .r10).toNat + scratchLen ≤ 2 ^ 64

/-- The inputs of the entry state `s`. -/
abbrev pkI (p : Params) (s : State) : List Byte := bytesAt s.mem (s.gpr .r3) p.pkLen
abbrev msgI (s : State) : List Byte := bytesAt s.mem (s.gpr .r4) (s.gpr .r5).toNat
abbrev ctxI (s : State) : List Byte := bytesAt s.mem (s.gpr .r6) (s.gpr .r7).toNat
abbrev sigI (s : State) : List Byte := bytesAt s.mem (s.gpr .r8) (s.gpr .r9).toNat

def vgK (p : Params) : Contract isa where
  pre s := VG p s
  post s s' := (s'.gpr .r3).setWidth 32 = if verify p (msgI s) (sigI s) (ctxI s) (pkI p s) then 1 else 0
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
    s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧
    s₁.gpr .r10 = s₂.gpr .r10 ∧ s₁.sp = s₂.sp ∧
    pkI p s₁ = pkI p s₂ ∧ msgI s₁ = msgI s₂ ∧ ctxI s₁ = ctxI s₂ ∧ sigI s₁ = sigI s₂

/-! ## The values of a run, from its entry state `σ` -/

/-- `PK.seed`, `PK.root`, `R`, the digest and its indices. -/
abbrev PKs (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .r3) p.n
abbrev PKr (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .r3 + BitVec.ofNat 64 p.n) p.n
abbrev Rv (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .r8) p.n
abbrev Dv (p : Params) (σ : State) : List Byte := hMsg p (Rv p σ) (PKs p σ) (PKr p σ) (mPrime σ)
abbrev Tv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.1
abbrev Iv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.2

/-- FORS's signature and the public key it gives; the hypertree's signature. -/
abbrev sigF (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .r8 + BitVec.ofNat 64 p.n) p.forsSigLen
abbrev pkF (p : Params) (σ : State) : List Byte :=
  forsPkFromSig p (sigF p σ) (splitDigest p (Dv p σ)).1 (PKs p σ) (forsAdrs (layerTree 0 (Tv p σ)) (Iv p σ))
abbrev sigH (p : Params) (σ : State) : List Byte :=
  bytesAt σ.mem (σ.gpr .r8 + BitVec.ofNat 64 (p.n + p.forsSigLen)) (p.d * p.xmssSigLen)

/-- The root, tree and leaf index before layer `j`. -/
abbrev htV (p : Params) (σ : State) (j : Nat) : List Byte × Nat × Nat :=
  htFold p (pkF p σ) (sigH p σ) (PKs p σ) (Tv p σ) (Iv p σ) j

/-- Whether the signature is valid, as the code computes it. -/
def vOk (p : Params) (σ : State) : Bool := (htV p σ p.d).1 == PKr p σ

/-- What the body does, from the entry state `σ`. -/
structure BodyPost (p : Params) (σ s' : State) : Prop where
  abi : abiPreserved σ s'
  ret : (s'.gpr .r3).setWidth 32 = if vOk p σ then 1 else 0

/-! ## `slh_verify` as the code computes it -/

theorem bytesAt_len (m : Mem) (a : Addr) (k : Nat) : (bytesAt m a k).length = k := by simp [bytesAt]

theorem bytesAt_take (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  apply List.ext_getElem (by simp [bytesAt]; omega)
  intro i h₁ h₂
  simp [bytesAt]

theorem bytesAt_drop (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) :
    (bytesAt m a L).drop k = bytesAt m (a + BitVec.ofNat 64 k) (L - k) := by
  have e := KeyGen.bytesAt_add' m a k (L - k)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, List.drop_left' (bytesAt_len _ _ _)]

theorem verify_eq {p : Params} (hp : VPar p) {σ : State} (h7 : (σ.gpr .r7).toNat < 256)
    (hsl : (σ.gpr .r9).toNat = p.sigLen) :
    verify p (msgI σ) (sigI σ) (ctxI σ) (pkI p σ) = vOk p σ := by
  have hsg := hp.sigLen
  have hpk := hp.pk
  unfold verify
  rw [Sign.fmt_some (by rw [bytesAt_len]; omega)]
  dsimp only
  rw [bytesAt_len, X86_64.VerifyTop.verifyInternal_eq hp _ _ _ (by rw [bytesAt_len, hsl])]
  dsimp only [sigI]
  rw [hsl, bytesAt_take _ _ (show p.n ≤ p.sigLen by omega), bytesAt_drop _ _ (show p.n ≤ p.sigLen by omega),
    bytesAt_take _ _ (show p.forsSigLen ≤ p.sigLen - p.n by omega),
    bytesAt_drop _ _ (show p.n + p.forsSigLen ≤ p.sigLen by omega),
    show p.sigLen - (p.n + p.forsSigLen) = p.d * p.xmssSigLen by omega]
  dsimp only [pkI]
  rw [hpk, KeyGen.chunk_bytesAt _ _ (show 0 < 2 by decide), KeyGen.chunk_bytesAt _ _ (show 1 < 2 by decide),
    Nat.mul_zero, Nat.mul_one, BitVec.add_zero]
  rfl

/-! ## The function -/

theorem or_eq_zero (a b : BitVec 64) : (a ||| b != 0) = (a != 0 || b != 0) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq]
  by_cases ha : a = 0#64 <;> simp [ha]

theorem sub_ne_zero (a b : BitVec 64) : (a - b != 0) = decide (a ≠ b) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · exact fun h e => h (by rw [e, BitVec.sub_self]; rfl)
  · intro h e
    have := BitVec.sub_add_cancel a b
    rw [e] at this
    exact h (by simpa using this.symm)

/-- The test of the lengths. -/
abbrev chkCode (p : Params) : List Instr :=
  ([.lsr .d .r11 .r7 8] : List Instr) ++ Impl.SlhDsa.PPC64LE.movV .r12 p.sigLen ++
    ([.sub .r12 .r9 .r12, .logic .or .r11 .r11 .r12] : List Instr)

theorem chk_wp' {p : Params} (hsl : p.sigLen < 2 ^ 32) (σ : State) :
    WP isa (.block (chkCode p)) σ fun s =>
      Only [.r11, .r12] σ s ∧ s.gpr .r11 = (σ.gpr .r7 >>> 8 ||| (σ.gpr .r9 - BitVec.ofNat 64 p.sigLen)) := by
  rw [chkCode, List.cons_append, List.nil_append]
  refine wp_lsr (by decide) fun s₁ u₁ => ?_
  refine movV_ok hsl fun s₂ o₂ e₂ => wp_sub fun s₃ u₃ => wp_or fun s₄ u₄ => WP.block_nil ⟨?_, ?_⟩
  · exact ((((Only.ofUpd u₁).mono (by decide)).trans (o₂.mono (by decide))).trans
      (((Only.ofUpd u₃).mono (by decide)).trans ((Only.ofUpd u₄).mono (by decide))))
  · rw [u₄.gpr, u₃.other _ (by decide), u₃.gpr, e₂, o₂.get .r11 (by decide), o₂.get .r9 (by decide), u₁.gpr,
      u₁.other _ (by decide)]

/-- The first block: `r11 = (ctx_len ≫ 8) ∨ (sig_len - sigLen)`, the link register kept. -/
theorem chk_wp {p : Params} (hsl : p.sigLen < 2 ^ 32) (σ : State) :
    WP isa (.block (chkCode p)) σ fun s =>
      Only [.r11, .r12] σ s ∧ s.lr = σ.lr ∧
        s.gpr .r11 = (σ.gpr .r7 >>> 8 ||| (σ.gpr .r9 - BitVec.ofNat 64 p.sigLen)) := by
  obtain ⟨t, s, e, h⟩ := chk_wp' hsl σ
  refine ⟨t, s, e, h.1, VG.PPC64LE.Exec.lr e rfl ?_, h.2⟩
  simp only [chkCode, Impl.SlhDsa.PPC64LE.movV]
  split <;> rfl

/-- `verify` with the body `b`, from `vgK`'s precondition: its postcondition
and the calling convention, given the body's. -/
theorem verifyWith_wp {p : Params} (hp : VPar p) {b : Prog isa}
    (hbody : ∀ σ s, VG p σ → (σ.gpr .r7).toNat < 256 → (σ.gpr .r9).toNat = p.sigLen →
      Only [.r11, .r12] σ s → s.lr = σ.lr → WP isa b s (BodyPost p σ))
    {σ : State} (hK : VG p σ) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.verifyWith p b) σ fun s' => abiPreserved σ s' ∧ (vgK p).post σ s' := by
  have hsl := hp.sigLt
  unfold Impl.SlhDsa.PPC64LE.Verify.verifyWith
  refine WP.seq (WP.mono (chk_wp (p := p) (by omega) σ) fun s₄ ⟨o, l, e⟩ => ?_)
  have hl : (bytesAt σ.mem (σ.gpr .r6) (σ.gpr .r7).toNat).length = (σ.gpr .r7).toNat := bytesAt_len _ _ _
  refine WP.ite _ (eval_nonzero s₄ .r11) (fun hc => ?_) (fun hc => ?_)
  · -- `ctx_len ≥ 256` or `sig_len ≠ sigLen`: 0
    rw [e, or_eq_zero, Sign.lsr8_eq, sub_ne_zero] at hc
    refine WP.cons (exec_li (by decide)) (WP.block_nil ⟨⟨fun r hr => ?_, o.sp, l⟩, ?_⟩)
    · rw [(Upd.write s₄ .r3 _).other _ (by revert r; decide), o.get r (by revert r; decide)]
    · show ((s₄.write .r3 (BitVec.ofNat 64 0)).gpr .r3).setWidth 32 = _
      have hv : verify p (msgI σ) (sigI σ) (ctxI σ) (pkI p σ) = false := by
        by_cases h7 : (σ.gpr .r7).toNat < 256
        · have h9 : σ.gpr .r9 ≠ BitVec.ofNat 64 p.sigLen := by
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hc; exact hc.resolve_left (by omega)
          have h9' : (σ.gpr .r9).toNat ≠ p.sigLen := fun h => h9 (by
            apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          unfold verify
          rw [Sign.fmt_some (by rw [hl]; omega)]
          simp only [verifyInternal, sigI, bytesAt_len, ne_eq, h9', not_false_eq_true, ite_true]
        · unfold verify
          rw [Sign.fmt_none (by rw [hl]; omega)]
      rw [hv, (Upd.write s₄ .r3 _).gpr]; rfl
  · rw [e, or_eq_zero, Sign.lsr8_eq, sub_ne_zero] at hc
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not] at hc
    have h9 : (σ.gpr .r9).toNat = p.sigLen := by rw [hc.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine WP.mono (hbody σ s₄ hK (by omega) h9 o l) fun s' h => ⟨h.abi, ?_⟩
    show (s'.gpr .r3).setWidth 32 = _
    rw [verify_eq hp (by omega) h9]; exact h.ret

end VG.Proof.SlhDsa.PPC64LE.VerifyTop
