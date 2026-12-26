module

-- separate module: the contract and the branch on ctx_len, which the body's proofs do not change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Contracts
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sz
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Shake
public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopShared
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec

/-!
# SLH-DSA (SHAKE) on PPC64LE, `sign`, correct

`sign(sk = r3, msg = r4, msg_len = r5, ctx = r6, ctx_len = r7, addrnd = r8,
sig = r9, scratch = r10)` (`Impl.SlhDsa.PPC64LE.Shake.sign`): `ctx_len`
against 256 (`ctx_len ≫ 8`, which keeps the link register); if it is below,
the body, which writes `slh_sign_internal` of the formatted message to `sig`
and returns 1 (`BodyPost`); otherwise 2 (`sign_wp`, against `sgK`, the
contract spelled out a fact at a time). As AArch64's
(`Proof/SlhDsa/AArch64/SignTop.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Sign

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.X25519.PPC64LE (Upd WP.cons eval_nonzero)

/-! ## The contract, as the proof uses it -/

/-- `signContract`'s precondition, a fact at a time. -/
structure SG (p : Params) (s : State) : Prop where
  sp : 48 ≤ s.sp.toNat
  rd : s.rd = [⟨s.gpr .r3, p.skLen⟩, ⟨s.gpr .r4, (s.gpr .r5).toNat⟩, ⟨s.gpr .r6, (s.gpr .r7).toNat⟩,
    ⟨s.gpr .r8, p.n⟩]
  wr : s.wr = [⟨s.gpr .r9, p.sigLen⟩, ⟨s.gpr .r10, scratchLen⟩]
  sk_sig : Region.Disjoint ⟨s.gpr .r3, p.skLen⟩ ⟨s.gpr .r9, p.sigLen⟩
  sk_scr : Region.Disjoint ⟨s.gpr .r3, p.skLen⟩ ⟨s.gpr .r10, scratchLen⟩
  msg_sig : Region.Disjoint ⟨s.gpr .r4, (s.gpr .r5).toNat⟩ ⟨s.gpr .r9, p.sigLen⟩
  msg_scr : Region.Disjoint ⟨s.gpr .r4, (s.gpr .r5).toNat⟩ ⟨s.gpr .r10, scratchLen⟩
  ctx_sig : Region.Disjoint ⟨s.gpr .r6, (s.gpr .r7).toNat⟩ ⟨s.gpr .r9, p.sigLen⟩
  ctx_scr : Region.Disjoint ⟨s.gpr .r6, (s.gpr .r7).toNat⟩ ⟨s.gpr .r10, scratchLen⟩
  rnd_sig : Region.Disjoint ⟨s.gpr .r8, p.n⟩ ⟨s.gpr .r9, p.sigLen⟩
  rnd_scr : Region.Disjoint ⟨s.gpr .r8, p.n⟩ ⟨s.gpr .r10, scratchLen⟩
  sig_scr : Region.Disjoint ⟨s.gpr .r9, p.sigLen⟩ ⟨s.gpr .r10, scratchLen⟩
  stk_sk : (below s.sp 48).Disjoint ⟨s.gpr .r3, p.skLen⟩
  stk_msg : (below s.sp 48).Disjoint ⟨s.gpr .r4, (s.gpr .r5).toNat⟩
  stk_ctx : (below s.sp 48).Disjoint ⟨s.gpr .r6, (s.gpr .r7).toNat⟩
  stk_rnd : (below s.sp 48).Disjoint ⟨s.gpr .r8, p.n⟩
  stk_sig : (below s.sp 48).Disjoint ⟨s.gpr .r9, p.sigLen⟩
  stk_scr : (below s.sp 48).Disjoint ⟨s.gpr .r10, scratchLen⟩
  l_sk : (⟨s.sp + 16, 8⟩ : Region).Disjoint ⟨s.gpr .r3, p.skLen⟩
  l_msg : (⟨s.sp + 16, 8⟩ : Region).Disjoint ⟨s.gpr .r4, (s.gpr .r5).toNat⟩
  l_ctx : (⟨s.sp + 16, 8⟩ : Region).Disjoint ⟨s.gpr .r6, (s.gpr .r7).toNat⟩
  l_rnd : (⟨s.sp + 16, 8⟩ : Region).Disjoint ⟨s.gpr .r8, p.n⟩
  l_sig : (⟨s.sp + 16, 8⟩ : Region).Disjoint ⟨s.gpr .r9, p.sigLen⟩
  l_scr : (⟨s.sp + 16, 8⟩ : Region).Disjoint ⟨s.gpr .r10, scratchLen⟩
  f_sk : (s.gpr .r3).toNat + p.skLen ≤ 2 ^ 64
  f_msg : (s.gpr .r4).toNat + (s.gpr .r5).toNat ≤ 2 ^ 64
  f_ctx : (s.gpr .r6).toNat + (s.gpr .r7).toNat ≤ 2 ^ 64
  f_rnd : (s.gpr .r8).toNat + p.n ≤ 2 ^ 64
  f_sig : (s.gpr .r9).toNat + p.sigLen ≤ 2 ^ 64
  f_scr : (s.gpr .r10).toNat + scratchLen ≤ 2 ^ 64

/-- What `sign` returns and writes, from the entry state `s`. -/
def sgOut (p : Params) (s : State) (m' : Mem) (r : BitVec 32) : Prop :=
  match formatMessage (bytesAt s.mem (s.gpr .r6) (s.gpr .r7).toNat) (bytesAt s.mem (s.gpr .r4) (s.gpr .r5).toNat) with
  | none => r = 2 ∧ bytesAt m' (s.gpr .r9) p.sigLen = bytesAt s.mem (s.gpr .r9) p.sigLen
  | some M' => r = 1 ∧ bytesAt m' (s.gpr .r9) p.sigLen = signInternal p M' (bytesAt s.mem (s.gpr .r3) p.skLen)
      (bytesAt s.mem (s.gpr .r8) p.n)

def sgK (p : Params) : Contract isa where
  pre s := SG p s
  post s s' := sgOut p s s'.mem ((s'.gpr .r3).setWidth 32)
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
    s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧
    s₁.gpr .r10 = s₂.gpr .r10 ∧ s₁.sp = s₂.sp

/-- The formatted message `M′` of the entry state `σ`, for `ctx_len < 256`. -/
abbrev mPrime (σ : State) : List Byte :=
  [0, BitVec.ofNat 8 (σ.gpr .r7).toNat] ++ bytesAt σ.mem (σ.gpr .r6) (σ.gpr .r7).toNat ++
    bytesAt σ.mem (σ.gpr .r4) (σ.gpr .r5).toNat

/-- What the body does, from the entry state `σ`. -/
structure BodyPost (p : Params) (σ s' : State) : Prop where
  abi : abiPreserved σ s'
  ret : (s'.gpr .r3).setWidth 32 = 1
  sig : bytesAt s'.mem (σ.gpr .r9) p.sigLen =
    signInternal p (mPrime σ) (bytesAt σ.mem (σ.gpr .r3) p.skLen) (bytesAt σ.mem (σ.gpr .r8) p.n)

/-! ## The function -/

theorem bytesAt_length' (m : Mem) (a : Addr) (n : Nat) : (bytesAt m a n).length = n := by simp [bytesAt]

theorem fmt_some {ctx M : List Byte} (h : ctx.length ≤ 255) :
    formatMessage ctx M = some ([0, BitVec.ofNat 8 ctx.length] ++ ctx ++ M) := by
  simp only [formatMessage, show ¬ ctx.length > 255 by omega, ite_false]
  simp [toByte]

theorem fmt_none {ctx M : List Byte} (h : 255 < ctx.length) : formatMessage ctx M = none := by
  simp only [formatMessage, h, ite_true]

theorem lsr8_eq (x : BitVec 64) : (x >>> 8 != 0) = decide (256 ≤ x.toNat) := by
  have h : (x >>> 8).toNat = x.toNat / 256 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hx : 256 ≤ x.toNat
  · have : x >>> 8 ≠ 0 := fun e => by rw [e] at h; simp at h; omega
    simp [hx]; exact this
  · have : x >>> 8 = 0 := BitVec.eq_of_toNat_eq (by rw [h]; simp; omega)
    simp [this, hx]

/-- The test of `ctx_len`: `r11 ← ctx_len ≫ 8`, the link register kept. -/
theorem lsr_wp (σ : State) : WP isa (.block [.lsr .d .r11 .r7 8]) σ fun s =>
    Only [.r11] σ s ∧ s.lr = σ.lr ∧ s.gpr .r11 = σ.gpr .r7 >>> 8 :=
  WP.cons (exec_lsr_d (by decide)) (WP.block_nil ⟨Only.ofUpd (Upd.write _ _ _), rfl, (Upd.write _ _ _).gpr⟩)

/-- `sign` from `sgK`'s precondition: its postcondition and the calling
convention, given the body's. -/
theorem signWith_wp {p : Params} {b : Prog isa}
    (hbody : ∀ σ s, SG p σ → (σ.gpr .r7).toNat < 256 → Only [.r11] σ s → s.lr = σ.lr → WP isa b s (BodyPost p σ))
    {σ : State} (hK : SG p σ) :
    WP isa (Impl.SlhDsa.PPC64LE.Shake.signWith b) σ fun s' => abiPreserved σ s' ∧ (sgK p).post σ s' := by
  unfold Impl.SlhDsa.PPC64LE.Shake.signWith
  refine WP.seq (WP.mono (lsr_wp σ) fun s₁ ⟨o₁, l₁, e₁⟩ => ?_)
  have hl : (bytesAt σ.mem (σ.gpr .r6) (σ.gpr .r7).toNat).length = (σ.gpr .r7).toNat := bytesAt_length' _ _ _
  refine WP.ite _ (eval_nonzero s₁ .r11) (fun hc => ?_) (fun hc => ?_)
  · -- `ctx_len ≥ 256`
    rw [e₁, lsr8_eq, decide_eq_true_eq] at hc
    refine WP.cons (exec_li (by decide)) (WP.block_nil ⟨⟨fun r hr => ?_, o₁.sp, l₁⟩, ?_⟩)
    · rw [(Upd.write s₁ .r3 _).other _ (by revert r; decide), o₁.get r (by revert r; decide)]
    · show sgOut p σ (s₁.write .r3 (BitVec.ofNat 64 2)).mem (((s₁.write .r3 (BitVec.ofNat 64 2)).gpr .r3).setWidth 32)
      simp only [sgOut]
      rw [fmt_none (by rw [hl]; omega), (Upd.write s₁ .r3 _).mem, o₁.mem, (Upd.write s₁ .r3 _).gpr]
      exact ⟨rfl, rfl⟩
  · -- `ctx_len < 256`: the body
    rw [e₁, lsr8_eq, decide_eq_false_iff_not] at hc
    refine WP.mono (hbody σ s₁ hK (by omega) o₁ l₁) fun s' h => ⟨h.abi, ?_⟩
    · show sgOut p σ s'.mem ((s'.gpr .r3).setWidth 32)
      simp only [sgOut]
      rw [fmt_some (by rw [hl]; omega), hl]
      exact ⟨h.ret, h.sig⟩

end VG.Proof.SlhDsa.PPC64LE.Sign
