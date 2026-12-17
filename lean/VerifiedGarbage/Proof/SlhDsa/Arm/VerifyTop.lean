module

-- separate module: the contract and the tests of the lengths, which the body's proofs do not change

public import VerifiedGarbage.Proof.SlhDsa.Arm.SignPro
public import VerifiedGarbage.Proof.SlhDsa.VerifyTopSpec
public import VerifiedGarbage.Impl.SlhDsa.Arm.Verify
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on ARMv7, `verify`: the contract and the tests of the lengths

`verify(pk = r0, msg = r1, msg_len = r2, ctx = r3, ctx_len = [sp],
sig = [sp, #4], sig_len = [sp, #8], scratch = [sp, #12])`
(`Impl.SlhDsa.Arm.Verify.verifyWith`): `ctx_len ≫ 8` and
`sig_len - sigLen` tested, through `r12`; if either is not zero, 0;
otherwise the body, which returns 1 if the root the signature gives is
`PK.root` and 0 if not (`BodyPost`, `vOk`): `verifyWith_wp`, for any body,
against `vgK`, the contract spelled out a fact at a time (`VG`). The values
of a run are functions of its entry state `σ` (`PKs`, `PKr`, `Rv`, `Dv`,
`Tv`, `Iv`, `sigF`, `pkF`, `sigH`, `htV`), and `vOk σ` is `slh_verify` of
its inputs (`verify_eq`). As AArch64's (`Proof/SlhDsa/AArch64/VerifyTop.lean`);
the SHAKE and SHA2 parameter sets share it (the body is generic over the
digest's hash).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyTop

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa (layerTree forsAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar htFold)
open VG.Proof.SlhDsa.Arm (at' scratchLen)
open VG.Proof.SlhDsa.Arm.Sign (msgA msgL ctxA ctxL scrB SCR ARGS STK mPrime ret32 Only12)
open VG.Proof.SlhDsa.Arm.Blocks

/-! ## The arguments of the entry state -/

/-- `pk`, `sig` and `sig_len` of the entry state `σ` (the last two on the stack). -/
abbrev pkA (σ : State) : Addr := State.addr (σ.gpr .r0)
abbrev sigV (σ : State) : BitVec 32 := stackArg σ 1
abbrev sigA (σ : State) : Addr := State.addr (sigV σ)
abbrev sigL (σ : State) : Nat := (stackArg σ 2).toNat

/-- The regions of the public key and the signature. -/
abbrev PK (p : Params) (σ : State) : Region := ⟨pkA σ, p.pkLen⟩
abbrev SIGV (σ : State) : Region := ⟨sigA σ, sigL σ⟩

/-! ## The contract, as the proof uses it -/

/-- `verifyContract`'s precondition with 16 bytes of stack, a fact at a time. -/
structure VG (p : Params) (s : State) : Prop where
  sp : 16 ≤ s.sp.toNat
  spf : s.sp.toNat + 16 ≤ 2 ^ 32
  rd : s.rd = [PK p s, ⟨msgA s, msgL s⟩, ⟨ctxA s, ctxL s⟩, SIGV s, ARGS s]
  wr : s.wr = [SCR s]
  pk_scr : Region.Disjoint (PK p s) (SCR s)
  msg_scr : Region.Disjoint ⟨msgA s, msgL s⟩ (SCR s)
  ctx_scr : Region.Disjoint ⟨ctxA s, ctxL s⟩ (SCR s)
  sig_scr : Region.Disjoint (SIGV s) (SCR s)
  scr_args : Region.Disjoint (SCR s) (ARGS s)
  stk_pk : (STK s).Disjoint (PK p s)
  stk_msg : (STK s).Disjoint ⟨msgA s, msgL s⟩
  stk_ctx : (STK s).Disjoint ⟨ctxA s, ctxL s⟩
  stk_sig : (STK s).Disjoint (SIGV s)
  stk_scr : (STK s).Disjoint (SCR s)
  stk_args : (STK s).Disjoint (ARGS s)
  f_pk : (s.gpr .r0).toNat + p.pkLen ≤ 2 ^ 32
  f_msg : (s.gpr .r1).toNat + msgL s ≤ 2 ^ 32
  f_ctx : (s.gpr .r3).toNat + ctxL s ≤ 2 ^ 32
  f_sig : (sigV s).toNat + sigL s ≤ 2 ^ 32
  f_scr : (scrB s).toNat + scratchLen ≤ 2 ^ 32

/-- The inputs of the entry state `s`. -/
abbrev pkI (p : Params) (s : State) : List Byte := bytesAt s.mem (pkA s) p.pkLen
abbrev msgI (s : State) : List Byte := bytesAt s.mem (msgA s) (msgL s)
abbrev ctxI (s : State) : List Byte := bytesAt s.mem (ctxA s) (ctxL s)
abbrev sigI (s : State) : List Byte := bytesAt s.mem (sigA s) (sigL s)

def vgK (p : Params) : Contract isa where
  pre s := VG p s
  post s s' := ret32 s' = if verify p (msgI s) (sigI s) (ctxI s) (pkI p s) then 1 else 0
  pub s₁ s₂ := Sign.PubE s₁ s₂ ∧ pkI p s₁ = pkI p s₂ ∧ msgI s₁ = msgI s₂ ∧ ctxI s₁ = ctxI s₂ ∧ sigI s₁ = sigI s₂

/-! ## The values of a run, from its entry state `σ` -/

/-- `PK.seed`, `PK.root`, `R`, the digest and its indices. -/
abbrev PKs (p : Params) (σ : State) : List Byte := bytesAt σ.mem (pkA σ) p.n
abbrev PKr (p : Params) (σ : State) : List Byte := bytesAt σ.mem (pkA σ + BitVec.ofNat 64 p.n) p.n
abbrev Rv (p : Params) (σ : State) : List Byte := bytesAt σ.mem (sigA σ) p.n
abbrev Dv (p : Params) (σ : State) : List Byte := hMsg p (Rv p σ) (PKs p σ) (PKr p σ) (mPrime σ)
abbrev Tv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.1
abbrev Iv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.2

/-- FORS's signature and the public key it gives; the hypertree's signature. -/
abbrev sigF (p : Params) (σ : State) : List Byte := bytesAt σ.mem (sigA σ + BitVec.ofNat 64 p.n) p.forsSigLen
abbrev pkF (p : Params) (σ : State) : List Byte :=
  forsPkFromSig p (sigF p σ) (splitDigest p (Dv p σ)).1 (PKs p σ) (forsAdrs (layerTree 0 (Tv p σ)) (Iv p σ))
abbrev sigH (p : Params) (σ : State) : List Byte :=
  bytesAt σ.mem (sigA σ + BitVec.ofNat 64 (p.n + p.forsSigLen)) (p.d * p.xmssSigLen)

/-- The root, tree and leaf index before layer `j`. -/
abbrev htV (p : Params) (σ : State) (j : Nat) : List Byte × Nat × Nat :=
  htFold p (pkF p σ) (sigH p σ) (PKs p σ) (Tv p σ) (Iv p σ) j

/-- Whether the signature is valid, as the code computes it. -/
def vOk (p : Params) (σ : State) : Bool := (htV p σ p.d).1 == PKr p σ

/-- What the body does, from the entry state `σ`. -/
structure BodyPost (p : Params) (σ s' : State) : Prop where
  abi : abiPreserved σ s'
  ret : s'.gpr .r0 = if vOk p σ then 1 else 0

/-! ## `slh_verify` as the code computes it -/

theorem bytesAt_len (m : Mem) (a : Addr) (k : Nat) : (bytesAt m a k).length = k := by simp [bytesAt]

theorem bytesAt_take (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  have e := Top.bytesAt_add m a k (L - k)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, List.take_left' (bytesAt_len _ _ _)]

theorem bytesAt_drop (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) :
    (bytesAt m a L).drop k = bytesAt m (a + BitVec.ofNat 64 k) (L - k) := by
  have e := Top.bytesAt_add m a k (L - k)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, List.drop_left' (bytesAt_len _ _ _)]

theorem verify_eq {p : Params} (hp : VPar p) {σ : State} (h4 : ctxL σ < 256) (hsl : sigL σ = p.sigLen) :
    verify p (msgI σ) (sigI σ) (ctxI σ) (pkI p σ) = vOk p σ := by
  have hsg := hp.sigLen
  have hpk := hp.pk
  unfold verify
  rw [Sign.fmt_some (by rw [bytesAt_len]; omega_using [h4])]
  dsimp only
  rw [bytesAt_len, X86_64.VerifyTop.verifyInternal_eq hp _ _ _ (by rw [bytesAt_len, hsl])]
  dsimp only [sigI]
  rw [hsl, bytesAt_take _ _ (show p.n ≤ p.sigLen by omega_using [hsg]),
    bytesAt_drop _ _ (show p.n ≤ p.sigLen by omega_using [hsg]),
    bytesAt_take _ _ (show p.forsSigLen ≤ p.sigLen - p.n by omega_using [hsg]),
    bytesAt_drop _ _ (show p.n + p.forsSigLen ≤ p.sigLen by omega_using [hsg]),
    show p.sigLen - (p.n + p.forsSigLen) = p.d * p.xmssSigLen by omega_using [hsg]]
  dsimp only [pkI]
  rw [hpk, Sign.chunk_bytesAt _ _ (show 0 < 2 by decide), Sign.chunk_bytesAt _ _ (show 1 < 2 by decide),
    Nat.mul_zero, Nat.mul_one, BitVec.add_zero]
  rfl

/-! ## The tests of the lengths -/

theorem argAddr {p : Params} {σ : State} (hK : VG p σ) {i : Nat} (hi : i < 4) :
    stackArgAddr σ i = at' σ.sp (4 * i) := addr_at' (by have := hK.spf; omega_using [this, hi])

theorem args_contains {p : Params} {σ : State} (hK : VG p σ) {i : Nat} (hi : i < 4) :
    (ARGS σ).Contains (stackArgAddr σ i) 4 := by
  rw [Sign.args_eq, argAddr hK hi]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])

theorem args_in {p : Params} {σ : State} (hK : VG p σ) {t : State} (hrd : t.rd = σ.rd) {i : Nat} (hi : i < 4) :
    InRegions (t.rd ++ t.wr) (stackArgAddr σ i) 4 :=
  ⟨_, List.mem_append_left _ (by rw [hrd, hK.rd]; simp), args_contains hK hi⟩

/-- A stack argument, past writes apart from the stack arguments. -/
theorem arg_frame {p : Params} {σ : State} (hK : VG p σ) {rs : List Region} {m : Mem} (hf : Frame rs σ.mem m)
    (hd : ∀ r ∈ rs, (ARGS σ).Disjoint r) {i : Nat} (hi : i < 4) : m.readW (stackArgAddr σ i) 32 = stackArg σ i :=
  hf.readW (args_contains hK hi) hd (by decide)

/-- The first test: `ctx_len ≫ 8` against 0, through `r12`. -/
theorem chk1_ok {p : Params} {σ : State} (hK : VG p σ) :
    WP isa (.block [.ldrSp .r12 0, .mov .r12 (.shifted .r12 .lsr 8), .cmp .r12 (.imm 0)]) σ fun s =>
      Only12 σ s ∧ s.z = decide (ctxL σ < 256) := by
  refine Sign.wp_ldrSp (a := stackArgAddr σ 0) (by decide) rfl (args_in hK rfl (by decide)) fun s₁ u₁ => ?_
  refine wp_mov (eval_lsr ⟨by decide, by decide⟩) fun s₂ u₂ => wp_cmp (eval_imm (by decide)) fun s₃ g₃ f₃ => ?_
  refine WP.block_nil ⟨⟨fun r hr => by rw [g₃, u₂.other r hr, u₁.other r hr], by rw [f₃.sp, u₂.sp, u₁.sp],
    by rw [f₃.mem, u₂.mem, u₁.mem], by rw [f₃.rd, u₂.rd, u₁.rd], by rw [f₃.wr, u₂.wr, u₁.wr]⟩, ?_⟩
  rw [f₃.z, u₂.gpr, u₁.gpr, Sign.lsr8_eq _ _ rfl]
  rfl

theorem sub_beq (x : BitVec 32) {L : Nat} (hL : L < 2 ^ 32) :
    (x - BitVec.ofNat 32 L - 0 == 0) = decide (x.toNat = L) := by
  have e0 : x - BitVec.ofNat 32 L - 0 = x - BitVec.ofNat 32 L := by simp
  rw [e0, sub_beq_zero]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro e; rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]

/-- The second test: `sig_len - sigLen` against 0, through `r12`. -/
theorem chk2_ok {p : Params} (hsl : p.sigLen < 2 ^ 32) {σ s : State} (hK : VG p σ) (hs : Only12 σ s) :
    WP isa (.block (([.ldrSp .r12 8] : List Instr) ++ Impl.SlhDsa.Arm.subChunks .r12 p.sigLen ++ ([.cmp .r12 (.imm 0)] : List Instr))) s
      fun s' => Only12 σ s' ∧ s'.z = decide (sigL σ = p.sigLen) := by
  refine Sign.wp_ldrSp (a := stackArgAddr σ 2) (by decide) (by rw [hs.sp]; rfl) (args_in hK hs.rd (by decide))
    fun s₁ u₁ => subChunks_ok hsl fun s₂ u₂ => wp_cmp (eval_imm (by decide)) fun s₃ g₃ f₃ => ?_
  refine WP.block_nil ⟨⟨fun r hr => by rw [g₃, u₂.other r hr, u₁.other r hr, hs.gpr r hr],
    by rw [f₃.sp, u₂.sp, u₁.sp, hs.sp], by rw [f₃.mem, u₂.mem, u₁.mem, hs.mem], by rw [f₃.rd, u₂.rd, u₁.rd, hs.rd],
    by rw [f₃.wr, u₂.wr, u₁.wr, hs.wr]⟩, ?_⟩
  rw [f₃.z, u₂.gpr, u₁.gpr, hs.mem, sub_beq _ hsl]
  rfl

/-- The result 0, from the state after a test. -/
theorem ret0_ok {σ s : State} (hs : Only12 σ s) :
    WP isa (.block [.mov .r0 (.imm 0)]) s fun s' => abiPreserved σ s' ∧ s'.gpr .r0 = 0 := by
  refine wp_mov (eval_imm (by decide)) fun s₂ u₂ => WP.block_nil ⟨⟨fun r hr => ?_, by rw [u₂.sp, hs.sp]⟩, u₂.gpr⟩
  have h0 : r ≠ .r0 := by rintro rfl; revert hr; decide
  have h12 : r ≠ .r12 := by rintro rfl; revert hr; decide
  rw [u₂.other r h0, hs.gpr r h12]

/-- `verify` with the body `b`, from `vgK`'s precondition: its postcondition
and the calling convention, given the body's. -/
theorem verifyWith_wp {p : Params} (hp : VPar p) {b : Prog isa}
    (hbody : ∀ σ s, VG p σ → ctxL σ < 256 → sigL σ = p.sigLen → Only12 σ s → WP isa b s (BodyPost p σ))
    {σ : State} (hK : VG p σ) :
    WP isa (Impl.SlhDsa.Arm.Verify.verifyWith p b) σ fun s' => abiPreserved σ s' ∧ (vgK p).post σ s' := by
  have hsl := hp.sigLt
  have hl : (bytesAt σ.mem (ctxA σ) (ctxL σ)).length = ctxL σ := bytesAt_len _ _ _
  unfold Impl.SlhDsa.Arm.Verify.verifyWith
  refine WP.seq (WP.mono (chk1_ok hK) fun s₁ ⟨o₁, z₁⟩ => ?_)
  refine WP.ite (!s₁.z) rfl (fun hc => ?_) (fun hc => ?_)
  · -- `ctx_len ≥ 256`
    have hc' : ¬ ctxL σ < 256 := by intro h; rw [z₁, decide_eq_true h] at hc; cases hc
    refine WP.mono (ret0_ok o₁) fun s' ⟨ha, hr⟩ => ⟨ha, ?_⟩
    show ret32 s' = _
    have hv : verify p (msgI σ) (sigI σ) (ctxI σ) (pkI p σ) = false := by
      unfold verify; rw [Sign.fmt_none (by rw [hl]; omega_using [hc'])]
    rw [hv, Sign.ret32_eq, hr]; rfl
  · have hc' : ctxL σ < 256 := by
      by_contra h; rw [z₁, decide_eq_false h] at hc; cases hc
    refine WP.seq (WP.mono (chk2_ok (by omega_using [hsl]) hK o₁) fun s₂ ⟨o₂, z₂⟩ => ?_)
    refine WP.ite (!s₂.z) rfl (fun hc2 => ?_) (fun hc2 => ?_)
    · -- `sig_len ≠ sigLen`
      have h6 : sigL σ ≠ p.sigLen := by intro h; rw [z₂, decide_eq_true h] at hc2; cases hc2
      refine WP.mono (ret0_ok o₂) fun s' ⟨ha, hr⟩ => ⟨ha, ?_⟩
      show ret32 s' = _
      have hv : verify p (msgI σ) (sigI σ) (ctxI σ) (pkI p σ) = false := by
        unfold verify
        rw [Sign.fmt_some (by rw [hl]; omega_using [hc'])]
        simp only [verifyInternal, sigI, bytesAt_len, ne_eq, h6, not_false_eq_true, ite_true]
      rw [hv, Sign.ret32_eq, hr]; rfl
    · have h6 : sigL σ = p.sigLen := by
        by_contra h; rw [z₂, decide_eq_false h] at hc2; cases hc2
      refine WP.mono (hbody σ s₂ hK hc' h6 o₂) fun s' h => ⟨h.abi, ?_⟩
      show ret32 s' = _
      rw [verify_eq hp hc' h6, Sign.ret32_eq]; exact h.ret

end VG.Proof.SlhDsa.Arm.VerifyTop
