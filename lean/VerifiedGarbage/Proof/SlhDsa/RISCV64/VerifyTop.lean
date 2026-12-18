module

-- separate module: the contract and the length checks, which the body's proofs do not change

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.TopLanes
public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Sz
public import VerifiedGarbage.Proof.SlhDsa.VerifyTopSpec
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Verify
public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval

/-!
# SLH-DSA on RISC-V, `verify`, correct

`verify(pk = a0, msg = a1, msg_len = a2, ctx = a3, ctx_len = a4, sig = a5,
sig_len = a6, scratch = a7)` (`Impl.SlhDsa.RISCV64.Verify.verifyWith`), as
on AArch64 (`Proof/SlhDsa/AArch64/VerifyTop.lean`): `(ctx_len ≫ 8) ∨
(sig_len - sigLen)`; if it is not zero, 0; otherwise the body, which returns
1 if the root the signature gives is `PK.root` and 0 if not (`BodyPost`,
`vOk`): `verifyWith_wp`, against `vgK`, the contract spelled out a fact at a
time, with `W` bytes of stack (`vg_implies`). The values of a run are
functions of its entry state `σ` (`PKs`, `PKr`, `Rv`, `Dv`, `Tv`, `Iv`,
`sigF`, `pkF`, `sigH`), and `vOk σ` is `slh_verify` of its inputs
(`verify_eq`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.VerifyTop

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa (layerTree forsAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar htFold)
open VG.Impl.SlhDsa.RISCV64

/-! ## The contract, as the proof uses it -/

/-- `verifyContract`'s precondition with `W` bytes of stack, a fact at a time. -/
structure VG (p : Params) (W : Nat) (s : State) : Prop where
  sp_al : s.sp.toNat % 16 = 0
  sp : W ≤ s.sp.toNat
  rd : s.rd = [⟨s.gpr .a0, p.pkLen⟩, ⟨s.gpr .a1, (s.gpr .a2).toNat⟩, ⟨s.gpr .a3, (s.gpr .a4).toNat⟩,
    ⟨s.gpr .a5, (s.gpr .a6).toNat⟩]
  wr : s.wr = [⟨s.gpr .a7, 65536⟩]
  pk_scr : Region.Disjoint ⟨s.gpr .a0, p.pkLen⟩ ⟨s.gpr .a7, 65536⟩
  msg_scr : Region.Disjoint ⟨s.gpr .a1, (s.gpr .a2).toNat⟩ ⟨s.gpr .a7, 65536⟩
  ctx_scr : Region.Disjoint ⟨s.gpr .a3, (s.gpr .a4).toNat⟩ ⟨s.gpr .a7, 65536⟩
  sig_scr : Region.Disjoint ⟨s.gpr .a5, (s.gpr .a6).toNat⟩ ⟨s.gpr .a7, 65536⟩
  stk_pk : (below s.sp W).Disjoint ⟨s.gpr .a0, p.pkLen⟩
  stk_msg : (below s.sp W).Disjoint ⟨s.gpr .a1, (s.gpr .a2).toNat⟩
  stk_ctx : (below s.sp W).Disjoint ⟨s.gpr .a3, (s.gpr .a4).toNat⟩
  stk_sig : (below s.sp W).Disjoint ⟨s.gpr .a5, (s.gpr .a6).toNat⟩
  stk_scr : (below s.sp W).Disjoint ⟨s.gpr .a7, 65536⟩
  f_pk : (s.gpr .a0).toNat + p.pkLen ≤ 2 ^ 64
  f_msg : (s.gpr .a1).toNat + (s.gpr .a2).toNat ≤ 2 ^ 64
  f_ctx : (s.gpr .a3).toNat + (s.gpr .a4).toNat ≤ 2 ^ 64
  f_sig : (s.gpr .a5).toNat + (s.gpr .a6).toNat ≤ 2 ^ 64
  f_scr : (s.gpr .a7).toNat + 65536 ≤ 2 ^ 64
  al_scr : (s.gpr .a7).toNat % 8 = 0

/-- The inputs of the entry state `s`. -/
abbrev pkI (p : Params) (s : State) : List Byte := bytesAt s.mem (s.gpr .a0) p.pkLen
abbrev msgI (s : State) : List Byte := bytesAt s.mem (s.gpr .a1) (s.gpr .a2).toNat
abbrev ctxI (s : State) : List Byte := bytesAt s.mem (s.gpr .a3) (s.gpr .a4).toNat
abbrev sigI (s : State) : List Byte := bytesAt s.mem (s.gpr .a5) (s.gpr .a6).toNat

def vgK (p : Params) (W : Nat) : Contract isa where
  pre s := VG p W s
  post s s' := (s'.gpr .a0).setWidth 32 = if verify p (msgI s) (sigI s) (ctxI s) (pkI p s) then 1 else 0
  pub s₁ s₂ := s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧
    s₁.gpr .a3 = s₂.gpr .a3 ∧ s₁.gpr .a4 = s₂.gpr .a4 ∧ s₁.gpr .a5 = s₂.gpr .a5 ∧ s₁.gpr .a6 = s₂.gpr .a6 ∧
    s₁.gpr .a7 = s₂.gpr .a7 ∧ s₁.sp = s₂.sp ∧
    pkI p s₁ = pkI p s₂ ∧ msgI s₁ = msgI s₂ ∧ ctxI s₁ = ctxI s₂ ∧ sigI s₁ = sigI s₂

/-- A state of the precondition. -/
def verifySat (p : Params) : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | .a3 => 0x3000 | .a5 => 0x4000 | .a7 => 0x100000000 | _ => 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.pkLen⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩]
  wr := [⟨0x100000000, scratchWords * 8⟩]

theorem leak_inj : ∀ {a b : List Byte}, leakBytes a = leakBytes b → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [leakBytes, List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, leak_inj h.2]
  | [], _ :: _, h => by simp [leakBytes] at h
  | _ :: _, [], h => by simp [leakBytes] at h

theorem vg_implies1168 {p : Params} (hz : Sz p) :
    (vgK p 1168).Implies (verifyContract p RISCV64.abi 1168) := by
  have hn := hz.n32
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨verifySat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, RISCV64.abi, VG.RISCV64.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, h⟩
  · sig_post [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, RISCV64.abi, VG.RISCV64.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, RISCV64.abi, VG.RISCV64.argRegs] at h
    obtain ⟨hsp, elk, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    have e := leak_inj elk
    obtain ⟨e3, eSig⟩ := List.append_inj e (by simp [bytesAt, h0, h1, h2, h3, h4])
    obtain ⟨e2, eCtx⟩ := List.append_inj e3 (by simp [bytesAt, h0, h1, h2])
    obtain ⟨ePk, eMsg⟩ := List.append_inj e2 (by simp [bytesAt])
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, hsp, ePk, eMsg, eCtx, eSig⟩
  · have hpk : p.pkLen ≤ 64 := by simp only [Params.pkLen]; omega
    sig_pre [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, RISCV64.abi, VG.RISCV64.argRegs, verifySat]
    sig_and_intros
    all_goals first
      | rfl
      | omega
      | (simp only [BitVec.reduceToNat]; omega)
      | (simp only [scratchWords, BitVec.reduceToNat]; omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          BitVec.reduceToNat] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)

theorem vg_implies608 {p : Params} (hz : Sz p) :
    (vgK p 608).Implies (verifyContract p RISCV64.abi 608) := by
  have hn := hz.n32
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨verifySat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, RISCV64.abi, VG.RISCV64.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, h⟩
  · sig_post [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, RISCV64.abi, VG.RISCV64.argRegs]
    exact h
  · sig_pub [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, RISCV64.abi, VG.RISCV64.argRegs] at h
    obtain ⟨hsp, elk, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    have e := leak_inj elk
    obtain ⟨e3, eSig⟩ := List.append_inj e (by simp [bytesAt, h0, h1, h2, h3, h4])
    obtain ⟨e2, eCtx⟩ := List.append_inj e3 (by simp [bytesAt, h0, h1, h2])
    obtain ⟨ePk, eMsg⟩ := List.append_inj e2 (by simp [bytesAt])
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, hsp, ePk, eMsg, eCtx, eSig⟩
  · have hpk : p.pkLen ≤ 64 := by simp only [Params.pkLen]; omega
    sig_pre [Spec.SlhDsa.verifyContract, Spec.SlhDsa.verifySig, RISCV64.abi, VG.RISCV64.argRegs, verifySat]
    sig_and_intros
    all_goals first
      | rfl
      | omega
      | (simp only [BitVec.reduceToNat]; omega)
      | (simp only [scratchWords, BitVec.reduceToNat]; omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          BitVec.reduceToNat] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega)

/-! ## The values of a run, from its entry state `σ` -/

/-- The formatted message `M′` of the entry state `σ`, for `ctx_len < 256`. -/
abbrev mPrime (σ : State) : List Byte :=
  [0, BitVec.ofNat 8 (σ.gpr .a4).toNat] ++ bytesAt σ.mem (σ.gpr .a3) (σ.gpr .a4).toNat ++
    bytesAt σ.mem (σ.gpr .a1) (σ.gpr .a2).toNat

/-- `PK.seed`, `PK.root`, `R`, the digest and its indices. -/
abbrev PKs (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .a0) p.n
abbrev PKr (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .a0 + BitVec.ofNat 64 p.n) p.n
abbrev Rv (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .a5) p.n
abbrev Dv (p : Params) (σ : State) : List Byte := hMsg p (Rv p σ) (PKs p σ) (PKr p σ) (mPrime σ)
abbrev Tv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.1
abbrev Iv (p : Params) (σ : State) : Nat := (splitDigest p (Dv p σ)).2.2

/-- FORS's signature and the public key it gives; the hypertree's signature. -/
abbrev sigF (p : Params) (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .a5 + BitVec.ofNat 64 p.n) p.forsSigLen
abbrev pkF (p : Params) (σ : State) : List Byte :=
  forsPkFromSig p (sigF p σ) (splitDigest p (Dv p σ)).1 (PKs p σ) (forsAdrs (layerTree 0 (Tv p σ)) (Iv p σ))
abbrev sigH (p : Params) (σ : State) : List Byte :=
  bytesAt σ.mem (σ.gpr .a5 + BitVec.ofNat 64 (p.n + p.forsSigLen)) (p.d * p.xmssSigLen)

/-- The root, tree and leaf index before layer `j`. -/
abbrev htV (p : Params) (σ : State) (j : Nat) : List Byte × Nat × Nat :=
  htFold p (pkF p σ) (sigH p σ) (PKs p σ) (Tv p σ) (Iv p σ) j

/-- Whether the signature is valid, as the code computes it. -/
def vOk (p : Params) (σ : State) : Bool := (htV p σ p.d).1 == PKr p σ

/-- What the body does, from the entry state `σ`. -/
structure BodyPost (p : Params) (σ s' : State) : Prop where
  abi : abiPreserved σ s'
  ret : (s'.gpr .a0).setWidth 32 = if vOk p σ then 1 else 0

/-! ## `slh_verify` as the code computes it -/

theorem fmt_some {ctx M : List Byte} (h : ctx.length ≤ 255) :
    formatMessage ctx M = some ([0, BitVec.ofNat 8 ctx.length] ++ ctx ++ M) := by
  simp only [formatMessage, show ¬ ctx.length > 255 by omega, ite_false]
  simp [toByte]

theorem fmt_none {ctx M : List Byte} (h : 255 < ctx.length) : formatMessage ctx M = none := by
  simp only [formatMessage, h, ite_true]

theorem srl8_eq (x : BitVec 64) : (x >>> 8 != 0) = decide (256 ≤ x.toNat) := by
  have h : (x >>> 8).toNat = x.toNat / 256 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hx : 256 ≤ x.toNat
  · have : x >>> 8 ≠ 0 := fun e => by rw [e] at h; simp at h; omega
    simp [hx]; exact this
  · have : x >>> 8 = 0 := BitVec.eq_of_toNat_eq (by rw [h]; simp; omega)
    simp [this, hx]

/-- String `z` of the `c` strings of `n` bytes at `a`. -/
theorem chunk_bytesAt' (m : Mem) (a : Addr) {n z c : Nat} (hz : z < c) :
    chunk (bytesAt m a (c * n)) n z = bytesAt m (a + BitVec.ofNat 64 (n * z)) n := by
  have hl : (chunk (bytesAt m a (c * n)) n z).length = n := by
    simp only [chunk, List.length_take, List.length_drop, bytesAt, List.length_map, List.length_range]
    have : n ≤ c * n - n * z := by
      rw [Nat.mul_comm n z, ← Nat.sub_mul]
      exact Nat.le_mul_of_pos_left n (by omega)
    omega
  apply List.ext_getElem (by rw [hl]; simp [bytesAt])
  intro i h₁ h₂
  simp only [chunk, List.getElem_take, List.getElem_drop, bytesAt, List.getElem_map, List.getElem_range]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bytesAt_take (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) : (bytesAt m a L).take k = bytesAt m a k := by
  apply List.ext_getElem (by simp [bytesAt]; omega)
  intro i h₁ h₂
  simp [bytesAt]

theorem bytesAt_drop (m : Mem) (a : Addr) {k L : Nat} (h : k ≤ L) :
    (bytesAt m a L).drop k = bytesAt m (a + BitVec.ofNat 64 k) (L - k) := by
  have e := Top.bytesAt_add m a k (L - k)
  rw [Nat.add_sub_cancel' h] at e
  rw [e, List.drop_left' (bytesAt_length _ _ _)]

theorem verify_eq {p : Params} (hp : VPar p) {σ : State} (h4 : (σ.gpr .a4).toNat < 256)
    (hsl : (σ.gpr .a6).toNat = p.sigLen) :
    verify p (msgI σ) (sigI σ) (ctxI σ) (pkI p σ) = vOk p σ := by
  have hsg := hp.sigLen
  have hpk := hp.pk
  unfold verify
  rw [fmt_some (by rw [bytesAt_length]; omega)]
  dsimp only
  rw [bytesAt_length, X86_64.VerifyTop.verifyInternal_eq hp _ _ _ (by rw [bytesAt_length, hsl])]
  dsimp only [sigI]
  rw [hsl, bytesAt_take _ _ (show p.n ≤ p.sigLen by omega), bytesAt_drop _ _ (show p.n ≤ p.sigLen by omega),
    bytesAt_take _ _ (show p.forsSigLen ≤ p.sigLen - p.n by omega),
    bytesAt_drop _ _ (show p.n + p.forsSigLen ≤ p.sigLen by omega),
    show p.sigLen - (p.n + p.forsSigLen) = p.d * p.xmssSigLen by omega]
  dsimp only [pkI]
  rw [hpk, chunk_bytesAt' _ _ (show 0 < 2 by decide), chunk_bytesAt' _ _ (show 1 < 2 by decide),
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
  [.shift .srl .d .t0 .a4 8] ++ movV .t2 p.sigLen ++ [.sub .t2 .a6 .t2, .logic .or .t0 .t0 .t2]

theorem chk_wp {p : Params} (hsl : p.sigLen < 2 ^ 31) (σ : State) :
    WP isa (.block (chkCode p)) σ fun s =>
      Only [.t0, .t2] σ s ∧ s.gpr .t0 = (σ.gpr .a4 >>> 8 ||| (σ.gpr .a6 - BitVec.ofNat 64 p.sigLen)) := by
  show WP isa (.block (.shift .srl .d .t0 .a4 8 :: (movV .t2 p.sigLen ++ [.sub .t2 .a6 .t2, .logic .or .t0 .t0 .t2])))
    σ _
  refine wp_srl (by decide) fun s₁ u₁ => ?_
  rw [← List.append_nil [Instr.sub .t2 .a6 .t2, .logic .or .t0 .t0 .t2]]
  refine movV_ok hsl fun s₂ o₂ e₂ => ?_
  simp only [List.cons_append, List.nil_append]
  refine wp_sub fun s₃ u₃ => wp_or fun s₄ u₄ => WP.block_nil ⟨?_, ?_⟩
  · exact ((((upd_only u₁).trans o₂).trans (upd_only u₃)).trans (upd_only u₄)).mono (by simp)
  · rw [u₄.gpr, u₃.other _ (by decide), u₃.gpr, e₂, o₂.get .t0 (by decide), u₁.gpr, o₂.get .a6 (by decide),
      u₁.other _ (by decide)]

/-- `verify` with the body `b`, from `vgK`'s precondition: its postcondition
and the calling convention, given the body's. -/
theorem verifyWith_wp {p : Params} (hp : VPar p) {W : Nat} {b : Prog isa}
    (hbody : ∀ σ s, VG p W σ → (σ.gpr .a4).toNat < 256 → (σ.gpr .a6).toNat = p.sigLen →
      Only [.t0, .t2] σ s → WP isa b s (BodyPost p σ))
    {σ : State} (hK : VG p W σ) :
    WP isa (Verify.verifyWith p b) σ fun s' => abiPreserved σ s' ∧ (vgK p W).post σ s' := by
  have hsl : p.sigLen < 2 ^ 31 := by
    rcases hp.n with e | e | e <;> have := hp.sigLt <;> omega
  unfold Verify.verifyWith
  refine WP.seq (WP.mono (chk_wp hsl σ) fun s₄ ⟨o, e⟩ => ?_)
  have hl : (bytesAt σ.mem (σ.gpr .a3) (σ.gpr .a4).toNat).length = (σ.gpr .a4).toNat := bytesAt_length _ _ _
  refine WP.ite _ (eval_nonzero _ .t0) (fun hc => ?_) (fun hc => ?_)
  · -- `ctx_len ≥ 256` or `sig_len ≠ sigLen`: 0
    rw [e, or_eq_zero, srl8_eq, sub_ne_zero] at hc
    refine wp_li (imm := 0) (by decide) fun s₅ u₅ => WP.block_nil ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
    · rw [u₅.other r (by revert r; decide), o.get r (by revert r; decide)]
    · rw [u₅.sp, o.sp]
    · rw [u₅.other _ (by decide), o.get _ (by decide)]
    · show (s₅.gpr .a0).setWidth 32 = _
      have hv : verify p (msgI σ) (sigI σ) (ctxI σ) (pkI p σ) = false := by
        by_cases h4 : (σ.gpr .a4).toNat < 256
        · have h6 : σ.gpr .a6 ≠ BitVec.ofNat 64 p.sigLen := by
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hc; exact hc.resolve_left (by omega)
          have h6' : (σ.gpr .a6).toNat ≠ p.sigLen := fun h => h6 (by
            apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          unfold verify
          rw [fmt_some (by rw [hl]; omega)]
          simp only [verifyInternal, sigI, bytesAt_length, ne_eq, h6', not_false_eq_true, ite_true]
        · unfold verify
          rw [fmt_none (by rw [hl]; omega)]
      rw [hv, u₅.gpr]; rfl
  · rw [e, or_eq_zero, srl8_eq, sub_ne_zero] at hc
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not] at hc
    have h6 : (σ.gpr .a6).toNat = p.sigLen := by rw [hc.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine WP.mono (hbody σ s₄ hK (by omega) h6 o) fun s' h => ⟨h.abi, ?_⟩
    show (s'.gpr .a0).setWidth 32 = _
    rw [verify_eq hp (by omega) h6]; exact h.ret

end VG.Proof.SlhDsa.RISCV64.VerifyTop
