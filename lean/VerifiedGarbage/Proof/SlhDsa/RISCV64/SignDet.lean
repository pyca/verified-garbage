module

-- separate module: deterministic signing, which only its registration file uses

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.SignSha2
import VerifiedGarbage.Proof.Framework.RISCV64.ScrubCall
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
import VerifiedGarbage.Proof.Framework.RISCV64.RelBlock
import VerifiedGarbage.Proof.Framework.RISCV64.CallRa
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Lit
import VerifiedGarbage.Proof.Sha3.RISCV64.Stream.Lit
import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Lit
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Thash4Sha2Lit
meta import VerifiedGarbage.Proof.Sha3.RISCV64.Stream.Lit
meta import VerifiedGarbage.Proof.Sha256.RISCV64.Compress
meta import VerifiedGarbage.Impl.SlhDsa.RISCV64.Fn
meta import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks

/-!
# SLH-DSA on RISC-V: deterministic signing

`vg_slhdsa_*_sign_deterministic(sk = a0, msg = a1, msg_len = a2, ctx = a3,
ctx_len = a4, sig = a5, scratch = a6)` (`Impl.SlhDsa.RISCV64.Fn.signDetBody`)
saves `ra` in a frame of 16 bytes and calls signing, any code `body` that
meets `signContract` with `W` bytes of stack, with `sig` and `scratch` in
`a6` and `a7` and `addrnd = a5 = sk + 2n`, the private key's `PK.seed`
(`signDet_verified`), as on AArch64 (`Proof/SlhDsa/AArch64/SignDet.lean`).
The callee runs with the permissions of its contract (`rdOf`, `wrOf`): the
private key, the message, the context and `PK.seed` read only, the signature
and the scratch writable. Its leak is its caller's, as `PK.seed` is the
private key's bytes `2n` to `3n - 1` (`skPkSeed`). Then the functions as
emitted, calling signing as emitted, with their cleanup
(`signDet128s_scrubbed`, …).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.SignDet

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa.RISCV64.Sign (SG sgOut)
open VG.Impl.SlhDsa.RISCV64.Fn (signDetArgs signDetBody)

/-! ## The contracts, as the proof uses them -/

/-- `signDeterministicContract`'s precondition with `W + 16` bytes of stack, a fact at a time. -/
structure DG (p : Params) (W : Nat) (s : State) : Prop where
  sp_al : s.sp.toNat % 16 = 0
  sp : W + 16 ≤ s.sp.toNat
  rd : s.rd = [⟨s.gpr .a0, p.skLen⟩, ⟨s.gpr .a1, (s.gpr .a2).toNat⟩, ⟨s.gpr .a3, (s.gpr .a4).toNat⟩]
  wr : s.wr = [⟨s.gpr .a5, p.sigLen⟩, ⟨s.gpr .a6, 65536⟩]
  sk_sig : Region.Disjoint ⟨s.gpr .a0, p.skLen⟩ ⟨s.gpr .a5, p.sigLen⟩
  sk_scr : Region.Disjoint ⟨s.gpr .a0, p.skLen⟩ ⟨s.gpr .a6, 65536⟩
  msg_sig : Region.Disjoint ⟨s.gpr .a1, (s.gpr .a2).toNat⟩ ⟨s.gpr .a5, p.sigLen⟩
  msg_scr : Region.Disjoint ⟨s.gpr .a1, (s.gpr .a2).toNat⟩ ⟨s.gpr .a6, 65536⟩
  ctx_sig : Region.Disjoint ⟨s.gpr .a3, (s.gpr .a4).toNat⟩ ⟨s.gpr .a5, p.sigLen⟩
  ctx_scr : Region.Disjoint ⟨s.gpr .a3, (s.gpr .a4).toNat⟩ ⟨s.gpr .a6, 65536⟩
  sig_scr : Region.Disjoint ⟨s.gpr .a5, p.sigLen⟩ ⟨s.gpr .a6, 65536⟩
  stk_sk : (below s.sp (W + 16)).Disjoint ⟨s.gpr .a0, p.skLen⟩
  stk_msg : (below s.sp (W + 16)).Disjoint ⟨s.gpr .a1, (s.gpr .a2).toNat⟩
  stk_ctx : (below s.sp (W + 16)).Disjoint ⟨s.gpr .a3, (s.gpr .a4).toNat⟩
  stk_sig : (below s.sp (W + 16)).Disjoint ⟨s.gpr .a5, p.sigLen⟩
  stk_scr : (below s.sp (W + 16)).Disjoint ⟨s.gpr .a6, 65536⟩
  f_sk : (s.gpr .a0).toNat + p.skLen ≤ 2 ^ 64
  f_msg : (s.gpr .a1).toNat + (s.gpr .a2).toNat ≤ 2 ^ 64
  f_ctx : (s.gpr .a3).toNat + (s.gpr .a4).toNat ≤ 2 ^ 64
  f_sig : (s.gpr .a5).toNat + p.sigLen ≤ 2 ^ 64
  f_scr : (s.gpr .a6).toNat + 65536 ≤ 2 ^ 64
  al_scr : (s.gpr .a6).toNat % 8 = 0

/-- The deterministic signature of the arguments of `s` into the memory `m'`, and the result `r`. -/
def dgOut (p : Params) (s : State) (m' : Mem) (r : BitVec 32) : Prop :=
  match formatMessage (bytesAt s.mem (s.gpr .a3) (s.gpr .a4).toNat) (bytesAt s.mem (s.gpr .a1) (s.gpr .a2).toNat) with
  | none => r = 2 ∧ bytesAt m' (s.gpr .a5) p.sigLen = bytesAt s.mem (s.gpr .a5) p.sigLen
  | some M' => r = 1 ∧ bytesAt m' (s.gpr .a5) p.sigLen = signInternal p M' (bytesAt s.mem (s.gpr .a0) p.skLen)
      (skPkSeed p (bytesAt s.mem (s.gpr .a0) p.skLen))

/-- What a run may leak. -/
def dgLeak (p : Params) (s : State) : List Nat :=
  signMessageLeak p (bytesAt s.mem (s.gpr .a0) p.skLen) (bytesAt s.mem (s.gpr .a1) (s.gpr .a2).toNat)
    (bytesAt s.mem (s.gpr .a3) (s.gpr .a4).toNat) (skPkSeed p (bytesAt s.mem (s.gpr .a0) p.skLen))

def dgK (p : Params) (W : Nat) : Contract isa where
  pre s := DG p W s
  post s s' := dgOut p s s'.mem ((s'.gpr .a0).setWidth 32)
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ dgLeak p s₁ = dgLeak p s₂ ∧ s₁.gpr .a0 = s₂.gpr .a0 ∧
    s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧ s₁.gpr .a3 = s₂.gpr .a3 ∧ s₁.gpr .a4 = s₂.gpr .a4 ∧
    s₁.gpr .a5 = s₂.gpr .a5 ∧ s₁.gpr .a6 = s₂.gpr .a6

/-- What signing may leak. -/
def sgLeak (p : Params) (s : State) : List Nat :=
  signMessageLeak p (bytesAt s.mem (s.gpr .a0) p.skLen) (bytesAt s.mem (s.gpr .a1) (s.gpr .a2).toNat)
    (bytesAt s.mem (s.gpr .a3) (s.gpr .a4).toNat) (bytesAt s.mem (s.gpr .a5) p.n)

/-- `signContract` with `W` bytes of stack and `signDeterministicContract`
with `W + 16`, as the proof uses them. -/
structure Conv (p : Params) (W : Nat) : Prop where
  dg : (dgK p W).Implies (signDeterministicContract p RISCV64.abi (W + 16))
  pre : ∀ s, SG p W s → (signContract p RISCV64.abi W).pre s
  post : ∀ s s', (signContract p RISCV64.abi W).post s s' → sgOut p s s'.mem ((s'.gpr .a0).setWidth 32)
  pub : ∀ s₁ s₂, s₁.sp = s₂.sp → sgLeak p s₁ = sgLeak p s₂ → s₁.gpr .a0 = s₂.gpr .a0 → s₁.gpr .a1 = s₂.gpr .a1 →
    s₁.gpr .a2 = s₂.gpr .a2 → s₁.gpr .a3 = s₂.gpr .a3 → s₁.gpr .a4 = s₂.gpr .a4 → s₁.gpr .a5 = s₂.gpr .a5 →
    s₁.gpr .a6 = s₂.gpr .a6 → s₁.gpr .a7 = s₂.gpr .a7 → (signContract p RISCV64.abi W).pub s₁ s₂

/-- A state of `signDeterministicContract`'s precondition. -/
def dgSat (p : Params) : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | .a3 => 0x3000 | .a5 => 0x100000 | .a6 => 0x100000000 | _ => 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩]
  wr := [⟨0x100000, p.sigLen⟩, ⟨0x100000000, scratchWords * 8⟩]

theorem conv1168 {p : Params} (hsk : p.skLen ≤ 128) (hsl : p.sigLen < 2 ^ 20) : Conv p 1168 := by
  refine ⟨⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨dgSat p, ?_⟩⟩, fun s hs => ?_,
    fun s s' h => ?_, fun s₁ s₂ hsp hl h0 h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, RISCV64.abi,
      VG.RISCV64.argRegs] at h
    sig_split h
    rename_i a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, h⟩
  · sig_post [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, RISCV64.abi,
      VG.RISCV64.argRegs]
    exact h
  · sig_pub_keep [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, RISCV64.abi,
      VG.RISCV64.argRegs] at h
    exact h
  · sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, RISCV64.abi,
      VG.RISCV64.argRegs, dgSat]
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
  · sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs]
    sig_and_intros
    exacts [hs.sp_al, hs.sp, hs.rd, hs.wr, hs.sk_sig, hs.sk_scr, hs.msg_sig, hs.msg_scr, hs.ctx_sig, hs.ctx_scr,
      hs.rnd_sig, hs.rnd_scr, hs.sig_scr, hs.stk_sk, hs.stk_msg, hs.stk_ctx, hs.stk_rnd, hs.stk_sig, hs.stk_scr,
      hs.f_sk, hs.f_msg, hs.f_ctx, hs.f_rnd, hs.f_sig, hs.f_scr, hs.al_scr]
  · sig_post [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs] at h
    exact h
  · sig_pub [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs]
    exact ⟨hsp, hl, h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem conv608 {p : Params} (hsk : p.skLen ≤ 128) (hsl : p.sigLen < 2 ^ 20) : Conv p 608 := by
  refine ⟨⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨dgSat p, ?_⟩⟩, fun s hs => ?_,
    fun s s' h => ?_, fun s₁ s₂ hsp hl h0 h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, RISCV64.abi,
      VG.RISCV64.argRegs] at h
    sig_split h
    rename_i a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, h⟩
  · sig_post [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, RISCV64.abi,
      VG.RISCV64.argRegs]
    exact h
  · sig_pub_keep [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, RISCV64.abi,
      VG.RISCV64.argRegs] at h
    exact h
  · sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, RISCV64.abi,
      VG.RISCV64.argRegs, dgSat]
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
  · sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs]
    sig_and_intros
    exacts [hs.sp_al, hs.sp, hs.rd, hs.wr, hs.sk_sig, hs.sk_scr, hs.msg_sig, hs.msg_scr, hs.ctx_sig, hs.ctx_scr,
      hs.rnd_sig, hs.rnd_scr, hs.sig_scr, hs.stk_sk, hs.stk_msg, hs.stk_ctx, hs.stk_rnd, hs.stk_sig, hs.stk_scr,
      hs.f_sk, hs.f_msg, hs.f_ctx, hs.f_rnd, hs.f_sig, hs.f_scr, hs.al_scr]
  · sig_post [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs] at h
    exact h
  · sig_pub [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, RISCV64.abi, VG.RISCV64.argRegs]
    exact ⟨hsp, hl, h0, h1, h2, h3, h4, h5, h6, h7⟩

/-! ## The arguments of the call -/

/-- The state after `signDetArgs`, from the state `σ` the frame's body starts in. -/
structure Blk (p : Params) (σ w : State) : Prop where
  gpr : ∀ r, r ∉ [Reg.a5, .a6, .a7] → w.gpr r = σ.gpr r
  a5 : w.gpr .a5 = σ.gpr .a0 + BitVec.ofNat 64 (2 * p.n)
  a6 : w.gpr .a6 = σ.gpr .a5
  a7 : w.gpr .a7 = σ.gpr .a6
  mem : w.mem = σ.mem
  rd : w.rd = σ.rd
  wr : w.wr = σ.wr
  sp : w.sp = σ.sp

theorem blk_ok {p : Params} (hn : p.n ≤ 32) (σ : State) : WP isa (.block (signDetArgs p)) σ (Blk p σ) := by
  have e : (2 * (p.n : Int)) = ((2 * p.n : Nat) : Int) := by push_cast; rfl
  unfold signDetArgs
  rw [e]
  refine wp_mv fun s₁ u₁ => wp_mv fun s₂ u₂ => wp_addi (imm := 2 * p.n) (by omega) fun s₃ u₃ =>
    WP.block_nil ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₃.other r hr.1, u₂.other r hr.2.1, u₁.other r hr.2.2]
  · rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]
  · rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide)]
  · rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]
  · rw [u₃.mem, u₂.mem, u₁.mem]
  · rw [u₃.rd, u₂.rd, u₁.rd]
  · rw [u₃.wr, u₂.wr, u₁.wr]
  · rw [u₃.sp, u₂.sp, u₁.sp]

/-- What the callee reads: the private key, the message, the context and `PK.seed`. -/
def rdOf (p : Params) (σ : State) : List Region :=
  [⟨σ.gpr .a0, p.skLen⟩, ⟨σ.gpr .a1, (σ.gpr .a2).toNat⟩, ⟨σ.gpr .a3, (σ.gpr .a4).toNat⟩,
    ⟨σ.gpr .a0 + BitVec.ofNat 64 (2 * p.n), p.n⟩]

/-- What the callee writes: the signature and the scratch. -/
def wrOf (p : Params) (σ : State) : List Region := [⟨σ.gpr .a5, p.sigLen⟩, ⟨σ.gpr .a6, 65536⟩]

/-- The callee's entry `ν`, from the caller's `σ`. -/
structure Nu (p : Params) (σ ν : State) : Prop where
  a0 : ν.gpr .a0 = σ.gpr .a0
  a1 : ν.gpr .a1 = σ.gpr .a1
  a2 : ν.gpr .a2 = σ.gpr .a2
  a3 : ν.gpr .a3 = σ.gpr .a3
  a4 : ν.gpr .a4 = σ.gpr .a4
  a5 : ν.gpr .a5 = σ.gpr .a0 + BitVec.ofNat 64 (2 * p.n)
  a6 : ν.gpr .a6 = σ.gpr .a5
  a7 : ν.gpr .a7 = σ.gpr .a6
  sp : ν.sp = σ.sp - 16
  rd : ν.rd = rdOf p σ
  wr : ν.wr = wrOf p σ
  mem : Frame [⟨σ.sp - 16, 16⟩] σ.mem ν.mem

theorem nu_of {p : Params} {σ w : State} (hw : Blk p (pushed .ra σ) w) :
    Nu p σ (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)) := by
  have g : ∀ r, r ∉ [Reg.a5, .a6, .a7] → r ∉ linkRegs →
      (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)).gpr r = σ.gpr r := fun r h1 h2 => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ h2, hw.gpr r h1]; rfl
  refine ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
    g _ (by decide) (by decide), g _ (by decide) (by decide), ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hw.a5]; rfl
  · rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hw.a6]; rfl
  · rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hw.a7]; rfl
  · rw [State.withRegions_sp, State.callEntry_sp, hw.sp]; rfl
  · rw [State.withRegions_mem, State.callEntry_mem, hw.mem]
    exact ra_pushed_frame σ

/-- `PK.seed` is in the private key. -/
theorem rnd_sub {p : Params} (a : Addr) : Region.Sub ⟨a + BitVec.ofNat 64 (2 * p.n), p.n⟩ ⟨a, p.skLen⟩ :=
  Offset.sub_base _ (by simp only [Params.skLen]; omega)

/-- What the callee may access, the caller may. -/
theorem nu_covers {p : Params} {W : Nat} {σ : State} (h : DG p W σ) :
    Covers (rdOf p σ ++ wrOf p σ) (σ.rd ++ σ.wr) ∧ Covers (wrOf p σ) σ.wr := by
  have hfsk := h.f_sk
  simp only [Params.skLen] at hfsk
  rw [h.rd, h.wr]
  refine ⟨Covers.of_forall fun r hr => ?_, Covers.of_mem fun r hr => by
    simp only [wrOf, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact hr⟩
  simp only [rdOf, wrOf, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inl =>
    exact Covers.one ⟨⟨σ.gpr .a0, p.skLen⟩, by simp,
      Offset.contains_base _ (by first | omega | (simp only [Params.skLen]; omega))
        (by first | omega | (simp only [Params.skLen]; omega))⟩
  all_goals exact Covers.of_mem fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp

section
variable {p : Params} {W : Nat} {σ ν : State}

theorem frameB (hW : W + 16 < 2 ^ 64) (hf : Frame [⟨σ.sp - 16, 16⟩] σ.mem ν.mem) {q : Addr} {N : Nat}
    (hN : N ≤ 2 ^ 64) (hd : Region.Disjoint (below σ.sp (W + 16)) ⟨q, N⟩) : bytesAt ν.mem q N = bytesAt σ.mem q N :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact (hd.sub_left (VG.RISCV64.below_frame σ.sp W hW)).symm) hN

theorem seed_bytes (m : Mem) (a : Addr) :
    bytesAt m (a + BitVec.ofNat 64 (2 * p.n)) p.n = skPkSeed p (bytesAt m a p.skLen) := by
  rw [skPkSeed, show p.skLen = 4 * p.n from rfl, KeyGen.chunk_bytesAt _ _ (by decide : 2 < 4), Nat.mul_comm p.n 2]

theorem toNat_sub16 {x : Addr} (h : 16 ≤ x.toNat) : (x - 16).toNat = x.toNat - 16 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]
  rfl

theorem sg_of (hn : p.n ≤ 32) (h : DG p W σ) (hn' : Nu p σ ν) : SG p W ν := by
  have hsp := h.sp
  have hrnd := rnd_sub (p := p) (σ.gpr .a0)
  have hK : Region.Sub (below (σ.sp - 16) W) (below σ.sp (W + 16)) := VG.RISCV64.below_body σ.sp W
  have h2n : (BitVec.ofNat 64 (2 * p.n)).toNat = 2 * p.n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfsk := h.f_sk
  simp only [Params.skLen] at hfsk
  have hal := h.sp_al
  refine
    { sp_al := by rw [hn'.sp, toNat_sub16 (by omega)]; omega
      sp := by rw [hn'.sp, toNat_sub16 (by omega)]; omega
      rd := by rw [hn'.rd, hn'.a0, hn'.a1, hn'.a2, hn'.a3, hn'.a4, hn'.a5]; rfl
      wr := by rw [hn'.wr, hn'.a6, hn'.a7]; rfl
      sk_sig := by rw [hn'.a0, hn'.a6]; exact h.sk_sig
      sk_scr := by rw [hn'.a0, hn'.a7]; exact h.sk_scr
      msg_sig := by rw [hn'.a1, hn'.a2, hn'.a6]; exact h.msg_sig
      msg_scr := by rw [hn'.a1, hn'.a2, hn'.a7]; exact h.msg_scr
      ctx_sig := by rw [hn'.a3, hn'.a4, hn'.a6]; exact h.ctx_sig
      ctx_scr := by rw [hn'.a3, hn'.a4, hn'.a7]; exact h.ctx_scr
      rnd_sig := by rw [hn'.a5, hn'.a6]; exact h.sk_sig.sub_left hrnd
      rnd_scr := by rw [hn'.a5, hn'.a7]; exact h.sk_scr.sub_left hrnd
      sig_scr := by rw [hn'.a6, hn'.a7]; exact h.sig_scr
      stk_sk := by rw [hn'.sp, hn'.a0]; exact h.stk_sk.sub_left hK
      stk_msg := by rw [hn'.sp, hn'.a1, hn'.a2]; exact h.stk_msg.sub_left hK
      stk_ctx := by rw [hn'.sp, hn'.a3, hn'.a4]; exact h.stk_ctx.sub_left hK
      stk_rnd := by rw [hn'.sp, hn'.a5]; exact (h.stk_sk.sub_left hK).sub_right hrnd
      stk_sig := by rw [hn'.sp, hn'.a6]; exact h.stk_sig.sub_left hK
      stk_scr := by rw [hn'.sp, hn'.a7]; exact h.stk_scr.sub_left hK
      f_sk := by rw [hn'.a0]; exact h.f_sk
      f_msg := by rw [hn'.a1, hn'.a2]; exact h.f_msg
      f_ctx := by rw [hn'.a3, hn'.a4]; exact h.f_ctx
      f_rnd := by rw [hn'.a5, BitVec.toNat_add, h2n, Nat.mod_eq_of_lt (by omega)]; omega
      f_sig := by rw [hn'.a6]; exact h.f_sig
      f_scr := by rw [hn'.a7]; exact h.f_scr
      al_scr := by rw [hn'.a7]; exact h.al_scr }

/-- The callee's leak is the caller's. -/
theorem nu_leak (h : DG p W σ) (hn' : Nu p σ ν) : sgLeak p ν = dgLeak p σ := by
  have hW : W + 16 < 2 ^ 64 := by have := σ.sp.isLt; have := h.sp; omega
  have hfsk := h.f_sk
  have hfm := h.f_msg
  have hfc := h.f_ctx
  simp only [sgLeak, dgLeak]
  rw [hn'.a0, hn'.a1, hn'.a2, hn'.a3, hn'.a4, hn'.a5, frameB hW hn'.mem (by omega) h.stk_sk,
    frameB hW hn'.mem (by omega) h.stk_msg, frameB hW hn'.mem (by omega) h.stk_ctx,
    frameB hW hn'.mem (by simp only [Params.skLen] at hfsk; omega) (h.stk_sk.sub_right (rnd_sub (p := p) _)),
    seed_bytes]

/-- The callee's postcondition, as the caller's. -/
theorem post_of (h : DG p W σ) (hn' : Nu p σ ν) {m : Mem} {r : BitVec 32}
    (hpost : sgOut p ν m r) : dgOut p σ m r := by
  have hW : W + 16 < 2 ^ 64 := by have := σ.sp.isLt; have := h.sp; omega
  have hfsk := h.f_sk
  have hfm := h.f_msg
  have hfc := h.f_ctx
  have hfs := h.f_sig
  simp only [sgOut] at hpost
  rw [hn'.a0, hn'.a1, hn'.a2, hn'.a3, hn'.a4, hn'.a5, hn'.a6, frameB hW hn'.mem (by omega) h.stk_sk,
    frameB hW hn'.mem (by omega) h.stk_msg, frameB hW hn'.mem (by omega) h.stk_ctx,
    frameB hW hn'.mem (by simp only [Params.skLen] at hfsk; omega) (h.stk_sk.sub_right (rnd_sub (p := p) _)),
    frameB hW hn'.mem (by omega) h.stk_sig, seed_bytes] at hpost
  exact hpost

end

/-! ## `Verified` -/

section
variable {p : Params} {W : Nat} {name : String} {body : Prog isa}

theorem signDet_wp (hn : p.n ≤ 32) (C : Conv p W)
    (hv : ∀ s, (signContract p RISCV64.abi W).pre s → ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
      (signContract p RISCV64.abi W).post s s')
    (hd : sdepth body ≤ W) {σ : State} (h : DG p W σ) :
    WP isa (signDetBody p name body) σ fun s' => abiPreserved σ s' ∧ dgOut p σ s'.mem ((s'.gpr .a0).setWidth 32) := by
  have hsp := h.sp
  have hlt := σ.sp.isLt
  have hW : W + 16 < 2 ^ 64 := by omega
  have hfs : Region.Sub ⟨σ.sp - 16, 16⟩ (below σ.sp (W + 16)) := VG.RISCV64.below_frame σ.sp W hW
  refine WP.frame (by omega) ?_
  refine WP.seq (WP.mono (blk_ok hn _) fun w hw => ?_)
  have hν := nu_of hw
  obtain ⟨hc, hcw⟩ := nu_covers h
  have hc' : Covers (rdOf p σ ++ wrOf p σ) (w.rd ++ w.wr) := by
    rw [hw.rd, hw.wr]
    exact hc.trans (Covers.of_mem fun r hr =>
      List.mem_append.mpr ((List.mem_append.mp hr).imp id (List.mem_cons_of_mem _)))
  have hcw' : Covers (wrOf p σ) w.wr := by
    rw [hw.wr]; exact hcw.trans (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
  refine WP.callAny (k := signContract p RISCV64.abi W) hv (C.pre _ (sg_of hn h hν)) hc' hcw'
    (fun s' _ _ sp' fr' cs' post' => ?_) (by omega)
  have sp₂ : s'.sp = σ.sp - 16 := by rw [sp', hw.sp]; rfl
  have fs : Region.Sub ⟨σ.sp - 16 + BitVec.ofNat 64 8, 8⟩ (below σ.sp (W + 16)) :=
    fun x hx => hfs x (Offset.sub_base (σ.sp - 16) (d := 8) (n := 8) (k := 16) (by omega) x hx)
  have hslot : s'.mem.read (s'.sp + 8) 8 = σ.gpr .ra := by
    rw [sp₂, show (8 : Addr) = BitVec.ofNat 64 8 from rfl]
    rw [Frame.read fr' (r := ⟨σ.sp - 16 + BitVec.ofNat 64 8, 8⟩) (Region.contains_self _ _) (fun r hr => ?_)
      (by decide)]
    · rw [hw.mem]; exact read_write_self _ _ _
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [wrOf, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact h.stk_sig.sub_left fs
        · exact h.stk_scr.sub_left fs
      · simp only [List.mem_singleton] at hr; subst hr
        rw [hw.sp]
        exact Offset.disjoint_below _ (by omega)
  intro m u fm
  refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · show (s'.write .ra _).gpr r = _
    rw [RegUpd.gpr_write_of_ne _ _ (fun e => by subst e; revert hr; decide), cs' r hr,
      hw.gpr r (by revert hr; revert r; decide)]
    rfl
  · show s'.sp + 16 = σ.sp
    rw [sp₂]; exact BitVec.sub_add_cancel _ _
  · show (s'.write .ra (s'.mem.read (s'.sp + 8) 8)).gpr .ra = σ.gpr .ra
    rw [RegUpd.gpr_write_self, hslot]
  · have hpo := C.post _ _ post'
    simp only [State.withRegions_mem, State.withRegions_gpr] at hpo
    have hp' := post_of h hν hpo
    show dgOut p σ m (((s'.write .ra (s'.mem.read (s'.sp + 8) 8)).gpr .a0).setWidth 32)
    rw [RegUpd.gpr_write_of_ne _ _ (by decide)]
    unfold dgOut at hp' ⊢
    have hb : bytesAt m (σ.gpr .a5) p.sigLen = bytesAt s'.mem (σ.gpr .a5) p.sigLen :=
      bytesAt_frame fm (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (h.stk_sig.sub_left hfs).symm) (by have := h.f_sig; omega)
    rw [hb]
    exact hp'

theorem rdOf_eq {σ₁ σ₂ : State} (hpub : (dgK p W).pub σ₁ σ₂) : rdOf p σ₂ = rdOf p σ₁ ∧ wrOf p σ₂ = wrOf p σ₁ := by
  obtain ⟨-, -, p0, p1, p2, p3, p4, p5, p6⟩ := hpub
  exact ⟨by simp only [rdOf, p0, p1, p2, p3, p4], by simp only [wrOf, p5, p6]⟩

theorem signDet_ct (hn : p.n ≤ 32) (C : Conv p W)
    (hv : ∀ s, (signContract p RISCV64.abi W).pre s → ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
      (signContract p RISCV64.abi W).post s s')
    (hct : ConstantTime isa (signContract p RISCV64.abi W).pre (signContract p RISCV64.abi W).pub body) :
    ConstantTime isa (dgK p W).pre (dgK p W).pub (signDetBody p name body) := by
  intro σ₁ σ₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  have hK₁ : DG p W σ₁ := h₁
  have hK₂ : DG p W σ₂ := h₂
  have hrw := rdOf_eq hpub
  obtain ⟨psp, pleak, p0, p1, p2, p3, p4, p5, p6⟩ := hpub
  have hc : RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (signDetBody p name body) fun _ _ => True := by
    refine RelCT.mono (RelCT.frame (R := fun _ _ => True) (fun a b ⟨ha, hb⟩ => by rw [ha, hb, psp]) ?_)
      (fun _ _ h => h) fun _ _ _ => trivial
    refine RelCT.seq (RelCT.wp (F₁ := Blk p (pushed .ra σ₁)) (F₂ := Blk p (pushed .ra σ₂))
      (relct_noMem rfl) fun a b ⟨s, t, ⟨hs, ht⟩, ha, hb⟩ => by
        subst hs ht ha hb; exact ⟨blk_ok hn _, blk_ok hn _⟩) ?_
    refine RelCT.callEx hv hct fun a b ⟨_, ha, hb⟩ => ?_
    have n₁ := nu_of ha
    have n₂ := nu_of hb
    obtain ⟨c₁, w₁⟩ := nu_covers hK₁
    obtain ⟨c₂, w₂⟩ := nu_covers hK₂
    refine ⟨rdOf p σ₁, wrOf p σ₁, rdOf p σ₂, wrOf p σ₂, C.pre _ (sg_of hn hK₁ n₁), C.pre _ (sg_of hn hK₂ n₂),
      C.pub _ _ (by rw [n₁.sp, n₂.sp, psp]) (by rw [nu_leak hK₁ n₁, nu_leak hK₂ n₂, pleak])
        (by rw [n₁.a0, n₂.a0, p0]) (by rw [n₁.a1, n₂.a1, p1]) (by rw [n₁.a2, n₂.a2, p2]) (by rw [n₁.a3, n₂.a3, p3])
        (by rw [n₁.a4, n₂.a4, p4]) (by rw [n₁.a5, n₂.a5, p0]) (by rw [n₁.a6, n₂.a6, p5]) (by rw [n₁.a7, n₂.a7, p6]),
      ?_, ?_, ?_, ?_⟩
    · rw [ha.rd, ha.wr]; exact c₁.trans (Covers.of_mem fun r hr =>
        List.mem_append.mpr ((List.mem_append.mp hr).imp id (List.mem_cons_of_mem _)))
    · rw [ha.wr]; exact w₁.trans (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
    · rw [hb.rd, hb.wr]; exact c₂.trans (Covers.of_mem fun r hr =>
        List.mem_append.mpr ((List.mem_append.mp hr).imp id (List.mem_cons_of_mem _)))
    · rw [hb.wr]; exact w₂.trans (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
  exact (hc _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-- Deterministic signing by a call of any `body` verified against
`signContract` with `W` bytes of stack meets `signDeterministicContract`
with `W + 16`. -/
theorem signDet_verified (hn : p.n ≤ 32) (C : Conv p W) (hv : Verified RISCV64.target body (signContract p RISCV64.abi W))
    (hd : sdepth body ≤ W) :
    Verified RISCV64.target (signDetBody p name body) (signDeterministicContract p RISCV64.abi (W + 16)) :=
  Verified.of_correct (k := dgK p W) (fun s h => by
      obtain ⟨t, s', e, ha, hq⟩ := signDet_wp (name := name) hn C hv.1 hd h
      exact ⟨t, s', e, ha, hq⟩)
    (signDet_ct hn C hv.1 hv.2.1) C.dg

end

/-! ## Without secret residue -/

theorem signDetOut (p : Params) (stack : Nat) :
    VG.RISCV64.Scrub.PostOut (signDeterministicContract p RISCV64.abi stack)
      ((signDeterministicSig p).retBits 64) :=
  VG.RISCV64.Scrub.postOut_of_local VG.RISCV64.Scrub.ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := KeyGen.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      revert h
      show (match formatMessage (bytesAt m ctx ((ArgWord.int RISCV64.abi.ptrBits).ofRaw cl).toNat)
          (bytesAt m msg ((ArgWord.int RISCV64.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ bytesAt m₁ sig p.sigLen = bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ bytesAt m₁ sig p.sigLen = signInternal p M' (bytesAt m sk p.skLen)
            (skPkSeed p (bytesAt m sk p.skLen))) →
        match formatMessage (bytesAt m ctx ((ArgWord.int RISCV64.abi.ptrBits).ofRaw cl).toNat)
          (bytesAt m msg ((ArgWord.int RISCV64.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ bytesAt m₂ sig p.sigLen = bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ bytesAt m₂ sig p.sigLen = signInternal p M' (bytesAt m sk p.skLen)
            (skPkSeed p (bytesAt m sk p.skLen))
      rw [e]
      exact id

/-- The stack signing as emitted takes: its frames, what its cleanup checks. -/
theorem sdepth_of {c : Prog isa} {W : Nat} (h : VG.RISCV64.Scrub.scrubSide c W 32 [] = true) : sdepth c ≤ W := by
  rw [sdepth_eq]; exact (VG.RISCV64.Scrub.of_scrubSide h).1

open VG.RISCV64.Scrub in
theorem signDet128s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.signDeterministic shake_128s (Fn.shakeFns shake_128s "128s") "128s")
      (signDeterministicShake_128sApi.contract RISCV64.abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := signDeterministicShake_128sApi)
    { code := signDetBody shake_128s (Fn.shakeFns shake_128s "128s").signName
        (Shake.sign shake_128s (Fn.shakeFns shake_128s "128s"))
      contract := signDeterministicShake_128sApi.contract RISCV64.abi 1184
      verified := signDet_verified (W := 1168) (by decide) (conv1168 (by decide) (by decide))
        (Sign.signShake_verified (.inl rfl) _)
        (sdepth_of (show scrubSide (Shake.sign shake_128s (Fn.shakeFns shake_128s "128s")) 1168 32 [] = true by
          lit_decide)) }
    (signDetOut _ 1184) (show scrubSide (signDetBody shake_128s (Fn.shakeFns shake_128s "128s").signName
        (Shake.sign shake_128s (Fn.shakeFns shake_128s "128s"))) 1184 32 [] = true by lit_decide)
    (hsat := by frame_sat)

open VG.RISCV64.Scrub in
theorem signDet128f_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.signDeterministic shake_128f (Fn.shakeFns shake_128f "128f") "128f")
      (signDeterministicShake_128fApi.contract RISCV64.abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := signDeterministicShake_128fApi)
    { code := signDetBody shake_128f (Fn.shakeFns shake_128f "128f").signName
        (Shake.sign shake_128f (Fn.shakeFns shake_128f "128f"))
      contract := signDeterministicShake_128fApi.contract RISCV64.abi 1184
      verified := signDet_verified (W := 1168) (by decide) (conv1168 (by decide) (by decide))
        (Sign.signShake_verified (.inr (.inl rfl)) _)
        (sdepth_of (show scrubSide (Shake.sign shake_128f (Fn.shakeFns shake_128f "128f")) 1168 32 [] = true by
          lit_decide)) }
    (signDetOut _ 1184) (show scrubSide (signDetBody shake_128f (Fn.shakeFns shake_128f "128f").signName
        (Shake.sign shake_128f (Fn.shakeFns shake_128f "128f"))) 1184 32 [] = true by lit_decide)
    (hsat := by frame_sat)

open VG.RISCV64.Scrub in
theorem signDet256s_scrubbed :
    VerifiedScrubbed target (Impl.SlhDsa.RISCV64.Fn.signDeterministic shake_256s (Fn.shakeFns shake_256s "256s") "256s")
      (signDeterministicShake_256sApi.contract RISCV64.abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := signDeterministicShake_256sApi)
    { code := signDetBody shake_256s (Fn.shakeFns shake_256s "256s").signName
        (Shake.sign shake_256s (Fn.shakeFns shake_256s "256s"))
      contract := signDeterministicShake_256sApi.contract RISCV64.abi 1184
      verified := signDet_verified (W := 1168) (by decide) (conv1168 (by decide) (by decide))
        (Sign.signShake_verified (.inr (.inr rfl)) _)
        (sdepth_of (show scrubSide (Shake.sign shake_256s (Fn.shakeFns shake_256s "256s")) 1168 32 [] = true by
          lit_decide)) }
    (signDetOut _ 1184) (show scrubSide (signDetBody shake_256s (Fn.shakeFns shake_256s "256s").signName
        (Shake.sign shake_256s (Fn.shakeFns shake_256s "256s"))) 1184 32 [] = true by lit_decide)
    (hsat := by frame_sat)

open VG.RISCV64.Scrub in
theorem signDetSha2_128s_scrubbed :
    VerifiedScrubbed target
      (Impl.SlhDsa.RISCV64.Fn.signDeterministicSha2 sha2_128s (Fn.sha2Fns sha2_128s "128s") "128s")
      (signDeterministicSha2_128sApi.contract RISCV64.abi (624 + 16)) 32 :=
  framedScrubbedAll (api := signDeterministicSha2_128sApi)
    { code := signDetBody sha2_128s (Fn.sha2Fns sha2_128s "128s").signName
        (Sha2.sign sha2_128s (Fn.sha2Fns sha2_128s "128s"))
      contract := signDeterministicSha2_128sApi.contract RISCV64.abi 624
      verified := signDet_verified (W := 608) (by decide) (conv608 (by decide) (by decide))
        (Sign.signSha2_verified _)
        (sdepth_of (show scrubSide (Sha2.sign sha2_128s (Fn.sha2Fns sha2_128s "128s")) 608 32 [] = true by
          lit_decide)) }
    (signDetOut _ 624) (show scrubSide (signDetBody sha2_128s (Fn.sha2Fns sha2_128s "128s").signName
        (Sha2.sign sha2_128s (Fn.sha2Fns sha2_128s "128s"))) 624 32 [] = true by lit_decide)
    (hsat := by frame_sat)

end VG.Proof.SlhDsa.RISCV64.SignDet
