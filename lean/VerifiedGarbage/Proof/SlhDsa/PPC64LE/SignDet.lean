module

-- separate module: deterministic signing, which only its registration file uses

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.SignTop
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Fn
public import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.KeyGenPro
import VerifiedGarbage.Proof.Sha3.PPC64LE.PiecesCT
import VerifiedGarbage.Proof.Framework.PPC64LE.Call
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on PPC64LE: deterministic signing

`vg_slhdsa_*_sign_deterministic(sk = r3, msg = r4, msg_len = r5, ctx = r6,
ctx_len = r7, sig = r8, scratch = r9)` (`Impl.SlhDsa.PPC64LE.Fn.signDetBody`)
moves the return address to `r0` (`mflr`), saves it in a frame of 48 bytes,
and calls signing, any code `body` that meets `signContract` with 48 bytes of
stack, with `sig` and `scratch` in `r9` and `r10` and `addrnd = r8 =
sk + 2n`, the private key's `PK.seed`; then restores the return address
(`mtlr`) (`signDet_verified`). The callee runs with the permissions of its
contract (`rdOf`, `wrOf`): the private key, the message, the context and
`PK.seed` read only, the signature and the scratch writable. Its leak is its
caller's, as `PK.seed` is the private key's bytes `2n` to `3n - 1`
(`skPkSeed`). As AArch64's (`Proof/SlhDsa/AArch64/SignDet.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.SignDet

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.X25519.PPC64LE (Upd WP.cons wp_addi)
open VG.Proof.SlhDsa.PPC64LE.Sign (SG)
open VG.Impl.SlhDsa.PPC64LE.Fn (signDetArgs signDetBody)

/-! ## The contract, as the proof uses it -/

/-- `signDeterministicContract`'s precondition with 96 bytes of stack, a fact at a time. -/
structure DG (p : Params) (s : State) : Prop where
  sp : 96 ≤ s.sp.toNat
  rd : s.rd = [⟨s.gpr .r3, p.skLen⟩, ⟨s.gpr .r4, (s.gpr .r5).toNat⟩, ⟨s.gpr .r6, (s.gpr .r7).toNat⟩]
  wr : s.wr = [⟨s.gpr .r8, p.sigLen⟩, ⟨s.gpr .r9, scratchWords * 8⟩]
  sk_sig : Region.Disjoint ⟨s.gpr .r3, p.skLen⟩ ⟨s.gpr .r8, p.sigLen⟩
  sk_scr : Region.Disjoint ⟨s.gpr .r3, p.skLen⟩ ⟨s.gpr .r9, scratchWords * 8⟩
  msg_sig : Region.Disjoint ⟨s.gpr .r4, (s.gpr .r5).toNat⟩ ⟨s.gpr .r8, p.sigLen⟩
  msg_scr : Region.Disjoint ⟨s.gpr .r4, (s.gpr .r5).toNat⟩ ⟨s.gpr .r9, scratchWords * 8⟩
  ctx_sig : Region.Disjoint ⟨s.gpr .r6, (s.gpr .r7).toNat⟩ ⟨s.gpr .r8, p.sigLen⟩
  ctx_scr : Region.Disjoint ⟨s.gpr .r6, (s.gpr .r7).toNat⟩ ⟨s.gpr .r9, scratchWords * 8⟩
  sig_scr : Region.Disjoint ⟨s.gpr .r8, p.sigLen⟩ ⟨s.gpr .r9, scratchWords * 8⟩
  stk_sk : Region.Disjoint (below s.sp 96) ⟨s.gpr .r3, p.skLen⟩
  stk_msg : Region.Disjoint (below s.sp 96) ⟨s.gpr .r4, (s.gpr .r5).toNat⟩
  stk_ctx : Region.Disjoint (below s.sp 96) ⟨s.gpr .r6, (s.gpr .r7).toNat⟩
  stk_sig : Region.Disjoint (below s.sp 96) ⟨s.gpr .r8, p.sigLen⟩
  stk_scr : Region.Disjoint (below s.sp 96) ⟨s.gpr .r9, scratchWords * 8⟩
  f_sk : (s.gpr .r3).toNat + p.skLen ≤ 2 ^ 64
  f_msg : (s.gpr .r4).toNat + (s.gpr .r5).toNat ≤ 2 ^ 64
  f_ctx : (s.gpr .r6).toNat + (s.gpr .r7).toNat ≤ 2 ^ 64
  f_sig : (s.gpr .r8).toNat + p.sigLen ≤ 2 ^ 64
  f_scr : (s.gpr .r9).toNat + scratchWords * 8 ≤ 2 ^ 64

/-- The deterministic signature of the arguments of `s` into the memory `m'`, and the result `r`. -/
def dgOut (p : Params) (s : State) (m' : Mem) (r : BitVec 32) : Prop :=
  match formatMessage (bytesAt s.mem (s.gpr .r6) (s.gpr .r7).toNat) (bytesAt s.mem (s.gpr .r4) (s.gpr .r5).toNat) with
  | none => r = 2 ∧ bytesAt m' (s.gpr .r8) p.sigLen = bytesAt s.mem (s.gpr .r8) p.sigLen
  | some M' => r = 1 ∧ bytesAt m' (s.gpr .r8) p.sigLen = signInternal p M' (bytesAt s.mem (s.gpr .r3) p.skLen)
      (skPkSeed p (bytesAt s.mem (s.gpr .r3) p.skLen))

/-- What a run may leak. -/
def dgLeak (p : Params) (s : State) : List Nat :=
  signMessageLeak p (bytesAt s.mem (s.gpr .r3) p.skLen) (bytesAt s.mem (s.gpr .r4) (s.gpr .r5).toNat)
    (bytesAt s.mem (s.gpr .r6) (s.gpr .r7).toNat) (skPkSeed p (bytesAt s.mem (s.gpr .r3) p.skLen))

def dgK (p : Params) : Contract isa where
  pre s := DG p s
  post s s' := dgOut p s s'.mem ((s'.gpr .r3).setWidth 32)
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ dgLeak p s₁ = dgLeak p s₂ ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧
    s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧ s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 ∧
    s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9

/-- A state of `signDeterministicContract`'s precondition. -/
def dgSat (p : Params) : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r6 => 0x3000 | .r8 => 0x100000 | .r9 => 0x100000000 | _ => 0
  lr := 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩]
  wr := [⟨0x100000, p.sigLen⟩, ⟨0x100000000, scratchWords * 8⟩]

theorem dg_implies {p : Params} (hz : Sz p) (hsl : p.sigLen < 2 ^ 20) :
    (dgK p).Implies (Spec.SlhDsa.signDeterministicContract p PPC64LE.abi 96) := by
  have hn := hz.n32
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨dgSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, PPC64LE.abi,
      VG.PPC64LE.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 _ _ _ _ _ a16 a17 a18 a19
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, h⟩
  · sig_post [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, PPC64LE.abi,
      VG.PPC64LE.argRegs]
    exact h
  · sig_pub_keep [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, PPC64LE.abi,
      VG.PPC64LE.argRegs] at h
    exact h
  · have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; omega
    sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, PPC64LE.abi,
      VG.PPC64LE.argRegs, dgSat]
    sig_and_intros
    all_goals first
      | rfl
      | omega
      | (simp only [BitVec.reduceToNat]; omega)
      | (simp only [scratchWords, BitVec.reduceToNat]; omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;> simp only [scratchWords, BitVec.reduceToNat] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.reduceToNat, BitVec.reduceSub] <;> omega)
      | (apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [scratchWords, BitVec.reduceAdd, BitVec.reduceToNat] <;> omega)
      | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;>
          simp only [BitVec.reduceAdd, BitVec.reduceToNat] <;> omega)

/-! ## The arguments of the call -/

/-- The state after `signDetArgs`, from the state `σ` the frame's body starts in. -/
structure Blk (p : Params) (σ w : State) : Prop where
  gpr : ∀ r, r ∉ [Reg.r8, .r9, .r10] → w.gpr r = σ.gpr r
  r8 : w.gpr .r8 = σ.gpr .r3 + BitVec.ofNat 64 (2 * p.n)
  r9 : w.gpr .r9 = σ.gpr .r8
  r10 : w.gpr .r10 = σ.gpr .r9
  mem : w.mem = σ.mem
  rd : w.rd = σ.rd
  wr : w.wr = σ.wr
  sp : w.sp = σ.sp

theorem blk_ok {p : Params} (hn : p.n ≤ 32) (σ : State) : WP isa (.block (signDetArgs p)) σ (Blk p σ) := by
  refine wp_addi (by decide) (by decide) fun s1 u1 => wp_addi (by decide) (by decide) fun s2 u2 =>
    wp_addi (by decide) (by omega) fun s3 u3 => WP.block_nil ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u3.other r hr.1, u2.other r hr.2.1, u1.other r hr.2.2]
  · rw [u3.gpr, u2.other _ (by decide), u1.other _ (by decide)]
  · rw [u3.other _ (by decide), u2.gpr, u1.other _ (by decide), BitVec.add_zero]
  · rw [u3.other _ (by decide), u2.other _ (by decide), u1.gpr, BitVec.add_zero]
  · rw [u3.mem, u2.mem, u1.mem]
  · rw [u3.rd, u2.rd, u1.rd]
  · rw [u3.wr, u2.wr, u1.wr]
  · rw [u3.sp, u2.sp, u1.sp]

/-! ## The callee's entry -/

/-- What the callee reads: the private key, the message, the context and `PK.seed`. -/
def rdOf (p : Params) (σ : State) : List Region :=
  [⟨σ.gpr .r3, p.skLen⟩, ⟨σ.gpr .r4, (σ.gpr .r5).toNat⟩, ⟨σ.gpr .r6, (σ.gpr .r7).toNat⟩,
    ⟨σ.gpr .r3 + BitVec.ofNat 64 (2 * p.n), p.n⟩]

/-- What the callee writes: the signature and the scratch. -/
def wrOf (p : Params) (σ : State) : List Region :=
  [⟨σ.gpr .r8, p.sigLen⟩, ⟨σ.gpr .r9, scratchWords * 8⟩]

/-- The callee's entry `ν`, from the caller's `σ`. -/
structure Nu (p : Params) (σ ν : State) : Prop where
  r3 : ν.gpr .r3 = σ.gpr .r3
  r4 : ν.gpr .r4 = σ.gpr .r4
  r5 : ν.gpr .r5 = σ.gpr .r5
  r6 : ν.gpr .r6 = σ.gpr .r6
  r7 : ν.gpr .r7 = σ.gpr .r7
  r8 : ν.gpr .r8 = σ.gpr .r3 + BitVec.ofNat 64 (2 * p.n)
  r9 : ν.gpr .r9 = σ.gpr .r8
  r10 : ν.gpr .r10 = σ.gpr .r9
  sp : ν.sp = σ.sp - 48
  rd : ν.rd = rdOf p σ
  wr : ν.wr = wrOf p σ
  mem : Frame [below σ.sp 96] σ.mem ν.mem

/-- The frame's two doublewords are below the stack pointer. -/
theorem frame_push (σ : State) (v : BitVec 64) :
    Frame [below σ.sp 96] σ.mem ((σ.mem.write (σ.sp - 48) 8 σ.sp).write (σ.sp - 48 + 32) 8 v) := by
  have h0 := below_contains σ.sp 48 0 (by decide) (by decide)
  have h32 := below_contains σ.sp 48 32 (by decide) (by decide)
  rw [BitVec.add_zero] at h0
  exact ((Frame.refl _ _).write (List.mem_singleton_self _) _ h0).write (List.mem_singleton_self _) _ h32

theorem nu_of {p : Params} {σ σ₀ w : State} (hg : ∀ r, r ≠ .r0 → σ₀.gpr r = σ.gpr r) (hs : σ₀.sp = σ.sp - 48)
    (hm : Frame [below σ.sp 96] σ.mem σ₀.mem) (hw : Blk p σ₀ w) :
    Nu p σ (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)) := by
  have g : ∀ r, r ∉ [Reg.r8, .r9, .r10] → r ∉ linkRegs →
      (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)).gpr r = σ.gpr r := fun r h1 h2 => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ h2, hw.gpr r h1, hg r (fun e => h2 (by rw [e]; decide))]
  refine ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
    g _ (by decide) (by decide), g _ (by decide) (by decide), ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hw.r8, hg _ (by decide)]
  · rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hw.r9, hg _ (by decide)]
  · rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hw.r10, hg _ (by decide)]
  · rw [State.withRegions_sp, State.callEntry_sp, hw.sp, hs]
  · rw [State.withRegions_mem, State.callEntry_mem, hw.mem]; exact hm

/-- `PK.seed` is in the private key. -/
theorem rnd_sub {p : Params} (a : Addr) :
    Region.Sub ⟨a + BitVec.ofNat 64 (2 * p.n), p.n⟩ ⟨a, p.skLen⟩ :=
  Offset.sub_base _ (by simp only [Params.skLen]; omega)

/-- What the callee may access, the caller may. -/
theorem nu_covers {p : Params} {σ : State} (h : DG p σ) :
    VG.Covers (rdOf p σ ++ wrOf p σ) (σ.rd ++ σ.wr) ∧ VG.Covers (wrOf p σ) σ.wr := by
  have hfsk := h.f_sk
  simp only [Params.skLen] at hfsk
  rw [h.rd, h.wr]
  refine ⟨VG.Covers.of_forall fun r hr => ?_, VG.Covers.of_mem fun r hr => by
    simp only [wrOf, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact hr⟩
  simp only [rdOf, wrOf, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inl =>
    exact VG.Covers.one ⟨⟨σ.gpr .r3, p.skLen⟩, by simp,
      Offset.contains_base _ (by simp only [Params.skLen]; omega) (by omega)⟩
  all_goals exact VG.Covers.of_mem fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp

/-! ## The callee's contract -/

section
variable {p : Params} {σ ν : State}

theorem frame96 {sp : Addr} {m m' : Mem} (hf : Frame [below sp 96] m m') {q : Addr} {N : Nat}
    (hd : Region.Disjoint (below sp 96) ⟨q, N⟩) (hN : q.toNat + N ≤ 2 ^ 64) : bytesAt m' q N = bytesAt m q N :=
  Blocks.bytesAt_frame hf (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd.symm) (by omega)

theorem seed_bytes (m : Mem) (a : Addr) :
    bytesAt m (a + BitVec.ofNat 64 (2 * p.n)) p.n = skPkSeed p (bytesAt m a p.skLen) := by
  rw [skPkSeed, show p.skLen = 4 * p.n from rfl, KeyGen.chunk_bytesAt _ _ (by decide : 2 < 4), Nat.mul_comm p.n 2]

theorem toNat_sub48 {x : Addr} (h : 48 ≤ x.toNat) : (x - 48).toNat = x.toNat - 48 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]
  rfl

theorem sg_of (hz : Sz p) (h : DG p σ) (hn : Nu p σ ν) : SG p ν := by
  have hsp := h.sp
  have hn' := hz.n32
  have hrnd := rnd_sub (p := p) (σ.gpr .r3)
  have hK : Region.Sub (below (σ.sp - 48) 48) (below σ.sp 96) := below_body σ.sp 48
  have hL : Region.Sub ⟨σ.sp - BitVec.ofNat 64 48 + 16, 8⟩ (below σ.sp 96) :=
    slot_sub_below σ.sp (by decide) (by decide)
  have h2n : (BitVec.ofNat 64 (2 * p.n)).toNat = 2 * p.n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfsk := h.f_sk
  simp only [Params.skLen] at hfsk
  refine
    { sp := by rw [hn.sp, toNat_sub48 (by omega)]; omega
      rd := by rw [hn.rd, hn.r3, hn.r4, hn.r5, hn.r6, hn.r7, hn.r8]; rfl
      wr := by rw [hn.wr, hn.r9, hn.r10]; rfl
      sk_sig := by rw [hn.r3, hn.r9]; exact h.sk_sig
      sk_scr := by rw [hn.r3, hn.r10]; exact h.sk_scr
      msg_sig := by rw [hn.r4, hn.r5, hn.r9]; exact h.msg_sig
      msg_scr := by rw [hn.r4, hn.r5, hn.r10]; exact h.msg_scr
      ctx_sig := by rw [hn.r6, hn.r7, hn.r9]; exact h.ctx_sig
      ctx_scr := by rw [hn.r6, hn.r7, hn.r10]; exact h.ctx_scr
      rnd_sig := by rw [hn.r8, hn.r9]; exact h.sk_sig.sub_left hrnd
      rnd_scr := by rw [hn.r8, hn.r10]; exact h.sk_scr.sub_left hrnd
      sig_scr := by rw [hn.r9, hn.r10]; exact h.sig_scr
      stk_sk := by rw [hn.sp, hn.r3]; exact h.stk_sk.sub_left hK
      stk_msg := by rw [hn.sp, hn.r4, hn.r5]; exact h.stk_msg.sub_left hK
      stk_ctx := by rw [hn.sp, hn.r6, hn.r7]; exact h.stk_ctx.sub_left hK
      stk_rnd := by rw [hn.sp, hn.r8]; exact (h.stk_sk.sub_left hK).sub_right hrnd
      stk_sig := by rw [hn.sp, hn.r9]; exact h.stk_sig.sub_left hK
      stk_scr := by rw [hn.sp, hn.r10]; exact h.stk_scr.sub_left hK
      l_sk := by rw [hn.sp, hn.r3]; exact h.stk_sk.sub_left hL
      l_msg := by rw [hn.sp, hn.r4, hn.r5]; exact h.stk_msg.sub_left hL
      l_ctx := by rw [hn.sp, hn.r6, hn.r7]; exact h.stk_ctx.sub_left hL
      l_rnd := by rw [hn.sp, hn.r8]; exact (h.stk_sk.sub_left hL).sub_right hrnd
      l_sig := by rw [hn.sp, hn.r9]; exact h.stk_sig.sub_left hL
      l_scr := by rw [hn.sp, hn.r10]; exact h.stk_scr.sub_left hL
      f_sk := by rw [hn.r3]; exact h.f_sk
      f_msg := by rw [hn.r4, hn.r5]; exact h.f_msg
      f_ctx := by rw [hn.r6, hn.r7]; exact h.f_ctx
      f_rnd := by rw [hn.r8, BitVec.toNat_add, h2n, Nat.mod_eq_of_lt (by omega)]; omega
      f_sig := by rw [hn.r9]; exact h.f_sig
      f_scr := by rw [hn.r10]; exact h.f_scr }

theorem sg_pre (hs : SG p ν) : (signContract p PPC64LE.abi 48).pre ν := by
  sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, PPC64LE.abi, VG.PPC64LE.argRegs]
  sig_and_intros
  exacts [hs.sp, hs.rd, hs.wr, hs.sk_sig, hs.sk_scr, hs.msg_sig, hs.msg_scr, hs.ctx_sig, hs.ctx_scr,
    hs.rnd_sig, hs.rnd_scr, hs.sig_scr, hs.stk_sk, hs.stk_msg, hs.stk_ctx, hs.stk_rnd, hs.stk_sig, hs.stk_scr,
    hs.l_sk, hs.l_msg, hs.l_ctx, hs.l_rnd, hs.l_sig, hs.l_scr, hs.f_sk, hs.f_msg, hs.f_ctx, hs.f_rnd, hs.f_sig, hs.f_scr]

/-- The callee's leak is the caller's. -/
theorem nu_leak (h : DG p σ) (hn : Nu p σ ν) :
    signMessageLeak p (bytesAt ν.mem (ν.gpr .r3) p.skLen) (bytesAt ν.mem (ν.gpr .r4) (ν.gpr .r5).toNat)
      (bytesAt ν.mem (ν.gpr .r6) (ν.gpr .r7).toNat) (bytesAt ν.mem (ν.gpr .r8) p.n) = dgLeak p σ := by
  rw [hn.r3, hn.r4, hn.r5, hn.r6, hn.r7, hn.r8, frame96 hn.mem h.stk_sk h.f_sk, frame96 hn.mem h.stk_msg h.f_msg,
    frame96 hn.mem h.stk_ctx h.f_ctx, frame96 hn.mem (h.stk_sk.sub_right (rnd_sub (p := p) _)) (by have := h.f_sk; simp only [Params.skLen] at this; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := Nat.mod_le ((σ.gpr .r3).toNat + (2 * p.n) % 2 ^ 64) (2 ^ 64); have := Nat.mod_le (2 * p.n) (2 ^ 64); omega), seed_bytes]
  rfl

theorem sg_pub {σ₁ σ₂ ν₁ ν₂ : State} (h₁ : DG p σ₁) (h₂ : DG p σ₂) (n₁ : Nu p σ₁ ν₁)
    (n₂ : Nu p σ₂ ν₂) (hpub : (dgK p).pub σ₁ σ₂) : (signContract p PPC64LE.abi 48).pub ν₁ ν₂ := by
  sig_pub [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, PPC64LE.abi, VG.PPC64LE.argRegs]
  obtain ⟨psp, pleak, p3, p4, p5, p6, p7, p8, p9⟩ := hpub
  exact ⟨by rw [n₁.sp, n₂.sp, psp], by rw [nu_leak h₁ n₁, nu_leak h₂ n₂, pleak],
    by rw [n₁.r3, n₂.r3, p3], by rw [n₁.r4, n₂.r4, p4], by rw [n₁.r5, n₂.r5, p5], by rw [n₁.r6, n₂.r6, p6],
    by rw [n₁.r7, n₂.r7, p7], by rw [n₁.r8, n₂.r8, p3], by rw [n₁.r9, n₂.r9, p8], by rw [n₁.r10, n₂.r10, p9]⟩

/-- The callee's postcondition, as the caller's. -/
theorem post_of (h : DG p σ) (hn : Nu p σ ν) {s₂ : State}
    (hpost : (signContract p PPC64LE.abi 48).post ν s₂) {m : Mem} {r : BitVec 32}
    (hr : r = (s₂.gpr .r3).setWidth 32) (hm : bytesAt m (σ.gpr .r8) p.sigLen = bytesAt s₂.mem (σ.gpr .r8) p.sigLen) :
    dgOut p σ m r := by
  sig_post [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, PPC64LE.abi, VG.PPC64LE.argRegs] at hpost
  rw [hn.r3, hn.r4, hn.r5, hn.r6, hn.r7, hn.r8, hn.r9, frame96 hn.mem h.stk_sk h.f_sk, frame96 hn.mem h.stk_msg h.f_msg,
    frame96 hn.mem h.stk_ctx h.f_ctx, frame96 hn.mem (h.stk_sk.sub_right (rnd_sub (p := p) _)) (by have := h.f_sk; simp only [Params.skLen] at this; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := Nat.mod_le ((σ.gpr .r3).toNat + (2 * p.n) % 2 ^ 64) (2 ^ 64); have := Nat.mod_le (2 * p.n) (2 ^ 64); omega), frame96 hn.mem h.stk_sig h.f_sig,
    seed_bytes] at hpost
  unfold dgOut
  rw [hm, hr]
  exact hpost

end

/-! ## `Verified` -/

section
variable {p : Params} {name : String} {body : Prog isa}

theorem main_fdepth (hd : body.fdepth ≤ 1) :
    48 * (Code.seq (.block (signDetArgs p)) (.call name body) : Prog isa).fdepth + 48 < 2 ^ 64 := by
  simp only [Code.fdepth, Nat.zero_max]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 48 hd) 48) (by decide)

theorem main_push (hpf : pushFrames body = true) :
    pushFrames (Code.seq (.block (signDetArgs p)) (.call name body) : Prog isa) = true := by
  simp only [pushFrames, hpf, Bool.and_self]

/-- The frame's register slot is apart from what the caller may write. -/
theorem frame_disj {σ : State} (h : DG p σ) : ∀ R ∈ σ.wr, Region.Disjoint ⟨σ.sp - 48 + 32, 16⟩ R := fun R hR => by
  have hF : Region.Sub ⟨σ.sp - 48 + 32, 16⟩ (below σ.sp 96) := below_frame σ.sp 48 (by decide)
  rw [h.wr] at hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl
  · exact h.stk_sig.sub_left hF
  · exact h.stk_scr.sub_left hF

theorem signDet_wp (hz : Sz p)
    (hv : ∀ s, (signContract p PPC64LE.abi 48).pre s → ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
      (signContract p PPC64LE.abi 48).post s s')
    (hd : body.fdepth ≤ 1) (hpf : pushFrames body = true) {σ : State} (h : DG p σ) :
    WP isa (signDetBody p name body) σ fun s' => abiPreserved σ s' ∧ dgOut p σ s'.mem ((s'.gpr .r3).setWidth 32) := by
  have hsp := h.sp
  unfold signDetBody
  refine WP.seq (WP.cons exec_mflr (WP.block_nil (WP.seq ?_)))
  refine WP.frameReg (by show 48 ≤ σ.sp.toNat; omega) (fun R hR => frame_disj h R hR) ?_ (main_fdepth hd) (main_push hpf)
  refine WP.seq (WP.mono (blk_ok hz.n32 _) fun w hw => ?_)
  have hn := nu_of (σ := σ) (σ₀ := framed .r0 (σ.write .r0 σ.lr)) (w := w)
    (fun r hr => by simp only [framed, State.write, hr, ite_false]) rfl (frame_push σ _) hw
  obtain ⟨hc, hcw⟩ := nu_covers h
  have hc' : Covers (rdOf p σ ++ wrOf p σ) (w.rd ++ w.wr) := by rw [hw.rd, hw.wr]; exact hc
  have hcw' : Covers (wrOf p σ) w.wr := by rw [hw.wr]; exact hcw
  refine WP.callF hv (sg_pre (sg_of hz h hn)) hc' hcw' (fun t _ _ tsp tf tg hpost => fun m u hf => ?_)
    (by omega) hpf
  have hFr : Region.Sub ⟨σ.sp - 48, 48⟩ (below σ.sp 96) := below_sub (a := 48) (by decide) (by decide)
  refine WP.cons exec_mtlr (WP.block_nil ⟨⟨fun r hr => ?_, rfl, ?_⟩, ?_⟩)
  · have h0 : r ≠ .r0 := by revert r hr; decide
    simp only [State.write, h0, ite_false]
    rw [tg r hr, hw.gpr r (by revert r hr; decide)]
    simp only [framed, State.write, h0, ite_false]
  · simp [State.write]
  · have hb : bytesAt m (σ.gpr .r8) p.sigLen = bytesAt t.mem (σ.gpr .r8) p.sigLen :=
      Blocks.bytesAt_frame hf (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (h.stk_sig.sub_left hFr).symm) (by have := h.f_sig; omega)
    refine post_of h hn hpost ?_ hb
    simp only [State.write, show Reg.r3 ≠ Reg.r0 by decide, ite_false]
    rfl

theorem rdOf_eq {σ₁ σ₂ : State} (hpub : (dgK p).pub σ₁ σ₂) : rdOf p σ₂ = rdOf p σ₁ ∧ wrOf p σ₂ = wrOf p σ₁ := by
  obtain ⟨-, -, p3, p4, p5, p6, p7, p8, p9⟩ := hpub
  exact ⟨by simp only [rdOf, p3, p4, p5, p6, p7], by simp only [wrOf, p8, p9]⟩

theorem signDet_ct (hz : Sz p)
    (hv : ∀ s, (signContract p PPC64LE.abi 48).pre s → ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
      (signContract p PPC64LE.abi 48).post s s')
    (hct : ConstantTime isa (signContract p PPC64LE.abi 48).pre (signContract p PPC64LE.abi 48).pub body) :
    ConstantTime isa (dgK p).pre (dgK p).pub (signDetBody p name body) := by
  intro σ₁ σ₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  have hK₁ : DG p σ₁ := h₁
  have hK₂ : DG p σ₂ := h₂
  have hrw := rdOf_eq hpub
  have psp : σ₁.sp = σ₂.sp := hpub.1
  have hc : RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (signDetBody p name body) fun _ _ => True := by
    unfold signDetBody
    refine TreeBase.relSeq (B₁ := (· = σ₁.write .r0 σ₁.lr)) (B₂ := (· = σ₂.write .r0 σ₂.lr))
      (Proof.Sha3.PPC64LE.Pieces.relct_noMem rfl)
      (fun a ha => by subst ha; exact WP.cons exec_mflr (WP.block_nil rfl))
      (fun b hb => by subst hb; exact WP.cons exec_mflr (WP.block_nil rfl)) ?_
    refine RelCT.seq (RelCT.frame (R := fun _ _ => True) (fun a b ⟨ha, hb⟩ => by rw [ha, hb]; exact psp) ?_)
      (Proof.Sha3.PPC64LE.Pieces.relct_noMem rfl)
    -- the frame's body, from the pushes
    refine RelCT.seq (R := fun a b => ∃ x y, (x = σ₁.write .r0 σ₁.lr ∧ y = σ₂.write .r0 σ₂.lr) ∧
        Blk p (pushed .r0 x) a ∧ Blk p (pushed .r0 y) b)
      (RelCT.mono (RelCT.wpDep (F := fun s w => Blk p s w) (Proof.Sha3.PPC64LE.Pieces.relct_noMem rfl)
        fun a b _ => ⟨blk_ok hz.n32 _, blk_ok hz.n32 _⟩) (fun _ _ h => h)
        fun a b h => by
          obtain ⟨_, s₁, s₂, ⟨x, y, hxy, e₁, e₂⟩, ha, hb⟩ := h
          subst e₁ e₂
          exact ⟨x, y, hxy, ha, hb⟩) ?_
    refine RelCT.call hv hct (rdOf p σ₁) (wrOf p σ₁) fun a b ⟨x, y, ⟨hx, hy⟩, ha, hb⟩ => ?_
    subst hx hy
    have n₁ := nu_of (σ := σ₁) (fun r hr => by simp only [pushed, State.write, hr, ite_false]) rfl
      (frame_push σ₁ _) ha
    have n₂ := nu_of (σ := σ₂) (fun r hr => by simp only [pushed, State.write, hr, ite_false]) rfl
      (frame_push σ₂ _) hb
    rw [hrw.1, hrw.2] at n₂
    obtain ⟨c₁, w₁⟩ := nu_covers hK₁
    obtain ⟨c₂, w₂⟩ := nu_covers hK₂
    rw [hrw.1, hrw.2] at c₂
    rw [hrw.2] at w₂
    have ra : a.rd ++ a.wr = σ₁.rd ++ (⟨σ₁.sp - 48 + 32, 16⟩ :: σ₁.wr) := by rw [ha.rd, ha.wr]; rfl
    have rb : b.rd ++ b.wr = σ₂.rd ++ (⟨σ₂.sp - 48 + 32, 16⟩ :: σ₂.wr) := by rw [hb.rd, hb.wr]; rfl
    refine ⟨sg_pre (sg_of hz hK₁ n₁), sg_pre (sg_of hz hK₂ n₂),
      sg_pub hK₁ hK₂ n₁ n₂ hpub, ?_, ?_, ?_, ?_⟩
    · rw [ra]; exact c₁.trans (VG.Covers.of_mem fun r hr =>
        List.mem_append.mpr ((List.mem_append.mp hr).imp id (List.mem_cons_of_mem _)))
    · rw [ha.wr]; exact w₁.trans (VG.Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
    · rw [rb]; exact c₂.trans (VG.Covers.of_mem fun r hr =>
        List.mem_append.mpr ((List.mem_append.mp hr).imp id (List.mem_cons_of_mem _)))
    · rw [hb.wr]; exact w₂.trans (VG.Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
  exact (hc _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-- Deterministic signing by a call of any `body` that meets `signContract`
with 48 bytes of stack, in frames at most one deep, meets
`signDeterministicContract` with 96 bytes. -/
theorem signDet_verified (hz : Sz p) (hsl : p.sigLen < 2 ^ 20)
    (hv : Verified PPC64LE.target body (signContract p PPC64LE.abi 48))
    (hd : body.fdepth ≤ 1) (hpf : pushFrames body = true) :
    Verified PPC64LE.target (signDetBody p name body) (signDeterministicContract p PPC64LE.abi 96) :=
  Verified.of_correct (k := dgK p) (fun s h => by
      obtain ⟨t, s', e, ha, hq⟩ := signDet_wp (name := name) hz hv.1 hd hpf h
      exact ⟨t, s', e, ha, hq⟩)
    (signDet_ct hz hv.1 hv.2.1) (dg_implies hz hsl)

end

end VG.Proof.SlhDsa.PPC64LE.SignDet
