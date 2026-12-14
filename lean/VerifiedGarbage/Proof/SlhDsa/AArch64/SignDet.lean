module

-- separate module: deterministic signing, which only its registration file uses

public import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubSign
import VerifiedGarbage.Proof.SlhDsa.AArch64.SignTop
import VerifiedGarbage.Proof.SlhDsa.AArch64.KeyGenPro
import VerifiedGarbage.Proof.MlKem.AArch64.Wp
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Proof.SlhDsa.AArch64.ScrubSign
meta import VerifiedGarbage.Proof.SlhDsa.AArch64.SignTop
meta import VerifiedGarbage.Proof.SlhDsa.AArch64.KeyGenPro
meta import VerifiedGarbage.Proof.MlKem.AArch64.Wp
meta import VerifiedGarbage.Proof.Framework.AArch64.Call
meta import VerifiedGarbage.Proof.Framework.AArch64.RelCT
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# SLH-DSA (SHAKE) on AArch64: deterministic signing

`vg_slhdsa_shake_*_sign_deterministic(sk = x0, msg = x1, msg_len = x2,
ctx = x3, ctx_len = x4, sig = x5, scratch = x6)`
(`Impl.SlhDsa.AArch64.Fn.signDetBody`) saves `x30` in a frame of 16 bytes
and calls signing, any code `body` that meets `signContract` with 48 bytes
of stack, with `sig` and `scratch` in `x6` and `x7` and `addrnd = x5 =
sk + 2n`, the private key's `PK.seed` (`signDet_verified`). The callee runs
with the permissions of its contract (`rdOf`, `wrOf`): the private key, the
message, the context and `PK.seed` read only, the signature and the scratch
writable. Its leak is its caller's, as `PK.seed` is the private key's bytes
`2n` to `3n - 1` (`skPkSeed`). As emitted, the body is signing as emitted,
and the whole, with the 64 bytes below the stack pointer zeroed, returns
without secret residue (`signDet_scrubbed`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.SignDet

open VG VG.AArch64 VG.AArch64.Scrub
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.AArch64 (Only wp_addImm wp_nil)
open VG.Proof.SlhDsa.AArch64.KeyGen (Shake6 Set7 fnsOf taintR)
open VG.Proof.SlhDsa.AArch64.Sign (SG)
open VG.Impl.SlhDsa.AArch64.Fn (signDetArgs signDetBody)

/-! ## The contract, as the proof uses it -/

/-- `signDeterministicContract`'s precondition with 64 bytes of stack, a fact at a time. -/
structure DG (p : Params) (s : State) : Prop where
  sp : 64 ≤ s.sp.toNat
  rd : s.rd = [⟨s.gpr .x0, p.skLen⟩, ⟨s.gpr .x1, (s.gpr .x2).toNat⟩, ⟨s.gpr .x3, (s.gpr .x4).toNat⟩]
  wr : s.wr = [⟨s.gpr .x5, p.sigLen⟩, ⟨s.gpr .x6, scratchWords * 8⟩]
  sk_sig : Region.Disjoint ⟨s.gpr .x0, p.skLen⟩ ⟨s.gpr .x5, p.sigLen⟩
  sk_scr : Region.Disjoint ⟨s.gpr .x0, p.skLen⟩ ⟨s.gpr .x6, scratchWords * 8⟩
  msg_sig : Region.Disjoint ⟨s.gpr .x1, (s.gpr .x2).toNat⟩ ⟨s.gpr .x5, p.sigLen⟩
  msg_scr : Region.Disjoint ⟨s.gpr .x1, (s.gpr .x2).toNat⟩ ⟨s.gpr .x6, scratchWords * 8⟩
  ctx_sig : Region.Disjoint ⟨s.gpr .x3, (s.gpr .x4).toNat⟩ ⟨s.gpr .x5, p.sigLen⟩
  ctx_scr : Region.Disjoint ⟨s.gpr .x3, (s.gpr .x4).toNat⟩ ⟨s.gpr .x6, scratchWords * 8⟩
  sig_scr : Region.Disjoint ⟨s.gpr .x5, p.sigLen⟩ ⟨s.gpr .x6, scratchWords * 8⟩
  stk_sk : Region.Disjoint (below s.sp 64) ⟨s.gpr .x0, p.skLen⟩
  stk_msg : Region.Disjoint (below s.sp 64) ⟨s.gpr .x1, (s.gpr .x2).toNat⟩
  stk_ctx : Region.Disjoint (below s.sp 64) ⟨s.gpr .x3, (s.gpr .x4).toNat⟩
  stk_sig : Region.Disjoint (below s.sp 64) ⟨s.gpr .x5, p.sigLen⟩
  stk_scr : Region.Disjoint (below s.sp 64) ⟨s.gpr .x6, scratchWords * 8⟩
  f_sk : (s.gpr .x0).toNat + p.skLen ≤ 2 ^ 64
  f_msg : (s.gpr .x1).toNat + (s.gpr .x2).toNat ≤ 2 ^ 64
  f_ctx : (s.gpr .x3).toNat + (s.gpr .x4).toNat ≤ 2 ^ 64
  f_sig : (s.gpr .x5).toNat + p.sigLen ≤ 2 ^ 64
  f_scr : (s.gpr .x6).toNat + scratchWords * 8 ≤ 2 ^ 64

/-- The deterministic signature of the arguments of `s` into the memory `m'`, and the result `r`. -/
def dgOut (p : Params) (s : State) (m' : Mem) (r : BitVec 32) : Prop :=
  match formatMessage (bytesAt s.mem (s.gpr .x3) (s.gpr .x4).toNat) (bytesAt s.mem (s.gpr .x1) (s.gpr .x2).toNat) with
  | none => r = 2 ∧ bytesAt m' (s.gpr .x5) p.sigLen = bytesAt s.mem (s.gpr .x5) p.sigLen
  | some M' => r = 1 ∧ bytesAt m' (s.gpr .x5) p.sigLen = signInternal p M' (bytesAt s.mem (s.gpr .x0) p.skLen)
      (skPkSeed p (bytesAt s.mem (s.gpr .x0) p.skLen))

/-- What a run may leak. -/
def dgLeak (p : Params) (s : State) : List Nat :=
  signMessageLeak p (bytesAt s.mem (s.gpr .x0) p.skLen) (bytesAt s.mem (s.gpr .x1) (s.gpr .x2).toNat)
    (bytesAt s.mem (s.gpr .x3) (s.gpr .x4).toNat) (skPkSeed p (bytesAt s.mem (s.gpr .x0) p.skLen))

def dgK (p : Params) : Contract isa where
  pre s := DG p s
  post s s' := dgOut p s s'.mem ((s'.gpr .x0).setWidth 32)
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.dit = s₂.dit ∧ dgLeak p s₁ = dgLeak p s₂ ∧ s₁.gpr .x0 = s₂.gpr .x0 ∧
    s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧
    s₁.gpr .x5 = s₂.gpr .x5 ∧ s₁.gpr .x6 = s₂.gpr .x6

/-- A state of `signDeterministicContract`'s precondition. -/
def dgSat (p : Params) : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x3 => 0x3000 | .x5 => 0x100000 | .x6 => 0x100000000 | _ => 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩]
  wr := [⟨0x100000, p.sigLen⟩, ⟨0x100000000, scratchWords * 8⟩]

theorem dg_implies {p : Params} (hp : Set7 p) :
    (dgK p).Implies (Spec.SlhDsa.signDeterministicContract p AArch64.abi 64) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ⟨dgSat p, ?_⟩⟩
  · sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, AArch64.abi,
      VG.AArch64.argRegs] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, h⟩
  · sig_post [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, AArch64.abi,
      VG.AArch64.argRegs]
    exact h
  · sig_pub_keep [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, AArch64.abi,
      VG.AArch64.argRegs] at h
    exact h
  · have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; rcases hp with (h | h | h | h | h | h) | h <;> subst h <;> decide
    have hsl : p.sigLen < 2 ^ 20 := by rcases hp with (h | h | h | h | h | h) | h <;> subst h <;> decide
    sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, AArch64.abi,
      VG.AArch64.argRegs, dgSat]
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

/-! ## The arguments of the call -/

theorem n_le {p : Params} (hp : Set7 p) : p.n ≤ 32 := by
  rcases hp with (h | h | h | h | h | h) | h <;> subst h <;> decide

/-- The state after `signDetArgs`, from the state `σ` the frame's body starts in. -/
structure Blk (p : Params) (σ w : State) : Prop where
  gpr : ∀ r, r ∉ [Reg.x5, .x6, .x7] → w.gpr r = σ.gpr r
  x5 : w.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (2 * p.n)
  x6 : w.gpr .x6 = σ.gpr .x5
  x7 : w.gpr .x7 = σ.gpr .x6
  mem : w.mem = σ.mem
  rd : w.rd = σ.rd
  wr : w.wr = σ.wr
  sp : w.sp = σ.sp
  vcs : ∀ r ∈ preservedV, (w.v r).extractLsb' 0 64 = (σ.v r).extractLsb' 0 64

theorem add0 (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

theorem blk_ok {p : Params} (hp : Set7 p) (σ : State) :
    WP isa (.block (signDetArgs p)) σ fun w => Blk p σ w ∧ w.dit = σ.dit := by
  have hn := n_le hp
  refine WP.dit rfl (wp_addImm (by decide) fun s1 o1 e1 => wp_addImm (by decide) fun s2 o2 e2 =>
    wp_addImm (by omega) fun s3 o3 e3 => wp_nil ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [o3.gpr r (by simp [hr.1]), o2.gpr r (by simp [hr.2.1]), o1.gpr r (by simp [hr.2.2])]
  · rw [e3, o2.get .x0, o1.get .x0]
  · rw [o3.get .x6, e2, o1.get .x5, add0]
  · rw [o3.get .x7, o2.get .x7, e1, add0]
  · rw [o3.mem, o2.mem, o1.mem]
  · rw [o3.rd, o2.rd, o1.rd]
  · rw [o3.wr, o2.wr, o1.wr]
  · rw [o3.sp, o2.sp, o1.sp]
  · rw [o3.vcs r hr, o2.vcs r hr, o1.vcs r hr]

/-! ## The callee's entry -/

/-- What the callee reads: the private key, the message, the context and `PK.seed`. -/
def rdOf (p : Params) (σ : State) : List Region :=
  [⟨σ.gpr .x0, p.skLen⟩, ⟨σ.gpr .x1, (σ.gpr .x2).toNat⟩, ⟨σ.gpr .x3, (σ.gpr .x4).toNat⟩,
    ⟨σ.gpr .x0 + BitVec.ofNat 64 (2 * p.n), p.n⟩]

/-- What the callee writes: the signature and the scratch. -/
def wrOf (p : Params) (σ : State) : List Region :=
  [⟨σ.gpr .x5, p.sigLen⟩, ⟨σ.gpr .x6, scratchWords * 8⟩]

/-- The callee's entry `ν`, from the caller's `σ`. -/
structure Nu (p : Params) (σ ν : State) : Prop where
  x0 : ν.gpr .x0 = σ.gpr .x0
  x1 : ν.gpr .x1 = σ.gpr .x1
  x2 : ν.gpr .x2 = σ.gpr .x2
  x3 : ν.gpr .x3 = σ.gpr .x3
  x4 : ν.gpr .x4 = σ.gpr .x4
  x5 : ν.gpr .x5 = σ.gpr .x0 + BitVec.ofNat 64 (2 * p.n)
  x6 : ν.gpr .x6 = σ.gpr .x5
  x7 : ν.gpr .x7 = σ.gpr .x6
  sp : ν.sp = σ.sp - 16
  dit : ν.dit = σ.dit
  rd : ν.rd = rdOf p σ
  wr : ν.wr = wrOf p σ
  mem : Frame [below σ.sp 64] σ.mem ν.mem

/-- The state the frame's body starts in, from `σ`. -/
abbrev pushedS (σ : State) : State :=
  { σ with sp := σ.sp - 16, mem := σ.mem.write (σ.sp - 16) 8 (σ.gpr .x30) }

theorem frame_push (σ : State) : Frame [below σ.sp 64] σ.mem (σ.mem.write (σ.sp - 16) 8 (σ.gpr .x30)) :=
  (Frame.refl _ _).write (List.mem_singleton_self _) _ (below_frame_contains σ.sp 48 (by decide))

theorem nu_of {p : Params} {σ σ₀ w : State} (hσ : σ₀.gpr = σ.gpr ∧ σ₀.sp = σ.sp - 16 ∧ σ₀.dit = σ.dit ∧
    σ₀.mem = σ.mem.write (σ.sp - 16) 8 (σ.gpr .x30)) (hw : Blk p σ₀ w) (hd : w.dit = σ₀.dit) :
    Nu p σ (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)) := by
  obtain ⟨hg, hs, hdi, hm⟩ := hσ
  have g : ∀ r, r ∉ [Reg.x5, .x6, .x7] → r ∉ linkRegs →
      (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)).gpr r = σ.gpr r := fun r h1 h2 => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ h2, hw.gpr r h1, hg]
  refine ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
    g _ (by decide) (by decide), g _ (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hw.x5, hg]
  · rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hw.x6, hg]
  · rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hw.x7, hg]
  · rw [State.withRegions_sp, State.callEntry_sp, hw.sp, hs]
  · rw [State.withRegions_dit, State.callEntry_dit, hd, hdi]
  · rw [State.withRegions_mem, State.callEntry_mem, hw.mem, hm]
    exact frame_push σ

/-- `PK.seed` is in the private key. -/
theorem rnd_sub {p : Params} (a : Addr) :
    Region.Sub ⟨a + BitVec.ofNat 64 (2 * p.n), p.n⟩ ⟨a, p.skLen⟩ :=
  Offset.sub_base _ (by simp only [Params.skLen]; omega)

/-- What the callee may access, the caller may. -/
theorem nu_covers {p : Params} {σ : State} (h : DG p σ) :
    Covers (rdOf p σ ++ wrOf p σ) (σ.rd ++ σ.wr) ∧ Covers (wrOf p σ) σ.wr := by
  have hfsk := h.f_sk
  simp only [Params.skLen] at hfsk
  rw [h.rd, h.wr]
  refine ⟨Covers.of_forall fun r hr => ?_, Covers.of_mem fun r hr => by
    simp only [wrOf, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact hr⟩
  simp only [rdOf, wrOf, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inl =>
    exact Covers.one ⟨⟨σ.gpr .x0, p.skLen⟩, by simp,
      Offset.contains_base _ (by simp only [Params.skLen]; omega) (by omega)⟩
  all_goals exact Covers.of_mem fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp

/-! ## The callee's contract -/

section
variable {p : Params} {σ ν : State}

theorem frame64 {sp : Addr} {m m' : Mem} (hf : Frame [below sp 64] m m') {q : Addr} {N : Nat}
    (hd : Region.Disjoint (below sp 64) ⟨q, N⟩) : bytesAt m' q N = bytesAt m q N :=
  KeyGen.bytesAt_of (Nat.le_refl _) fun a ha =>
    (hf a fun r hr hc => by simp only [List.mem_singleton] at hr; subst hr; exact hd a hc ha).symm

theorem seed_bytes (m : Mem) (a : Addr) :
    bytesAt m (a + BitVec.ofNat 64 (2 * p.n)) p.n = skPkSeed p (bytesAt m a p.skLen) := by
  rw [skPkSeed, show p.skLen = 4 * p.n from rfl, KeyGen.chunk_bytesAt _ _ (by decide : 2 < 4), Nat.mul_comm p.n 2]

theorem toNat_sub16 {x : Addr} (h : 16 ≤ x.toNat) : (x - 16).toNat = x.toNat - 16 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]
  rfl

theorem sg_of (hp : Set7 p) (h : DG p σ) (hn : Nu p σ ν) : SG p ν := by
  have hsp := h.sp
  have hn' := n_le hp
  have hrnd := rnd_sub (p := p) (σ.gpr .x0)
  have hK : Region.Sub (below (σ.sp - 16) 48) (below σ.sp 64) := below_body σ.sp 48
  have h2n : (BitVec.ofNat 64 (2 * p.n)).toNat = 2 * p.n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfsk := h.f_sk
  simp only [Params.skLen] at hfsk
  refine
    { sp := by rw [hn.sp, toNat_sub16 (by omega)]; omega
      rd := by rw [hn.rd, hn.x0, hn.x1, hn.x2, hn.x3, hn.x4, hn.x5]; rfl
      wr := by rw [hn.wr, hn.x6, hn.x7]; rfl
      sk_sig := by rw [hn.x0, hn.x6]; exact h.sk_sig
      sk_scr := by rw [hn.x0, hn.x7]; exact h.sk_scr
      msg_sig := by rw [hn.x1, hn.x2, hn.x6]; exact h.msg_sig
      msg_scr := by rw [hn.x1, hn.x2, hn.x7]; exact h.msg_scr
      ctx_sig := by rw [hn.x3, hn.x4, hn.x6]; exact h.ctx_sig
      ctx_scr := by rw [hn.x3, hn.x4, hn.x7]; exact h.ctx_scr
      rnd_sig := by rw [hn.x5, hn.x6]; exact h.sk_sig.sub_left hrnd
      rnd_scr := by rw [hn.x5, hn.x7]; exact h.sk_scr.sub_left hrnd
      sig_scr := by rw [hn.x6, hn.x7]; exact h.sig_scr
      stk_sk := by rw [hn.sp, hn.x0]; exact h.stk_sk.sub_left hK
      stk_msg := by rw [hn.sp, hn.x1, hn.x2]; exact h.stk_msg.sub_left hK
      stk_ctx := by rw [hn.sp, hn.x3, hn.x4]; exact h.stk_ctx.sub_left hK
      stk_rnd := by rw [hn.sp, hn.x5]; exact (h.stk_sk.sub_left hK).sub_right hrnd
      stk_sig := by rw [hn.sp, hn.x6]; exact h.stk_sig.sub_left hK
      stk_scr := by rw [hn.sp, hn.x7]; exact h.stk_scr.sub_left hK
      f_sk := by rw [hn.x0]; exact h.f_sk
      f_msg := by rw [hn.x1, hn.x2]; exact h.f_msg
      f_ctx := by rw [hn.x3, hn.x4]; exact h.f_ctx
      f_rnd := by rw [hn.x5, BitVec.toNat_add, h2n, Nat.mod_eq_of_lt (by omega)]; omega
      f_sig := by rw [hn.x6]; exact h.f_sig
      f_scr := by rw [hn.x7]; exact h.f_scr }

theorem sg_pre (hs : SG p ν) : (signContract p AArch64.abi 48).pre ν := by
  sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, AArch64.abi, VG.AArch64.argRegs]
  sig_and_intros
  exacts [hs.sp, hs.rd, hs.wr, hs.sk_sig, hs.sk_scr, hs.msg_sig, hs.msg_scr, hs.ctx_sig, hs.ctx_scr,
    hs.rnd_sig, hs.rnd_scr, hs.sig_scr, hs.stk_sk, hs.stk_msg, hs.stk_ctx, hs.stk_rnd, hs.stk_sig, hs.stk_scr,
    hs.f_sk, hs.f_msg, hs.f_ctx, hs.f_rnd, hs.f_sig, hs.f_scr]

/-- The callee's leak is the caller's. -/
theorem nu_leak (h : DG p σ) (hn : Nu p σ ν) :
    signMessageLeak p (bytesAt ν.mem (ν.gpr .x0) p.skLen) (bytesAt ν.mem (ν.gpr .x1) (ν.gpr .x2).toNat)
      (bytesAt ν.mem (ν.gpr .x3) (ν.gpr .x4).toNat) (bytesAt ν.mem (ν.gpr .x5) p.n) = dgLeak p σ := by
  rw [hn.x0, hn.x1, hn.x2, hn.x3, hn.x4, hn.x5, frame64 hn.mem h.stk_sk, frame64 hn.mem h.stk_msg,
    frame64 hn.mem h.stk_ctx, frame64 hn.mem (h.stk_sk.sub_right (rnd_sub (p := p) _)), seed_bytes]
  rfl

theorem sg_pub {σ₁ σ₂ ν₁ ν₂ : State} (h₁ : DG p σ₁) (h₂ : DG p σ₂) (n₁ : Nu p σ₁ ν₁)
    (n₂ : Nu p σ₂ ν₂) (hpub : (dgK p).pub σ₁ σ₂) : (signContract p AArch64.abi 48).pub ν₁ ν₂ := by
  sig_pub [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, AArch64.abi, VG.AArch64.argRegs]
  obtain ⟨psp, pdit, pleak, p0, p1, p2, p3, p4, p5, p6⟩ := hpub
  exact ⟨by rw [n₁.sp, n₂.sp, psp], by rw [n₁.dit, n₂.dit, pdit], by rw [nu_leak h₁ n₁, nu_leak h₂ n₂, pleak],
    by rw [n₁.x0, n₂.x0, p0], by rw [n₁.x1, n₂.x1, p1], by rw [n₁.x2, n₂.x2, p2], by rw [n₁.x3, n₂.x3, p3],
    by rw [n₁.x4, n₂.x4, p4], by rw [n₁.x5, n₂.x5, p0], by rw [n₁.x6, n₂.x6, p5], by rw [n₁.x7, n₂.x7, p6]⟩

/-- The callee's postcondition, as the caller's. -/
theorem post_of (h : DG p σ) (hn : Nu p σ ν) {s₂ : State}
    (hpost : (signContract p AArch64.abi 48).post ν s₂) {m : Mem} {r : BitVec 32}
    (hr : r = (s₂.gpr .x0).setWidth 32) (hm : bytesAt m (σ.gpr .x5) p.sigLen = bytesAt s₂.mem (σ.gpr .x5) p.sigLen) :
    dgOut p σ m r := by
  sig_post [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, AArch64.abi, VG.AArch64.argRegs] at hpost
  rw [hn.x0, hn.x1, hn.x2, hn.x3, hn.x4, hn.x5, hn.x6, frame64 hn.mem h.stk_sk, frame64 hn.mem h.stk_msg,
    frame64 hn.mem h.stk_ctx, frame64 hn.mem (h.stk_sk.sub_right (rnd_sub (p := p) _)), frame64 hn.mem h.stk_sig,
    seed_bytes] at hpost
  unfold dgOut
  rw [hm, hr]
  exact hpost

end

/-! ## `Verified` -/

section
variable {p : Params} {name : String} {body : Prog isa}

theorem pushedS_eq (σ : State) : (pushedS σ).gpr = σ.gpr ∧ (pushedS σ).sp = σ.sp - 16 ∧
    (pushedS σ).dit = σ.dit ∧ (pushedS σ).mem = σ.mem.write (σ.sp - 16) 8 (σ.gpr .x30) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem signDet_wp (hp : Set7 p)
    (hv : ∀ s, (signContract p AArch64.abi 48).pre s → ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
      (signContract p AArch64.abi 48).post s s')
    (hd : body.aarch64Depth ≤ 3) {σ : State} (h : DG p σ) :
    WP isa (signDetBody p name body) σ fun s' => abiPreserved σ s' ∧ dgOut p σ s'.mem ((s'.gpr .x0).setWidth 32) := by
  have hsp := h.sp
  have hdis : ∀ R ∈ σ.wr, Region.Disjoint ⟨σ.sp - 16, 16⟩ R := fun R hR => by
    have hF : Region.Sub ⟨σ.sp - 16, 16⟩ (below σ.sp 64) := below_frame σ.sp 48 (by decide)
    rw [h.wr] at hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact h.stk_sig.sub_left hF
    · exact h.stk_scr.sub_left hF
  refine WP.frameReg (by omega) hdis ?_ (by
    simp only [Code.aarch64Depth]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.max_le.mpr ⟨Nat.zero_le _, hd⟩)) 16)
      (by decide))
  refine WP.seq (WP.mono (blk_ok hp _) fun w ⟨hw, hdit⟩ => ?_)
  have hn := nu_of (pushedS_eq σ) hw hdit
  obtain ⟨hc, hcw⟩ := nu_covers h
  rw [← hw.rd, ← hw.wr] at hc
  rw [← hw.wr] at hcw
  refine WP.callFV hv (sg_pre (sg_of hp h hn)) hc hcw
    (fun t _ _ tsp tf tg tv hpost => fun m u hf => ?_) (by omega)
  have hFr : Region.Sub ⟨σ.sp - 16, 16⟩ (below σ.sp 64) := below_frame σ.sp 48 (by decide)
  refine ⟨⟨fun r hr => ?_, rfl, fun r hr => ?_⟩, ?_⟩
  · by_cases h30 : r = .x30
    · subst h30
      show (t.write .x .x30 (σ.gpr .x30)).gpr .x30 = _
      exact (RegUpd.gpr_write_self t .x .x30 _).trans (BitVec.setWidth_eq _)
    · rw [RegUpd.gpr_write_of_ne _ _ _ h30, tg r hr h30, hw.gpr r (by revert hr h30; revert r; decide)]
  · show ((t.write .x .x30 (σ.gpr .x30)).v r).extractLsb' 0 64 = _
    rw [RegUpd.v_write, tv r hr, hw.vcs r hr]
  · have hb : bytesAt m (σ.gpr .x5) p.sigLen = bytesAt t.mem (σ.gpr .x5) p.sigLen :=
      KeyGen.bytesAt_of (Nat.le_refl _) fun a ha =>
        (hf a fun r hr hc => by
          simp only [List.mem_singleton] at hr; subst hr
          exact h.stk_sig a (hFr a hc) ha).symm
    refine post_of h hn hpost (by rw [RegUpd.gpr_write_of_ne _ _ _ (by decide)]; rfl) hb

theorem blk_ct (hp : Set7 p) {P : State → State → Prop}
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x6], x.gpr r = y.gpr r) :
    RelCT isa P (.block (signDetArgs p)) fun _ _ => True := by
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact taintR _ hr (by taint_decide)

theorem rdOf_eq {σ₁ σ₂ : State} (hpub : (dgK p).pub σ₁ σ₂) : rdOf p σ₂ = rdOf p σ₁ ∧ wrOf p σ₂ = wrOf p σ₁ := by
  obtain ⟨-, -, -, p0, p1, p2, p3, p4, p5, p6⟩ := hpub
  exact ⟨by simp only [rdOf, p0, p1, p2, p3, p4], by simp only [wrOf, p5, p6]⟩

theorem signDet_ct (hp : Set7 p)
    (hv : ∀ s, (signContract p AArch64.abi 48).pre s → ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
      (signContract p AArch64.abi 48).post s s')
    (hct : ConstantTime isa (signContract p AArch64.abi 48).pre (signContract p AArch64.abi 48).pub body) :
    ConstantTime isa (dgK p).pre (dgK p).pub (signDetBody p name body) := by
  intro σ₁ σ₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  have hK₁ : DG p σ₁ := h₁
  have hK₂ : DG p σ₂ := h₂
  have hrw := rdOf_eq hpub
  have hpub' := hpub
  obtain ⟨psp, -, -, p0, p1, p2, p3, p4, p5, p6⟩ := hpub'
  have hc : RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (signDetBody p name body) fun _ _ => True := by
    refine RelCT.pushFrame (R := fun _ _ => True) (fun a b ⟨ha, hb⟩ => by rw [ha, hb, psp]) ?_
    refine RelCT.seq (RelCT.wp (F₁ := fun (w : State) => Blk p (pushed .x30 σ₁) w ∧ w.dit = (pushed .x30 σ₁).dit)
      (F₂ := fun (w : State) => Blk p (pushed .x30 σ₂) w ∧ w.dit = (pushed .x30 σ₂).dit)
      (blk_ct hp fun x y ⟨s, t, ⟨hs, ht⟩, hx, hy⟩ => ⟨by rw [hx, hy, hs, ht]; exact congrArg (· - 16) psp,
        fun r hr => by
          rw [hx, hy, hs, ht]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          show σ₁.gpr r = σ₂.gpr r
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption⟩)
      fun a b ⟨s, t, ⟨hs, ht⟩, ha, hb⟩ => by subst hs ht ha hb; exact ⟨blk_ok hp _, blk_ok hp _⟩) ?_
    have pe : ∀ σ : State, (pushed .x30 σ).gpr = σ.gpr ∧ (pushed .x30 σ).sp = σ.sp - 16 ∧
        (pushed .x30 σ).dit = σ.dit ∧ (pushed .x30 σ).mem = σ.mem.write (σ.sp - 16) 8 (σ.gpr .x30) :=
      fun _ => ⟨rfl, rfl, rfl, rfl⟩
    refine RelCT.call hv hct (rdOf p σ₁) (wrOf p σ₁) fun a b ⟨_, ⟨ha, hda⟩, ⟨hb, hdb⟩⟩ => ?_
    have n₁ := nu_of (pe σ₁) ha hda
    have n₂ := nu_of (pe σ₂) hb hdb
    rw [hrw.1, hrw.2] at n₂
    obtain ⟨c₁, w₁⟩ := nu_covers hK₁
    obtain ⟨c₂, w₂⟩ := nu_covers hK₂
    rw [hrw.1, hrw.2] at c₂
    rw [hrw.2] at w₂
    have ra : a.rd ++ a.wr = σ₁.rd ++ (⟨σ₁.sp - 16, 16⟩ :: σ₁.wr) := by rw [ha.rd, ha.wr]; rfl
    have rb : b.rd ++ b.wr = σ₂.rd ++ (⟨σ₂.sp - 16, 16⟩ :: σ₂.wr) := by rw [hb.rd, hb.wr]; rfl
    refine ⟨sg_pre (sg_of hp hK₁ n₁), sg_pre (sg_of hp hK₂ n₂),
      sg_pub hK₁ hK₂ n₁ n₂ hpub, ?_, ?_, ?_, ?_⟩
    · rw [ra]; exact c₁.trans (Covers.of_mem fun r hr =>
        List.mem_append.mpr ((List.mem_append.mp hr).imp id (List.mem_cons_of_mem _)))
    · rw [ha.wr]; exact w₁.trans (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
    · rw [rb]; exact c₂.trans (Covers.of_mem fun r hr =>
        List.mem_append.mpr ((List.mem_append.mp hr).imp id (List.mem_cons_of_mem _)))
    · rw [hb.wr]; exact w₂.trans (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
  exact (hc _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

theorem signDet_verified (hp : Set7 p) (hv : Verified AArch64.target body (signContract p AArch64.abi 48))
    (hd : body.aarch64Depth ≤ 3) :
    Verified AArch64.target (signDetBody p name body) (signDeterministicContract p AArch64.abi 64) :=
  Verified.of_correct (k := dgK p) (fun s h => by
      obtain ⟨t, s', e, ha, hq⟩ := signDet_wp (name := name) hp hv.1 hd h
      exact ⟨t, s', e, ha, hq⟩)
    (signDet_ct hp hv.1 hv.2.1) (dg_implies hp)

end

/-! ## Without secret residue -/

theorem signDetOk (p : Params) :
    ScrubAllOk (signDeterministicContract p AArch64.abi 64) 64 ((signDeterministicSig p).retBits AArch64.abi.ptrBits) :=
  scrubAllOk_regs (sig := signDeterministicSig p) (Nat.le_of_ble_eq_true rfl) (by decide) (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := KeyGen.bytesAt_of (n := p.sigLen) (Nat.le_refl _) hb.2.2.2.1
      show match formatMessage (Spec.Sha3.bytesAt m ctx ((ArgWord.int AArch64.abi.ptrBits).ofRaw cl).toNat)
          (Spec.Sha3.bytesAt m msg ((ArgWord.int AArch64.abi.ptrBits).ofRaw ml).toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen)
            (skPkSeed p (Spec.Sha3.bytesAt m sk p.skLen))
      rw [e]
      exact h

/-- Signing as emitted has frames at most 48 bytes deep, and writes no PSTATE.DIT. -/
theorem sign_emitted {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Fn.sign p (fnsOf p T set)) = true ∧
      (Impl.SlhDsa.AArch64.Fn.sign p (fnsOf p T set)).aarch64Depth ≤ 3 := by
  obtain ⟨hs, hd⟩ := Sign.sign_side hp T set
  simp only [Impl.SlhDsa.AArch64.Fn.sign, Impl.Scrub.AArch64.scrubAll, Impl.Scrub.AArch64.withRet,
    show ¬ (48 < 16) from by decide, ite_false, sideAll, Code.aarch64Depth, hs, Bool.true_and, Nat.max_le]
  exact ⟨rfl, ⟨⟨⟨hd, Nat.zero_le _⟩, Nat.zero_le _⟩, Nat.le_of_eq rfl⟩⟩

theorem signDet_scrubbed {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set sfx : String)
    (hv : Verified AArch64.target (Impl.SlhDsa.AArch64.Fn.sign p (fnsOf p T set)) (signContract p AArch64.abi 48)) :
    VerifiedScrubbed AArch64.target (Impl.SlhDsa.AArch64.Fn.signDeterministic p (fnsOf p T set) set sfx)
      (signDeterministicContract p AArch64.abi 64) 32 := by
  obtain ⟨hs, hd⟩ := sign_emitted hp T set
  exact verifiedScrubbedClearAll (signDet_verified (.inl hp) hv hd) (signDetOk p) ⟨by decide, by decide, by decide⟩
    (by
      simp only [signDetBody, Code.aarch64Depth, AArch64.Instr.frameUnits]
      have := (Nat.max_le (a := 0)).mpr ⟨Nat.zero_le 3, hd⟩
      omega)
    (by simp only [signDetBody, sideAll, hs, Bool.and_true]; rfl) (.inr (.inl rfl))

theorem signDet_spSafe (p : Params) (f : Impl.SlhDsa.AArch64.Shake.Fns) (set sfx : String) :
    (Impl.SlhDsa.AArch64.Fn.signDeterministic p f set sfx).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_forall (fun _ => rfl) _

/-! The parameter sets, as their registrations name them. -/

theorem signDet128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed AArch64.target
      (Impl.SlhDsa.AArch64.Fn.signDeterministic shake_128s (fnsOf shake_128s T "128s") "128s" T.sfx)
      (signDeterministicShake_128sApi.contract AArch64.abi 64) 32 :=
  signDet_scrubbed (.inl rfl) T _ _ (Sign.sign128s_scrubbed T).verified

theorem signDet128s_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.AArch64.Fn.signDeterministic shake_128s (fnsOf shake_128s T "128s") "128s" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  signDet_spSafe _ _ _ _

theorem signDet128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed AArch64.target
      (Impl.SlhDsa.AArch64.Fn.signDeterministic shake_128f (fnsOf shake_128f T "128f") "128f" T.sfx)
      (signDeterministicShake_128fApi.contract AArch64.abi 64) 32 :=
  signDet_scrubbed (.inr (.inl rfl)) T _ _ (Sign.sign128f_scrubbed T).verified

theorem signDet128f_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.AArch64.Fn.signDeterministic shake_128f (fnsOf shake_128f T "128f") "128f" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  signDet_spSafe _ _ _ _

theorem signDet256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed AArch64.target
      (Impl.SlhDsa.AArch64.Fn.signDeterministic shake_256s (fnsOf shake_256s T "256s") "256s" T.sfx)
      (signDeterministicShake_256sApi.contract AArch64.abi 64) 32 :=
  signDet_scrubbed (.inr (.inr (.inr (.inr (.inl rfl))))) T _ _ (Sign.sign256s_scrubbed T).verified

theorem signDet256s_spSafe (T : Thash4Impl .shake 32) :
    (Impl.SlhDsa.AArch64.Fn.signDeterministic shake_256s (fnsOf shake_256s T "256s") "256s" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  signDet_spSafe _ _ _ _

end VG.Proof.SlhDsa.AArch64.SignDet
