module

-- separate module: deterministic signing, which only its registration file uses

public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSign
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedArgs
import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSignLit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.CallFrame
import VerifiedGarbage.Proof.Framework.X86_64.FrameAlloc
import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Sha3.X86_64.Permute
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.X86_64.ScrubFill
import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSign
public meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubSignLit
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.CallFrame
meta import VerifiedGarbage.Proof.Framework.X86_64.FrameAlloc
meta import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Sha3.X86_64.Permute
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubFill
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# SLH-DSA (SHAKE) on x86-64: deterministic signing

`vg_slhdsa_shake_*_sign_deterministic(sk = rdi, msg = rsi, msg_len = rdx,
ctx = rcx, ctx_len = r8, sig = r9, scratch = [rsp + 8])`
(`Impl.SlhDsa.X86_64.Fn.signDetBody`) calls signing, any code `body` that
meets `signContract` with 152 bytes of stack, from a frame of 16 bytes that
holds its stack arguments, `sig` and `scratch`, with `addrnd = sk + 2n`, the
private key's `PK.seed` (`signDet_verified`). The callee runs with the
permissions of its contract (`nuOf`): the private key, the message, the
context, `PK.seed` and the frame read only, the signature and the scratch
writable. Its leak is its caller's, as `PK.seed` is the private key's bytes
`2n` to `3n - 1` (`skPkSeed`). As emitted, the body is signing as emitted,
and the whole returns without secret residue (`signDet_scrubbed`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.SignDet

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.Sha3.X86_64 (Upd wp_mov wp_movm wp_store wp_addi)
open VG.Proof.SlhDsa.X86_64.KeyGen (Shake6 Sets7 fnsOf)
open VG.Proof.SlhDsa.X86_64.SignTop (SG)
open VG.Impl.SlhDsa.X86_64.Fn (signDetArgs signDetBody)
open VG.Impl.Scrub.X86_64 (VecLevel)

/-! ## The contract, as the proof uses it -/

/-- `signDeterministicContract`'s precondition with 176 bytes of stack, a fact at a time. -/
structure DG (p : Params) (s : State) : Prop where
  sp : 176 ≤ (s.gpr .rsp).toNat
  top : (s.gpr .rsp).toNat + 16 ≤ 2 ^ 64
  rd : s.rd = [⟨s.gpr .rdi, p.skLen⟩, ⟨s.gpr .rsi, (s.gpr .rdx).toNat⟩, ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩,
    ⟨stackArgAddr s 0, 8⟩]
  wr : s.wr = [⟨s.gpr .r9, p.sigLen⟩, ⟨stackArg s 0, scratchWords * 8⟩]
  sk_sig : Region.Disjoint ⟨s.gpr .rdi, p.skLen⟩ ⟨s.gpr .r9, p.sigLen⟩
  sk_scr : Region.Disjoint ⟨s.gpr .rdi, p.skLen⟩ ⟨stackArg s 0, scratchWords * 8⟩
  msg_sig : Region.Disjoint ⟨s.gpr .rsi, (s.gpr .rdx).toNat⟩ ⟨s.gpr .r9, p.sigLen⟩
  msg_scr : Region.Disjoint ⟨s.gpr .rsi, (s.gpr .rdx).toNat⟩ ⟨stackArg s 0, scratchWords * 8⟩
  ctx_sig : Region.Disjoint ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩ ⟨s.gpr .r9, p.sigLen⟩
  ctx_scr : Region.Disjoint ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩ ⟨stackArg s 0, scratchWords * 8⟩
  sig_scr : Region.Disjoint ⟨s.gpr .r9, p.sigLen⟩ ⟨stackArg s 0, scratchWords * 8⟩
  sig_args : Region.Disjoint ⟨s.gpr .r9, p.sigLen⟩ ⟨stackArgAddr s 0, 8⟩
  scr_args : Region.Disjoint ⟨stackArg s 0, scratchWords * 8⟩ ⟨stackArgAddr s 0, 8⟩
  ret_sk : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdi, p.skLen⟩
  ret_msg : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rsi, (s.gpr .rdx).toNat⟩
  ret_ctx : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩
  ret_sig : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .r9, p.sigLen⟩
  ret_scr : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨stackArg s 0, scratchWords * 8⟩
  ret_args : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨stackArgAddr s 0, 8⟩
  stk_sk : Region.Disjoint (below (s.gpr .rsp) 176) ⟨s.gpr .rdi, p.skLen⟩
  stk_msg : Region.Disjoint (below (s.gpr .rsp) 176) ⟨s.gpr .rsi, (s.gpr .rdx).toNat⟩
  stk_ctx : Region.Disjoint (below (s.gpr .rsp) 176) ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩
  stk_sig : Region.Disjoint (below (s.gpr .rsp) 176) ⟨s.gpr .r9, p.sigLen⟩
  stk_scr : Region.Disjoint (below (s.gpr .rsp) 176) ⟨stackArg s 0, scratchWords * 8⟩
  stk_args : Region.Disjoint (below (s.gpr .rsp) 176) ⟨stackArgAddr s 0, 8⟩
  f_sk : (s.gpr .rdi).toNat + p.skLen ≤ 2 ^ 64
  f_msg : (s.gpr .rsi).toNat + (s.gpr .rdx).toNat ≤ 2 ^ 64
  f_ctx : (s.gpr .rcx).toNat + (s.gpr .r8).toNat ≤ 2 ^ 64
  f_sig : (s.gpr .r9).toNat + p.sigLen ≤ 2 ^ 64
  f_scr : (stackArg s 0).toNat + scratchWords * 8 ≤ 2 ^ 64

/-- The deterministic signature of the arguments of `s` into the memory `m'`, and the result `r`. -/
def dgOut (p : Params) (s : State) (m' : Mem) (r : BitVec 32) : Prop :=
  match formatMessage (bytesAt s.mem (s.gpr .rcx) (s.gpr .r8).toNat) (bytesAt s.mem (s.gpr .rsi) (s.gpr .rdx).toNat) with
  | none => r = 2 ∧ bytesAt m' (s.gpr .r9) p.sigLen = bytesAt s.mem (s.gpr .r9) p.sigLen
  | some M' => r = 1 ∧ bytesAt m' (s.gpr .r9) p.sigLen = signInternal p M' (bytesAt s.mem (s.gpr .rdi) p.skLen)
      (skPkSeed p (bytesAt s.mem (s.gpr .rdi) p.skLen))

/-- What a run may leak. -/
def dgLeak (p : Params) (s : State) : List Nat :=
  signMessageLeak p (bytesAt s.mem (s.gpr .rdi) p.skLen) (bytesAt s.mem (s.gpr .rsi) (s.gpr .rdx).toNat)
    (bytesAt s.mem (s.gpr .rcx) (s.gpr .r8).toNat) (skPkSeed p (bytesAt s.mem (s.gpr .rdi) p.skLen))

def dgK (p : Params) : Contract isa where
  pre s := DG p s
  post s s' := dgOut p s s'.mem ((s'.gpr .rax).setWidth 32)
  pub s₁ s₂ := s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.mxcsr = s₂.mxcsr ∧ dgLeak p s₁ = dgLeak p s₂ ∧ s₁.gpr .rdi = s₂.gpr .rdi ∧
    s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧
    s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧ stackArg s₁ 0 = stackArg s₂ 0

/-- A state of `signDeterministicContract`'s precondition: the stack at the
top of memory, the signature at `2 ^ 32` and the scratch at `0x10000`. -/
def dgSat (p : Params) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rcx => 0x3000 | .r9 => BitVec.ofNat 64 (2 ^ 32)
    | .rsp => BitVec.ofNat 64 (2 ^ 64 - 32)
    | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := SignTop.sgMem
  rd := [⟨0x1000, p.skLen⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨BitVec.ofNat 64 (2 ^ 64 - 24), 8⟩]
  wr := [⟨BitVec.ofNat 64 (2 ^ 32), p.sigLen⟩, ⟨0x10000, scratchWords * 8⟩]

theorem dgSat_arg0 (p : Params) : stackArg (dgSat p) 0 = 0x10000 := SignTop.sgMem_0

/-- `dgSat` meets `signDeterministicContract`'s precondition with any stack
that fits below it. -/
theorem dg_sat {p : Params} (hp : Sets7 p) (n : Nat) (hs : n + 1 < 2 ^ 63) :
    ∃ s, (Spec.SlhDsa.signDeterministicContract p X86_64.abi (n + 1)).pre s := by
  refine ⟨dgSat p, ?_⟩
  have hsk : p.skLen ≤ 128 := by simp only [Params.skLen]; rcases hp with h | h | h | h | h | h | h <;> subst h <;> decide
  have hsl : p.sigLen < 2 ^ 20 := by rcases hp with h | h | h | h | h | h | h <;> subst h <;> decide
  have hsw : scratchWords * 8 = 65536 := rfl
  sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, X86_64.abi,
    VG.X86_64.argRegs, List.range, List.range.loop, dgSat_arg0]
  have ea : stackArgAddr (dgSat p) 0 = BitVec.ofNat 64 (2 ^ 64 - 24) := rfl
  have e1 : (0x1000 : Addr).toNat = 0x1000 := rfl
  have e2 : (0x2000 : Addr).toNat = 0x2000 := rfl
  have e3 : (0x3000 : Addr).toNat = 0x3000 := rfl
  have e5 : (0x10000 : Addr).toNat = 0x10000 := rfl
  have e6 : (BitVec.ofNat 64 (2 ^ 32)).toNat = 2 ^ 32 := rfl
  have e7 : (BitVec.ofNat 64 (2 ^ 64 - 24)).toNat = 2 ^ 64 - 24 := rfl
  have e8 : (BitVec.ofNat 64 (2 ^ 64 - 32)).toNat = 2 ^ 64 - 32 := rfl
  have e0 : (0 : BitVec 64).toNat = 0 := rfl
  have e9 : (BitVec.ofNat 64 (2 ^ 64 - 32) - BitVec.ofNat 64 (n + 1)).toNat = 2 ^ 64 - 32 - (n + 1) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e8, BitVec.toNat_ofNat]; omega), e8, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  sig_and_intros
  all_goals try rw [ea]
  all_goals first
    | omega
    | (apply Offset.disjoint_of_le <;> dsimp only <;> omega)
    | (apply Region.Disjoint.symm; apply Offset.disjoint_of_le <;> dsimp only <;> omega)
    | rfl

theorem dg_implies {p : Params} (hp : Sets7 p) :
    (dgK p).Implies (Spec.SlhDsa.signDeterministicContract p X86_64.abi 176) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, dg_sat hp 175 (by decide)⟩
  · sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, X86_64.abi,
      VG.X86_64.argRegs, List.range, List.range.loop] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27
      a28 a29
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23,
      a24, a25, a26, a27, a28, a29, h⟩
  · sig_post [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, X86_64.abi,
      VG.X86_64.argRegs, List.range, List.range.loop]
    exact h
  · sig_pub_keep [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, X86_64.abi,
      VG.X86_64.argRegs, List.range, List.range.loop] at h
    exact h

/-! ## Addresses -/

theorem toNat_sub' (x : Addr) {n : Nat} (h : n ≤ x.toNat) : (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have := x.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem ea_stk (s : State) (d : Nat) :
    s.ea (Impl.SlhDsa.X86_64.Shake.stk d) = s.gpr .rsp + BitVec.ofNat 64 d := by
  show s.gpr .rsp + BitVec.ofInt 64 (d : Int) = _
  rw [ofInt_natCast]

theorem sub_sub' (x : Addr) (a b : Nat) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.sub_sub, BitVec.ofNat_add]

theorem sub_add_ge (x : Addr) {a b : Nat} (h : a ≤ b) :
    x - BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (b - a) := by
  rw [show BitVec.ofNat 64 b = BitVec.ofNat 64 a + BitVec.ofNat 64 (b - a) by
    rw [← BitVec.ofNat_add, Nat.add_sub_cancel' h], ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem sub_add' (x : Addr) {a b : Nat} (h : b ≤ a) :
    x - BitVec.ofNat 64 a + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  rw [show x - BitVec.ofNat 64 a = x - BitVec.ofNat 64 (a - b) - BitVec.ofNat 64 b by
    rw [sub_sub', Nat.sub_add_cancel h], BitVec.sub_add_cancel]

/-- Two ranges below `p` that do not overlap. -/
theorem below_disj (p : Addr) {a n b k : Nat} (ha : a ≤ 176) (hb : b ≤ 176)
    (h : 176 - a + n ≤ 176 - b ∨ 176 - b + k ≤ 176 - a) (hn : 176 - a + n ≤ 2 ^ 64) (hk : 176 - b + k ≤ 2 ^ 64) :
    Region.Disjoint ⟨p - BitVec.ofNat 64 a, n⟩ ⟨p - BitVec.ofNat 64 b, k⟩ := fun x h₁ h₂ =>
  Offset.sep_below p 176 ha hb h hn hk x (by simp only [Region.Contains] at h₁; omega)
    (by simp only [Region.Contains] at h₂; omega)

theorem sk_n {p : Params} (hp : Sets7 p) : p.n = 16 ∨ p.n = 24 ∨ p.n = 32 := by
  rcases hp with h | h | h | h | h | h | h <;> subst h <;> decide

theorem signExtend_2n {p : Params} (hp : Sets7 p) :
    (BitVec.ofNat 32 (2 * p.n)).signExtend 64 = BitVec.ofNat 64 (2 * p.n) := by
  rcases hp with h | h | h | h | h | h | h <;> subst h <;> decide

/-! ## The arguments of the call -/

/-- The state after `signDetArgs`, from the state `σ` on entry. -/
structure Blk (p : Params) (σ w : State) : Prop where
  gpr : ∀ r, r ≠ .rax → r ≠ .r9 → r ≠ .rsp → w.gpr r = σ.gpr r
  rsp : w.gpr .rsp = σ.gpr .rsp - BitVec.ofNat 64 16
  r9 : w.gpr .r9 = σ.gpr .rdi + BitVec.ofNat 64 (2 * p.n)
  rd : w.rd = σ.rd
  wr : w.wr = ⟨σ.gpr .rsp - BitVec.ofNat 64 16, 16⟩ :: σ.wr
  mem : w.mem = (σ.mem.writeW (σ.gpr .rsp - BitVec.ofNat 64 8) (stackArg σ 0)).writeW
    (σ.gpr .rsp - BitVec.ofNat 64 16) (σ.gpr .r9)

theorem blk_ok {p : Params} (hp : Sets7 p) {σ : State} (h : DG p σ) :
    WP isa (.block (signDetArgs p)) (allocState 16 σ) fun w => Blk p σ w ∧ w.mxcsr = σ.mxcsr := by
  have hu : (allocState 16 σ).gpr .rsp = σ.gpr .rsp - BitVec.ofNat 64 16 := allocState_rsp' ..
  have hF : (⟨σ.gpr .rsp - BitVec.ofNat 64 16, 16⟩ : Region) ∈ (allocState 16 σ).wr := List.mem_cons_self ..
  have hA : stackArgAddr σ 0 = σ.gpr .rsp + BitVec.ofNat 64 8 := rfl
  refine WP.mxcsr (c := .block (signDetArgs p)) rfl ?_
  refine wp_movm (a := stackArgAddr σ 0) (by rw [ea_stk, hu, hA, sub_add_ge _ (by decide : 16 ≤ 24)])
    ⟨_, List.mem_append_left _ (by show _ ∈ σ.rd; rw [h.rd]; simp), Region.contains_self _ _⟩ fun s1 h1 => ?_
  refine wp_store (a := σ.gpr .rsp - BitVec.ofNat 64 8)
    (by rw [ea_stk, h1.other _ (by decide), hu, sub_add' _ (by decide : 8 ≤ 16)])
    ⟨_, by rw [h1.wr]; exact hF, Offset.contains_below _ (a := 8) (b := 16) (by decide) (by decide) (by decide)⟩
    fun s2 g2 m2 rd2 wr2 => ?_
  refine wp_store (a := σ.gpr .rsp - BitVec.ofNat 64 16)
    (by rw [ea_stk, g2, h1.other _ (by decide), hu]; exact BitVec.add_zero _)
    ⟨_, by rw [wr2, h1.wr]; exact hF, Offset.contains_below _ (a := 16) (b := 16) (by decide) (by decide) (by decide)⟩
    fun s3 g3 m3 rd3 wr3 => ?_
  refine wp_mov fun s4 h4 => wp_addi fun s5 h5 => WP.block_nil ⟨fun r r1 r2 r3 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h5.other r r2, h4.other r r2, g3, g2, h1.other r r1, allocState_gpr' _ _ r3]
  · rw [h5.other _ (by decide), h4.other _ (by decide), g3, g2, h1.other _ (by decide), hu]
  · rw [h5.gpr, h4.gpr, signExtend_2n hp, g3, g2, h1.other _ (by decide), allocState_gpr' _ _ (by decide)]
  · rw [h5.rd, h4.rd, rd3, rd2, h1.rd]; rfl
  · rw [h5.wr, h4.wr, wr3, wr2, h1.wr]; rfl
  · rw [h5.mem, h4.mem, m3, g2, m2, h1.mem, h1.gpr, h1.other _ (by decide), allocState_gpr' _ _ (by decide)]; rfl

/-- `signDetArgs` writes only within the 176 bytes below the stack pointer. -/
theorem blk_frame {p : Params} {σ w : State} (hw : Blk p σ w) : Frame [below (σ.gpr .rsp) 176] σ.mem w.mem := by
  rw [hw.mem]
  exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
    (Offset.contains_below _ (a := 8) (b := 176) (by decide) (by decide) (by decide))).writeW
    (List.mem_singleton_self _) _ (Offset.contains_below _ (a := 16) (b := 176) (by decide) (by decide) (by decide))

/-! ## The callee's entry -/

/-- What the callee reads: the private key, the message, the context, `PK.seed` and the frame. -/
def rdOf (p : Params) (σ : State) : List Region :=
  [⟨σ.gpr .rdi, p.skLen⟩, ⟨σ.gpr .rsi, (σ.gpr .rdx).toNat⟩, ⟨σ.gpr .rcx, (σ.gpr .r8).toNat⟩,
    ⟨σ.gpr .rdi + BitVec.ofNat 64 (2 * p.n), p.n⟩, ⟨σ.gpr .rsp - BitVec.ofNat 64 16, 16⟩]

/-- What the callee writes: the signature and the scratch. -/
def wrOf (p : Params) (σ : State) : List Region :=
  [⟨σ.gpr .r9, p.sigLen⟩, ⟨stackArg σ 0, scratchWords * 8⟩]

/-- The callee's entry `ν`, from the caller's `σ`. -/
structure Nu (p : Params) (σ ν : State) : Prop where
  rdi : ν.gpr .rdi = σ.gpr .rdi
  rsi : ν.gpr .rsi = σ.gpr .rsi
  rdx : ν.gpr .rdx = σ.gpr .rdx
  rcx : ν.gpr .rcx = σ.gpr .rcx
  r8 : ν.gpr .r8 = σ.gpr .r8
  r9 : ν.gpr .r9 = σ.gpr .rdi + BitVec.ofNat 64 (2 * p.n)
  rsp : ν.gpr .rsp = σ.gpr .rsp - BitVec.ofNat 64 24
  rd : ν.rd = rdOf p σ
  wr : ν.wr = wrOf p σ
  aa : stackArgAddr ν 0 = σ.gpr .rsp - BitVec.ofNat 64 16
  a0 : stackArg ν 0 = σ.gpr .r9
  a1 : stackArg ν 1 = stackArg σ 0
  mx : ν.mxcsr = σ.mxcsr
  mem : Frame [below (σ.gpr .rsp) 176] σ.mem ν.mem

theorem nu_of {p : Params} {σ w : State} (hw : Blk p σ w) (hmx : w.mxcsr = σ.mxcsr) :
    Nu p σ (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)) := by
  have hr : w.gpr .rsp - 8 = σ.gpr .rsp - BitVec.ofNat 64 24 := by rw [hw.rsp]; exact sub_sub' _ 16 8
  have hm : (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)).mem =
      ((σ.mem.writeW (σ.gpr .rsp - BitVec.ofNat 64 8) (stackArg σ 0)).writeW (σ.gpr .rsp - BitVec.ofNat 64 16)
        (σ.gpr .r9)).writeW (σ.gpr .rsp - BitVec.ofNat 64 24) (w.unknowns 0) := by
    rw [State.withRegions_mem, State.callEntry_mem, hr, hw.mem]
  have g : ∀ r, r ≠ .rax → r ≠ .r9 → r ≠ .rsp →
      (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)).gpr r = σ.gpr r := fun r h1 h2 h3 => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ h3, hw.gpr r h1 h2 h3]
  have hsp : (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)).gpr .rsp = σ.gpr .rsp - BitVec.ofNat 64 24 := by
    rw [State.withRegions_gpr, State.callEntry_rsp, hr]
  have s1 : Mem.Sep (σ.gpr .rsp - BitVec.ofNat 64 16) (64 / 8) (σ.gpr .rsp - BitVec.ofNat 64 24) (64 / 8) :=
    Offset.sep_below _ 176 (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 : Mem.Sep (σ.gpr .rsp - BitVec.ofNat 64 8) (64 / 8) (σ.gpr .rsp - BitVec.ofNat 64 24) (64 / 8) :=
    Offset.sep_below _ 176 (by decide) (by decide) (by decide) (by decide) (by decide)
  have s3 : Mem.Sep (σ.gpr .rsp - BitVec.ofNat 64 8) (64 / 8) (σ.gpr .rsp - BitVec.ofNat 64 16) (64 / 8) :=
    Offset.sep_below _ 176 (by decide) (by decide) (by decide) (by decide) (by decide)
  have haa : stackArgAddr (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)) 0 = σ.gpr .rsp - BitVec.ofNat 64 16 := by
    show _ + BitVec.ofNat 64 8 = _
    rw [hsp, sub_add' _ (by decide : 8 ≤ 24)]
  have ha1 : stackArgAddr (w.callEntry.withRegions (rdOf p σ) (wrOf p σ)) 1 = σ.gpr .rsp - BitVec.ofNat 64 8 := by
    show _ + BitVec.ofNat 64 16 = _
    rw [hsp, sub_add' _ (by decide : 16 ≤ 24)]
  refine ⟨g _ (by decide) (by decide) (by decide), g _ (by decide) (by decide) (by decide),
    g _ (by decide) (by decide) (by decide), g _ (by decide) (by decide) (by decide),
    g _ (by decide) (by decide) (by decide), ?_, hsp, rfl, rfl, haa, ?_, ?_, hmx, ?_⟩
  · rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), hw.r9]
  · show Mem.readW _ _ 64 = _
    rw [haa, hm, Mem.readW_writeW_sep s1 (by decide), Mem.readW_writeW_self64]
  · show Mem.readW _ _ 64 = _
    rw [ha1, hm, Mem.readW_writeW_sep s2 (by decide), Mem.readW_writeW_sep s3 (by decide),
      Mem.readW_writeW_self64]
  · rw [hm]
    exact (((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains_below _ (a := 8) (b := 176) (by decide) (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (Offset.contains_below _ (a := 16) (b := 176) (by decide) (by decide)
        (by decide))).writeW (List.mem_singleton_self _) _
      (Offset.contains_below _ (a := 24) (b := 176) (by decide) (by decide) (by decide))

/-- What the callee may access, the caller may. -/
theorem nu_covers {p : Params} (hp : Sets7 p) {σ w : State} (h : DG p σ) (hw : Blk p σ w) :
    Covers (rdOf p σ ++ wrOf p σ) (w.rd ++ w.wr) ∧ Covers (wrOf p σ) w.wr := by
  have hn := sk_n hp
  rw [hw.rd, hw.wr, h.rd, h.wr]
  refine ⟨Covers.of_forall fun r hr => ?_, Covers.of_mem fun r hr => by simp only [wrOf, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact .inr hr⟩
  simp only [rdOf, wrOf, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inl =>
    exact Covers.one ⟨⟨σ.gpr .rdi, p.skLen⟩, by simp,
      Offset.contains_base _ (by simp only [Params.skLen]; omega) (by omega)⟩
  all_goals exact Covers.of_mem fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp

/-! ## The callee's contract -/

section
variable {p : Params} {σ ν : State}

/-- Bytes outside the 176 below the stack pointer are as they were. -/
theorem frame_bytes {sp : Addr} {rs : List Region} {m m' : Mem} (hf : Frame rs m m')
    (hs : ∀ r ∈ rs, Region.Sub r (below sp 176)) {q : Addr} {N : Nat}
    (hd : Region.Disjoint (below sp 176) ⟨q, N⟩) : bytesAt m' q N = bytesAt m q N :=
  KeyGen.bytesAt_of (Nat.le_refl _) fun a ha => (hf a fun r hr hc => hd a (hs r hr a hc) ha).symm

theorem frame176 {sp : Addr} {m m' : Mem} (hf : Frame [below sp 176] m m') {q : Addr} {N : Nat}
    (hd : Region.Disjoint (below sp 176) ⟨q, N⟩) : bytesAt m' q N = bytesAt m q N :=
  frame_bytes hf (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact fun _ h => h) hd

theorem rnd_sub (a : Addr) :
    Region.Sub ⟨a + BitVec.ofNat 64 (2 * p.n), p.n⟩ ⟨a, p.skLen⟩ :=
  Offset.sub_base _ (by simp only [Params.skLen]; omega)

theorem seed_bytes (m : Mem) (a : Addr) :
    bytesAt m (a + BitVec.ofNat 64 (2 * p.n)) p.n = skPkSeed p (bytesAt m a p.skLen) := by
  rw [skPkSeed, show p.skLen = 4 * p.n from rfl, KeyGen.chunk_bytesAt _ _ (by decide : 2 < 4), Nat.mul_comm p.n 2]

theorem sg_of (hp : Sets7 p) (h : DG p σ) (hn : Nu p σ ν) : SG p 152 ν := by
  have hsp := h.sp
  have hlt := (σ.gpr .rsp).isLt
  have hn' := sk_n hp
  have hrnd := rnd_sub (p := p) (σ.gpr .rdi)
  have hF : Region.Sub ⟨σ.gpr .rsp - BitVec.ofNat 64 16, 16⟩ (below (σ.gpr .rsp) 176) :=
    Offset.sub_below _ (by decide) (by decide)
  have hR : Region.Sub ⟨σ.gpr .rsp - BitVec.ofNat 64 24, 8⟩ (below (σ.gpr .rsp) 176) :=
    Offset.sub_below _ (by decide) (by decide)
  have hK : Region.Sub (below (σ.gpr .rsp - BitVec.ofNat 64 24) 152) (below (σ.gpr .rsp) 176) :=
    below_below _ 24 152
  have hKF : Region.Disjoint (below (σ.gpr .rsp - BitVec.ofNat 64 24) 152) ⟨σ.gpr .rsp - BitVec.ofNat 64 16, 16⟩ := by
    show Region.Disjoint ⟨σ.gpr .rsp - BitVec.ofNat 64 24 - BitVec.ofNat 64 152, 152⟩ _
    rw [sub_sub']
    exact below_disj _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRF : Region.Disjoint ⟨σ.gpr .rsp - BitVec.ofNat 64 24, 8⟩ ⟨σ.gpr .rsp - BitVec.ofNat 64 16, 16⟩ :=
    below_disj _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2n : (BitVec.ofNat 64 (2 * p.n)).toNat = 2 * p.n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfsk := h.f_sk
  simp only [Params.skLen] at hfsk
  refine
    { sp := by rw [hn.rsp, toNat_sub' _ (by omega)]; omega
      top := by rw [hn.rsp, toNat_sub' _ (by omega)]; omega
      rd := by rw [hn.rd, hn.rdi, hn.rsi, hn.rdx, hn.rcx, hn.r8, hn.r9, hn.aa]; rfl
      wr := by rw [hn.wr, hn.a0, hn.a1]; rfl
      sk_sig := by rw [hn.rdi, hn.a0]; exact h.sk_sig
      sk_scr := by rw [hn.rdi, hn.a1]; exact h.sk_scr
      msg_sig := by rw [hn.rsi, hn.rdx, hn.a0]; exact h.msg_sig
      msg_scr := by rw [hn.rsi, hn.rdx, hn.a1]; exact h.msg_scr
      ctx_sig := by rw [hn.rcx, hn.r8, hn.a0]; exact h.ctx_sig
      ctx_scr := by rw [hn.rcx, hn.r8, hn.a1]; exact h.ctx_scr
      rnd_sig := by rw [hn.r9, hn.a0]; exact h.sk_sig.sub_left hrnd
      rnd_scr := by rw [hn.r9, hn.a1]; exact h.sk_scr.sub_left hrnd
      sig_scr := by rw [hn.a0, hn.a1]; exact h.sig_scr
      sig_args := by rw [hn.a0, hn.aa]; exact h.stk_sig.symm.sub_right hF
      scr_args := by rw [hn.a1, hn.aa]; exact h.stk_scr.symm.sub_right hF
      ret_sk := by rw [hn.rsp, hn.rdi]; exact h.stk_sk.sub_left hR
      ret_msg := by rw [hn.rsp, hn.rsi, hn.rdx]; exact h.stk_msg.sub_left hR
      ret_ctx := by rw [hn.rsp, hn.rcx, hn.r8]; exact h.stk_ctx.sub_left hR
      ret_rnd := by rw [hn.rsp, hn.r9]; exact (h.stk_sk.sub_left hR).sub_right hrnd
      ret_sig := by rw [hn.rsp, hn.a0]; exact h.stk_sig.sub_left hR
      ret_scr := by rw [hn.rsp, hn.a1]; exact h.stk_scr.sub_left hR
      ret_args := by rw [hn.rsp, hn.aa]; exact hRF
      stk_sk := by rw [hn.rsp, hn.rdi]; exact h.stk_sk.sub_left hK
      stk_msg := by rw [hn.rsp, hn.rsi, hn.rdx]; exact h.stk_msg.sub_left hK
      stk_ctx := by rw [hn.rsp, hn.rcx, hn.r8]; exact h.stk_ctx.sub_left hK
      stk_rnd := by rw [hn.rsp, hn.r9]; exact (h.stk_sk.sub_left hK).sub_right hrnd
      stk_sig := by rw [hn.rsp, hn.a0]; exact h.stk_sig.sub_left hK
      stk_scr := by rw [hn.rsp, hn.a1]; exact h.stk_scr.sub_left hK
      stk_args := by rw [hn.rsp, hn.aa]; exact hKF
      f_sk := by rw [hn.rdi]; exact h.f_sk
      f_msg := by rw [hn.rsi, hn.rdx]; exact h.f_msg
      f_ctx := by rw [hn.rcx, hn.r8]; exact h.f_ctx
      f_rnd := by
        rw [hn.r9, BitVec.toNat_add, h2n, Nat.mod_eq_of_lt (by omega)]; omega
      f_sig := by rw [hn.a0]; exact h.f_sig
      f_scr := by rw [hn.a1]; exact h.f_scr }

theorem sg_pre (hs : SG p 152 ν) : (signContract p X86_64.abi 152).pre ν := by
  sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, X86_64.abi, VG.X86_64.argRegs, List.range,
    List.range.loop]
  sig_and_intros
  exacts [hs.sp, hs.top, hs.rd, hs.wr, hs.sk_sig, hs.sk_scr, hs.msg_sig, hs.msg_scr, hs.ctx_sig, hs.ctx_scr,
    hs.rnd_sig, hs.rnd_scr, hs.sig_scr, hs.sig_args, hs.scr_args, hs.ret_sk, hs.ret_msg, hs.ret_ctx, hs.ret_rnd,
    hs.ret_sig, hs.ret_scr, hs.ret_args, hs.stk_sk, hs.stk_msg, hs.stk_ctx, hs.stk_rnd, hs.stk_sig, hs.stk_scr,
    hs.stk_args, hs.f_sk, hs.f_msg, hs.f_ctx, hs.f_rnd, hs.f_sig, hs.f_scr]

/-- The callee's leak is the caller's. -/
theorem nu_leak (h : DG p σ) (hn : Nu p σ ν) :
    signMessageLeak p (bytesAt ν.mem (ν.gpr .rdi) p.skLen) (bytesAt ν.mem (ν.gpr .rsi) (ν.gpr .rdx).toNat)
      (bytesAt ν.mem (ν.gpr .rcx) (ν.gpr .r8).toNat) (bytesAt ν.mem (ν.gpr .r9) p.n) = dgLeak p σ := by
  rw [hn.rdi, hn.rsi, hn.rdx, hn.rcx, hn.r8, hn.r9, frame176 hn.mem h.stk_sk, frame176 hn.mem h.stk_msg,
    frame176 hn.mem h.stk_ctx, frame176 hn.mem (h.stk_sk.sub_right (rnd_sub (p := p) _)), seed_bytes]
  rfl

theorem sg_pub {σ₁ σ₂ ν₁ ν₂ : State} (h₁ : DG p σ₁) (h₂ : DG p σ₂) (n₁ : Nu p σ₁ ν₁)
    (n₂ : Nu p σ₂ ν₂) (hpub : (dgK p).pub σ₁ σ₂) : (signContract p X86_64.abi 152).pub ν₁ ν₂ := by
  sig_pub [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, X86_64.abi, VG.X86_64.argRegs, List.range,
    List.range.loop]
  obtain ⟨psp, pmx, pleak, pdi, psi, pdx, pcx, p8, p9, pa0⟩ := hpub
  exact ⟨by rw [n₁.rsp, n₂.rsp, psp], by rw [n₁.mx, n₂.mx, pmx], by rw [nu_leak h₁ n₁, nu_leak h₂ n₂, pleak],
    by rw [n₁.rdi, n₂.rdi, pdi], by rw [n₁.rsi, n₂.rsi, psi], by rw [n₁.rdx, n₂.rdx, pdx],
    by rw [n₁.rcx, n₂.rcx, pcx], by rw [n₁.r8, n₂.r8, p8], by rw [n₁.r9, n₂.r9, pdi],
    by rw [n₁.a0, n₂.a0, p9], by rw [n₁.a1, n₂.a1, pa0]⟩

/-- The callee's postcondition, as the caller's. -/
theorem post_of (h : DG p σ) (hn : Nu p σ ν) {s₂ : State}
    (hpost : (signContract p X86_64.abi 152).post ν s₂) {m : Mem} {r : BitVec 32}
    (hr : r = (s₂.gpr .rax).setWidth 32) (hm : bytesAt m (σ.gpr .r9) p.sigLen = bytesAt s₂.mem (σ.gpr .r9) p.sigLen) :
    dgOut p σ m r := by
  sig_post [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, X86_64.abi, VG.X86_64.argRegs, List.range,
    List.range.loop] at hpost
  rw [hn.rdi, hn.rsi, hn.rdx, hn.rcx, hn.r8, hn.r9, hn.a0, frame176 hn.mem h.stk_sk, frame176 hn.mem h.stk_msg,
    frame176 hn.mem h.stk_ctx, frame176 hn.mem (h.stk_sk.sub_right (rnd_sub (p := p) _)), frame176 hn.mem h.stk_sig,
    seed_bytes] at hpost
  unfold dgOut
  rw [hm, hr]
  exact hpost

end

/-! ## `Verified` -/

section
variable {p : Params} {name : String} {body : Prog isa}

theorem signDet_wp (hp : Sets7 p)
    (hv : ∀ s, (signContract p X86_64.abi 152).pre s → ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
      (signContract p X86_64.abi 152).post s s')
    (hsp : SpSafe body) (hd : body.x86_64Depth ≤ 152) {σ : State} (h : DG p σ) :
    WP isa (signDetBody p name body) σ fun s' => abiPreserved σ s' ∧ dgOut p σ s'.mem ((s'.gpr .rax).setWidth 32) := by
  have hsp1 := h.sp
  have hlt := (σ.gpr .rsp).isLt
  refine sub_frame_ok (bytes := 16) (by decide) (by omega) (WP.seq (WP.mono (blk_ok hp h) fun w ⟨hw, hmx⟩ => ?_))
  have hn := nu_of hw hmx
  obtain ⟨hc, hcw⟩ := nu_covers hp h hw
  refine WP.callF hv hsp (by omega) (sg_pre (sg_of hp h hn)) hc hcw
    fun t _ twr tcs tf ⟨s₂, hm2, hg2, hpost⟩ tmx => ?_
  have trsp : t.gpr .rsp = σ.gpr .rsp - BitVec.ofNat 64 16 := by rw [tcs _ (by decide), hw.rsp]
  refine ⟨by rw [trsp]; rfl, by rw [twr, hw.wr]; rfl, fun m u hf => ?_⟩
  have fg : ∀ r, r ≠ .rsp → ({ freeState 16 t.undefFlags with mem := m, unknowns := u } : State).gpr r = t.gpr r :=
    fun r hr => by simp [freeState, State.undefFlags, State.setReg, State.setFlags, hr]
  have fsp : ({ freeState 16 t.undefFlags with mem := m, unknowns := u } : State).gpr .rsp = σ.gpr .rsp :=
    freeState_rsp (by rw [show t.undefFlags.gpr .rsp = t.gpr .rsp from rfl, trsp]; rfl)
  have hFr : Region.Sub ⟨σ.gpr .rsp - BitVec.ofNat 64 16, 16⟩ (below (σ.gpr .rsp) 176) :=
    Offset.sub_below _ (by decide) (by decide)
  have hKr : Region.Sub (below (w.gpr .rsp) (body.x86_64Depth + 8)) (below (σ.gpr .rsp) 176) := by
    rw [hw.rsp]
    exact fun x hx => below_sub (sp := σ.gpr .rsp) (by omega) (by decide) x (below_below _ 16 _ x hx)
  have hd0 : Region.Disjoint ⟨σ.gpr .rsp, 8⟩ (below (σ.gpr .rsp) 176) := Offset.base_disjoint_below _ (by omega)
  refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inl => exact fsp
    all_goals rw [fg _ (by decide), tcs _ (by decide), hw.gpr _ (by decide) (by decide) (by decide)]
  · show m.readW _ 64 = _
    rw [hf.readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _)
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd0.sub_right hFr) (by decide),
      tf.readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide),
      (blk_frame hw).readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _)
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd0) (by decide)]
    simp only [wrOf, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h.ret_sig
    · exact h.ret_scr
    · exact hd0.sub_right hKr
  · show t.mxcsr.extractLsb' 6 10 = σ.mxcsr.extractLsb' 6 10
    rw [tmx, hmx]
  · have hb : bytesAt m (σ.gpr .r9) p.sigLen = bytesAt t.mem (σ.gpr .r9) p.sigLen :=
      frame_bytes hf (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hFr) h.stk_sig
    exact post_of h hn hpost (by rw [fg _ (by decide), ← hg2 _ (by decide)]) (by rw [hm2]; exact hb)

theorem blk_ct (hp : Sets7 p) {P : State → State → Prop} (hr : ∀ x y, P x y → ∀ r ∈ [Reg.rsp], x.gpr r = y.gpr r) :
    RelCT isa P (.block (signDetArgs p)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Levels.taintR _ hr (by taint_decide)

theorem signDet_ct (hp : Sets7 p)
    (hv : ∀ s, (signContract p X86_64.abi 152).pre s → ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
      (signContract p X86_64.abi 152).post s s')
    (hct : ConstantTime isa (signContract p X86_64.abi 152).pre (signContract p X86_64.abi 152).pub body) :
    ConstantTime isa (dgK p).pre (dgK p).pub (signDetBody p name body) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  have hK₁ : DG p s₁ := h₁
  have hK₂ : DG p s₂ := h₂
  obtain ⟨psp, -, -, pdi, psi, pdx, pcx, p8, p9, pa0⟩ := id hpub
  have erd : rdOf p s₂ = rdOf p s₁ := by simp only [rdOf]; rw [pdi, psi, pdx, pcx, p8, psp]
  have ewr : wrOf p s₂ = wrOf p s₁ := by simp only [wrOf]; rw [p9, pa0]
  have hc : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (signDetBody p name body) fun _ _ => True := by
    refine RelCT.subRsp (R := fun _ _ => True)
      (RelCT.mono (P := fun a b => a = allocState 16 s₁ ∧ b = allocState 16 s₂) (Q := fun _ _ => True) ?_
      (fun a b ⟨x, y, ⟨hx, hy⟩, ha, hb⟩ => ⟨by rw [ha, hx], by rw [hb, hy]⟩) fun _ _ h => h)
    refine Levels.relSeq (blk_ct hp fun x y ⟨hx, hy⟩ r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hx, hy, allocState_rsp', allocState_rsp', psp])
      (fun a ha => by rw [ha]; exact blk_ok hp hK₁) (fun b hb => by rw [hb]; exact blk_ok hp hK₂) ?_
    refine RelCT.call hv hct (rdOf p s₁) (wrOf p s₁) fun x y ⟨⟨hx, hmx⟩, ⟨hy, hmy⟩⟩ => ?_
    have n₁ := nu_of hx hmx
    have n₂ := nu_of hy hmy
    obtain ⟨c₁, w₁⟩ := nu_covers hp hK₁ hx
    obtain ⟨c₂, w₂⟩ := nu_covers hp hK₂ hy
    rw [erd, ewr] at n₂ c₂
    rw [ewr] at w₂
    exact ⟨sg_pre (sg_of hp hK₁ n₁), sg_pre (sg_of hp hK₂ n₂), sg_pub hK₁ hK₂ n₁ n₂ hpub, c₁, w₁, c₂, w₂,
      by rw [hx.rsp, hy.rsp, psp]⟩
  exact (hc _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-- Deterministic signing over any code `body` that meets `signContract`
with 152 bytes of stack meets `signDeterministicContract` with 176, in
constant time. -/
theorem signDet_verified (hp : Sets7 p) (hv : Verified X86_64.target body (signContract p X86_64.abi 152))
    (hsp : SpSafe body) (hd : body.x86_64Depth ≤ 152) :
    Verified X86_64.target (signDetBody p name body) (signDeterministicContract p X86_64.abi 176) :=
  Verified.of_correct (k := dgK p) (fun s h => by
    obtain ⟨t, s', e, ha, hq⟩ := signDet_wp (name := name) hp hv.1 hsp hd h
    exact ⟨t, s', e, ha, hq⟩) (signDet_ct hp hv.1 hv.2.1) (dg_implies hp)

end

/-! ## What the cleanup needs of signing, as emitted -/

theorem calleeSide_seq' {a b : Prog isa} {k n : Nat} (ha : calleeSide a k n = true) (hb : calleeSide b k n = true) :
    calleeSide (.seq a b) k n = true := by
  simp only [calleeSide_eq, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Code.x86_64Depth]; exact Nat.max_le.mpr ⟨ha.1.1, hb.1.1⟩
  · show a.allInstrs _ && b.allInstrs _ = true
    rw [ha.1.2, hb.1.2]; rfl
  · rw [List.isEmpty_iff, show UpperLock.inames (.seq a b) = UpperLock.inames a ++ UpperLock.inames b from rfl,
      List.append_eq_nil_iff]
    exact ⟨List.isEmpty_iff.mp ha.2, List.isEmpty_iff.mp hb.2⟩

theorem calleeSide_kClear (kc : List KReg) (k n : Nat) :
    calleeSide (.block (Impl.Scrub.X86_64.kClear kc)) k n = true := by
  have hl : lvAll k (.block (Impl.Scrub.X86_64.kClear kc) : Prog isa) = true := by
    rw [lvAll_eq, Code.allInstrs_eq, List.all_eq_true]
    intro i hi
    simp only [instrs, Impl.Scrub.X86_64.kClear, List.mem_map] at hi
    obtain ⟨_, _, rfl⟩ := hi
    rfl
  rw [calleeSide_eq, hl]
  simp [Code.x86_64Depth, UpperLock.inames]

theorem calleeSide_kSeq {c : Prog isa} {k n : Nat} (h : calleeSide c k n = true) :
    ∀ kc, calleeSide (Impl.Scrub.X86_64.kSeq c kc) k n = true
  | [] => h
  | _ :: _ => calleeSide_seq' h (calleeSide_kClear _ _ _)

/-- The cleanup of signing, at each level. -/
theorem tail_side (v : VecLevel) :
    calleeSide (Impl.Scrub.X86_64.scrubTail v 32 Impl.Scrub.X86_64.xregs
      (Impl.Scrub.X86_64.psOf (Impl.Scrub.X86_64.wipeKs (Impl.Scrub.X86_64.chunksA 120)))
      (Impl.Scrub.X86_64.gsAll (Impl.Scrub.X86_64.wipeKs (Impl.Scrub.X86_64.chunksA 120)))
      (Impl.Scrub.X86_64.wipeKs (Impl.Scrub.X86_64.chunksA 120)) (Impl.Scrub.X86_64.chunksA 120) .avx)
      v.level 120 = true := by
  cases v <;> lit_decide

/-- The frame that saves `rbp` and copies two stack arguments, of 24 bytes,
takes 32 bytes more of stack and runs no vector instruction, load of MXCSR
or indirect call. -/
theorem calleeSide_saveArgs {c : Prog isa} {k n : Nat} (h : calleeSide c k n = true) :
    calleeSide (Impl.Save.X86_64.withSaveArgs 24 2 c) k (n + 32) = true := by
  rw [calleeSide_eq] at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨hd, hl⟩, hn⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := argsFrame_depth (b := 24) (m := 2) hd
    rw [withSaveArgs_eq]
    simp only [Impl.Save.X86_64.withSave, Code.x86_64Depth, Instr.frameBytes, List.length_cons, List.length_nil]
    omega
  · rw [lvAll_eq] at hl ⊢
    rw [withSaveArgs_eq]
    simp only [Impl.Save.X86_64.withSave, argsFrame, argsCopies, Code.allInstrs, hl, Impl.StackScratch.X86_64.copyArg,
      Impl.StackScratch.X86_64.wipeAt, Impl.StackScratch.X86_64.wipeStoresAt, List.range, List.range.loop,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      Bool.and_true, Bool.true_and, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals first | exact decide_eq_true (Nat.zero_le _) | rfl
  · rw [withSaveArgs_eq]
    simpa [Impl.Save.X86_64.withSave, UpperLock.inames, argsFrame_inames] using hn

/-- Signing's cleanup, as emitted, over `T`, is what the cleanup of a function that calls it needs. -/
theorem sign_side {p : Params} (T : Thash4Impl p.family p.n) (set : String) {a : Prog isa}
    (ha : stubCallee a VecLevel.sse.level (fun _ => 16) 120 = true)
    (hf : Fill T.level.level (fun _ => 16) a (Impl.SlhDsa.X86_64.Shake.sign p (fnsOf p T set))) :
    calleeSide (Impl.SlhDsa.X86_64.Fn.sign T.level p (fnsOf p T set)) T.level.level 152 = true := by
  have hc := calleeSide_of_fill hf (by cases T.level <;> decide) ha
  exact calleeSide_saveArgs (calleeSide_kSeq (calleeSide_seq' hc (tail_side T.level)) _)

theorem depth_of_side {c : Prog isa} {k n : Nat} (h : calleeSide c k n = true) : c.x86_64Depth ≤ n := by
  simp only [calleeSide_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-! ## Without secret residue -/

theorem signDetOut (p : Params) (stack : Nat) :
    PostOut (signDeterministicContract p X86_64.abi stack) ((signDeterministicSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e := KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1
      revert h
      show (match formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen =
            signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen) (skPkSeed p (Spec.Sha3.bytesAt m sk p.skLen))) →
        (match formatMessage (Spec.Sha3.bytesAt m ctx cl.toNat) (Spec.Sha3.bytesAt m msg ml.toNat) with
        | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
        | some M' => r = 1 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen =
            signInternal p M' (Spec.Sha3.bytesAt m sk p.skLen) (skPkSeed p (Spec.Sha3.bytesAt m sk p.skLen)))
      rw [e]
      exact id

/-- What the frame that saves `rbp` and copies the stack argument needs of
deterministic signing's `Api`: its postcondition and leak read only its
buffers. -/
theorem signDet_saveFacts {p : Params} (hp : Sets7 p) (module name : String) :
    SaveArgsFacts (signDeterministicApi p module name) 176 24 where
  uniform := by
    refine ⟨_, _, _, contract_eq_of rfl abi,
      PreLocalA.const fun vs _ m₂ _ => (congrFun (Curry.apply_const (fun _ => True) _ vs) m₂).mpr trivial,
      fun vs m₁ m₂ m' r hl hb _ h => ?_, ?_⟩
    · match vs, hl with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        simp only [signDeterministicApi, signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
        have h' : (match formatMessage (bytesAt m₁ ctx cl.toNat) (bytesAt m₁ msg ml.toNat) with
          | none => r = 2 ∧ bytesAt m' sig p.sigLen = bytesAt m₁ sig p.sigLen
          | some M' => r = 1 ∧ bytesAt m' sig p.sigLen =
              signInternal p M' (bytesAt m₁ sk p.skLen) (skPkSeed p (bytesAt m₁ sk p.skLen))) := h
        show (match formatMessage (bytesAt m₂ ctx cl.toNat) (bytesAt m₂ msg ml.toNat) with
          | none => r = 2 ∧ bytesAt m' sig p.sigLen = bytesAt m₂ sig p.sigLen
          | some M' => r = 1 ∧ bytesAt m' sig p.sigLen =
              signInternal p M' (bytesAt m₂ sk p.skLen) (skPkSeed p (bytesAt m₂ sk p.skLen)))
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.2.1]
        exact h'
    · intro vs m₁ m₂ hl hb _
      match vs, hl with
      | [sk, msg, ml, ctx, cl, sig, sc], _ =>
        simp only [signDeterministicApi, signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
        show signMessageLeak p (bytesAt m₁ sk p.skLen) (bytesAt m₁ msg ml.toNat) (bytesAt m₁ ctx cl.toNat)
            (skPkSeed p (bytesAt m₁ sk p.skLen)) =
          signMessageLeak p (bytesAt m₂ sk p.skLen) (bytesAt m₂ msg ml.toNat) (bytesAt m₂ ctx cl.toNat)
            (skPkSeed p (bytesAt m₂ sk p.skLen))
        rw [KeyGen.bytesAt_of (Nat.le_refl _) hb.1, KeyGen.bytesAt_of (Nat.le_refl _) hb.2.1,
          KeyGen.bytesAt_of (Nat.le_refl _) hb.2.2.1]
  args := ⟨by show 6 ≤ 7; decide, by show 0 < 1; decide⟩
  frame := by show 8 * 1 + 8 ≤ 24 ∧ 24 < 4096 ∧ 24 % 16 = 8; decide
  sat := dg_sat hp 207 (by decide)

/-- The code of deterministic signing over a stub for signing. -/
def stubDet (p : Params) : Prog isa := signDetBody p "f" (.block [])

theorem detBody_spSafe {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set name : String) :
    (signDetBody p name (Impl.SlhDsa.X86_64.Fn.sign T.level p (fnsOf p T set))).all
      (fun i => !isa.writesSp i) = true := by
  have hb := SignTop.sign_spSafeFn hp T set
  unfold signDetBody
  simp only [Code.all, hb]
  rfl

theorem signDet_spSafe {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (set : String) :
    (Impl.SlhDsa.X86_64.Fn.signDeterministic T.level p (fnsOf p T set) set T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (detBody_spSafe hp T set _))

theorem signDet_scrubbed_of {p : Params} (hp : Shake6 p) (T : Thash4Impl p.family p.n) (module name set : String)
    {a : Prog isa} (ha : stubCallee a VecLevel.sse.level (fun _ => 16) 120 = true)
    (hf : Fill T.level.level (fun _ => 16) a (Impl.SlhDsa.X86_64.Shake.sign p (fnsOf p T set)))
    (hs : stubSide (stubDet p) VecLevel.sse.level (fun _ => 152) 176 [] = true) :
    VerifiedScrubbed target (Impl.SlhDsa.X86_64.Fn.signDeterministic T.level p (fnsOf p T set) set T.sfx)
      ((signDeterministicApi p module name).contract X86_64.abi 208) 32 :=
  have hc := sign_side T set ha hf
  verifiedScrubbedAllFillA (api := signDeterministicApi p module name)
    { suffix := T.sfx
      code := signDetBody p s!"vg_slhdsa_shake_{set}_sign{T.sfx}" (Impl.SlhDsa.X86_64.Fn.sign T.level p (fnsOf p T set))
      verified := signDet_verified (.of_shake hp) (SignTop.sign_scrubbed hp T "" "" set).verified
        (SpSafe.of_all (SignTop.sign_spSafeFn hp T set)) (depth_of_side hc)
      spSafe := detBody_spSafe hp T set _ }
    T.level (fun n => signDetOut p n) (.frame _ _ (.seq (.block _) (.hole "f" _ hc))) (by cases T.level <;> decide)
    (Nat.le_refl _) (signDet_saveFacts (.of_shake hp) module name) (ha := hs)

/-! The parameter sets, as their registrations name them. -/

theorem signDet128s_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Fn.signDeterministic T.level shake_128s (fnsOf shake_128s T "128s") "128s" T.sfx)
      (signDeterministicShake_128sApi.contract X86_64.abi 208) 32 := by
  have := T.side
  exact signDet_scrubbed_of (.inl rfl) T _ _ "128s" (a := SignTop.stubS128s) (by lit_decide) (by fill_calls)
    (by lit_decide)

theorem signDet128s_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.X86_64.Fn.signDeterministic T.level shake_128s (fnsOf shake_128s T "128s") "128s" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  signDet_spSafe (.inl rfl) T "128s"

theorem signDet128f_scrubbed (T : Thash4Impl .shake 16) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Fn.signDeterministic T.level shake_128f (fnsOf shake_128f T "128f") "128f" T.sfx)
      (signDeterministicShake_128fApi.contract X86_64.abi 208) 32 := by
  have := T.side
  exact signDet_scrubbed_of (.inr (.inl rfl)) T _ _ "128f" (a := SignTop.stubS128f) (by lit_decide)
    (by fill_calls) (by lit_decide)

theorem signDet128f_spSafe (T : Thash4Impl .shake 16) :
    (Impl.SlhDsa.X86_64.Fn.signDeterministic T.level shake_128f (fnsOf shake_128f T "128f") "128f" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  signDet_spSafe (.inr (.inl rfl)) T "128f"

theorem signDet256s_scrubbed (T : Thash4Impl .shake 32) :
    VerifiedScrubbed target
      (Impl.SlhDsa.X86_64.Fn.signDeterministic T.level shake_256s (fnsOf shake_256s T "256s") "256s" T.sfx)
      (signDeterministicShake_256sApi.contract X86_64.abi 208) 32 := by
  have := T.side
  exact signDet_scrubbed_of (.inr (.inr (.inr (.inr (.inl rfl))))) T _ _ "256s" (a := SignTop.stubS256s)
    (by lit_decide) (by fill_calls) (by lit_decide)

theorem signDet256s_spSafe (T : Thash4Impl .shake 32) :
    (Impl.SlhDsa.X86_64.Fn.signDeterministic T.level shake_256s (fnsOf shake_256s T "256s") "256s" T.sfx).all
      (fun i => !isa.writesSp i) = true :=
  signDet_spSafe (.inr (.inr (.inr (.inr (.inl rfl))))) T "256s"

end VG.Proof.SlhDsa.X86_64.SignDet
