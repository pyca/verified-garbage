module

-- separate module: deterministic signing, which only its registration files and SHA2's signing (SignSha2) use

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.StackRoom
public import VerifiedGarbage.Proof.SlhDsa.Arm.SignShake
public import VerifiedGarbage.Proof.SlhDsa.Local
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Framework.Arm.CallWipeStack
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Inline
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.Steps
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.SlhDsa.Arm.SignPro
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# SLH-DSA on ARMv7: deterministic signing

`vg_slhdsa_*_sign_deterministic(sk = r0, msg = r1, msg_len = r2,
ctx = r3, ctx_len = [sp], sig = [sp, #4], scratch = [sp, #8])`
(`Impl.SlhDsa.Arm.Fn.signDetBody`) allocates a frame of 24 bytes, saves `lr`
at its offset 16, lays out at its bottom the stack arguments of signing
(`ctx_len`, `addrnd = sk + 2n`, the private key's `PK.seed`, `sig`,
`scratch`; `blk_ok`), and calls signing, any code `body` that meets
`signContract` with 40 bytes of stack (`signDet_verified`, for the SHAKE and
SHA2 parameter sets alike, `Set4`). The callee runs
with the permissions of its contract (`rdC`, `wrC`): the private key, the
message, the context, `PK.seed` and its stack arguments read only, the
signature and the scratch writable. Its leak is its caller's, as `PK.seed`
is the private key's bytes `2n` to `3n - 1` (`skPkSeed`). As AArch64's
(`Proof/SlhDsa/AArch64/SignDet.lean`).

The stack below `sp` is addressed from `Q = sp - 64`, the bottom of the 64
bytes the contract reserves: the callee's 40 at `Q` (its frame record and copies of
its stack arguments use 24 of them), the frame at `Q + 40`, the caller's stack
arguments at `Q + 64`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.SignDet

open VG VG.Arm VG.Arm.Steps VG.Arm.Scrub
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.SlhDsa.Arm (at' scratchLen)
open VG.Proof.SlhDsa.Arm.Top (NOk)
open VG.Proof.SlhDsa.Arm.Sign (SG skA msgA msgL ctxA ctxL rndA sigB scrB SIG SCR ARGS STK skB ret32 Shake3)
open VG.Proof.SlhDsa.Arm.TopTaint (Set4)
open VG.Proof.MlKem.Arm (below)
open VG.Impl.SlhDsa.Arm.Fn (signDetArgs signDetBody)

/-! ## The contract, as the proof uses it -/

abbrev dsig (s : State) : BitVec 32 := stackArg s 1
abbrev dscr (s : State) : BitVec 32 := stackArg s 2
abbrev DSIG (p : Params) (s : State) : Region := ⟨State.addr (dsig s), p.sigLen⟩
abbrev DSCR (s : State) : Region := ⟨State.addr (dscr s), scratchWords * 8⟩
abbrev DARGS (s : State) : Region := ⟨stackArgAddr s 0, 12⟩

/-- `signDeterministicContract`'s precondition with 64 bytes of stack, a fact at a time. -/
structure DG (p : Params) (s : State) : Prop where
  sp : 64 ≤ s.sp.toNat
  spf : s.sp.toNat + 12 ≤ 2 ^ 32
  rd : s.rd = [⟨skA s, p.skLen⟩, ⟨msgA s, msgL s⟩, ⟨ctxA s, ctxL s⟩, DARGS s]
  wr : s.wr = [DSIG p s, DSCR s]
  sk_sig : Region.Disjoint ⟨skA s, p.skLen⟩ (DSIG p s)
  sk_scr : Region.Disjoint ⟨skA s, p.skLen⟩ (DSCR s)
  msg_sig : Region.Disjoint ⟨msgA s, msgL s⟩ (DSIG p s)
  msg_scr : Region.Disjoint ⟨msgA s, msgL s⟩ (DSCR s)
  ctx_sig : Region.Disjoint ⟨ctxA s, ctxL s⟩ (DSIG p s)
  ctx_scr : Region.Disjoint ⟨ctxA s, ctxL s⟩ (DSCR s)
  sig_scr : Region.Disjoint (DSIG p s) (DSCR s)
  sig_args : Region.Disjoint (DSIG p s) (DARGS s)
  scr_args : Region.Disjoint (DSCR s) (DARGS s)
  stk_sk : (below s 64).Disjoint ⟨skA s, p.skLen⟩
  stk_msg : (below s 64).Disjoint ⟨msgA s, msgL s⟩
  stk_ctx : (below s 64).Disjoint ⟨ctxA s, ctxL s⟩
  stk_sig : (below s 64).Disjoint (DSIG p s)
  stk_scr : (below s 64).Disjoint (DSCR s)
  stk_args : (below s 64).Disjoint (DARGS s)
  f_sk : (s.gpr .r0).toNat + p.skLen ≤ 2 ^ 32
  f_msg : (s.gpr .r1).toNat + msgL s ≤ 2 ^ 32
  f_ctx : (s.gpr .r3).toNat + ctxL s ≤ 2 ^ 32
  f_sig : (dsig s).toNat + p.sigLen ≤ 2 ^ 32
  f_scr : (dscr s).toNat + scratchWords * 8 ≤ 2 ^ 32

/-- The deterministic signature of the arguments of `s` into the memory `m'`, and the result `r`. -/
def dgOut (p : Params) (s : State) (m' : Mem) (r : BitVec 32) : Prop :=
  match formatMessage (bytesAt s.mem (ctxA s) (ctxL s)) (bytesAt s.mem (msgA s) (msgL s)) with
  | none => r = 2 ∧ bytesAt m' (State.addr (dsig s)) p.sigLen = bytesAt s.mem (State.addr (dsig s)) p.sigLen
  | some M' => r = 1 ∧ bytesAt m' (State.addr (dsig s)) p.sigLen = signInternal p M' (skB p s) (skPkSeed p (skB p s))

/-- What a run may leak. -/
def dgLeak (p : Params) (s : State) : List Nat :=
  signMessageLeak p (skB p s) (bytesAt s.mem (msgA s) (msgL s)) (bytesAt s.mem (ctxA s) (ctxL s))
    (skPkSeed p (skB p s))

/-- What two runs share. -/
structure DPub (p : Params) (σ₁ σ₂ : State) : Prop where
  sp : σ₁.sp = σ₂.sp
  leak : dgLeak p σ₁ = dgLeak p σ₂
  r0 : σ₁.gpr .r0 = σ₂.gpr .r0
  r1 : σ₁.gpr .r1 = σ₂.gpr .r1
  r2 : σ₁.gpr .r2 = σ₂.gpr .r2
  r3 : σ₁.gpr .r3 = σ₂.gpr .r3
  a0 : stackArg σ₁ 0 = stackArg σ₂ 0
  a1 : stackArg σ₁ 1 = stackArg σ₂ 1
  a2 : stackArg σ₁ 2 = stackArg σ₂ 2

def dgK (p : Params) : Contract isa where
  pre s := DG p s
  post s s' := dgOut p s s'.mem (ret32 s')
  pub s₁ s₂ := DPub p s₁ s₂

/-- A state of `signDeterministicContract`'s precondition: the stack
arguments `0`, `0x100000` and `0x200000`. -/
def dgSat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x2000 | .r3 => 0x3000 | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem a := if a = 0x80006 then 0x10 else if a = 0x8000A then 0x20 else 0
  rd := [⟨0x1000, p.skLen⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x80000, 12⟩]
  wr := [⟨0x100000, p.sigLen⟩, ⟨0x200000, scratchWords * 8⟩]

theorem dg_implies {p : Params} (hS : Set4 p) :
    (dgK p).Implies (Spec.SlhDsa.signDeterministicContract p Arm.abi 64) := by
  refine ⟨fun s h => ?_, fun s s' _ h => ?_, fun s₁ s₂ _ _ h => ?_, ?_⟩
  · sig_pre [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, Arm.abi, argRegs,
      reduceClassify, Loc.val, List.range, List.range.loop] at h
    sig_split h
    rename_i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22,
      a23, h⟩
  · sig_post [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, Arm.abi, argRegs,
      reduceClassify, Loc.val, List.range, List.range.loop]
    exact h
  · sig_pub [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, Arm.abi, argRegs,
      reduceClassify, Loc.val, List.range, List.range.loop] at h
    obtain ⟨hsp, hl, h0, h1, h2, h3, a0, a1, a2⟩ := h
    exact ⟨hsp, hl, h0, h1, h2, h3, a0, a1, a2⟩
  · rcases hS with rfl | rfl | rfl | rfl
    · sig_implies_sat [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, Arm.abi, argRegs,
        reduceClassify, Loc.val, List.range, List.range.loop] [dgSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
        using dgSat shake_128s
    · sig_implies_sat [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, Arm.abi, argRegs,
        reduceClassify, Loc.val, List.range, List.range.loop] [dgSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
        using dgSat shake_128f
    · sig_implies_sat [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, Arm.abi, argRegs,
        reduceClassify, Loc.val, List.range, List.range.loop] [dgSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
        using dgSat shake_256s
    · sig_implies_sat [Spec.SlhDsa.signDeterministicContract, Spec.SlhDsa.signDeterministicSig, Arm.abi, argRegs,
        reduceClassify, Loc.val, List.range, List.range.loop] [dgSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
        using dgSat sha2_128s

/-! ## The stack, from `Q = sp - 64` -/

/-- The bottom of the 64 bytes below the entry's stack pointer. -/
abbrev Q (σ : State) : BitVec 32 := σ.sp - BitVec.ofNat 32 64

/-- The frame. -/
abbrev FR (σ : State) : Region := ⟨at' (Q σ) 40, 24⟩

theorem at_toNat {x : BitVec 32} {d : Nat} (h : x.toNat + d < 2 ^ 32) : (at' x d).toNat = x.toNat + d := by
  simp only [at', State.addr, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  omega

theorem eq_at {a : Addr} {x : BitVec 32} {d : Nat} (h : a.toNat = x.toNat + d) (hd : x.toNat + d < 2 ^ 32) :
    a = at' x d :=
  BitVec.eq_of_toNat_eq (by rw [h, at_toNat hd])

section
variable {σ : State} (h64 : 64 ≤ σ.sp.toNat) (hf : σ.sp.toNat + 12 ≤ 2 ^ 32)
include h64

theorem q_toNat : (Q σ).toNat = σ.sp.toNat - 64 := by
  have := σ.sp.isLt
  simp only [Q, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]
  omega

include hf

theorem below64 : below σ 64 = ⟨at' (Q σ) 0, 64⟩ := by
  have := σ.sp.isLt
  refine congrArg (fun a => (⟨a, 64⟩ : Region)) (eq_at ?_ ?_) <;> rw [q_toNat h64]
  · simp only [State.addr, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  · omega

/-- A word of the frame or of the stack arguments, from the frame's base. -/
theorem fraddr {k d : Nat} (hk : 40 + k = d) (hd : d ≤ 72) :
    State.addr (σ.sp - BitVec.ofNat 32 24 + BitVec.ofNat 32 k) = at' (Q σ) d := by
  have := σ.sp.isLt
  refine eq_at ?_ ?_ <;> rw [q_toNat h64]
  · simp only [State.addr, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.reducePow]
    omega
  · omega

theorem fr0 : State.addr (σ.sp - BitVec.ofNat 32 24) = at' (Q σ) 40 := by
  have := σ.sp.isLt
  refine eq_at ?_ ?_ <;> rw [q_toNat h64]
  · simp only [State.addr, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  · omega

theorem stk16 : State.addr (σ.sp - BitVec.ofNat 32 24) - BitVec.ofNat 64 16 = at' (Q σ) 24 := by
  have := σ.sp.isLt
  refine eq_at ?_ ?_ <;> rw [q_toNat h64]
  · simp only [State.addr, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  · omega

/-- A stack argument of the entry. -/
theorem sarg {i d : Nat} (hi : 64 + 4 * i = d) (hd : d ≤ 72) : stackArgAddr σ i = at' (Q σ) d := by
  have := σ.sp.isLt
  refine eq_at ?_ ?_ <;> rw [q_toNat h64]
  · simp only [stackArgAddr, State.addr, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.reducePow]
    omega
  · omega

theorem dargs : DARGS σ = ⟨at' (Q σ) 64, 12⟩ := by
  rw [DARGS, sarg h64 hf (i := 0) rfl (by decide)]

end

/-- A word of the stack, past a write of another. -/
theorem rdS (m : Mem) (x : BitVec 32) {d e : Nat} (v : BitVec 32) (h : d + 4 ≤ e ∨ e + 4 ≤ d) (hd : d < 2 ^ 32)
    (he : e < 2 ^ 32) : (m.writeW (at' x e) v).readW (at' x d) 32 = m.readW (at' x d) 32 :=
  Mem.readW_writeW_sep (Offset.sep _ h (by omega) (by omega)) (by decide)

theorem enc2n {p : Params} (hn : NOk p.n) : encodable (BitVec.ofNat 32 (2 * p.n)) = true := by
  rcases hn with h | h | h <;> rw [h] <;> decide

/-! ## The arguments of the call -/

/-- The state after `signDetArgs`, from the entry state `σ`. -/
structure Blk (p : Params) (σ w : State) : Prop where
  gpr : ∀ r, r ≠ .r12 → r ≠ .lr → w.gpr r = σ.gpr r
  sp : w.sp = σ.sp - BitVec.ofNat 32 24
  rd : w.rd = σ.rd
  wr : w.wr = FR σ :: σ.wr
  mem : Frame [FR σ] σ.mem w.mem
  w0 : w.mem.readW (at' (Q σ) 40) 32 = stackArg σ 0
  w4 : w.mem.readW (at' (Q σ) 44) 32 = σ.gpr .r0 + BitVec.ofNat 32 (2 * p.n)
  w8 : w.mem.readW (at' (Q σ) 48) 32 = stackArg σ 1
  w12 : w.mem.readW (at' (Q σ) 52) 32 = stackArg σ 2
  w16 : w.mem.readW (at' (Q σ) 56) 32 = σ.gpr .lr

theorem blk_ok {p : Params} (hn : NOk p.n) {σ : State} (h : DG p σ) :
    WP isa (.block (signDetArgs p)) (allocated 24 σ) (Blk p σ) := by
  have h64 := h.sp
  have hf := h.spf
  have hq := q_toNat h64
  have hwr : (allocated 24 σ).wr = FR σ :: σ.wr := by
    show (⟨State.addr (σ.sp - BitVec.ofNat 32 24), 24⟩ : Region) :: σ.wr = _
    rw [fr0 h64 hf]
  have inF : ∀ {d : Nat}, 40 ≤ d → d + 4 ≤ 64 → InRegions (FR σ :: σ.wr) (at' (Q σ) d) 4 := fun h1 h2 =>
    ⟨FR σ, List.mem_cons_self .., Offset.contains _ h1 (by omega) (by omega)⟩
  have inA : ∀ {d : Nat} (ws : List Region), 64 ≤ d → d + 4 ≤ 76 → InRegions (σ.rd ++ ws) (at' (Q σ) d) 4 :=
    fun ws h1 h2 => ⟨DARGS σ, List.mem_append_left _ (by rw [h.rd]; simp),
      by rw [dargs h64 hf]; exact Offset.contains _ h1 (by omega) (by omega)⟩
  have cF : ∀ {d : Nat}, 40 ≤ d → d + 4 ≤ 64 → (FR σ).Contains (at' (Q σ) d) 4 := fun h1 h2 =>
    Offset.contains _ h1 (by omega) (by omega)
  have esp : (allocated 24 σ).sp = σ.sp - BitVec.ofNat 32 24 := rfl
  refine wp_addSp (by decide) fun s1 u1 => ?_
  have e1 : s1.gpr .r12 = σ.sp - BitVec.ofNat 32 24 := by rw [u1.gpr, esp]; exact BitVec.add_zero _
  refine wp_str (off := 16) (a := at' (Q σ) 56) (by decide) (by rw [e1]; exact fraddr h64 hf (d := 56) rfl (by decide))
    (by rw [u1.wr, hwr]; exact inF (by decide) (by decide)) fun s2 m2 => ?_
  refine Sign.wp_ldrSp (off := 24) (a := at' (Q σ) 64) (by decide)
    (by rw [m2.sp, u1.sp, esp]; exact fraddr h64 hf (d := 64) rfl (by decide))
    (by rw [m2.rd, u1.rd]; exact inA _ (by decide) (by decide)) fun s3 u3 => ?_
  refine wp_str (off := 0) (a := at' (Q σ) 40) (by decide)
    (by rw [u3.other _ (by decide), m2.gpr, e1]; exact fraddr h64 hf (d := 40) rfl (by decide))
    (by rw [u3.wr, m2.wr, u1.wr, hwr]; exact inF (by decide) (by decide)) fun s4 m4 => ?_
  refine wp_addi (enc2n hn) fun s5 u5 => ?_
  refine wp_str (off := 4) (a := at' (Q σ) 44) (by decide)
    (by rw [u5.other _ (by decide), m4.gpr, u3.other _ (by decide), m2.gpr, e1]
        exact fraddr h64 hf (d := 44) rfl (by decide))
    (by rw [u5.wr, m4.wr, u3.wr, m2.wr, u1.wr, hwr]; exact inF (by decide) (by decide)) fun s6 m6 => ?_
  refine Sign.wp_ldrSp (off := 28) (a := at' (Q σ) 68) (by decide)
    (by rw [m6.sp, u5.sp, m4.sp, u3.sp, m2.sp, u1.sp, esp]; exact fraddr h64 hf (d := 68) rfl (by decide))
    (by rw [m6.rd, u5.rd, m4.rd, u3.rd, m2.rd, u1.rd]; exact inA _ (by decide) (by decide)) fun s7 u7 => ?_
  refine wp_str (off := 8) (a := at' (Q σ) 48) (by decide)
    (by rw [u7.other _ (by decide), m6.gpr, u5.other _ (by decide), m4.gpr, u3.other _ (by decide), m2.gpr, e1]
        exact fraddr h64 hf (d := 48) rfl (by decide))
    (by rw [u7.wr, m6.wr, u5.wr, m4.wr, u3.wr, m2.wr, u1.wr, hwr]; exact inF (by decide) (by decide))
    fun s8 m8 => ?_
  refine Sign.wp_ldrSp (off := 32) (a := at' (Q σ) 72) (by decide)
    (by rw [m8.sp, u7.sp, m6.sp, u5.sp, m4.sp, u3.sp, m2.sp, u1.sp, esp]
        exact fraddr h64 hf (d := 72) rfl (by decide))
    (by rw [m8.rd, u7.rd, m6.rd, u5.rd, m4.rd, u3.rd, m2.rd, u1.rd]; exact inA _ (by decide) (by decide))
    fun s9 u9 => ?_
  refine wp_str (off := 12) (a := at' (Q σ) 52) (by decide)
    (by rw [u9.other _ (by decide), m8.gpr, u7.other _ (by decide), m6.gpr, u5.other _ (by decide), m4.gpr,
          u3.other _ (by decide), m2.gpr, e1]
        exact fraddr h64 hf (d := 52) rfl (by decide))
    (by rw [u9.wr, m8.wr, u7.wr, m6.wr, u5.wr, m4.wr, u3.wr, m2.wr, u1.wr, hwr]; exact inF (by decide) (by decide))
    fun s10 m10 => ?_
  refine WP.block_nil ⟨fun r h12 hlr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m10.gpr, u9.other _ hlr, m8.gpr, u7.other _ hlr, m6.gpr, u5.other _ hlr, m4.gpr, u3.other _ hlr, m2.gpr,
      u1.other _ h12]
    exact allocated_gpr _ _ h12
  · rw [m10.sp, u9.sp, m8.sp, u7.sp, m6.sp, u5.sp, m4.sp, u3.sp, m2.sp, u1.sp, esp]
  · rw [m10.rd, u9.rd, m8.rd, u7.rd, m6.rd, u5.rd, m4.rd, u3.rd, m2.rd, u1.rd]; rfl
  · rw [m10.wr, u9.wr, m8.wr, u7.wr, m6.wr, u5.wr, m4.wr, u3.wr, m2.wr, u1.wr, hwr]
  all_goals rw [m10.mem, u9.mem, m8.mem, u7.mem, m6.mem, u5.mem, m4.mem, u3.mem, m2.mem, u1.mem]
  · exact ((((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (cF (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (cF (by decide) (by decide))).writeW (List.mem_singleton_self _) _
      (cF (by decide) (by decide))).writeW (List.mem_singleton_self _) _ (cF (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (cF (by decide) (by decide)))
  all_goals simp (disch := decide) only [rdS, Mem.readW_writeW_self32]
  · rw [u3.gpr, m2.mem, u1.mem]
    simp (disch := decide) only [rdS]
    rw [stackArg, sarg h64 hf (i := 0) rfl (by decide)]; rfl
  · rw [u5.gpr, m4.gpr, u3.other _ (by decide), m2.gpr, u1.other _ (by decide)]
    exact congrArg (· + _) (allocated_gpr _ _ (by decide))
  · rw [u7.gpr, m6.mem, u5.mem, m4.mem, u3.mem, m2.mem, u1.mem]
    simp (disch := decide) only [rdS]
    rw [stackArg, sarg h64 hf (i := 1) rfl (by decide)]; rfl
  · rw [u9.gpr, m8.mem, u7.mem, m6.mem, u5.mem, m4.mem, u3.mem, m2.mem, u1.mem]
    simp (disch := decide) only [rdS]
    rw [stackArg, sarg h64 hf (i := 2) rfl (by decide)]; rfl
  · rw [u1.other _ (by decide)]
    exact allocated_gpr _ _ (by decide)

/-! ## The callee's entry -/

/-- What the callee reads: the private key, the message, the context,
`PK.seed` and its stack arguments. -/
def rdC (p : Params) (σ : State) : List Region :=
  [⟨skA σ, p.skLen⟩, ⟨msgA σ, msgL σ⟩, ⟨ctxA σ, ctxL σ⟩, ⟨at' (σ.gpr .r0) (2 * p.n), p.n⟩, ⟨at' (Q σ) 40, 16⟩]

/-- What the callee writes: the signature and the scratch. -/
def wrC (p : Params) (σ : State) : List Region := [DSIG p σ, DSCR σ]

/-- The callee's entry `ν`, from the caller's `σ`. -/
structure Nu (p : Params) (σ ν : State) : Prop where
  r0 : ν.gpr .r0 = σ.gpr .r0
  r1 : ν.gpr .r1 = σ.gpr .r1
  r2 : ν.gpr .r2 = σ.gpr .r2
  r3 : ν.gpr .r3 = σ.gpr .r3
  sp : ν.sp = σ.sp - BitVec.ofNat 32 24
  a0 : stackArg ν 0 = stackArg σ 0
  a1 : stackArg ν 1 = σ.gpr .r0 + BitVec.ofNat 32 (2 * p.n)
  a2 : stackArg ν 2 = dsig σ
  a3 : stackArg ν 3 = dscr σ
  rd : ν.rd = rdC p σ
  wr : ν.wr = wrC p σ
  mem : Frame [FR σ] σ.mem ν.mem

section
variable {p : Params} {σ ν w : State}

theorem nu_of (h : DG p σ) (hw : Blk p σ w) : Nu p σ (w.callEntry.withRegions (rdC p σ) (wrC p σ)) := by
  have h64 := h.sp
  have hf := h.spf
  have g : ∀ r, r ≠ .r12 → r ≠ .lr → (w.callEntry.withRegions (rdC p σ) (wrC p σ)).gpr r = σ.gpr r :=
    fun r h1 h2 => by
      rw [State.withRegions_gpr, State.callEntry_gpr _ (by simp [linkRegs, h1, h2]), hw.gpr r h1 h2]
  have ea : ∀ {i d : Nat}, 40 + 4 * i = d → d ≤ 72 →
      stackArg (w.callEntry.withRegions (rdC p σ) (wrC p σ)) i = w.mem.readW (at' (Q σ) d) 32 := fun {i _} hi hd => by
    show w.mem.readW (State.addr (w.sp + BitVec.ofNat 32 (4 * i))) 32 = _
    rw [hw.sp, fraddr h64 hf hi hd]
  exact ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
    g _ (by decide) (by decide), hw.sp, (ea (i := 0) rfl (by decide)).trans hw.w0,
    (ea (i := 1) rfl (by decide)).trans hw.w4, (ea (i := 2) rfl (by decide)).trans hw.w8,
    (ea (i := 3) rfl (by decide)).trans hw.w12, rfl, rfl, hw.mem⟩

theorem sp24 (h64 : 64 ≤ σ.sp.toNat) : (σ.sp - BitVec.ofNat 32 24).toNat = σ.sp.toNat - 24 := by
  have := σ.sp.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]
  omega

theorem fr_sub (h : DG p σ) : Region.Sub (FR σ) (below σ 64) := by
  rw [below64 h.sp h.spf]; exact Offset.sub _ (by decide) (by decide)

/-- `PK.seed` is in the private key. -/
theorem rnd_sub (σ : State) : Region.Sub ⟨at' (σ.gpr .r0) (2 * p.n), p.n⟩ ⟨skA σ, p.skLen⟩ :=
  Offset.sub_base _ (by simp only [Params.skLen]; omega)

theorem rnd_addr (h : DG p σ) (hn : NOk p.n) :
    State.addr (σ.gpr .r0 + BitVec.ofNat 32 (2 * p.n)) = at' (σ.gpr .r0) (2 * p.n) :=
  Blocks.addr_at' (by have := h.f_sk; have := hn.le; simp only [Params.skLen] at *; omega)

theorem fr_bytes (h : DG p σ) {m : Mem} (hm : Frame [FR σ] σ.mem m) {a : Addr} {n : Nat}
    (hd : (below σ 64).Disjoint ⟨a, n⟩) (hn : n ≤ 2 ^ 64) : bytesAt m a n = bytesAt σ.mem a n :=
  Blocks.bytesAt_frame hm (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (hd.sub_left (fr_sub h)).symm) hn

theorem sg_of (hn : NOk p.n) (h : DG p σ) (hν : Nu p σ ν) : SG p ν := by
  have h64 := h.sp
  have hf := h.spf
  have hq := q_toNat h64
  have fsk := h.f_sk
  have hn32 := hn.le
  have eSK : (⟨skA ν, p.skLen⟩ : Region) = ⟨skA σ, p.skLen⟩ := by simp only [skA, hν.r0]
  have eMSG : (⟨msgA ν, msgL ν⟩ : Region) = ⟨msgA σ, msgL σ⟩ := by simp only [msgA, msgL, hν.r1, hν.r2]
  have eCTX : (⟨ctxA ν, ctxL ν⟩ : Region) = ⟨ctxA σ, ctxL σ⟩ := by simp only [ctxA, ctxL, hν.r3, hν.a0]
  have eRND : rndA ν = at' (σ.gpr .r0) (2 * p.n) := by
    show State.addr (stackArg ν 1) = _; rw [hν.a1, rnd_addr h hn]
  have eSIG : SIG p ν = DSIG p σ := by
    show (⟨State.addr (stackArg ν 2), p.sigLen⟩ : Region) = _; rw [hν.a2]
  have eSCR : SCR ν = ⟨State.addr (dscr σ), scratchLen⟩ := by
    show (⟨State.addr (stackArg ν 3), scratchLen⟩ : Region) = _; rw [hν.a3]
  have eSTK : STK ν = ⟨at' (Q σ) 24, 16⟩ := by
    show (⟨State.addr ν.sp - BitVec.ofNat 64 16, 16⟩ : Region) = _; rw [hν.sp, stk16 h64 hf]
  have eARGS : ARGS ν = ⟨at' (Q σ) 40, 16⟩ := by
    show (⟨State.addr (ν.sp + BitVec.ofNat 32 (4 * 0)), 16⟩ : Region) = _
    rw [hν.sp, fraddr h64 hf (k := 4 * 0) (d := 40) rfl (by decide)]
  have eB := below64 h64 hf
  have sSTK : Region.Sub ⟨at' (Q σ) 24, 16⟩ (below σ 64) := by rw [eB]; exact Offset.sub _ (by decide) (by decide)
  have sARGS : Region.Sub ⟨at' (Q σ) 40, 16⟩ (below σ 64) := by rw [eB]; exact Offset.sub _ (by decide) (by decide)
  have sRND := rnd_sub (p := p) σ
  have hrnd : (σ.gpr .r0 + BitVec.ofNat 32 (2 * p.n)).toNat = (σ.gpr .r0).toNat + 2 * p.n := by
    simp only [Params.skLen] at fsk
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  refine
    { sp := by rw [hν.sp, sp24 h64]; omega
      spf := by rw [hν.sp, sp24 h64]; omega
      rd := by rw [hν.rd, eSK, eMSG, eCTX, eRND, eARGS]; rfl
      wr := by rw [hν.wr, eSIG, eSCR]; rfl
      sk_sig := by rw [eSK, eSIG]; exact h.sk_sig
      sk_scr := by rw [eSK, eSCR]; exact h.sk_scr
      msg_sig := by rw [eMSG, eSIG]; exact h.msg_sig
      msg_scr := by rw [eMSG, eSCR]; exact h.msg_scr
      ctx_sig := by rw [eCTX, eSIG]; exact h.ctx_sig
      ctx_scr := by rw [eCTX, eSCR]; exact h.ctx_scr
      rnd_sig := by rw [eRND, eSIG]; exact h.sk_sig.sub_left sRND
      rnd_scr := by rw [eRND, eSCR]; exact h.sk_scr.sub_left sRND
      sig_scr := by rw [eSIG, eSCR]; exact h.sig_scr
      sig_args := by rw [eSIG, eARGS]; exact h.stk_sig.symm.sub_right sARGS
      scr_args := by rw [eSCR, eARGS]; exact h.stk_scr.symm.sub_right sARGS
      stk_sk := by rw [eSTK, eSK]; exact h.stk_sk.sub_left sSTK
      stk_msg := by rw [eSTK, eMSG]; exact h.stk_msg.sub_left sSTK
      stk_ctx := by rw [eSTK, eCTX]; exact h.stk_ctx.sub_left sSTK
      stk_rnd := by rw [eSTK, eRND]; exact (h.stk_sk.sub_left sSTK).sub_right sRND
      stk_sig := by rw [eSTK, eSIG]; exact h.stk_sig.sub_left sSTK
      stk_scr := by rw [eSTK, eSCR]; exact h.stk_scr.sub_left sSTK
      stk_args := by rw [eSTK, eARGS]; exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)
      f_sk := by rw [hν.r0]; exact h.f_sk
      f_msg := by show (ν.gpr .r1).toNat + (ν.gpr .r2).toNat ≤ _; rw [hν.r1, hν.r2]; exact h.f_msg
      f_ctx := by show (ν.gpr .r3).toNat + (stackArg ν 0).toNat ≤ _; rw [hν.r3, hν.a0]; exact h.f_ctx
      f_rnd := by
        rw [hν.a1, hrnd]; simp only [Params.skLen] at fsk; omega
      f_sig := by show (stackArg ν 2).toNat + _ ≤ _; rw [hν.a2]; exact h.f_sig
      f_scr := by show (stackArg ν 3).toNat + _ ≤ _; rw [hν.a3]; exact h.f_scr }

theorem sg_pre16 (hs : SG p ν) : (signContract p Arm.abi 16).pre ν := by
  sig_pre [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
    List.range, List.range.loop]
  sig_and_intros
  exacts [hs.sp, hs.spf, hs.rd, hs.wr, hs.sk_sig, hs.sk_scr, hs.msg_sig, hs.msg_scr, hs.ctx_sig, hs.ctx_scr,
    hs.rnd_sig, hs.rnd_scr, hs.sig_scr, hs.sig_args, hs.scr_args, hs.stk_sk, hs.stk_msg, hs.stk_ctx, hs.stk_rnd,
    hs.stk_sig, hs.stk_scr, hs.stk_args, hs.f_sk, hs.f_msg, hs.f_ctx, hs.f_rnd, hs.f_sig, hs.f_scr]

/-- The callee's precondition, with the 40 bytes of stack of its frames. -/
theorem sg_pre (hn : NOk p.n) (h : DG p σ) (hν : Nu p σ ν) : (signContract p Arm.abi 40).pre ν := by
  have h64 := h.sp
  have hf := h.spf
  have hsp : ν.sp.toNat = σ.sp.toNat - 24 := by rw [hν.sp, sp24 h64]
  have eB := below64 h64 hf
  have hs : FrameStack.belowA ν.sp 40 = ⟨at' (Q σ) 0, 40⟩ := by
    refine congrArg (fun a => (⟨a, 40⟩ : Region)) (eq_at ?_ ?_) <;> rw [q_toNat h64]
    · rw [State.addr, BitVec.toNat_setWidth, BitVec.toNat_sub, hsp, BitVec.toNat_ofNat]
      simp only [Nat.reducePow]
      omega
    · omega
  have sub : Region.Sub ⟨at' (Q σ) 0, 40⟩ (below σ 64) := by rw [eB]; exact Region.sub_prefix (by decide)
  refine Rec.contract_pre_apart (n := 16) (sg_pre16 (sg_of hn h hν)) (by rw [hsp]; omega) fun r hr => ?_
  rw [hs]
  simp only [hν.rd, hν.wr, rdC, wrC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.stk_sk.sub_left sub
  · exact h.stk_msg.sub_left sub
  · exact h.stk_ctx.sub_left sub
  · exact (h.stk_sk.sub_left sub).sub_right (rnd_sub σ)
  · exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)
  · exact h.stk_sig.sub_left sub
  · exact h.stk_scr.sub_left sub

end

/-! ## The callee's contract -/

section
variable {p : Params} {σ ν : State}

/-- The bytes the callee reads, which the frame's writes leave as they were. -/
theorem nu_bytes (hn : NOk p.n) (h : DG p σ) (hν : Nu p σ ν) :
    bytesAt ν.mem (skA ν) p.skLen = skB p σ ∧
      bytesAt ν.mem (msgA ν) (msgL ν) = bytesAt σ.mem (msgA σ) (msgL σ) ∧
      bytesAt ν.mem (ctxA ν) (ctxL ν) = bytesAt σ.mem (ctxA σ) (ctxL σ) ∧
      bytesAt ν.mem (rndA ν) p.n = skPkSeed p (skB p σ) ∧
      bytesAt ν.mem (State.addr (sigB ν)) p.sigLen = bytesAt σ.mem (State.addr (dsig σ)) p.sigLen := by
  have fsk := h.f_sk
  have fm := h.f_msg
  have fc := h.f_ctx
  have fs := h.f_sig
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show bytesAt ν.mem (State.addr (ν.gpr .r0)) p.skLen = _
    rw [hν.r0]; exact fr_bytes h hν.mem h.stk_sk (by omega)
  · show bytesAt ν.mem (State.addr (ν.gpr .r1)) (ν.gpr .r2).toNat = _
    rw [hν.r1, hν.r2]; exact fr_bytes h hν.mem h.stk_msg (by omega)
  · show bytesAt ν.mem (State.addr (ν.gpr .r3)) (stackArg ν 0).toNat = _
    rw [hν.r3, hν.a0]; exact fr_bytes h hν.mem h.stk_ctx (by omega)
  · show bytesAt ν.mem (State.addr (stackArg ν 1)) p.n = _
    rw [hν.a1, rnd_addr h hn, fr_bytes h hν.mem (h.stk_sk.sub_right (rnd_sub σ)) (by omega),
      show 2 * p.n = p.n * 2 from Nat.mul_comm _ _, Sign.key_chunk p σ (by decide)]
    rfl
  · show bytesAt ν.mem (State.addr (stackArg ν 2)) p.sigLen = _
    rw [hν.a2]; exact fr_bytes h hν.mem h.stk_sig (by omega)

/-- The callee's leak is the caller's. -/
theorem nu_leak (hn : NOk p.n) (h : DG p σ) (hν : Nu p σ ν) :
    signMessageLeak p (bytesAt ν.mem (skA ν) p.skLen) (bytesAt ν.mem (msgA ν) (msgL ν))
      (bytesAt ν.mem (ctxA ν) (ctxL ν)) (bytesAt ν.mem (rndA ν) p.n) = dgLeak p σ := by
  obtain ⟨e1, e2, e3, e4, -⟩ := nu_bytes hn h hν
  rw [e1, e2, e3, e4]; rfl

theorem sg_pub {σ₁ σ₂ ν₁ ν₂ : State} (hn : NOk p.n) (h₁ : DG p σ₁) (h₂ : DG p σ₂) (n₁ : Nu p σ₁ ν₁)
    (n₂ : Nu p σ₂ ν₂) (hp : DPub p σ₁ σ₂) : (signContract p Arm.abi 40).pub ν₁ ν₂ := by
  sig_pub [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
    List.range, List.range.loop]
  exact ⟨by rw [n₁.sp, n₂.sp, hp.sp], (nu_leak hn h₁ n₁).trans (hp.leak.trans (nu_leak hn h₂ n₂).symm),
    by rw [n₁.r0, n₂.r0, hp.r0], by rw [n₁.r1, n₂.r1, hp.r1], by rw [n₁.r2, n₂.r2, hp.r2],
    by rw [n₁.r3, n₂.r3, hp.r3], by rw [n₁.a0, n₂.a0, hp.a0], by rw [n₁.a1, n₂.a1, hp.r0],
    by rw [n₁.a2, n₂.a2]; exact hp.a1, by rw [n₁.a3, n₂.a3]; exact hp.a2⟩

/-- The callee's postcondition, as the caller's. -/
theorem post_of (hn : NOk p.n) (h : DG p σ) (hν : Nu p σ ν) {t : State}
    (hpost : (signContract p Arm.abi 40).post ν t) : dgOut p σ t.mem (ret32 t) := by
  have h' : Sign.sgOut p ν t.mem (ret32 t) := by
    sig_post [Spec.SlhDsa.signContract, Spec.SlhDsa.signSig, Arm.abi, argRegs, reduceClassify, Loc.val,
      List.range, List.range.loop] at hpost
    exact hpost
  obtain ⟨e1, e2, e3, e4, e5⟩ := nu_bytes hn h hν
  have es : sigB ν = dsig σ := hν.a2
  unfold Sign.sgOut at h'
  rw [es] at e5
  rw [e2, e3, es, e5, show skB p ν = skB p σ from e1, show Sign.rndB p ν = skPkSeed p (skB p σ) from e4] at h'
  exact h'

theorem dgOut_congr {m m' : Mem} {r r' : BitVec 32} (h : dgOut p σ m r) (hr : r' = r)
    (hm : bytesAt m' (State.addr (dsig σ)) p.sigLen = bytesAt m (State.addr (dsig σ)) p.sigLen) :
    dgOut p σ m' r' := by
  unfold dgOut at h ⊢
  rw [hm, hr]
  exact h

end

/-! ## `Verified` -/

section
variable {p : Params} {name : String} {body : Prog isa} {σ w : State}

/-- What the callee may access, the caller may. -/
theorem call_covers (h : DG p σ) (hw : Blk p σ w) :
    Covers (rdC p σ ++ wrC p σ) (w.rd ++ w.wr) ∧ Covers (wrC p σ) w.wr := by
  have fsk := h.f_sk
  simp only [Params.skLen] at fsk
  rw [hw.rd, hw.wr, h.rd, h.wr]
  refine ⟨Covers.of_forall fun r hr => ?_, Covers.of_mem fun r hr => ?_⟩
  · simp only [rdC, wrC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inl =>
      exact Covers.one ⟨⟨skA σ, p.skLen⟩, by simp,
        Offset.contains_base _ (by simp only [Params.skLen]; omega) (by omega)⟩
    case inr.inr.inr.inr.inl =>
      exact Covers.one ⟨FR σ, by simp, Offset.contains _ (by decide) (by decide) (by decide)⟩
    all_goals exact Covers.of_mem fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp
  · simp only [wrC, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl <;> simp

/-- After the call. -/
structure Called (p : Params) (σ w t : State) : Prop where
  rd : t.rd = w.rd
  wr : t.wr = w.wr
  sp : t.sp = w.sp
  frame : Frame (wrC p σ ++ [FrameStack.belowA w.sp (FrameStack.armStack body)]) w.mem t.mem
  pres : ∀ r ∈ preserved, r ≠ .lr → t.gpr r = w.gpr r
  out : dgOut p σ t.mem (ret32 t)

theorem call_ok (hn : NOk p.n)
    (hv : ∀ s, (signContract p Arm.abi 40).pre s → ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
      (signContract p Arm.abi 40).post s s')
    (hd : FrameStack.armStack body ≤ 40) (h : DG p σ) (hw : Blk p σ w) :
    WP isa (.call name body) w (Called (body := body) p σ w) := by
  have hν := nu_of h hw
  obtain ⟨hc, hcw⟩ := call_covers h hw
  have h64 := h.sp
  refine FrameStack.WP.callF hv (sg_pre hn h hν) hc hcw (by rw [hw.sp, sp24 h64]; omega)
    fun t trd twr tsp tfr tpres tpost => ⟨trd, twr, tsp, tfr, tpres, post_of hn h hν tpost⟩

theorem signDet_wp (hS : Set4 p)
    (hv : ∀ s, (signContract p Arm.abi 40).pre s → ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
      (signContract p Arm.abi 40).post s s')
    (hd : FrameStack.armStack body ≤ 40) (h : DG p σ) :
    WP isa (signDetBody p name body) σ fun s' => abiPreserved σ s' ∧ dgOut p σ s'.mem (ret32 s') := by
  have hn : NOk p.n := (Sign.set4_ip hS).vp.n
  have h64 := h.sp
  have hf := h.spf
  have hq := q_toNat h64
  refine WP.alloc ⟨by decide, by decide, by decide, by decide⟩ (by omega) ?_
  refine WP.seq (WP.mono (blk_ok hn h) fun w hw => ?_)
  refine WP.seq (WP.mono (call_ok (name := name) hn hv hd h hw) fun t ht => ?_)
  have hin : InRegions (t.rd ++ t.wr) (at' (Q σ) 56) 4 :=
    ⟨FR σ, List.mem_append_right _ (by rw [ht.wr, hw.wr]; exact List.mem_cons_self ..),
      Offset.contains _ (by decide) (by decide) (by decide)⟩
  refine Sign.wp_ldrSp (a := at' (Q σ) 56) (by decide)
    (by rw [ht.sp, hw.sp]; exact fraddr h64 hf (d := 56) rfl (by decide)) hin fun s2 u2 => WP.block_nil ?_
  intro m u hfm
  -- the return address, which the call kept
  have hlr : t.mem.readW (at' (Q σ) 56) 32 = σ.gpr .lr := by
    refine (Frame.readW ht.frame (r := ⟨at' (Q σ) 56, 4⟩) (Region.contains_self _ _) (fun r hr => ?_)
      (by decide)).trans hw.w16
    simp only [wrC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hsub : Region.Sub ⟨at' (Q σ) 56, 4⟩ (below σ 64) := by
      rw [below64 h64 hf]; exact Offset.sub _ (by decide) (by decide)
    rcases hr with rfl | rfl | rfl
    · exact (h.stk_sig.sub_left hsub)
    · exact (h.stk_scr.sub_left hsub)
    · show Region.Disjoint _ ⟨State.addr (w.sp - BitVec.ofNat 32 (FrameStack.armStack body)),
        FrameStack.armStack body⟩
      rw [FrameStack.addr_sub' (by rw [hw.sp, sp24 h64]; omega), hw.sp, fr0 h64 hf, show at' (Q σ) 56 = at' (Q σ) 40 + BitVec.ofNat 64 16 from (Blocks.ofNat_add' _ 40 16).symm]
      exact Offset.disjoint_below _ (by omega)
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
  · show s2.gpr r = σ.gpr r
    by_cases hl : r = .lr
    · subst hl; rw [u2.gpr, hlr]
    · rw [u2.other _ hl, ht.pres r hr hl, hw.gpr r (ne_r12_of_preserved hr) hl]
  · show s2.sp + BitVec.ofNat 32 24 = σ.sp
    rw [u2.sp, ht.sp, hw.sp]; exact BitVec.sub_add_cancel _ _
  · refine dgOut_congr ht.out ?_ ?_
    · show BitVec.setWidth 32 (s2.gpr .r1 ++ s2.gpr .r0) = BitVec.setWidth 32 (t.gpr .r1 ++ t.gpr .r0)
      rw [u2.other _ (by decide), u2.other _ (by decide)]
    · show bytesAt m _ _ = _
      have fs := h.f_sig
      rw [← u2.mem]
      refine Blocks.bytesAt_frame hfm (fun r hr => ?_) (by omega)
      simp only [List.mem_singleton] at hr; subst hr
      rw [fr0 h64 hf]
      exact (h.stk_sig.sub_left (fr_sub h)).symm

end

/-! ## Constant time

The block of the call's arguments addresses memory only from `sp` and `r12`
(which it sets to `sp` first and never writes again), equal in both runs
(`args_ct`); the call is constant time by its contract, whose public
arguments are the caller's (`sg_pub`); the return address's load is from `sp`. -/

/-- The stack pointer and `r12` agree. -/
def SpEq (s t : State) : Prop := s.sp = t.sp ∧ s.gpr .r12 = t.gpr .r12

theorem single_ct {P Q : State → State → Prop} {i : Instr}
    (addresses : ∀ s t, P s t → addrs i s = addrs i t)
    (post : ∀ s t u v, P s t → exec i s = some u → exec i t = some v → Q u v) :
    RelCT isa P (.block [i]) Q := by
  intro s t tr1 tr2 u v h e1 e2
  rw [Exec.block_iff] at e1 e2
  simp only [execBlock] at e1 e2
  split at e1
  · cases e1
  · rename_i a ha
    split at e2
    · cases e2
    · rename_i b hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.append_nil] at e1 e2
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl⟩ := e2
      exact ⟨by rw [addresses s t h], post s t a b h ha hb⟩

theorem spBlock_ct (code : List Instr) (keep : ∀ i ∈ code, clobbers i .r12 = false)
    (leak : ∀ i ∈ code, ∀ s t : State, SpEq s t → addrs i s = addrs i t) :
    RelCT isa SpEq (.block code) SpEq := by
  induction code with
  | nil => exact RelCT.block_nil (fun _ _ h => h)
  | cons i rest ih =>
    have first : RelCT isa SpEq (.block [i]) SpEq := by
      apply single_ct (fun s t h => leak i (by simp) s t h)
      intro s t u v h e1 e2
      exact ⟨(exec_sp e1).trans (h.1.trans (exec_sp e2).symm),
        (exec_gpr (keep i (by simp)) e1).trans (h.2.trans (exec_gpr (keep i (by simp)) e2).symm)⟩
    exact RelCT.block_append (first.seq (ih (fun j hj => keep j (by simp [hj]))
      (fun j hj => leak j (by simp [hj]))))

theorem args_ct (p : Params) : RelCT isa (fun s t => s.sp = t.sp) (.block (signDetArgs p)) fun _ _ => True := by
  have start : RelCT isa (fun s t => s.sp = t.sp) (.block [.addSp .r12 0]) SpEq := by
    apply single_ct (fun _ _ _ => rfl)
    intro s t u v h e1 e2
    simp only [exec, Nat.reduceLT, ite_true, Option.some.injEq] at e1 e2
    subst u; subst v
    exact ⟨h, by simp only [State.setReg, ite_true, h]⟩
  have rest := spBlock_ct (List.drop 1 (signDetArgs p)) (fun i hi => by
      simp only [signDetArgs, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun i hi s t hst => by
      simp only [signDetArgs, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [addrs, hst.1, hst.2])
  exact (RelCT.block_append (start.seq rest)).mono (fun _ _ h => h) fun _ _ _ => trivial

theorem rdC_eq {p : Params} {σ₁ σ₂ : State} (hp : DPub p σ₁ σ₂) : rdC p σ₂ = rdC p σ₁ ∧ wrC p σ₂ = wrC p σ₁ := by
  refine ⟨?_, ?_⟩
  · simp only [rdC, skA, msgA, msgL, ctxA, ctxL, Q, hp.r0, hp.r1, hp.r2, hp.r3, hp.a0, hp.sp]
  · simp only [wrC, DSIG, DSCR, dsig, dscr, hp.a1, hp.a2]

section
variable {p : Params} {name : String} {body : Prog isa}

theorem signDet_ct (hS : Set4 p)
    (hv : ∀ s, (signContract p Arm.abi 40).pre s → ∃ t s', Exec isa body s t s' ∧ abiPreserved s s' ∧
      (signContract p Arm.abi 40).post s s')
    (hct : ConstantTime isa (signContract p Arm.abi 40).pre (signContract p Arm.abi 40).pub body)
    (hd : FrameStack.armStack body ≤ 40) :
    ConstantTime isa (dgK p).pre (dgK p).pub (signDetBody p name body) := by
  intro σ₁ σ₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  have hK₁ : DG p σ₁ := h₁
  have hK₂ : DG p σ₂ := h₂
  have hE : DPub p σ₁ σ₂ := hpub
  have hn : NOk p.n := (Sign.set4_ip hS).vp.n
  have hrw := rdC_eq hE
  have hc : RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (signDetBody p name body) fun _ _ => True := by
    unfold signDetBody
    refine RelCT.allocFrame (RelCT.mono (P := fun a b => a = allocated 24 σ₁ ∧ b = allocated 24 σ₂) ?_
      (fun a b ⟨s₁, s₂, ⟨e1, e2⟩, ha, hb⟩ => ⟨by rw [ha, e1], by rw [hb, e2]⟩) fun _ _ h => h)
    refine Hash.relSeq (A₁ := (· = allocated 24 σ₁)) (A₂ := (· = allocated 24 σ₂)) (B₁ := Blk p σ₁)
      (B₂ := Blk p σ₂) ((args_ct p).mono (fun a b ⟨ha, hb⟩ => by
        rw [ha, hb]; show σ₁.sp - BitVec.ofNat 32 24 = σ₂.sp - BitVec.ofNat 32 24; rw [hE.sp])
        fun _ _ h => h)
      (fun a ha => ha ▸ blk_ok hn hK₁) (fun b hb => hb ▸ blk_ok hn hK₂) ?_
    refine Hash.relSeq (B₁ := fun t => t.sp = σ₁.sp - BitVec.ofNat 32 24)
      (B₂ := fun t => t.sp = σ₂.sp - BitVec.ofNat 32 24) ?_
      (fun a ha => WP.mono (call_ok (name := name) hn hv hd hK₁ ha) fun t ht => ht.sp.trans ha.sp)
      (fun b hb => WP.mono (call_ok (name := name) hn hv hd hK₂ hb) fun t ht => ht.sp.trans hb.sp) ?_
    · refine RelCT.call hv hct (rdC p σ₁) (wrC p σ₁) fun a b ⟨ha, hb⟩ => ?_
      have n₁ := nu_of hK₁ ha
      have n₂ := nu_of hK₂ hb
      rw [hrw.1, hrw.2] at n₂
      obtain ⟨c₁, w₁⟩ := call_covers hK₁ ha
      obtain ⟨c₂, w₂⟩ := call_covers hK₂ hb
      rw [hrw.1, hrw.2] at c₂
      rw [hrw.2] at w₂
      exact ⟨sg_pre hn hK₁ n₁, sg_pre hn hK₂ n₂, sg_pub hn hK₁ hK₂ n₁ n₂ hE, c₁, w₁, c₂, w₂⟩
    · exact single_ct (fun a b ⟨ha, hb⟩ => by simp only [addrs, ha, hb, hE.sp]) fun _ _ _ _ _ _ _ => trivial
  exact (hc _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-- Deterministic signing, a call of signing `body` (any code that meets
`signContract` with 40 bytes of stack), meets `signDeterministicContract`
with 64 bytes of stack in constant time. -/
theorem signDet_verified (hS : Set4 p) (hv : Verified Arm.target body (signContract p Arm.abi 40))
    (hd : FrameStack.armStack body ≤ 40) :
    Verified Arm.target (signDetBody p name body) (signDeterministicContract p Arm.abi 64) :=
  Verified.of_correct (k := dgK p) (fun s h => by
      obtain ⟨t, s', e, ha, hq⟩ := signDet_wp (name := name) hS hv.1 hd h
      exact ⟨t, s', e, ha, hq⟩)
    (signDet_ct hS hv.1 hv.2.1 hd) (dg_implies hS)

end

/-! ## Without secret residue -/

theorem frameOk_64 : FrameOk 64 := by decide

theorem wipe16_codeOk : CodeOk (Impl.Scrub.Arm.wipeBelow 16) 16 := by decide

/-- A frame record and copies of 4 stack argument slots use 24 bytes of stack. -/
theorem framed4_recordOk {c : Prog isa} (h : CodeOk c 16) : Rec.RecordOk (Impl.Frame.Arm.framed 4 c) 40 :=
  (Rec.RecordOk.of h).framed (by
    have := h.1
    have e : Impl.Frame.Arm.argFrame (3 + 1) = 16 := rfl
    simp only [e, Impl.Frame.Arm.framed, Impl.Frame.Arm.withArgs, FrameStack.armStack, List.length_cons, List.length_nil]
    omega)

/-- Signing as emitted keeps its frames within its 40 bytes. -/
theorem signFn_recordOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : CodeOk f.t4 0) :
    Rec.RecordOk (Impl.SlhDsa.Arm.Fn.sign p f) 40 :=
  framed4_recordOk (CodeOk.seq (Sign.sign_codeOk p f h) (CodeOk.seq wipe16_codeOk (Sign.blk_codeOk _)))

theorem signDetBody_recordOk (p : Params) (name : String) {b : Prog isa} (hb : Rec.RecordOk b 40) :
    Rec.RecordOk (signDetBody p name b) 64 :=
  .alloc (n := 40) (.seq (.of (Sign.blk_codeOk _)) (.seq (.call hb) (.of (Sign.blk_codeOk _))))

theorem signDetOut (p : Params) :
    PostOut (signDeterministicContract p Arm.abi 64) ((signDeterministicSig p).retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, msg, ml, ctx, cl, sig, sc], _ =>
      simp only [signDeterministicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      have e : bytesAt m₁ (ArgWord.addr.ofRaw sig) p.sigLen = bytesAt m₂ (ArgWord.addr.ofRaw sig) p.sigLen :=
        Sign.bytesAt_local hb.2.2.2.1
      revert h
      show (match formatMessage _ _ with
        | none => r = 2 ∧ bytesAt m₁ _ p.sigLen = _
        | some M' => r = 1 ∧ bytesAt m₁ _ p.sigLen = _) →
        (match formatMessage _ _ with
        | none => r = 2 ∧ bytesAt m₂ _ p.sigLen = _
        | some M' => r = 1 ∧ bytesAt m₂ _ p.sigLen = _)
      rw [e]
      exact id

/-- `vg_slhdsa_shake_*_sign_deterministic` as emitted, a call of
`vg_slhdsa_shake_{set}_sign` as emitted, over any `forsSign` and `xmssTree`
verified against their contracts and without frames, and a `thash4` without
frames or indirect calls, meets its contract in constant time and returns
without secret residue. -/
theorem signDet_scrubbed {p : Params} (hS : Shake3 p) (module name set : String) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode p f) (Proof.SlhDsa.Arm.xmssContract p))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode p f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode p f) (Proof.SlhDsa.Arm.forsContract p))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode p f).noFrames = true) (ht : CodeOk f.t4 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.signDeterministic p f set)
      ((signDeterministicApi p module name).contract Arm.abi (64 + 24)) 32 :=
  Rec.framedAll_of (api := signDeterministicApi p module name)
    { code := signDetBody p s!"vg_slhdsa_shake_{set}_sign" (Impl.SlhDsa.Arm.Fn.sign p f)
      verified := signDet_verified hS.set4 (Sign.sign_scrubbed hS "" "" hx hxn hf hfn ht).verified
        (signFn_recordOk p f ht).depth }
    (signDetOut p) (signDetBody_recordOk p _ (signFn_recordOk p f ht)) frameOk_64
    (Proof.SlhDsa.signDet_local p _)
    (by rcases hS with rfl | rfl | rfl <;> arm_frame_sat)
    (hm := rfl) (hp := rfl)

/-! The parameter sets, as their registrations name them. -/

theorem signDet128s_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_128s f) (Proof.SlhDsa.Arm.xmssContract shake_128s))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode shake_128s f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode shake_128s f) (Proof.SlhDsa.Arm.forsContract shake_128s))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode shake_128s f).noFrames = true) (ht : CodeOk f.t4 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.signDeterministic shake_128s f "128s")
      (signDeterministicShake_128sApi.contract Arm.abi (64 + 24)) 32 :=
  signDet_scrubbed (.inl rfl) _ _ "128s" hx hxn hf hfn ht

theorem signDet128f_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_128f f) (Proof.SlhDsa.Arm.xmssContract shake_128f))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode shake_128f f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode shake_128f f) (Proof.SlhDsa.Arm.forsContract shake_128f))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode shake_128f f).noFrames = true) (ht : CodeOk f.t4 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.signDeterministic shake_128f f "128f")
      (signDeterministicShake_128fApi.contract Arm.abi (64 + 24)) 32 :=
  signDet_scrubbed (.inr (.inl rfl)) _ _ "128f" hx hxn hf hfn ht

theorem signDet256s_scrubbed {f : Impl.SlhDsa.Arm.Shake.Fns}
    (hx : Verified Arm.target (Impl.SlhDsa.Arm.Shake.xmssCode shake_256s f) (Proof.SlhDsa.Arm.xmssContract shake_256s))
    (hxn : (Impl.SlhDsa.Arm.Shake.xmssCode shake_256s f).noFrames = true)
    (hf : Verified Arm.target (Impl.SlhDsa.Arm.Shake.forsCode shake_256s f) (Proof.SlhDsa.Arm.forsContract shake_256s))
    (hfn : (Impl.SlhDsa.Arm.Shake.forsCode shake_256s f).noFrames = true) (ht : CodeOk f.t4 0) :
    VerifiedScrubbed Arm.target (Impl.SlhDsa.Arm.Fn.signDeterministic shake_256s f "256s")
      (signDeterministicShake_256sApi.contract Arm.abi (64 + 24)) 32 :=
  signDet_scrubbed (.inr (.inr rfl)) _ _ "256s" hx hxn hf hfn ht

end VG.Proof.SlhDsa.Arm.SignDet
