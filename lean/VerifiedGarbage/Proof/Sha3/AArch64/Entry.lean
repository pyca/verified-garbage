module

public import VerifiedGarbage.Proof.Sha3.AArch64.CallD8
public import VerifiedGarbage.Proof.Framework.AArch64.CallWipeConsts
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
public import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Sig

/-!
# The function that calls a function with a permutation's address in `d8`

`Verified.entryD8C`: code verified against `Contract.d8 n` of `sig.contract`
under `abi.withConsts`, with `stack` bytes of stack, for a function whose
arguments are all in registers, is verified against `sig.contract` under
`(abi.withConsts …).withFns [n]` with `stack + 16` bytes when called by
`entryD8 n`, which puts `n`'s address in `d8` around the call: the address
is public there (`Abi.withFns`), as `Contract.d8` needs. As
`Verified.callWipeC'` (`Proof/Framework/AArch64/CallWipe.lean`), for a frame
of 16 bytes and one call: the precondition must read the memory on entry,
and the postcondition the memory on entry and on return, only within the
function's buffers (`hpre`, `hpost`, `hpostR`).
-/

@[expose] public section

namespace VG.Proof.Sha3.AArch64

open VG VG.AArch64 VG.Impl.Sha3.AArch64

/-! ## The frame -/

/-- The address `off` bytes into the frame of `s`'s caller. -/
abbrev eslot (s : State) (off : Nat) : Addr := s.sp - BitVec.ofNat 64 16 + BitVec.ofNat 64 off

/-- The state after the frame's allocation and `umov x16, v8.d[0]`. -/
abbrev eSave₁ (s : State) : State := (allocated 16 s).write .x .x16 (laneOf s .v8 0)

/-- The state after the frame's allocation and `enterD8 n`. -/
def eSave (n : String) (s : State) : State :=
  ((({ eSave₁ s with
      mem := (s.mem.write (eslot s 0) 8 (s.gpr .x30)).write (eslot s 8) 8 (laneOf s .v8 0) } : State).write
    .x .x16 (s.syms n)).setV .v8 (setLane (s.v .v8) 64 0 (s.syms n)))

@[simp] theorem eSave_sp (n : String) (s : State) : (eSave n s).sp = s.sp - BitVec.ofNat 64 16 := rfl
@[simp] theorem eSave_rd (n : String) (s : State) : (eSave n s).rd = s.rd := rfl
@[simp] theorem eSave_wr (n : String) (s : State) :
    (eSave n s).wr = ⟨s.sp - BitVec.ofNat 64 16, 16⟩ :: s.wr := rfl
@[simp] theorem eSave_syms (n : String) (s : State) : (eSave n s).syms = s.syms := rfl
@[simp] theorem eSave_dit (n : String) (s : State) : (eSave n s).dit = s.dit := rfl

/-! ## The caller's contract -/

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- The state the function runs from, with the permissions of its
contract: after the call. -/
def eEntry (n : String) (s : State) : State := (eSave n s).callEntry.withRegions s.rd s.wr

@[simp] theorem eEntry_sp (n : String) (s : State) : (eEntry n s).sp = s.sp - BitVec.ofNat 64 16 := rfl
@[simp] theorem eEntry_mem (n : String) (s : State) : (eEntry n s).mem = (eSave n s).mem := rfl
@[simp] theorem eEntry_rd (n : String) (s : State) : (eEntry n s).rd = s.rd := rfl
@[simp] theorem eEntry_wr (n : String) (s : State) : (eEntry n s).wr = s.wr := rfl
@[simp] theorem eEntry_syms (n : String) (s : State) : (eEntry n s).syms = s.syms := rfl

end

/-! ## Under `abi.withConsts`, with the permutation's address public -/

section
variable {sig : Sig} {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
  {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- The public data under `A.withFns [n]`: that under `A`, and `n`'s address. -/
theorem pub_fns {A : Abi isa} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {st : Nat} {n : String} {s₁ s₂ : State}
    (h : (sig.contract (A.withFns [n]) pre post wa st leak).pub s₁ s₂) :
    (sig.contract A pre post wa st leak).pub s₁ s₂ ∧ s₁.syms n = s₂.syms n := by
  simp only [Sig.contract, Abi.withFns] at h ⊢
  revert h
  split
  · exact fun h => h.elim
  · intro h
    cases leak with
    | none => exact ⟨⟨h.1.1, h.2⟩, h.1.2 n (List.mem_singleton_self _)⟩
    | some f => exact ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.1.2 n (List.mem_singleton_self _)⟩

end

end VG.Proof.Sha3.AArch64
