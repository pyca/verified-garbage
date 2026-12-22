module

public import VerifiedGarbage.TCB.Registration

/-!
# Contracts under a calling convention with functions of public address

`Abi.withFns` changes only what is public, so a contract's precondition and
postcondition under it are those under the convention itself. Stated of any
convention: for a target's own, the elaborator compares the two by unfolding
the convention's regions, seconds each time.
-/

@[expose] public section

namespace VG

variable {M : ISA} {A : Abi M} {x : String} {xs : List String} {sig : Sig}
  {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

theorem Abi.pre_withFns {s : M.State} (h : (sig.contract A pre post wa stack leak).pre s) :
    (sig.contract (A.withFns (x :: xs)) pre post wa stack leak).pre s := h

theorem Abi.post_of_withFns {s s' : M.State} (h : (sig.contract (A.withFns (x :: xs)) pre post wa stack leak).post s s') :
    (sig.contract A pre post wa stack leak).post s s' := h

end VG
