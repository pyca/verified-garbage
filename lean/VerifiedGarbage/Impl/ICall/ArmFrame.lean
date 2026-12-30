module

public import VerifiedGarbage.Impl.ICall.Arm
public import VerifiedGarbage.Impl.StackScratch.Arm

/-!
# One body for every implementation of the functions it calls, on ARMv7

`slotFrame F m ns name c` calls the function `name`, whose code is `c` with
its calls of the functions `ns` made calls by their addresses in stack slots
(`Code.viaSlotsAt`), from a frame that holds those addresses and copies of the
`m` stack argument slots of `c`. The code of `name` does not depend on which
implementation of a function of `ns` the caller passes, so that the variants
of a function that only differ in them are a frame each, and share the rest.

`Code.renameCalls f c` is `c` with the names of the functions it calls changed
by `f`: the helpers of two variants of a function, whose names tell the
variants apart, have one name where their code is made the same so.
-/

@[expose] public section

namespace VG.Impl.Arm

open VG.Arm
open VG.Impl.StackScratch.Arm (copyArg)

/-- `c` with each call of a function `n` made a call of `f n`, in the bodies of the functions it calls too. -/
def Code.renameCalls (f : String → String) : Prog isa → Prog isa
  | .block is => .block is
  | .seq a b => .seq (renameCalls f a) (renameCalls f b)
  | .ite cd a b => .ite cd (renameCalls f a) (renameCalls f b)
  | .loop b cd => .loop (renameCalls f b) cd
  | .call m b => .call (f m) (renameCalls f b)
  | .frame i b j => .frame i (renameCalls f b) j
  | .icall i m b nx => .icall i m b nx

/-- Slots of four bytes each for the functions `names`, from `off`. -/
def slotsFrom (off : Nat) : List String → List (String × Nat)
  | [] => []
  | n :: ns => (n, off) :: slotsFrom (off + 4) ns

/-- `adrSym lr, n; str lr, [r12, #off]` for each `(n, off)`. -/
def storeSlots : List (String × Nat) → List Instr
  | [] => []
  | (n, off) :: ns => .adrSym .lr n :: .str .lr .r12 off :: storeSlots ns

/-- `mov r12, sp`, then `lr` at the top of the frame of `F` bytes, copies of the `m` stack argument slots at its
bottom, and the addresses of the functions `ns` in their slots. -/
def slotSetup (F m : Nat) (ns : List (String × Nat)) : List Instr :=
  [.addSp .r12 0, .str .lr .r12 (F - 4)] ++ ((List.range m).flatMap (copyArg F) ++ storeSlots ns)

/-- The call of `name`, whose code is `c` with the functions `ns` called by the addresses in their slots, from a
frame of `F` bytes that holds them, copies of `c`'s `m` stack argument slots and the return address. -/
def slotFrame (F m : Nat) (ns : List (String × Nat)) (name : String) (c : Prog isa) : Prog isa :=
  .frame (.alloc F)
    (.seq (.block (slotSetup F m ns))
      (.seq (.call name (Code.viaSlotsAt ns c)) (.block [.ldrSp .lr (F - 4)])))
    (.free F)

end VG.Impl.Arm
