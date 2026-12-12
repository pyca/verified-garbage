module

public import VerifiedGarbage.Impl.ICall.Arm
public import VerifiedGarbage.Impl.ICall.ArmWrap

/-!
# Calls by addresses in stack slots, from code with frames, on ARMv7

`Code.viaSlotsAt ns c` is `c` with each call of a function `n` that `ns`
names made a call by the address in its stack slot, `sp + off` where `ns`
gives `off` at `c`'s entry: `ldr r12, [sp, #off']; blx r12`, where `off'` is
`off` plus the bytes of the frames around the call (`frameBytes`), so that it
is the same slot wherever the call is. It is the code of a function that is
the same for every implementation of the functions `ns` names, whose caller
leaves their addresses in the slots above the stack pointer it enters with.

`slotWrap k ns bodyN body` is that caller, a wrapper per implementation: it
saves `r10` and `lr` in a frame of 8 bytes, allocates `wrapBytes k` bytes for
the body's `k` words of stack arguments, which it copies there as `sigWrap`
does, and above them `slotBytes ns` bytes whose words hold the addresses of
the functions `ns` names, in order (through `r10`), then calls the body with
the registers `r0`–`r3` as they came, and returns what it returns.
-/

@[expose] public section

namespace VG.Impl.Arm

open VG.Arm

/-- The bytes a frame's push moves the stack pointer down by. -/
def frameBytes : Instr → Nat
  | .push rs => 4 * rs.length
  | .alloc n => n
  | _ => 0

/-- `ns` with each slot's offset from a stack pointer `k` bytes lower. -/
def shiftSlots (k : Nat) (ns : List (String × Nat)) : List (String × Nat) :=
  ns.map fun p => (p.1, p.2 + k)

/-- `c` with each call of a function `ns` names made a call by the address in
its stack slot, at the offset `ns` gives from the stack pointer `c` starts
with, in the frames of `c` and in the bodies of the functions it calls. -/
def Code.viaSlotsAt (ns : List (String × Nat)) : Prog isa → Prog isa
  | .block is => .block is
  | .seq a b => .seq (viaSlotsAt ns a) (viaSlotsAt ns b)
  | .ite cd a b => .ite cd (viaSlotsAt ns a) (viaSlotsAt ns b)
  | .loop b cd => .loop (viaSlotsAt ns b) cd
  | .call m b => match ns.lookup m with
    | some off => callSlot m off (viaSlotsAt ns b)
    | none => .call m (viaSlotsAt ns b)
  | .frame i b j => .frame i (viaSlotsAt (shiftSlots (frameBytes i) ns) b) j
  | .icall i m b nx => .icall i m b nx

/-- The bytes of the slots of the functions `ns` names, a word each, rounded
up to a multiple of 8. -/
def slotBytes (ns : List String) : Nat := (4 * ns.length + 7) / 8 * 8

/-- Store the address of each function `ns` names, through `r10`, at
`r12 + off`, `r12 + off + 4`, …. -/
def storeAddrs (off : Nat) : List String → List Instr
  | [] => []
  | n :: ns => .adrSym .r10 n :: .str .r10 .r12 off :: storeAddrs (off + 4) ns

/-- The wrapper's code between its frames and the call: `r12 = sp`, the `k`
stack arguments copied, and the addresses of the functions `ns` names in the
slots above them. -/
def slotWrapArgs (k : Nat) (ns : List String) : List Instr :=
  .addSp .r12 0 :: copyArgs (wrapBytes k + slotBytes ns + 8) 0 k ++ storeAddrs (wrapBytes k) ns

/-- The call of `bodyN`, whose code is `body`, with the `k` stack arguments
copied below the frame that keeps `r10` and `lr`, and the addresses of the
functions `ns` names in the slots above them. -/
def slotWrap (k : Nat) (ns : List String) (bodyN : String) (body : Prog isa) : Prog isa :=
  .frame (.push [.r10, .lr])
    (.seq (.frame (.alloc (wrapBytes k + slotBytes ns))
        (.seq (.block (slotWrapArgs k ns)) (.call bodyN body)) (.free (wrapBytes k + slotBytes ns)))
      (.block [.ldrSp .lr 4]))
    (.pop .r10 8)

/-- The slots of the functions `ns` names, as the body of `slotWrap k ns`
enters with them. -/
def wrapSlots (k : Nat) (ns : List String) : List (String × Nat) :=
  ns.zipIdx.map fun p => (p.1, wrapBytes k + 4 * p.2)

end VG.Impl.Arm
