module

public import VerifiedGarbage.Impl.ICall
public import VerifiedGarbage.TCB.Arm.Isa

/-!
# Calling a function by the address in a register, on ARMv7

A function that is the same code for every implementation of a function `n`
it calls calls `n` by its address, which its caller leaves in a register `r`
that none of its code writes: `blx r`, an indirect call of `n` alone
(`Code.icalls`), whose printed code does not name `n`. Code whose caller
leaves the address in a stack slot instead, at `sp + off` where the code
starts and further above `sp` in its frames, loads it into a register that a
call changes anyway, `r12` unless it says `lr`, before each call:
`ldr r12, [sp, #off]; blx r12` (`Code.viaSlotAt`).
-/

@[expose] public section

namespace VG.Impl.Arm

open VG.Arm

/-- `blx r`: the call of `n`, whose code is `b`, by the address in `r`. -/
def callReg (n : String) (r : Reg) (b : Prog isa) : Prog isa := Code.icalls (.blx r) [(n, b)]

/-- `c` with each call of `n` made a call by the address in `r`, in the bodies
of the functions it calls too: code that is the same for every
implementation of `n` it calls. -/
def Code.viaRegAt (n : String) (r : Reg) : Prog isa → Prog isa
  | .block is => .block is
  | .seq a b => .seq (viaRegAt n r a) (viaRegAt n r b)
  | .ite cd a b => .ite cd (viaRegAt n r a) (viaRegAt n r b)
  | .loop b cd => .loop (viaRegAt n r b) cd
  | .call m b => if m = n then callReg n r (viaRegAt n r b) else .call m (viaRegAt n r b)
  | .frame i b j => .frame i (viaRegAt n r b) j
  | .icall i m b nx => .icall i m b nx

/-- `ldr r, [sp, #off]; blx r`: the call of `n`, whose code is `b`, by the
address in the stack slot at `sp + off`, through `r`, `r12` by default or
`lr`, which a call changes anyway. -/
def callSlot (n : String) (off : Nat) (b : Prog isa) (r : Reg := .r12) : Prog isa :=
  .seq (.block [.ldrSp r off]) (callReg n r b)

/-- The bytes that the push of a frame moves the stack pointer down, but for
`allocDyn`'s, which depend on a register. -/
def pushBytes : Instr → Option Nat
  | .push rs => some (4 * rs.length)
  | .alloc n => some n
  | _ => none

/-- `c` with each call of `n` made a call by the address in the stack slot at
`sp + off`, through `r` (`callSlot`), in the bodies of the functions it calls
too: code that is the same for every implementation of `n` it calls. In a
frame, the slot is the frame's bytes further above the stack pointer
(`pushBytes`); the calls in a frame of `allocDyn` stay as they are. -/
def Code.viaSlotAt (n : String) (off : Nat) (c : Prog isa) (r : Reg := .r12) : Prog isa :=
  match c with
  | .block is => .block is
  | .seq a b => .seq (viaSlotAt n off a r) (viaSlotAt n off b r)
  | .ite cd a b => .ite cd (viaSlotAt n off a r) (viaSlotAt n off b r)
  | .loop b cd => .loop (viaSlotAt n off b r) cd
  | .call m b => if m = n then callSlot n off (viaSlotAt n off b r) r else .call m (viaSlotAt n off b r)
  | .frame i b j => .frame i (match pushBytes i with | some k => viaSlotAt n (off + k) b r | none => b) j
  | .icall i m b nx => .icall i m b nx

/-- `c` with each call of a function `n` of `ns` made a call by the address in
its stack slot, at `sp + off` for `(n, off)` in `ns`, through `r`: one
`Code.viaSlotAt` for each, the last first. -/
def Code.viaSlotsAt (ns : List (String × Nat)) (c : Prog isa) (r : Reg := .r12) : Prog isa :=
  ns.foldr (fun p c => Code.viaSlotAt p.1 p.2 c r) c

/-- `push {r, lr}; adrSym r, n; bl name; ldr lr, [sp, #4]; pop {r}`: the
call of `name`, whose code is `body`, with `n`'s address in `r`, from a frame
of 8 bytes that keeps the caller's `r` and the return address. -/
def entryReg (n : String) (r : Reg) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.push [r, .lr]) (.seq (.block [.adrSym r n]) (.seq (.call name body) (.block [.ldrSp .lr 4]))) (.pop r 8)

end VG.Impl.Arm
