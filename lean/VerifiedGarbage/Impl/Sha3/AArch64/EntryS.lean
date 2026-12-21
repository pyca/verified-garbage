module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Sha3.AArch64.ViaD8
public import VerifiedGarbage.Impl.Sha3.AArch64.CallForm

/-!
# Calling a function with addresses in the frame

A function that is the same code for every implementation of the functions
it calls, and whose callees need every callee-saved register for
themselves, calls them by their addresses (`callS`), which its caller leaves
in the bottom of its frame: at `sp`, `sp + 8`, … on entry. `entryS S R name
body` is the function that calls such a function, `name`, whose code is
`body`, with the addresses of `S` in its frame and, as `entryDS` does, those of
`R` in the registers it pairs them with.
-/

@[expose] public section

namespace VG.Impl.Sha3.AArch64

open VG.AArch64

/-- Put the addresses of the functions `S` lists at `sp + 8 * i`, …. -/
def putAddrs : Nat → List String → List Instr
  | _, [] => []
  | i, m :: S => [.adrSym .x16 m, .strSp .x16 (8 * i)] ++ putAddrs (i + 1) S

/-- Save the return address, then each register `R` lists, putting in it the
address of the function `R` pairs it with, above the addresses of the
functions `S` lists, at the bottom of the frame. -/
def enterS (S : List String) (R : List (String × VReg)) : List Instr :=
  .strSp .x30 (saveOff S.length) :: (saveRegs (saveOff S.length) 0 R ++ putAddrs 0 S)

/-- A call of `name`, whose code is `body`, with the address of each function
`R` lists in the register it pairs it with, and those of the functions `S`
lists at the bottom of its frame. -/
def entryS (S : List String) (R : List (String × VReg)) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.alloc (frameDS S.length R.length))
    (.seq (.block (enterS S R)) (.seq (.call name body) (.block (leaveDS R S.length))))
    (.free (frameDS S.length R.length))

/-- `c`, with its frame record, but in Go's functions, whose callers do not read them. -/
def link (fr : Impl.Frame.AArch64.Frames) (c : Prog isa) : Prog isa := match fr with
  | .go => c
  | .rust => Impl.Frame.AArch64.framed c

/-- The bytes of stack a push takes. -/
def frameBytes : Instr → Nat
  | .alloc bytes | .pushPair _ _ bytes => bytes
  | _ => 16

/-- Whether the bytes a frame's push takes are `frameBytes`: not `allocDyn`'s,
whose size is in a register, nor Go's frames', which no code given to `viaSAt`
has. -/
def fixedFrame : Instr → Bool
  | .allocDyn .. | .strLrPre _ | .sturFp => false
  | _ => true

/-- Replace calls of the functions in the entry frame by indirect calls.
Track the bytes pushed since entry at every nested call. Calls within a frame
whose size is in a register stay calls by name: the entry frame is at no fixed
offset from its stack pointer. A function called at two depths is two functions,
with other offsets: `f` gives the name of the one for a call at a depth. -/
def viaSAt (L : List String) : Nat → Prog isa → (f : Nat → String → String := fun _ m => m) → Prog isa
  | _, .block is, _ => .block is
  | d, .seq a b, f => .seq (viaSAt L d a f) (viaSAt L d b f)
  | d, .ite cd a b, f => .ite cd (viaSAt L d a f) (viaSAt L d b f)
  | d, .loop b cd, f => .loop (viaSAt L d b f) cd
  | d, .call m b, f =>
    if L.contains m then callS (d + 8 * L.idxOf m) m b else .call (f d m) (viaSAt L d b f)
  | d, .frame i b j, f => if fixedFrame i then .frame i (viaSAt L (d + frameBytes i) b f) j else .frame i b j
  | _, .icall i m b nx, _ => .icall i m b nx

end VG.Impl.Sha3.AArch64
