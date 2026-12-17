module

public import VerifiedGarbage.Impl.Bignum.Arm.SharedWindow
public import VerifiedGarbage.Impl.Bignum.Arm.MontCall

/-! # The three-bit window exponentiation as one function

`vg_rsa_window_exp<suffix>` is `SharedWindow.phase`, whose products call the
Montgomery product `vg_rsa_mont_mul<suffix>`: the private CRT's two powers
and FFDH's call it, rather than each holding a copy of the table build, the
scan and the square-and-multiply loop.

It keeps its return address in a frame of two words, `push {r0, lr}`, whose
first word holds the workspace pointer that the window's code reloads from
the stack (`ldr r0, [sp]`). A product's fifth argument takes that word for
the call (`op`), the workspace pointer kept in `r4`, which the product
keeps, and the word holds the pointer again after it: so the function, with
the product's 40 bytes below its frame, uses the 48 bytes below its caller's
stack pointer that the copy did, with its products' 8-byte argument frames.
-/

@[expose] public section
namespace VG.Impl.Bignum.Arm.WindowCall
open VG VG.Arm

/-- The function's name for the product `mulName`, `vg_rsa_mont_mul<suffix>`:
`vg_rsa_window_exp<suffix>`. -/
def name (mulName : String) : String := "vg_rsa_window_exp" ++ (mulName.drop 15).toString

/-- The workspace pointer, kept in `r4` across the product. -/
def opHead : List Instr := [.mov .r4 (.reg .r0)]

/-- The workspace pointer back in `r0` and in the frame's first word. -/
def opTail : List Instr := [.mov .r0 (.reg .r4), .addSp .r12 0, .str .r0 .r12 0]

/-- `[o] := [a] [b] / R mod M` by a call of the product `mulName`, its fifth
argument `b` in the frame's first word (`MontCall.opArgs`). -/
def op (mulName : String) (mul : Prog isa) (o a b : Nat) : Prog isa :=
  .seq (.block opHead) (.seq (.block (MontCall.opArgs o a b)) (.seq (.call mulName mul) (.block opTail)))

/-- The function's code: the exponentiation in its frame, then the return
address loaded back. -/
def body (mulName : String) (mul : Prog isa) : Prog isa :=
  .frame (.push [.r0, .lr]) (.seq (SharedWindow.phase (op mulName mul)) (.block [.ldrSp .lr 4]))
    (.pop .r12 8)

/-- The exponentiation, by a call of `vg_rsa_window_exp<suffix>`. -/
def call (mulName : String) (mul : Prog isa) : Prog isa := .call (name mulName) (body mulName mul)

end VG.Impl.Bignum.Arm.WindowCall
