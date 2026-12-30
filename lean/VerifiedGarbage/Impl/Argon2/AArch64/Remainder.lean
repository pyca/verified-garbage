module

public import VerifiedGarbage.TCB.AArch64.Isa

/-! # The remainder for ARM64 Argon2 reference lanes

The numerator in x0 fits in 32 bits and the positive divisor in x1 is below
2³². The remainder is returned in x4; x0 and x9 are clobbered. The code
branches only on whether the divisor, which is the public lane count, is a
power of two, and has no variable-latency instructions, so a secret numerator
does not affect the trace.

For a power of two the remainder is a mask. Otherwise each of 32 unrolled
steps shifts the next numerator bit into the partial remainder with EXTR and
subtracts the divisor when SUBS reports no borrow, with CSEL. Three
instructions of each step depend on the previous one, a chain that every
block would wait for before its reference block's address is known.
-/

@[expose] public section

namespace VG.Impl.Argon2.AArch64.Remainder
open VG.AArch64

/-- Zero the remainder and move the numerator's bit 31 to bit 63. -/
def setup : List Instr := [.movz .x .x4 0 0, .lsl .x .x0 .x0 32]

/-- Shift the next numerator bit into the remainder and reduce it once. -/
def step : List Instr :=
  [.extr .x .x4 .x4 .x0 63, .lsl .x .x0 .x0 1, .subs .x .x9 .x4 .x1,
    .cselc .x .x4 .x9 .x4 .hs]

def steps (n : Nat) : List Instr := (List.replicate n step).flatten

def division : Prog isa := .block (setup ++ steps 32)

/-- `x4 = x1 - 1`, and `x9 = 0` exactly when `x1` is a power of two. -/
def test : List Instr := [.subImm .x .x4 .x1 1, .logic .and .x .x9 .x1 .x4]

def mask : List Instr := [.logic .and .x .x4 .x0 .x4]

def code : Prog isa := .seq (.block test) (.ite (.zero .x .x9) (.block mask) division)

end VG.Impl.Argon2.AArch64.Remainder
