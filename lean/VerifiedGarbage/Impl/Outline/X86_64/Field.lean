module

public import VerifiedGarbage.Impl.Outline.X86_64.Indexed

/-!
# The field operations of curves as shared functions, on x86-64

What `indexed` takes for the products of `Impl/Mont/X86_64.lean`, with and
without BMI2 and ADX, and for code with two operands and a result, as the sums
and differences there: where each has its operands' offsets.
-/

@[expose] public section

namespace VG.Impl.Outline.X86_64

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64

/-- `mulR` modulo `M`, by `mulG`: the last operand is read after the registers but one are in use, so the
result's offset waits in the other half of `b`'s (`Arg.swap`) for the stores at the end. -/
def mulPiece (M : Mod) : Piece :=
  let c := mulR M mO mA mB
  { pre := c.take (c.length - M.n), post := c.drop (c.length - M.n), marks := [mA, mB, mO],
    args := [.one .r14 mA, .swap .r15 mB mO], ps := [(mA, .reg .r14), (mB, .low .r15)], out := some (.r15, mO) }

/-- `c mO mA mB`, which leaves three registers alone. -/
def sumPiece (c : Nat → Nat → Nat → List Instr) : Piece :=
  { pre := c mO mA mB, marks := [mA, mB, mO], args := [.one .r14 mA, .one .r15 mB, .one .r13 mO],
    ps := [(mA, .reg .r14), (mB, .reg .r15), (mO, .reg .r13)] }

/-- `c mO mA mB` of `n` words, which leaves only two registers alone until it has read its operands, and one until its
last `n` instructions, the stores: `a`'s offset, which only loads use, in the lower half of `rsi`, and the result's in its
other half. -/
def sumSwapPiece (n : Nat) (c : Nat → Nat → Nat → List Instr) : Piece :=
  let c := c mO mA mB
  { pre := c.take (c.length - n), post := c.drop (c.length - n), marks := [mA, mB, mO],
    args := [.one .rdx mB, .swap .rsi mA mO], ps := [(mB, .reg .rdx), (mA, .low .rsi)], out := some (.rsi, mO) }

/-- `mulRX` but for its stores, the product in registers after it. -/
def mulXPiece (M : Mod) (k : Nat) : Piece :=
  let c := mulRX M k mO mA mB
  { pre := c.take (c.length - M.n), marks := [mA, mB], args := [.two .r15 mB mA],
    ps := [(mB, .low .r15), (mA, .high .r15)] }

/-- `sqrRX` but for its stores. -/
def sqrXPiece (M : Mod) (k : Nat) : Piece :=
  let c := sqrRX M k mO mA
  { pre := c.take (c.length - M.n), marks := [mA], args := [.one .r15 mA], ps := [(mA, .reg .r15)] }

end VG.Impl.Outline.X86_64
