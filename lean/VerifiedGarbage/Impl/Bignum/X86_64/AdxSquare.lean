module

public import VerifiedGarbage.Impl.Bignum.X86_64.AdxSquareWide
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxRotate8
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxSquareGrouped

/-! ADX squaring and Montgomery reduction. -/

@[expose] public section

namespace VG.Impl.Bignum.X86_64.AdxSquare
open VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Adx

/-- Store a row's final carry and advance the public row index and window,
the flags of the index against `bound` (`w`). -/
def crossTail (bound : Src) : List Instr :=
  [.store (ix .r8 .r14) .rcx, .alu .add .r8 (.imm 8), .alu .add .r10 (.imm 1),
    .alu .cmp .r10 bound]

/-- Row `i` adds `a_i` times `a_0, …, a_{i-1}` at word `i` of the product,
by the multiply-add `row` (`r8 += rdx · [r9]` over `r10 = i` words, its carry
word in `rcx`). Only products strictly below the diagonal are accumulated. -/
def crossRowWith (row : Prog isa) (bound : Src) : Prog isa :=
  .seq (.block [.mov .rdx (.mem (ix .r9 .r10))])
    (.seq row (.block (crossTail bound)))

/-- Clear the product buffer, then accumulate its off-diagonal products, by
the rows `crossRowWith row`. `r8` addresses `2 w + 2` words; `r9` addresses
the input; `w ≥ 2` (in `rbx`, and at `bound`, which no row writes). -/
def crossWith (row : Prog isa) (bound : Src) : Prog isa :=
  .seq Adx.zeroWin (.seq (.block [.mov32 .r10 (.imm 1), .alu .add .r8 (.imm 8)])
    (.loop (crossRowWith row bound) .ne))

/-- The cross products, bounded by `w` in `rbp`. -/
def cross : Prog isa :=
  .seq (.block [.mov .rbp (.reg .rbx)]) (crossWith (AdxSquareWide.generalRow (.reg .r10)) (.reg .rbp))

def diagonalHead : List Instr :=
  [.mov .rdx (.mem (AdxSquareGrouped.half9)), .mov .r11 (.mem (ix .r8 .r14)),
    .mov .r12 (.mem (ix .r8 .r14 8))]

def diagonalTail : List Instr :=
  [.store (ix .r8 .r14) .r11, .store (ix .r8 .r14 8) .r12, .mov .r15 (.reg .rbx),
    .alu .add .r14 (.imm 2), .alu .cmp .r14 (.reg .r10)]

/-- Process one pair of cross-product words and one diagonal product, by
`core`. -/
def diagonalStepWith (core : List Instr) : Prog isa :=
  .seq (.block diagonalHead) (.seq (.block core) (.block diagonalTail))

/-- Double the cross products and add every diagonal square, by the steps
`diagonalStepWith core`. `r10 = 2 w > 0`, `r8` is the product buffer and `r9`
the input; `r14 = 2 i` at step `i`. -/
def diagonalWith (core : List Instr) : Prog isa :=
  .seq (.block [.alu32 .xor .r15 (.reg .r15), .alu32 .xor .r14 (.reg .r14)])
    (.loop (diagonalStepWith core) .ne)

/-- The unreduced square, at `aAcc + 16`, using the adjacent `aAcc` and
`aTmp` storage, with the diagonal `diag`. Each off-diagonal product is
computed only once. -/
def rawSquareWith (diag : Prog isa) (a : Nat) : Prog isa :=
  .seq (.block (Adx.setup a)) (.seq cross
    (.seq (.block (Adx.setup a)) (.seq (.block [.mov .r10 (.reg .rbx), .alu .add .r10 (.reg .r10)]) diag)))

/-- Montgomery cancellation multiplier for the window's low word. -/
def redcHead : List Instr :=
  [.mov .rdx (.mem (at0 .r8)), .mulx .rax .rdx (.mem (hdr sMinv))]

/-- Add the multiplication carry and the previous row's high carry to the
window's top word. The new high carry stays in `r10`, avoiding propagation
through the still-unprocessed upper half of the square. -/
def redcTail : List Instr :=
  [.mov .rax (.mem (ix .r8 .r14)), .alu32 .xor .rsi (.reg .rsi),
    .alu .add .rax (.reg .rcx), .alu .adc .rsi (.imm 0),
    .alu .add .rax (.reg .r10), .alu .adc .rsi (.imm 0),
    .store (ix .r8 .r14) .rax, .mov .r10 (.reg .rsi), .alu .add .r8 (.imm 8)]

/-- One Montgomery cancellation row, by `head` (the multiplier into `rdx`, as
`redcHead`) and the multiply-add `row` over `w` words. `r9` is the modulus,
`r8` the moving window and `r10` the pending high carry. -/
def redcRowWith (head : List Instr) (row : Prog isa) : Prog isa :=
  .seq (.block head) (.seq row (.seq (.block redcTail) (.block Adx.rowEnd)))

def redcRow : Prog isa := redcRowWith redcHead (AdxSquareWide.row (.reg .rbp))

def redcSetup : List Instr :=
  [.mov .r8 (.mem (hdr (sArr Public.aAcc))), .alu .add .r8 (.imm 16),
    .mov .r9 (.mem (hdr (sArr Public.aN))), .mov .rbp (.mem (hdr sW)), .alu32 .xor .r10 (.reg .r10)]

/-- Materialize the last row's high carry in the result's padding words,
`w` at `len`. -/
def redcFinish (len : Src) : List Instr :=
  [.mov .rsi len, .store (ix .r8 .rsi) .r10, .alu32 .xor .rax (.reg .rax), .store (ix .r8 .rsi 8) .rax]

/-- Montgomery reduction of the `2 w` words at `aAcc + 16`, by the rows
`redcRowWith head row`, with `w` in `rbp`. -/
def redcWith (head : List Instr) (row : Prog isa) : Prog isa :=
  .seq (.block redcSetup) (.seq (.loop (redcRowWith head row) .ne) (.block (redcFinish (.reg .rbp))))

def redc : Prog isa := redcWith redcHead (AdxSquareWide.row (.reg .rbp))

def redcTest : List Instr :=
  [.mov .rax (.mem (hdr sW)), .alu .and .rax (.imm 7), .alu .cmp .rax (.imm 0)]

/-- Montgomery square using one copy of each off-diagonal product, with the
diagonal `diag` and the reduction `red`. -/
def montSquareWith (diag red : Prog isa) (o a : Nat) : Prog isa :=
  .seq (rawSquareWith diag a)
    (.seq red (.seq (.block [.mov .r10 (.mem (hdr (sArr Public.aN)))]) (Adx.finish o)))

/-- The squaring for `w` a multiple of 4 but not of 8, which takes the
four-word diagonal and the general reduction. -/
def montSquare4 (o a : Nat) : Prog isa := montSquareWith AdxSquareGrouped.diagonal redc o a

end VG.Impl.Bignum.X86_64.AdxSquare
