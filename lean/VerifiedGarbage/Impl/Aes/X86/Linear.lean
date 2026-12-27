module

public import VerifiedGarbage.Impl.Aes.X86.Sbox

/-!
# Bytes and bit slices on x86 (32-bit), in general registers

Immediate forms of instructions, and the transpose of the four 8×8 bit
matrices that the words in slots `0 … 7` hold, a byte of each (`ortho`, its
own inverse: bit `j` of byte `p` of slot `k` becomes bit `k` of byte `p` of
slot `j`).

Number the bits of a word, and the words, in binary. The transpose exchanges
three bits of the number of the bit with the three of the number of the
word, one after the other: each time, four pairs of words exchange the half
of their bits that have the one bit set in the one word and clear in the
other (`exchange`), a pair at a time in `eax` and `ebx` through `ecx`
(`orthoX`): the two low bits for each group of four words (`orthoGroup`),
then the third.
-/

@[expose] public section

namespace VG.Impl.Aes.X86

open VG.X86

def rorI (d : Reg) (n : Nat) : Instr := .shift .ror d n
def shrI (d : Reg) (n : Nat) : Instr := .shift .shr d n
def andI (d : Reg) (v : BitVec 32) : Instr := .alu .and d (.imm v)

/-- The bits of `lo` that are `n` above a position of `m` exchanged with the
bits of `hi` at those positions, through `t`. What is rotated left by `n` is
masked, so that it does not wrap around. -/
def exchange (lo hi t : Reg) (n : Nat) (m : BitVec 32) : List Instr :=
  [movR t lo, shrI t n, xorR t hi, andI t m, xorR hi t, rorI t (32 - n), xorR lo t]

/-- The masks of the positions whose number has a bit clear, by its place. -/
def mask1 : BitVec 32 := 0x55555555
def mask2 : BitVec 32 := 0x33333333
def mask4 : BitVec 32 := 0x0F0F0F0F

/-- Words `k` and `k'`: the bit `n` (1, 2 or 4) of the numbers, through
`eax`, `ebx` and `ecx`. -/
def orthoX (k k' n : Nat) (m : BitVec 32) : List Instr :=
  [movS .eax k, movS .ebx k'] ++ exchange .eax .ebx .ecx n m ++ [st k .eax, st k' .ebx]

/-- Words `4 g … 4 g + 3`: the two low bits of the numbers. -/
def orthoGroup (g : Nat) : List Instr :=
  orthoX (4 * g) (4 * g + 1) 1 mask1 ++ orthoX (4 * g + 2) (4 * g + 3) 1 mask1 ++
  orthoX (4 * g) (4 * g + 2) 2 mask2 ++ orthoX (4 * g + 1) (4 * g + 3) 2 mask2

/-- Words `k` and `k + 4`: the third bit. -/
def orthoPair (k : Nat) : List Instr := orthoX k (k + 4) 4 mask4

/-- The transpose. -/
def ortho : List Instr := orthoGroup 0 ++ orthoGroup 1 ++ (List.range 4).flatMap orthoPair

end VG.Impl.Aes.X86
