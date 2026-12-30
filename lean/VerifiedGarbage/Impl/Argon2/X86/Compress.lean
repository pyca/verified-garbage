module

public import VerifiedGarbage.Spec.Argon2
public import VerifiedGarbage.Impl.Sha512.X86

/-!
# Argon2 compression G on x86 (32-bit), with SSE2

`vg_argon2_compress(x, y, out, scratch)`, cdecl: the arguments are at
`[esp + 4]`, `[esp + 8]`, `[esp + 12]` and `[esp + 16]`.

* The caller's `esi` is kept in `scratch[2048..2052)`. `[0, 1024)` holds R =
  X XOR Y, and `[1024, 2048)` the block P permutes (word `k` at `1024 + 8k`).
* P works on eight pairs of words, `v[2i], v[2i + 1]` at `esi + i · stride`:
  16 bytes apart in a row, 128 in a column. `gb` computes GB on both words of
  its four pairs. The pairs of the columns of Figure 18 are those in memory;
  those of its diagonals straddle them, and `cross` regroups them.
* `pmuludq` runs only inside an MCDT frame (`TCB/X86/Isa.lean`), which holds
  all the applications of P, and takes 12 bytes of stack.
-/

@[expose] public section

namespace VG.Impl.Argon2.X86

open VG.X86
open VG.Impl.Sha512.X86 (at_)

/-- `++`, grouping to the right (see `Impl/Blake2/X86/CompressB.lean`). -/
local infixr:65 " +++ " => HAppend.hAppend

/-- Where the caller's `esi` is kept. -/
def savedOff : Nat := 2048

abbrev xb (op : XBinOp) (d s : XReg) : Instr := .xop (.bin op d s)

/-- `a := addMul(a, b)` on both words: `a + b + 2 · lo(a) · lo(b)`. -/
def addMul (a b : XReg) : List Instr :=
  [xb .movdqa .xmm4 a, .pmuludq .xmm4 b, xb .paddq a b, xb .paddq .xmm4 .xmm4, xb .paddq a .xmm4]

/-- GB (RFC 9106 §3.6) on both words of `a`, `xmm1`, `c` and `xmm3`. The
rotations by 32 and 16 are shuffles, and those by 24 and 63 two shifts. -/
def gb (a c : XReg) : List Instr :=
  addMul a .xmm1 +++ [xb .pxor .xmm3 a, .xop (.pshufd .xmm3 .xmm3 0xb1)] +++
  addMul c .xmm3 +++ [xb .pxor .xmm1 c, xb .movdqa .xmm5 .xmm1, .xop (.shift .psrlq .xmm1 24),
    .xop (.shift .psllq .xmm5 40), xb .pxor .xmm1 .xmm5] +++
  addMul a .xmm1 +++ [xb .pxor .xmm3 a, .xop (.pshuflw .xmm3 .xmm3 0x39), .xop (.pshufhw .xmm3 .xmm3 0x39)] +++
  addMul c .xmm3 +++ [xb .pxor .xmm1 c, xb .movdqa .xmm5 .xmm1, .xop (.shift .psrlq .xmm1 63),
    xb .paddq .xmm5 .xmm5, xb .pxor .xmm1 .xmm5]

/-- A step of P, on the registers and the pairs in memory. -/
inductive Step where
  /-- `r :=` pair `i` -/
  | ld (r : XReg) (i : Nat)
  /-- pair `i := r` -/
  | st (i : Nat) (r : XReg)
  /-- `r := q` -/
  | mv (r q : XReg)
  | gb (a c : XReg)
  /-- `(p, q) := ((p₁, q₀), (q₁, p₀))` -/
  | cross (p q : XReg)

/-- The step's code, for pairs `stride` bytes apart. -/
def Step.code (stride : Nat) : Step → List Instr
  | .ld r i => [.movdquLoad r (at_ .esi (i * stride))]
  | .st i r => [.movdquStore (at_ .esi (i * stride)) r]
  | .mv r q => [xb .movdqa r q]
  | .gb a c => Impl.Argon2.X86.gb a c
  | .cross p q => [.xop (.pshufd p p 0x4e), xb .movdqa .xmm5 p, xb .punpcklqdq .xmm5 q, xb .punpckhqdq q p,
      xb .movdqa p .xmm5]

/-- P (Figure 18): GB on the columns, two at a time, then on the diagonals. -/
def permuteSteps : List Step :=
  [.ld .xmm0 0, .ld .xmm1 2, .ld .xmm2 4, .ld .xmm3 6, .gb .xmm0 .xmm2, .st 2 .xmm1, .st 6 .xmm3,
   .ld .xmm6 1, .ld .xmm1 3, .ld .xmm7 5, .ld .xmm3 7, .gb .xmm6 .xmm7,
   -- `v[5], v[6]` in `xmm1`, `v[7], v[4]` in pair 2; `v[15], v[12]` in `xmm3`, `v[13], v[14]` in pair 6.
   .st 1 .xmm6, .ld .xmm6 2, .cross .xmm6 .xmm1, .st 2 .xmm1, .mv .xmm1 .xmm6,
   .ld .xmm6 6, .cross .xmm6 .xmm3, .st 6 .xmm6,
   .gb .xmm0 .xmm7, .st 0 .xmm0, .st 5 .xmm7, .mv .xmm0 .xmm1, .mv .xmm7 .xmm3,
   .ld .xmm6 1, .ld .xmm1 2, .ld .xmm3 6, .gb .xmm6 .xmm2, .st 1 .xmm6, .st 4 .xmm2,
   .cross .xmm1 .xmm0, .st 2 .xmm1, .st 3 .xmm0, .cross .xmm7 .xmm3, .st 6 .xmm7, .st 7 .xmm3]

/-- P on the pairs at `esi`, `stride` bytes apart. -/
def permute (stride : Nat) : List Instr := permuteSteps.flatMap (Step.code stride)

/-- Eight applications of P, each `next` bytes after the last. -/
def permutationLoop (stride next : Nat) : Prog isa :=
  .seq (.block [.mov .eax (.imm 8)])
    (.loop (.block (permute stride +++
      [.alu .add .esi (.imm (BitVec.ofNat 32 next)), .alu .sub .eax (.imm 1)])) .ne)

/-- P on the rows, then on the columns, of the block at `esi`, which ends up
128 bytes further on. -/
def rounds : Prog isa :=
  .seq (permutationLoop 16 128) (.seq (.block [.alu .sub .esi (.imm 1024)]) (permutationLoop 128 16))

/-- Save `esi`, point it to scratch, and load `x` and `y` into `ecx` and `edx`. -/
def prologue : List Instr :=
  [.mov .eax (.mem (at_ .esp 16)), .store (at_ .eax savedOff) .esi, .mov .esi (.reg .eax),
    .mov .ecx (.mem (at_ .esp 4)), .mov .edx (.mem (at_ .esp 8)), .mov .eax (.imm 64)]

/-- Sixteen bytes of X XOR Y, to both halves of scratch. -/
def initStep : List Instr :=
  [.movdquLoad .xmm0 (at_ .ecx 0), .movdquLoad .xmm1 (at_ .edx 0), xb .pxor .xmm0 .xmm1,
    .movdquStore (at_ .esi 0) .xmm0, .movdquStore (at_ .esi 1024) .xmm0,
    .alu .add .ecx (.imm 16), .alu .add .edx (.imm 16), .alu .add .esi (.imm 16), .alu .sub .eax (.imm 1)]

/-- Sixteen bytes of the output: the permuted block XOR R, to `out` (`ecx`). -/
def finishStep : List Instr :=
  [.movdquLoad .xmm0 (at_ .esi 1024), .movdquLoad .xmm1 (at_ .esi 0), xb .pxor .xmm0 .xmm1,
    .movdquStore (at_ .ecx 0) .xmm0, .alu .add .ecx (.imm 16), .alu .add .esi (.imm 16),
    .alu .sub .eax (.imm 1)]

def compress : Prog isa :=
  .seq (.block prologue)
  (.seq (.loop (.block initStep) .ne)
  (.seq (.frame (.mcdtEnter .eax) rounds .mcdtLeave)
  (.seq (.block [.alu .sub .esi (.imm 1152), .mov .ecx (.mem (at_ .esp 12)), .mov .eax (.imm 64)])
  (.seq (.loop (.block finishStep) .ne)
    (.block [.mov .esi (.mem (at_ .esi 1024))])))))

end VG.Impl.Argon2.X86
