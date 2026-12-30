module

public import VerifiedGarbage.Spec.Blake2
public import VerifiedGarbage.Impl.Sha512.X86

/-!
# BLAKE2b compression function: x86 (32-bit) implementation, with SSE2

`vg_blake2b_compress(state, blocks, n, t, last, scratch)`, cdecl: the
arguments are at `[esp + 4]` (`state`), `[esp + 8]` (`blocks`), `[esp + 12]`
(`n`), `[esp + 16]` and `[esp + 20]` (the low and high halves of `t`),
`[esp + 24]` (`last`) and `[esp + 28]` (`scratch`).

* `g` computes `G` on two columns (or diagonals) at once, a word of each in
  the two halves of `xmm0` or `xmm6` (`a`), `xmm1` (`b`), `xmm2` or `xmm7`
  (`c`) and `xmm3` (`d`), with `xmm4` and `xmm5` as temporaries. That leaves
  no registers for the other two columns' `b` and `d`, which are in
  `scratch` (`esi`); `Step` lists what a round does with them.
* The rest of `scratch`:
  - `[0, 32)`: those two pairs of words;
  - `[128, 192)`: the IV, which the prologue writes;
  - `[256, 288)`: the current block's address, the count of blocks left, the
    128-bit offset counter (four words, least significant first), and the
    final block flag as all-zero or all-one bits (twice, as a 64-bit word);
  - `[292, 300)`: the saved `esi` and `edi`.
* The message permutations of rounds 10 and 11 are those of rounds 0 and 1,
  so the rounds are a loop that runs these two, and then leaves or goes on
  with rounds 2 to 9 (`rounds`).
* The hash value's address is read from its argument slot. Every address is
  `esp`, `esi`, `ecx` (holding `state`) or `edi` (holding the block's
  address) plus a constant, and the only branches are on `edx`, which counts
  the rounds' loop, and on the count of blocks, so only the pointers, `n`,
  `t` and `last` can affect timing.
-/

@[expose] public section

namespace VG.Impl.Blake2.X86.CompressB

open VG.X86
open VG.Impl.Sha512.X86 (at_ sc lo hi)

/-- `++`, grouping to the right. The kernel evaluates the code (for the
constant-time analysis), and `(a ++ b) ++ c` has it copy `a` twice. -/
local infixr:65 " +++ " => HAppend.hAppend

/-! ## The layout of `scratch` -/

/-- Word `k` of the IV. -/
def ivOff (k : Nat) : Nat := 128 + 8 * k
/-- The current block's address. -/
def blOff : Nat := 256
/-- The count of blocks left. -/
def nOff : Nat := 260
/-- The offset counter: its low 64 bits, then its high 64 bits. -/
def tOff : Nat := 264
/-- The final block flag (all-zero or all-one bits), as a 64-bit word. -/
def fOff : Nat := 280

/-! ## `G`, twice -/

abbrev xb (op : XBinOp) (d s : XReg) : Instr := .xop (.bin op d s)

/-- Words `j` and `k` of the block, in `xmm4`. -/
def msg (j k : Nat) : List Instr :=
  [.movqLoad .xmm4 (at_ .edi (8 * j)), .movqLoad .xmm5 (at_ .edi (8 * k)), xb .punpcklqdq .xmm4 .xmm5]

/-- `G` (RFC 7693 §3.1) on both words of `a`, `xmm1`, `c` and `xmm3`, with the
message words `x₀` and `y₀` for the low ones, and `x₁` and `y₁` for the high
ones. The rotations by 32 and 16 are shuffles, and those by 24 and 63 two
shifts. -/
def g (a c : XReg) (x₀ y₀ x₁ y₁ : Nat) : List Instr :=
  msg x₀ x₁ +++ [xb .paddq a .xmm1, xb .paddq a .xmm4] +++
  [xb .pxor .xmm3 a, .xop (.pshufd .xmm3 .xmm3 0xb1)] +++ [xb .paddq c .xmm3] +++
  [xb .pxor .xmm1 c, xb .movdqa .xmm5 .xmm1, .xop (.shift .psrlq .xmm1 24), .xop (.shift .psllq .xmm5 40),
    xb .pxor .xmm1 .xmm5] +++
  msg y₀ y₁ +++ [xb .paddq a .xmm4, xb .paddq a .xmm1] +++
  [xb .pxor .xmm3 a, .xop (.pshuflw .xmm3 .xmm3 0x39), .xop (.pshufhw .xmm3 .xmm3 0x39)] +++ [xb .paddq c .xmm3] +++
  [xb .pxor .xmm1 c, xb .movdqa .xmm5 .xmm1, .xop (.shift .psrlq .xmm1 63), xb .paddq .xmm5 .xmm5,
    xb .pxor .xmm1 .xmm5]

/-! ## The rounds -/

/-- A step of a round, on the registers and the two pairs of words in `scratch`. -/
inductive Step where
  /-- `G` on the pairs `(a, xmm1, c, xmm3)`, the `i`-th and `i + 1`-st of the round -/
  | g (a c : XReg) (i : Nat)
  /-- exchange `r` and pair `i` -/
  | swap (r : XReg) (i : Nat)
  /-- with `p` pair `i`: `r := (p₁, r₀)`, pair `i := (r₁, p₀)` -/
  | upLo (r : XReg) (i : Nat)
  /-- with `p` pair `i`: `r := (r₁, p₀)`, pair `i := (p₁, r₀)` -/
  | upHi (r : XReg) (i : Nat)

/-- The step's code, in a round whose `i`-th message word is `σ i`. -/
def Step.code (σ : Nat → Fin 16) : Step → List Instr
  | .g a c i => Impl.Blake2.X86.CompressB.g a c (σ (2 * i)) (σ (2 * i + 1)) (σ (2 * i + 2)) (σ (2 * i + 3))
  | .swap r i => [.movdquLoad .xmm5 (at_ .esi (16 * i)), .movdquStore (at_ .esi (16 * i)) r, xb .movdqa r .xmm5]
  | .upLo r i => [.movdquLoad .xmm5 (at_ .esi (16 * i)), .xop (.pshufd .xmm5 .xmm5 0x4e), xb .movdqa .xmm4 .xmm5,
      xb .punpcklqdq .xmm4 r, xb .punpckhqdq r .xmm5, .movdquStore (at_ .esi (16 * i)) r, xb .movdqa r .xmm4]
  | .upHi r i => [.movdquLoad .xmm5 (at_ .esi (16 * i)), .xop (.pshufd .xmm5 .xmm5 0x4e), xb .movdqa .xmm4 .xmm5,
      xb .punpcklqdq .xmm4 r, xb .punpckhqdq r .xmm5, .movdquStore (at_ .esi (16 * i)) .xmm4]

/-- A round: `G` on the columns, two at a time, then on the diagonals. -/
def roundSteps : List Step :=
  [.g .xmm0 .xmm2 0, .swap .xmm1 0, .swap .xmm3 1, .g .xmm6 .xmm7 2,
   -- `v[5], v[6]` in `xmm1` and `v[7], v[4]` in pair 0; `v[15], v[12]` in `xmm3` and `v[13], v[14]` in pair 1.
   .upLo .xmm1 0, .upHi .xmm3 1,
   .g .xmm0 .xmm7 4, .swap .xmm1 0, .swap .xmm3 1, .g .xmm6 .xmm2 6,
   .upHi .xmm1 0, .upLo .xmm3 1]

/-- Round `r` (RFC 7693 §3.2). -/
def round (r : Nat) : List Instr := roundSteps.flatMap (Step.code (Spec.Blake2.sigmaAt r))

/-- Rounds `a … a + n - 1`. -/
def roundsFrom (a : Nat) : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (.block (round a)) (roundsFrom (a + 1) n)

/-- The twelve rounds: rounds 0 and 1, rounds 2 to 9, and rounds 0 and 1 again, as 10 and 11. -/
def rounds : Prog isa :=
  .loop (.seq (roundsFrom 0 2) (.seq (.block [.alu .sub .edx (.imm 1)])
    (.ite .e (.block []) (roundsFrom 2 8)))) .ne

/-! ## One block -/

/-- Load the addresses of the block and of the state (from its argument slot),
and store `v[6], v[7]` and `v[14], v[15]` of the work vector (RFC 7693 §3.2)
to `scratch`. -/
def initStore : List Instr :=
  [.mov .edi (sc blOff), .mov .ecx (.mem (at_ .esp 4)),
    .movdquLoad .xmm3 (at_ .esi (ivOff 6)), .movqLoad .xmm5 (at_ .esi fOff), xb .pxor .xmm3 .xmm5,
    .movdquStore (at_ .esi 16) .xmm3, .movdquLoad .xmm1 (at_ .ecx 48), .movdquStore (at_ .esi 0) .xmm1]

/-- Load the rest of the work vector: the state, then the IV, with the offset
counter and the final block flag; and count the passes of `rounds`. -/
def initLoad : List Instr :=
  [.movdquLoad .xmm3 (at_ .esi (ivOff 4)), .movdquLoad .xmm5 (at_ .esi tOff), xb .pxor .xmm3 .xmm5,
    .movdquLoad .xmm2 (at_ .esi (ivOff 0)), .movdquLoad .xmm7 (at_ .esi (ivOff 2)),
    .movdquLoad .xmm0 (at_ .ecx 0), .movdquLoad .xmm6 (at_ .ecx 16), .movdquLoad .xmm1 (at_ .ecx 32),
    .mov .edx (.imm 2)]

/-- XOR `r` and `q` into the 16 bytes of the state at `o`. -/
def finishPair (r q : XReg) (o : Nat) : List Instr :=
  [xb .pxor r q, .movdquLoad .xmm5 (at_ .ecx o), xb .pxor .xmm5 r, .movdquStore (at_ .ecx o) .xmm5]

/-- XOR the two halves of the work vector into the state. -/
def finish : List Instr :=
  finishPair .xmm0 .xmm2 0 +++ finishPair .xmm6 .xmm7 16 +++ finishPair .xmm1 .xmm3 32 +++
  [.movdquLoad .xmm1 (at_ .esi 0), .movdquLoad .xmm3 (at_ .esi 16)] +++ finishPair .xmm1 .xmm3 48

/-- Advance to the next block and its offset counter (a 128-bit addition, the
carry going through the four words), and decrement the count of blocks
(setting ZF when it hits 0). -/
def advance : List Instr :=
  [.mov .eax (sc blOff), .alu .add .eax (.imm 128), .store (at_ .esi blOff) .eax,
    .mov .eax (sc tOff), .alu .add .eax (.imm 128), .store (at_ .esi tOff) .eax,
    .mov .eax (sc (tOff + 4)), .alu .adc .eax (.imm 0), .store (at_ .esi (tOff + 4)) .eax,
    .mov .eax (sc (tOff + 8)), .alu .adc .eax (.imm 0), .store (at_ .esi (tOff + 8)) .eax,
    .mov .eax (sc (tOff + 12)), .alu .adc .eax (.imm 0), .store (at_ .esi (tOff + 12)) .eax,
    .mov .eax (sc nOff), .alu .sub .eax (.imm 1), .store (at_ .esi nOff) .eax]

def body : Prog isa :=
  .seq (.block (initStore +++ initLoad)) (.seq rounds (.block (finish +++ advance)))

/-! ## The whole function -/

/-- The callee-saved registers that the code writes, and where they are saved. -/
def saved : List (Reg × Nat) := [(.esi, 292), (.edi, 296)]

/-- Word `k` of the IV, to `scratch`. -/
def ivWord (k : Nat) (v : BitVec 64) : List Instr :=
  [.mov .eax (.imm (lo v)), .store (at_ .esi (ivOff k)) .eax,
    .mov .eax (.imm (hi v)), .store (at_ .esi (ivOff k + 4)) .eax]

/-- The IV, to `scratch`. -/
def storeIV : List Instr :=
  ivWord 0 Spec.Blake2.b.IV[0] +++ ivWord 1 Spec.Blake2.b.IV[1] +++ ivWord 2 Spec.Blake2.b.IV[2] +++
  ivWord 3 Spec.Blake2.b.IV[3] +++ ivWord 4 Spec.Blake2.b.IV[4] +++ ivWord 5 Spec.Blake2.b.IV[5] +++
  ivWord 6 Spec.Blake2.b.IV[6] +++ ivWord 7 Spec.Blake2.b.IV[7]

/-- Save the callee-saved registers, keep the arguments in `scratch` (the
high 64 bits of the counter start at 0; the flag is `0 - (0 < last)`, all one
bits if `last ≠ 0`), and set ZF if there are no blocks. -/
def prologue : List Instr :=
  ([.mov .eax (.mem (at_ .esp 28))] : List Instr) +++
  saved.map (fun (r, d) => .store (at_ .eax d) r) +++
  ([.mov .esi (.reg .eax),
    .mov .eax (.mem (at_ .esp 8)), .store (at_ .esi blOff) .eax,
    .mov .eax (.mem (at_ .esp 16)), .store (at_ .esi tOff) .eax,
    .mov .eax (.mem (at_ .esp 20)), .store (at_ .esi (tOff + 4)) .eax,
    .mov .eax (.imm 0), .store (at_ .esi (tOff + 8)) .eax, .store (at_ .esi (tOff + 12)) .eax,
    .mov .eax (.mem (at_ .esp 24)), .mov .ecx (.imm 0), .alu .cmp .ecx (.reg .eax),
    .alu .sbb .ecx (.reg .ecx), .store (at_ .esi fOff) .ecx, .store (at_ .esi (fOff + 4)) .ecx,
    .mov .eax (.mem (at_ .esp 12)), .store (at_ .esi nOff) .eax, .alu .test .eax (.reg .eax)] : List Instr)

/-- Restore the callee-saved registers (`esi`, the base, last). -/
def epilogue : List Instr :=
  [.mov .edi (sc 296), .mov .esi (sc 292)]

def compress : Prog isa :=
  .seq (.block prologue) (.seq (.ite .e (.block []) (.seq (.block storeIV) (.loop body .ne))) (.block epilogue))

end VG.Impl.Blake2.X86.CompressB
