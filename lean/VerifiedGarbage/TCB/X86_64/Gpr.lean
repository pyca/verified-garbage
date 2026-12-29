module

public import VerifiedGarbage.TCB.X86_64.State

/-!
# x86-64 general-purpose instructions

**Trusted.** The semantics of the general-purpose (integer) instructions of
the x86-64 model in `TCB/X86_64/Isa.lean`: source operands, the ALU
operations and their flags, shifts (by an immediate, by CL, and BMI2's
`shlx` and `shrx`), rotates (by an immediate, by CL, and BMI2's `rorx`), BMI1's
`andn`, byte swaps, `inc`, `dec`, `neg`, `mul`, `imul` (two- and three-operand),
`shld`, `bt`, `bts`, `btr`, `popcnt`, the bit scans `bsf`, `bsr` and `tzcnt`, BMI2's `bzhi` and BMI1's `bextr`,
arithmetic on a quadword of memory, `add` of a word of memory, comparisons of registers and memory of every size, BMI2's `mulx` and ADX's `adcx` and `adox`.
(`cmovcc`, which reads the flags through a branch condition, is in
`Isa.lean`, with the conditions.)
-/

@[expose] public section

namespace VG.X86_64

inductive Src
  | reg (r : Reg)
  /-- A 32-bit immediate, sign-extended to 64 bits. -/
  | imm (v : BitVec 32)
  | mem (m : MemOp)
  deriving DecidableEq, Repr

inductive AluOp | add | adc | sub | sbb | and | or | xor | cmp | test
  deriving DecidableEq, Repr

/-- Shifts and rotates by an immediate count. -/
inductive ShiftOp | ror | shr | shl | rol | sar
  deriving DecidableEq, Repr

/-- Shifts by a count in a register: `shl`, `shr` and `sar` by CL. -/
inductive VarShiftOp | shl | shr | sar
  deriving DecidableEq, Repr

/-- BMI2's shifts by a count in a register that do not affect the flags.
`sarx` is left out: Intel's list of instructions with data operand
independent timing (see `TCB/X86_64/Isa.lean`) lists `SHLX` and `SHRX` but
not `SARX`. -/
inductive ShiftxOp | shlx | shrx
  deriving DecidableEq, Repr

/-- The shift of `VarShiftOp` a `ShiftxOp` performs. -/
def ShiftxOp.var : ShiftxOp → VarShiftOp
  | .shlx => .shl
  | .shrx => .shr

/-- The searches of a register for its lowest (`bsf`, BMI1's `tzcnt`) or
highest (`bsr`) set bit. -/
inductive BitScan | bsf | bsr | tzcnt
  deriving DecidableEq, Repr

/-- The operations of a register on a quadword of memory (`aluStore`). -/
inductive StoreOp | add | sub | or
  deriving DecidableEq, Repr

/-- Read a source operand. Immediates are sign-extended from 32 bits. -/
def readSrc (s : State) : Src → Option (BitVec 64)
  | .reg r => some (s.gpr r)
  | .imm v => some (v.signExtend 64)
  | .mem m => s.load64 (s.ea m)

/-- Read a 32-bit source operand: the low 32 bits of a register, the
immediate itself, or 4 bytes of memory. -/
def readSrc32 (s : State) : Src → Option (BitVec 32)
  | .reg r => some ((s.gpr r).setWidth 32)
  | .imm v => some v
  | .mem m => s.load32 (s.ea m)

def srcAddrs (s : State) : Src → List Addr
  | .mem m => [s.ea m]
  | _ => []

/-- Flags after the result `r` of an arithmetic or logic operation with carry
`c` and signed overflow `o`: ZF and SF are computed from `r`. -/
def arithFlags {w : Nat} (s : State) (r : BitVec w) (c o : Bool) : State :=
  s.setFlags (some c) (some o) (some (r == 0)) (some r.msb)

/-- Signed overflow of `a + b (+ carry) = r`. -/
def addOverflow {w : Nat} (a b r : BitVec w) : Bool := a.msb == b.msb && r.msb != a.msb
/-- Signed overflow of `a - b (- borrow) = r`. -/
def subOverflow {w : Nat} (a b r : BitVec w) : Bool := a.msb != b.msb && r.msb != a.msb

/-- SDM Vol. 2: ADD, ADC, SUB, SBB, CMP set CF/OF/ZF/SF by the result; AND,
OR, XOR, TEST clear CF and OF and set ZF/SF by the result. -/
def execAlu (op : AluOp) (dst : Reg) (src : Src) (s : State) : Option State :=
  (readSrc s src).bind fun b =>
  let a := s.gpr dst
  match op with
  | .add => let r := a + b
    some ((arithFlags s r (2 ^ 64 ≤ a.toNat + b.toNat) (addOverflow a b r)).setReg dst r)
  | .adc => s.cf.map fun c =>
    let r := a + b + (BitVec.ofBool c).setWidth 64
    (arithFlags s r (2 ^ 64 ≤ a.toNat + b.toNat + c.toNat) (addOverflow a b r)).setReg dst r
  | .sub => let r := a - b
    some ((arithFlags s r (a.toNat < b.toNat) (subOverflow a b r)).setReg dst r)
  | .sbb => s.cf.map fun c =>
    let r := a - b - (BitVec.ofBool c).setWidth 64
    (arithFlags s r (a.toNat < b.toNat + c.toNat) (subOverflow a b r)).setReg dst r
  | .cmp => let r := a - b
    some (arithFlags s r (a.toNat < b.toNat) (subOverflow a b r))
  | .and => let r := a &&& b; some ((arithFlags s r false false).setReg dst r)
  | .or => let r := a ||| b; some ((arithFlags s r false false).setReg dst r)
  | .xor => let r := a ^^^ b; some ((arithFlags s r false false).setReg dst r)
  | .test => let r := a &&& b; some (arithFlags s r false false)

/-- SDM Vol. 2, "INC—Increment by 1", the form `INC r/m64` (`REX.W + FF /0`)
with a register operand: `DEST := DEST + 1;`. "The CF flag is not affected.
The OF, SF, ZF, AF, and PF flags are set according to the result." OF is that
of the addition of 1. CF is kept even if it is undefined. (AF and PF are not
modelled.) -/
def execInc (dst : Reg) (s : State) : State :=
  let a := s.gpr dst
  let r := a + 1
  (s.setFlags s.cf (some (addOverflow a 1 r)) (some (r == 0)) (some r.msb)).setReg dst r

/-- SDM Vol. 2, "DEC—Decrement by 1", the form `DEC r/m64` (`REX.W + FF /1`)
with a register operand: `DEST := DEST – 1;`. "The CF flag is not affected.
The OF, SF, ZF, AF, and PF flags are set according to the result." OF is that
of the subtraction of 1. CF is kept even if it is undefined. (AF and PF are
not modelled.) -/
def execDec (dst : Reg) (s : State) : State :=
  let a := s.gpr dst
  let r := a - 1
  (s.setFlags s.cf (some (subOverflow a 1 r)) (some (r == 0)) (some r.msb)).setReg dst r

/-- The 32-bit form of `execInc`, `INC r/m32` (`FF /0`), its result
zero-extended (SDM Vol. 1 §3.4.1.1). -/
def execInc32 (dst : Reg) (s : State) : State :=
  let a := (s.gpr dst).setWidth 32
  let r := a + 1
  (s.setFlags s.cf (some (addOverflow a 1 r)) (some (r == 0)) (some r.msb)).setReg32 dst r

/-- The 32-bit form of `execDec`, `DEC r/m32` (`FF /1`), its result
zero-extended (SDM Vol. 1 §3.4.1.1). -/
def execDec32 (dst : Reg) (s : State) : State :=
  let a := (s.gpr dst).setWidth 32
  let r := a - 1
  (s.setFlags s.cf (some (subOverflow a 1 r)) (some (r == 0)) (some r.msb)).setReg32 dst r

/-- SDM Vol. 2, "NEG—Two's Complement Negation", the form `NEG r/m64` (`REX.W
+ F7 /3`) with a register operand: `IF DEST = 0 THEN CF := 0; ELSE CF := 1; FI;
DEST := [– (DEST)]`. "The CF flag set to 0 if the source operand is 0;
otherwise it is set to 1. The OF, SF, ZF, AF, and PF flags are set according
to the result." OF is that of the subtraction from 0. (AF and PF are not
modelled.) -/
def execNeg (dst : Reg) (s : State) : State :=
  let a := s.gpr dst
  let r := 0 - a
  (arithFlags s r (a != 0) (subOverflow 0 a r)).setReg dst r

/-- SDM Vol. 2, "NEG—Two's Complement Negation", `NEG r/m32` (`F7 /3`) with a
register operand: as `execNeg` on the low 32 bits, `IF DEST = 0 THEN CF := 0;
ELSE CF := 1; FI; DEST := [– (DEST)]`, the OF, SF, ZF, AF, and PF flags "set
according to the result", and the 32-bit result zero-extended to 64 bits (SDM
Vol. 1 §3.4.1.1). -/
def execNeg32 (dst : Reg) (s : State) : State :=
  let a := (s.gpr dst).setWidth 32
  let r := 0 - a
  (arithFlags s r (a != 0) (subOverflow 0 a r)).setReg32 dst r

/-- SDM Vol. 2, "CMP—Compare Two Operands": `temp := SRC1 − SignExtend(SRC2);
ModifyStatusFlags; (* Modify status flags in the same manner as the SUB
instruction *)`, for operands of `w` bits: the flags of `a - b`, as
`execAlu`'s and `execAlu32`'s `.cmp`. -/
def cmpFlags {w : Nat} (s : State) (a b : BitVec w) : State :=
  let r := a - b
  arithFlags s r (a.toNat < b.toNat) (subOverflow a b r)

/-- `execAlu` with the source operand's value `b` given: the operation on
`dst` and `b`, as `execAlu` computes it once it has read its source
(`aluTbl`, whose source is a word of a table of constants). -/
def execAluW (op : AluOp) (dst : Reg) (b : BitVec 64) (s : State) : Option State :=
  let a := s.gpr dst
  match op with
  | .add => let r := a + b
    some ((arithFlags s r (2 ^ 64 ≤ a.toNat + b.toNat) (addOverflow a b r)).setReg dst r)
  | .adc => s.cf.map fun c =>
    let r := a + b + (BitVec.ofBool c).setWidth 64
    (arithFlags s r (2 ^ 64 ≤ a.toNat + b.toNat + c.toNat) (addOverflow a b r)).setReg dst r
  | .sub => let r := a - b
    some ((arithFlags s r (a.toNat < b.toNat) (subOverflow a b r)).setReg dst r)
  | .sbb => s.cf.map fun c =>
    let r := a - b - (BitVec.ofBool c).setWidth 64
    (arithFlags s r (a.toNat < b.toNat + c.toNat) (subOverflow a b r)).setReg dst r
  | .cmp => let r := a - b
    some (arithFlags s r (a.toNat < b.toNat) (subOverflow a b r))
  | .and => let r := a &&& b; some ((arithFlags s r false false).setReg dst r)
  | .or => let r := a ||| b; some ((arithFlags s r false false).setReg dst r)
  | .xor => let r := a ^^^ b; some ((arithFlags s r false false).setReg dst r)
  | .test => let r := a &&& b; some (arithFlags s r false false)

/-- The 32-bit forms of `execAlu`: the same operations on the low 32 bits,
with the flags computed from the 32-bit result. CMP and TEST write no
register; every other operation zero-extends its result (SDM Vol. 1 §3.4.1.1). -/
def execAlu32 (op : AluOp) (dst : Reg) (src : Src) (s : State) : Option State :=
  (readSrc32 s src).bind fun b =>
  let a := (s.gpr dst).setWidth 32
  match op with
  | .add => let r := a + b
    some ((arithFlags s r (2 ^ 32 ≤ a.toNat + b.toNat) (addOverflow a b r)).setReg32 dst r)
  | .adc => s.cf.map fun c =>
    let r := a + b + (BitVec.ofBool c).setWidth 32
    (arithFlags s r (2 ^ 32 ≤ a.toNat + b.toNat + c.toNat) (addOverflow a b r)).setReg32 dst r
  | .sub => let r := a - b
    some ((arithFlags s r (a.toNat < b.toNat) (subOverflow a b r)).setReg32 dst r)
  | .sbb => s.cf.map fun c =>
    let r := a - b - (BitVec.ofBool c).setWidth 32
    (arithFlags s r (a.toNat < b.toNat + c.toNat) (subOverflow a b r)).setReg32 dst r
  | .cmp => let r := a - b
    some (arithFlags s r (a.toNat < b.toNat) (subOverflow a b r))
  | .and => let r := a &&& b; some ((arithFlags s r false false).setReg32 dst r)
  | .or => let r := a ||| b; some ((arithFlags s r false false).setReg32 dst r)
  | .xor => let r := a ^^^ b; some ((arithFlags s r false false).setReg32 dst r)
  | .test => let r := a &&& b; some (arithFlags s r false false)

/-- SDM Vol. 2, "RCL/RCR/ROL/ROR" and "SAL/SAR/SHL/SHR", for a 32-bit
operand and a count `n` with `1 ≤ n ≤ 31` (so the masked count `n AND 1FH`
is `n`; other counts fault):

* ROR: the operand is rotated right by `n`; CF := MSB of the result; OF :=
  MSB XOR MSB−1 of the result if `n = 1`, otherwise undefined; SF and ZF are
  unaffected.
* SHR: the operand is shifted right (logically) by `n`; CF := the last bit
  shifted out (bit `n − 1` of the operand); OF := MSB of the original operand
  if `n = 1`, otherwise undefined; SF and ZF are set according to the result.
* SHL: the operand is shifted left by `n` (`DEST := DEST ∗ 2`, `n` times,
  each time after `CF := MSB(DEST)`); CF := the last bit shifted out (bit
  `32 − n` of the operand); OF := `MSB(DEST) XOR CF` (the MSB of the result
  XOR CF) if `n = 1`, otherwise undefined; SF and ZF are set according to
  the result.
* ROL: the operand is rotated left by `n`; CF := LSB of the result; OF :=
  MSB of the result XOR CF if `n = 1`, otherwise undefined; SF and ZF are
  unaffected.
* SAR: the operand is shifted right (arithmetically) by `n`; CF := the last
  bit shifted out (bit `n − 1` of the operand); OF := 0 if `n = 1`, otherwise
  undefined; SF and ZF are set according to the result.

(AF and PF are not modelled.) -/
def execShift32 (op : ShiftOp) (dst : Reg) (n : Nat) (s : State) : Option State :=
  if 1 ≤ n ∧ n ≤ 31 then
    let a := (s.gpr dst).setWidth 32
    match op with
    | .ror => let r := a.rotateRight n
      some ((s.setFlags (some r.msb) (if n = 1 then some (r.msb ^^ r.getMsbD 1) else none)
        s.zf s.sf).setReg32 dst r)
    | .shr => let r := a >>> n
      some ((s.setFlags (some (a.getLsbD (n - 1))) (if n = 1 then some a.msb else none)
        (some (r == 0)) (some r.msb)).setReg32 dst r)
    | .shl => let r := a <<< n
      let c := a.getLsbD (32 - n)
      some ((s.setFlags (some c) (if n = 1 then some (r.msb ^^ c) else none)
        (some (r == 0)) (some r.msb)).setReg32 dst r)
    | .rol => let r := a.rotateLeft n
      let c := r.getLsbD 0
      some ((s.setFlags (some c) (if n = 1 then some (r.msb ^^ c) else none) s.zf s.sf).setReg32 dst r)
    | .sar => let r := a.sshiftRight n
      some ((s.setFlags (some (a.getLsbD (n - 1))) (if n = 1 then some false else none)
        (some (r == 0)) (some r.msb)).setReg32 dst r)
  else none

/-- SDM Vol. 2, "RORX—Rotate Right Logical Without Affecting Flags", for a
32-bit operand: `y := imm8 AND 1FH; DEST := (SRC >> y) | (SRC << (32 - y))`,
zero-extended (SDM Vol. 1 §3.4.1.1); "This instruction does not update any
flags." Only counts `1 ≤ n ≤ 31` are modelled (so the masked count is `n`);
other counts fault. -/
def execRorx32 (dst src : Reg) (n : Nat) (s : State) : Option State :=
  if 1 ≤ n ∧ n ≤ 31 then some (s.setReg32 dst (((s.gpr src).setWidth 32).rotateRight n))
  else none

/-- SDM Vol. 2, "ANDN—Logical AND NOT", for 32-bit operands: `DEST := (NOT
SRC1) bitwiseAND SRC2`, zero-extended (SDM Vol. 1 §3.4.1.1); "SF and ZF
flags are updated based on result. OF and CF flags are cleared. AF and PF
flags are undefined." (AF and PF are not modelled.) -/
def execAndn32 (dst src1 src2 : Reg) (s : State) : State :=
  let r := ~~~((s.gpr src1).setWidth 32) &&& (s.gpr src2).setWidth 32
  (arithFlags s r false false).setReg32 dst r

/-- SDM Vol. 2, "RORX—Rotate Right Logical Without Affecting Flags", for a
64-bit operand: `y := imm8 AND 3FH; DEST := (SRC >> y) | (SRC << (64 - y))`;
"This instruction does not update any flags." Only counts `1 ≤ n ≤ 63` are
modelled (so the masked count is `n`); other counts fault. -/
def execRorx (dst src : Reg) (n : Nat) (s : State) : Option State :=
  if 1 ≤ n ∧ n ≤ 63 then some (s.setReg dst ((s.gpr src).rotateRight n)) else none

/-- SDM Vol. 2, "ANDN—Logical AND NOT", for 64-bit operands: `DEST := (NOT
SRC1) bitwiseAND SRC2`; "SF and ZF flags are updated based on result. OF and
CF flags are cleared. AF and PF flags are undefined." (AF and PF are not
modelled.) -/
def execAndn (dst src1 src2 : Reg) (s : State) : State :=
  let r := ~~~(s.gpr src1) &&& s.gpr src2
  (arithFlags s r false false).setReg dst r

/-- SDM Vol. 2, "POPCNT—Return the Count of Number of Bits Set to 1", for a
64-bit operand: `Count = 0; For (i=0; i < OperandSize; i++) { IF (SRC[ i] =
1) THEN Count++; FI; } DEST := Count`; "OF, SF, ZF, AF, CF, PF are all
cleared. ZF is set if SRC = 0, otherwise ZF is cleared." (AF and PF are not
modelled; the count is 0 only if the source is, and less than 2^63.) -/
def execPopcnt (dst src : Reg) (s : State) : State :=
  let r := BitVec.ofNat 64 ((List.range 64).countP fun i => (s.gpr src).getLsbD i)
  (arithFlags s r false false).setReg dst r

/-- The 32-bit form of `execPopcnt`, `POPCNT r32, r/m32` (`F3 0F B8 /r`) with a
register source: the count of the low 32 bits, zero-extended to 64 bits. -/
def execPopcnt32 (dst src : Reg) (s : State) : State :=
  let r := BitVec.ofNat 32 ((List.range 32).countP fun i => (s.gpr src).getLsbD i)
  (arithFlags s r false false).setReg32 dst r

/-- For 64-bit operands, with `src` the source:

* SDM Vol. 2, "BSF—Bit Scan Forward": "Searches the source operand (second
  operand) for the least significant set bit (1 bit)", whose index is stored
  in the destination. "BSR—Bit Scan Reverse": the same for the most
  significant set bit; "The bit index is an unsigned offset from bit 0 of the
  source operand." "The ZF flag is set to 1 if the source operand is 0;
  otherwise, the ZF flag is cleared." A source of 0 faults here, though the
  manual says that it leaves the destination unmodified. CF, OF and SF are
  undefined here: the manual says that they are cleared, but "On some older
  processors, the CF, OF, SF, AF, and PF flags are unmodified."
* SDM Vol. 2, "TZCNT—Count the Number of Trailing Zero Bits": the number of
  zero bits below the lowest set bit, or the operand size if the source is 0.
  "ZF is set to 1 in case of zero output (least significant bit of the source
  is set), and to 0 otherwise, CF is set to 1 if the input was zero and
  cleared otherwise. OF, SF, PF, and AF flags are undefined."

(AF and PF are not modelled.) -/
def execBitScan (op : BitScan) (dst src : Reg) (s : State) : Option State :=
  let a := s.gpr src
  match op with
  | .bsf => if a = 0 then none else some ((s.setFlags none none (some false) none).setReg dst a.ctz)
  | .bsr => if a = 0 then none else some ((s.setFlags none none (some false) none).setReg dst (63 - a.clz))
  | .tzcnt => some ((s.setFlags (some (a == 0)) none (some (a.getLsbD 0)) none).setReg dst a.ctz)

/-- SDM Vol. 2, "BSWAP": `DEST[7:0] := TEMP[31:24]; DEST[15:8] := TEMP[23:16];
DEST[23:16] := TEMP[15:8]; DEST[31:24] := TEMP[7:0]` for a 32-bit operand
(zero-extended, SDM Vol. 1 §3.4.1.1). No flags are affected. -/
def bswap32 (a : BitVec 32) : BitVec 32 :=
  a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8

/-- The 64-bit form of `execShift32` (the same SDM pseudocode), for a count
`n` with `1 ≤ n ≤ 63` (so the masked count `n AND 3FH` is `n`; other counts
fault):

* ROR: the operand is rotated right by `n`; CF := MSB of the result; OF :=
  MSB XOR MSB−1 of the result if `n = 1`, otherwise undefined; SF and ZF are
  unaffected.
* SHR: the operand is shifted right (logically) by `n`; CF := the last bit
  shifted out (bit `n − 1` of the operand); OF := MSB of the original operand
  if `n = 1`, otherwise undefined; SF and ZF are set according to the result.
* SHL: the operand is shifted left by `n` (`DEST := DEST ∗ 2`, `n` times,
  each time after `CF := MSB(DEST)`); CF := the last bit shifted out (bit
  `64 − n` of the operand); OF := `MSB(DEST) XOR CF` (the MSB of the result
  XOR CF) if `n = 1`, otherwise undefined; SF and ZF are set according to
  the result.
* ROL and SAR: as in `execShift32`.

(AF and PF are not modelled.) -/
def execShift (op : ShiftOp) (dst : Reg) (n : Nat) (s : State) : Option State :=
  if 1 ≤ n ∧ n ≤ 63 then
    let a := s.gpr dst
    match op with
    | .ror => let r := a.rotateRight n
      some ((s.setFlags (some r.msb) (if n = 1 then some (r.msb ^^ r.getMsbD 1) else none)
        s.zf s.sf).setReg dst r)
    | .shr => let r := a >>> n
      some ((s.setFlags (some (a.getLsbD (n - 1))) (if n = 1 then some a.msb else none)
        (some (r == 0)) (some r.msb)).setReg dst r)
    | .shl => let r := a <<< n
      let c := a.getLsbD (64 - n)
      some ((s.setFlags (some c) (if n = 1 then some (r.msb ^^ c) else none)
        (some (r == 0)) (some r.msb)).setReg dst r)
    | .rol => let r := a.rotateLeft n
      let c := r.getLsbD 0
      some ((s.setFlags (some c) (if n = 1 then some (r.msb ^^ c) else none) s.zf s.sf).setReg dst r)
    | .sar => let r := a.sshiftRight n
      some ((s.setFlags (some (a.getLsbD (n - 1))) (if n = 1 then some false else none)
        (some (r == 0)) (some r.msb)).setReg dst r)
  else none

/-- Write the low `w` bits of a register, the others unchanged: SDM Vol. 1
§3.4.1.1, "8-bit and 16-bit operands generate an 8-bit or 16-bit result. The
upper 56 bits or 48 bits (respectively) of the destination general-purpose
register are not modified by the operation." -/
def setRegLow {w : Nat} (s : State) (r : Reg) (v : BitVec w) : State :=
  s.setReg r ((s.gpr r >>> w) <<< w ||| v.setWidth 64)

/-- SDM Vol. 2, "SAL/SAR/SHL/SHR", the forms `SHL r/m8, imm8` (`C0 /4 ib`) and
`SHL r/m8, 1` (`D0 /4`) with a register destination (`AL`, …, `SPL`–`DIL`,
`R8B`–`R15B`), for a count `n` with `1 ≤ n ≤ 7`: as SHL in `execShift32`, on
the register's low byte, the other bits unchanged (`setRegLow`). Other counts
fault: 0 changes nothing, and for a count of at least the operand's size CF is
undefined. -/
def execShl8 (dst : Reg) (n : Nat) (s : State) : Option State :=
  if 1 ≤ n ∧ n ≤ 7 then
    let a := (s.gpr dst).setWidth 8
    let r := a <<< n
    let c := a.getLsbD (8 - n)
    some (setRegLow (s.setFlags (some c) (if n = 1 then some (r.msb ^^ c) else none)
      (some (r == 0)) (some r.msb)) dst r)
  else none

/-- A 64-bit operand `a` shifted by `n` bits, `n < 64`: SDM Vol. 2,
"SAL/SAR/SHL/SHR", `tempCOUNT` times `DEST := DEST ∗ 2` (SHL), `DEST := DEST
/ 2; (* Unsigned divide *)` (SHR) or `DEST := DEST / 2; (* Signed divide,
rounding toward negative infinity *)` (SAR): a logical shift left, a
logical shift right, and an arithmetic shift right ("The SAR instruction
sets or clears the most significant bit to correspond to the sign (most
significant bit) of the original value in the destination operand"). BMI2's
SHLX and SHRX ("SARX/SHLX/SHRX—Shift Without Affecting Flags") shift as SHL
and SHR. -/
def VarShiftOp.eval : VarShiftOp → BitVec 64 → Nat → BitVec 64
  | .shl, a, n => a <<< n
  | .shr, a, n => a >>> n
  | .sar, a, n => a.sshiftRight n

/-- SDM Vol. 2, "SAL/SAR/SHL/SHR", the forms `SHL r/m64, CL` (`REX.W + D3
/4`), `SHR r/m64, CL` (`REX.W + D3 /5`) and `SAR r/m64, CL` (`REX.W + D3
/7`), with a register destination. The count is CL masked to 6 bits: `IF
64-Bit Mode and using REX.W THEN countMASK := 3FH`, `tempCOUNT := (COUNT AND
countMASK)`; the low 6 bits of CL are those of RCX, so the count `n` is
`RCX mod 64`. Then (see `VarShiftOp.eval` for the result):

* If `n = 0`, nothing changes: the loop does not run, so the destination
  keeps its value (written back unchanged: `VarShiftOp.eval a 0 = a`), and
  "If the count is 0, the flags are not affected" (`ELSE IF (COUNT AND
  countMASK) = 0 THEN All flags unchanged`).
* Otherwise CF := the last bit shifted out ("The CF flag contains the value
  of the last bit shifted out of the destination operand"; it is undefined
  only for counts of at least the operand size, 64, which the mask rules
  out): bit `64 − n` of the operand for SHL (each step does `CF :=
  MSB(DEST)`), and bit `n − 1` for SHR and SAR (`CF := LSB(DEST)`). OF, "if
  (COUNT AND countMASK) = 1": `OF := MSB(DEST) XOR CF` (of the result) for
  SHL, `OF := MSB(tempDEST)` (of the original operand) for SHR, and `OF :=
  0` for SAR; for other counts, undefined. "The SF, ZF, and PF flags are set
  according to the result." (AF, undefined for a non-zero count, and PF are
  not modelled.)

The count is read before the destination is written, so `rcx` may be the
destination. -/
def execShiftCl (op : VarShiftOp) (dst : Reg) (s : State) : State :=
  let n := (s.gpr .rcx).toNat % 64
  let a := s.gpr dst
  let r := op.eval a n
  let c := match op with
    | .shl => a.getLsbD (64 - n)
    | .shr | .sar => a.getLsbD (n - 1)
  let o := if n = 1 then
      some (match op with | .shl => r.msb ^^ c | .shr => a.msb | .sar => false)
    else none
  (s.setFlags (if n = 0 then s.cf else some c) (if n = 0 then s.of else o)
    (if n = 0 then s.zf else some (r == 0)) (if n = 0 then s.sf else some r.msb)).setReg dst r

/-- SDM Vol. 2, "SARX/SHLX/SHRX—Shift Without Affecting Flags", for 64-bit
operands with a register source: `SHLX r64a, r/m64, r64b`
(`VEX.LZ.66.0F38.W1 F7 /r`) and `SHRX r64a, r/m64, r64b`
(`VEX.LZ.F2.0F38.W1 F7 /r`): `src` (the second operand) shifted by `cnt`
(the third, `r64b`, in VEX.vvvv) masked to 6 bits (`IF VEX.W1 and CS.L = 1 THEN countMASK := 3FH`), into
`dst` ("Flags Affected: None"). The memory form of `src` is not modelled.
The count is masked, not checked: every count is modelled. -/
def execShiftx (op : ShiftxOp) (dst src cnt : Reg) (s : State) : State :=
  s.setReg dst (op.var.eval (s.gpr src) ((s.gpr cnt).toNat % 64))

/-- SDM Vol. 2, "BSWAP", for a 64-bit operand: `DEST[7:0] := TEMP[63:56];
DEST[15:8] := TEMP[55:48]; DEST[23:16] := TEMP[47:40]; DEST[31:24] :=
TEMP[39:32]; DEST[39:32] := TEMP[31:24]; DEST[47:40] := TEMP[23:16];
DEST[55:48] := TEMP[15:8]; DEST[63:56] := TEMP[7:0]`. No flags are affected. -/
def bswap64 (a : BitVec 64) : BitVec 64 :=
  a.extractLsb' 0 8 ++ a.extractLsb' 8 8 ++ a.extractLsb' 16 8 ++ a.extractLsb' 24 8 ++
    a.extractLsb' 32 8 ++ a.extractLsb' 40 8 ++ a.extractLsb' 48 8 ++ a.extractLsb' 56 8

/-- SDM Vol. 2, "MUL—Unsigned Multiply", for a 64-bit operand: `RDX:RAX :=
RAX ∗ SRC` (the 128-bit product of the unsigned operands, its high half in
RDX and its low half in RAX). "The OF and CF flags are set to 0 if the upper
half of the result is 0; otherwise, they are set to 1. The SF, ZF, AF, and PF
flags are undefined." (AF and PF are not modelled.) -/
def execMul (src : Reg) (s : State) : State :=
  let p := (s.gpr .rax).toNat * (s.gpr src).toNat
  let hi : BitVec 64 := BitVec.ofNat 64 (p / 2 ^ 64)
  ((s.setFlags (some (hi != 0)) (some (hi != 0)) none none).setReg .rax (BitVec.ofNat 64 p)).setReg
    .rdx hi

/-- SDM Vol. 2, "IMUL—Signed Multiply", the two-operand form `IMUL r64, r/m64`
(`REX.W + 0F AF /r`) with a register source: `TMP_XP := DEST ∗ SRC; DEST :=
TruncateToOperandSize(TMP_XP); IF SignExtend(DEST) ≠ TMP_XP THEN CF := 1;
OF := 1; ELSE CF := 0; OF := 0; FI;` (signed operands). "The SF, ZF, AF, and
PF flags are undefined." (AF and PF are not modelled.) The low 64 bits of the
product are those of the unsigned product as well. -/
def execImul (dst src : Reg) (s : State) : State :=
  let t := (s.gpr dst).toInt * (s.gpr src).toInt
  let r : BitVec 64 := BitVec.ofInt 64 t
  let o := r.toInt != t
  (s.setFlags (some o) (some o) none none).setReg dst r

/-- The 32-bit form of `execImul`, `IMUL r32, r/m32` (`0F AF /r`) with a
register source, its result zero-extended (SDM Vol. 1 §3.4.1.1). -/
def execImul32 (dst src : Reg) (s : State) : State :=
  let t := ((s.gpr dst).setWidth 32).toInt * ((s.gpr src).setWidth 32).toInt
  let r : BitVec 32 := BitVec.ofInt 32 t
  let o := r.toInt != t
  (s.setFlags (some o) (some o) none none).setReg32 dst r

/-- SDM Vol. 2, "IMUL—Signed Multiply", the three-operand form `IMUL r64,
r/m64, imm32` (`REX.W + 69 /r id`) with a register source: "the first source
operand … is multiplied by the second source operand (an immediate value)",
which "is sign-extended to the length of the destination operand format";
`TMP_XP := SRC1 ∗ SRC2; DEST := TruncateToOperandSize(TMP_XP); IF
SignExtend(DEST) ≠ TMP_XP THEN CF := 1; OF := 1; ELSE CF := 0; OF := 0; FI;`
(signed operands). "The SF, ZF, AF, and PF flags are undefined." (AF and PF
are not modelled.) The low 64 bits of the product are those of the unsigned
product as well. -/
def execImul3 (dst src : Reg) (imm : BitVec 32) (s : State) : State :=
  let t := (s.gpr src).toInt * (imm.signExtend 64).toInt
  let r : BitVec 64 := BitVec.ofInt 64 t
  let o := r.toInt != t
  (s.setFlags (some o) (some o) none none).setReg dst r

/-- The 32-bit form of `execImul3`, `IMUL r32, r/m32, imm32` (`69 /r id`) with a
register source: the immediate has the operands' size, so nothing extends it.
The result is zero-extended (SDM Vol. 1 §3.4.1.1). -/
def execImul32Imm (dst src : Reg) (imm : BitVec 32) (s : State) : State :=
  let t := ((s.gpr src).setWidth 32).toInt * imm.toInt
  let r : BitVec 32 := BitVec.ofInt 32 t
  let o := r.toInt != t
  (s.setFlags (some o) (some o) none none).setReg32 dst r

/-- SDM Vol. 2, "SHLD—Double Precision Shift Left", the form `SHLD r/m64,
r64, imm8` (`REX.W + 0F A4 /r ib`) with a register destination, for a count
`n` with `1 ≤ n ≤ 63` (`COUNT := COUNT MOD 64` in 64-bit mode with REX.W, so
other counts are 0, "No operation", or are not modelled: they fault):
`CF := BIT[DEST, SIZE – COUNT]; FOR i := SIZE – 1 DOWN TO COUNT DO Bit(DEST,
i) := Bit(DEST, i – COUNT); OD; FOR i := COUNT – 1 DOWN TO 0 DO BIT[DEST, i]
:= BIT[SRC, i – COUNT + SIZE]; OD;`: the destination shifted left by `n`,
with the top `n` bits of the source shifted in. "If the count is 1 or
greater, the CF flag is filled with the last bit shifted out of the
destination operand and the SF, ZF, and PF flags are set according to the
value of the result. For a 1-bit shift, the OF flag is set if a sign change
occurred; otherwise, it is cleared. For shifts greater than 1 bit, the OF
flag is undefined. If a shift occurs, the AF flag is undefined." (AF and PF
are not modelled.) -/
def execShld (dst src : Reg) (n : Nat) (s : State) : Option State :=
  if 1 ≤ n ∧ n ≤ 63 then
    let a := s.gpr dst
    let r := (a <<< n) ||| (s.gpr src >>> (64 - n))
    some ((s.setFlags (some (a.getLsbD (64 - n))) (if n = 1 then some (r.msb != a.msb) else none)
      (some (r == 0)) (some r.msb)).setReg dst r)
  else none

/-- SDM Vol. 2, "BTR—Bit Test and Reset", the form `BTR r/m64, imm8`
(`REX.W + 0F BA /6 ib`) with a register operand, for a bit offset `n < 64`
("If the bit base operand specifies a register, the instruction takes the
modulo … 64 of the bit offset operand"; larger offsets are not modelled:
they fault): `CF := Bit(BitBase, BitOffset); Bit(BitBase, BitOffset) := 0;`.
"The CF flag contains the value of the selected bit before it is cleared.
The ZF flag is unaffected. The OF, SF, AF, and PF flags are undefined." (AF
and PF are not modelled.) -/
def execBtr (dst : Reg) (n : Nat) (s : State) : Option State :=
  if n < 64 then
    let a := s.gpr dst
    some ((s.setFlags (some (a.getLsbD n)) none s.zf none).setReg dst
      (a &&& ~~~((1 : BitVec 64) <<< n)))
  else none

/-- SDM Vol. 2, "BT—Bit Test", the form `BT r/m32, imm8` (`0F BA /4 ib`) with
a register operand, for a bit offset `n < 32` (larger offsets fault, as in
`execBtr`): `CF := Bit(BitBase, BitOffset);`. "The CF flag contains the value
of the selected bit. The ZF flag is unaffected. The OF, SF, AF, and PF flags
are undefined." (AF and PF are not modelled.) -/
def execBt32 (src : Reg) (n : Nat) (s : State) : Option State :=
  if n < 32 then some (s.setFlags (some ((s.gpr src).getLsbD n)) none s.zf none) else none

/-- SDM Vol. 2, "BTS—Bit Test and Set", the form `BTS r/m32, r32` (`0F AB /r`)
with a register destination, whose bit offset is that of `src` modulo 32 ("If
the bit base operand specifies a register, the instruction takes the modulo 16,
32, or 64 of the bit offset operand"): `CF := Bit(BitBase, BitOffset);
Bit(BitBase, BitOffset) := 1;`, the result zero-extended (SDM Vol. 1
§3.4.1.1). "The CF flag contains the value of the selected bit before it is
set. The ZF flag is unaffected. The OF, SF, AF, and PF flags are undefined."
(AF and PF are not modelled.) -/
def execBts32 (dst src : Reg) (s : State) : State :=
  let a := (s.gpr dst).setWidth 32
  let n := (s.gpr src).toNat % 32
  (s.setFlags (some (a.getLsbD n)) none s.zf none).setReg32 dst (a ||| (1 : BitVec 32) <<< n)

/-- The 64-bit form of `execBts32`, `BTS r/m64, r64` (`REX.W + 0F AB /r`) with
a register destination: the bit offset is that of `src` modulo 64. -/
def execBts (dst src : Reg) (s : State) : State :=
  let a := s.gpr dst
  let n := (s.gpr src).toNat % 64
  (s.setFlags (some (a.getLsbD n)) none s.zf none).setReg dst (a ||| (1 : BitVec 64) <<< n)

/-- SDM Vol. 2, "RCL/RCR/ROL/ROR—Rotate", the form `ROL r/m64, CL` (`REX.W + D3
/0`) with a register destination. The count is CL masked to 6 bits, `n`:
`tempCOUNT` times `tempCF := MSB(tempDEST); tempDEST := (tempDEST ∗ 2) +
tempCF`; `IF (COUNT & COUNTMASK) ≠ 0 THEN CF := LSB(tempDEST); FI; IF (COUNT &
COUNTMASK) = 1 THEN OF := MSB(tempDEST) XOR CF; ELSE OF is undefined; FI;`.
"For ROL and ROR instructions, if the masked count is 0, the flags are not
affected." "The SF, ZF, AF, and PF flags are always unaffected." (AF and PF
are not modelled.) The count is read before the destination is written, so
`rcx` may be the destination. -/
def execRolCl (dst : Reg) (s : State) : State :=
  let n := (s.gpr .rcx).toNat % 64
  let r := (s.gpr dst).rotateLeft n
  let c := r.getLsbD 0
  (s.setFlags (if n = 0 then s.cf else some c)
    (if n = 0 then s.of else if n = 1 then some (r.msb ^^ c) else none) s.zf s.sf).setReg dst r

/-- SDM Vol. 2, "BZHI—Zero High Bits Starting with Specified Bit Position", for
64-bit operands with a register source (`VEX.LZ.0F38.W1 F5 /r`, `BZHI r64a,
r/m64, r64b`): `N := SRC2[7:0]; DEST := SRC1; IF (N < OperandSize)
DEST[OperandSize-1:N] := 0 FI; IF (N > OperandSize - 1) CF := 1 ELSE CF := 0
FI`. "ZF and SF flags are updated based on the result. CF flag is set as
specified in the Operation section. OF flag is cleared. AF and PF flags are
undefined." (AF and PF are not modelled.) `src` is `SRC1`, in `r/m`, and `idx`
`SRC2`, in VEX.vvvv. -/
def execBzhi (dst src idx : Reg) (s : State) : State :=
  let n := (s.gpr idx).toNat % 256
  let r := if n < 64 then s.gpr src &&& ((1 : BitVec 64) <<< n - 1) else s.gpr src
  (arithFlags s r (63 < n) false).setReg dst r

/-- The 32-bit form of `execBzhi` (`VEX.LZ.0F38.W0 F5 /r`, `BZHI r32a, r/m32,
r32b`), whose `OperandSize` is 32; its result is zero-extended to 64 bits. -/
def execBzhi32 (dst src idx : Reg) (s : State) : State :=
  let n := (s.gpr idx).toNat % 256
  let a := (s.gpr src).setWidth 32
  let r := if n < 32 then a &&& ((1 : BitVec 32) <<< n - 1) else a
  (arithFlags s r (31 < n) false).setReg32 dst r

/-- SDM Vol. 2, "BEXTR—Bit Field Extract", for 64-bit operands with a register
source (`VEX.LZ.0F38.W1 F7 /r`, `BEXTR r64a, r/m64, r64b`): `START :=
SRC2[7:0]; LEN := SRC2[15:8]; TEMP := ZERO_EXTEND_TO_512 (SRC1); DEST :=
ZERO_EXTEND(TEMP[START+LEN-1: START]); ZF := (DEST = 0);`. "ZF is updated based
on the result. AF, SF, and PF are undefined. All other flags are cleared." (AF
and PF are not modelled.) "The destination register is cleared if no bits are
extracted." `src` is `SRC1`, in `r/m`, and `ctl` `SRC2`, in VEX.vvvv. -/
def execBextr (dst src ctl : Reg) (s : State) : State :=
  let start := (s.gpr ctl).toNat % 256
  let n := (s.gpr ctl).toNat / 256 % 256
  let a := s.gpr src >>> start
  let r := if n < 64 then a &&& ((1 : BitVec 64) <<< n - 1) else a
  (s.setFlags (some false) (some false) (some (r == 0)) none).setReg dst r

/-- SDM Vol. 2, "MOVZX—Move With Zero-Extend", the form `MOVZX r32, r/m8` (`0F
B6 /r`) with the source `AH`, bits 15:8 of `rax`: `DEST := ZeroExtend(SRC)`,
zero-extended to 64 bits (SDM Vol. 1 §3.4.1.1). "Flags Affected: None." "With a
REX prefix in 64-bit mode, attempts to access AH, BH, CH, or DH will instead
access SPL, DIL, BPL, or SIL, respectively", and `r8`–`r15` need one: such a
destination faults. -/
def execMovzxAh (dst : Reg) (s : State) : Option State :=
  if dst.ctorIdx < 8 then some (s.setReg dst ((s.gpr .rax >>> 8) &&& 0xFF)) else none

/-- `execMovzxAh` with the source `BH`, bits 15:8 of `rbx`. -/
def execMovzxBh (dst : Reg) (s : State) : Option State :=
  if dst.ctorIdx < 8 then some (s.setReg dst ((s.gpr .rbx >>> 8) &&& 0xFF)) else none

/-- SDM Vol. 2, "ADD—Add", the form `ADD r16, r/m16` (`66 03 /r`), given the
source `b`: `DEST := DEST + SRC`, on the register's low 16 bits, the others
unchanged (`setRegLow`); "The OF, SF, ZF, AF, CF, and PF flags are set
according to the result." (AF and PF are not modelled.) -/
def execAdd16 (dst : Reg) (b : BitVec 16) (s : State) : State :=
  let a := (s.gpr dst).setWidth 16
  let r := a + b
  setRegLow (arithFlags s r (2 ^ 16 ≤ a.toNat + b.toNat) (addOverflow a b r)) dst r

/-- SDM Vol. 2, "ADD—Add", "SUB—Subtract" and "OR—Logical Inclusive OR", the
forms `ADD r/m64, r64` (`REX.W + 01 /r`), `SUB r/m64, r64` (`REX.W + 29 /r`) and
`OR r/m64, r64` (`REX.W + 09 /r`) with a memory destination: `DEST := DEST +
SRC`, `DEST := DEST – SRC`, `DEST := DEST OR SRC`, the flags as `execAlu`'s.
The 8 bytes at `m` are read and then written, so it faults unless they are
writable. -/
def execAluStore (op : StoreOp) (m : MemOp) (b : BitVec 64) (s : State) : Option State :=
  (s.load64 (s.ea m)).bind fun a =>
  match op with
  | .add => let r := a + b
    (arithFlags s r (2 ^ 64 ≤ a.toNat + b.toNat) (addOverflow a b r)).store64 (s.ea m) r
  | .sub => let r := a - b
    (arithFlags s r (a.toNat < b.toNat) (subOverflow a b r)).store64 (s.ea m) r
  | .or => let r := a ||| b
    (arithFlags s r false false).store64 (s.ea m) r

/-- `execInc` for a memory operand, `INC r/m64` (`REX.W + FF /0`): the 8 bytes
at `m` are read and then written. -/
def execIncMem (m : MemOp) (s : State) : Option State :=
  (s.load64 (s.ea m)).bind fun a =>
    let r := a + 1
    (s.setFlags s.cf (some (addOverflow a 1 r)) (some (r == 0)) (some r.msb)).store64 (s.ea m) r

/-- `execDec` for a memory operand, `DEC r/m64` (`REX.W + FF /1`): the 8 bytes
at `m` are read and then written. -/
def execDecMem (m : MemOp) (s : State) : Option State :=
  (s.load64 (s.ea m)).bind fun a =>
    let r := a - 1
    (s.setFlags s.cf (some (subOverflow a 1 r)) (some (r == 0)) (some r.msb)).store64 (s.ea m) r

/-- SDM Vol. 2, "MULX—Unsigned Multiply Without Affecting Flags", for 64-bit
operands (`VEX.LZ.F2.0F38.W1 F6 /r`, `MULX r64a, r64b, r/m64`): `SRC1 :=
RDX; SRC2 := r/m64; TEMP := SRC1 * SRC2; DEST2 := TEMP[OperandSize-1:0];
DEST1 := TEMP[2*OperandSize-1:OperandSize]`, where `DEST1` is the first
operand (`hi`) and `DEST2` the second (`lo`); "Flags Affected: None." The
high half is written last: "If the first and second operand are identical,
it will contain the high half of the multiplication result." An immediate
source does not exist: it faults. -/
def execMulx (hi lo : Reg) (src : Src) (s : State) : Option State :=
  match src with
  | .imm _ => none
  | _ => (readSrc s src).map fun b =>
    let p := (s.gpr .rdx).toNat * b.toNat
    (s.setReg lo (BitVec.ofNat 64 p)).setReg hi (BitVec.ofNat 64 (p / 2 ^ 64))

/-- SDM Vol. 2, "ADCX—Unsigned Integer Addition of Two Operands With Carry
Flag", for 64-bit operands (`66 REX.w 0F 38 F6 /r`, `ADCX r64, r/m64`):
`CF:DEST[63:0] := DEST[63:0] + SRC[63:0] + CF`; "CF is updated based on
result. OF, SF, ZF, AF and PF flags are unmodified." (AF and PF are not
modelled.) It faults if CF is undefined, as `adc` does, and on an immediate
source, which does not exist. -/
def execAdcx (dst : Reg) (src : Src) (s : State) : Option State :=
  match src with
  | .imm _ => none
  | _ => (readSrc s src).bind fun b => s.cf.map fun c =>
    let a := s.gpr dst
    let r := a + b + (BitVec.ofBool c).setWidth 64
    (s.setFlags (some (2 ^ 64 ≤ a.toNat + b.toNat + c.toNat)) s.of s.zf s.sf).setReg dst r

/-- SDM Vol. 2, "ADOX—Unsigned Integer Addition of Two Operands With
Overflow Flag", for 64-bit operands (`F3 REX.w 0F 38 F6 /r`, `ADOX r64,
r/m64`): `OF:DEST[63:0] := DEST[63:0] + SRC[63:0] + OF`; "OF is updated
based on result. CF, SF, ZF, AF and PF flags are unmodified." (AF and PF are
not modelled.) It faults if OF is undefined, and on an immediate source,
which does not exist. -/
def execAdox (dst : Reg) (src : Src) (s : State) : Option State :=
  match src with
  | .imm _ => none
  | _ => (readSrc s src).bind fun b => s.of.map fun o =>
    let a := s.gpr dst
    let r := a + b + (BitVec.ofBool o).setWidth 64
    (s.setFlags s.cf (some (2 ^ 64 ≤ a.toNat + b.toNat + o.toNat)) s.zf s.sf).setReg dst r

end VG.X86_64
