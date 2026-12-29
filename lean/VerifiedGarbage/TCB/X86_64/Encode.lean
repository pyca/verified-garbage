module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Machine code of the x86-64 model's instructions

**Trusted.** The bytes of each straight-line instruction of the model
(`Instr`), and of the return: what the printer (`Print.lean`) emits, as
as bytes (`Line.code`), in place of the instruction's text, so that what runs is
these bytes, not the assembler's reading of a mnemonic. The branches (`jcc`,
`jmp`), the call and the address of a static (`leaSym`), whose bytes depend
on where their target is, are still printed as text for the assembler and
linker to lay out.

The encodings are those of the Intel 64 and IA-32 Architectures Software
Developer's Manual, Volume 2, chapter 2: the instruction format (legacy
prefixes, REX, opcode, ModR/M, SIB, displacement, immediate; §2.1, §2.2.1,
Tables 2-2 and 2-3 for the ModR/M and SIB forms, Table 2-4 for REX), the
VEX prefix (§2.3.5, Figure 2-9: `C5` with `R̄ vvvv̄ L pp`, or `C4` with
`R̄ X̄ B̄ m-mmmm` and `W vvvv̄ L pp`) and the EVEX prefix (§2.7.1, Table
2-36: `62` with `R̄ X̄ B̄ R̄' 0 mmm`, `W vvvv̄ 1 pp` and `z L'L b V̄' aaa`; for
a register `r/m`, `X̄` holds bit 4 of its number, §2.7.2), with each
instruction's opcode, `pp` (none, `66`, `F3`, `F2`), opcode map (`0F`,
`0F38`, `0F3A`) and `W` from its page in chapters 3 to 6, which each
definition names. `WIG` is encoded `W = 0`.

Where an instruction has more than one encoding, the one here is LLVM's
assembler's for the printed text, so that the bytes are those it produced:
* between two general-purpose registers, the form whose ModR/M `r/m` field
  is the destination (`89 /r` for `mov`; `01 /r`, `29 /r`, … for the ALU
  instructions; `85 /r` for `test`);
* an immediate that fits a sign-extended byte, the `83 /digit ib` form
  (`6B /r ib` for `imul`); a wider one, `RAX`'s one-byte-shorter form
  (`05 id`, …, `A9 id`) for `RAX`, else `81 /digit id` (`F7 /0 id` for
  `test`, which has no `ib` form; `69 /r id` for `imul`); `mov r64, imm`
  is `REX.W C7 /0 id` (sign-extended) if that gives the immediate, else
  `REX.W B8+rd io`; `mov r32, imm32` is `B8+rd id`;
* a shift by 1, `D1 /digit`, else `C1 /digit ib`;
* a memory operand, the shortest ModR/M and SIB: no displacement for 0
  (but with `RBP` or `R13` as base, whose `mod = 00` encoding means no
  base or RIP, which take a zero byte), a byte for a displacement in
  `-128 … 127`, else 4 bytes; a SIB byte when there is an index, or the
  base is `RSP` or `R12` (`24`: no index); with EVEX, the byte is the
  displacement divided by the operand's size `N` (disp8*N, §2.7.5) when it
  divides it, else 4 bytes;
* REX only when one of its bits is set, or to name `SPL`, `BPL`, `SIL` or
  `DIL` (§2.2.1.2); the two-byte VEX prefix when `X`, `B` and `W` are 0
  and the map is `0F`;
* for a commutative VEX instruction of map `0F` and `W = 0` between three
  registers (`vpaddd`, `vpaddq`, `vpaddw`, `vpxor`, `vpor`, `vpand`,
  `vpmuludq`, `vpmullw`, `vpmulhw`, `vpmaddwd`, `vpcmpeqd`, …: `VBinOp.opc`
  and `EBinOp.vex`), whose second source is one of registers 8–15 and first
  source is not, the sources swapped, which computes the same and fits the
  two-byte prefix; likewise
  `vmovdqa` and `vmovq` between registers of which only the source is one of
  8–15 take their store forms (`66 0F 7F /r`, `66 0F D6 /r`), with the
  source in ModR/M's `reg` field;
* the mnemonics of `Evex.lean` with every operand in `xmm0`–`xmm15`
  (`.lo`) that have a VEX form (those of `EBinOp.vex`, the shifts by an
  immediate but `vpsraq`, `vpermq`, `vpbroadcastq`, `vmovq`) are encoded with
  VEX, as `Print.lean`'s docs of `EOp.ins` say.

`encode` is `none` for an instruction whose operand does not fit its field
(a displacement outside `-2³¹ … 2³¹ - 1`, an immediate count of 256 or
more, a scale other than 1, 2, 4 or 8, `RSP` as an index, an immediate
where only a register or memory can be), which the printer reports as
unencodable (`Printer.unencodable`) and the emitter refuses
(`Rust.checkEncodable`), rather than truncating it; and for `leaSym`, which
is text.

A field is placed by a product, `v * 2 ^ k` (the value `v` from bit `k` up),
not by a shift, `v <<< k`: the two are equal, and the compiled shift of
natural numbers goes through Lean's big numbers even when they are small
(a quarter of the time of encoding x86-64's instructions, measured).
-/

@[expose] public section

namespace VG.X86_64

namespace Enc

/-- The number of a register in ModR/M, SIB, VEX and EVEX fields (SDM Vol.
2, Table 3-1, and §2.2.1.2, REX's extension of each field to 4 bits):
`RAX` 0 to `R15` 15, `Reg`'s order. -/
def reg (r : Reg) : Nat := r.ctorIdx

/-- `xmm0` 0 to `xmm15` 15. -/
def xreg (r : XReg) : Nat := r.ctorIdx

/-- `xmm16` 16 to `xmm31` 31. -/
def hreg (r : HReg) : Nat := r.ctorIdx + 16

/-- `k0` 0 to `k7` 7. -/
def kNum (k : KReg) : Nat := k.ctorIdx

def vreg : VReg → Nat
  | .lo r => xreg r
  | .hi r => hreg r

/-- The little-endian bytes of the `n`-byte value `v`. -/
def le (n v : Nat) : List Nat := (List.range n).map fun i => (v >>> (8 * i)) % 256

/-- The byte of a signed 8-bit value. -/
def i8 (v : Int) : Nat := (v % 256).toNat

def fitsI8 (v : Int) : Bool := -128 ≤ v && v < 128

def fitsI32 (v : Int) : Bool := -2 ^ 31 ≤ v && v < 2 ^ 31

/-- An immediate byte: `none` for a value of 256 or more. -/
def ib (n : Nat) : Option (List Nat) := if n < 256 then some [n] else none

/-- The `r/m` operand of an instruction: a register, by number, or memory. -/
inductive RM
  | reg (n : Nat)
  | mem (m : MemOp)

/-- The ModR/M, SIB and displacement bytes of an `r/m` operand, and its
extension bits: `x`, REX/VEX/EVEX's `X` (bit 3 of the index; for a register
in EVEX, bit 4 of its number), and `b`, their `B` (bit 3 of the base or the
register). -/
structure ModRM where
  x : Nat
  b : Nat
  bytes : List Nat

/-- SIB's `ss` of a scale. -/
def ss : Nat → Option Nat
  | 1 => some 0 | 2 => some 1 | 4 => some 2 | 8 => some 3 | _ => none

/-- The ModR/M, SIB and displacement of `rm` with the `reg` field `r` (its
low 3 bits), in the shortest form (see the module docs), an 8-bit
displacement scaled by `n` (EVEX's disp8*N; 1 otherwise). -/
def modrm (r : Nat) (rm : RM) (n : Nat := 1) : Option ModRM :=
  match rm with
  | .reg k => some { x := k / 16 % 2, b := k / 8 % 2, bytes := [0xC0 ||| (r % 8) * 2 ^ 3 ||| k % 8] }
  | .mem m => do
    let b := reg m.base
    let (x, sib) ← match m.index with
      | none => some (0, if b % 8 == 4 then [0x24] else [])
      | some i =>
        if i == .rsp then none
        else (ss m.scale).map fun s => (reg i / 8, [s * 2 ^ 6 ||| (reg i % 8) * 2 ^ 3 ||| b % 8])
    let rmBits := if sib.isEmpty then b % 8 else 4
    let (md, disp) ←
      if m.disp == 0 && b % 8 != 5 then some (0, [])
      else if m.disp % n == 0 && fitsI8 (m.disp / n) then some (1, [i8 (m.disp / n)])
      else if fitsI32 m.disp then some (2, le 4 (m.disp % 2 ^ 32).toNat)
      else none
    return { x, b := b / 8, bytes := [md * 2 ^ 6 ||| (r % 8) * 2 ^ 3 ||| rmBits] ++ sib ++ disp }

/-- A legacy-encoded instruction (§2.1, §2.2.1): the prefixes `pfx`, REX
(`0100WRXB`) if any of its bits is set or `rex` (to name `SPL`, `BPL`, `SIL`
or `DIL`), the opcode `op`, the ModR/M of `r` and `rm`, and `imm`. -/
def legacy (pfx : List Nat) (w : Bool) (op : List Nat) (r : Nat) (rm : RM) (imm : List Nat := [])
    (rex : Bool := false) : Option (List Nat) := do
  let e ← modrm r rm
  let bits := (if w then 8 else 0) ||| (r / 8 % 2) * 2 ^ 2 ||| e.x * 2 ^ 1 ||| e.b
  return pfx ++ (if bits != 0 || rex then [0x40 ||| bits] else []) ++ op ++ e.bytes ++ imm

/-- An instruction whose opcode's last byte holds the register `k`'s low 3
bits (`B8+rd`, `50+rd`, `0F C8+rd`): REX if `W` or `B` is set, `pre`, then
`op + (k mod 8)`, then `imm`. -/
def plusReg (w : Bool) (pre : List Nat) (op k : Nat) (imm : List Nat := []) : List Nat :=
  let bits := (if w then 8 else 0) ||| k / 8 % 2
  (if bits != 0 then [0x40 ||| bits] else []) ++ pre ++ [op + k % 8] ++ imm

/-- The legacy prefix of `pp`: none, `66`, `F3`, `F2`. -/
def ppBytes : Nat → List Nat
  | 1 => [0x66] | 2 => [0xF3] | 3 => [0xF2] | _ => []

/-- The escape bytes of an opcode map: `0F`, `0F 38`, `0F 3A`. -/
def mapBytes : Nat → List Nat
  | 2 => [0x0F, 0x38] | 3 => [0x0F, 0x3A] | _ => [0x0F]

/-- A legacy SSE instruction of prefix `pp`, map `map` and opcode `op`. -/
def sse (pp map op r : Nat) (rm : RM) (imm : List Nat := []) (w : Bool := false) :
    Option (List Nat) :=
  legacy (ppBytes pp) w (mapBytes map ++ [op]) r rm imm

/-- A VEX-encoded instruction (§2.3.5): `pp` (0 none, 1 `66`, 2 `F3`, 3
`F2`), `map` (1 `0F`, 2 `0F38`, 3 `0F3A`), `W`, `L`, the register `v` of
`vvvv` (0, encoded `1111`, if it has none), the opcode, the ModR/M of `r` and
`rm`, and `imm`. The two-byte prefix `C5` when `X`, `B` and `W` are 0 and
the map is `0F`, else `C4`. -/
def vex (pp map : Nat) (w : Bool) (l v op r : Nat) (rm : RM) (imm : List Nat := []) :
    Option (List Nat) := do
  let e ← modrm r rm
  let rb := 1 - r / 8 % 2
  let vv := 15 - v % 16
  let tail := [op] ++ e.bytes ++ imm
  if e.x == 0 && e.b == 0 && !w && map == 1 then
    return [0xC5, rb * 2 ^ 7 ||| vv * 2 ^ 3 ||| l * 2 ^ 2 ||| pp] ++ tail
  else
    return [0xC4, rb * 2 ^ 7 ||| (1 - e.x) * 2 ^ 6 ||| (1 - e.b) * 2 ^ 5 ||| map,
      (if w then 0x80 else 0) ||| vv * 2 ^ 3 ||| l * 2 ^ 2 ||| pp] ++ tail

/-- An EVEX-encoded instruction (§2.7.1): as `vex`, with `ll` the vector
length (`L'L`: 0 128, 1 256, 2 512 bits), registers 0–31, `n` the size of
the memory operand that scales an 8-bit displacement (§2.7.5), `b` the
broadcast bit, `aaa` the opmask register and `z` zeroing-masking. -/
def evex (pp map : Nat) (w : Bool) (ll v op r : Nat) (rm : RM) (n : Nat := 1)
    (imm : List Nat := []) (b : Bool := false) (aaa : Nat := 0) (z : Bool := false) :
    Option (List Nat) := do
  let e ← modrm r rm n
  let p0 := (1 - r / 8 % 2) * 2 ^ 7 ||| (1 - e.x) * 2 ^ 6 ||| (1 - e.b) * 2 ^ 5 |||
    (1 - r / 16 % 2) * 2 ^ 4 ||| map
  let p1 := (if w then 0x80 else 0) ||| (15 - v % 16) * 2 ^ 3 ||| 4 ||| pp
  let p2 := (if z then 0x80 else 0) ||| ll * 2 ^ 5 ||| (if b then 0x10 else 0) |||
    (1 - v / 16 % 2) * 2 ^ 3 ||| aaa
  return [0x62, p0, p1, p2, op] ++ e.bytes ++ imm

/-- Whether a register's low byte is named only with REX: `SPL`, `BPL`, `SIL`
and `DIL` (without REX their numbers name `AH`–`BH`). -/
def byteRex (r : Reg) : Bool := 4 ≤ reg r && reg r < 8

/-- `CMOVcc`'s and `SETcc`'s condition, the low 4 bits of their opcodes (`0F 40+cc`,
`0F 90+cc`). -/
def cc : Cond → Nat
  | .b => 2 | .ae => 3 | .e => 4 | .ne => 5 | .be => 6 | .a => 7 | .s => 8 | .ns => 9 | .l => 12 | .ge => 13
  | .le => 14 | .g => 15

/-- `L` of a VEX vector length. -/
def len : VLen → Nat
  | .l128 => 0
  | .l256 => 1

/-- The `r/m` operand of a general-purpose source: `none` for an
immediate. -/
def src : Src → Option RM
  | .reg r => some (.reg (reg r))
  | .mem m => some (.mem m)
  | .imm _ => none

/-- The `/digit` of an ALU instruction's `81`/`83` forms, the opcode of its
`r/m, r` form (whose `r, r/m` form is 2 more) and of `RAX`'s `imm32` form;
`test`'s are `F7 /0`, `85` (both ways) and `A9`. -/
def aluDigit : AluOp → Nat
  | .add => 0 | .or => 1 | .adc => 2 | .sbb => 3 | .and => 4 | .sub => 5 | .xor => 6 | .cmp => 7
  | .test => 0

def aluRm : AluOp → Nat
  | .add => 0x01 | .or => 0x09 | .adc => 0x11 | .sbb => 0x19 | .and => 0x21 | .sub => 0x29
  | .xor => 0x31 | .cmp => 0x39 | .test => 0x85

def aluRax : AluOp → Nat
  | .add => 0x05 | .or => 0x0D | .adc => 0x15 | .sbb => 0x1D | .and => 0x25 | .sub => 0x2D
  | .xor => 0x35 | .cmp => 0x3D | .test => 0xA9

/-- `op dst, src` of an ALU instruction, 64-bit (`W`) or 32-bit. -/
def alu (w : Bool) (op : AluOp) (d : Reg) : Src → Option (List Nat)
  | .reg s => legacy [] w [aluRm op] (reg s) (.reg (reg d))
  | .mem m => legacy [] w [if op == .test then 0x85 else aluRm op + 2] (reg d) (.mem m)
  | .imm v =>
    if op != .test && fitsI8 v.toInt then
      legacy [] w [0x83] (aluDigit op) (.reg (reg d)) [i8 v.toInt]
    else if d == .rax then
      some ((if w then [0x48] else []) ++ [aluRax op] ++ le 4 v.toNat)
    else legacy [] w [if op == .test then 0xF7 else 0x81] (aluDigit op) (.reg (reg d)) (le 4 v.toNat)

/-- "ROL" (`/0`), "ROR" (`/1`), "SHL" (`/4`), "SHR" (`/5`), "SAR" (`/7`) by an immediate: `D1 /digit` by
1, else `C1 /digit ib`. -/
def shift (w : Bool) (op : ShiftOp) (d : Reg) (n : Nat) : Option (List Nat) := do
  let digit := match op with | .rol => 0 | .ror => 1 | .shl => 4 | .shr => 5 | .sar => 7
  if n == 1 then legacy [] w [0xD1] digit (.reg (reg d))
  else legacy [] w [0xC1] digit (.reg (reg d)) (← ib n)

end Enc

open Enc

/-- `pp`, map and opcode of each two-operand SSE instruction (SDM Vol. 2,
by mnemonic: `66 0F 6F` MOVDQA, `66 0F FE` PADDD, …, `66 0F 38 00` PSHUFB,
`NP 0F 38 CC` SHA256MSG1, …). -/
def XBinOp.opc : XBinOp → Nat × Nat × Nat
  | .movdqa => (1, 1, 0x6F) | .paddd => (1, 1, 0xFE) | .pxor => (1, 1, 0xEF)
  | .por => (1, 1, 0xEB) | .punpckldq => (1, 1, 0x62) | .punpckhdq => (1, 1, 0x6A)
  | .punpcklqdq => (1, 1, 0x6C) | .punpckhqdq => (1, 1, 0x6D) | .pshufb => (1, 2, 0x00)
  | .sha256msg1 => (0, 2, 0xCC) | .sha256msg2 => (0, 2, 0xCD) | .sha1msg1 => (0, 2, 0xC9)
  | .sha1msg2 => (0, 2, 0xCA) | .sha1nexte => (0, 2, 0xC8) | .pand => (1, 1, 0xDB)
  | .pandn => (1, 1, 0xDF) | .paddq => (1, 1, 0xD4) | .psubq => (1, 1, 0xFB)
  | .pmuludq => (1, 1, 0xF4) | .paddw => (1, 1, 0xFD) | .psubw => (1, 1, 0xF9)
  | .psubd => (1, 1, 0xFA) | .pmullw => (1, 1, 0xD5) | .pmulhw => (1, 1, 0xE5)
  | .packssdw => (1, 1, 0x6B) | .punpcklwd => (1, 1, 0x61) | .punpckhwd => (1, 1, 0x69)
  | .pmaddwd => (1, 1, 0xF5) | .pmulhrsw => (1, 2, 0x0B) | .pcmpgtw => (1, 1, 0x65)
  | .packsswb => (1, 1, 0x63) | .aesenc => (1, 2, 0xDC) | .aesenclast => (1, 2, 0xDD)
  | .aesdec => (1, 2, 0xDE) | .aesdeclast => (1, 2, 0xDF) | .aesimc => (1, 2, 0xDB)
  | .pcmpeqd => (1, 1, 0x76) | .pmuldq => (1, 2, 0x28) | .pmulld => (1, 2, 0x40)
  | .pminud => (1, 2, 0x3B) | .paddb => (1, 1, 0xFC)
  | .pminub => (1, 1, 0xDA) | .pmaxub => (1, 1, 0xDE) | .pcmpeqb => (1, 1, 0x74)
  | .psadbw => (1, 1, 0xF6) | .packuswb => (1, 1, 0x67) | .psubusb => (1, 1, 0xD8)
  | .pmaddubsw => (1, 2, 0x04) | .psubb => (1, 1, 0xF8) | .pmaxud => (1, 2, 0x3F)

/-- The opcode and `/digit` of each shift by an immediate (`66 0F 71`, `72`,
`73`): "PSLLW/PSLLD/PSLLQ" (`/6`), "PSRLW/PSRLD/PSRLQ" (`/2`),
"PSRAW/PSRAD" (`/4`), "PSLLDQ" (`73 /7`), "PSRLDQ" (`73 /3`). -/
def XShiftOp.opc : XShiftOp → Nat × Nat
  | .psllw => (0x71, 6) | .psrlw => (0x71, 2) | .psraw => (0x71, 4)
  | .pslld => (0x72, 6) | .psrld => (0x72, 2) | .psrad => (0x72, 4)
  | .psllq => (0x73, 6) | .psrlq => (0x73, 2) | .pslldq => (0x73, 7) | .psrldq => (0x73, 3)

/-- `EVEX.W` of an EVEX shift: `W1` for the quadword shifts, `W0` for the
doubleword and word shifts ("VPSLLW/VPSRLW (EVEX versions, imm8)"
`66.0F.WIG 71`, "VPSLLQ/VPSRLQ (EVEX versions, imm8)" `66.0F.W1 73`,
"VPSLLD/VPSRLD/VPSRAD (EVEX versions, imm8)" `66.0F.W0 72`); its opcode and
`/digit` are those of the SSE shift it applies (`ZShiftOp.sse`). -/
def ZShiftOp.w : ZShiftOp → Bool
  | .vpsllq | .vpsrlq => true | .vpslld | .vpsrld | .vpsrad | .vpsllw | .vpsrlw => false

/-- The bytes of a legacy SSE instruction. -/
def XOp.encode : XOp → Option (List Nat)
  | .bin op d s => let (pp, map, o) := op.opc; sse pp map o (xreg d) (.reg (xreg s))
  | .shift op d n => let (o, digit) := op.opc; sse 1 1 o digit (.reg (xreg d)) [n.toNat]
  -- "PSHUFD" (`66 0F 70 /r ib`), "PALIGNR" (`66 0F 3A 0F /r ib`), "PBLENDW"
  -- (`66 0F 3A 0E /r ib`), "SHA256RNDS2" (`NP 0F 38 CB /r`), "SHA1RNDS4"
  -- (`NP 0F 3A CC /r ib`), "MOVQ" (`66 REX.W 0F 6E /r`), "AESKEYGENASSIST"
  -- (`66 0F 3A DF /r ib`), "PCLMULQDQ" (`66 0F 3A 44 /r ib`).
  | .pshufd d s o => sse 1 1 0x70 (xreg d) (.reg (xreg s)) [o.toNat]
  | .palignr d s n => sse 1 3 0x0F (xreg d) (.reg (xreg s)) [n.toNat]
  | .pblendw d s n => sse 1 3 0x0E (xreg d) (.reg (xreg s)) [n.toNat]
  | .sha256rnds2 d s => sse 0 2 0xCB (xreg d) (.reg (xreg s))
  | .sha1rnds4 d s n => sse 0 3 0xCC (xreg d) (.reg (xreg s)) [n.toNat]
  | .movq d r => sse 1 1 0x6E (xreg d) (.reg (reg r)) (w := true)
  | .aeskeygenassist d s n => sse 1 3 0xDF (xreg d) (.reg (xreg s)) [n.toNat]
  | .pclmulqdq d s n => sse 1 3 0x44 (xreg d) (.reg (xreg s)) [n.toNat]

/-- `pp`, map and opcode of each three-operand AVX instruction (the VEX
forms of `XBinOp.opc`'s: SDM Vol. 2, `VEX.128/256.66.0F.WIG FE /r` VPADDD,
…), and whether it is commutative (see the module docs). -/
def VBinOp.opc : VBinOp → Nat × Nat × Nat × Bool
  | .vpaddd => (1, 1, 0xFE, true) | .vpaddq => (1, 1, 0xD4, true) | .vpxor => (1, 1, 0xEF, true)
  | .vpor => (1, 1, 0xEB, true) | .vpand => (1, 1, 0xDB, true) | .vpandn => (1, 1, 0xDF, false)
  | .vpshufb => (1, 2, 0x00, false) | .vpmuludq => (1, 1, 0xF4, true)
  | .vpunpckldq => (1, 1, 0x62, false) | .vpunpckhdq => (1, 1, 0x6A, false)
  | .vpunpcklqdq => (1, 1, 0x6C, false) | .vpunpckhqdq => (1, 1, 0x6D, false)
  | .vpaddw => (1, 1, 0xFD, true) | .vpsubw => (1, 1, 0xF9, false)
  | .vpsubd => (1, 1, 0xFA, false) | .vpmullw => (1, 1, 0xD5, true)
  | .vpmulhw => (1, 1, 0xE5, true) | .vpackssdw => (1, 1, 0x6B, false)
  | .vpunpcklwd => (1, 1, 0x61, false) | .vpunpckhwd => (1, 1, 0x69, false)
  | .vpmaddwd => (1, 1, 0xF5, true) | .vpmulhrsw => (1, 2, 0x0B, false)
  | .vpcmpgtw => (1, 1, 0x65, false) | .vpacksswb => (1, 1, 0x63, false)
  | .vpsubq => (1, 1, 0xFB, false) | .vaesenc => (1, 2, 0xDC, false)
  | .vaesenclast => (1, 2, 0xDD, false) | .vaesdec => (1, 2, 0xDE, false)
  | .vaesdeclast => (1, 2, 0xDF, false) | .vpcmpeqd => (1, 1, 0x76, true)
  | .vpmuldq => (1, 2, 0x28, false) | .vpmulld => (1, 2, 0x40, false)
  | .vpminud => (1, 2, 0x3B, false) | .vpaddb => (1, 1, 0xFC, true)
  | .vpminub => (1, 1, 0xDA, true) | .vpmaxub => (1, 1, 0xDE, true)
  | .vpcmpeqb => (1, 1, 0x74, true) | .vpsadbw => (1, 1, 0xF6, true)
  | .vpackuswb => (1, 1, 0x67, false) | .vpsubusb => (1, 1, 0xD8, false)
  | .vpmaddubsw => (1, 2, 0x04, false)

/-- `op dst, src1, src2` of a VEX instruction of `pp`, `map` and opcode `o`
between registers 0–15, its sources swapped when it is commutative and that
fits the two-byte prefix (see the module docs). -/
def vexBin (pp map o : Nat) (comm : Bool) (l d a b : Nat) : Option (List Nat) :=
  if comm && map == 1 && a < 8 && 8 ≤ b then vex pp map false l b o d (.reg a)
  else vex pp map false l a o d (.reg b)

/-- `vmovq xmm1, xmm2` (`VEX.128.F3.0F.WIG 7E /r`, or its store form
`VEX.128.66.0F.WIG D6 /r` when only `xmm2` is one of 8–15, see the module
docs). -/
def vexMovq (d s : Nat) : Option (List Nat) :=
  if d < 8 && 8 ≤ s then vex 1 1 false 0 0 0xD6 s (.reg d) else vex 2 1 false 0 0 0x7E d (.reg s)

/-- The bytes of an AVX instruction: VEX, but `vpmadd52luq`, `vpmadd52huq`,
`vprold`, `vpternlogd` and `vprorq`, which have only EVEX forms in the
model (`Avx.lean`). -/
def VOp.encode : VOp → Option (List Nat)
  | .vbin op l d a b =>
    let (pp, map, o, comm) := op.opc; vexBin pp map o comm (len l) (xreg d) (xreg a) (xreg b)
  -- "PCLMULQDQ" (`VEX.66.0F3A.WIG 44 /r ib`).
  | .vpclmulqdq l d a b n => vex 1 3 false (len l) (xreg a) 0x44 (xreg d) (.reg (xreg b)) [n.toNat]
  -- "MOVDQA" (`VEX.66.0F.WIG 6F /r`, its store form `7F /r`).
  | .vmovdqa l d s =>
    if xreg d < 8 && 8 ≤ xreg s then vex 1 1 false (len l) 0 0x7F (xreg s) (.reg (xreg d))
    else vex 1 1 false (len l) 0 0x6F (xreg d) (.reg (xreg s))
  -- The shifts by an immediate (`VEX.66.0F.WIG 71`/`72`/`73 /digit ib`,
  -- `vvvv` the destination).
  | .vshift op l d s n =>
    let (o, digit) := op.opc; vex 1 1 false (len l) (xreg d) o digit (.reg (xreg s)) [n.toNat]
  -- "PSHUFD" (`VEX.66.0F.WIG 70 /r ib`), "PALIGNR" (`VEX.66.0F3A.WIG 0F /r
  -- ib`), "VPBLENDD" (`VEX.66.0F3A.W0 02 /r ib`), "PBLENDW" (`VEX.66.0F3A.WIG
  -- 0E /r ib`).
  | .vpshufd l d s o => vex 1 1 false (len l) 0 0x70 (xreg d) (.reg (xreg s)) [o.toNat]
  | .vpalignr l d a b n => vex 1 3 false (len l) (xreg a) 0x0F (xreg d) (.reg (xreg b)) [n.toNat]
  | .vpblendd l d a b n => vex 1 3 false (len l) (xreg a) 0x02 (xreg d) (.reg (xreg b)) [n.toNat]
  | .vpblendw l d a b n => vex 1 3 false (len l) (xreg a) 0x0E (xreg d) (.reg (xreg b)) [n.toNat]
  -- "PBLENDVB" (`VEX.66.0F3A.W0 4C /r /is4`, the mask register in the
  -- immediate's bits 7:4).
  | .vpblendvb l d a b m =>
    vex 1 3 false (len l) (xreg a) 0x4C (xreg d) (.reg (xreg b)) [xreg m * 2 ^ 4]
  -- "VPSLLVD/VPSLLVQ" (`VEX.66.0F38.W0`/`W1 47 /r`), "VPSRLVD/VPSRLVQ"
  -- (`VEX.66.0F38.W0`/`W1 45 /r`).
  | .vvar op l d a b =>
    let (o, w) := match op with
      | .vpsllvd => (0x47, false) | .vpsllvq => (0x47, true)
      | .vpsrlvd => (0x45, false) | .vpsrlvq => (0x45, true)
    vex 1 2 w (len l) (xreg a) o (xreg d) (.reg (xreg b))
  -- "VPBROADCAST" (`VEX.66.0F38.W0 78 /r`, `58 /r`, `59 /r`).
  | .vpbroadcastb l d s => vex 1 2 false (len l) 0 0x78 (xreg d) (.reg (xreg s))
  | .vpbroadcastd l d s => vex 1 2 false (len l) 0 0x58 (xreg d) (.reg (xreg s))
  | .vpbroadcastq l d s => vex 1 2 false (len l) 0 0x59 (xreg d) (.reg (xreg s))
  -- "VPERMQ" (`VEX.256.66.0F3A.W1 00 /r ib`), "VPERMD" (`VEX.256.66.0F38.W0
  -- 36 /r`), "VPERM2I128" (`VEX.256.66.0F3A.W0 46 /r ib`), "VINSERTI128"
  -- (`VEX.256.66.0F3A.W0 38 /r ib`), "VEXTRACTI128" (`VEX.256.66.0F3A.W0 39
  -- /r ib`, the destination in `r/m`), "MOVD/MOVQ" (`VEX.128.66.0F.W0`/`W1 6E /r`),
  -- "VZEROUPPER" (`VEX.128.0F.WIG 77`).
  | .vpermq d s o => vex 1 3 true 1 0 0x00 (xreg d) (.reg (xreg s)) [o.toNat]
  | .vpermd d i s => vex 1 2 false 1 (xreg i) 0x36 (xreg d) (.reg (xreg s))
  | .vperm2i128 d a b n => vex 1 3 false 1 (xreg a) 0x46 (xreg d) (.reg (xreg b)) [n.toNat]
  | .vinserti128 d a b n => vex 1 3 false 1 (xreg a) 0x38 (xreg d) (.reg (xreg b)) [n.toNat]
  | .vextracti128 d s n => vex 1 3 false 1 0 0x39 (xreg s) (.reg (xreg d)) [n.toNat]
  | .vmovd d r => vex 1 1 false 0 0 0x6E (xreg d) (.reg (reg r))
  | .vmovq d r => vex 1 1 true 0 0 0x6E (xreg d) (.reg (reg r))
  | .vzeroupper => some [0xC5, 0xF8, 0x77]
  -- "VSHA512RNDS2" (`VEX.256.F2.0F38.W0 CB /r`), "VSHA512MSG1" (`CC /r`),
  -- "VSHA512MSG2" (`CD /r`).
  | .vsha512rnds2 d a b => vex 3 2 false 1 (xreg a) 0xCB (xreg d) (.reg (xreg b))
  | .vsha512msg1 d s => vex 3 2 false 1 0 0xCC (xreg d) (.reg (xreg s))
  | .vsha512msg2 d s => vex 3 2 false 1 0 0xCD (xreg d) (.reg (xreg s))
  -- "VPMADD52LUQ" (`EVEX.66.0F38.W1 B4 /r`), "VPMADD52HUQ" (`B5 /r`),
  -- "VPROLD" (`EVEX.66.0F.W0 72 /1 ib`, `vvvv` the destination),
  -- "VPTERNLOGD" (`EVEX.66.0F3A.W0 25 /r ib`), "VPRORQ" (`EVEX.66.0F.W1 72
  -- /0 ib`).
  | .vpmadd52luq l d a b => evex 1 2 true (len l) (xreg a) 0xB4 (xreg d) (.reg (xreg b))
  | .vpmadd52huq l d a b => evex 1 2 true (len l) (xreg a) 0xB5 (xreg d) (.reg (xreg b))
  | .vprold l d s n => evex 1 1 false (len l) (xreg d) 0x72 1 (.reg (xreg s)) (imm := [n.toNat])
  | .vpternlogd l d a b n =>
    evex 1 3 false (len l) (xreg a) 0x25 (xreg d) (.reg (xreg b)) (imm := [n.toNat])
  | .vprorq l d s n => evex 1 1 true (len l) (xreg d) 0x72 0 (.reg (xreg s)) (imm := [n.toNat])

/-- Map, opcode and `W` of each `EVEX.512.66` instruction of `ZBinOp`
(SDM Vol. 2: `0F.W0 FE` VPADDD, `0F.W0 EF` VPXORD, `0F.W0 62`/`6A`
VPUNPCKLDQ/VPUNPCKHDQ, `0F.W1 6C`/`6D` VPUNPCKLQDQ/VPUNPCKHQDQ, `0F.W1 D4`
VPADDQ, `0F.W1 F4` VPMULUDQ, `0F.W1 DB` VPANDQ, `0F.W1 EB` VPORQ, `0F.W1
DF` VPANDNQ, `0F38.WIG DC`–`DF` VAESENC, VAESENCLAST, VAESDEC,
VAESDECLAST, `0F38.WIG 00` VPSHUFB, `0F.W1 FB` VPSUBQ, `0F38.W1 28` VPMULDQ,
`0F38.W0 40` VPMULLD, `0F.W0 FA` VPSUBD, `0F38.W0 3B` VPMINUD, `0F.WIG FD` VPADDW, `0F.WIG F9`
VPSUBW, `0F.WIG D5` VPMULLW, `0F.WIG E5` VPMULHW, `0F.WIG F5` VPMADDWD,
`0F.WIG FC` VPADDB, `0F.W0 6B` VPACKSSDW). -/
def ZBinOp.opc : ZBinOp → Nat × Nat × Bool
  | .vpaddd => (1, 0xFE, false) | .vpxord => (1, 0xEF, false)
  | .vpunpckldq => (1, 0x62, false) | .vpunpckhdq => (1, 0x6A, false)
  | .vpunpcklqdq => (1, 0x6C, true) | .vpunpckhqdq => (1, 0x6D, true)
  | .vpaddq => (1, 0xD4, true) | .vpmuludq => (1, 0xF4, true) | .vpandq => (1, 0xDB, true)
  | .vporq => (1, 0xEB, true) | .vpandnq => (1, 0xDF, true)
  | .vaesenc => (2, 0xDC, false) | .vaesenclast => (2, 0xDD, false)
  | .vaesdec => (2, 0xDE, false) | .vaesdeclast => (2, 0xDF, false)
  | .vpshufb => (2, 0x00, false) | .vpsubq => (1, 0xFB, true)
  | .vpmuldq => (2, 0x28, true) | .vpmulld => (2, 0x40, false) | .vpsubd => (1, 0xFA, false)
  | .vpminud => (2, 0x3B, false)
  | .vpaddw => (1, 0xFD, false) | .vpsubw => (1, 0xF9, false) | .vpmullw => (1, 0xD5, false)
  | .vpmulhw => (1, 0xE5, false) | .vpmaddwd => (1, 0xF5, false)
  | .vpaddb => (1, 0xFC, false) | .vpackssdw => (1, 0x6B, false)

/-- The bytes of an `EVEX.512` instruction between registers. -/
def ZOp.encode : ZOp → Option (List Nat)
  | .zbin op d a b => let (map, o, w) := op.opc; evex 1 map w 2 (xreg a) o (xreg d) (.reg (xreg b))
  -- `ZKeyOp`: `0F.W0 EF` VPXORD, `0F38.WIG DC`/`DD` VAESENC/VAESENCLAST,
  -- `0F.W0 FE` VPADDD.
  | .zbinH op d a b =>
    let (map, o) := match op with
      | .vpxord => (1, 0xEF) | .vaesenc => (2, 0xDC) | .vaesenclast => (2, 0xDD)
      | .vpaddd => (1, 0xFE)
    evex 1 map false 2 (xreg a) o (xreg d) (.reg (hreg b))
  -- "PCLMULQDQ" (`EVEX.512.66.0F3A.WIG 44 /r ib`), "VPROLD" (`0F.W0 72 /1
  -- ib`), "PSHUFD" (`0F.W0 70 /r ib`), "VSHUFI32X4" (`0F3A.W0 43 /r ib`),
  -- "PSLLQ"/"PSRLQ" (`0F.W1 73 /6`, `/2 ib`), "PSLLD"/"PSRLD"/"PSRAD" (`0F.W0 72
  -- /6`, `/2`, `/4 ib`), "PSLLDQ"/"PSRLDQ" (`0F.WIG 73
  -- /7`, `/3 ib`), "VPBROADCASTQ" (`0F38.W1 59 /r`), "VMOVDQA64" (`0F.W1 6F
  -- /r`), "VPTERNLOGD" (`0F3A.W0 25 /r ib`), "VPRORQ" (`0F.W1 72 /0 ib`),
  -- "VPERMQ" (`0F3A.W1 00 /r ib`), "VPMADD52LUQ"/"VPMADD52HUQ" (`0F38.W1
  -- B4`/`B5 /r`).
  | .vpclmulqdq d a b n => evex 1 3 false 2 (xreg a) 0x44 (xreg d) (.reg (xreg b)) (imm := [n.toNat])
  | .vprold d s n => evex 1 1 false 2 (xreg d) 0x72 1 (.reg (xreg s)) (imm := [n.toNat])
  | .vpshufd d s o => evex 1 1 false 2 0 0x70 (xreg d) (.reg (xreg s)) (imm := [o.toNat])
  | .vshufi32x4 d a b n => evex 1 3 false 2 (xreg a) 0x43 (xreg d) (.reg (xreg b)) (imm := [n.toNat])
  | .vshift op d s n =>
    let (o, digit) := op.sse.opc
    evex 1 1 op.w 2 (xreg d) o digit (.reg (xreg s)) (imm := [n.toNat])
  | .vpslldq d s n => evex 1 1 false 2 (xreg d) 0x73 7 (.reg (xreg s)) (imm := [n.toNat])
  | .vpsrldq d s n => evex 1 1 false 2 (xreg d) 0x73 3 (.reg (xreg s)) (imm := [n.toNat])
  | .vpbroadcastq d s => evex 1 2 true 2 0 0x59 (xreg d) (.reg (xreg s))
  | .vmovdqa64 d s => evex 1 1 true 2 0 0x6F (xreg d) (.reg (xreg s))
  | .vpternlogd d a b n => evex 1 3 false 2 (xreg a) 0x25 (xreg d) (.reg (xreg b)) (imm := [n.toNat])
  | .vprorq d s n => evex 1 1 true 2 (xreg d) 0x72 0 (.reg (xreg s)) (imm := [n.toNat])
  | .vpermq d s o => evex 1 3 true 2 0 0x00 (xreg d) (.reg (xreg s)) (imm := [o.toNat])
  | .vpmadd52 hi d a b => evex 1 2 true 2 (xreg a) (if hi then 0xB5 else 0xB4) (xreg d) (.reg (xreg b))
  -- "VPERMB/VPERMW/VPERMD/VPERMQ" (`EVEX.512.66.0F38.W1 8D /r`: `zmm1` in
  -- `reg`, the indices `zmm2` in `vvvv`, `zmm3` in `r/m`), "VPSRLVW"
  -- (`EVEX.512.66.0F38.W1 10 /r`), and "VEXTRACTI32x4"
  -- (`EVEX.512.66.0F3A.W0 39 /r ib`: the source `zmm2` in `reg`, the
  -- destination `xmm1` in `r/m`).
  | .vpermw d a b => evex 1 2 true 2 (xreg a) 0x8D (xreg d) (.reg (xreg b))
  | .vpsrlvw d a b => evex 1 2 true 2 (xreg a) 0x10 (xreg d) (.reg (xreg b))
  | .vpermqv d a b => evex 1 2 true 2 (xreg a) 0x36 (xreg d) (.reg (xreg b))
  | .vprolvq d a b => evex 1 2 true 2 (xreg a) 0x15 (xreg d) (.reg (xreg b))
  -- "VPERMT2W/VPERMT2D/…" (`EVEX.512.66.0F38.W0 7E /r`: `zmm1` in `reg`, the
  -- indices `zmm2` in `vvvv`, `zmm3` in `r/m`).
  | .vpermt2d d a b => evex 1 2 false 2 (xreg a) 0x7E (xreg d) (.reg (xreg b))
  | .vextracti32x4 d s n => evex 1 3 false 2 0 0x39 (xreg s) (.reg (xreg d)) (imm := [n.toNat])

/-- Whether a register of `Evex.lean` is one of `xmm0`–`xmm15`. -/
def VReg.isLo : VReg → Bool
  | .lo _ => true
  | .hi _ => false

/-- Map, opcode and `W` of each `EVEX.66` instruction of `EBinOp`, at every
vector length (SDM Vol. 2: `0F.W1 D4` VPADDQ, `0F.W1 FB` VPSUBQ, `0F.W1 EF`
VPXORQ, `0F.W1 DB` VPANDQ, `0F.W1 EB` VPORQ, `0F38.WIG 00` VPSHUFB, `0F.WIG FC`
VPADDB, `0F.WIG FD` VPADDW, `0F.WIG F8` VPSUBB, `0F.WIG D8` VPSUBUSB, `0F.W0
DB` VPANDD, `0F.W0 DF` VPANDND, `0F.W0 EF` VPXORD, `0F.W0 EB` VPORD, `0F38.W0
3F` VPMAXUD, `0F.WIG DE` VPMAXUB, `0F.WIG F6` VPSADBW, `0F38.WIG 04`
VPMADDUBSW, `0F.WIG F5` VPMADDWD). -/
def EBinOp.opc : EBinOp → Nat × Nat × Bool
  | .vpaddq => (1, 0xD4, true) | .vpsubq => (1, 0xFB, true) | .vpxorq => (1, 0xEF, true)
  | .vpandq => (1, 0xDB, true) | .vporq => (1, 0xEB, true) | .vpshufb => (2, 0x00, false)
  | .vpaddb => (1, 0xFC, false) | .vpaddw => (1, 0xFD, false)
  | .vpsubb => (1, 0xF8, false) | .vpsubusb => (1, 0xD8, false)
  | .vpandd => (1, 0xDB, false) | .vpandnd => (1, 0xDF, false) | .vpxord => (1, 0xEF, false)
  | .vpord => (1, 0xEB, false) | .vpmaxud => (2, 0x3F, false)
  | .vpmaxub => (1, 0xDE, false) | .vpsadbw => (1, 0xF6, false) | .vpmaddubsw => (2, 0x04, false)
  | .vpmaddwd => (1, 0xF5, false)

/-- Whether an instruction of `EBinOp` that has a VEX form of the same name,
map and opcode (`VEX.66.<map>.WIG <opcode> /r`) is commutative; `none` for
VPXORQ, VPANDQ, VPORQ, VPANDD, VPANDND, VPXORD and VPORD, which only EVEX
has. -/
def EBinOp.vex : EBinOp → Option Bool
  | .vpaddq | .vpaddb | .vpaddw | .vpmaxub | .vpsadbw | .vpmaddwd => some true
  | .vpsubq | .vpshufb | .vpsubb | .vpsubusb | .vpmaxud | .vpmaddubsw => some false
  | .vpxorq | .vpandq | .vporq | .vpandd | .vpandnd | .vpxord | .vpord => none

/-- The bytes of `vop dst, src1, src2` with vector length `ll` (`EVEX.L'L`):
with VEX, which has no 512-bit form, if all three registers are in
`xmm0`–`xmm15` and it has a VEX form. -/
def EBinOp.encode (op : EBinOp) (ll : Nat) (d a b : VReg) : Option (List Nat) :=
  let (mm, o, w) := op.opc
  let evexForm := evex 1 mm w ll (vreg a) o (vreg d) (.reg (vreg b))
  match op.vex with
  | some comm =>
    if ll < 2 && d.isLo && a.isLo && b.isLo then vexBin 1 mm o comm ll (vreg d) (vreg a) (vreg b) else evexForm
  | none => evexForm

/-- The bytes of an instruction of `Evex.lean`: with VEX if all its
registers are in `xmm0`–`xmm15` and it has a VEX form (see the module
docs), else with EVEX (`EVEX.256`, `EVEX.128` for `vmovq`). -/
def EOp.encode : EOp → Option (List Nat)
  | .bin op d a b => op.encode 1 d a b
  -- "PSLLQ"/"PSRLQ" (`VEX.256.66.0F.WIG 73 /6`, `/2 ib`; `EVEX.256.66.0F.W1`),
  -- "PSLLD"/"PSRLD"/"PSRAD" (`VEX.256.66.0F.WIG 72 /6`, `/2`, `/4 ib`; `EVEX.256.66.0F.W0`).
  | .shift op d s n =>
    let (o, digit) := op.sse.opc
    if d.isLo && s.isLo then vex 1 1 false 1 (vreg d) o digit (.reg (vreg s)) [n.toNat]
    else evex 1 1 op.w 1 (vreg d) o digit (.reg (vreg s)) (imm := [n.toNat])
  -- "VPERMQ" (`VEX.256.66.0F3A.W1 00 /r ib`, `EVEX.256.66.0F3A.W1`).
  | .vpermq d s o =>
    if d.isLo && s.isLo then vex 1 3 true 1 0 0x00 (vreg d) (.reg (vreg s)) [o.toNat]
    else evex 1 3 true 1 0 0x00 (vreg d) (.reg (vreg s)) (imm := [o.toNat])
  -- "VALIGNQ" (`EVEX.256.66.0F3A.W1 03 /r ib`).
  | .valignq d a b n => evex 1 3 true 1 (vreg a) 0x03 (vreg d) (.reg (vreg b)) (imm := [n.toNat])
  -- "VPBROADCASTQ" (`VEX.256.66.0F38.W0 59 /r`, `EVEX.256.66.0F38.W1`).
  | .vpbroadcastq d s =>
    if d.isLo && s.isLo then vex 1 2 false 1 0 0x59 (vreg d) (.reg (vreg s))
    else evex 1 2 true 1 0 0x59 (vreg d) (.reg (vreg s))
  -- "MOVQ" (`VEX.128.66.0F.W1 6E /r`, `EVEX.128.66.0F.W1 6E /r`; between
  -- registers `VEX.128.F3.0F.WIG 7E /r`, `EVEX.128.F3.0F.W1 7E /r`).
  | .vmovq d r =>
    if d.isLo then vex 1 1 true 0 0 0x6E (vreg d) (.reg (reg r))
    else evex 1 1 true 0 0 0x6E (vreg d) (.reg (reg r))
  | .vmovqx d s =>
    if d.isLo && s.isLo then vexMovq (vreg d) (vreg s)
    else evex 2 1 true 0 0 0x7E (vreg d) (.reg (vreg s))
  -- "VPMADD52LUQ"/"VPMADD52HUQ" (`EVEX.256.66.0F38.W1 B4`/`B5 /r`),
  -- "VPTERNLOGQ" (`EVEX.256.66.0F3A.W1 25 /r ib`), "VPRORQ"
  -- (`EVEX.256.66.0F.W1 72 /0 ib`).
  | .vpmadd52 hi d a b => evex 1 2 true 1 (vreg a) (if hi then 0xB5 else 0xB4) (vreg d) (.reg (vreg b))
  | .vpternlogq d a b n => evex 1 3 true 1 (vreg a) 0x25 (vreg d) (.reg (vreg b)) (imm := [n.toNat])
  | .vprorq d s n => evex 1 1 true 1 (vreg d) 0x72 0 (.reg (vreg s)) (imm := [n.toNat])
  -- "VPSRAQ" (`EVEX.256.66.0F.W1 72 /4 ib`), "VMOVDQA64"
  -- (`EVEX.256.66.0F.W1 6F /r`).
  | .vpsraq d s n => evex 1 1 true 1 (vreg d) 0x72 4 (.reg (vreg s)) (imm := [n.toNat])
  | .vmovdqa64 d s => evex 1 1 true 1 0 0x6F (vreg d) (.reg (vreg s))
  -- The 128-bit forms of `bin` and `shift`, "VPTERNLOGD"
  -- (`EVEX.128.66.0F3A.W0 25 /r ib`), and "VEXTRACTI32x4"
  -- (`EVEX.256.66.0F3A.W0 39 /r ib`: the source in `reg`, the destination in
  -- `r/m`).
  | .xbin op d a b => op.encode 0 d a b
  | .xshift op d s n =>
    let (o, digit) := op.sse.opc
    if d.isLo && s.isLo then vex 1 1 false 0 (vreg d) o digit (.reg (vreg s)) [n.toNat]
    else evex 1 1 op.w 0 (vreg d) o digit (.reg (vreg s)) (imm := [n.toNat])
  | .xternlogd d a b n => evex 1 3 false 0 (vreg a) 0x25 (vreg d) (.reg (vreg b)) (imm := [n.toNat])
  | .vextracti32x4 d s n => evex 1 3 false 1 0 0x39 (vreg s) (.reg (vreg d)) (imm := [n.toNat])

/-- The bytes of an `EVEX.512` instruction (`EVEX.L'L = 10`). -/
def E5Op.encode : E5Op → Option (List Nat)
  | .bin op d a b => op.encode 2 d a b
  -- "PSLLQ"/"PSRLQ" (`EVEX.512.66.0F.W1 73 /6`, `/2 ib`), "PSLLD"/"PSRLD"/"PSRAD"
  -- (`EVEX.512.66.0F.W0 72 /6`, `/2`, `/4 ib`).
  | .shift op d s n =>
    let (o, digit) := op.sse.opc
    evex 1 1 op.w 2 (vreg d) o digit (.reg (vreg s)) (imm := [n.toNat])
  -- "VPERMQ" (`EVEX.512.66.0F3A.W1 00 /r ib`).
  | .vpermq d s o => evex 1 3 true 2 0 0x00 (vreg d) (.reg (vreg s)) (imm := [o.toNat])
  -- "VPMADD52LUQ"/"VPMADD52HUQ" (`EVEX.512.66.0F38.W1 B4`/`B5 /r`).
  | .vpmadd52 hi d a b => evex 1 2 true 2 (vreg a) (if hi then 0xB5 else 0xB4) (vreg d) (.reg (vreg b))
  -- "VINSERTI64X4" (`EVEX.512.66.0F3A.W1 3A /r ib`).
  | .vinserti64x4 d a b n => evex 1 3 true 2 (vreg a) 0x3A (vreg d) (.reg (vreg b)) (imm := [n.toNat])
  -- "VPTERNLOGQ" (`EVEX.512.66.0F3A.W1 25 /r ib`), "VPRORQ"
  -- (`EVEX.512.66.0F.W1 72 /0 ib`).
  | .vpternlogq d a b n => evex 1 3 true 2 (vreg a) 0x25 (vreg d) (.reg (vreg b)) (imm := [n.toNat])
  | .vprorq d s n => evex 1 1 true 2 (vreg d) 0x72 0 (.reg (vreg s)) (imm := [n.toNat])
  -- "PSRAQ" (`EVEX.512.66.0F.W1 72 /4 ib`), "MOVDQA" (`EVEX.512.66.0F.W1 6F
  -- /r`, VMOVDQA64).
  | .vpsraq d s n => evex 1 1 true 2 (vreg d) 0x72 4 (.reg (vreg s)) (imm := [n.toNat])
  | .vmovdqa64 d s => evex 1 1 true 2 0 0x6F (vreg d) (.reg (vreg s))
  -- `E5DOp`: see `ZBinOp.opc`. "VPERMT2D" (`EVEX.512.66.0F38.W0 7E /r`).
  | .dbin op d a b => let (map, o, w) := op.zbin.opc; evex 1 map w 2 (vreg a) o (vreg d) (.reg (vreg b))
  | .vpermt2d d a b => evex 1 2 false 2 (vreg a) 0x7E (vreg d) (.reg (vreg b))
  -- "VPSLLVD"/"VPSLLVQ" (`EVEX.512.66.0F38.W0`/`W1 47 /r`),
  -- "VPSRLVD"/"VPSRLVQ" (`45 /r`), "VALIGND"/"VALIGNQ" (`EVEX.512.66.0F3A.W0`/
  -- `W1 03 /r ib`), "VPTERNLOGD" (`EVEX.512.66.0F3A.W0 25 /r ib`), "VPERMD"
  -- (`EVEX.512.66.0F38.W0 36 /r`, the indices in `vvvv`), "VPERMI2D"
  -- (`EVEX.512.66.0F38.W0 76 /r`).
  | .vvar op d a b =>
    let (o, w) := match op with
      | .vpsllvd => (0x47, false) | .vpsllvq => (0x47, true)
      | .vpsrlvd => (0x45, false) | .vpsrlvq => (0x45, true)
    evex 1 2 w 2 (vreg a) o (vreg d) (.reg (vreg b))
  | .valignd d a b n => evex 1 3 false 2 (vreg a) 0x03 (vreg d) (.reg (vreg b)) (imm := [n.toNat])
  | .valignq d a b n => evex 1 3 true 2 (vreg a) 0x03 (vreg d) (.reg (vreg b)) (imm := [n.toNat])
  | .vpternlogd d a b n => evex 1 3 false 2 (vreg a) 0x25 (vreg d) (.reg (vreg b)) (imm := [n.toNat])
  | .vpermd d i s => evex 1 2 false 2 (vreg i) 0x36 (vreg d) (.reg (vreg s))
  | .vpermi2d d a b => evex 1 2 false 2 (vreg a) 0x76 (vreg d) (.reg (vreg b))
  | .vprolvq d a b => evex 1 2 true 2 (vreg a) 0x15 (vreg d) (.reg (vreg b))
  | .vpermqv d a b => evex 1 2 true 2 (vreg a) 0x36 (vreg d) (.reg (vreg b))
  | .vpermi2q d a b => evex 1 2 true 2 (vreg a) 0x76 (vreg d) (.reg (vreg b))
  -- "PMOVZX" (`EVEX.512.66.0F38.WIG 31 /r` VPMOVZXBD, `30 /r` VPMOVZXBW),
  -- "VEXTRACTI32x4"/"VEXTRACTI64x4" (`EVEX.512.66.0F3A.W0 39 /r ib`, `W1 3B /r
  -- ib`: the source in `reg`, the destination in `r/m`), "GF2P8AFFINEQB"
  -- (`EVEX.512.66.0F3A.W1 CE /r ib`), "VPBROADCASTB/W/D/Q" from a
  -- general-purpose register (`EVEX.512.66.0F38.W0 7A`, `7B`, `7C /r`, `W1 7C
  -- /r`).
  | .vpmovzxbd d s => evex 1 2 false 2 0 0x31 (vreg d) (.reg (vreg s))
  | .vpmovzxbw d s => evex 1 2 false 2 0 0x30 (vreg d) (.reg (vreg s))
  | .vextracti32x4 d s n => evex 1 3 false 2 0 0x39 (vreg s) (.reg (vreg d)) (imm := [n.toNat])
  | .vextracti64x4 d s n => evex 1 3 true 2 0 0x3B (vreg s) (.reg (vreg d)) (imm := [n.toNat])
  | .vgf2p8affineqb d a b n => evex 1 3 true 2 (vreg a) 0xCE (vreg d) (.reg (vreg b)) (imm := [n.toNat])
  | .vpbroadcastr z d r =>
    let (o, w) := match z with | .b => (0x7A, false) | .w => (0x7B, false) | .d => (0x7C, false) | .q => (0x7C, true)
    evex 1 2 w 2 0 o (vreg d) (.reg (reg r))

/-- The bytes of an instruction of `EPubOp`, all of `EVEX.66.0F38`: "VPERMB"
(`W0 8D /r`), "VPERMI2B" (`W0 75 /r`), "PMAXSD" (`W0 3D /r`), "VPMULTISHIFTQB"
(`W1 83 /r`), "VPOPCNT" (VPOPCNTB, `W0 54 /r`), "VPEXPANDB" (`W0 62 /r`) and
"VPCOMPRESSB" (`W0 63 /r`, the destination in `r/m`). -/
def EPubOp.encode (op : EPubOp) (d : VReg) : Option (List Nat) :=
  match op with
  | .vpermb a b => evex 1 2 false 2 (vreg a) 0x8D (vreg d) (.reg (vreg b))
  | .ypermb a b => evex 1 2 false 1 (vreg a) 0x8D (vreg d) (.reg (vreg b))
  | .xpermb a b => evex 1 2 false 0 (vreg a) 0x8D (vreg d) (.reg (vreg b))
  | .vpermi2b a b => evex 1 2 false 2 (vreg a) 0x75 (vreg d) (.reg (vreg b))
  | .vpmaxsd a b => evex 1 2 false 2 (vreg a) 0x3D (vreg d) (.reg (vreg b))
  | .vpmultishiftqb a b => evex 1 2 true 2 (vreg a) 0x83 (vreg d) (.reg (vreg b))
  | .vpopcntb a => evex 1 2 false 2 0 0x54 (vreg d) (.reg (vreg a))
  | .vpexpandb k a => evex 1 2 false 2 0 0x62 (vreg d) (.reg (vreg a)) (aaa := kNum k)
  | .vpcompressb k a => evex 1 2 false 2 0 0x63 (vreg a) (.reg (vreg d)) (aaa := kNum k)

/-- The bytes of an instruction of `EPubLoadOp`: "VPERMB" (Full Mem: `N = 32`)
and "VPEXPANDB" (Tuple1 Scalar: "the compressed displacement assumes a
pre-scaling (N) corresponding to the size of one single element", `N = 1`). -/
def EPubLoadOp.encode (op : EPubLoadOp) (d : VReg) (m : MemOp) : Option (List Nat) :=
  match op with
  | .ypermb a => evex 1 2 false 1 (vreg a) 0x8D (vreg d) (.mem m) 32
  | .vpexpandb k => evex 1 2 false 2 0 0x62 (vreg d) (.mem m) 1 (aaa := kNum k) (z := true)

/-- Prefix, map, opcode and immediate of the `EVEX.512` compares of bytes (SDM
Vol. 2: `66.0F38.W0 26` VPTESTMB, `F3.0F38.W0 26` VPTESTNMB, `66.0F.WIG 74`
VPCMPEQB, `66.0F3A.W0 3E ib` VPCMPUB, the predicate 5 or 6). -/
def KCmpOp.opc : KCmpOp → Nat × Nat × Nat × List Nat
  | .vptestmb => (1, 2, 0x26, []) | .vptestnmb => (2, 2, 0x26, []) | .vpcmpeqb => (1, 1, 0x74, [])
  | .vpcmpubNlt => (1, 3, 0x3E, [5]) | .vpcmpubNle => (1, 3, 0x3E, [6])

/-- The bytes of a compare into `d` (`ModRM.reg`) under `m` (`aaa`), its second
source `rm` (Full Mem: `N = 64`). -/
def KCmpOp.encode (op : KCmpOp) (d m : KReg) (a : VReg) (rm : RM) : Option (List Nat) :=
  let (pp, mm, o, imm) := op.opc
  evex pp mm false 2 (vreg a) o (kNum d) rm 64 (imm := imm) (aaa := kNum m)

/-- The bytes of an instruction of `KOp`: "KMOVQ" (`VEX.L0.F2.0F.W1 92 /r`),
"KNOTQ" (`VEX.L0.0F.W1 44 /r`), "KANDNQ", "KORQ" and "KXORQ" (`VEX.L1.0F.W1 42`,
`45`, `47 /r`: `k1` in `reg`, `k2` in `vvvv`, `k3` in `r/m`), "KSHIFTRQ"
(`VEX.L0.66.0F3A.W1 31 /r ib`), "VPMOVB2M" (`EVEX.512.F3.0F38.W0 29 /r`). -/
def KOp.encode : KOp → Option (List Nat)
  | .kmovq d r => vex 3 1 true 0 0 0x92 (kNum d) (.reg (reg r))
  | .knotq d k => vex 0 1 true 0 0 0x44 (kNum d) (.reg (kNum k))
  | .kbin op d a b =>
    let o := match op with | .kandnq => 0x42 | .korq => 0x45 | .kxorq => 0x47
    vex 0 1 true 1 (kNum a) o (kNum d) (.reg (kNum b))
  | .kshiftrq d k n => vex 1 3 true 0 0 0x31 (kNum d) (.reg (kNum k)) [n.toNat]
  | .vpmovb2m d r => evex 2 2 false 2 0 0x29 (kNum d) (.reg (vreg r))
  | .cmp op d m a b => op.encode d m a (.reg (vreg b))

/-- The bytes of a masked instruction: "VMOVDQA32" (`EVEX.512.66.0F.W0 6F /r`),
"VMOVDQU8" (`EVEX.512.F2.0F.W0 6F /r`), the opcodes of `EBinOp.opc`, "VPBLENDMB"
(`EVEX.512.66.0F38.W0 66 /r`), with `aaa` and `z`. -/
def EKOp.encode (op : EKOp) (d : VReg) (k : KReg) (z : Bool) : Option (List Nat) :=
  match op with
  | .vmovdqa32 r => evex 1 1 false 2 0 0x6F (vreg d) (.reg (vreg r)) (aaa := kNum k) (z := z)
  | .vmovdqu8 r => evex 3 1 false 2 0 0x6F (vreg d) (.reg (vreg r)) (aaa := kNum k) (z := z)
  | .bin op a b =>
    let (mm, o, w) := op.opc
    evex 1 mm w 2 (vreg a) o (vreg d) (.reg (vreg b)) (aaa := kNum k) (z := z)
  | .vpblendmb a b => evex 1 2 false 2 (vreg a) 0x66 (vreg d) (.reg (vreg b)) (aaa := kNum k) (z := z)
  | .vpblendmq a b => evex 1 2 true 2 (vreg a) 0x64 (vreg d) (.reg (vreg b)) (aaa := kNum k) (z := z)

/-- The bytes of an instruction of `EMemOp`: "VMOVDQU32" (`EVEX.512.F3.0F.W0 6F
/r`), "VMOVDQA64" (`EVEX.512.66.0F.W1 6F /r`) and "VMOVDQU64"
(`EVEX.128.F3.0F.W1 6F /r`), Full Mem; "VBROADCASTI32X4" (`EVEX.512.66.0F38.W0
5A /r`, Tuple4), "VPBROADCASTD" and "VPBROADCASTQ" (`W0 58 /r`, `W1 59 /r`,
Tuple1 Scalar), "VPMOVZXBQ" (`EVEX.512.66.0F38.WIG 32 /r`, Eighth Mem), the
opcodes of `EBinOp.opc` and `ZBinOp.opc` (Full, or Full Mem), and "VPTERNLOGD" (`66.0F3A.W0 25 /r
ib`, `b = 1`): `N` is always the bytes loaded. `xbin` has VEX's bytes if both
registers are in `xmm0`–`xmm15` and it has a VEX form, as `EBinOp.encode`. -/
def EMemOp.encode (op : EMemOp) (d : VReg) (m : MemOp) : Option (List Nat) :=
  let n := op.bytes
  match op with
  | .vmovdqu32 => evex 2 1 false 2 0 0x6F (vreg d) (.mem m) n
  | .vmovdqa64 => evex 1 1 true 2 0 0x6F (vreg d) (.mem m) n
  | .vbroadcasti32x4 => evex 1 2 false 2 0 0x5A (vreg d) (.mem m) n
  | .vpbroadcastd => evex 1 2 false 2 0 0x58 (vreg d) (.mem m) n
  | .vpbroadcastq => evex 1 2 true 2 0 0x59 (vreg d) (.mem m) n
  | .vpmovzxbq => evex 1 2 false 2 0 0x32 (vreg d) (.mem m) n
  | .bin op a =>
    let (mm, o, w) := op.opc
    evex 1 mm w 2 (vreg a) o (vreg d) (.mem m) n
  | .dbin op a =>
    let (mm, o, w) := op.zbin.opc
    evex 1 mm w 2 (vreg a) o (vreg d) (.mem m) n
  | .vpternlogd a i => evex 1 3 false 2 (vreg a) 0x25 (vreg d) (.mem m) n (imm := [i.toNat]) (b := true)
  | .vprolvq a => evex 1 2 true 2 (vreg a) 0x15 (vreg d) (.mem m) n
  | .xmovdqu64 => evex 2 1 true 0 0 0x6F (vreg d) (.mem m) n
  | .xbin op a =>
    let (mm, o, w) := op.opc
    if op.vex.isSome && d.isLo && a.isLo then vex 1 mm false 0 (vreg a) o (vreg d) (.mem m)
    else evex 1 mm w 0 (vreg a) o (vreg d) (.mem m) n
  | .xternlogd a i => evex 1 3 false 0 (vreg a) 0x25 (vreg d) (.mem m) n (imm := [i.toNat]) (b := true)

/-- The probe after `sub rsp, bytes` ("Probes" in `Print.lean`), `test byte ptr
[rsp], 0`: "TEST" (`F6 /0 ib`), ModR/M `mod = 00`, `reg = 0`, `r/m = 100`
(`0x04`), a SIB byte of base `rsp` and no index (`0x24`), and the immediate 0. -/
def probeBytes : List Nat := [0xF6, 0x04, 0x24, 0x00]

/-- The bytes of each instruction `Instr.asm` (`Print.lean`) names, in
order, and none for a branch or label of `allocDyn`'s loop; `none` if an
operand does not fit its field (see the module docs), or for `leaSym`,
which is text. -/
def Instr.encode : Instr → Option (List (List Nat))
  -- "MOV": `REX.W 89 /r` between registers, `REX.W C7 /0 id`, `REX.W 8B /r`
  -- (a load), `REX.W 89 /r` (a store), `REX.W C7 /0 id` (a store of an
  -- immediate); without `REX.W` 32-bit, and `B8+rd id`.
  | .mov d (.reg s) => (legacy [] true [0x89] (reg s) (.reg (reg d))).map ([·])
  | .mov d (.imm v) => (legacy [] true [0xC7] 0 (.reg (reg d)) (le 4 v.toNat)).map ([·])
  | .mov d (.mem m) => (legacy [] true [0x8B] (reg d) (.mem m)).map ([·])
  | .store m r => (legacy [] true [0x89] (reg r) (.mem m)).map ([·])
  | .storeImm m v => (legacy [] true [0xC7] 0 (.mem m) (le 4 v.toNat)).map ([·])
  | .mov32 d (.reg s) => (legacy [] false [0x89] (reg s) (.reg (reg d))).map ([·])
  | .mov32 d (.imm v) => some [plusReg false [] 0xB8 (reg d) (le 4 v.toNat)]
  | .mov32 d (.mem m) => (legacy [] false [0x8B] (reg d) (.mem m)).map ([·])
  | .store32 m r => (legacy [] false [0x89] (reg r) (.mem m)).map ([·])
  -- The ALU instructions (`Enc.alu`).
  | .alu op d s => (Enc.alu true op d s).map ([·])
  | .aluTbl op d m .. => (Enc.alu true op d (.mem m)).map ([·])
  | .alu32 op d s => (Enc.alu false op d s).map ([·])
  | .shift32 op d n => (Enc.shift false op d n).map ([·])
  | .shift op d n => (Enc.shift true op d n).map ([·])
  -- "BSWAP" (`0F C8+rd`, `REX.W 0F C8+rd`).
  | .bswap32 d => some [plusReg false [0x0F] 0xC8 (reg d)]
  | .bswap d => some [plusReg true [0x0F] 0xC8 (reg d)]
  -- "LEA" (`REX.W 8D /r`), "INC" (`REX.W FF /0`), "DEC" (`REX.W FF /1`).
  | .lea d m => (legacy [] true [0x8D] (reg d) (.mem m)).map ([·])
  | .inc d => (legacy [] true [0xFF] 0 (.reg (reg d))).map ([·])
  | .dec d => (legacy [] true [0xFF] 1 (.reg (reg d))).map ([·])
  -- The 32-bit forms, without `REX.W`, and "NEG" (`REX.W F7 /3`).
  | .lea32 d m => (legacy [] false [0x8D] (reg d) (.mem m)).map ([·])
  | .inc32 d => (legacy [] false [0xFF] 0 (.reg (reg d))).map ([·])
  | .dec32 d => (legacy [] false [0xFF] 1 (.reg (reg d))).map ([·])
  | .neg d => (legacy [] true [0xF7] 3 (.reg (reg d))).map ([·])
  -- "RORX" (`VEX.LZ.F2.0F3A.W0`/`W1 F0 /r ib`), "ANDN" (`VEX.LZ.0F38.W0`/`W1
  -- F2 /r`).
  | .rorx32 d s n => do return [← vex 3 3 false 0 0 0xF0 (reg d) (.reg (reg s)) (← ib n)]
  | .rorx d s n => do return [← vex 3 3 true 0 0 0xF0 (reg d) (.reg (reg s)) (← ib n)]
  | .andn32 d a b => (vex 0 2 false 0 (reg a) 0xF2 (reg d) (.reg (reg b))).map ([·])
  | .andn d a b => (vex 0 2 true 0 (reg a) 0xF2 (reg d) (.reg (reg b))).map ([·])
  -- "MOVZX" (`0F B6 /r`, `0F B7 /r`), "MOV" (`88 /r`, a byte store, with REX
  -- to name `SPL`–`DIL`; `66 89 /r`, a word store).
  | .movzx8 d m => (legacy [] false [0x0F, 0xB6] (reg d) (.mem m)).map ([·])
  | .movzx16 d m => (legacy [] false [0x0F, 0xB7] (reg d) (.mem m)).map ([·])
  | .store8 m r =>
    (legacy [] false [0x88] (reg r) (.mem m) (rex := byteRex r)).map ([·])
  | .store16 m r => (legacy [0x66] false [0x89] (reg r) (.mem m)).map ([·])
  -- "MOV" (`C6 /0 ib`, a byte store of an immediate; `8A /r`, `66 8B /r`,
  -- loads of a register's low byte or word), "MOVZX" between registers (`0F B6
  -- /r`, `0F B7 /r`, `REX.W 0F B7 /r`).
  | .storeImm8 m v => (legacy [] false [0xC6] 0 (.mem m) [v.toNat]).map ([·])
  | .movLow8 d m => (legacy [] false [0x8A] (reg d) (.mem m) (rex := byteRex d)).map ([·])
  | .movLow16 d m => (legacy [0x66] false [0x8B] (reg d) (.mem m)).map ([·])
  | .movzx8r d r =>
    (legacy [] false [0x0F, 0xB6] (reg d) (.reg (reg r)) (rex := byteRex r)).map ([·])
  | .movzx16r d r => (legacy [] false [0x0F, 0xB7] (reg d) (.reg (reg r))).map ([·])
  | .movzx16rq d r => (legacy [] true [0x0F, 0xB7] (reg d) (.reg (reg r))).map ([·])
  -- "CMP" (`38 /r`, `39 /r`: the first operand in `r/m`), "SHL" of a byte
  -- (`D0 /4`, `C0 /4 ib`).
  | .cmp8 a b =>
    (legacy [] false [0x38] (reg b) (.reg (reg a)) (rex := byteRex a || byteRex b)).map ([·])
  | .cmpMem .b m r => (legacy [] false [0x38] (reg r) (.mem m) (rex := byteRex r)).map ([·])
  | .cmpMem .w m r => (legacy [0x66] false [0x39] (reg r) (.mem m)).map ([·])
  | .cmpMem .d m r => (legacy [] false [0x39] (reg r) (.mem m)).map ([·])
  | .cmpMem .q m r => (legacy [] true [0x39] (reg r) (.mem m)).map ([·])
  | .shl8 d n =>
    if n == 1 then (legacy [] false [0xD0] 4 (.reg (reg d)) (rex := byteRex d)).map ([·])
    else do return [← legacy [] false [0xC0] 4 (.reg (reg d)) (← ib n) (rex := byteRex d)]
  -- "SAL/SAR/SHL/SHR" by `CL` (`REX.W D3 /4`, `/7`, `/5`).
  | .shiftCl op d =>
    let digit := match op with | .shl => 4 | .shr => 5 | .sar => 7
    (legacy [] true [0xD3] digit (.reg (reg d))).map ([·])
  -- "SHLX/SHRX" (`VEX.LZ.66.0F38.W1 F7 /r`, `VEX.LZ.F2.0F38.W1 F7 /r`, `vvvv`
  -- the count).
  | .shiftx op d s c =>
    let pp := match op with | .shlx => 1 | .shrx => 3
    (vex pp 2 true 0 (reg c) 0xF7 (reg d) (.reg (reg s))).map ([·])
  -- "MOV" (`REX.W C7 /0 id`, "Move imm32 sign extended to 64-bits to r/m64",
  -- or `REX.W B8+rd io`).
  | .movImm64 d v =>
    if fitsI32 v.toInt then
      (legacy [] true [0xC7] 0 (.reg (reg d)) (le 4 (v.toNat % 2 ^ 32))).map ([·])
    else some [plusReg true [] 0xB8 (reg d) (le 8 v.toNat)]
  | .leaSym .. => none
  -- "MOVDQU" (`F3 0F 6F /r`, `F3 0F 7F /r`), "MOVQ" (`66 REX.W 0F 7E /r`, the
  -- general-purpose register in `r/m`).
  | .movdquLoad d m => (sse 2 1 0x6F (xreg d) (.mem m)).map ([·])
  | .movdquStore m r => (sse 2 1 0x7F (xreg r) (.mem m)).map ([·])
  | .movdquTbl d m .. => (sse 2 1 0x6F (xreg d) (.mem m)).map ([·])
  -- "MOVDQA" (`66 0F 7F /r`, a store).
  | .movdqaStore m r => (sse 1 1 0x7F (xreg r) (.mem m)).map ([·])
  | .movqR d r => (sse 1 1 0x7E (xreg r) (.reg (reg d)) (w := true)).map ([·])
  -- "PMOVMSKB" (`66 0F D7 /r`).
  | .pmovmskb d r => (sse 1 1 0xD7 (reg d) (.reg (xreg r))).map ([·])
  | .xop op => op.encode.map ([·])
  | .vop op => op.encode.map ([·])
  -- "MOVDQU" (`VEX.F3.0F.WIG 6F /r`, `7F /r`), "VBROADCASTI128"
  -- (`VEX.256.66.0F38.W0 5A /r`), "MOVQ" (`VEX.128.F3.0F.WIG 7E /r`),
  -- "VPBROADCAST" (`VEX.256.66.0F38.W0 59 /r`), the memory forms of `VBinOp.opc`'s, "PMOVMSKB"
  -- (`VEX.66.0F.WIG D7 /r`).
  | .vmovdquLoad l d m => (vex 2 1 false (len l) 0 0x6F (xreg d) (.mem m)).map ([·])
  | .vmovdquStore l m r => (vex 2 1 false (len l) 0 0x7F (xreg r) (.mem m)).map ([·])
  | .vmovdquTbl d m .. => (vex 2 1 false 1 0 0x6F (xreg d) (.mem m)).map ([·])
  | .vbroadcasti128 d m => (vex 1 2 false 1 0 0x5A (xreg d) (.mem m)).map ([·])
  | .vmovqLoad d m => (vex 2 1 false 0 0 0x7E (xreg d) (.mem m)).map ([·])
  | .vpbroadcastqLoad d m => (vex 1 2 false 1 0 0x59 (xreg d) (.mem m)).map ([·])
  | .vbinLoad op l d a m =>
    let (pp, map, o, _) := op.opc; (vex pp map false (len l) (xreg a) o (xreg d) (.mem m)).map ([·])
  | .vpmovmskb l d r => (vex 1 1 false (len l) 0 0xD7 (reg d) (.reg (xreg r))).map ([·])
  | .zop op => op.encode.map ([·])
  -- "MOVDQU32" (`EVEX.512.F3.0F.W0 6F /r`, `7F /r`), "VBROADCASTI32X4"
  -- (`EVEX.512.66.0F38.W0 5A /r`, Tuple4: `N = 16`), the broadcast forms of
  -- VPMULUDQ, VPANDQ, VPORQ (`EVEX.512.66.0F.W1 F4`, `DB`, `EB /r`, `b = 1`,
  -- `N = 8`), "VPBROADCASTD" (`EVEX.512.66.0F38.W0 58 /r`, Tuple1 Scalar:
  -- `N = 4`), the broadcast form of VPADDD (`EVEX.512.66.0F.W0 FE /r`, `b =
  -- 1`, `N = 4`), the memory forms of VPMADD52LUQ/VPMADD52HUQ
  -- (`EVEX.256.66.0F38.W1 B4`/`B5 /r`, Full: `N = 32`).
  | .vmovdqu32Load d m | .vmovdqu32Tbl d m .. => (evex 2 1 false 2 0 0x6F (xreg d) (.mem m) 64).map ([·])
  | .vmovdqu32Store m r => (evex 2 1 false 2 0 0x7F (xreg r) (.mem m) 64).map ([·])
  -- "MOVSHDUP" (`EVEX.512.F3.0F.W0 16 /r`, Full Mem: `N = 64`).
  | .vmovshdupLoad d m => (evex 2 1 false 2 0 0x16 (xreg d) (.mem m) 64).map ([·])
  | .vbroadcasti32x4 d m => (evex 1 2 false 2 0 0x5A (xreg d) (.mem m) 16).map ([·])
  | .vbroadcasti32x4H d m => (evex 1 2 false 2 0 0x5A (hreg d) (.mem m) 16).map ([·])
  | .zbcst op d a m =>
    let o := match op with | .vpmuludq => 0xF4 | .vpandq => 0xDB | .vporq => 0xEB
    (evex 1 1 true 2 (xreg a) o (xreg d) (.mem m) 8 (b := true)).map ([·])
  | .vpbroadcastdZ d m => (evex 1 2 false 2 0 0x58 (xreg d) (.mem m) 4).map ([·])
  | .zbcstd .vpaddd d a m => (evex 1 1 false 2 (xreg a) 0xFE (xreg d) (.mem m) 4 (b := true)).map ([·])
  | .vpmadd52Load hi d a m =>
    (evex 1 2 true 1 (xreg a) (if hi then 0xB5 else 0xB4) (xreg d) (.mem m) 32).map ([·])
  | .eop op => op.encode.map ([·])
  -- "MOVDQU64" (`EVEX.256.F3.0F.W1 6F /r`, `7F /r`, Full Mem: `N = 32`).
  | .evLoad d m => (evex 2 1 true 1 0 0x6F (vreg d) (.mem m) 32).map ([·])
  | .evStore m r => (evex 2 1 true 1 0 0x7F (vreg r) (.mem m) 32).map ([·])
  | .evMadd52Load hi d a m =>
    (evex 1 2 true 1 (vreg a) (if hi then 0xB5 else 0xB4) (vreg d) (.mem m) 32).map ([·])
  | .e5op op => op.encode.map ([·])
  -- "VPBROADCASTQ" (`EVEX.256.66.0F38.W1 59 /r`, Tuple1 Scalar: `N = 8`).
  | .evBroadcastLoad d m => (evex 1 2 true 1 0 0x59 (vreg d) (.mem m) 8).map ([·])
  -- "VINSERTI64X4" (`EVEX.512.66.0F3A.W1 3A /r ib`) and "VEXTRACTI64X4"
  -- (`EVEX.512.66.0F3A.W1 3B /r ib`, the register in `ModRM.reg`), Tuple4:
  -- `N = 32`.
  | .e5InsertLoad d a m n =>
    (evex 1 3 true 2 (vreg a) 0x3A (vreg d) (.mem m) 32 (imm := [n.toNat])).map ([·])
  | .e5ExtractStore m r n =>
    (evex 1 3 true 2 0 0x3B (vreg r) (.mem m) 32 (imm := [n.toNat])).map ([·])
  -- "MOVDQU64" (`EVEX.512.F3.0F.W1 6F /r`, `7F /r`, Full Mem: `N = 64`).
  | .e5Load d m => (evex 2 1 true 2 0 0x6F (vreg d) (.mem m) 64).map ([·])
  | .e5Store m r => (evex 2 1 true 2 0 0x7F (vreg r) (.mem m) 64).map ([·])
  -- "VBROADCASTI64X4" (`EVEX.512.66.0F38.W1 5B /r`), Tuple4: `N = 32`.
  | .e5Broadcast d m => (evex 1 2 true 2 0 0x5B (vreg d) (.mem m) 32).map ([·])
  -- "KMOVW" (`VEX.L0.0F.W0 92 /r`), "KMOVQ" (`VEX.L0.F2.0F.W1 92 /r`), into
  -- `k1`; then "MOVDQU64" (`EVEX.512.F3.0F.W1 6F`/`7F /r`) or "MOVDQU8"
  -- (`EVEX.512.F2.0F.W0 6F`/`7F /r`), masked by `k1` (`aaa = 001`), zeroing
  -- (`z = 1`) for the loads, `N = 64`.
  | .kLoad k d m => do
    return [← vex 0 1 false 0 0 0x92 1 (.reg (reg k)),
      ← evex 2 1 true 2 0 0x6F (xreg d) (.mem m) 64 (aaa := 1) (z := true)]
  | .kStore m k r => do
    return [← vex 0 1 false 0 0 0x92 1 (.reg (reg k)),
      ← evex 2 1 true 2 0 0x7F (xreg r) (.mem m) 64 (aaa := 1)]
  | .kLoad8 k d m => do
    return [← vex 3 1 true 0 0 0x92 1 (.reg (reg k)),
      ← evex 3 1 false 2 0 0x6F (xreg d) (.mem m) 64 (aaa := 1) (z := true)]
  | .kStore8 m k r => do
    return [← vex 3 1 true 0 0 0x92 1 (.reg (reg k)),
      ← evex 3 1 false 2 0 0x7F (xreg r) (.mem m) 64 (aaa := 1)]
  -- "VPCMPW/VPCMPUW" (`EVEX.512.66.0F3A.W1 3E /r ib`: `k1` in `reg`, `zmm2`
  -- in `vvvv`, `zmm3` in `r/m`), with the predicate `1`; then "KMOVD"
  -- (`VEX.L0.F2.0F.W0 93 /r`: the general-purpose register in `reg`, `k1`
  -- in `r/m`).
  | .vpcmpltuw d a b => do
    return [← evex 1 3 true 2 (xreg a) 0x3E 1 (.reg (xreg b)) (imm := [1]),
      ← vex 3 1 false 0 0 0x93 (reg d) (.reg 1)]
  -- "KMOVD" (`VEX.L0.F2.0F.W0 92 /r`), into `k1`; then "VPCOMPRESSW"
  -- (`EVEX.512.66.0F38.W1 63 /r`, the destination in `r/m`), masked by `k1`
  -- (`aaa = 001`), zeroing (`z = 1`).
  | .vpcompressw d k r => do
    return [← vex 3 1 false 0 0 0x92 1 (.reg (reg k)),
      ← evex 1 2 true 2 0 0x63 (xreg r) (.reg (xreg d)) (aaa := 1) (z := true)]
  | .evCmpUq gt d a b => do
    return [← evex 1 3 true 1 (vreg a) 0x1E 1 (.reg (vreg b)) (imm := [if gt then 6 else 0]),
      ← vex 0 1 false 0 0 0x93 (reg d) (.reg 1), [0xc5, 0xf4, 0x47, 0xc9]]
  | .evMaskAddQ k d a b => do
    return [← vex 0 1 false 0 0 0x92 1 (.reg (reg k)),
      ← evex 1 1 true 1 (vreg a) 0xD4 (vreg d) (.reg (vreg b)) (aaa := 1),
      [0xc5, 0xf4, 0x47, 0xc9]]
  -- "KMOVW" (`VEX.L0.0F.W0 92 /r`: the opmask register in `reg`; `93 /r`:
  -- the general-purpose register in `reg`), "KXORW" (`VEX.L1.0F.W0 47 /r`:
  -- `k1` in `reg`, `k2` in `vvvv`, `k3` in `r/m`).
  | .kmovwK d r => (vex 0 1 false 0 0 0x92 (kNum d) (.reg (reg r))).map ([·])
  | .kmovwR d k => (vex 0 1 false 0 0 0x93 (reg d) (.reg (kNum k))).map ([·])
  | .kxorw d a b => (vex 0 1 false 1 (kNum a) 0x47 (kNum d) (.reg (kNum b))).map ([·])
  -- "VPBLENDMB/VPBLENDMW/VPBLENDMD/VPBLENDMQ" (`EVEX.512.66.0F38.W1 64 /r`)
  -- and "VPBROADCAST" (`EVEX.512.66.0F38.W1 59 /r`, Tuple1 Scalar: `N = 8`),
  -- masked by `mask` (`aaa`), merging (`z = 0`).
  | .vpblendmq d k a b =>
    (evex 1 2 true 2 (vreg a) 0x64 (vreg d) (.reg (vreg b)) (aaa := kNum k)).map ([·])
  | .kBroadcastLoad d k m => (evex 1 2 true 2 0 0x59 (vreg d) (.mem m) 8 (aaa := kNum k)).map ([·])
  -- "PADDB/PADDW/PADDD/PADDQ" (`EVEX.256.66.0F.W1 D4 /r`) and "PSUBQ"
  -- (`EVEX.256.66.0F.W1 FB /r`), masked by `mask` (`aaa`), merging (`z =
  -- 0`); the memory form with `EVEX.b` set, a broadcast of one quadword
  -- (Full, with broadcast: `N = 8`).
  | .kAddSub sub d k a b =>
    (evex 1 1 true 1 (vreg a) (if sub then 0xFB else 0xD4) (vreg d) (.reg (vreg b)) (aaa := kNum k)).map ([·])
  | .kAddSubBcst sub d k a m =>
    (evex 1 1 true 1 (vreg a) (if sub then 0xFB else 0xD4) (vreg d) (.mem m) 8 (b := true)
      (aaa := kNum k)).map ([·])
  | .epub op d => (op.encode d).map ([·])
  | .epubLoad op d m => (op.encode d m).map ([·])
  -- "PDEP" (`VEX.LZ.F2.0F38.W1 F5 /r`: the source in `vvvv`, the mask in `r/m`).
  | .pdep d r k => (vex 3 2 true 0 (reg r) 0xF5 (reg d) (.reg (reg k))).map ([·])
  | .kop op => op.encode.map ([·])
  -- "KMOVQ" (`VEX.L0.F2.0F.W1 93 /r`: the general-purpose register in `reg`;
  -- `VEX.L0.0F.W1 90 /r`, a load; `91 /r`, a store), "KORTESTQ"
  -- (`VEX.L0.0F.W1 98 /r`).
  | .kmovqR d k => (vex 3 1 true 0 0 0x93 (reg d) (.reg (kNum k))).map ([·])
  | .kmovqLoad d m => (vex 0 1 true 0 0 0x90 (kNum d) (.mem m)).map ([·])
  | .kmovqStore m k => (vex 0 1 true 0 0 0x91 (kNum k) (.mem m)).map ([·])
  | .kortestq a b => (vex 0 1 true 0 0 0x98 (kNum a) (.reg (kNum b))).map ([·])
  | .kcmpLoad op d k a m => (op.encode d k a (.mem m)).map ([·])
  | .ekop op d k z => (op.encode d k z).map ([·])
  | .emem op d m | .ememTbl op d m .. => (op.encode d m).map ([·])
  -- "MOVDQU" (VMOVDQU8, `EVEX.512.F2.0F.W0 6F`/`7F /r`, `EVEX.128.F2.0F.W0 6F
  -- /r`; VMOVDQU32, `EVEX.512.F3.0F.W0 7F /r`; VMOVDQU64, `EVEX.128.F3.0F.W1 7F
  -- /r`), Full Mem.
  | .evMaskLoad8 wide d k m =>
    (evex 3 1 false (if wide then 2 else 0) 0 0x6F (vreg d) (.mem m) (if wide then 64 else 16)
      (aaa := kNum k) (z := true)).map ([·])
  | .evMaskStore8 m k r => (evex 3 1 false 2 0 0x7F (vreg r) (.mem m) 64 (aaa := kNum k)).map ([·])
  | .e5Store32 m r => (evex 2 1 false 2 0 0x7F (vreg r) (.mem m) 64).map ([·])
  | .evStore128 m r => (evex 2 1 true 0 0 0x7F (vreg r) (.mem m) 16).map ([·])
  -- "MOVD/MOVQ" (`VEX.128.66.0F.W1 7E /r`, `EVEX.128.66.0F.W1 7E /r`, the
  -- destination in `r/m`), "NEG" (`F7 /3`).
  | .evmovqR d r =>
    (if r.isLo then vex 1 1 true 0 0 0x7E (vreg r) (.reg (reg d))
    else evex 1 1 true 0 0 0x7E (vreg r) (.reg (reg d))).map ([·])
  | .neg32 d => (legacy [] false [0xF7] 3 (.reg (reg d))).map ([·])
  -- "STMXCSR" (`NP 0F AE /3`), "LDMXCSR" (`NP 0F AE /2`), "LFENCE" (`NP 0F AE
  -- E8`).
  | .stmxcsr m => (legacy [] false [0x0F, 0xAE] 3 (.mem m)).map ([·])
  | .ldmxcsr m => (legacy [] false [0x0F, 0xAE] 2 (.mem m)).map ([·])
  | .lfence => some [[0x0F, 0xAE, 0xE8]]
  -- "MUL" (`REX.W F7 /4`), "IMUL" (`REX.W 0F AF /r`; `REX.W 6B /r ib`, `REX.W
  -- 69 /r id`; the 32-bit forms without `REX.W`), "SHLD" (`REX.W 0F A4 /r ib`,
  -- the destination in `r/m`), "BTR" (`REX.W 0F BA /6 ib`).
  | .mul r => (legacy [] true [0xF7] 4 (.reg (reg r))).map ([·])
  -- "CALL—Call Procedure": `FF /2`, "CALL r/m64", whose operand size is 64
  -- bits in 64-bit mode without `REX.W`.
  | .callr r => (legacy [] false [0xFF] 2 (.reg (reg r))).map ([·])
  | .callm m => (legacy [] false [0xFF] 2 (.mem m)).map ([·])
  | .imul d r => (legacy [] true [0x0F, 0xAF] (reg d) (.reg (reg r))).map ([·])
  | .imul32 d r => (legacy [] false [0x0F, 0xAF] (reg d) (.reg (reg r))).map ([·])
  | .imul3 d r v =>
    if fitsI8 v.toInt then (legacy [] true [0x6B] (reg d) (.reg (reg r)) [i8 v.toInt]).map ([·])
    else (legacy [] true [0x69] (reg d) (.reg (reg r)) (le 4 v.toNat)).map ([·])
  | .imul32Imm d r v =>
    if fitsI8 v.toInt then (legacy [] false [0x6B] (reg d) (.reg (reg r)) [i8 v.toInt]).map ([·])
    else (legacy [] false [0x69] (reg d) (.reg (reg r)) (le 4 v.toNat)).map ([·])
  | .shld d r n => do return [← legacy [] true [0x0F, 0xA4] (reg r) (.reg (reg d)) (← ib n)]
  -- "POPCNT" (`F3 REX.W 0F B8 /r`).
  | .popcnt d r => (legacy [0xF3] true [0x0F, 0xB8] (reg d) (.reg (reg r))).map ([·])
  -- "BSF" (`REX.W 0F BC /r`), "BSR" (`REX.W 0F BD /r`), "TZCNT" (`F3 REX.W 0F BC /r`).
  | .bitScan .bsf d r => (legacy [] true [0x0F, 0xBC] (reg d) (.reg (reg r))).map ([·])
  | .bitScan .bsr d r => (legacy [] true [0x0F, 0xBD] (reg d) (.reg (reg r))).map ([·])
  | .bitScan .tzcnt d r => (legacy [0xF3] true [0x0F, 0xBC] (reg d) (.reg (reg r))).map ([·])
  | .btr d n => do return [← legacy [] true [0x0F, 0xBA] 6 (.reg (reg d)) (← ib n)]
  -- "BT" (`0F BA /4 ib`), "BTS" (`0F AB /r`, the destination in `r/m`).
  | .bt32 r n => do return [← legacy [] false [0x0F, 0xBA] 4 (.reg (reg r)) (← ib n)]
  | .bts32 d r => (legacy [] false [0x0F, 0xAB] (reg r) (.reg (reg d))).map ([·])
  | .bts d r => (legacy [] true [0x0F, 0xAB] (reg r) (.reg (reg d))).map ([·])
  -- "BZHI" (`VEX.LZ.0F38.W1 F5 /r`) and "BEXTR" (`VEX.LZ.0F38.W1 F7 /r`), the
  -- index and the control in `vvvv`.
  | .bzhi d r i => (vex 0 2 true 0 (reg i) 0xF5 (reg d) (.reg (reg r))).map ([·])
  | .bextr d r c => (vex 0 2 true 0 (reg c) 0xF7 (reg d) (.reg (reg r))).map ([·])
  -- "ROL" (`REX.W D3 /0`), "MOVZX" (`0F B6 /r`, whose `r/m` 4 is `AH` without
  -- REX), "MOVSX" (`REX.W 0F BF /r`).
  | .rolCl d => (legacy [] true [0xD3] 0 (.reg (reg d))).map ([·])
  | .movzxAh d => if reg d < 8 then (legacy [] false [0x0F, 0xB6] (reg d) (.reg 4)).map ([·]) else none
  | .movsx16 d m => (legacy [] true [0x0F, 0xBF] (reg d) (.mem m)).map ([·])
  -- "CMP" (`66 83 /7 ib`; `REX.W 83 /7 ib`, `REX.W 81 /7 id`), "OR" (`REX.W 83
  -- /1 ib`, `REX.W 81 /1 id`), "ADD", "SUB" and "OR" (`REX.W 01`, `29`, `09 /r`),
  -- "INC" and "DEC" (`REX.W FF /0`, `/1`).
  | .cmpImm16 a v => (legacy [0x66] false [0x83] 7 (.reg (reg a)) [v.toNat]).map ([·])
  | .cmpMemImm m v =>
    if fitsI8 v.toInt then (legacy [] true [0x83] 7 (.mem m) [i8 v.toInt]).map ([·])
    else (legacy [] true [0x81] 7 (.mem m) (le 4 v.toNat)).map ([·])
  | .orStoreImm m v =>
    if fitsI8 v.toInt then (legacy [] true [0x83] 1 (.mem m) [i8 v.toInt]).map ([·])
    else (legacy [] true [0x81] 1 (.mem m) (le 4 v.toNat)).map ([·])
  | .aluStore op m r =>
    let o := match op with | .add => 0x01 | .sub => 0x29 | .or => 0x09
    (legacy [] true [o] (reg r) (.mem m)).map ([·])
  | .incMem m => (legacy [] true [0xFF] 0 (.mem m)).map ([·])
  | .decMem m => (legacy [] true [0xFF] 1 (.mem m)).map ([·])
  -- "SETcc" (`0F 90+cc /r`), "MOVUPS" (`NP 0F 10 /r`, `NP 0F 11 /r`).
  | .setcc c d => (legacy [] false [0x0F, 0x90 + cc c] 0 (.reg (reg d)) (rex := byteRex d)).map ([·])
  | .movupsLoad d m => (sse 0 1 0x10 (xreg d) (.mem m)).map ([·])
  | .movupsStore m r => (sse 0 1 0x11 (xreg r) (.mem m)).map ([·])
  -- "POPCNT" (`F3 0F B8 /r`), "BZHI" (`VEX.LZ.0F38.W0 F5 /r`), "TEST" (`A8 ib` of
  -- `AL`, else `F6 /0 ib`), "NOT" (`F7 /2`), "ADD" (`66 03 /r`), "MOVZX" (`0F B6 /r`,
  -- whose `r/m` 7 is `BH` without REX).
  | .popcnt32 d r => (legacy [0xF3] false [0x0F, 0xB8] (reg d) (.reg (reg r))).map ([·])
  | .bzhi32 d r i => (vex 0 2 false 0 (reg i) 0xF5 (reg d) (.reg (reg r))).map ([·])
  | .test8 a v =>
    if a == .rax then some [[0xA8, v.toNat]]
    else (legacy [] false [0xF6] 0 (.reg (reg a)) [v.toNat] (rex := byteRex a)).map ([·])
  | .not32 d => (legacy [] false [0xF7] 2 (.reg (reg d))).map ([·])
  | .addLoad16 d m => (legacy [0x66] false [0x03] (reg d) (.mem m)).map ([·])
  | .movzxBh d => if reg d < 8 then (legacy [] false [0x0F, 0xB6] (reg d) (.reg 7)).map ([·]) else none
  -- "MOVD/MOVQ" (`VEX.128.66.0F.W0`/`W1 7E /r`, the destination in `r/m`), "MOVQ"
  -- (`VEX.128.66.0F.WIG D6 /r`), "VINSERTI128" (`VEX.256.66.0F3A.W0 38 /r ib`),
  -- "VEXTRACTI128" (`39 /r ib`), "VPBROADCAST" (`VEX.256.66.0F38.W0 58 /r`),
  -- "PMOVZX" (`VEX.256.66.0F38.WIG 30 /r`).
  | .vmovdR d r => (vex 1 1 false 0 0 0x7E (xreg r) (.reg (reg d))).map ([·])
  | .vmovdStore m r => (vex 1 1 false 0 0 0x7E (xreg r) (.mem m)).map ([·])
  | .vmovqR d r => (vex 1 1 true 0 0 0x7E (xreg r) (.reg (reg d))).map ([·])
  | .vmovqStore m r => (vex 1 1 false 0 0 0xD6 (xreg r) (.mem m)).map ([·])
  | .vinserti128Load d a m n =>
    (vex 1 3 false 1 (xreg a) 0x38 (xreg d) (.mem m) [n.toNat]).map ([·])
  | .vextracti128Store m r n => (vex 1 3 false 1 0 0x39 (xreg r) (.mem m) [n.toNat]).map ([·])
  | .vpbroadcastdLoad d m => (vex 1 2 false 1 0 0x58 (xreg d) (.mem m)).map ([·])
  | .vpmovzxbwLoad d m => (vex 1 2 false 1 0 0x30 (xreg d) (.mem m)).map ([·])
  -- "MULX" (`VEX.LZ.F2.0F38.W1 F6 /r`, `vvvv` the low half), "ADCX" (`66
  -- REX.W 0F 38 F6 /r`), "ADOX" (`F3 REX.W 0F 38 F6 /r`), "CMOVcc" (`REX.W 0F
  -- 4x /r`, and `0F 4x /r`, 32-bit; `x` as in `Enc.cc`).
  | .mulx hi lo s => do return [← vex 3 2 true 0 (reg lo) 0xF6 (reg hi) (← src s)]
  | .adcx d s => do return [← legacy [0x66] true [0x0F, 0x38, 0xF6] (reg d) (← src s)]
  | .adox d s => do return [← legacy [0xF3] true [0x0F, 0x38, 0xF6] (reg d) (← src s)]
  | .cmov c d s => do return [← legacy [] true [0x0F, 0x40 + cc c] (reg d) (← src s)]
  | .cmov32 c d r => (legacy [] false [0x0F, 0x40 + cc c] (reg d) (.reg (reg r))).map ([·])
  -- "PUSH" (`50+rd`), "POP" (`58+rd`).
  | .push rs => some (rs.map fun r => plusReg false [] 0x50 (reg r))
  | .pop r k => some (List.replicate k (plusReg false [] 0x58 (reg r)))
  -- "SUB" (`REX.W 83 /5 ib`, `REX.W 81 /5 id`) of `rsp` and `bytes`, and "ADD"
  -- (`REX.W 83 /0 ib`, `REX.W 81 /0 id`); for 128 bytes, `add rsp, -128` and
  -- `sub rsp, -128`, whose immediates fit in a byte (see `Instr.subRsp`).
  -- Each followed by the probe, for each step of the frame ("Probes" in
  -- `Print.lean`), `probeBytes`.
  | .subRsp bytes => List.flatten <$> (frameSteps probeStep bytes).mapM fun b => do
    let sub ← if b = 128 then Enc.alu true .add .rsp (.imm (BitVec.ofInt 32 (-128)))
      else Enc.alu true .sub .rsp (.imm (BitVec.ofNat 32 b))
    return [sub, probeBytes]
  | .addRsp bytes =>
    (if bytes = 128 then Enc.alu true .sub .rsp (.imm (BitVec.ofInt 32 (-128)))
    else Enc.alu true .add .rsp (.imm (BitVec.ofNat 32 bytes))).map ([·])
  -- `allocDyn`'s "MOV", "SUB" and "ADD" of `tmp`, the loop's "SUB" of `rsp`
  -- by `probeStep` and probe, then "CMP", "LEA" (`REX.W 8D /r`) of `rsp` and
  -- of `tmp`, and "MOV" (a store); its jumps (`jmp 5f`, `ja 4b`) and labels
  -- have no bytes, and are text, which the assembler lays out ("Probes" in
  -- `Print.lean`).
  | .allocDyn r tmp _ => do
    return [← legacy [] true [0x89] (reg .rsp) (.reg (reg tmp)),
      ← Enc.alu true .sub tmp (.reg r),
      ← Enc.alu true .add tmp (.imm (BitVec.ofNat 32 (probeStep - 8))), [], [],
      ← Enc.alu true .sub .rsp (.imm (BitVec.ofNat 32 probeStep)), probeBytes, [],
      ← Enc.alu true .cmp .rsp (.reg tmp), [],
      ← legacy [] true [0x8D] (reg .rsp) (.mem ⟨tmp, none, 1, -(probeStep : Int)⟩),
      ← legacy [] true [0x8D] (reg tmp) (.mem ⟨.rsp, some r, 1, 8⟩),
      ← legacy [] true [0x89] (reg tmp) (.mem ⟨.rsp, none, 1, 0⟩)]
  -- "POP" (`58+rd`) of `rsp`.
  | .freeDyn => some [plusReg false [] 0x58 (reg .rsp)]

/-- `ret` ("RET", `C3`). -/
def retBytes : List Nat := [0xC3]

end VG.X86_64
