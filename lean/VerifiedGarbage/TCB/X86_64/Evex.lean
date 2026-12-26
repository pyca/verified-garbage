module

public import VerifiedGarbage.TCB.X86_64.Avx512

/-!
# x86-64 EVEX-encoded instructions on `ymm0`–`ymm31` and `zmm0`–`zmm31`

**Trusted.** The EVEX-encoded instructions of the x86-64 model in
`TCB/X86_64/Isa.lean` whose operands are 256-bit (`ymm`) vector registers,
of all thirty-two (`VReg`): the sixteen of the SSE and AVX instructions
(`XReg`), and `ymm16`–`ymm31` (`HReg`), which only EVEX-encoded instructions
can name (SDM Vol. 2 §2.7.1, "Instruction Format and EVEX": `EVEX.R'` and
`EVEX.V'` extend the register specifiers to five bits). Each is an
`EVEX.256` form (AVX512VL), unmasked (the opmask is `k0`, `EVEX.aaa = 000`)
and without embedded broadcast or rounding (`EVEX.b = 0`), and so writes all
256 bits of its destination and zeroes bits `MAXVL-1:256` (SDM Vol. 2
§2.7.1 and each instruction's pseudocode, `DEST[MAXVL-1:VL] := 0`); the
`EVEX.128` forms zero bits `MAXVL-1:128` likewise, and that of `VMOVQ xmm1,
r64` bits `MAXVL-1:64`.

Bits 511:256 of `zmm16`–`zmm31` are held in `zmmHiH`: these instructions zero
them. For `xmm0`–`xmm15` the state's
`xmm`, `ymmHi` and `zmmHi` hold the register, as for the VEX-encoded
instructions (`State.setV`), whose results these EVEX forms compute.

Then come `EVEX.512` forms (`E5Op`), likewise unmasked, of all
thirty-two `zmm` registers: they write all 512 bits of their destination
(`State.setVz`). The last section has the instructions of opmask registers
(`KOp`), masked `EVEX.512` forms (`EKOp`) and forms with a memory source
(`EMemOp`).

Intel's guidance lists all these instructions among those whose timing does
not depend on their data operands (see `TCB/X86_64/Isa.lean`, also for what
it asks of the multiplies on some processors), so they leak none.

The section before the last has those for public data only (`EPubOp`,
`EPubLoadOp`): Intel's guidance does not list them among those whose timing
does not depend on their data operands.
-/

@[expose] public section

namespace VG.X86_64

/-- A vector register of an EVEX-encoded instruction: one of `xmm0`–`xmm15`
or one of `xmm16`–`xmm31` (or the `ymm` register that contains it). -/
inductive VReg
  | lo (r : XReg)
  | hi (r : HReg)
  deriving DecidableEq, Repr

namespace State

/-- The 256 bits of `ymm` register `r`. -/
def vy (s : State) : VReg → BitVec 256
  | .lo r => s.ymm r
  | .hi r => s.ymmH r

/-- Write an `EVEX.256` instruction's result to `r`, zeroing bits
`MAXVL-1:256` (Intel SDM Vol. 2, EVEX.256 instruction pseudocode). -/
def setVy (s : State) (r : VReg) (v : BitVec 256) : State :=
  match r with
  | .lo r => s.setV .l256 r (v.extractLsb' 0 128) (v.extractLsb' 128 128)
  | .hi r => { s with
      ymmH := fun r' => if r' = r then v else s.ymmH r'
      zmmHiH := fun r' => if r' = r then 0 else s.zmmHiH r' }

end State

/-- `EVEX.256` instructions `vop ymm1, ymm2, ymm3` that act on each 128-bit
lane as the legacy SSE instruction does on its destination (`src1`) and
source (`src2`); see `EBinOp.sse`. `E5DOp` has the `EVEX.512` VPADDD, VPSUBD
and VPMINUD. -/
inductive EBinOp
  | vpaddq | vpsubq | vpxorq | vpandq | vporq | vpshufb
  | vpaddb | vpaddw | vpsubb | vpsubusb
  | vpandd | vpandnd | vpxord | vpord
  | vpmaxud | vpmaxub | vpsadbw | vpmaddubsw | vpmaddwd
  deriving DecidableEq, Repr

/-- The legacy SSE instruction whose operation `op` applies to each lane:
SDM Vol. 2, each instruction's "EVEX encoded versions" pseudocode with
`(KL, VL) = (4, 256)`, no write mask and a register `SRC2`: VPADDQ
("PADDB/PADDW/PADDD/PADDQ", `EVEX.256.66.0F.W1 D4 /r`): `DEST[i+63:i] :=
SRC1[i+63:i] + SRC2[i+63:i]`; VPSUBQ ("PSUBB/PSUBW/PSUBD/PSUBQ",
`EVEX.256.66.0F.W1 FB /r`): `DEST[i+63:i] := SRC1[i+63:i] - SRC2[i+63:i]`;
VPXORQ ("PXOR", `EVEX.256.66.0F.W1 EF /r`):
`DEST[i+63:i] := SRC1[i+63:i] BITWISE XOR SRC2[i+63:i]`; VPANDQ ("PAND",
`EVEX.256.66.0F.W1 DB /r`): `... BITWISE AND ...`; VPORQ ("POR",
`EVEX.256.66.0F.W1 EB /r`): `... BITWISE OR ...`; for each quadword `j` from
0 to 3 (`i := j * 64`), which on each 128-bit lane is what PADDQ, PSUBQ,
PXOR, PAND and POR compute. VPSHUFB ("PSHUFB", `EVEX.256.66.0F38.WIG 00 /r`),
"VPSHUFB (EVEX Encoded Versions)": byte `j` of `DEST` is 0 if bit 7 of byte
`j` of `SRC2` is 1, else the byte of `SRC1` that its low four bits select in
byte `j`'s 128-bit lane, which on each lane is what PSHUFB computes.

The rest act on each element of a lane, or on the elements of one doubleword
or quadword, as the SSE instruction of the same name does ("EVEX encoded
versions", no write mask, a register `SRC2`; `i := j * w` for each element
`j` of `w` bits):

* VPADDB and VPADDW ("PADDB/PADDW/PADDD/PADDQ", `66.0F.WIG FC /r`,
  `66.0F.WIG FD /r`): `DEST[i+w-1:i] := SRC1[i+w-1:i] + SRC2[i+w-1:i]`.
* VPSUBB ("PSUBB/PSUBW/PSUBD", `66.0F.WIG F8 /r`): `DEST[i+7:i] :=
  SRC1[i+7:i] - SRC2[i+7:i]`. VPSUBUSB ("PSUBUSB/PSUBUSW", `66.0F.WIG D8 /r`):
  `DEST[i+7:i] := SaturateToUnsignedByte (SRC1[i+7:i] - SRC2[i+7:i])`.
* VPANDD ("PAND", `66.0F.W0 DB /r`): `DEST[i+31:i] := SRC1[i+31:i] BITWISE AND
  SRC2[i+31:i]`; VPANDND ("PANDN", `66.0F.W0 DF /r`): `((NOT SRC1[i+31:i]) AND
  SRC2[i+31:i])`; VPXORD ("PXOR", `66.0F.W0 EF /r`): `BITWISE XOR`; VPORD
  ("POR", `66.0F.W0 EB /r`): `BITWISE OR`.
* VPMAXUD ("PMAXUD/PMAXUQ", `66.0F38.W0 3F /r`): `IF SRC1[i+31:i] >
  SRC2[i+31:i] THEN DEST[i+31:i] := SRC1[i+31:i]; ELSE DEST[i+31:i] :=
  SRC2[i+31:i]; FI`, and VPMAXUB ("PMAXUB/PMAXUW", `66.0F.WIG DE /r`) the same
  on bytes, both unsigned.
* VPSADBW ("PSADBW", `66.0F.WIG F6 /r`): in each quadword, the sum of the
  absolute differences of its eight unsigned bytes, zero-extended.
* VPMADDUBSW ("PMADDUBSW", `66.0F38.WIG 04 /r`): `DEST[i+15:i] :=
  SaturateToSignedWord(SRC2[i+15:i+8]* SRC1[i+15:i+8] + SRC2[i+7:i]*SRC1[i+7:i])`,
  the bytes of `SRC1` unsigned and those of `SRC2` signed.
* VPMADDWD ("PMADDWD", `66.0F.WIG F5 /r`): `DEST[i+31:i] :=
  (SRC2[i+31:i+16]* SRC1[i+31:i+16]) + (SRC2[i+15:i]*SRC1[i+15:i])`. -/
def EBinOp.sse : EBinOp → XBinOp
  | .vpaddq => .paddq | .vpsubq => .psubq | .vpxorq => .pxor | .vpandq => .pand | .vporq => .por | .vpshufb => .pshufb
  | .vpaddb => .paddb | .vpaddw => .paddw | .vpsubb => .psubb
  | .vpsubusb => .psubusb | .vpandd => .pand | .vpandnd => .pandn | .vpxord => .pxor | .vpord => .por
  | .vpmaxud => .pmaxud | .vpmaxub => .pmaxub | .vpsadbw => .psadbw
  | .vpmaddubsw => .pmaddubsw | .vpmaddwd => .pmaddwd

/-- Whether an instruction of `EBinOp` acts on bytes or words, whose EVEX
forms need AVX512BW (SDM Vol. 2, each instruction's "CPUID Feature Flag"),
where those of doublewords and quadwords need AVX512F. -/
def EBinOp.bw : EBinOp → Bool
  | .vpshufb | .vpaddb | .vpaddw | .vpsubb | .vpsubusb | .vpmaxub | .vpsadbw | .vpmaddubsw | .vpmaddwd => true
  | .vpaddq | .vpsubq | .vpxorq | .vpandq | .vporq | .vpandd | .vpandnd | .vpxord | .vpord | .vpmaxud => false

/-- As `EBinOp.bw`, of the shifts by an immediate. -/
def ZShiftOp.bw : ZShiftOp → Bool
  | .vpsllw | .vpsrlw => true
  | .vpsllq | .vpsrlq | .vpslld | .vpsrld | .vpsrad => false

/-- Lane `i` (bits `128i+127:128i`, `i` 0 or 1) of a 256-bit value. -/
def lane256 (x : BitVec 256) (i : Nat) : BitVec 128 := x.extractLsb' (128 * i) 128

/-- `f` on each 128-bit lane of `a` and `b`. -/
def lanes256 (f : BitVec 128 → BitVec 128 → BitVec 128) (a b : BitVec 256) : BitVec 256 :=
  f (lane256 a 1) (lane256 b 1) ++ f (lane256 a 0) (lane256 b 0)

/-- SDM Vol. 2, "VALIGND/VALIGNQ—Align Doubleword/Quadword Vectors", VALIGNQ
with `(KL, VL) = (4, 256)` (`EVEX.256.66.0F3A.W1 03 /r ib`), no write mask
and a register `SRC2`: `TMP_DEST[511:0] := (SRC1[255:0] << 256) |
SRC2[255:0]; TMP_DEST[511:0] := TMP_DEST[511:0] >> (imm8[1:0] * 64)`, and
`DEST[i+63:i] := TMP_DEST[i+63:i]` for each quadword `j` from 0 to 3. -/
def alignQwords (a b : BitVec 256) (imm : BitVec 8) : BitVec 256 :=
  ((a ++ b) >>> (64 * (imm.toNat % 4))).extractLsb' 0 256

/-- EVEX-encoded instructions with 256-bit operands (or, for `vmovq`, a
128-bit destination) that write only a vector register. -/
inductive EOp
  /-- `vop ymm1, ymm2, ymm3` -/
  | bin (op : EBinOp) (dst src1 src2 : VReg)
  /-- `vpsllq ymm1, ymm2, imm8` (`EVEX.256.66.0F.W1 73 /6 ib`), `vpsrlq
  ymm1, ymm2, imm8` (`EVEX.256.66.0F.W1 73 /2 ib`), or `vpslld`, `vpsrld` and
  `vpsrad` (`EVEX.256.66.0F.W0 72 /6`, `/2` and `/4 ib`) -/
  | shift (op : ZShiftOp) (dst src : VReg) (count : BitVec 8)
  /-- `vpermq ymm1, ymm2, imm8` (`EVEX.256.66.0F3A.W1 00 /r ib`) -/
  | vpermq (dst src : VReg) (order : BitVec 8)
  /-- `valignq ymm1, ymm2, ymm3, imm8` (`EVEX.256.66.0F3A.W1 03 /r ib`) -/
  | valignq (dst src1 src2 : VReg) (count : BitVec 8)
  /-- `vpbroadcastq ymm1, xmm2` (`EVEX.256.66.0F38.W1 59 /r`) -/
  | vpbroadcastq (dst src : VReg)
  /-- `vmovq xmm1, r64` (`EVEX.128.66.0F.W1 6E /r`) -/
  | vmovq (dst : VReg) (src : Reg)
  /-- `vmovq xmm1, xmm2` (`EVEX.128.F3.0F.W1 7E /r`) -/
  | vmovqx (dst src : VReg)
  /-- `vpmadd52luq ymm1, ymm2, ymm3` (`EVEX.256.66.0F38.W1 B4 /r`), or with
  `hi` `vpmadd52huq ymm1, ymm2, ymm3` (`EVEX.256.66.0F38.W1 B5 /r`) -/
  | vpmadd52 (hi : Bool) (dst src1 src2 : VReg)
  /-- `vpternlogq ymm1, ymm2, ymm3, imm8` (`EVEX.256.66.0F3A.W1 25 /r ib`) -/
  | vpternlogq (dst src1 src2 : VReg) (imm : BitVec 8)
  /-- `vprorq ymm1, ymm2, imm8` (`EVEX.256.66.0F.W1 72 /0 ib`) -/
  | vprorq (dst src : VReg) (count : BitVec 8)
  /-- `vpsraq ymm1, ymm2, imm8` (`EVEX.256.66.0F.W1 72 /4 ib`) -/
  | vpsraq (dst src : VReg) (count : BitVec 8)
  /-- `vmovdqa64 ymm1, ymm2` (`EVEX.256.66.0F.W1 6F /r`) -/
  | vmovdqa64 (dst src : VReg)
  /-- `vop xmm1, xmm2, xmm3`: the `EVEX.128` form of `bin` -/
  | xbin (op : EBinOp) (dst src1 src2 : VReg)
  /-- `vop xmm1, xmm2, imm8`: the `EVEX.128` form of `shift` -/
  | xshift (op : ZShiftOp) (dst src : VReg) (count : BitVec 8)
  /-- `vpternlogd xmm1, xmm2, xmm3, imm8` (`EVEX.128.66.0F3A.W0 25 /r ib`) -/
  | xternlogd (dst src1 src2 : VReg) (imm : BitVec 8)
  /-- `vextracti32x4 xmm1, ymm2, imm8` (`EVEX.256.66.0F3A.W0 39 /r ib`) -/
  | vextracti32x4 (dst src : VReg) (sel : BitVec 8)
  deriving DecidableEq, Repr

/-- Semantics of the `EVEX.256` instructions (see the module doc for the
zeroing of the bits above the vector length, `State.setVy`):

* `bin`: `EBinOp.sse` on each lane.
* `shift`: SDM Vol. 2, "PSLLW/PSLLD/PSLLQ" and "PSRLW/PSRLD/PSRLQ", "VPSLLQ
  (EVEX versions, imm8)": `DEST[i+63:i] := LOGICAL_LEFT_SHIFT_QWORDS(SRC1[i+63:i],
  imm8)` for each quadword (no write mask, a register source), and VPSRLQ
  likewise with `LOGICAL_RIGHT_SHIFT_QWORDS`: on each lane what PSLLQ and
  PSRLQ compute (a count above 63 gives zero).
* `vpermq`: SDM Vol. 2, "VPERMQ—Qwords Element Permutation", "VPERMQ (EVEX -
  imm8 control forms)" with `(KL, VL) = (4, 256)`: `TMP_DEST[63:0] :=
  (SRC[255:0] >> (IMM8[1:0] * 64))[63:0]`, …, `TMP_DEST[255:192] :=
  (SRC[255:0] >> (IMM8[7:6] * 64))[63:0]`, which is what the VEX.256 form
  computes (`permQwords`).
* `valignq`: `alignQwords`.
* `vpbroadcastq`: SDM Vol. 2, "VPBROADCAST", "VPBROADCASTQ (EVEX encoded
  versions)" with `(KL, VL) = (4, 256)`: `DEST[i+63:i] := SRC[63:0]` for each
  quadword.
* `vmovq`: SDM Vol. 2, "MOVD/MOVQ", "VMOVQ (EVEX encoded version, load)":
  `DEST[63:0] := SRC[63:0]; DEST[MAXVL-1:64] := 0`.
* `vmovqx`: SDM Vol. 2, "MOVQ—Move Quadword", "VMOVQ (EVEX.128.F3.0F.W1 7E)
  with XMM register source and destination": `DEST[63:0] := SRC[63:0];
  DEST[MAXVL-1:64] := 0`.
* `vpmadd52`: SDM Vol. 2, "VPMADD52LUQ" and "VPMADD52HUQ" with `(KL, VL) =
  (4, 256)`, no write mask and a register `SRC3`: `madd52` on each lane.
* `vpternlogq`: SDM Vol. 2, "VPTERNLOGD/VPTERNLOGQ—Bitwise Ternary Logic",
  "VPTERNLOGQ (EVEX encoded versions)" with `(KL, VL) = (4, 256)`, no write
  mask and a register `SRC2`: `FOR k := 0 TO 63 … DEST[j][k] :=
  imm[(DEST[i+k] << 2) + (SRC1[ i+k ] << 1) + SRC2[ i+k ]]` for each
  quadword `j` (`i := j * 64`): bit by bit, as VPTERNLOGD, so `ternlog` on
  each lane.
* `vprorq`: SDM Vol. 2, "VPRORD/VPRORVD/VPRORQ/VPRORVQ—Bit Rotate Right",
  "VPRORQ (EVEX encoded versions, imm8)" with `(KL, VL) = (4, 256)`, no write
  mask and a register source: `DEST[i+63:i] := RIGHT_ROTATE_QWORDS(SRC1[i+63:i],
  imm8)` for each quadword, so `rorQwords` on each lane.
* `vpsraq`: SDM Vol. 2, "PSRAW/PSRAD/PSRAQ—Shift Packed Data Right
  Arithmetic", "VPSRAQ (EVEX versions, imm8)" with `(KL, VL) = (4, 256)`, no
  write mask and a register source: `DEST[i+63:i] :=
  ARITHMETIC_RIGHT_SHIFT_QWORDS1(SRC1[i+63:i], imm8)` for each quadword, so
  `sraQwords` on each lane.
* `vmovdqa64`: SDM Vol. 2, "MOVDQA,VMOVDQA32/64—Move Aligned Packed Integer
  Values", "VMOVDQA64 (EVEX encoded versions, register-copy form)" with
  `(KL, VL) = (4, 256)` and no write mask: `DEST[i+63:i] := SRC[i+63:i]` for
  each quadword, and `DEST[MAXVL-1:VL] := 0`.
* `xbin`, `xshift`, `xternlogd`: the same pseudocode as `bin`, `shift` and
  VPTERNLOGD (`ternlog`) with `VL = 128`: the operation on lane 0, and
  `DEST[MAXVL-1:128] := 0`.
* `vextracti32x4`: SDM Vol. 2, "VEXTRACTI128/VEXTRACTI32x4/…", "VEXTRACTI32x4
  (EVEX encoded versions) when destination is a register" with `VL = 256` and
  no write mask: `CASE (imm8[0]) OF 0: TMP_DEST[127:0] := SRC1[127:0]; 1:
  TMP_DEST[127:0] := SRC1[255:128]; ESAC`, `DEST[MAXVL-1:128] := 0`. -/
def EOp.exec : EOp → State → State
  | .bin op d a b, s => s.setVy d (lanes256 op.sse.eval (s.vy a) (s.vy b))
  | .shift op d a n, s =>
    s.setVy d (lanes256 (fun x _ => op.sse.eval x n) (s.vy a) (s.vy a))
  | .vpermq d a o, s => s.setVy d (permQwords (s.vy a) o)
  | .valignq d a b n, s => s.setVy d (alignQwords (s.vy a) (s.vy b) n)
  | .vpbroadcastq d a, s =>
    let q := qword256 (s.vy a) 0
    s.setVy d (q ++ q ++ q ++ q)
  | .vmovq d r, s => s.setVy d ((0 : BitVec 192) ++ s.gpr r)
  | .vmovqx d r, s => s.setVy d ((0 : BitVec 192) ++ qword256 (s.vy r) 0)
  | .vpmadd52 hi d a b, s =>
    let dv := s.vy d
    let av := s.vy a
    let bv := s.vy b
    s.setVy d (madd52 hi (lane256 dv 1) (lane256 av 1) (lane256 bv 1) ++
      madd52 hi (lane256 dv 0) (lane256 av 0) (lane256 bv 0))
  | .vpternlogq d a b n, s =>
    let dv := s.vy d
    let av := s.vy a
    let bv := s.vy b
    s.setVy d (ternlog (lane256 dv 1) (lane256 av 1) (lane256 bv 1) n ++
      ternlog (lane256 dv 0) (lane256 av 0) (lane256 bv 0) n)
  | .vprorq d a n, s => s.setVy d (lanes256 (fun x _ => rorQwords x n) (s.vy a) (s.vy a))
  | .vpsraq d a n, s => s.setVy d (lanes256 (fun x _ => sraQwords x n) (s.vy a) (s.vy a))
  | .vmovdqa64 d a, s => s.setVy d (s.vy a)
  | .xbin op d a b, s => s.setVy d ((0 : BitVec 128) ++ op.sse.eval (lane256 (s.vy a) 0) (lane256 (s.vy b) 0))
  | .xshift op d a n, s => s.setVy d ((0 : BitVec 128) ++ op.sse.eval (lane256 (s.vy a) 0) n)
  | .xternlogd d a b n, s =>
    s.setVy d ((0 : BitVec 128) ++ ternlog (lane256 (s.vy d) 0) (lane256 (s.vy a) 0) (lane256 (s.vy b) 0) n)
  | .vextracti32x4 d a n, s => s.setVy d ((0 : BitVec 128) ++ lane256 (s.vy a) (n.toNat % 2))

/-! ## `EVEX.512` forms, on `zmm0`–`zmm31`

The forms with 512-bit operands (`EVEX.L'L = 10`) of instructions above, and
`vinserti64x4`, of all thirty-two registers (`VReg`), unmasked and without
embedded broadcast: each writes all 512 bits of its destination. -/

namespace State

/-- Lane `i` (bits `128i+127:128i`, `i` from 0 to 3) of `zmm` register `r`,
of all thirty-two. -/
def vz (s : State) : VReg → Nat → BitVec 128
  | .lo r, i => s.zlane r i
  | .hi r, i => s.zlaneH r i

/-- Write the four lanes of the destination of an unmasked `EVEX.512`
instruction, of all thirty-two registers (`setZ`, `setZH`). -/
def setVz (s : State) (r : VReg) (l0 l1 l2 l3 : BitVec 128) : State :=
  match r with
  | .lo r => s.setZ r l0 l1 l2 l3
  | .hi r => s.setZH r l0 l1 l2 l3

end State

/-- SDM Vol. 2, "VINSERTI128/VINSERTI32x4/VINSERTI64x2/VINSERTI32x8/
VINSERTI64x4—Insert Packed Integer Values", "VINSERTI64x4 (EVEX.512 Encoded
Version)", no write mask: `TEMP_DEST[VL-1:0] := SRC1[VL-1:0]; CASE (imm8[0])
OF 0: TMP_DEST[255:0] := SRC2[255:0]; 1: TMP_DEST[511:256] := SRC2[255:0];
ESAC`, and `DEST` is `TMP_DEST`. Here `a i` is lane `i` of `SRC1`, `b` the
256 bits of `SRC2` (`ymm3/m256`), and the result is lane `j` of `DEST`. -/
def insert64x4 (a : Nat → BitVec 128) (b : BitVec 256) (imm : BitVec 8) (j : Nat) : BitVec 128 :=
  if imm.getLsbD 0 then (if j < 2 then a j else lane256 b (j - 2))
  else (if j < 2 then lane256 b j else a j)

/-- `EVEX.512` instructions `vop zmm1, zmm2, zmm3` on doublewords, as
`ZBinOp`'s of the same names, of all thirty-two registers. -/
inductive E5DOp | vpaddd | vpsubd | vpminud | vpmuldq | vpmulld
  deriving DecidableEq, Repr

/-- The instruction of `ZBinOp` that `op` is, with the same encoding but for
its register specifiers: SDM Vol. 2, "PADDB/PADDW/PADDD/PADDQ" (VPADDD,
`EVEX.512.66.0F.W0 FE /r`), "PSUBB/PSUBW/PSUBD" (VPSUBD, `EVEX.512.66.0F.W0
FA /r`), "PMINUD/PMINUQ" (VPMINUD, `EVEX.512.66.0F38.W0 3B /r`), "PMULDQ"
(VPMULDQ, `EVEX.512.66.0F38.W1 28 /r`) and "PMULLD/PMULLQ" (VPMULLD,
`EVEX.512.66.0F38.W0 40 /r`). -/
def E5DOp.zbin : E5DOp → ZBinOp
  | .vpaddd => .vpaddd | .vpsubd => .vpsubd | .vpminud => .vpminud | .vpmuldq => .vpmuldq | .vpmulld => .vpmulld

/-- Doubleword `j` (bits `32j+31:32j`, for `j` from 0 to 15) of `zmm r`, of
all thirty-two: `State.zdword`. -/
def State.vzdword (s : State) (r : VReg) (j : Nat) : BitVec 32 := dword (s.vz r (j / 4)) (j % 4)

/-- `State.perm2Dword` (VPERMT2D, whose pseudocode it quotes) of all
thirty-two registers: doubleword `j` of the result, of `DEST` (`zmm1`, the
first table) `d`, `SRC1` (`zmm2`, the indices) `a` and `SRC2` (`zmm3`, the
second table) `b`. -/
def State.vperm2Dword (s : State) (d a b : VReg) (j : Nat) : BitVec 32 :=
  let k := (s.vzdword a j).toNat % 32
  if k < 16 then s.vzdword d k else s.vzdword b (k - 16)

/-- Quadword `j` (bits `64j+63:64j`, for `j` from 0 to 7) of the 512 bits
whose lane `i` is `a i`. -/
def zqwordOf (a : Nat → BitVec 128) (j : Nat) : BitVec 64 := qword (a (j / 2)) (j % 2)

/-- Quadword `j` (bits `64j+63:64j`, for `j` from 0 to 7) of `zmm r`, of all
thirty-two. -/
def State.vzqword (s : State) (r : VReg) (j : Nat) : BitVec 64 := zqwordOf (s.vz r) j

/-- SDM Vol. 2, "VPERMI2W/D/Q/PS/PD", "VPERMI2Q/VPERMI2PD (EVEX encoded
versions)" with `VL = 512` (`KL = 8`, `id := 2`), no write mask and a
register `SRC2`: `TMP_DEST := DEST; FOR j := 0 TO KL-1: i := j * 64; off :=
64*TMP_DEST[i+id:i]; DEST[i+63:i] := TMP_DEST[i+id+1] ? SRC2[off+63:off] :
SRC1[off+63:off]`: quadword `j` of the result, of `DEST` (the indices) `d`,
`SRC1` `a` and `SRC2` `b`. -/
def State.vperm2Qword (s : State) (d a b : VReg) (j : Nat) : BitVec 64 :=
  let k := (s.vzqword d j).toNat % 16
  if k < 8 then s.vzqword a k else s.vzqword b (k - 8)

/-- Lane `i` of the 512 bits whose quadword `j` is `f j`. -/
def qwordLane (f : Nat → BitVec 64) (i : Nat) : BitVec 128 := f (2 * i + 1) ++ f (2 * i)

/-- Lane `i` of the 512 bits whose doubleword `j` is `f j`. -/
def dwordLane (f : Nat → BitVec 32) (i : Nat) : BitVec 128 :=
  ofDwords (f (4 * i)) (f (4 * i + 1)) (f (4 * i + 2)) (f (4 * i + 3))

/-- SDM Vol. 2, "VALIGND/VALIGNQ—Align Doubleword/Quadword Vectors", VALIGND
with `(KL, VL) = (16, 512)`, no write mask and a register `SRC2`: "The first
source operand and second source operand are concatenated":
`TMP_DEST[1023:0] := (SRC1[511:0] << 512) | SRC2[511:0]; TMP_DEST[1023:0] :=
TMP_DEST[1023:0] >> (32*imm8[3:0])`, and `DEST[i+31:i] := TMP_DEST[i+31:i]`:
element `j` of the result, where `SRC1` has the `kl` elements `a` and `SRC2`
the elements `b`, is the concatenation's element `j + imm8[3:0]`. VALIGNQ,
with `(KL, VL) = (8, 512)`, is the same on quadwords: `TMP_DEST[1023:0] >>
(64*imm8[2:0])`. -/
def alignElts {w : Nat} (kl : Nat) (a b : Nat → BitVec w) (imm : BitVec 8) (j : Nat) : BitVec w :=
  let k := j + imm.toNat % kl
  if k < kl then b k else a (k - kl)

/-- SDM Vol. 2, "GF2P8AFFINEQB—Galois Field Affine Transformation", for one
lane: `define parity(x): t := 0; FOR i := 0 to 7: t = t xor x.bit[i]; return
t`, `define affine_byte(tsrc2qw, src1byte, imm): FOR i := 0 to 7:
retbyte.bit[i] := parity(tsrc2qw.byte[7-i] AND src1byte) XOR imm8.bit[i]`, and
byte `j` of the result is `affine_byte` of the quadword of `SRC2` that holds
byte `j`, and byte `j` of `SRC1` (no write mask, a register `SRC2`). -/
def affineBytes (x m : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  ofBytes fun j => ofBits8 fun i =>
    let t := byte m (8 * (j / 8) + (7 - i)) &&& byte x j
    (t.getLsbD 0 ^^ t.getLsbD 1 ^^ t.getLsbD 2 ^^ t.getLsbD 3 ^^ t.getLsbD 4 ^^ t.getLsbD 5 ^^ t.getLsbD 6 ^^
      t.getLsbD 7) ^^ imm.getLsbD i

/-- The element a broadcast from a general-purpose register repeats: its low
byte, word or doubleword, or all of it. -/
inductive BcstSize | b | w | d | q
  deriving DecidableEq, Repr

/-- SDM Vol. 2, "VPBROADCASTB/W/D/Q—Load With Broadcast Integer Data From
General Purpose Register", "VPBROADCASTB (EVEX encoded versions)" with `VL =
512` and no write mask: `DEST[i+7:i] := SRC[7:0]` for each byte, and likewise
`SRC[15:0]` for each word, `SRC[31:0]` for each doubleword and `SRC[63:0]` for
each quadword: each lane of the result. -/
def BcstSize.lane (z : BcstSize) (v : BitVec 64) : BitVec 128 :=
  match z with
  | .b => ofBytes fun _ => v.setWidth 8
  | .w => ofWords fun _ => v.setWidth 16
  | .d => ofDwords (v.setWidth 32) (v.setWidth 32) (v.setWidth 32) (v.setWidth 32)
  | .q => v ++ v

/-- EVEX-encoded instructions with 512-bit operands (for `vinserti64x4`, a
256-bit second source, and for the moves that widen, narrow or broadcast a
smaller source or destination) that write only a vector register. -/
inductive E5Op
  /-- `vop zmm1, zmm2, zmm3`: `vpaddq` (`EVEX.512.66.0F.W1 D4 /r`), `vpxorq`
  (`EF /r`), `vpandq` (`DB /r`), `vporq` (`EB /r`) or `vpshufb`
  (`EVEX.512.66.0F38.WIG 00 /r`) -/
  | bin (op : EBinOp) (dst src1 src2 : VReg)
  /-- `vpsllq zmm1, zmm2, imm8` (`EVEX.512.66.0F.W1 73 /6 ib`), `vpsrlq
  zmm1, zmm2, imm8` (`EVEX.512.66.0F.W1 73 /2 ib`), or `vpslld`, `vpsrld` and
  `vpsrad` (`EVEX.512.66.0F.W0 72 /6`, `/2` and `/4 ib`) -/
  | shift (op : ZShiftOp) (dst src : VReg) (count : BitVec 8)
  /-- `vpermq zmm1, zmm2, imm8` (`EVEX.512.66.0F3A.W1 00 /r ib`) -/
  | vpermq (dst src : VReg) (order : BitVec 8)
  /-- `vpmadd52luq zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W1 B4 /r`), or with
  `hi` `vpmadd52huq zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W1 B5 /r`) -/
  | vpmadd52 (hi : Bool) (dst src1 src2 : VReg)
  /-- `vinserti64x4 zmm1, zmm2, ymm3, imm8` (`EVEX.512.66.0F3A.W1 3A /r ib`) -/
  | vinserti64x4 (dst src1 src2 : VReg) (imm : BitVec 8)
  /-- `vpternlogq zmm1, zmm2, zmm3, imm8` (`EVEX.512.66.0F3A.W1 25 /r ib`) -/
  | vpternlogq (dst src1 src2 : VReg) (imm : BitVec 8)
  /-- `vprorq zmm1, zmm2, imm8` (`EVEX.512.66.0F.W1 72 /0 ib`) -/
  | vprorq (dst src : VReg) (count : BitVec 8)
  /-- `vpsraq zmm1, zmm2, imm8` (`EVEX.512.66.0F.W1 72 /4 ib`) -/
  | vpsraq (dst src : VReg) (count : BitVec 8)
  /-- `vmovdqa64 zmm1, zmm2` (`EVEX.512.66.0F.W1 6F /r`) -/
  | vmovdqa64 (dst src : VReg)
  /-- `vop zmm1, zmm2, zmm3`: see `E5DOp.zbin` -/
  | dbin (op : E5DOp) (dst src1 src2 : VReg)
  /-- `vpermt2d zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W0 7E /r`) -/
  | vpermt2d (dst idx src : VReg)
  /-- `vpsllvd zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W0 47 /r`), `vpsllvq`
  (`EVEX.512.66.0F38.W1 47 /r`), `vpsrlvd` (`EVEX.512.66.0F38.W0 45 /r`) or
  `vpsrlvq` (`EVEX.512.66.0F38.W1 45 /r`): the counts are in `src2` -/
  | vvar (op : VVarOp) (dst src1 src2 : VReg)
  /-- `valignd zmm1, zmm2, zmm3, imm8` (`EVEX.512.66.0F3A.W0 03 /r ib`) -/
  | valignd (dst src1 src2 : VReg) (count : BitVec 8)
  /-- `valignq zmm1, zmm2, zmm3, imm8` (`EVEX.512.66.0F3A.W1 03 /r ib`) -/
  | valignq (dst src1 src2 : VReg) (count : BitVec 8)
  /-- `vpternlogd zmm1, zmm2, zmm3, imm8` (`EVEX.512.66.0F3A.W0 25 /r ib`) -/
  | vpternlogd (dst src1 src2 : VReg) (imm : BitVec 8)
  /-- `vpermd zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W0 36 /r`) -/
  | vpermd (dst idx src : VReg)
  /-- `vpermi2d zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W0 76 /r`): the indices
  are in `dst` -/
  | vpermi2d (dst src1 src2 : VReg)
  /-- `vprolvq zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W1 15 /r`): the counts
  are in `src2` -/
  | vprolvq (dst src1 src2 : VReg)
  /-- `vpermq zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W1 36 /r`): the indices
  are in `idx` -/
  | vpermqv (dst idx src : VReg)
  /-- `vpermi2q zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W1 76 /r`): the indices
  are in `dst` -/
  | vpermi2q (dst src1 src2 : VReg)
  /-- `vpmovzxbd zmm1, xmm2` (`EVEX.512.66.0F38.WIG 31 /r`) -/
  | vpmovzxbd (dst src : VReg)
  /-- `vpmovzxbw zmm1, ymm2` (`EVEX.512.66.0F38.WIG 30 /r`) -/
  | vpmovzxbw (dst src : VReg)
  /-- `vextracti32x4 xmm1, zmm2, imm8` (`EVEX.512.66.0F3A.W0 39 /r ib`) -/
  | vextracti32x4 (dst src : VReg) (sel : BitVec 8)
  /-- `vextracti64x4 ymm1, zmm2, imm8` (`EVEX.512.66.0F3A.W1 3B /r ib`) -/
  | vextracti64x4 (dst src : VReg) (sel : BitVec 8)
  /-- `vgf2p8affineqb zmm1, zmm2, zmm3, imm8` (`EVEX.512.66.0F3A.W1 CE /r
  ib`): the matrices are in `src2` -/
  | vgf2p8affineqb (dst src1 src2 : VReg) (imm : BitVec 8)
  /-- `vpbroadcastb zmm1, r32` (`EVEX.512.66.0F38.W0 7A /r`), `vpbroadcastw
  zmm1, r32` (`EVEX.512.66.0F38.W0 7B /r`), `vpbroadcastd zmm1, r32`
  (`EVEX.512.66.0F38.W0 7C /r`) or `vpbroadcastq zmm1, r64`
  (`EVEX.512.66.0F38.W1 7C /r`) -/
  | vpbroadcastr (size : BcstSize) (dst : VReg) (src : Reg)
  deriving DecidableEq, Repr

/-- Semantics of the `EVEX.512` instructions on registers: what `ZOp.exec`
gives the forms it has for `zmm0`–`zmm15`, of all thirty-two registers. SDM
Vol. 2 (no flags are affected, there is no write mask, and all of
`DEST[511:0]` is written):

* `bin`: `EBinOp.sse` on each lane: the "EVEX encoded versions" pseudocode
  of "PADDB/PADDW/PADDD/PADDQ", "PXOR", "PAND" and "POR" with `(KL, VL) =
  (8, 512)` and a register `SRC2`, `DEST[i+63:i] := SRC1[i+63:i] op
  SRC2[i+63:i]` for each of the eight quadwords.
* `shift`: "PSLLW/PSLLD/PSLLQ" and "PSRLW/PSRLD/PSRLQ", "VPSLLQ (EVEX
  versions, imm8)" and "VPSRLQ (EVEX versions, imm8)" with `(KL, VL) = (8,
  512)` and a register source: each quadword shifted by `imm8` (a count above
  63 gives zero), which on each lane is what PSLLQ and PSRLQ compute
  (`ZShiftOp.sse`); likewise each doubleword for VPSLLD, VPSRLD and VPSRAD
  (`(KL, VL) = (16, 512)`), what PSLLD, PSRLD and PSRAD compute.
* `vpermq`: "VPERMQ—Qwords Element Permutation", "VPERMQ (EVEX - imm8 control
  forms)" with `VL = 512` (quoted at `ZOp.exec`): each 256-bit half of `DEST`
  is the same half of `SRC` permuted as the VEX.256 form permutes a register
  (`permQwords`).
* `vpmadd52`: "VPMADD52LUQ" and "VPMADD52HUQ" with `(KL, VL) = (8, 512)` and a
  register `SRC3` (quoted at `ZOp.exec`): `madd52` on each lane.
* `vinserti64x4`: `insert64x4`, with `SRC2` the 256 bits of `ymm3`.
* `vpternlogq`: "VPTERNLOGD/VPTERNLOGQ—Bitwise Ternary Logic", "VPTERNLOGQ
  (EVEX encoded versions)" with `(KL, VL) = (8, 512)` and a register `SRC2`
  (quoted at `EOp.exec`): bit by bit, so `ternlog` on each lane.
* `vprorq`: "VPRORD/VPRORVD/VPRORQ/VPRORVQ—Bit Rotate Right", "VPRORQ (EVEX
  encoded versions, imm8)" with `(KL, VL) = (8, 512)` and a register source
  (quoted at `EOp.exec`): `rorQwords` on each lane.
* `vpsraq`: "PSRAW/PSRAD/PSRAQ—Shift Packed Data Right Arithmetic", "VPSRAQ
  (EVEX versions, imm8)" with `(KL, VL) = (8, 512)`, no write mask and a
  register source (quoted at `EOp.exec`): `sraQwords` on each lane.
* `vmovdqa64`: "MOVDQA,VMOVDQA32/64—Move Aligned Packed Integer Values",
  "VMOVDQA64 (EVEX encoded versions, register-copy form)" with `(KL, VL) =
  (8, 512)` and no write mask: `DEST[i+63:i] := SRC[i+63:i]` for each
  quadword.
* `dbin`: what `ZOp.zbin` gives the same instruction (`ZBinOp.sse`), with
  `(KL, VL) = (16, 512)` and a register `SRC2`: VPADDD, VPSUBD and VPMINUD
  `DEST[i+31:i] := SRC1[i+31:i] op SRC2[i+31:i]` for each doubleword
  (modulo `2^32`; the unsigned minimum); VPMULLD the low 32 bits of each
  product; VPMULDQ (`(KL, VL) = (8, 512)`) `DEST[i+63:i] :=
  SignExtend64(SRC1[i+31:i]) * SignExtend64(SRC2[i+31:i])` for each quadword.
* `vpermt2d`: see `State.vperm2Dword`.
* `vvar`: "VPSLLVW/VPSLLVD/VPSLLVQ" and "VPSRLVW/VPSRLVD/VPSRLVQ", "VPSLLVD
  (EVEX encoded version)" with `(KL, VL) = (16, 512)`, no write mask and a
  register `SRC2`: `DEST[i+31:i] := ZeroExtend(SRC1[i+31:i] <<
  SRC2[i+31:i])` for each doubleword, and likewise for the others, where "if
  the unsigned integer value specified in the respective data element of the
  second source operand is greater than […] 31 (for doublewords), or 63 (for
  a quadword), then the destination data element are written with 0":
  `VVarOp.eval` on each lane.
* `valignd`, `valignq`: `alignElts`, each element of the destination.
* `vpermi2d`: "VPERMI2W/D/Q/PS/PD", "VPERMI2D/VPERMI2PS (EVEX encoded
  versions)" with `VL = 512` (`KL = 16`, `id := 3`), no write mask and a
  register `SRC2`: `TMP_DEST := DEST; FOR j := 0 TO KL-1: i := j * 32; off :=
  32*TMP_DEST[i+id:i]; DEST[i+31:i] := TMP_DEST[i+id+1] ? SRC2[off+31:off] :
  SRC1[off+31:off]`: what VPERMT2D gives (`State.vperm2Dword`), but the
  indices are in `DEST` and the first table is `SRC1`.
* `vprolvq`: "VPROLD/VPROLVD/VPROLQ/VPROLVQ—Bit Rotate Left", "VPROLVQ (EVEX
  encoded version)" with `(KL, VL) = (8, 512)`, no write mask and a register
  `SRC2`: `DEST[i+63:i] := LEFT_ROTATE_QWORDS(SRC1[i+63:i], SRC2[i+63:i])`
  for each quadword: `rolvQwords` on each lane.
* `vpermqv`: "VPERMB/VPERMW/VPERMD/VPERMQ", "VPERMQ (EVEX encoded versions)"
  with `VL = 512` (`KL = 8`, `n := 2`), no write mask and a register `SRC2`:
  `DEST[i+63:i] := SRC2[64*SRC1[i+n:i]+63:64*SRC1[i+n:i]]`.
* `vpermi2q`: see `State.vperm2Qword`.
* `vpternlogd`: as `vpternlogq`, bit by bit.
* `vpermd`: "VPERMB/VPERMW/VPERMD/VPERMQ", "VPERMD (EVEX encoded versions)"
  with `VL = 512` (`KL = 16`, `n := 3`), no write mask and a register `SRC2`:
  `DEST[i+31:i] := SRC2[32*SRC1[i+n:i]+31:32*SRC1[i+n:i]]`.
* `vpmovzxbd`, `vpmovzxbw`: "PMOVZX", "VPMOVZXBD (EVEX encoded versions)" and
  "VPMOVZXBW (EVEX encoded versions)" with `VL = 512` and no write mask:
  doubleword (or word) `j` of `DEST` is byte `j` of `SRC`, zero-extended.
* `vextracti32x4`, `vextracti64x4`: "VEXTRACTI128/VEXTRACTI32x4/…", "when
  destination is a register", with `VL = 512` and no write mask: the 128 bits
  that `imm8[1:0]` selects, or the 256 that `imm8[0]` does, and the rest of
  `DEST[MAXVL-1:0]` is zeroed.
* `vgf2p8affineqb`: `affineBytes` on each lane.
* `vpbroadcastr`: `BcstSize.lane`, in every lane. -/
def E5Op.exec : E5Op → State → State
  | .bin op d a b, s =>
    let f (i : Nat) := op.sse.eval (s.vz a i) (s.vz b i)
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .shift op d r n, s =>
    let f (i : Nat) := op.sse.eval (s.vz r i) n
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpermq d r o, s =>
    let lo := permQwords (s.vz r 1 ++ s.vz r 0) o
    let hi := permQwords (s.vz r 3 ++ s.vz r 2) o
    s.setVz d (lo.extractLsb' 0 128) (lo.extractLsb' 128 128) (hi.extractLsb' 0 128)
      (hi.extractLsb' 128 128)
  | .vpmadd52 hi d a b, s =>
    let f (i : Nat) := madd52 hi (s.vz d i) (s.vz a i) (s.vz b i)
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vinserti64x4 d a b n, s =>
    let f := insert64x4 (s.vz a) (s.vy b) n
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpternlogq d a b n, s =>
    let f (i : Nat) := ternlog (s.vz d i) (s.vz a i) (s.vz b i) n
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vprorq d r n, s =>
    let f (i : Nat) := rorQwords (s.vz r i) n
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpsraq d r n, s =>
    let f (i : Nat) := sraQwords (s.vz r i) n
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vmovdqa64 d r, s => s.setVz d (s.vz r 0) (s.vz r 1) (s.vz r 2) (s.vz r 3)
  | .dbin op d a b, s =>
    let f (i : Nat) := op.zbin.sse.eval (s.vz a i) (s.vz b i)
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpermt2d d a b, s =>
    let f (i : Nat) := ofDwords (s.vperm2Dword d a b (4 * i)) (s.vperm2Dword d a b (4 * i + 1))
      (s.vperm2Dword d a b (4 * i + 2)) (s.vperm2Dword d a b (4 * i + 3))
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vvar op d a b, s =>
    let f (i : Nat) := op.eval (s.vz a i) (s.vz b i)
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .valignd d a b n, s =>
    let f := dwordLane (alignElts 16 (s.vzdword a) (s.vzdword b) n)
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .valignq d a b n, s =>
    let q := alignElts 8 (zqwordOf (s.vz a)) (zqwordOf (s.vz b)) n
    s.setVz d (q 1 ++ q 0) (q 3 ++ q 2) (q 5 ++ q 4) (q 7 ++ q 6)
  | .vpternlogd d a b n, s =>
    let f (i : Nat) := ternlog (s.vz d i) (s.vz a i) (s.vz b i) n
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpermd d a b, s =>
    let f := dwordLane fun j => s.vzdword b ((s.vzdword a j).toNat % 16)
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpermi2d d a b, s =>
    let f := dwordLane (s.vperm2Dword a d b)
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vprolvq d a b, s =>
    let f (i : Nat) := rolvQwords (s.vz a i) (s.vz b i)
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpermqv d a b, s =>
    let f := qwordLane fun j => s.vzqword b ((s.vzqword a j).toNat % 8)
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpermi2q d a b, s =>
    let f := qwordLane (s.vperm2Qword d a b)
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpmovzxbd d r, s =>
    let f := dwordLane fun j => (byte (s.vz r 0) j).setWidth 32
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpmovzxbw d r, s =>
    let f (i : Nat) := ofWords fun k => (byte (s.vz r (i / 2)) (8 * (i % 2) + k)).setWidth 16
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vextracti32x4 d r n, s => s.setVz d (s.vz r (n.toNat % 4)) 0 0 0
  | .vextracti64x4 d r n, s =>
    let i := 2 * (n.toNat % 2)
    s.setVz d (s.vz r i) (s.vz r (i + 1)) 0 0
  | .vgf2p8affineqb d a b n, s =>
    let f (i : Nat) := affineBytes (s.vz a i) (s.vz b i) n
    s.setVz d (f 0) (f 1) (f 2) (f 3)
  | .vpbroadcastr z d r, s =>
    let x := z.lane (s.gpr r)
    s.setVz d x x x x

/-! ## Instructions for public data only

Intel's guidance does not list the instructions of `EPubOp` and `EPubLoadOp`
among those whose timing does not depend on their data operands. They leak
all their operands (`EPubOp.inputs`, `EPubLoadOp.inputs`), so code that gives
them secret data is not constant time. -/

/-- The 64 bits whose bit `j` is `f j`. -/
def ofBits64 (f : Nat → Bool) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 64).foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0)

/-- Byte `j` (bits `8j+7:8j`, for `j` from 0 to 63) of the 512 bits whose lane
`i` is `a i`. -/
def zbyteOf (a : Nat → BitVec 128) (j : Nat) : BitVec 8 := byte (a (j / 16)) (j % 16)

/-- The number of bits of `k` below bit `n` that are 1. -/
def onesBelow (k : BitVec 64) (n : Nat) : Nat := (List.range n).countP fun i => k.getLsbD i

/-- `EVEX` instructions on registers for public data only. Those that take a
`mask`, one of `k1`–`k7`, are merging. -/
inductive EPubOp
  /-- `vpermb zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W0 8D /r`): the indices are
  in `idx` -/
  | vpermb (idx src : VReg)
  /-- `vpermb ymm1, ymm2, ymm3` (`EVEX.256.66.0F38.W0 8D /r`) -/
  | ypermb (idx src : VReg)
  /-- `vpermb xmm1, xmm2, xmm3` (`EVEX.128.66.0F38.W0 8D /r`) -/
  | xpermb (idx src : VReg)
  /-- `vpermi2b zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W0 75 /r`): the indices
  are in the destination -/
  | vpermi2b (src1 src2 : VReg)
  /-- `vpmaxsd zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W0 3D /r`) -/
  | vpmaxsd (src1 src2 : VReg)
  /-- `vpmultishiftqb zmm1, zmm2, zmm3` (`EVEX.512.66.0F38.W1 83 /r`): the
  places are in `ctrl` -/
  | vpmultishiftqb (ctrl src : VReg)
  /-- `vpopcntb zmm1, zmm2` (`EVEX.512.66.0F38.W0 54 /r`) -/
  | vpopcntb (src : VReg)
  /-- `vpexpandb zmm1 {k1}, zmm2` (`EVEX.512.66.0F38.W0 62 /r`) -/
  | vpexpandb (mask : KReg) (src : VReg)
  /-- `vpcompressb zmm1 {k1}, zmm2` (`EVEX.512.66.0F38.W0 63 /r`) -/
  | vpcompressb (mask : KReg) (src : VReg)
  deriving DecidableEq, Repr

/-- The register whose number is in `EVEX.aaa`, if it has a write mask. -/
def EPubOp.mask : EPubOp → Option KReg
  | .vpexpandb k _ | .vpcompressb k _ => some k
  | _ => none

/-- Lane `i` of what it writes to `zmm d`. SDM Vol. 2, with `VL = 512` but for
`ypermb` (256) and `xpermb` (128), which zero `DEST[MAXVL-1:VL]`; none of them
affects the flags:

* "VPERMB": `id := SRC1[j*8 + n : j*8]; DEST[j*8 + 7: j*8] := SRC2[id*8 +7:
  id*8]`, `n` 5, 4 or 3 for `VL` 512, 256 or 128.
* "VPERMI2B" (`id := 5`): `off := 8*SRC1[j*8 + id: j*8]; DEST[j*8 + 7: j*8] :=
  TMP_DEST[j*8+id+1]? SRC2[off+7:off] : SRC1[off+7:off]`, where the offset is
  in fact `TMP_DEST`'s, the destination's old value: "Permute bytes in
  zmm3/m512 and zmm2 using byte indexes in zmm1", "In each index byte, the id
  bit for table selection is bit 6/5/4, and bits [5:0]/[4:0]/[3:0] selects
  element within each input table".
* "PMAXSB/PMAXSW/PMAXSD/PMAXSQ", VPMAXSD: `IF SRC1[i+31:i] > SRC2[i+31:i] THEN
  DEST[i+31:i] := SRC1[i+31:i]; ELSE DEST[i+31:i] := SRC2[i+31:i]`, signed.
* "VPMULTISHIFTQB": `tcur := src2.qword[i]; ctrl := src1.qword[i].byte[j] & 63;
  res.bit[k] := tcur.bit[(ctrl+k) mod 64]; DEST.qword[i].byte[j] := res`.
* "VPOPCNT", VPOPCNTB: `DEST.byte[j] := POPCNT(SRC.byte[j])`.
* "VPEXPANDB/VPEXPANDW", VPEXPANDB: `k := 0; FOR j := 0 TO KL-1: IF k1[j] OR *no
  writemask*: DEST.byte[j] := SRC.byte[k]; k := k + 1; ELSE: IF
  *merging-masking*: *DEST.byte[j] remains unchanged*`.
* "VPCOMPRESSB/VCOMPRESSW", VPCOMPRESSB (reg-reg form): `k := 0; FOR j := 0 TO
  KL-1: IF k1[j] OR *no writemask*: DEST.byte[k] := SRC.byte[j]; k := k + 1; IF
  *merging-masking*: *DEST[VL-1:k*8] remains unchanged*`. -/
def EPubOp.lane (op : EPubOp) (s : State) (d : VReg) (i : Nat) : BitVec 128 :=
  match op with
  | .vpermb a b => ofBytes fun j => zbyteOf (s.vz b) ((byte (s.vz a i) j).toNat % 64)
  | .ypermb a b => if i < 2 then ofBytes fun j => zbyteOf (s.vz b) ((byte (s.vz a i) j).toNat % 32) else 0
  | .xpermb a b => if i < 1 then ofBytes fun j => zbyteOf (s.vz b) ((byte (s.vz a i) j).toNat % 16) else 0
  | .vpermi2b a b => ofBytes fun j =>
    let k := (byte (s.vz d i) j).toNat % 128
    if k < 64 then zbyteOf (s.vz a) k else zbyteOf (s.vz b) (k - 64)
  | .vpmaxsd a b =>
    let f (j : Nat) :=
      let x := dword (s.vz a i) j
      let y := dword (s.vz b i) j
      if y.toInt < x.toInt then x else y
    ofDwords (f 0) (f 1) (f 2) (f 3)
  | .vpmultishiftqb a b => ofBytes fun j => ofBits8 fun k =>
    (qword (s.vz b i) (j / 8)).getLsbD (((byte (s.vz a i) j).toNat % 64 + k) % 64)
  | .vpopcntb a => ofBytes fun j => BitVec.ofNat 8 ((List.range 8).countP fun k => (byte (s.vz a i) j).getLsbD k)
  | .vpexpandb k a => ofBytes fun j =>
    if (s.kreg k).getLsbD (16 * i + j) then zbyteOf (s.vz a) (onesBelow (s.kreg k) (16 * i + j))
    else byte (s.vz d i) j
  | .vpcompressb k a => ofBytes fun j =>
    ((((List.range 64).filter fun n => (s.kreg k).getLsbD n).map (zbyteOf (s.vz a)))[16 * i + j]?).getD
      (byte (s.vz d i) j)

/-- The quadwords of all its operands: the registers it reads whole, and the
destination's old value where any of it counts. -/
def EPubOp.inputs (op : EPubOp) (s : State) (d : VReg) : List (BitVec 64) :=
  let q (r : VReg) := (List.range 8).map (zqwordOf (s.vz r))
  match op with
  | .vpermb a b | .ypermb a b | .xpermb a b | .vpmaxsd a b | .vpmultishiftqb a b => q a ++ q b
  | .vpermi2b a b => q d ++ (q a ++ q b)
  | .vpopcntb a => q a
  | .vpexpandb k a | .vpcompressb k a => s.kreg k :: (q d ++ q a)

/-- `EVEX` instructions with a memory source for public data only. -/
inductive EPubLoadOp
  /-- `vpermb ymm1, ymm2, m256` (`EVEX.256.66.0F38.W0 8D /r`), as
  `EPubOp.ypermb` -/
  | ypermb (idx : VReg)
  /-- `vpexpandb zmm1 {k1}{z}, m512` (`EVEX.512.66.0F38.W0 62 /r`), zeroing, of
  one of `k1`–`k7` -/
  | vpexpandb (mask : KReg)
  deriving DecidableEq, Repr

/-- As `EPubOp.mask`. -/
def EPubLoadOp.mask : EPubLoadOp → Option KReg
  | .vpexpandb k => some k
  | .ypermb _ => none

/-- The number of bytes it reads. VPEXPANDB's pseudocode reads `SRC.byte[k]`
for each `k` below the number of ones of the mask, "loads up to 64 byte
integer values […] from the source operand (memory operand)", and "supports
memory fault suppression": the bytes after them are not accessed. -/
def EPubLoadOp.bytes (op : EPubLoadOp) (s : State) : Nat :=
  match op with
  | .ypermb _ => 32
  | .vpexpandb k => onesBelow (s.kreg k) 64

/-- Lane `i` of what it writes, where `m` has the loaded bytes at the bottom,
in the order of their addresses, and zeros above them: as `EPubOp.lane`, but
the bytes that VPEXPANDB's mask does not enable are 0 (`; zeroing-masking
DEST.byte[j] := 0`). -/
def EPubLoadOp.lane (op : EPubLoadOp) (s : State) (m : BitVec 512) (i : Nat) : BitVec 128 :=
  match op with
  | .ypermb a =>
    if i < 2 then ofBytes fun j => m.extractLsb' (8 * ((byte (s.vz a i) j).toNat % 32)) 8 else 0
  | .vpexpandb k => ofBytes fun j =>
    if (s.kreg k).getLsbD (16 * i + j) then m.extractLsb' (8 * onesBelow (s.kreg k) (16 * i + j)) 8 else 0

/-- Its operands in registers, and `m`, the bytes it reads with zeros above
them. -/
def EPubLoadOp.inputs (op : EPubLoadOp) (s : State) (m : BitVec 512) : List (BitVec 64) :=
  (match op with
    | .ypermb r => (List.range 8).map (zqwordOf (s.vz r))
    | .vpexpandb k => [s.kreg k]) ++
  (List.range 8).map fun i => m.extractLsb' (64 * i) 64

/-- SDM Vol. 2, "PDEP—Parallel Bits Deposit", with `OperandSize = 64`: `TEMP :=
SRC1; MASK := SRC2; DEST := 0; m := 0, k := 0; DO WHILE m < OperandSize: IF
MASK[m] = 1 THEN DEST[m] := TEMP[k]; k := k + 1; FI; m := m + 1`. -/
def pdep64 (v mask : BitVec 64) : BitVec 64 :=
  ofBits64 fun m => mask.getLsbD m && v.getLsbD (onesBelow mask m)

/-! ## Opmask registers, and masked and memory forms

What the instructions of `KOp`, `EKOp` and `EMemOp` compute, which
`TCB/X86_64/Isa.lean` runs. A vector operand is a function from the number of
a 128-bit lane to the lane, as above. -/

/-- Compares of the 64 bytes of two `zmm` operands into an opmask register:
`vptestmb`, `vptestnmb`, `vpcmpeqb`, and `vpcmpub` with the predicates 5
(`NLT`, greater or equal) and 6 (`NLE`, greater). -/
inductive KCmpOp | vptestmb | vptestnmb | vpcmpeqb | vpcmpubNlt | vpcmpubNle
  deriving DecidableEq, Repr

/-- The bit of the result for a byte `a` of `SRC1` and the byte `b` of `SRC2`
at the same place. SDM Vol. 2: "VPTESTMB/VPTESTMW/VPTESTMD/VPTESTMQ": `DEST[j]
:= (SRC1[i+7:i] BITWISE AND SRC2[i+7:i] != 0)? 1 : 0`; "VPTESTNMB/W/D/Q":
`DEST[j] := (SRC1[i+7:i] BITWISE AND SRC2[i+7:i] == 0)? 1 : 0`;
"PCMPEQB/PCMPEQW/PCMPEQD": `CMP := SRC1[i+7:i] == SRC2[i+7:i]`;
"VPCMPB/VPCMPUB": `CASE (COMPARISON PREDICATE) OF … 5: OP := NLT; 6: OP :=
NLE`, `CMP := SRC1[i+7:i] OP SRC2[i+7:i]`, the bytes compared as unsigned
integers. -/
def KCmpOp.eval : KCmpOp → BitVec 8 → BitVec 8 → Bool
  | .vptestmb, a, b => a &&& b != 0
  | .vptestnmb, a, b => a &&& b == 0
  | .vpcmpeqb, a, b => a == b
  | .vpcmpubNlt, a, b => decide (b.toNat ≤ a.toNat)
  | .vpcmpubNle, a, b => decide (b.toNat < a.toNat)

/-- The write mask that `k` names in a compare (`k2` in `vpcmpeqb k1 {k2},
zmm2, zmm3`): SDM Vol. 1 §15.6.1.1, "Opmask Register K0": "the opmask register
k0 cannot be used as a predicate operand", its encoding (`EVEX.aaa = 000`)
selecting "a hardwired mask of 0xFFFFFFFFFFFFFFFF", no write mask. -/
def State.wmask (s : State) (k : KReg) : BitVec 64 :=
  if k = .k0 then BitVec.allOnes 64 else s.kreg k

/-- The result of a compare of `a` and `b` under the write mask `m`, which is
always zeroing: `IF k2[j] OR *no writemask* THEN DEST[j] := CMP ELSE DEST[j] :=
0`, for `j` from 0 to 63 (`(KL, VL) = (64, 512)`). -/
def KCmpOp.mask (op : KCmpOp) (m : BitVec 64) (a b : Nat → BitVec 128) : BitVec 64 :=
  ofBits64 fun j => m.getLsbD j && op.eval (zbyteOf a j) (zbyteOf b j)

/-- Bitwise operations of two opmask registers. -/
inductive KBinOp | kandnq | korq | kxorq
  deriving DecidableEq, Repr

/-- SDM Vol. 2, "KANDNW/KANDNB/KANDNQ/KANDND": KANDNQ: `DEST[63:0] := (BITWISE
NOT SRC1[63:0]) BITWISE AND SRC2[63:0]`; "KORW/KORB/KORQ/KORD": KORQ:
`DEST[63:0] := SRC1[63:0] BITWISE OR SRC2[63:0]`; "KXORW/KXORB/KXORQ/KXORD":
KXORQ: `DEST[63:0] := SRC1[63:0] BITWISE XOR SRC2[63:0]`. -/
def KBinOp.eval : KBinOp → BitVec 64 → BitVec 64 → BitVec 64
  | .kandnq, a, b => ~~~a &&& b
  | .korq, a, b => a ||| b
  | .kxorq, a, b => a ^^^ b

/-- Instructions that write only an opmask register, from registers. -/
inductive KOp
  /-- `kmovq k1, r64` (`VEX.L0.F2.0F.W1 92 /r`) -/
  | kmovq (dst : KReg) (src : Reg)
  /-- `knotq k1, k2` (`VEX.L0.0F.W1 44 /r`) -/
  | knotq (dst src : KReg)
  /-- `kandnq k1, k2, k3` (`VEX.L1.0F.W1 42 /r`), `korq` (`45 /r`) or `kxorq`
  (`47 /r`) -/
  | kbin (op : KBinOp) (dst src1 src2 : KReg)
  /-- `kshiftrq k1, k2, imm8` (`VEX.L0.66.0F3A.W1 31 /r ib`) -/
  | kshiftrq (dst src : KReg) (count : BitVec 8)
  /-- `vpmovb2m k1, zmm1` (`EVEX.512.F3.0F38.W0 29 /r`) -/
  | vpmovb2m (dst : KReg) (src : VReg)
  /-- `vptestmb k1 {k2}, zmm2, zmm3` (`EVEX.512.66.0F38.W0 26 /r`), `vptestnmb`
  (`EVEX.512.F3.0F38.W0 26 /r`), `vpcmpeqb` (`EVEX.512.66.0F.WIG 74 /r`) or
  `vpcmpub` (`EVEX.512.66.0F3A.W0 3E /r ib`); without a write mask if `mask`
  is `k0` (`State.wmask`) -/
  | cmp (op : KCmpOp) (dst mask : KReg) (src1 src2 : VReg)
  deriving DecidableEq, Repr

/-- The register an instruction of `KOp` writes. -/
def KOp.dst : KOp → KReg
  | .kmovq d _ | .knotq d _ | .kbin _ d _ _ | .kshiftrq d _ _ | .vpmovb2m d _ | .cmp _ d _ _ _ => d

/-- What it writes, all 64 bits. SDM Vol. 2 (none of them affects the flags):

* "KMOVW/KMOVB/KMOVQ/KMOVD", KMOVQ: `DEST[63:0] := SRC[63:0]`.
* "KNOTW/KNOTB/KNOTQ/KNOTD", KNOTQ: `DEST[63:0] := BITWISE NOT SRC[63:0]`.
* `kbin`: `KBinOp.eval`.
* "KSHIFTRW/KSHIFTRB/KSHIFTRQ/KSHIFTRD", KSHIFTRQ: `COUNT := imm8[7:0];
  DEST[MAX_KL-1:0] := 0; IF COUNT <= 63 THEN DEST[63:0] := SRC1[63:0] >>
  COUNT`.
* "VPMOVB2M/VPMOVW2M/VPMOVD2M/VPMOVQ2M", VPMOVB2M with `(KL, VL) = (64, 512)`:
  `IF SRC[i+7] THEN DEST[j] := 1 ELSE DEST[j] := 0`, with `i := j * 8`.
* `cmp`: `KCmpOp.mask`. -/
def KOp.val : KOp → State → BitVec 64
  | .kmovq _ r, s => s.gpr r
  | .knotq _ k, s => ~~~s.kreg k
  | .kbin op _ a b, s => op.eval (s.kreg a) (s.kreg b)
  | .kshiftrq _ k n, s => s.kreg k >>> n.toNat
  | .vpmovb2m _ r, s => ofBits64 fun j => (zbyteOf (s.vz r) j).getLsbD 7
  | .cmp op _ m a b, s => op.mask (s.wmask m) (s.vz a) (s.vz b)

/-- The bytes of the elements on which `EVEX.aaa` masks an instruction of
`EBinOp`: those of its destination. `none` for VPSADBW, which has no masked
form (SDM Vol. 2, "PSADBW": `EVEX.512.66.0F.WIG F6 /r VPSADBW zmm1, zmm2,
zmm3/m512`, without `{k1}{z}`). -/
def EBinOp.elt : EBinOp → Option Nat
  | .vpshufb | .vpaddb | .vpsubb | .vpsubusb | .vpmaxub => some 1
  | .vpaddw | .vpmaddubsw => some 2
  | .vpandd | .vpandnd | .vpxord | .vpord | .vpmaxud | .vpmaddwd => some 4
  | .vpaddq | .vpsubq | .vpxorq | .vpandq | .vporq => some 8
  | .vpsadbw => none

/-- `EVEX.512` instructions on registers under a write mask, one of `k1`–`k7`,
merging or zeroing. -/
inductive EKOp
  /-- `vmovdqa32 zmm1 {k1}{z}, zmm2` (`EVEX.512.66.0F.W0 6F /r`) -/
  | vmovdqa32 (src : VReg)
  /-- `vmovdqu8 zmm1 {k1}{z}, zmm2` (`EVEX.512.F2.0F.W0 6F /r`) -/
  | vmovdqu8 (src : VReg)
  /-- `vop zmm1 {k1}{z}, zmm2, zmm3`, as `E5Op.bin` -/
  | bin (op : EBinOp) (src1 src2 : VReg)
  /-- `vpblendmb zmm1 {k1}{z}, zmm2, zmm3` (`EVEX.512.66.0F38.W0 66 /r`) -/
  | vpblendmb (src1 src2 : VReg)
  /-- `vpblendmq zmm1 {k1}{z}, zmm2, zmm3` (`EVEX.512.66.0F38.W1 64 /r`) -/
  | vpblendmq (src1 src2 : VReg)
  deriving DecidableEq, Repr

/-- The bytes of the elements it masks (`EBinOp.elt`). -/
def EKOp.elt : EKOp → Option Nat
  | .vmovdqa32 _ => some 4
  | .vmovdqu8 _ | .vpblendmb .. => some 1
  | .vpblendmq .. => some 8
  | .bin op .. => op.elt

/-- Lane `i` of what it writes in the elements the mask enables: `SRC` of the
moves, the operation of `bin`, and `SRC2` of VPBLENDMB and VPBLENDMQ. -/
def EKOp.on (op : EKOp) (s : State) (i : Nat) : BitVec 128 :=
  match op with
  | .vmovdqa32 r | .vmovdqu8 r | .vpblendmb _ r | .vpblendmq _ r => s.vz r i
  | .bin op a b => op.sse.eval (s.vz a i) (s.vz b i)

/-- Lane `i` of what it leaves, when merging, in the others: `DEST`, but
`SRC1` of VPBLENDMB and VPBLENDMQ. -/
def EKOp.off (op : EKOp) (s : State) (d : VReg) (i : Nat) : BitVec 128 :=
  match op with
  | .vmovdqa32 _ | .vmovdqu8 _ | .bin .. => s.vz d i
  | .vpblendmb a _ | .vpblendmq a _ => s.vz a i

/-- Lane `i` of a result under the write mask `k` on elements of `w` bytes:
byte `j` of the lane is in element `(16 i + j) / w` of the result, and is
`a`'s if the mask enables that element, else `b`'s. -/
def maskLane (w : Nat) (k : BitVec 64) (a b : BitVec 128) (i : Nat) : BitVec 128 :=
  ofBytes fun j => if k.getLsbD ((16 * i + j) / w) then byte a j else byte b j

/-- `EVEX` instructions that load a vector register, of all thirty-two, or
combine it with what they load. The first are of 512 bits; those of 128 zero
bits `MAXVL-1:128`. -/
inductive EMemOp
  /-- `vmovdqu32 zmm1, m512` (`EVEX.512.F3.0F.W0 6F /r`) -/
  | vmovdqu32
  /-- `vmovdqa64 zmm1, m512` (`EVEX.512.66.0F.W1 6F /r`), whose address must be
  a multiple of 64 -/
  | vmovdqa64
  /-- `vbroadcasti32x4 zmm1, m128` (`EVEX.512.66.0F38.W0 5A /r`) -/
  | vbroadcasti32x4
  /-- `vpbroadcastd zmm1, m32` (`EVEX.512.66.0F38.W0 58 /r`) -/
  | vpbroadcastd
  /-- `vpbroadcastq zmm1, m64` (`EVEX.512.66.0F38.W1 59 /r`) -/
  | vpbroadcastq
  /-- `vpmovzxbq zmm1, m64` (`EVEX.512.66.0F38.WIG 32 /r`) -/
  | vpmovzxbq
  /-- `vop zmm1, zmm2, m512`, as `E5Op.bin` -/
  | bin (op : EBinOp) (src1 : VReg)
  /-- `vop zmm1, zmm2, m512`, as `E5Op.dbin` -/
  | dbin (op : E5DOp) (src1 : VReg)
  /-- `vpternlogd zmm1, zmm2, m32bcst, imm8` (`EVEX.512.66.0F3A.W0 25 /r ib`,
  `EVEX.b = 1`) -/
  | vpternlogd (src1 : VReg) (imm : BitVec 8)
  /-- `vprolvq zmm1, zmm2, m512` (`EVEX.512.66.0F38.W1 15 /r`): the counts are
  what it loads -/
  | vprolvq (src1 : VReg)
  /-- `vmovdqu64 xmm1, m128` (`EVEX.128.F3.0F.W1 6F /r`) -/
  | xmovdqu64
  /-- `vop xmm1, xmm2, m128`, as `EOp.xbin` -/
  | xbin (op : EBinOp) (src1 : VReg)
  /-- `vpternlogd xmm1, xmm2, m32bcst, imm8` (`EVEX.128.66.0F3A.W0 25 /r ib`,
  `EVEX.b = 1`) -/
  | xternlogd (src1 : VReg) (imm : BitVec 8)
  deriving DecidableEq, Repr

/-- The number of bytes it loads. -/
def EMemOp.bytes : EMemOp → Nat
  | .vmovdqu32 | .vmovdqa64 | .bin .. | .dbin .. | .vprolvq _ => 64
  | .vbroadcasti32x4 | .xmovdqu64 | .xbin .. => 16
  | .vpbroadcastq | .vpmovzxbq => 8
  | .vpbroadcastd | .vpternlogd .. | .xternlogd .. => 4

/-- What its address must be a multiple of: SDM Vol. 2,
"MOVDQA,VMOVDQA32/64": "When the source or destination operand is a memory
operand, the operand must be aligned on a 16 (EVEX.128)/32(EVEX.256)/
64(EVEX.512)-byte boundary or a general-protection exception (#GP) will be
generated." The others need no alignment (as every VEX or EVEX operand but
those of the aligned moves). -/
def EMemOp.align : EMemOp → Nat
  | .vmovdqa64 => 64
  | _ => 1

/-- Lane `i` of the destination `d`, where `m` has the loaded bytes at the
bottom, in little-endian order, and zeros above them. SDM Vol. 2 (no flags are
affected, there is no write mask):

* VMOVDQU32 and VMOVDQA64 ("load-form"): `DEST[511:0] := SRC[511:0]`; VMOVDQU64
  with `VL = 128`: `DEST[127:0] := SRC[127:0]; DEST[MAXVL-1:128] := 0`.
* VBROADCASTI32X4 ("VPBROADCAST"): `n := (j modulo 4) * 32; DEST[i+31:i] :=
  SRC[n+31:n]`: the 128 bits in each lane; VPBROADCASTD and VPBROADCASTQ:
  `DEST[i+31:i] := SRC[31:0]` for each doubleword, `DEST[i+63:i] := SRC[63:0]`
  for each quadword.
* VPMOVZXBQ ("PMOVZX") with `VL = 512`: quadword `j` of `DEST` is byte `j` of
  `SRC`, zero-extended.
* `bin`, `dbin` and `xbin`: as with a register `SRC2` (`EBinOp.sse`,
  `E5DOp.zbin`).
* `vprolvq`: as with a register `SRC2` (`rolvQwords`).
* `vpternlogd` and `xternlogd`: `IF (EVEX.b = 1) AND (SRC2 *is memory*) THEN
  DEST[j][k] := imm[(DEST[i+k] << 2) + (SRC1[ i+k ] << 1) + SRC2[ k ]]`: as
  with a register `SRC2` that has the doubleword in all of its (`ternlog`). -/
def EMemOp.lane (op : EMemOp) (s : State) (d : VReg) (m : BitVec 512) (i : Nat) : BitVec 128 :=
  let l := m.extractLsb' (128 * i) 128
  let x := m.setWidth 32
  match op with
  | .vmovdqu32 | .vmovdqa64 | .xmovdqu64 => l
  | .vbroadcasti32x4 => m.setWidth 128
  | .vpbroadcastd => ofDwords x x x x
  | .vpbroadcastq => m.setWidth 64 ++ m.setWidth 64
  | .vpmovzxbq => (m.extractLsb' (8 * (2 * i + 1)) 8).setWidth 64 ++ (m.extractLsb' (8 * (2 * i)) 8).setWidth 64
  | .bin op a => op.sse.eval (s.vz a i) l
  | .dbin op a => op.zbin.sse.eval (s.vz a i) l
  | .vpternlogd a n => ternlog (s.vz d i) (s.vz a i) (ofDwords x x x x) n
  | .vprolvq a => rolvQwords (s.vz a i) l
  | .xbin op a => if i = 0 then op.sse.eval (s.vz a 0) l else 0
  | .xternlogd a n => if i = 0 then ternlog (s.vz d 0) (s.vz a 0) (ofDwords x x x x) n else 0

end VG.X86_64
