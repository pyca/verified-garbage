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

The last section has `EVEX.512` forms (`E5Op`), likewise unmasked, of all
thirty-two `zmm` registers: they write all 512 bits of their destination
(`State.setVz`).

Intel's guidance lists all these instructions among those whose timing does
not depend on their data operands (see `TCB/X86_64/Isa.lean`, also for what
it asks of the multiplies on some processors), so they leak none.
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

end VG.X86_64
