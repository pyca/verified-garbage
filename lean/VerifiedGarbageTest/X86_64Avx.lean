module

import VerifiedGarbage.TCB.X86_64.Print
meta import VerifiedGarbage.TCB.X86_64.Print

/-!
# Semantics tests for the x86-64 AVX, AVX2, AVX512_IFMA and AVX512VL (`ymm`) instructions

Each expected value was computed on an x86-64 CPU, by the same instruction
through its intrinsic (`_mm256_add_epi32`, `_mm256_permute2x128_si256`,
`_mm256_sllv_epi64`, …), and is compared with the model's result on the same
inputs (`vpermd` and `vpmovmskb` on a Xeon with AVX2 and AVX-512, through
`_mm256_permutevar8x32_epi32`, `_mm256_movemask_epi8` and
`_mm_movemask_epi8`). `VEX.128` results were widened with `_mm256_zextsi128_si256`, since
the instruction zeroes bits 255:128 of its destination.
-/

namespace VG.Test.Avx

open X86_64

def A : BitVec 256 := 0x0f1e2d3c4b5a69788796a5b4c3d2e1f089abcdef01234567fedcba9876543210#256
def B : BitVec 256 := 0x0123456789abcdefdeadbeefcafebabeffffffff800000007fffffff12345678#256
/-- Shift counts: doublewords 7, 31, 0, 1, 63, 0, 64, 0 (from bit 0). -/
def C : BitVec 256 := 0x0000000000000040000000000000003f00000001000000000000001f00000007#256
/-- Shift counts: quadwords 1, 13, 63, 64 (from bit 0). -/
def D : BitVec 256 := 0x0000000000000040000000000000003f000000000000000d0000000000000001#256

/-- A state with `A`, `B`, `C` and `D` in `ymm0`–`ymm3`, all ones in `ymm5`, and 32 bytes
`17 i + 3` at address `0x100`, readable. -/
def s : State where
  gpr r := if r = .rdi then 0x100 else if r = .rax then 0x0123456789abcdef else 0
  cf := none
  zf := none
  sf := none
  of := none
  xmm r := if r = .xmm0 then A.extractLsb' 0 128 else if r = .xmm1 then B.extractLsb' 0 128
    else if r = .xmm2 then C.extractLsb' 0 128 else if r = .xmm3 then D.extractLsb' 0 128
    else if r = .xmm5 then -1 else 0
  ymmHi r := if r = .xmm0 then A.extractLsb' 128 128 else if r = .xmm1 then B.extractLsb' 128 128
    else if r = .xmm2 then C.extractLsb' 128 128 else if r = .xmm3 then D.extractLsb' 128 128
    else if r = .xmm5 then -1 else 0
  mem addr := if 0x100 ≤ addr.toNat ∧ addr.toNat < 0x120 then
    BitVec.ofNat 8 (17 * (addr.toNat - 0x100) + 3) else 0
  rd := [⟨0x100, 32⟩]
  wr := [⟨0x200, 32⟩]

#guard s.ymm .xmm0 == A && s.ymm .xmm1 == B && s.ymm .xmm2 == C && s.ymm .xmm3 == D

/-- `ymm5` after `op`. -/
def run (op : VOp) : BitVec 256 := (op.exec s).ymm .xmm5

/-- `ymm5` after `op ymm5, ymm0, ymm1` (or its `VEX.128` form). -/
def bin (op : VBinOp) (len : VLen := .l256) : BitVec 256 := run (.vbin op len .xmm5 .xmm0 .xmm1)

#guard bin .vpaddd == 0x104172a3d5063767664464a38ed19cae89abcdee812345677edcba9788888888#256
#guard bin .vpaddd .l128 == 0x0000000000000000000000000000000089abcdee812345677edcba9788888888#256
#guard bin .vpaddq == 0x104172a3d5063767664464a48ed19cae89abcdee812345677edcba9788888888#256
#guard bin .vpxor == 0x0e3d685bc2f1a497593b1b5b092c5b4e76543210812345678123456764606468#256
#guard bin .vpor == 0x0f3f6d7fcbfbedffdfbfbfffcbfefbfeffffffff81234567ffffffff76747678#256
#guard bin .vpand == 0x01020524090a49688684a4a4c2d2a0b089abcdef000000007edcba9812141210#256
#guard bin .vpandn == 0x0021404380a1848758291a4b082c1a0e76543210800000000123456700204468#256
#guard bin .vpshufb == 0xe1c3a5870000000000000000000000000000000000101010890000005498dc67#256
#guard bin .vpmuludq == 0x2885f4736b058f089b47405c1acc10200091a2b380000000086a1c970b88d780#256
#guard bin .vpunpckldq == 0xdeadbeef8796a5b4cafebabec3d2e1f07ffffffffedcba981234567876543210#256
#guard bin .vpunpckhdq == 0x012345670f1e2d3c89abcdef4b5a6978ffffffff89abcdef8000000001234567#256
#guard bin .vpunpcklqdq == 0xdeadbeefcafebabe8796a5b4c3d2e1f07fffffff12345678fedcba9876543210#256
#guard bin .vpunpckhqdq == 0x0123456789abcdef0f1e2d3c4b5a6978ffffffff8000000089abcdef01234567#256
#guard bin .vpaddw == 0x104172a3d5053767664364a38ed09cae89aacdee812345677edbba9788888888#256
#guard bin .vpsubw == 0x0dfbe7d5c1af9b89a8e9e6c5f8d4273289accdf0812345677eddba996420db98#256
#guard bin .vpsubd == 0x0dfae7d5c1ae9b89a8e8e6c5f8d4273289abcdf0812345677edcba99641fdb98#256
#guard bin .vpmullw == 0x2f1a5f247f1e8f08b45e4b0cfe5c1020765532118000000001244568f110d780#256
#guard bin .vpmullw .l128 == 0x00000000000000000000000000000000765532118000000001244568f110d780#256
#guard bin .vpmulhw == 0x00110c43dd2beb5f0fac16f30c75082200000000ff6e0000ff6e0000086910e8#256
#guard bin .vpmaddwd == 0x0c548e3ec88b0e26269fff6a14980e7c0000a866ff6e8000ff6e468c1952c890#256
#guard bin .vpmaddwd .l128 == 0x000000000000000000000000000000000000a866ff6e8000ff6e468c1952c890#256
#guard bin .vpmulhrsw == 0x00221887ba57d6bf1f592de718ec104400010000fedd0000fedc000110d421d2#256
#guard bin .vpmulhrsw .l128 == 0x0000000000000000000000000000000000010000fedd0000fedc000110d421d2#256
#guard bin .vpmuldq == 0xdd2b8afb6b058f080c75a3ae1acc1020ff6e5d4c80000000086a1c970b88d780#256
#guard bin .vpmuldq .l128 == 0x00000000000000000000000000000000ff6e5d4c80000000086a1c970b88d780#256
#guard bin .vpmulld == 0xa2895f246b058f0877444b0c1acc10207654321180000000012345680b88d780#256
#guard bin .vpmulld .l128 == 0x000000000000000000000000000000007654321180000000012345680b88d780#256
#guard bin .vpminud == 0x012345674b5a69788796a5b4c3d2e1f089abcdef012345677fffffff12345678#256
#guard bin .vpminud .l128 == 0x0000000000000000000000000000000089abcdef012345677fffffff12345678#256
#guard bin .vpcmpgtw == 0xffff0000ffffffff000000000000ffff00000000ffffffff00000000ffff0000#256
#guard bin .vpcmpgtw .l128 == 0x0000000000000000000000000000000000000000ffffffff00000000ffff0000#256
-- `vpblendw ymm5, ymm0, ymm1, 0x5a`: words 1, 3, 4 and 6 of each lane from `ymm1`.
#guard run (.vpblendw .l256 .xmm5 .xmm0 .xmm1 0x5a) ==
  0x0f1e45674b5acdefdeada5b4cafee1f089abffff012300007fffba9812343210#256
#guard run (.vpblendw .l128 .xmm5 .xmm0 .xmm1 0x5a) ==
  0x0000000000000000000000000000000089abffff012300007fffba9812343210#256
#guard bin .vpacksswb == 0x7f7f8080808080807f7f7f7f80808080ffff80007fff7f7f80807f7f80807f7f#256
#guard bin .vpacksswb .l128 == 0x00000000000000000000000000000000ffff80007fff7f7f80807f7f80807f7f#256
#guard bin .vpackssdw == 0x7fff8000800080007fff7fff80008000ffff80007fff7fff80007fff80007fff#256
#guard bin .vpunpcklwd == 0xdead8796beefa5b4cafec3d2babee1f07ffffedcffffba981234765456783210#256
#guard bin .vpunpckhwd == 0x01230f1e45672d3c89ab4b5acdef6978ffff89abffffcdef8000012300004567#256
#guard bin .vpsubq == 0x0dfae7d4c1ae9b89a8e8e6c4f8d4273289abcdef812345677edcba99641fdb98#256
#guard bin .vpsubq .l128 == 0x0000000000000000000000000000000089abcdef812345677edcba99641fdb98#256

/-! `vpcmpeqd` (in inline assembly, on an Intel Xeon, into `ymm5` holding all ones before) -/

/-- `A` with doublewords 0, 2, 5 and 7 changed (in their lowest or highest bit). -/
def E : BitVec 256 := 0x8f1e2d3c4b5a69788796a5b5c3d2e1f089abcdef81234567fedcba9876543211#256

/-- `ymm5` after `vpcmpeqd ymm5, ymm0, ymm1` (or its `VEX.128` form) with `x` in `ymm1`. -/
def vpcmpeqd (x : BitVec 256) (len : VLen := .l256) : BitVec 256 :=
  ((VOp.vbin .vpcmpeqd len .xmm5 .xmm0 .xmm1).exec
    { s with xmm := fun r => if r = .xmm1 then x.extractLsb' 0 128 else s.xmm r
             ymmHi := fun r => if r = .xmm1 then x.extractLsb' 128 128 else s.ymmHi r }).ymm .xmm5

#guard bin .vpcmpeqd == 0x0000000000000000000000000000000000000000000000000000000000000000#256
#guard bin .vpcmpeqd .l128 == 0x0000000000000000000000000000000000000000000000000000000000000000#256
#guard vpcmpeqd A == 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff#256
#guard vpcmpeqd A .l128 == 0x00000000000000000000000000000000ffffffffffffffffffffffffffffffff#256
#guard vpcmpeqd E == 0x00000000ffffffff00000000ffffffffffffffff00000000ffffffff00000000#256
#guard vpcmpeqd E .l128 == 0x00000000000000000000000000000000ffffffff00000000ffffffff00000000#256

/-! `vpmadd52luq` and `vpmadd52huq` (`_mm256_madd52lo_epu64`,
`_mm256_madd52hi_epu64`, and `_mm_…` for `.l128`, on an Emerald Rapids Xeon), into the all-ones `ymm5`
(so the sums wrap), into a source, and with sources of 52 ones (whose
product's low 52 bits are 1 and high 52 bits `2⁵² - 2`). -/

#guard run (.vpmadd52luq .l256 .xmm5 .xmm0 .xmm1) == 0x000502bf6b058f07000413041acc101f000e5d4c7fffffff000c71c70b88d77f#256
#guard run (.vpmadd52huq .l256 .xmm5 .xmm0 .xmm1) == 0x0002e5fa1f559cf30005b5f64142cb3e000bcdeea2b3cd5c000cba97b9263968#256
#guard run (.vpmadd52luq .l128 .xmm5 .xmm0 .xmm1) == 0x00000000000000000000000000000000000e5d4c7fffffff000c71c70b88d77f#256
#guard run (.vpmadd52huq .l128 .xmm5 .xmm0 .xmm1) == 0x00000000000000000000000000000000000bcdeea2b3cd5c000cba97b9263968#256
#guard run (.vpmadd52huq .l256 .xmm5 .xmm0 .xmm0) == 0x000c8fa967e94bab0002c2fbbb1f464c0008b5832bffd93c000a2064cfea3c4d#256
#guard ((VOp.vpmadd52luq .l256 .xmm0 .xmm0 .xmm1).exec s).ymm .xmm0 == 0x0f232ffbb65ff880879ab8b8de9ef21089ba2b3b81234567fee92c5f81dd0990#256
#guard ((VOp.vpmadd52huq .l256 .xmm1 .xmm0 .xmm1).exec s).ymm .xmm1 == 0x01262b61a9016ae3deb374e60c4185fd000bcdee22b3cd5d800cba96cb5a8fe1#256

/-- `s` with `2⁵² - 1` in every quadword of `ymm6`. -/
def s52 : State := (VOp.vpbroadcastq .l256 .xmm6 .xmm6).exec
  ((VOp.vmovq .xmm6 .rax).exec { s with gpr := fun _ => 0x000fffffffffffff })

#guard ((VOp.vpmadd52huq .l256 .xmm5 .xmm6 .xmm6).exec s52).ymm .xmm5 == 0x000ffffffffffffd000ffffffffffffd000ffffffffffffd000ffffffffffffd#256
#guard ((VOp.vpmadd52luq .l256 .xmm5 .xmm6 .xmm6).exec s52).ymm .xmm5 == 0

/-! `vprold` and `vpternlogd` (`_mm256_rol_epi32`, `_mm256_ternarylogic_epi32`,
and `_mm_…` for `.l128`, on a Sapphire Rapids Xeon): counts of 0, 31 and 33
(taken modulo 32), and the ternary logic of `ymm0` (the destination), `ymm1`
and `ymm2` for a selection (`0xca`), a parity (`0x96`), a majority (`0xe8`),
single minterms (`0x01`, `0x80`) and `0xd2`, and with the destination also
a source. -/

/-- `ymm0` after `vpternlogd ymm0, ymm1, ymm2, imm8` (or its `EVEX.128` form). -/
def tern (imm : BitVec 8) (len : VLen := .l256) : BitVec 256 :=
  ((VOp.vpternlogd len .xmm0 .xmm1 .xmm2 imm).exec s).ymm .xmm0

#guard run (.vprold .l256 .xmm5 .xmm0 7) == 0x8f169e07ad34bc25cb52da43e970f861d5e6f7c491a2b3806e5d4c7f2a19083b#256
#guard run (.vprold .l256 .xmm5 .xmm0 0) == A
#guard run (.vprold .l256 .xmm5 .xmm0 31) == 0x078f169e25ad34bc43cb52da61e970f8c4d5e6f78091a2b37f6e5d4c3b2a1908#256
#guard run (.vprold .l256 .xmm5 .xmm0 33) == 0x1e3c5a7896b4d2f00f2d4b6987a5c3e113579bdf02468acefdb97531eca86420#256
#guard run (.vprold .l128 .xmm5 .xmm0 7) == 0x00000000000000000000000000000000d5e6f7c491a2b3806e5d4c7f2a19083b#256
#guard tern 0xca == 0x01020524090a49688684a4a4c2d2a0bf89abcdef000000007edcba9f12141217#256
#guard tern 0x96 == 0x0e3d685bc2f1a4d7593b1b5b092c5b717654321181234567812345786460646f#256
#guard tern 0xe8 == 0x01020524090a49688684a4a4c2d2a0be89abcdef000000007edcba9f12141210#256
#guard tern 0x01 == 0xf0c09280340412002040400034010400000000007edcba9800000000898b8980#256
#guard tern 0x80 == 0x0000000000000040000000000000003000000001000000000000001800000000#256
#guard tern 0xd2 == 0x0f1e2d3c4b5a69788796a5b4c3d2e1f189abcdef01234567fedcba9876543217#256
#guard tern 0xca .l128 == 0x0000000000000000000000000000000089abcdef000000007edcba9f12141217#256
#guard ((VOp.vpternlogd .l256 .xmm0 .xmm0 .xmm1 0x96).exec s).ymm .xmm0 == B

/-! `vpternlogq` and `vprorq` on `ymm0`–`ymm31` (`EOp`; `_mm256_ternarylogic_epi64`
and `_mm256_ror_epi64` on a Sapphire Rapids Xeon): the ternary logic of `A`
(the destination), `B` and `C` for the selections of `vpternlogd` above,
bitwise as it is, and rotations of `A` right by 0, 1, 13, 63, 64 and 65
(taken modulo 64), with operands in `ymm16`–`ymm31`. -/

/-- `s` with `A` in `ymm16`, `B` in `ymm17` and `C` in `ymm31`. -/
def sH : State :=
  { s with ymmH := fun r => if r = .xmm16 then A else if r = .xmm17 then B else if r = .xmm31 then C else 0 }

/-- `ymm16` after `vpternlogq ymm16, ymm17, ymm31, imm8`. -/
def ternq (imm : BitVec 8) : BitVec 256 :=
  ((EOp.vpternlogq (.hi .xmm16) (.hi .xmm17) (.hi .xmm31) imm).exec sH).vy (.hi .xmm16)

/-- `ymm20` after `vprorq ymm20, ymm16, n`. -/
def rorq (n : BitVec 8) : BitVec 256 := ((EOp.vprorq (.hi .xmm20) (.hi .xmm16) n).exec sH).vy (.hi .xmm20)

#guard ternq 0xca == 0x01020524090a49688684a4a4c2d2a0bf89abcdef000000007edcba9f12141217#256
#guard ternq 0x96 == 0x0e3d685bc2f1a4d7593b1b5b092c5b717654321181234567812345786460646f#256
#guard ternq 0xe8 == 0x01020524090a49688684a4a4c2d2a0be89abcdef000000007edcba9f12141210#256
#guard ternq 0x01 == 0xf0c09280340412002040400034010400000000007edcba9800000000898b8980#256
#guard ternq 0x80 == 0x0000000000000040000000000000003000000001000000000000001800000000#256
#guard ternq 0xd2 == 0x0f1e2d3c4b5a69788796a5b4c3d2e1f189abcdef01234567fedcba9876543217#256
#guard rorq 0 == A
#guard rorq 1 == 0x078f169e25ad34bc43cb52da61e970f8c4d5e6f78091a2b37f6e5d4c3b2a1908#256
#guard rorq 13 == 0x4bc078f169e25ad30f843cb52da61e972b3c4d5e6f78091a9087f6e5d4c3b2a1#256
#guard rorq 63 == 0x1e3c5a7896b4d2f00f2d4b6987a5c3e113579bde02468acffdb97530eca86421#256
#guard rorq 64 == A
#guard rorq 65 == rorq 1
-- Between the two register files: `ymm0`–`ymm15` as `.lo`, and as the destination.
#guard ((EOp.vpternlogq (.lo .xmm5) (.lo .xmm1) (.hi .xmm31) 0xca).exec
    { sH with xmm := fun r => (if r = .xmm5 then A.extractLsb' 0 128 else s.xmm r)
              ymmHi := fun r => (if r = .xmm5 then A.extractLsb' 128 128 else s.ymmHi r) }).ymm .xmm5 ==
  ternq 0xca
#guard ((EOp.vprorq (.lo .xmm5) (.hi .xmm16) 13).exec sH).ymm .xmm5 == rorq 13

/-! `vpsubq`, `vpsraq` and `vmovdqa64` on `ymm0`–`ymm31` (`EOp`; the printed
strings run on an Emerald Rapids Xeon): `A - B` quadword by quadword, the
arithmetic shifts of `A`'s quadwords right by 0, 1, 13, 63, 64 and 200 (63 or
more leave each quadword's sign bit in all its bits), and a copy, with
operands in `ymm16`–`ymm31`. -/

#guard ((EOp.bin .vpsubq (.hi .xmm20) (.hi .xmm16) (.hi .xmm17)).exec sH).vy (.hi .xmm20) ==
  0x0dfae7d4c1ae9b89a8e8e6c4f8d4273289abcdef812345677edcba99641fdb98#256

/-- `ymm20` after `vpsraq ymm20, ymm16, n`. -/
def sraq (n : BitVec 8) : BitVec 256 := ((EOp.vpsraq (.hi .xmm20) (.hi .xmm16) n).exec sH).vy (.hi .xmm20)

#guard sraq 0 == A
#guard sraq 1 == 0x078f169e25ad34bcc3cb52da61e970f8c4d5e6f78091a2b3ff6e5d4c3b2a1908#256
#guard sraq 13 == 0x000078f169e25ad3fffc3cb52da61e97fffc4d5e6f78091afffff6e5d4c3b2a1#256
#guard sraq 63 == 0x0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff#256
#guard sraq 64 == sraq 63
#guard sraq 200 == sraq 63
#guard ((EOp.vmovdqa64 (.hi .xmm20) (.hi .xmm16)).exec sH).vy (.hi .xmm20) == A
-- Between the two register files, and the other registers left as they were.
#guard ((EOp.bin .vpsubq (.lo .xmm5) (.hi .xmm16) (.hi .xmm17)).exec sH).ymm .xmm5 ==
  0x0dfae7d4c1ae9b89a8e8e6c4f8d4273289abcdef812345677edcba99641fdb98#256
#guard ((EOp.vpsraq (.lo .xmm5) (.hi .xmm16) 13).exec sH).ymm .xmm5 == sraq 13
#guard ((EOp.vmovdqa64 (.lo .xmm5) (.hi .xmm17)).exec sH).ymm .xmm5 == B
#guard ((EOp.vmovdqa64 (.hi .xmm20) (.hi .xmm17)).exec sH).vy (.hi .xmm16) == A
#guard ((EOp.vpsraq (.hi .xmm20) (.hi .xmm16) 13).exec sH).vy (.hi .xmm17) == B

/-! `vpshufb` on `ymm0`–`ymm31` (`EOp`; on an Intel Xeon with AVX512BW) -/

#guard ((EOp.bin .vpshufb (.hi .xmm20) (.hi .xmm16) (.hi .xmm17)).exec sH).vy (.hi .xmm20) ==
  0xe1c3a5870000000000000000000000000000000000101010890000005498dc67#256
#guard ((EOp.bin .vpshufb (.lo .xmm5) (.hi .xmm16) (.hi .xmm17)).exec sH).ymm .xmm5 ==
  0xe1c3a5870000000000000000000000000000000000101010890000005498dc67#256

/-- `ymm5` after `op ymm5, ymm0, n`. -/
def shift (op : XShiftOp) (n : BitVec 8) : BitVec 256 := run (.vshift op .l256 .xmm5 .xmm0 n)

#guard shift .pslld 7 == 0x8f169e00ad34bc00cb52da00e970f800d5e6f78091a2b3806e5d4c002a190800#256
#guard shift .psrld 25 == 0x0000000700000025000000430000006100000044000000000000007f0000003b#256
#guard shift .psllq 13 == 0xc5a7896b4d2f0000d4b6987a5c3e000079bde02468ace00097530eca86420000#256
#guard shift .psrlq 13 == 0x000078f169e25ad300043cb52da61e9700044d5e6f78091a0007f6e5d4c3b2a1#256
#guard shift .pslldq 4 == 0x4b5a69788796a5b4c3d2e1f00000000001234567fedcba987654321000000000#256
#guard shift .psrldq 4 == 0x000000000f1e2d3c4b5a69788796a5b40000000089abcdef01234567fedcba98#256
#guard shift .psrldq 15 == 0x0000000000000000000000000000000f00000000000000000000000000000089#256
#guard shift .pslld 32 == 0
#guard shift .psraw 3 == 0x01e305a7096b0d2ff0f2f4b6f87afc3ef135f9bd002408acffdbf7530eca0642#256
#guard shift .psraw 16 == 0x0000000000000000ffffffffffffffffffffffff00000000ffffffff00000000#256
#guard shift .psrad 3 == 0x01e3c5a7096b4d2ff0f2d4b6f87a5c3ef13579bd002468acffdb97530eca8642#256
#guard shift .psrad 15 == 0x00001e3c000096b4ffff0f2dffff87a5ffff135700000246fffffdb90000eca8#256
#guard shift .psrad 32 == 0x0000000000000000ffffffffffffffffffffffff00000000ffffffff00000000#256
#guard shift .psllw 3 == 0x78f069e05ad04bc03cb02da01e900f804d586f7809182b38f6e0d4c0b2a09080#256
#guard shift .psllw 16 == 0
#guard shift .psrlw 3 == 0x01e305a7096b0d2f10f214b6187a1c3e113519bd002408ac1fdb17530eca0642#256
#guard shift .psrlw 15 == 0x0000000000000000000100010001000100010001000000000001000100000000#256

#guard run (.vpshufd .l256 .xmm5 .xmm0 0x93) == 0x4b5a69788796a5b4c3d2e1f00f1e2d3c01234567fedcba987654321089abcdef#256
#guard run (.vpalignr .l256 .xmm5 .xmm0 .xmm1 4) == 0xc3d2e1f00123456789abcdefdeadbeef76543210ffffffff800000007fffffff#256
#guard run (.vpalignr .l256 .xmm5 .xmm0 .xmm1 20) == 0x000000000f1e2d3c4b5a69788796a5b40000000089abcdef01234567fedcba98#256
#guard run (.vpblendd .l256 .xmm5 .xmm0 .xmm1 0xa5) == 0x012345674b5a6978deadbeefc3d2e1f089abcdef80000000fedcba9812345678#256
#guard run (.vpblendd .l128 .xmm5 .xmm0 .xmm1 0x05) == 0x0000000000000000000000000000000089abcdef80000000fedcba9812345678#256

#guard run (.vvar .vpsllvd .l256 .xmm5 .xmm0 .xmm2) == 0x0f1e2d3c000000008796a5b40000000013579bde01234567000000002a190800#256
#guard run (.vvar .vpsrlvd .l256 .xmm5 .xmm0 .xmm2) == 0x0f1e2d3c000000008796a5b40000000044d5e6f7012345670000000100eca864#256
#guard run (.vvar .vpsllvq .l256 .xmm5 .xmm0 .xmm3) == 0x0000000000000000000000000000000079bde02468ace000fdb97530eca86420#256
#guard run (.vvar .vpsrlvq .l256 .xmm5 .xmm0 .xmm3) == 0x0000000000000000000000000000000100044d5e6f78091a7f6e5d4c3b2a1908#256
#guard run (.vvar .vpsllvq .l256 .xmm5 .xmm0 .xmm2) == 0x0000000000000000000000000000000000000000000000000000000000000000#256

#guard run (.vpbroadcastd .l256 .xmm5 .xmm1) == 0x1234567812345678123456781234567812345678123456781234567812345678#256
#guard run (.vpbroadcastq .l256 .xmm5 .xmm1) == 0x7fffffff123456787fffffff123456787fffffff123456787fffffff12345678#256
#guard run (.vpbroadcastd .l128 .xmm5 .xmm1) == 0x0000000000000000000000000000000012345678123456781234567812345678#256

#guard run (.vpermq .xmm5 .xmm0 0x1b) == 0xfedcba987654321089abcdef012345678796a5b4c3d2e1f00f1e2d3c4b5a6978#256
#guard run (.vpermq .xmm5 .xmm0 0xd8) == 0x0f1e2d3c4b5a697889abcdef012345678796a5b4c3d2e1f0fedcba9876543210#256
-- `vpermd` (`_mm256_permutevar8x32_epi32(src, idx)`): the indices' bits
-- above 2 are ignored (`C`'s doublewords 31, 63 and 64, and `B`'s).
#guard run (.vpermd .xmm5 .xmm2 .xmm0) == 0x7654321076543210765432100f1e2d3cfedcba98765432100f1e2d3c0f1e2d3c#256
#guard run (.vpermd .xmm5 .xmm1 .xmm0) == 0x0f1e2d3c0f1e2d3c0f1e2d3c4b5a69780f1e2d3c765432100f1e2d3c76543210#256
#guard run (.vpermd .xmm5 .xmm0 .xmm1) == 0xcafebabe12345678cafebabe1234567801234567012345671234567812345678#256
-- The indices may be the source, and the destination either.
#guard run (.vpermd .xmm5 .xmm0 .xmm0) == 0xc3d2e1f076543210c3d2e1f0765432100f1e2d3c0f1e2d3c7654321076543210#256
#guard ((VOp.vpermd .xmm0 .xmm0 .xmm0).exec s).ymm .xmm0 == 0xc3d2e1f076543210c3d2e1f0765432100f1e2d3c0f1e2d3c7654321076543210#256
#guard ((VOp.vpermd .xmm2 .xmm2 .xmm0).exec s).ymm .xmm2 == 0x7654321076543210765432100f1e2d3cfedcba98765432100f1e2d3c0f1e2d3c#256
#guard run (.vperm2i128 .xmm5 .xmm0 .xmm1 0x21) == 0xffffffff800000007fffffff123456780f1e2d3c4b5a69788796a5b4c3d2e1f0#256
#guard run (.vperm2i128 .xmm5 .xmm0 .xmm1 0x03) == 0x89abcdef01234567fedcba98765432100123456789abcdefdeadbeefcafebabe#256
#guard run (.vperm2i128 .xmm5 .xmm0 .xmm1 0x88) == 0x0000000000000000000000000000000000000000000000000000000000000000#256
#guard run (.vperm2i128 .xmm5 .xmm0 .xmm1 0x12) == 0x0f1e2d3c4b5a69788796a5b4c3d2e1f0ffffffff800000007fffffff12345678#256
#guard run (.vinserti128 .xmm5 .xmm0 .xmm1 0) == 0x0f1e2d3c4b5a69788796a5b4c3d2e1f0ffffffff800000007fffffff12345678#256
#guard run (.vinserti128 .xmm5 .xmm0 .xmm1 1) == 0xffffffff800000007fffffff1234567889abcdef01234567fedcba9876543210#256
#guard run (.vextracti128 .xmm5 .xmm0 0) == 0x0000000000000000000000000000000089abcdef01234567fedcba9876543210#256
#guard run (.vextracti128 .xmm5 .xmm0 1) == 0x000000000000000000000000000000000f1e2d3c4b5a69788796a5b4c3d2e1f0#256

-- Moves.
#guard run (.vmovdqa .l256 .xmm5 .xmm0) == A
#guard run (.vmovdqa .l128 .xmm5 .xmm0) == (A.extractLsb' 0 128).setWidth 256
#guard run (.vmovq .xmm5 .rax) == 0x0123456789abcdef#256

-- The destination may be a source.
#guard ((VOp.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm1).exec s).ymm .xmm0 == 0x104172a3d5063767664464a38ed19cae89abcdee812345677edcba9788888888#256

-- Only the destination changes.
#guard ((VOp.vbin .vpaddd .l256 .xmm5 .xmm0 .xmm1).exec s).ymm .xmm0 == A
#guard ((VOp.vbin .vpaddd .l128 .xmm5 .xmm0 .xmm1).exec s).ymm .xmm1 == B

-- `vzeroupper` zeroes bits 255:128 of every register and keeps bits 127:0.
#guard ((VOp.vzeroupper).exec s).ymm .xmm0 == (A.extractLsb' 0 128).setWidth 256
#guard ((VOp.vzeroupper).exec s).ymm .xmm5 == (-1 : BitVec 128).setWidth 256

-- Legacy SSE instructions leave bits 255:128 unmodified.
#guard ((XOp.bin .paddd .xmm5 .xmm1).exec s).ymmHi .xmm5 == -1

/-! ## `vpmovmskb`

`_mm256_movemask_epi8` and `_mm_movemask_epi8`; the instruction itself, on
a 64-bit register of all ones, leaves bits 63:32 zero. -/

/-- `rax` (which `s` holds `0x0123456789abcdef` in) after `vpmovmskb eax, r`. -/
def mask (len : VLen) (r : XReg) : Option (BitVec 64) := (exec (.vpmovmskb len .rax r) s).map (·.gpr .rax)

#guard mask .l256 .xmm0 == some 0x00fff0f0
#guard mask .l256 .xmm1 == some 0x0ffff870
#guard mask .l128 .xmm0 == some 0xf0f0
#guard mask .l128 .xmm1 == some 0xf870
#guard mask .l256 .xmm5 == some 0xffffffff
#guard mask .l128 .xmm5 == some 0xffff
#guard mask .l256 .xmm4 == some 0
-- Only the destination changes.
#guard (exec (.vpmovmskb .l256 .rcx .xmm0) s).map (fun t => (t.gpr .rax, t.gpr .rcx, t.ymm .xmm0, t.cf)) ==
  some (0x0123456789abcdef, 0x00fff0f0, A, none)

/-! ## Memory -/

/-- The 32 bytes at `0x100`. -/
def M : BitVec 256 := s.mem.readW 0x100 256

#guard ((exec (.vmovdquLoad .l256 .xmm5 { base := .rdi }) s).map (·.ymm .xmm5)) == some M
#guard ((exec (.vmovdquLoad .l128 .xmm5 { base := .rdi, disp := 16 }) s).map (·.ymm .xmm5)) ==
  some ((M.extractLsb' 128 128).setWidth 256)
#guard (exec (.vmovdquLoad .l256 .xmm5 { base := .rdi, disp := 1 }) s).isNone
#guard (exec (.vmovdquLoad .l128 .xmm5 { base := .rdi, disp := 17 }) s).isNone
#guard ((exec (.vbroadcasti128 .xmm5 { base := .rdi }) s).map (·.ymm .xmm5)) ==
  some (M.extractLsb' 0 128 ++ M.extractLsb' 0 128)
#guard (exec (.vbroadcasti128 .xmm5 { base := .rdi, disp := 17 }) s).isNone
#guard ((exec (.vmovqLoad .xmm5 { base := .rdi, disp := 8 }) s).map (·.ymm .xmm5)) ==
  some ((M.extractLsb' 64 64).setWidth 256)
#guard (exec (.vmovqLoad .xmm5 { base := .rdi, disp := 25 }) s).isNone
#guard ((exec (.vpbroadcastqLoad .xmm5 { base := .rdi, disp := 8 }) s).map (·.ymm .xmm5)) ==
  some (M.extractLsb' 64 64 ++ M.extractLsb' 64 64 ++ M.extractLsb' 64 64 ++ M.extractLsb' 64 64)
#guard (exec (.vpbroadcastqLoad .xmm5 { base := .rdi, disp := 25 }) s).isNone
#guard addrs (.vmovqLoad .xmm5 { base := .rdi, disp := 8 }) s == [0x108]
#guard addrs (.vpbroadcastqLoad .xmm5 { base := .rdi, disp := 8 }) s == [0x108]

/-! `op` with a memory second source (`vbinLoad`), run as the printed
instructions in inline assembly with `A` in `ymm0`, `M` in memory and `ymm5`
all ones, `VEX.128` forms at offsets 0, 16 and (unaligned) 1. -/

/-- `ymm5` after `op ymm5, ymm0, [rdi+disp]` (or its `VEX.128` form). -/
def binM (op : VBinOp) (len : VLen := .l256) (disp : Int := 0) : Option (BitVec 256) :=
  (exec (.vbinLoad op len .xmm5 .xmm0 { base := .rdi, disp := disp }) s).map (·.ymm .xmm5)

#guard binM .vpand == some 0x0200201c4a182818821020144210201000a1c0cf002104037a48180036041000#256
#guard binM .vpaddd == some 0x21201e1b1a18161312100e0b0a0806038c9daebebfd0e1f2794612dfac794613#256
#guard binM .vpor == some 0x1f1ffdffcfffedfb8fffedf7c7f7e5f38bfbedefbfafddeffefdfadf76753613#256
#guard binM .vpand .l128 == some 0x0000000000000000000000000000000000a1c0cf002104037a48180036041000#256
#guard binM .vpaddd .l128 16 == some 0x000000000000000000000000000000009badbececfe0f202895622efbc895623#256
#guard binM .vpxor .l128 1 == some 0x000000000000000000000000000000009aa93c0fce9de8fb75a6d3c031621704#256
-- The same as the register form with `M` in a register.
#guard binM .vpaddd == some (((VOp.vbin .vpaddd .l256 .xmm5 .xmm0 .xmm6).exec
  (s.setV .l256 .xmm6 (M.extractLsb' 0 128) (M.extractLsb' 128 128))).ymm .xmm5)
-- Unreadable memory faults.
#guard (binM .vpand .l256 1).isNone
#guard (binM .vpand .l128 17).isNone
-- Only the destination changes.
#guard (exec (.vbinLoad .vpand .l256 .xmm0 .xmm0 { base := .rdi }) s).map
  (fun t => (t.ymm .xmm0, t.ymm .xmm1, t.gpr .rdi, t.mem.readW 0x100 256, t.cf)) ==
  some (A &&& M, B, 0x100, M, none)
#guard ((exec (.vmovdquStore .l256 { base := .rdi, disp := 0x100 } .xmm0) s).map
  (·.mem.readW 0x200 256)) == some A
#guard ((exec (.vmovdquStore .l128 { base := .rdi, disp := 0x110 } .xmm0) s).map
  (·.mem.readW 0x210 128)) == some (A.extractLsb' 0 128)
#guard (exec (.vmovdquStore .l256 { base := .rdi, disp := 0x101 } .xmm0) s).isNone
#guard (exec (.vmovdquStore .l128 { base := .rdi, disp := 0x111 } .xmm0) s).isNone

/-! `vpmadd52luq` and `vpmadd52huq` with a `YMMWORD PTR` second source
(`vpmadd52Load`), run as the printed instructions in inline assembly on a
Sapphire Rapids (or later) Xeon, with `M` in memory: into the all-ones
`ymm5`, into `ymm0` (which holds `A`, the first source, too), and the high
form with its destination also its first source. -/

/-- `d` after `vpmadd52{l,h}uq d, a, YMMWORD PTR [rdi+disp]`. -/
def madd (hi : Bool) (d a : XReg) (disp : Int := 0) : Option (BitVec 256) :=
  (exec (.vpmadd52Load hi d a { base := .rdi, disp := disp }) s).map (·.ymm d)

#guard M == 0x1201f0dfcebdac9b8a7968574635241302f1e0cfbead9c8b7a69584736251403#256
#guard madd false .xmm5 .xmm0 == some 0x000aa848cc327ba7000834f4971c84cf0008a618750c72ec000858329335d62f#256
#guard madd true .xmm5 .xmm0 == some 0x0001b8409ac6c4920003e88f07516d59000162bb4713cd2d00076f30b031fa4c#256
#guard madd false .xmm0 .xmm0 == some 0x0f28d585178ce520879edaa95aef66c089b47407762fb854fee512cb098a0840#256
#guard madd true .xmm0 .xmm0 == some 0x0f1fe57ce6212e0b879a8e43cb244f4a89ad30aa48371295fee429c926862c5d#256
-- The same as the register form with `M` in a register.
#guard madd true .xmm5 .xmm0 ==
  some (((VOp.vpmadd52huq .l256 .xmm5 .xmm0 .xmm6).exec
    { s with xmm := fun r => if r = .xmm6 then M.extractLsb' 0 128 else s.xmm r,
             ymmHi := fun r => if r = .xmm6 then M.extractLsb' 128 128 else s.ymmHi r }).ymm .xmm5)
-- All 32 bytes must be readable.
#guard (madd false .xmm5 .xmm0 1).isNone
#guard (madd true .xmm5 .xmm0 (-1)).isNone
-- Bits 511:256 of the destination are zeroed (as on the hardware, from all
-- ones), and nothing else changes.
#guard (exec (.vpmadd52Load false .xmm5 .xmm0 { base := .rdi }) { s with zmmHi := fun _ => -1 }).map
  (fun t => (t.zmmHi .xmm5, t.zmmHi .xmm0, t.ymm .xmm0, t.gpr .rdi, t.mem.readW 0x100 256, t.cf)) ==
  some (0, -1, A, 0x100, M, none)

/-! ## Printing -/

#guard Instr.asm (.vop (.vbin .vpaddd .l256 .xmm1 .xmm2 .xmm15)) == ["vpaddd ymm1, ymm2, ymm15"]
#guard Instr.asm (.vop (.vbin .vpxor .l128 .xmm1 .xmm2 .xmm3)) == ["vpxor xmm1, xmm2, xmm3"]
#guard Instr.asm (.vop (.vmovdqa .l256 .xmm4 .xmm5)) == ["vmovdqa ymm4, ymm5"]
#guard Instr.asm (.eop (.vpternlogq (.hi .xmm16) (.lo .xmm1) (.hi .xmm31) 150)) ==
  ["vpternlogq ymm16, ymm1, ymm31, 150"]
#guard Instr.asm (.eop (.vprorq (.hi .xmm20) (.lo .xmm15) 63)) == ["vprorq ymm20, ymm15, 63"]
#guard Instr.asm (.eop (.bin .vpsubq (.hi .xmm20) (.hi .xmm16) (.lo .xmm1))) == ["vpsubq ymm20, ymm16, ymm1"]
#guard Instr.asm (.eop (.vpsraq (.hi .xmm20) (.lo .xmm15) 52)) == ["vpsraq ymm20, ymm15, 52"]
#guard Instr.asm (.eop (.vmovdqa64 (.hi .xmm25) (.lo .xmm3))) == ["vmovdqa64 ymm25, ymm3"]
-- Their bytes, as GNU `as` assembles the strings: `vpsubq` with VEX when every
-- register is one of `ymm0`–`ymm15`, the other two always with EVEX.
#guard Instr.encode (.eop (.bin .vpsubq (.hi .xmm20) (.hi .xmm16) (.hi .xmm17))) ==
  some [[0x62, 0xa1, 0xfd, 0x20, 0xfb, 0xe1]]
#guard Instr.encode (.eop (.bin .vpsubq (.lo .xmm1) (.lo .xmm2) (.lo .xmm3))) == some [[0xc5, 0xed, 0xfb, 0xcb]]
#guard Instr.encode (.eop (.bin .vpsubq (.lo .xmm9) (.lo .xmm2) (.lo .xmm11))) ==
  some [[0xc4, 0x41, 0x6d, 0xfb, 0xcb]]
#guard Instr.encode (.eop (.bin .vpsubq (.lo .xmm5) (.hi .xmm16) (.lo .xmm1))) ==
  some [[0x62, 0xf1, 0xfd, 0x20, 0xfb, 0xe9]]
#guard Instr.asm (.eop (.bin .vpshufb (.hi .xmm20) (.hi .xmm16) (.lo .xmm1))) == ["vpshufb ymm20, ymm16, ymm1"]
#guard Instr.encode (.eop (.bin .vpshufb (.hi .xmm20) (.hi .xmm16) (.hi .xmm17))) == some [[0x62, 0xa2, 0x7d, 0x20, 0x00, 0xe1]]
#guard Instr.encode (.eop (.bin .vpshufb (.lo .xmm1) (.lo .xmm2) (.lo .xmm3))) == some [[0xc4, 0xe2, 0x6d, 0x00, 0xcb]]
#guard Instr.encode (.eop (.bin .vpshufb (.lo .xmm9) (.lo .xmm2) (.lo .xmm11))) == some [[0xc4, 0x42, 0x6d, 0x00, 0xcb]]
#guard Instr.encode (.eop (.bin .vpshufb (.lo .xmm5) (.hi .xmm16) (.lo .xmm1))) == some [[0x62, 0xf2, 0x7d, 0x20, 0x00, 0xe9]]
#guard Instr.encode (.eop (.bin .vpshufb (.lo .xmm9) (.lo .xmm3) (.hi .xmm31))) == some [[0x62, 0x12, 0x65, 0x28, 0x00, 0xcf]]
#guard Instr.encode (.eop (.vpsraq (.hi .xmm20) (.hi .xmm16) 52)) == some [[0x62, 0xb1, 0xdd, 0x20, 0x72, 0xe0, 0x34]]
#guard Instr.encode (.eop (.vpsraq (.lo .xmm1) (.lo .xmm2) 48)) == some [[0x62, 0xf1, 0xf5, 0x28, 0x72, 0xe2, 0x30]]
#guard Instr.encode (.eop (.vpsraq (.lo .xmm9) (.hi .xmm31) 1)) == some [[0x62, 0x91, 0xb5, 0x28, 0x72, 0xe7, 0x01]]
#guard Instr.encode (.eop (.shift .vpslld (.lo .xmm5) (.lo .xmm0) 7)) == some [[0xc5, 0xd5, 0x72, 0xf0, 0x07]]
#guard Instr.encode (.eop (.shift .vpsrad (.lo .xmm3) (.lo .xmm12) 31)) == some [[0xc4, 0xc1, 0x65, 0x72, 0xe4, 0x1f]]
#guard Instr.encode (.eop (.shift .vpsrld (.hi .xmm17) (.hi .xmm18) 5)) == some [[0x62, 0xb1, 0x75, 0x20, 0x72, 0xd2, 0x05]]
#guard Instr.asm (.eop (.shift .vpsrld (.hi .xmm17) (.hi .xmm18) 5)) == ["vpsrld ymm17, ymm18, 5"]
#guard Instr.encode (.eop (.vmovdqa64 (.hi .xmm20) (.hi .xmm16))) == some [[0x62, 0xa1, 0xfd, 0x28, 0x6f, 0xe0]]
#guard Instr.encode (.eop (.vmovdqa64 (.lo .xmm1) (.lo .xmm2))) == some [[0x62, 0xf1, 0xfd, 0x28, 0x6f, 0xca]]
#guard Instr.encode (.eop (.vmovdqa64 (.lo .xmm9) (.hi .xmm31))) == some [[0x62, 0x11, 0xfd, 0x28, 0x6f, 0xcf]]
#guard Instr.encode (.eop (.vmovdqa64 (.hi .xmm25) (.lo .xmm3))) == some [[0x62, 0x61, 0xfd, 0x28, 0x6f, 0xcb]]
#guard Instr.asm (.vop (.vshift .psrlq .l256 .xmm6 .xmm7 13)) == ["vpsrlq ymm6, ymm7, 13"]
#guard Instr.asm (.vop (.vshift .pslldq .l128 .xmm6 .xmm7 4)) == ["vpslldq xmm6, xmm7, 4"]
#guard Instr.asm (.vop (.vshift .psraw .l256 .xmm6 .xmm7 15)) == ["vpsraw ymm6, ymm7, 15"]
#guard Instr.asm (.vop (.vshift .psrad .l128 .xmm6 .xmm7 31)) == ["vpsrad xmm6, xmm7, 31"]
#guard Instr.asm (.vop (.vbin .vpmulhw .l256 .xmm1 .xmm2 .xmm3)) == ["vpmulhw ymm1, ymm2, ymm3"]
#guard Instr.asm (.vop (.vbin .vpmaddwd .l256 .xmm1 .xmm2 .xmm3)) == ["vpmaddwd ymm1, ymm2, ymm3"]
#guard Instr.asm (.vop (.vbin .vpmaddwd .l128 .xmm1 .xmm2 .xmm15)) == ["vpmaddwd xmm1, xmm2, xmm15"]
#guard Instr.asm (.vop (.vbin .vpmulhrsw .l256 .xmm1 .xmm2 .xmm3)) == ["vpmulhrsw ymm1, ymm2, ymm3"]
#guard Instr.asm (.vop (.vbin .vpmuldq .l256 .xmm1 .xmm2 .xmm15)) == ["vpmuldq ymm1, ymm2, ymm15"]
#guard Instr.asm (.vop (.vbin .vpmulld .l256 .xmm1 .xmm2 .xmm15)) == ["vpmulld ymm1, ymm2, ymm15"]
#guard Instr.asm (.vop (.vbin .vpminud .l128 .xmm1 .xmm2 .xmm3)) == ["vpminud xmm1, xmm2, xmm3"]
#guard Instr.encode (.vop (.vbin .vpmuldq .l256 .xmm1 .xmm2 .xmm15)) == some [[0xc4, 0xc2, 0x6d, 0x28, 0xcf]]
#guard Instr.encode (.vop (.vbin .vpmuldq .l256 .xmm9 .xmm10 .xmm3)) == some [[0xc4, 0x62, 0x2d, 0x28, 0xcb]]
#guard Instr.encode (.vop (.vbin .vpmulld .l256 .xmm1 .xmm2 .xmm15)) == some [[0xc4, 0xc2, 0x6d, 0x40, 0xcf]]
#guard Instr.encode (.vop (.vbin .vpmulld .l256 .xmm12 .xmm1 .xmm2)) == some [[0xc4, 0x62, 0x75, 0x40, 0xe2]]
#guard Instr.encode (.vop (.vbin .vpmulld .l128 .xmm1 .xmm2 .xmm3)) == some [[0xc4, 0xe2, 0x69, 0x40, 0xcb]]
#guard Instr.encode (.vop (.vbin .vpminud .l128 .xmm1 .xmm2 .xmm3)) == some [[0xc4, 0xe2, 0x69, 0x3b, 0xcb]]
#guard Instr.encode (.vop (.vbin .vpminud .l256 .xmm12 .xmm1 .xmm2)) == some [[0xc4, 0x62, 0x75, 0x3b, 0xe2]]
#guard Instr.asm (.vop (.vbin .vpcmpgtw .l128 .xmm1 .xmm2 .xmm3)) == ["vpcmpgtw xmm1, xmm2, xmm3"]
#guard Instr.asm (.vop (.vbin .vpacksswb .l256 .xmm1 .xmm2 .xmm3)) == ["vpacksswb ymm1, ymm2, ymm3"]
#guard Instr.asm (.vop (.vpblendw .l256 .xmm1 .xmm2 .xmm3 90)) == ["vpblendw ymm1, ymm2, ymm3, 90"]
#guard Instr.asm (.vop (.vbin .vpsubq .l256 .xmm1 .xmm2 .xmm3)) == ["vpsubq ymm1, ymm2, ymm3"]
#guard Instr.asm (.vop (.vbin .vpcmpeqd .l256 .xmm1 .xmm2 .xmm3)) == ["vpcmpeqd ymm1, ymm2, ymm3"]
#guard Instr.asm (.vop (.vbin .vpcmpeqd .l128 .xmm4 .xmm5 .xmm15)) == ["vpcmpeqd xmm4, xmm5, xmm15"]
#guard Instr.asm (.vop (.vpmadd52luq .l256 .xmm1 .xmm2 .xmm15)) == ["vpmadd52luq ymm1, ymm2, ymm15"]
#guard Instr.asm (.vop (.vpmadd52huq .l128 .xmm1 .xmm2 .xmm3)) == ["vpmadd52huq xmm1, xmm2, xmm3"]
#guard Instr.asm (.vop (.vprold .l128 .xmm1 .xmm15 25)) == ["vprold xmm1, xmm15, 25"]
#guard Instr.asm (.vop (.vprold .l256 .xmm1 .xmm2 7)) == ["vprold ymm1, ymm2, 7"]
#guard Instr.asm (.vop (.vpternlogd .l128 .xmm4 .xmm5 .xmm6 202)) ==
  ["vpternlogd xmm4, xmm5, xmm6, 202"]
#guard Instr.asm (.vop (.vpternlogd .l256 .xmm4 .xmm5 .xmm6 150)) ==
  ["vpternlogd ymm4, ymm5, ymm6, 150"]
#guard Instr.asm (.vop (.vbin .vpackssdw .l256 .xmm1 .xmm2 .xmm3)) ==
  ["vpackssdw ymm1, ymm2, ymm3"]
#guard Instr.asm (.vop (.vpshufd .l256 .xmm8 .xmm9 147)) == ["vpshufd ymm8, ymm9, 147"]
#guard Instr.asm (.vop (.vpalignr .l256 .xmm10 .xmm11 .xmm12 8)) ==
  ["vpalignr ymm10, ymm11, ymm12, 8"]
#guard Instr.asm (.vop (.vpblendd .l256 .xmm13 .xmm14 .xmm15 0xa5)) ==
  ["vpblendd ymm13, ymm14, ymm15, 165"]
#guard Instr.asm (.vop (.vvar .vpsllvq .l256 .xmm0 .xmm1 .xmm2)) == ["vpsllvq ymm0, ymm1, ymm2"]
#guard Instr.asm (.vop (.vvar .vpsrlvd .l128 .xmm0 .xmm1 .xmm2)) == ["vpsrlvd xmm0, xmm1, xmm2"]
#guard Instr.asm (.vop (.vpbroadcastd .l256 .xmm3 .xmm4)) == ["vpbroadcastd ymm3, xmm4"]
#guard Instr.asm (.vop (.vpbroadcastq .l128 .xmm3 .xmm4)) == ["vpbroadcastq xmm3, xmm4"]
#guard Instr.asm (.vop (.vpermq .xmm5 .xmm6 0x1b)) == ["vpermq ymm5, ymm6, 27"]
#guard Instr.asm (.vop (.vpermd .xmm5 .xmm6 .xmm15)) == ["vpermd ymm5, ymm6, ymm15"]
#guard Instr.asm (.vpmovmskb .l256 .r9 .xmm3) == ["vpmovmskb r9d, ymm3"]
#guard Instr.asm (.vpmovmskb .l128 .rax .xmm12) == ["vpmovmskb eax, xmm12"]
#guard Instr.asm (.vop (.vperm2i128 .xmm7 .xmm8 .xmm9 0x21)) == ["vperm2i128 ymm7, ymm8, ymm9, 33"]
#guard Instr.asm (.vop (.vinserti128 .xmm10 .xmm11 .xmm12 1)) ==
  ["vinserti128 ymm10, ymm11, xmm12, 1"]
#guard Instr.asm (.vop (.vextracti128 .xmm13 .xmm14 1)) == ["vextracti128 xmm13, ymm14, 1"]
#guard Instr.asm (.vop (.vmovq .xmm15 .r9)) == ["vmovq xmm15, r9"]
#guard Instr.asm (.vop .vzeroupper) == ["vzeroupper"]
#guard Instr.asm (.vmovdquLoad .l256 .xmm0 { base := .rdi, disp := 32 }) ==
  ["vmovdqu ymm0, YMMWORD PTR [rdi+32]"]
#guard Instr.asm (.vmovdquLoad .l128 .xmm0 { base := .rdi }) == ["vmovdqu xmm0, XMMWORD PTR [rdi]"]
#guard Instr.asm (.vmovdquStore .l256 { base := .rsi, index := some .rcx, scale := 8 } .xmm15) ==
  ["vmovdqu YMMWORD PTR [rsi+rcx*8], ymm15"]
#guard Instr.asm (.vbroadcasti128 .xmm1 { base := .rdx }) ==
  ["vbroadcasti128 ymm1, XMMWORD PTR [rdx]"]
#guard Instr.asm (.vmovqLoad .xmm12 { base := .r10, disp := 1024 }) == ["vmovq xmm12, QWORD PTR [r10+1024]"]
#guard Instr.asm (.vpbroadcastqLoad .xmm12 { base := .r10, disp := 1024 }) ==
  ["vpbroadcastq ymm12, QWORD PTR [r10+1024]"]
-- The encodings are GNU as's.
#guard Instr.encode (.vmovqLoad .xmm1 { base := .rdx }) == some [[0xc5, 0xfa, 0x7e, 0x0a]]
#guard Instr.encode (.vmovqLoad .xmm12 { base := .r10, disp := 1024 }) ==
  some [[0xc4, 0x41, 0x7a, 0x7e, 0xa2, 0x00, 0x04, 0x00, 0x00]]
#guard Instr.encode (.vpbroadcastqLoad .xmm1 { base := .rdx }) == some [[0xc4, 0xe2, 0x7d, 0x59, 0x0a]]
#guard Instr.encode (.vpbroadcastqLoad .xmm12 { base := .r10, disp := 1024 }) ==
  some [[0xc4, 0x42, 0x7d, 0x59, 0xa2, 0x00, 0x04, 0x00, 0x00]]
#guard Instr.asm (.vbinLoad .vpand .l256 .xmm11 .xmm15 { base := .rdx, disp := 4064 }) ==
  ["vpand ymm11, ymm15, YMMWORD PTR [rdx+4064]"]
#guard Instr.asm (.vbinLoad .vpaddd .l128 .xmm1 .xmm2 { base := .rsi, index := some .rcx, scale := 8 }) ==
  ["vpaddd xmm1, xmm2, XMMWORD PTR [rsi+rcx*8]"]
#guard Instr.memOps (.vbinLoad .vpor .l256 .xmm0 .xmm1 { base := .rdi, disp := 32 }) ==
  [{ base := .rdi, disp := 32 }]
#guard Instr.asm (.vpmadd52Load false .xmm1 .xmm15 { base := .rsi, disp := 96 }) ==
  ["vpmadd52luq ymm1, ymm15, YMMWORD PTR [rsi+96]"]
#guard Instr.asm (.vpmadd52Load true .xmm14 .xmm2 { base := .r8, index := some .rcx, scale := 8 }) ==
  ["vpmadd52huq ymm14, ymm2, YMMWORD PTR [r8+rcx*8]"]
#guard Instr.memOps (.vpmadd52Load true .xmm0 .xmm1 { base := .rdi, disp := 32 }) ==
  [{ base := .rdi, disp := 32 }]

/-! ## Required features -/

#guard isa.requires (.vop (.vbin .vpaddd .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vbin .vpaddd .l128 .xmm0 .xmm1 .xmm2)) == ["avx"]
#guard isa.requires (.vop (.vshift .pslld .l256 .xmm0 .xmm1 1)) == ["avx2"]
#guard isa.requires (.vop (.vshift .pslld .l128 .xmm0 .xmm1 1)) == ["avx"]
#guard isa.requires (.vop (.vbin .vpmullw .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vbin .vpmullw .l128 .xmm0 .xmm1 .xmm2)) == ["avx"]
#guard isa.requires (.vop (.vbin .vpmaddwd .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vbin .vpmaddwd .l128 .xmm0 .xmm1 .xmm2)) == ["avx"]
#guard isa.requires (.vop (.vbin .vpmulhrsw .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vbin .vpmulhrsw .l128 .xmm0 .xmm1 .xmm2)) == ["avx"]
#guard isa.requires (.vop (.vbin .vpmuldq .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vbin .vpmuldq .l128 .xmm0 .xmm1 .xmm2)) == ["avx"]
#guard isa.requires (.vop (.vbin .vpmulld .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vbin .vpmulld .l128 .xmm0 .xmm1 .xmm2)) == ["avx"]
#guard Instr.mcdt (.vop (.vbin .vpmulld .l256 .xmm0 .xmm1 .xmm2))
#guard isa.requires (.vop (.vbin .vpminud .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vbin .vpminud .l128 .xmm0 .xmm1 .xmm2)) == ["avx"]
#guard isa.requires (.vop (.vbin .vpcmpgtw .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vbin .vpacksswb .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vbin .vpacksswb .l128 .xmm0 .xmm1 .xmm2)) == ["avx"]
#guard isa.requires (.vop (.vpblendw .l256 .xmm0 .xmm1 .xmm2 0)) == ["avx2"]
#guard isa.requires (.vop (.vpblendw .l128 .xmm0 .xmm1 .xmm2 0)) == ["avx"]
#guard isa.requires (.vop (.vbin .vpcmpeqd .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vbin .vpcmpeqd .l128 .xmm0 .xmm1 .xmm2)) == ["avx"]
#guard isa.requires (.vop (.vbin .vpsubq .l256 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vpmadd52luq .l256 .xmm0 .xmm1 .xmm2)) == ["avx512ifma", "avx512vl"]
#guard isa.requires (.vop (.vpmadd52huq .l128 .xmm0 .xmm1 .xmm2)) == ["avx512ifma", "avx512vl"]
#guard isa.requires (.vpmadd52Load false .xmm0 .xmm1 { base := .rdi }) == ["avx512ifma", "avx512vl"]
#guard isa.requires (.vpmadd52Load true .xmm0 .xmm1 { base := .rdi }) == ["avx512ifma", "avx512vl"]
#guard !isa.writesSp (.vpmadd52Load true .xmm0 .xmm1 { base := .rsp })
#guard isa.requires (.vop (.vprold .l128 .xmm0 .xmm1 7)) == ["avx512f", "avx512vl"]
#guard isa.requires (.vop (.vprold .l256 .xmm0 .xmm1 7)) == ["avx512f", "avx512vl"]
#guard isa.requires (.vop (.vpternlogd .l128 .xmm0 .xmm1 .xmm2 0)) == ["avx512f", "avx512vl"]
#guard isa.requires (.vop (.vpternlogd .l256 .xmm0 .xmm1 .xmm2 0)) == ["avx512f", "avx512vl"]
#guard isa.requires (.eop (.vpternlogq (.hi .xmm16) (.lo .xmm1) (.hi .xmm31) 0)) == ["avx512f", "avx512vl"]
#guard isa.requires (.eop (.vprorq (.hi .xmm16) (.lo .xmm1) 1)) == ["avx512f", "avx512vl"]
#guard isa.requires (.eop (.bin .vpsubq (.hi .xmm16) (.lo .xmm1) (.lo .xmm2))) == ["avx512f", "avx512vl"]
#guard isa.requires (.eop (.bin .vpshufb (.hi .xmm16) (.lo .xmm1) (.lo .xmm2))) == ["avx512bw", "avx512vl"]
#guard isa.requires (.eop (.vpsraq (.hi .xmm16) (.lo .xmm1) 52)) == ["avx512f", "avx512vl"]
#guard isa.requires (.eop (.vmovdqa64 (.hi .xmm16) (.lo .xmm1))) == ["avx512f", "avx512vl"]
#guard isa.requires (.vop (.vshift .psraw .l256 .xmm0 .xmm1 1)) == ["avx2"]
#guard isa.requires (.vop (.vpshufd .l256 .xmm0 .xmm1 1)) == ["avx2"]
#guard isa.requires (.vop (.vpalignr .l128 .xmm0 .xmm1 .xmm2 1)) == ["avx"]
#guard isa.requires (.vop (.vmovdqa .l256 .xmm0 .xmm1)) == ["avx"]
#guard isa.requires (.vop (.vmovq .xmm0 .rax)) == ["avx"]
#guard isa.requires (.vop .vzeroupper) == ["avx"]
#guard isa.requires (.vmovdquLoad .l256 .xmm0 { base := .rdi }) == ["avx"]
#guard isa.requires (.vmovdquStore .l128 { base := .rdi } .xmm0) == ["avx"]
#guard isa.requires (.vop (.vpblendd .l128 .xmm0 .xmm1 .xmm2 1)) == ["avx2"]
#guard isa.requires (.vop (.vvar .vpsllvq .l128 .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vop (.vpbroadcastd .l128 .xmm0 .xmm1)) == ["avx2"]
#guard isa.requires (.vop (.vpermq .xmm0 .xmm1 0)) == ["avx2"]
#guard isa.requires (.vop (.vperm2i128 .xmm0 .xmm1 .xmm2 0)) == ["avx2"]
#guard isa.requires (.vop (.vinserti128 .xmm0 .xmm1 .xmm2 0)) == ["avx2"]
#guard isa.requires (.vop (.vextracti128 .xmm0 .xmm1 0)) == ["avx2"]
#guard isa.requires (.vbroadcasti128 .xmm0 { base := .rdi }) == ["avx2"]
#guard isa.requires (.vmovqLoad .xmm0 { base := .rdi }) == ["avx"]
#guard isa.requires (.vpbroadcastqLoad .xmm0 { base := .rdi }) == ["avx2"]
#guard isa.requires (.vbinLoad .vpand .l256 .xmm0 .xmm1 { base := .rdi }) == ["avx2"]
#guard isa.requires (.vbinLoad .vpand .l128 .xmm0 .xmm1 { base := .rdi }) == ["avx"]
#guard isa.requires (.vbinLoad .vaesenc .l128 .xmm0 .xmm1 { base := .rdi }) == ["aes", "avx"]
#guard isa.requires (.vbinLoad .vaesenclast .l256 .xmm0 .xmm1 { base := .rdi }) == ["vaes", "avx"]
#guard !isa.writesSp (.vbinLoad .vpand .l256 .xmm0 .xmm1 { base := .rsp })
#guard isa.requires (.vop (.vpermd .xmm0 .xmm1 .xmm2)) == ["avx2"]
#guard isa.requires (.vpmovmskb .l256 .rax .xmm0) == ["avx2"]
#guard isa.requires (.vpmovmskb .l128 .rax .xmm0) == ["avx"]
#guard isa.writesSp (.vpmovmskb .l256 .rsp .xmm0)
#guard !isa.writesSp (.vpmovmskb .l256 .rax .xmm0)

end VG.Test.Avx
