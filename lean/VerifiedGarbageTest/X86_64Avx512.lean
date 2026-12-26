module

public import VerifiedGarbage.TCB.X86_64.Print
public meta import VerifiedGarbage.TCB.X86_64.Print

/-!
# Semantics tests for the x86-64 AVX-512 instructions

Each expected value was computed on an x86-64 CPU with AVX-512F, by the same
instruction through its intrinsic (`_mm512_add_epi32`, `_mm512_rol_epi32`,
`_mm512_shuffle_i32x4`, …) or in inline assembly (what VEX-encoded and
legacy SSE instructions and `vzeroupper` leave in bits 511:256, and the
unmasked EVEX.512 forms of VPADDQ, VPMULUDQ, VPANDQ, VPORQ, VPANDNQ, VPSLLQ,
VPSRLQ, VPBROADCASTQ and VMOVDQA64, on an Intel Xeon (Cascade Lake), and
of VPRORQ and VPERMQ (immediate forms) and the EVEX.256 and EVEX.128 forms of
VPRORQ, on an Intel Xeon (Emerald Rapids); `kmovw k1, eax` and the masked
VMOVDQU64 load and store of `kLoad` and `kStore`, on an Intel Xeon with
AVX-512F, and `kmovq k1, rbx` and the masked VMOVDQU8 load and store of
`kLoad8` and `kStore8`, in C inline assembly on an Intel Xeon (Emerald
Rapids), each with the 64 bytes at the end of a page followed by one mapped
`PROT_NONE`, where the masked-off elements do not fault; the
embedded-broadcast forms, run as the printed strings in Rust naked
functions; and the memory form of VPBROADCASTD and the doubleword
embedded-broadcast VPADDD, in C inline assembly on an Intel Xeon with
AVX512_FP16 and AMX (Sapphire Rapids or later); the masked EVEX.256 VPADDQ
and VPSUBQ, of registers and with a quadword broadcast, in C inline assembly
on an Intel Xeon with AVX-512 IFMA), and is compared with the model's result
on the same inputs.
-/

@[expose] public section

namespace VG.Test.Avx512

open X86_64

def A : BitVec 512 := 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff00112233445566770f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
def B : BitVec 512 := 0x0f0f0f0ff0f0f0f05555aaaa3333ccccf0e1d2c3b4a5968713579bdf2468ace00123456789abcdefdeadbeefcafebabeffffffff800000007fffffff12345678#512

/-- A state with `A` and `B` in `zmm0` and `zmm1`, all ones in `zmm5`, and 64
bytes `A` at address `0x100`, readable. -/
def s : State where
  gpr r := if r = .rdi then 0x100 else 0
  cf := none
  zf := none
  sf := none
  of := none
  xmm r := if r = .xmm0 then A.extractLsb' 0 128 else if r = .xmm1 then B.extractLsb' 0 128
    else if r = .xmm5 then -1 else 0
  ymmHi r := if r = .xmm0 then A.extractLsb' 128 128 else if r = .xmm1 then B.extractLsb' 128 128
    else if r = .xmm5 then -1 else 0
  zmmHi r := if r = .xmm0 then A.extractLsb' 256 256 else if r = .xmm1 then B.extractLsb' 256 256
    else if r = .xmm5 then -1 else 0
  mem addr := if 0x100 ≤ addr.toNat ∧ addr.toNat < 0x140 then
    A.extractLsb' (8 * (addr.toNat - 0x100)) 8 else 0
  rd := [⟨0x100, 64⟩]
  wr := [⟨0x200, 64⟩]

#guard s.zmm .xmm0 == A && s.zmm .xmm1 == B && s.mem.readW 0x100 512 == A
#guard (List.range 4).all fun i => s.zlane .xmm0 i == A.extractLsb' (128 * i) 128

/-- `zmm5` after `op`. -/
def run (op : ZOp) : BitVec 512 := (op.exec s).zmm .xmm5

/-- `zmm5` after `op zmm5, zmm0, zmm1`. -/
def bin (op : ZBinOp) : BitVec 512 := run (.zbin op .xmm5 .xmm0 .xmm1)

#guard bin .vpaddd == 0x1abcff1cefdeebbe3403699933f4ccba797b7d7e818385861368be1268be1357104172a3d5063767a280a0df5295607289abcdee812345677edcba9788888888#512
#guard bin .vpxord == 0x04a2ff020e1d0a3e8bf8144533f3332278787878787878781346b9ec603dca970e3d685bc2f1a4971d7f5f1f4d681f0a76543210812345678123456764606468#512
#guard bin .vpunpckldq == 0x5555aaaadeadbeef3333cccc00c0ffee13579bdf001122332468ace044556677deadbeefc3d2e1f0cafebabe8796a5b47ffffffffedcba981234567876543210#512
#guard bin .vpunpckhdq == 0x0f0f0f0f0badf00df0f0f0f0feedfacef0e1d2c38899aabbb4a59687ccddeeff012345670f1e2d3c89abcdef4b5a6978ffffffff89abcdef8000000001234567#512
#guard bin .vpunpcklqdq == 0x5555aaaa3333ccccdeadbeef00c0ffee13579bdf2468ace00011223344556677deadbeefcafebabec3d2e1f08796a5b47fffffff12345678fedcba9876543210#512
#guard bin .vpunpckhqdq == 0x0f0f0f0ff0f0f0f00badf00dfeedfacef0e1d2c3b4a596878899aabbccddeeff0123456789abcdef0f1e2d3c4b5a6978ffffffff8000000089abcdef01234567#512

#guard bin .vpaddq == 0x1abcff1defdeebbe3403699933f4ccba797b7d7f818385861368be1268be1357104172a3d5063767a280a0e05295607289abcdee812345677edcba9788888888#512
#guard bin .vpmuludq == 0xefef0a2a5b5c412000269a09cc2799a890908f8c696d727909b7f33f87e99c202885f4736b058f086b83c92086cbc3980091a2b380000000086a1c970b88d780#512
#guard bin .vpandq == 0x0b0d000df0e0f0c05405aaaa0000cccc8081828384858687001102130440246001020524090a4968c280a0e08296a0b489abcdef000000007edcba9812141210#512

/-! `vpternlogd zmm0, zmm1, zmm2, imm8` (`_mm512_ternarylogic_epi32`, on an
Intel Xeon with AVX-512F), `zmm2` being `A + B` (quadwords): a selection
(`0xca`), a parity (`0x96`), a majority (`0xe8`), single minterms (`0x01`,
`0x80`), `0xd2`, and with the destination also a source. -/

/-- The state with `A + B` in `zmm2`. -/
def s3 : State := (ZOp.zbin .vpaddq .xmm2 .xmm0 .xmm1).exec s

/-- `zmm0` after `vpternlogd zmm0, zmm1, zmm2, imm8`. -/
def tern (imm : BitVec 8) : BitVec 512 := ((ZOp.vpternlogd .xmm0 .xmm1 .xmm2 imm).exec s3).zmm .xmm0

#guard s3.zmm .xmm2 == 0x1abcff1defdeebbe3403699933f4ccba797b7d7f818385861368be1268be1357104172a3d5063767a280a0e05295607289abcdee812345677edcba9788888888#512
#guard tern 0xca == 0x1b1d0f1df1f2f1f07407ebba3334ccdcf1e3d7c78587878713799e132cea3560114357a79d0e5f6fe280a0e0d297e0f689abcdef800000007edcba9f9a9c9a98#512
#guard tern 0x96 == 0x1e1e001fe1c3e180bffb7ddc0007ff9801030507f9fbfdfe002e07fe0883d9c01e7c1af817f793f0bfffffff1ffd7f78fffffffe00000000fffffff0ece8ece0#512
#guard tern 0xe8 == 0x0badff0dfefcfafe5405aaab33f0cceef8f9fafb848586871351ba13647c267701036527c90a6d6fc280a0e0c296a0b689abcdef812345677edcba9f12141218#512
#guard tern 0x01 == 0xe04000e00000040100000000cc0800010604000002000000ec80400093000008e0808000200000000000000020000001000000007edcba980000000001030107#512
#guard tern 0x80 == 0x0a0c000de0c0e080140128880000cc880001000380818486000002120000004000000020010201608280a0e00294203089abcdee000000007edcba9000000000#512
#guard tern 0xd2 == 0x1b1d001df1e3f1c0feaffffe0004ffdc81838787cddfefff003906330cc375601f5e1fbc1f5e5b78e3d2e1f09797e5f489abcdef00000000fedcba98fedcba90#512
#guard ((ZOp.vpternlogd .xmm0 .xmm0 .xmm1 0x96).exec s).zmm .xmm0 == B
#guard bin .vporq == 0x0fafff0ffefdfafedffdbeef33f3ffeef8f9fafbfcfdfeff1357bbff647deef70f3f6d7fcbfbedffdfffffffcffebfbeffffffff81234567ffffffff76747678#512
#guard bin .vpandnq == 0x04020f020010003001500000333300007060504030201000134699cc202888800021404380a184871c2d1e0f48681a0a76543210800000000123456700204468#512

/-- `zmm5` after `op zmm5, zmm0, n` (`vpsllq`, `vpsrlq`, `vpslld`, `vpsrld`, `vpsrad`). -/
def shift (op : ZShiftOp) (n : BitVec 8) : BitVec 512 := run (.vshift op .xmm5 .xmm0 n)

#guard shift .vpsllq 0 == 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff00112233445566770f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
#guard shift .vpsllq 7 == 0xd6f806ff76fd670056df7780607ff7004cd55de66ef77f80089119a22ab33b808f169e25ad34bc00e970f843cb52da00d5e6f78091a2b3806e5d4c3b2a190800#512
#guard shift .vpsllq 38 == 0xbb7eb38000000000303ffb8000000000377bbfc00000000015599dc000000000d69a5e0000000000e5a96d000000000048d159c000000000950c840000000000#512
#guard shift .vpsllq 63 == 0x00000000000000000000000000000000800000000000000080000000000000000000000000000000000000000000000080000000000000000000000000000000#512
#guard shift .vpsllq 64 == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512
#guard shift .vpsllq 200 == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512
#guard shift .vpsrlq 0 == 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff00112233445566770f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
#guard shift .vpsrlq 26 == 0x00000002eb7c037f00000037ab6fbbc000000022266aaef30000000004488cd100000003c78b4f1200000030f4b87c21000000226af37bc00000003fb72ea61d#512
#guard shift .vpsrlq 52 == 0x00000000000000ba0000000000000dea0000000000000889000000000000000100000000000000f10000000000000c3d000000000000089a0000000000000fed#512
#guard shift .vpsrlq 63 == 0x00000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000001#512
#guard shift .vpsrlq 64 == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512
#guard shift .vpsrlq 255 == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000#512
#guard shift .vpslld 7 == 0xd6f8068076fd670056df7780607ff7004cd55d806ef77f80089119802ab33b808f169e00ad34bc00e970f800cb52da00d5e6f78091a2b3806e5d4c002a190800#512
#guard shift .vpslld 32 == 0
#guard shift .vpsrld 24 == 0x0000000b000000fe000000de0000000000000088000000cc00000000000000440000000f0000004b000000c3000000870000008900000001000000fe00000076#512
#guard shift .vpsrld 32 == 0
#guard shift .vpsrad 5 == 0x005d6f80fff76fd6fef56df7000607fffc44cd55fe66ef77000089110222ab330078f169025ad34bfe1e970ffc3cb52dfc4d5e6f00091a2bfff6e5d403b2a190#512
#guard shift .vpsrad 31 == 0x00000000ffffffffffffffff00000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffff00000000ffffffff00000000#512
#guard shift .vpsrad 200 == 0x00000000ffffffffffffffff00000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffff00000000ffffffff00000000#512

-- `vmovdqa64 zmm5, zmm0`.
#guard run (.vmovdqa64 .xmm5 .xmm0) == A

-- `vpbroadcastq zmm5, xmm0` and `vpbroadcastq zmm5, xmm1`.
#guard run (.vpbroadcastq .xmm5 .xmm0) == 0xfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210#512
#guard run (.vpbroadcastq .xmm5 .xmm1) == 0x7fffffff123456787fffffff123456787fffffff123456787fffffff123456787fffffff123456787fffffff123456787fffffff123456787fffffff12345678#512

/-- `zmm5` after `vprold zmm5, zmm0, n`. -/
def rol (n : BitVec 8) : BitVec 512 := run (.vprold .xmm5 .xmm0 n)

#guard rol 7 == 0xd6f8068576fd677f56df77ef607ff7004cd55dc46ef77fe6089119802ab33ba28f169e07ad34bc25e970f861cb52da43d5e6f7c491a2b3806e5d4c7f2a19083b#512
#guard rol 16 == 0xf00d0badfacefeedbeefdeadffee00c0aabb8899eeffccdd22330011667744552d3c0f1e69784b5ae1f0c3d2a5b48796cdef89ab45670123ba98fedc32107654#512
#guard rol 0 == A
#guard rol 32 == A
#guard rol 45 == 0xbe01a175bf59dfddb7ddfbd51ffdc01835577113bddff99b24466002accee88ac5a781e34d2f096b5c3e187ad4b690f279bdf13568ace02497531fdb86420eca#512
#guard rol 255 == 0x85d6f8067f76fd67ef56df7700607ff7c44cd55de66ef77f80089119a22ab33b078f169e25ad34bc61e970f843cb52dac4d5e6f78091a2b37f6e5d4c3b2a1908#512

#guard run (.vpshufd .xmm5 .xmm0 0x93) == 0xfeedfacedeadbeef00c0ffee0badf00dccddeeff00112233445566778899aabb4b5a6978c3d2e1f08796a5b40f1e2d3c01234567fedcba987654321089abcdef#512

/-- `zmm5` after `vshufi32x4 zmm5, zmm0, zmm1, n`. -/
def shuf (n : BitVec 8) : BitVec 512 := run (.vshufi32x4 .xmm5 .xmm0 .xmm1 n)

#guard shuf 0x44 == 0x0123456789abcdefdeadbeefcafebabeffffffff800000007fffffff123456780f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
#guard shuf 0xee == 0x0f0f0f0ff0f0f0f05555aaaa3333ccccf0e1d2c3b4a5968713579bdf2468ace00badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff0011223344556677#512
#guard shuf 0x88 == 0xf0e1d2c3b4a5968713579bdf2468ace0ffffffff800000007fffffff123456788899aabbccddeeff001122334455667789abcdef01234567fedcba9876543210#512
#guard shuf 0xdd == 0x0f0f0f0ff0f0f0f05555aaaa3333cccc0123456789abcdefdeadbeefcafebabe0badf00dfeedfacedeadbeef00c0ffee0f1e2d3c4b5a6978c3d2e1f08796a5b4#512
#guard shuf 0x1b == 0xffffffff800000007fffffff123456780123456789abcdefdeadbeefcafebabe8899aabbccddeeff00112233445566770badf00dfeedfacedeadbeef00c0ffee#512

/-! `vprorq zmm5, zmm0, n` and `vpermq zmm5, zmm0, n`, run as the printed
strings in inline assembly on an Intel Xeon (Emerald Rapids, AVX-512F). -/

/-- `zmm5` after `vprorq zmm5, zmm0, n`. -/
def ror (n : BitVec 8) : BitVec 512 := run (.vprorq .xmm5 .xmm0 n)

#guard ror 0 == A
#guard ror 1 == 0x05d6f806ff76fd676f56df7780607ff7c44cd55de66ef77f80089119a22ab33b078f169e25ad34bc61e970f843cb52dac4d5e6f78091a2b37f6e5d4c3b2a1908#512
#guard ror 16 == 0xface0badf00dfeedffeedeadbeef00c0eeff8899aabbccdd667700112233445569780f1e2d3c4b5aa5b4c3d2e1f08796456789abcdef01233210fedcba987654#512
#guard ror 24 == 0xedface0badf00dfec0ffeedeadbeef00ddeeff8899aabbcc55667700112233445a69780f1e2d3c4b96a5b4c3d2e1f08723456789abcdef01543210fedcba9876#512
#guard ror 32 == 0xfeedface0badf00d00c0ffeedeadbeefccddeeff8899aabb44556677001122334b5a69780f1e2d3c8796a5b4c3d2e1f00123456789abcdef76543210fedcba98#512
#guard ror 63 == 0x175be01bfddbf59cbd5b7dde0181ffdd1133557799bbddff0022446688aaccee1e3c5a7896b4d2f087a5c3e10f2d4b6913579bde02468acffdb97530eca86421#512
#guard ror 64 == A
#guard ror 100 == 0xdfeedface0badf00f00c0ffeedeadbeebccddeeff8899aab3445566770011223c4b5a69780f1e2d308796a5b4c3d2e1ff0123456789abcde876543210fedcba9#512
#guard ror 255 == ror 63

/-- `zmm5` after `vpermq zmm5, zmm0, n`. -/
def permq (n : BitVec 8) : BitVec 512 := run (.vpermq .xmm5 .xmm0 n)

#guard permq 0x39 == 0x00112233445566770badf00dfeedfacedeadbeef00c0ffee8899aabbccddeefffedcba98765432100f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567#512
#guard permq 0x4e == 0x8899aabbccddeeff00112233445566770badf00dfeedfacedeadbeef00c0ffee89abcdef01234567fedcba98765432100f1e2d3c4b5a6978c3d2e1f08796a5b4#512
#guard permq 0x93 == 0xdeadbeef00c0ffee8899aabbccddeeff00112233445566770badf00dfeedfacec3d2e1f08796a5b489abcdef01234567fedcba98765432100f1e2d3c4b5a6978#512
#guard permq 0xe4 == A
#guard permq 0x1b == 0x00112233445566778899aabbccddeeffdeadbeef00c0ffee0badf00dfeedfacefedcba987654321089abcdef01234567c3d2e1f08796a5b40f1e2d3c4b5a6978#512
#guard permq 0x00 == 0x0011223344556677001122334455667700112233445566770011223344556677fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210#512
#guard permq 0xd8 == 0x0badf00dfeedface8899aabbccddeeffdeadbeef00c0ffee00112233445566770f1e2d3c4b5a697889abcdef01234567c3d2e1f08796a5b4fedcba9876543210#512
-- In place, and only the destination changes.
#guard ((ZOp.vprorq .xmm0 .xmm0 24).exec s).zmm .xmm0 == ror 24
#guard ((ZOp.vpermq .xmm0 .xmm0 0x39).exec s).zmm .xmm0 == permq 0x39
#guard ((ZOp.vprorq .xmm5 .xmm0 24).exec s).zmm .xmm0 == A
#guard ((ZOp.vpermq .xmm5 .xmm0 0x39).exec s).zmm .xmm1 == B

/-! The `EVEX.256` and `EVEX.128` forms (AVX512VL), `vprorq ymm5, ymm0, n`
and `vprorq xmm5, xmm0, n`, run as the printed strings in inline assembly on
an Intel Xeon (Emerald Rapids) with all of `zmm5` set first: each quadword
of the low 256 or 128 bits rotated, and the rest of `zmm5` zeroed. -/

/-- `zmm5` after `vprorq ymm5, ymm0, n` (or its `EVEX.128` form). -/
def vror (n : BitVec 8) (len : VLen := .l256) : BitVec 512 :=
  ((VOp.vprorq len .xmm5 .xmm0 n).exec s).zmm .xmm5

#guard vror 0 == 0x00000000000000000000000000000000000000000000000000000000000000000f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
#guard vror 1 == 0x0000000000000000000000000000000000000000000000000000000000000000078f169e25ad34bc61e970f843cb52dac4d5e6f78091a2b37f6e5d4c3b2a1908#512
#guard vror 16 == 0x000000000000000000000000000000000000000000000000000000000000000069780f1e2d3c4b5aa5b4c3d2e1f08796456789abcdef01233210fedcba987654#512
#guard vror 24 == 0x00000000000000000000000000000000000000000000000000000000000000005a69780f1e2d3c4b96a5b4c3d2e1f08723456789abcdef01543210fedcba9876#512
#guard vror 32 == 0x00000000000000000000000000000000000000000000000000000000000000004b5a69780f1e2d3c8796a5b4c3d2e1f00123456789abcdef76543210fedcba98#512
#guard vror 63 == 0x00000000000000000000000000000000000000000000000000000000000000001e3c5a7896b4d2f087a5c3e10f2d4b6913579bde02468acffdb97530eca86421#512
#guard vror 64 == 0x00000000000000000000000000000000000000000000000000000000000000000f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
#guard vror 100 == 0x0000000000000000000000000000000000000000000000000000000000000000c4b5a69780f1e2d308796a5b4c3d2e1ff0123456789abcde876543210fedcba9#512
#guard vror 255 == 0x00000000000000000000000000000000000000000000000000000000000000001e3c5a7896b4d2f087a5c3e10f2d4b6913579bde02468acffdb97530eca86421#512
#guard vror 24 .l128 == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023456789abcdef01543210fedcba9876#512
#guard vror 63 .l128 == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013579bde02468acffdb97530eca86421#512
-- In place, and only the destination changes.
#guard ((VOp.vprorq .l256 .xmm0 .xmm0 24).exec s).zmm .xmm0 == vror 24
#guard ((VOp.vprorq .l256 .xmm5 .xmm0 24).exec s).zmm .xmm0 == A
#guard ((VOp.vprorq .l256 .xmm5 .xmm0 24).exec s).zmm .xmm1 == B

-- The destination may be a source, and only the destination changes.
#guard ((ZOp.zbin .vpaddd .xmm0 .xmm0 .xmm1).exec s).zmm .xmm0 == bin .vpaddd
#guard ((ZOp.zbin .vpaddd .xmm5 .xmm0 .xmm1).exec s).zmm .xmm0 == A

/-! ## Bits 511:256 under the other vector instructions -/

/-- A state with `A` in `zmm5`. -/
def s5 : State := (ZOp.vpshufd .xmm5 .xmm0 0xe4).exec s

#guard s5.zmm .xmm5 == A

-- VEX-encoded instructions zero them (`vpaddd ymm5, ymm5, ymm5`).
#guard ((VOp.vbin .vpaddd .l256 .xmm5 .xmm5 .xmm5).exec s5).zmm .xmm5 == 0x1e3c5a7896b4d2f087a5c3e00f2d4b6813579bde02468acefdb97530eca86420#512
-- Legacy SSE instructions keep them (`paddd xmm5, xmm5`).
#guard ((XOp.bin .paddd .xmm5 .xmm5).exec s5).zmm .xmm5 == 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff00112233445566770f1e2d3c4b5a6978c3d2e1f08796a5b413579bde02468acefdb97530eca86420#512
-- `vzeroupper` zeroes bits 511:128.
#guard ((VOp.vzeroupper).exec s5).zmm .xmm5 == 0x89abcdef01234567fedcba9876543210#512

/-! ## Memory -/

#guard ((exec (.vmovdqu32Load .xmm5 { base := .rdi }) s).map (·.zmm .xmm5)) == some A
#guard (exec (.vmovdqu32Load .xmm5 { base := .rdi, disp := 1 }) s).isNone
-- The expected value is an Intel Xeon's.
#guard ((exec (.vmovshdupLoad .xmm5 { base := .rdi }) s).map (·.zmm .xmm5)) ==
  some 0x0badf00d0badf00ddeadbeefdeadbeef8899aabb8899aabb00112233001122330f1e2d3c0f1e2d3cc3d2e1f0c3d2e1f089abcdef89abcdeffedcba98fedcba98#512
#guard (exec (.vmovshdupLoad .xmm5 { base := .rdi, disp := 1 }) s).isNone
#guard addrs (.vmovshdupLoad .xmm5 { base := .rdi, disp := 8 }) s == [0x108]
#guard ((exec (.vbroadcasti32x4 .xmm5 { base := .rdi, disp := 16 }) s).map (·.zmm .xmm5)) ==
  some 0x0f1e2d3c4b5a6978c3d2e1f08796a5b40f1e2d3c4b5a6978c3d2e1f08796a5b40f1e2d3c4b5a6978c3d2e1f08796a5b40f1e2d3c4b5a6978c3d2e1f08796a5b4#512
#guard (exec (.vbroadcasti32x4 .xmm5 { base := .rdi, disp := 49 }) s).isNone
#guard ((exec (.vmovdqu32Store { base := .rdi, disp := 0x100 } .xmm1) s).map
  (·.mem.readW 0x200 512)) == some B
#guard (exec (.vmovdqu32Store { base := .rdi, disp := 0x101 } .xmm1) s).isNone

/-- `s` with the mask `k` in `rax`. -/
def sk (k : BitVec 64) : State := { s with gpr := fun r => if r = .rax then k else s.gpr r }

/-- `zmm5` after `kmovw k1, eax; vmovdqu64 zmm5 {k1}{z}, ZMMWORD PTR [rdi+disp]`. -/
def kld (k : BitVec 64) (disp : Int) : Option (BitVec 512) :=
  (exec (.kLoad .rax .xmm5 { base := .rdi, disp := disp }) (sk k)).map (·.zmm .xmm5)

/-- The 64 bytes at `0x200` after `kmovw k1, eax; vmovdqu64 ZMMWORD PTR
[rdi+disp] {k1}, zmm1`. -/
def kst (k : BitVec 64) (disp : Int) : Option (BitVec 512) :=
  (exec (.kStore { base := .rdi, disp := disp } .rax .xmm1) (sk k)).map (·.mem.readW 0x200 512)

#guard kld 0xA5 0 == some 0x0badf00dfeedface00000000000000008899aabbccddeeff00000000000000000000000000000000c3d2e1f08796a5b40000000000000000fedcba9876543210#512
-- Only bits 7:0 of the mask are used.
#guard kld 0x1234FFA5 0 == kld 0xA5 0
-- The masked-off quadwords may lie outside the regions, and are not read.
#guard kld 0x07 40 == some 0x000000000000000000000000000000000000000000000000000000000000000000000000000000000badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff#512
#guard (kld 0x0F 40).isNone
#guard kld 0 1000 == some 0
#guard kst 0x5A 0x100 == some 0x00000000000000005555aaaa3333cccc000000000000000013579bdf2468ace00123456789abcdef0000000000000000ffffffff800000000000000000000000#512
#guard kst 0x07 0x128 == some 0xdeadbeefcafebabeffffffff800000007fffffff1234567800000000000000000000000000000000000000000000000000000000000000000000000000000000#512
#guard (kst 0x0F 0x128).isNone
#guard (kst 0x5A 0x100) == kst 0x1234FF5A 0x100
-- They leak the address and the mask.
#guard addrs (.kLoad .rax .xmm5 { base := .rdi, disp := 8 }) (sk 0x1234FFA5) == [0x108, 0xA5]
#guard addrs (.kStore { base := .rdi } .rax .xmm1) (sk 0x07) == [0x100, 0x07]

/-- `zmm5` after `kmovq k1, rax; vmovdqu8 zmm5 {k1}{z}, ZMMWORD PTR [rdi+disp]`. -/
def kld8 (k : BitVec 64) (disp : Int) : Option (BitVec 512) :=
  (exec (.kLoad8 .rax .xmm5 { base := .rdi, disp := disp }) (sk k)).map (·.zmm .xmm5)

/-- The 64 bytes at `0x200` after `kmovq k1, rax; vmovdqu8 ZMMWORD PTR
[rdi+disp] {k1}, zmm1`. -/
def kst8 (k : BitVec 64) (disp : Int) : Option (BitVec 512) :=
  (exec (.kStore8 { base := .rdi, disp := disp } .rax .xmm1) (sk k)).map (·.mem.readW 0x200 512)

#guard kld8 0xF0F05A5A0123FFFF 0 == some 0x0badf00d00000000deadbeef00000000009900bbcc00ee00001100334400660000000000000000780000e1000000a5b489abcdef01234567fedcba9876543210#512
-- Bit 63 of the mask enables byte 63.
#guard kld8 0x8000000000000001 0 == some 0x0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010#512
#guard kld8 0xFFFFFFFFFFFFFFFF 0 == some A
-- The masked-off bytes may lie outside the regions, and are not read.
#guard kld8 0xFFFFFF 40 == some 0x000000000000000000000000000000000000000000000000000000000000000000000000000000000badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff#512
#guard (kld8 0x1FFFFFF 40).isNone
#guard kld8 0 1000 == some 0
#guard kst8 0x0123456789ABCDEF 0x100 == some 0x00000000000000f00000aa000000cccc00e1000000a5008700579b000068ace001000000890000efde00be00ca00babeffff0000800000007fffff0012345678#512
#guard kst8 0x8000000000000001 0x100 == some 0x0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078#512
#guard kst8 0xFFFFFF 0x128 == some 0xdeadbeefcafebabeffffffff800000007fffffff1234567800000000000000000000000000000000000000000000000000000000000000000000000000000000#512
#guard (kst8 0x1FFFFFF 0x128).isNone
#guard kst8 0 0x1000 == some 0
-- They leak the address and the whole mask.
#guard addrs (.kLoad8 .rax .xmm5 { base := .rdi, disp := 8 }) (sk 0x1234FFA5) == [0x108, 0x1234FFA5]
#guard addrs (.kStore8 { base := .rdi } .rax .xmm1) (sk 0x8000000000000007) == [0x100, 0x8000000000000007]

/-- `zmm5` after `op zmm5, zmm1, QWORD PTR [rdi+disp]{1to8}`, where memory
holds `A`. -/
def bcst (op : ZBcstOp) (disp : Int) : Option (BitVec 512) :=
  (exec (.zbcst op .xmm5 .xmm1 { base := .rdi, disp := disp }) s).map (·.zmm .xmm5)

#guard bcst .vpmuludq 13 == some 0xa9eafc0b92514030241bf514a373435c7f6593afbe64b71b19ad2e01172c0f606116d62142098d638f2845da3c6674265a44d5e6800000000cd697062fe36618#512
#guard bcst .vpmuludq 56 == some 0xefef0a2a5b5c412032fcfe50ca8a0428b3e439a15f39f6a22441b419d06ddc4089187141579e1c52ca2571fb813dd0e47f76fd67000000001220da14dfa6c490#512
#guard bcst .vpandq 13 == some 0x00070605b080a0c0500582a0300188ccf0819281b4818285100792852408a8c000030425808989cdd08596a58088aa8cf08796a580000000708796a510000248#512
#guard bcst .vpandq 56 == some 0x0b0d000df0e0f0c00105a0083221c8cc00a1d001b4a592860305900d2468a8c00121400588a9c8ce0aadb00dcaecba8e0badf00d800000000badf00d12245248#512
#guard bcst .vporq 13 == some 0xff8f9faff4f9fbfdf5d7beafb7bbefcdf0e7d6e7b4adbfcff3d79fffb4e9afedf1a7d7e7bdabefeffeafbeeffeffbbffffffffffb489abcdffffffffb6bdfffd#512
#guard bcst .vporq 56 == some 0x0fafff0ffefdfafe5ffdfaaffffffecefbedf2cffeedfecf1bfffbdffeedfeee0baff56fffefffefdfadfeeffefffafefffffffffeedface7ffffffffefdfefe#512
#guard bcst .vporq 0 == some 0xffdfbf9ff6f4f2f0ffddbaba7777fedcfefdfadbf6f5b697ffdfbbdf767cbef0fffffffffffffffffefdbefffefebabefffffffff6543210ffffffff76747678#512
-- The quadword must lie within the regions.
#guard (bcst .vpmuludq 57).isNone
#guard (bcst .vpandq (-1)).isNone
-- The destination may be the source, and only the destination changes.
#guard ((exec (.zbcst .vporq .xmm1 .xmm1 { base := .rdi }) s).map (·.zmm .xmm1)) == bcst .vporq 0
#guard ((exec (.zbcst .vporq .xmm5 .xmm1 { base := .rdi }) s).map (·.zmm .xmm1)) == some B

/-- `zmm5` after `vpbroadcastd zmm5, DWORD PTR [rdi+disp]`, where memory
holds `A`. -/
def bcstD (disp : Int) : Option (BitVec 512) :=
  (exec (.vpbroadcastdZ .xmm5 { base := .rdi, disp := disp }) s).map (·.zmm .xmm5)

#guard bcstD 0 == some 0x76543210765432107654321076543210765432107654321076543210765432107654321076543210765432107654321076543210765432107654321076543210#512
#guard bcstD 13 == some 0xb489abcdb489abcdb489abcdb489abcdb489abcdb489abcdb489abcdb489abcdb489abcdb489abcdb489abcdb489abcdb489abcdb489abcdb489abcdb489abcd#512
#guard bcstD 60 == some 0x0badf00d0badf00d0badf00d0badf00d0badf00d0badf00d0badf00d0badf00d0badf00d0badf00d0badf00d0badf00d0badf00d0badf00d0badf00d0badf00d#512
-- The doubleword must lie within the regions.
#guard (bcstD 61).isNone
#guard (bcstD (-1)).isNone

/-- `zmm5` after `vpaddd zmm5, zmm1, DWORD PTR [rdi+disp]{1to16}`, where
memory holds `A`. -/
def bcstAdd (disp : Int) : Option (BitVec 512) :=
  (exec (.zbcstd .vpaddd .xmm5 .xmm1 { base := .rdi, disp := disp }) s).map (·.zmm .xmm5)

#guard bcstAdd 0 == some 0x8563411f67452300cba9dcbaa987fedc673604d32af9c89789abcdef9abcdef077777777ffffffff5501f0ff4152ecce7654320ff6543210f654320f88888888#512
#guard bcstAdd 13 == some 0xc398badca57a9cbd09df5677e7bd7899a56b7e90692f4254c7e147acd8f258adb5acf1343e3579bc93376abc7f88668bb489abcc3489abcd3489abccc6be0245#512
#guard bcstAdd 60 == some 0x1abcff1cfc9ee0fd61039ab73ee1bcd9fc8fc2d0c05386941f058bec30169ced0cd135749559bdfcea5baefcd6acaacb0badf00c8badf00d8badf00c1de24685#512
#guard (bcstAdd 61).isNone
#guard (bcstAdd (-1)).isNone
-- The destination may be the source, and only the destination changes.
#guard ((exec (.zbcstd .vpaddd .xmm1 .xmm1 { base := .rdi }) s).map (·.zmm .xmm1)) == bcstAdd 0
#guard ((exec (.zbcstd .vpaddd .xmm5 .xmm1 { base := .rdi }) s).map (·.zmm .xmm1)) == some B
-- Each leaks its address.
#guard addrs (.vpbroadcastdZ .xmm5 { base := .rdi, disp := 8 }) s == [0x108]
#guard addrs (.zbcstd .vpaddd .xmm5 .xmm1 { base := .rdi, disp := 8 }) s == [0x108]

/-! ## Printing -/

#guard Instr.asm (.zop (.zbin .vpaddd .xmm1 .xmm2 .xmm15)) == ["vpaddd zmm1, zmm2, zmm15"]
#guard Instr.asm (.zop (.zbin .vpxord .xmm1 .xmm2 .xmm3)) == ["vpxord zmm1, zmm2, zmm3"]
#guard Instr.asm (.zop (.zbin .vpunpckhqdq .xmm4 .xmm5 .xmm6)) == ["vpunpckhqdq zmm4, zmm5, zmm6"]
#guard Instr.asm (.zop (.vprold .xmm7 .xmm8 12)) == ["vprold zmm7, zmm8, 12"]
#guard Instr.asm (.zop (.vpshufd .xmm9 .xmm10 147)) == ["vpshufd zmm9, zmm10, 147"]
#guard Instr.asm (.zop (.vshufi32x4 .xmm11 .xmm12 .xmm13 0x88)) ==
  ["vshufi32x4 zmm11, zmm12, zmm13, 136"]
#guard Instr.asm (.zop (.zbin .vpaddq .xmm1 .xmm2 .xmm3)) == ["vpaddq zmm1, zmm2, zmm3"]
#guard Instr.asm (.zop (.zbin .vpmuludq .xmm4 .xmm5 .xmm15)) == ["vpmuludq zmm4, zmm5, zmm15"]
#guard Instr.asm (.zop (.zbin .vpandq .xmm0 .xmm1 .xmm2)) == ["vpandq zmm0, zmm1, zmm2"]
#guard Instr.asm (.zop (.zbin .vporq .xmm0 .xmm1 .xmm2)) == ["vporq zmm0, zmm1, zmm2"]
#guard Instr.asm (.zop (.zbin .vpandnq .xmm0 .xmm1 .xmm2)) == ["vpandnq zmm0, zmm1, zmm2"]
#guard Instr.asm (.zop (.vshift .vpsllq .xmm3 .xmm4 38)) == ["vpsllq zmm3, zmm4, 38"]
#guard Instr.asm (.zop (.vshift .vpsrlq .xmm10 .xmm11 26)) == ["vpsrlq zmm10, zmm11, 26"]
#guard Instr.asm (.zop (.vshift .vpslld .xmm5 .xmm0 7)) == ["vpslld zmm5, zmm0, 7"]
#guard Instr.asm (.zop (.vshift .vpsrld .xmm10 .xmm11 24)) == ["vpsrld zmm10, zmm11, 24"]
#guard Instr.asm (.zop (.vshift .vpsrad .xmm3 .xmm12 31)) == ["vpsrad zmm3, zmm12, 31"]
#guard Instr.encode (.zop (.vshift .vpslld .xmm5 .xmm0 7)) == some [[0x62, 0xf1, 0x55, 0x48, 0x72, 0xf0, 0x07]]
#guard Instr.encode (.zop (.vshift .vpsrld .xmm10 .xmm11 24)) == some [[0x62, 0xd1, 0x2d, 0x48, 0x72, 0xd3, 0x18]]
#guard Instr.encode (.zop (.vshift .vpsrad .xmm3 .xmm12 31)) == some [[0x62, 0xd1, 0x65, 0x48, 0x72, 0xe4, 0x1f]]
#guard Instr.asm (.zop (.vpbroadcastq .xmm12 .xmm13)) == ["vpbroadcastq zmm12, xmm13"]
#guard Instr.asm (.zop (.vmovdqa64 .xmm14 .xmm15)) == ["vmovdqa64 zmm14, zmm15"]
#guard Instr.asm (.zop (.vprorq .xmm1 .xmm14 63)) == ["vprorq zmm1, zmm14, 63"]
#guard Instr.asm (.vop (.vprorq .l256 .xmm1 .xmm14 63)) == ["vprorq ymm1, ymm14, 63"]
#guard Instr.asm (.vop (.vprorq .l128 .xmm15 .xmm2 24)) == ["vprorq xmm15, xmm2, 24"]
#guard Instr.asm (.zop (.vpermq .xmm15 .xmm2 0x93)) == ["vpermq zmm15, zmm2, 147"]
#guard Instr.asm (.vmovdqu32Load .xmm0 { base := .rsi, disp := 64 }) ==
  ["vmovdqu32 zmm0, ZMMWORD PTR [rsi+64]"]
#guard Instr.asm (.vmovshdupLoad .xmm12 { base := .r10, disp := 1024 }) ==
  ["vmovshdup zmm12, ZMMWORD PTR [r10+1024]"]
#guard Instr.asm (.vmovdqu32Store { base := .rcx } .xmm14) == ["vmovdqu32 ZMMWORD PTR [rcx], zmm14"]
#guard Instr.asm (.kLoad .rcx .xmm3 { base := .rdx, disp := 64 }) ==
  ["kmovw k1, ecx", "vmovdqu64 zmm3 {k1}{z}, ZMMWORD PTR [rdx+64]"]
#guard Instr.asm (.kStore { base := .rdx, disp := 64 } .r10 .xmm15) ==
  ["kmovw k1, r10d", "vmovdqu64 ZMMWORD PTR [rdx+64] {k1}, zmm15"]
#guard Instr.asm (.kLoad8 .rcx .xmm3 { base := .rdx, disp := 64 }) ==
  ["kmovq k1, rcx", "vmovdqu8 zmm3 {k1}{z}, ZMMWORD PTR [rdx+64]"]
#guard Instr.asm (.kStore8 { base := .rdx, disp := 64 } .r10 .xmm15) ==
  ["kmovq k1, r10", "vmovdqu8 ZMMWORD PTR [rdx+64] {k1}, zmm15"]
#guard Instr.asm (.vbroadcasti32x4 .xmm1 { base := .rdi, disp := 48 }) ==
  ["vbroadcasti32x4 zmm1, XMMWORD PTR [rdi+48]"]
#guard Instr.asm (.zbcst .vpmuludq .xmm5 .xmm1 { base := .rdi, disp := 13 }) ==
  ["vpmuludq zmm5, zmm1, QWORD PTR [rdi+13]{1to8}"]
#guard Instr.asm (.zbcst .vpandq .xmm0 .xmm9 { base := .rsp }) ==
  ["vpandq zmm0, zmm9, QWORD PTR [rsp]{1to8}"]
#guard Instr.asm
    (.zbcst .vporq .xmm15 .xmm14 { base := .rdi, index := some .rax, scale := 8, disp := -8 }) ==
  ["vporq zmm15, zmm14, QWORD PTR [rdi+rax*8-8]{1to8}"]
#guard Instr.asm (.vpbroadcastdZ .xmm3 { base := .rdi, disp := 52 }) ==
  ["vpbroadcastd zmm3, DWORD PTR [rdi+52]"]
#guard Instr.asm (.zbcstd .vpaddd .xmm12 .xmm12 { base := .rdi, disp := 4 }) ==
  ["vpaddd zmm12, zmm12, DWORD PTR [rdi+4]{1to16}"]

/-! ## Required features -/

#guard isa.requires (.zop (.zbin .vpaddd .xmm0 .xmm1 .xmm2)) == ["avx512f"]
#guard isa.requires (.zop (.vprold .xmm0 .xmm1 7)) == ["avx512f"]
#guard isa.requires (.zop (.vprorq .xmm0 .xmm1 7)) == ["avx512f"]
#guard isa.requires (.vop (.vprorq .l256 .xmm0 .xmm1 7)) == ["avx512f", "avx512vl"]
#guard isa.requires (.vop (.vprorq .l128 .xmm0 .xmm1 7)) == ["avx512f", "avx512vl"]
#guard isa.requires (.zop (.vpshufd .xmm0 .xmm1 0)) == ["avx512f"]
#guard isa.requires (.zop (.vshufi32x4 .xmm0 .xmm1 .xmm2 0)) == ["avx512f"]
#guard isa.requires (.zop (.zbin .vpmuludq .xmm0 .xmm1 .xmm2)) == ["avx512f"]
#guard isa.requires (.zop (.vshift .vpsrlq .xmm0 .xmm1 26)) == ["avx512f"]
#guard isa.requires (.zop (.vshift .vpsrad .xmm0 .xmm1 26)) == ["avx512f"]
#guard isa.requires (.zop (.vpbroadcastq .xmm0 .xmm1)) == ["avx512f"]
#guard isa.requires (.zop (.vmovdqa64 .xmm0 .xmm1)) == ["avx512f"]
#guard isa.requires (.vmovdqu32Load .xmm0 { base := .rdi }) == ["avx512f"]
#guard isa.requires (.vmovshdupLoad .xmm0 { base := .rdi }) == ["avx512f"]
#guard isa.requires (.vmovdqu32Store { base := .rdi } .xmm0) == ["avx512f"]
#guard isa.requires (.vbroadcasti32x4 .xmm0 { base := .rdi }) == ["avx512f"]
#guard isa.requires (.kLoad .rax .xmm0 { base := .rdi }) == ["avx512f"]
#guard isa.requires (.kStore { base := .rdi } .rax .xmm0) == ["avx512f"]
#guard isa.requires (.kLoad8 .rax .xmm0 { base := .rdi }) == ["avx512f", "avx512bw"]
#guard isa.requires (.kStore8 { base := .rdi } .rax .xmm0) == ["avx512f", "avx512bw"]
#guard isa.requires (.zbcst .vpmuludq .xmm0 .xmm1 { base := .rdi }) == ["avx512f"]
#guard isa.requires (.zbcst .vpandq .xmm0 .xmm1 { base := .rdi }) == ["avx512f"]
#guard isa.requires (.zbcst .vporq .xmm0 .xmm1 { base := .rdi }) == ["avx512f"]
#guard isa.requires (.vpbroadcastdZ .xmm0 { base := .rdi }) == ["avx512f"]
#guard isa.requires (.zbcstd .vpaddd .xmm0 .xmm1 { base := .rdi }) == ["avx512f"]
#guard isa.requires (.zop (.vpermw .xmm0 .xmm1 .xmm2)) == ["avx512bw"]
#guard isa.requires (.zop (.vpsrlvw .xmm0 .xmm1 .xmm2)) == ["avx512bw"]
#guard isa.requires (.zop (.vextracti32x4 .xmm0 .xmm1 1)) == ["avx512f"]
#guard isa.requires (.zop (.vpermqv .xmm0 .xmm1 .xmm2)) == ["avx512f"]
#guard isa.requires (.zop (.vprolvq .xmm0 .xmm1 .xmm2)) == ["avx512f"]
#guard isa.requires (.vpcmpltuw .rax .xmm0 .xmm1) == ["avx512f", "avx512bw"]

/-! ## VPERMW, VPSRLVW, VEXTRACTI32X4, and VPCMPUW with KMOVD

Each expected value was computed on an Intel Xeon with AVX512BW (Sapphire
Rapids, AVX512_FP16) through the instruction's intrinsic
(`_mm512_permutexvar_epi16`, `_mm512_srlv_epi16`,
`_mm512_extracti32x4_epi32` with `_mm512_zextsi128_si512`, and
`_mm512_cmplt_epu16_mask`), on `A` and `B` and on `C`, whose words are
shift counts in and out of range (0 to 15, then 16, 17, `0xffff`, `0x8000`,
4, 0, 15, 1, 31, 32, `0x10`, 3, 8, 12, 2 and `0x100`). The bytes of each
encoding are LLVM's for the printed text (`llvm-mc -triple=x86_64
-x86-asm-syntax=intel -output-asm-variant=1 -show-encoding`, LLVM 18). -/

def C : BitVec 512 := 0x1000002000c0008000300100020001f0001000f000000048000ffff00110010000f000e000d000c000b000a0009000800070006000500040003000200010000#512

/-- `s` with `C` in `zmm2`, and `rax` all ones. -/
def sC : State :=
  { s with
    gpr := fun r => if r = .rax then -1 else s.gpr r
    xmm := fun r => if r = .xmm2 then C.extractLsb' 0 128 else s.xmm r
    ymmHi := fun r => if r = .xmm2 then C.extractLsb' 128 128 else s.ymmHi r
    zmmHi := fun r => if r = .xmm2 then C.extractLsb' 256 256 else s.zmmHi r }

#guard sC.zmm .xmm2 == C && sC.zmm .xmm0 == A && sC.zmm .xmm1 == B

/-- `zmm5` after `op`, from `sC`. -/
def runC (op : ZOp) : BitVec 512 := (op.exec sC).zmm .xmm5

-- `vpermw zmm5, zmm0, zmm1` and the others: the indices first.
#guard runC (.vpermw .xmm5 .xmm0 .xmm1) == 0x89ab89ab89ab456789ab01235678456733335555f0f00f0f24681357b4a5f0e10f0ff0f0aaaacccc9bdface0d2c39687dead01237ffffffff0f0cccc9687ace0#512
#guard runC (.vpermw .xmm5 .xmm1 .xmm0) == 0x0f1e0f1e66776677ccdde1f0001169787654fedc012389ab88990bada5b43210fedc89abc3d20f1e4b5a0f1ef00df00d0bad0bad321032100bad0badeeffffee#512
#guard runC (.vpermw .xmm5 .xmm2 .xmm0) == 0x3210ba986978a5b4fedc667732100bad76540f1e3210456732100bad445566770f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
-- `vpsrlvw zmm5, zmm0, zmm2` and the others: the counts second.
#guard runC (.vpsrlvw .xmm5 .xmm0 .xmm2) == 0x00003c03000f00fa1bd5000000000000444c0001ccdd0eef0000000000000000000000000002000600180038004300a501130337000904561fdb2ea63b2a3210#512
#guard runC (.vpsrlvw .xmm5 .xmm0 .xmm1) == 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045670000000000000000#512
#guard runC (.vpsrlvw .xmm5 .xmm1 .xmm2) == 0x000003c3000f00f00aaa00000000000078700001b4a509680000000000000000000000010004000c001b002f006500ba01ff03ff040000000fff3fff091a5678#512
-- `vextracti32x4 xmm5, zmm0, n`: lane `n mod 4`, the rest of `zmm5` zeroed.
#guard runC (.vextracti32x4 .xmm5 .xmm0 0) == 0x89abcdef01234567fedcba9876543210#512
#guard runC (.vextracti32x4 .xmm5 .xmm0 1) == 0x0f1e2d3c4b5a6978c3d2e1f08796a5b4#512
#guard runC (.vextracti32x4 .xmm5 .xmm0 2) == 0x8899aabbccddeeff0011223344556677#512
#guard runC (.vextracti32x4 .xmm5 .xmm0 3) == 0x0badf00dfeedfacedeadbeef00c0ffee#512
#guard runC (.vextracti32x4 .xmm5 .xmm0 7) == runC (.vextracti32x4 .xmm5 .xmm0 3)
-- In place, and only the destination changes.
#guard ((ZOp.vpermw .xmm0 .xmm0 .xmm1).exec sC).zmm .xmm0 == runC (.vpermw .xmm5 .xmm0 .xmm1)
#guard ((ZOp.vpsrlvw .xmm2 .xmm0 .xmm2).exec sC).zmm .xmm2 == runC (.vpsrlvw .xmm5 .xmm0 .xmm2)
#guard ((ZOp.vextracti32x4 .xmm0 .xmm0 2).exec sC).zmm .xmm0 == runC (.vextracti32x4 .xmm5 .xmm0 2)
#guard [ZOp.vpermw .xmm5 .xmm0 .xmm1, .vpsrlvw .xmm5 .xmm0 .xmm2, .vextracti32x4 .xmm5 .xmm0 1].all fun o =>
  (o.exec sC).zmm .xmm0 == A && (o.exec sC).zmm .xmm1 == B && (o.exec sC).zmm .xmm2 == C

/-- `rax` after `vpcmpuw k1, zmmA, zmmB, 1; kmovd eax, k1`, from `sC` (whose
`rax` is all ones: bits 63:32 are zeroed). -/
def cmplt (a b : XReg) : Option (BitVec 64) := (exec (.vpcmpltuw .rax a b) sC).map (·.gpr .rax)

#guard cmplt .xmm0 .xmm1 == some 0x82cd7be5
#guard cmplt .xmm1 .xmm0 == some 0x7d32841a
#guard cmplt .xmm0 .xmm0 == some 0
#guard cmplt .xmm0 .xmm2 == some 0x000c0000
#guard cmplt .xmm2 .xmm5 == some 0xfffbffff
-- Only `rax` changes, and no memory is accessed.
#guard (exec (.vpcmpltuw .rax .xmm0 .xmm1) sC).all fun t =>
  t.zmm .xmm0 == A && t.zmm .xmm1 == B && t.gpr .rdi == sC.gpr .rdi && t.mem.readW 0x100 512 == A
#guard addrs (.vpcmpltuw .rax .xmm0 .xmm1) sC == []

-- Printing and encoding.
#guard Instr.asm (.zop (.vpermw .xmm3 .xmm12 .xmm9)) == ["vpermw zmm3, zmm12, zmm9"]
#guard Instr.asm (.zop (.vpsrlvw .xmm10 .xmm2 .xmm14)) == ["vpsrlvw zmm10, zmm2, zmm14"]
#guard Instr.asm (.zop (.vextracti32x4 .xmm9 .xmm13 3)) == ["vextracti32x4 xmm9, zmm13, 3"]
#guard Instr.asm (.vpcmpltuw .r11 .xmm12 .xmm9) == ["vpcmpuw k1, zmm12, zmm9, 1", "kmovd r11d, k1"]
#guard Instr.encode (.zop (.vpermw .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf2, 0xfd, 0x48, 0x8d, 0xe9]]
#guard Instr.encode (.zop (.vpermw .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd2, 0x9d, 0x48, 0x8d, 0xd9]]
#guard Instr.encode (.zop (.vpsrlvw .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf2, 0xfd, 0x48, 0x10, 0xe9]]
#guard Instr.encode (.zop (.vpsrlvw .xmm10 .xmm2 .xmm14)) == some [[0x62, 0x52, 0xed, 0x48, 0x10, 0xd6]]
#guard Instr.encode (.zop (.vextracti32x4 .xmm5 .xmm0 1)) == some [[0x62, 0xf3, 0x7d, 0x48, 0x39, 0xc5, 0x01]]
#guard Instr.encode (.zop (.vextracti32x4 .xmm9 .xmm13 3)) == some [[0x62, 0x53, 0x7d, 0x48, 0x39, 0xe9, 0x03]]
#guard Instr.encode (.vpcmpltuw .rax .xmm0 .xmm1) ==
  some [[0x62, 0xf3, 0xfd, 0x48, 0x3e, 0xc9, 0x01], [0xc5, 0xfb, 0x93, 0xc1]]
#guard Instr.encode (.vpcmpltuw .r11 .xmm12 .xmm9) ==
  some [[0x62, 0xd3, 0x9d, 0x48, 0x3e, 0xc9, 0x01], [0xc5, 0x7b, 0x93, 0xd9]]

/-! ## VPERMQ with the indices in a register, and VPROLVQ

Each expected value was computed on an Intel Xeon with AVX512_FP16
(Sapphire Rapids) through the instruction's intrinsic
(`_mm512_permutexvar_epi64` and `_mm512_rolv_epi64`), on `A`, `B` and `C`
(`C`'s quadwords as indices are 0 to 7, and as counts from 0 to above 64;
`B`'s are large), and the bytes of each encoding are LLVM's for the printed
text, as above. -/

-- `vpermq zmm5, zmm0, zmm1` and the others: the indices first.
#guard runC (.vpermqv .xmm5 .xmm0 .xmm1) == 0x5555aaaa3333cccc5555aaaa3333cccc0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f07fffffff1234567813579bdf2468ace00f0f0f0ff0f0f0f07fffffff12345678#512
#guard runC (.vpermqv .xmm5 .xmm1 .xmm0) == 0xfedcba987654321000112233445566770badf00dfeedfacefedcba98765432100badf00dfeedfacedeadbeef00c0ffeefedcba9876543210fedcba9876543210#512
#guard runC (.vpermqv .xmm5 .xmm2 .xmm0) == 0xfedcba98765432100badf00dfeedface0011223344556677fedcba98765432100011223344556677fedcba98765432100011223344556677fedcba9876543210#512
-- `vprolvq zmm5, zmm0, zmm2` and the others: the counts second.
#guard runC (.vprolvq .xmm5 .xmm0 .xmm2) == 0xadf00dfeedface0b80607ff76f56df77899aabbccddeeff82233445566770011e2d3c4b5a69780f1d2e1f08796a5b4c39abcdef012345678fedcba9876543210#512
#guard runC (.vprolvq .xmm5 .xmm0 .xmm1) == 0xface0badf00dfeeddbeef00c0ffeedea4cd55de66ef77fc4445566770011223334bc078f169e25ad30f4b87c21e5a96d89abcdef0123456710fedcba98765432#512
#guard runC (.vprolvq .xmm5 .xmm1 .xmm0) == 0xc3c3fc3c3c3c03c3f33315556aaa8cccf870e961da52cb437009abcdef923456ef0123456789abcdabedeadbeefcafeb0000007fffffffc0ffff123456787fff#512
-- In place, and only the destination changes.
#guard ((ZOp.vpermqv .xmm0 .xmm0 .xmm1).exec sC).zmm .xmm0 == runC (.vpermqv .xmm5 .xmm0 .xmm1)
#guard ((ZOp.vpermqv .xmm1 .xmm0 .xmm1).exec sC).zmm .xmm1 == runC (.vpermqv .xmm5 .xmm0 .xmm1)
#guard ((ZOp.vprolvq .xmm0 .xmm0 .xmm2).exec sC).zmm .xmm0 == runC (.vprolvq .xmm5 .xmm0 .xmm2)
#guard ((ZOp.vprolvq .xmm2 .xmm0 .xmm2).exec sC).zmm .xmm2 == runC (.vprolvq .xmm5 .xmm0 .xmm2)
#guard [ZOp.vpermqv .xmm5 .xmm0 .xmm1, .vprolvq .xmm5 .xmm0 .xmm2].all fun o =>
  (o.exec sC).zmm .xmm0 == A && (o.exec sC).zmm .xmm1 == B && (o.exec sC).zmm .xmm2 == C

-- Printing and encoding.
#guard Instr.asm (.zop (.vpermqv .xmm3 .xmm12 .xmm9)) == ["vpermq zmm3, zmm12, zmm9"]
#guard Instr.asm (.zop (.vprolvq .xmm10 .xmm2 .xmm14)) == ["vprolvq zmm10, zmm2, zmm14"]
#guard Instr.encode (.zop (.vpermqv .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf2, 0xfd, 0x48, 0x36, 0xe9]]
#guard Instr.encode (.zop (.vpermqv .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd2, 0x9d, 0x48, 0x36, 0xd9]]
#guard Instr.encode (.zop (.vprolvq .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf2, 0xfd, 0x48, 0x15, 0xe9]]
#guard Instr.encode (.zop (.vprolvq .xmm10 .xmm2 .xmm14)) == some [[0x62, 0x52, 0xed, 0x48, 0x15, 0xd6]]

/-! ## VPCOMPRESSW with KMOVD, and POPCNT

Each expected value was computed on an Intel Xeon with AVX512_VBMI2 (Granite
Rapids) in C inline assembly (`kmovd k1, r32; vpcompressw zmm5 {k1}{z}, zmm2`,
and `popcnt` after `stc`, with the flags it leaves), and the bytes of each
encoding are LLVM's for the printed text, as above. -/

/-- `zmm5` (all ones before) after `kmovd k1, eax; vpcompressw zmm5 {k1}{z},
zmm`, from `sC` with `rax = k`. -/
def compress (k : BitVec 64) (r : XReg) : Option (BitVec 512) :=
  (exec (.vpcompressw .xmm5 .rax r) (sC.setReg .rax k)).map (·.zmm .xmm5)

#guard compress 0x6a5c9b37 .xmm0 == some 0xf00dfeeddead00c0aabbeeff001122330f1e6978c3d28796a5b401234567ba9876543210#512
#guard compress 0xffffffff .xmm0 == some A
#guard compress 0 .xmm0 == some 0
#guard compress 0x80000001 .xmm0 == some 0x0bad3210#512
-- Bits 63:32 of the register are not used.
#guard compress 0x123456780f0ff00f .xmm0 == some 0xdeadbeef00c0ffee00112233445566770f1e2d3c4b5a6978fedcba9876543210#512
#guard compress 0x6a5c9b37 .xmm1 == some 0x0f0ff0f055553333d2c3968713579bdf0123cdefdeadcafebabe80000000ffff12345678#512
-- In place, and only the destination changes.
#guard (exec (.vpcompressw .xmm0 .rax .xmm0) (sC.setReg .rax 0x80000001)).map (·.zmm .xmm0) == some 0x0bad3210#512
#guard (exec (.vpcompressw .xmm5 .rax .xmm0) sC).all fun t =>
  t.zmm .xmm0 == A && t.zmm .xmm1 == B && t.zmm .xmm2 == C && t.gpr .rax == sC.gpr .rax && t.mem.readW 0x100 512 == A
-- It leaks the mask and the source.
#guard addrs (.vpcompressw .xmm5 .rax .xmm0) (sC.setReg .rax 0x80000001) ==
  0x80000001 :: [0xfedcba9876543210, 0x89abcdef01234567, 0xc3d2e1f08796a5b4, 0x0f1e2d3c4b5a6978, 0x0011223344556677,
    0x8899aabbccddeeff, 0xdeadbeef00c0ffee, 0x0badf00dfeedface]

/-- `rdx` and CF, ZF, SF and OF after `popcnt rdx, rcx` with `rcx = x`. -/
def pcnt (x : BitVec 64) : Option (BitVec 64 × List (Option Bool)) :=
  (exec (.popcnt .rdx .rcx) (sC.setReg .rcx x)).map fun t => (t.gpr .rdx, [t.cf, t.zf, t.sf, t.of])

#guard pcnt 0 == some (0, [some false, some true, some false, some false])
#guard pcnt 1 == some (1, [some false, some false, some false, some false])
#guard pcnt (-1) == some (64, [some false, some false, some false, some false])
#guard pcnt 0x8000000000000000 == some (1, [some false, some false, some false, some false])
#guard pcnt 0x123456789abcdef0 == some (32, [some false, some false, some false, some false])
#guard addrs (.popcnt .rdx .rcx) (sC.setReg .rcx 7) == [7]

/-! Neither may take secret data: code that does is not constant time. -/

example : ¬ ConstantTime (M := isa) (fun _ => True) (fun s₁ s₂ => s₁.gpr .rax = s₂.gpr .rax)
    (.block [.vpcompressw .xmm5 .rax .xmm0]) := fun h =>
  absurd (h sC (sC.setZ .xmm0 0 0 0 0) _ _ _ _ trivial trivial rfl (.block rfl) (.block rfl)) (by decide +kernel)

example : ¬ ConstantTime (M := isa) (fun _ => True) (fun s₁ s₂ => s₁.zmm .xmm0 = s₂.zmm .xmm0)
    (.block [.vpcompressw .xmm5 .rax .xmm0]) := fun h =>
  absurd (h (sC.setReg .rax 0) (sC.setReg .rax 1) _ _ _ _ trivial trivial rfl (.block rfl) (.block rfl)) (by decide +kernel)

example : ¬ ConstantTime (M := isa) (fun _ => True) (fun _ _ => True) (.block [.popcnt .rdx .rcx]) := fun h =>
  absurd (h (sC.setReg .rcx 0) (sC.setReg .rcx 1) _ _ _ _ trivial trivial trivial (.block rfl) (.block rfl)) (by decide +kernel)

#guard isa.requires (.vpcompressw .xmm5 .rax .xmm0) == ["avx512f", "avx512bw", "avx512vbmi2"]
#guard isa.requires (.popcnt .rdx .rcx) == ["popcnt"]
#guard Instr.asm (.vpcompressw .xmm12 .r11 .xmm9) == ["kmovd k1, r11d", "vpcompressw zmm12 {k1}{z}, zmm9"]
#guard Instr.asm (.popcnt .r11 .r9) == ["popcnt r11, r9"]
#guard Instr.encode (.vpcompressw .xmm5 .rax .xmm0) == some [[0xc5, 0xfb, 0x92, 0xc8], [0x62, 0xf2, 0xfd, 0xc9, 0x63, 0xc5]]
#guard Instr.encode (.vpcompressw .xmm12 .r11 .xmm9) ==
  some [[0xc4, 0xc1, 0x7b, 0x92, 0xcb], [0x62, 0x52, 0xfd, 0xc9, 0x63, 0xcc]]
#guard Instr.encode (.vmovshdupLoad .xmm0 { base := .rsi, disp := 64 }) == some [[0x62, 0xf1, 0x7e, 0x48, 0x16, 0x46, 0x01]]
#guard Instr.encode (.vmovshdupLoad .xmm12 { base := .r10, disp := 1024 }) ==
  some [[0x62, 0x51, 0x7e, 0x48, 0x16, 0x62, 0x10]]
#guard Instr.encode (.popcnt .rax .rcx) == some [[0xf3, 0x48, 0x0f, 0xb8, 0xc1]]
#guard Instr.encode (.popcnt .r11 .r9) == some [[0xf3, 0x4d, 0x0f, 0xb8, 0xd9]]

/-! ## BSF, BSR and TZCNT

Each expected value was measured on an Intel Xeon (family 6, model 106,
stepping 6) in C inline assembly, after `stc`, with the flags the instruction
leaves (`none` for those the model leaves undefined), and the bytes of each
encoding are LLVM's for the printed text, as above. -/

/-- `rdx` and CF, ZF, SF and OF after `op rdx, rcx` with `rcx = x`. -/
def scan (op : BitScan) (x : BitVec 64) : Option (BitVec 64 × List (Option Bool)) :=
  (exec (.bitScan op .rdx .rcx) (sC.setReg .rcx x)).map fun t => (t.gpr .rdx, [t.cf, t.zf, t.sf, t.of])

#guard scan .bsf 1 == some (0, [none, some false, none, none])
#guard scan .bsf 0x8000000000000000 == some (63, [none, some false, none, none])
#guard scan .bsf 0x00f0000000000000 == some (52, [none, some false, none, none])
#guard scan .bsr 1 == some (0, [none, some false, none, none])
#guard scan .bsr 0x8000000000000000 == some (63, [none, some false, none, none])
#guard scan .bsr 0x00f0000000000000 == some (55, [none, some false, none, none])
#guard scan .tzcnt 1 == some (0, [some false, some true, none, none])
#guard scan .tzcnt 0x8000000000000000 == some (63, [some false, some false, none, none])
#guard scan .tzcnt 0x00f0000000000000 == some (52, [some false, some false, none, none])
#guard scan .tzcnt 0 == some (64, [some true, some false, none, none])
-- The model does not say what `bsf` and `bsr` of 0 do.
#guard scan .bsf 0 == none
#guard scan .bsr 0 == none
#guard [BitScan.bsf, .bsr, .tzcnt].all fun op => addrs (.bitScan op .rdx .rcx) (sC.setReg .rcx 7) == [7]

-- None may take secret data.
example (op : BitScan) : ¬ ConstantTime (M := isa) (fun _ => True) (fun _ _ => True)
    (.block [.bitScan op .rdx .rcx]) := fun h => by
  cases op <;> exact absurd (h (sC.setReg .rcx 1) (sC.setReg .rcx 2) _ _ _ _ trivial trivial trivial
    (.block rfl) (.block rfl)) (by decide +kernel)

-- Without BMI1 the bytes of `tzcnt` are a `bsf`.
#guard [BitScan.bsf, .bsr, .tzcnt].map (fun op => isa.requires (.bitScan op .rdx .rcx)) == [[], [], ["bmi1"]]
#guard [BitScan.bsf, .bsr, .tzcnt].map (fun op => Instr.asm (.bitScan op .r11 .rcx)) ==
  [["bsf r11, rcx"], ["bsr r11, rcx"], ["tzcnt r11, rcx"]]
#guard [BitScan.bsf, .bsr, .tzcnt].map (fun op => Instr.encode (.bitScan op .r11 .rcx)) ==
  [some [[0x4c, 0x0f, 0xbc, 0xd9]], some [[0x4c, 0x0f, 0xbd, 0xd9]], some [[0xf3, 0x4c, 0x0f, 0xbc, 0xd9]]]

-- From least to most significant: equal, greater, less, unsigned greater.
def uqCompareState : State :=
  (sC.setVy (.lo .xmm3) ((0xffffffffffffffff#64) ++ (1#64) ++ (3#64) ++ (2#64))).setVy
    (.hi .xmm24) ((0#64) ++ (2#64) ++ (2#64) ++ (2#64))

#guard (exec (.evCmpUq false .rdx (.lo .xmm3) (.hi .xmm24)) uqCompareState).map (·.gpr .rdx) == some 1
#guard (exec (.evCmpUq true .rdx (.lo .xmm3) (.hi .xmm24)) uqCompareState).map (·.gpr .rdx) == some 10
#guard Instr.encode (.evCmpUq true .rdx (.lo .xmm3) (.hi .xmm24)) ==
  some [[0x62, 0x93, 0xe5, 0x28, 0x1e, 0xc8, 0x06], [0xc5, 0xf8, 0x93, 0xd1], [0xc5, 0xf4, 0x47, 0xc9]]

-- Add to lanes 0 and 2 only. Lane 2 wraps and the other lanes retain DST.
def maskAddState : State :=
  ((uqCompareState.setReg .rdx 0x105).setVy
    (.hi .xmm25) ((3#64) ++ (0xffffffffffffffff#64) ++ (2#64) ++ (4#64)))

#guard (exec (.evMaskAddQ .rdx (.lo .xmm3) (.lo .xmm3) (.hi .xmm25)) maskAddState).map
    (·.vy (.lo .xmm3)) == some ((0xffffffffffffffff#64) ++ (0#64) ++ (3#64) ++ (6#64))
#guard Instr.encode (.evMaskAddQ .rdx (.lo .xmm3) (.lo .xmm3) (.hi .xmm25)) ==
  some [[0xc5, 0xf8, 0x92, 0xca], [0x62, 0x91, 0xe5, 0x29, 0xd4, 0xd9], [0xc5, 0xf4, 0x47, 0xc9]]

/-! ## `EVEX.512` forms on `zmm0`–`zmm31` (`E5Op`), and the memory forms beside them

Each expected value was computed on an Intel Xeon with AVX512_IFMA (Granite
Rapids), by the instruction itself in C inline assembly, with `A` in
`zmm16`, `B` in `zmm17`, all ones in `zmm18` and `zmm20`, and the 64 bytes
`B` in memory. -/

/-- `s` with `A` in `zmm16`, `B` in `zmm17`, all ones in `zmm18` and `zmm20`,
and the 64 bytes `B` at address `0x100`. -/
def sE : State :=
  { s with
    ymmH := fun r => if r = .xmm16 then A.extractLsb' 0 256 else if r = .xmm17 then B.extractLsb' 0 256
      else if r = .xmm18 ∨ r = .xmm20 then -1 else 0
    zmmHiH := fun r => if r = .xmm16 then A.extractLsb' 256 256 else if r = .xmm17 then B.extractLsb' 256 256
      else if r = .xmm18 ∨ r = .xmm20 then -1 else 0
    mem := fun addr => if 0x100 ≤ addr.toNat ∧ addr.toNat < 0x140 then
      B.extractLsb' (8 * (addr.toNat - 0x100)) 8 else 0 }

/-- The 512 bits of `zmm` register `r`, of all thirty-two. -/
def z5 (t : State) (r : VReg) : BitVec 512 := t.vz r 3 ++ t.vz r 2 ++ t.vz r 1 ++ t.vz r 0

def h16 : VReg := .hi .xmm16
def h17 : VReg := .hi .xmm17
def h18 : VReg := .hi .xmm18
def h20 : VReg := .hi .xmm20

#guard z5 sE h16 == A && z5 sE h17 == B && z5 sE h18 == -1 && z5 sE (.lo .xmm0) == A && z5 sE (.lo .xmm1) == B
#guard sE.mem.readW 0x100 512 == B

/-- `zmm r` after `op`. -/
def e5 (op : E5Op) (r : VReg) : BitVec 512 := z5 (op.exec sE) r

#guard e5 (.bin .vpaddq h20 h16 h17) h20 == 0x1abcff1defdeebbe3403699933f4ccba797b7d7f818385861368be1268be1357104172a3d5063767a280a0e05295607289abcdee812345677edcba9788888888#512
#guard e5 (.bin .vpxorq h20 h16 h17) h20 == 0x04a2ff020e1d0a3e8bf8144533f3332278787878787878781346b9ec603dca970e3d685bc2f1a4971d7f5f1f4d681f0a76543210812345678123456764606468#512
#guard e5 (.bin .vpandq h20 h16 h17) h20 == 0x0b0d000df0e0f0c05405aaaa0000cccc8081828384858687001102130440246001020524090a4968c280a0e08296a0b489abcdef000000007edcba9812141210#512
#guard e5 (.bin .vporq h20 h16 h17) h20 == 0x0fafff0ffefdfafedffdbeef33f3ffeef8f9fafbfcfdfeff1357bbff647deef70f3f6d7fcbfbedffdfffffffcffebfbeffffffff81234567ffffffff76747678#512
#guard e5 (.bin .vpshufb h20 h16 h17) h20 == 0x0b0b0b0b00000000bebe00000000000000000000000000004400000033ff0000a587e1c30000000000000000000000000000000000101010890000005498dc67#512
#guard e5 (.bin .vpshufb h16 h17 h16) h16 == 0xf000000f0000000000000000cc0000000000000000000000e0ac6824df9b57130123456789abcdef0000000000000000000000005612ff7f00000000ffff3478#512
-- Of `zmm0`–`zmm15` and of both halves of the registers together.
#guard e5 (.bin .vpaddq (.lo .xmm5) (.lo .xmm0) (.lo .xmm1)) (.lo .xmm5) == 0x1abcff1defdeebbe3403699933f4ccba797b7d7f818385861368be1268be1357104172a3d5063767a280a0e05295607289abcdee812345677edcba9788888888#512
#guard e5 (.bin .vpaddq (.lo .xmm5) h16 (.lo .xmm1)) (.lo .xmm5) == 0x1abcff1defdeebbe3403699933f4ccba797b7d7f818385861368be1268be1357104172a3d5063767a280a0e05295607289abcdee812345677edcba9788888888#512
#guard e5 (.bin .vpaddq h20 (.lo .xmm0) h17) h20 == 0x1abcff1defdeebbe3403699933f4ccba797b7d7f818385861368be1268be1357104172a3d5063767a280a0e05295607289abcdee812345677edcba9788888888#512
#guard e5 (.shift .vpsllq h20 h16 0) h20 == A
#guard e5 (.shift .vpsllq h20 h16 1) h20 == 0x175be01bfddbf59cbd5b7dde0181ffdc1133557799bbddfe0022446688aaccee1e3c5a7896b4d2f087a5c3e10f2d4b6813579bde02468acefdb97530eca86420#512
#guard e5 (.shift .vpsllq h20 h16 13) h20 == 0xbe01bfddbf59c000b7dde0181ffdc0003557799bbddfe0002446688aaccee000c5a7896b4d2f00005c3e10f2d4b6800079bde02468ace00097530eca86420000#512
#guard e5 (.shift .vpsllq h20 h16 63) h20 == 0x00000000000000000000000000000000800000000000000080000000000000000000000000000000000000000000000080000000000000000000000000000000#512
#guard e5 (.shift .vpsllq h20 h16 64) h20 == 0
#guard e5 (.shift .vpsrlq h20 h16 1) h20 == 0x05d6f806ff76fd676f56df7780607ff7444cd55de66ef77f00089119a22ab33b078f169e25ad34bc61e970f843cb52da44d5e6f78091a2b37f6e5d4c3b2a1908#512
#guard e5 (.shift .vpsrlq h20 h16 52) h20 == 0x00000000000000ba0000000000000dea0000000000000889000000000000000100000000000000f10000000000000c3d000000000000089a0000000000000fed#512
#guard e5 (.shift .vpsrlq h20 h16 63) h20 == 0x00000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000001#512
#guard e5 (.shift .vpsrlq h20 h16 200) h20 == 0
#guard e5 (.shift .vpsrlq (.lo .xmm5) (.lo .xmm0) 52) (.lo .xmm5) == 0x00000000000000ba0000000000000dea0000000000000889000000000000000100000000000000f10000000000000c3d000000000000089a0000000000000fed#512
#guard e5 (.shift .vpslld h20 h16 7) h20 == 0xd6f8068076fd670056df7780607ff7004cd55d806ef77f80089119802ab33b808f169e00ad34bc00e970f800cb52da00d5e6f78091a2b3806e5d4c002a190800#512
#guard e5 (.shift .vpsrld h20 h16 24) h20 == 0x0000000b000000fe000000de0000000000000088000000cc00000000000000440000000f0000004b000000c3000000870000008900000001000000fe00000076#512
#guard e5 (.shift .vpsrld h20 h16 32) h20 == 0
#guard e5 (.shift .vpsrad h20 h16 5) h20 == 0x005d6f80fff76fd6fef56df7000607fffc44cd55fe66ef77000089110222ab330078f169025ad34bfe1e970ffc3cb52dfc4d5e6f00091a2bfff6e5d403b2a190#512
#guard e5 (.shift .vpsrad h20 h16 31) h20 == 0x00000000ffffffffffffffff00000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffff00000000ffffffff00000000#512
#guard e5 (.shift .vpsrad h20 h16 200) h20 == 0x00000000ffffffffffffffff00000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffff00000000ffffffff00000000#512
#guard e5 (.vpermq h20 h16 0x1b) h20 == 0x00112233445566778899aabbccddeeffdeadbeef00c0ffee0badf00dfeedfacefedcba987654321089abcdef01234567c3d2e1f08796a5b40f1e2d3c4b5a6978#512
#guard e5 (.vpermq h20 h16 0xf9) h20 == 0x0badf00dfeedface0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff0f1e2d3c4b5a69780f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567#512
#guard e5 (.vpermq h20 h16 0x00) h20 == 0x0011223344556677001122334455667700112233445566770011223344556677fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210#512
#guard e5 (.vpermq h16 h16 0x93) h16 == 0xdeadbeef00c0ffee8899aabbccddeeff00112233445566770badf00dfeedfacec3d2e1f08796a5b489abcdef01234567fedcba98765432100f1e2d3c4b5a6978#512
#guard e5 (.vpermq (.lo .xmm5) (.lo .xmm0) 0xf9) (.lo .xmm5) == 0x0badf00dfeedface0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff0f1e2d3c4b5a69780f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567#512
#guard e5 (.vpmadd52 false h18 h16 h17) h18 == 0x00020a6c5b5c411f00023489cc2799a700036466696d72780007728887e99c1f000502bf6b058f070004244c86cbc397000e5d4c7fffffff000c71c70b88d77f#512
#guard e5 (.vpmadd52 true h18 h16 h17) h18 == 0x000d1e2c0f0dedde0004de49944cd4f900011a02dba45d0400008a018dca3e700002e5fa1f559cf3000279f9a9ffce0a000bcdeea2b3cd5c000cba97b9263968#512
#guard e5 (.vpmadd52 false h16 h16 h16) h16 == 0x0bb4c3e51e10f892debd76d3e59d0132889ff492b8431100001b0c89b05e71c80f21e736ef2e11b8c3e036daf9c82c4489b9a5a7dc1df4d8fee927701a9e7310#512
#guard e5 (.vpmadd52 true h17 h17 h17) h17 == 0x0f1d3b5c02a85a655557ac70fb06ba3cf0e207f485da0f43135b3a30e3cdb7720123f09b6ceda61ddeb98e1c01fb968f000ffffe80000400800ffffd369d1136#512
#guard e5 (.vpmadd52 false (.lo .xmm5) (.lo .xmm0) h17) (.lo .xmm5) == 0x00020a6c5b5c411f00023489cc2799a700036466696d72780007728887e99c1f000502bf6b058f070004244c86cbc397000e5d4c7fffffff000c71c70b88d77f#512
#guard e5 (.vinserti64x4 h20 h16 h17 0) h20 == 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff00112233445566770123456789abcdefdeadbeefcafebabeffffffff800000007fffffff12345678#512
#guard e5 (.vinserti64x4 h20 h16 h17 1) h20 == 0x0123456789abcdefdeadbeefcafebabeffffffff800000007fffffff123456780f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
-- Only bit 0 of the immediate selects.
#guard e5 (.vinserti64x4 h20 h16 h17 2) h20 == 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff00112233445566770123456789abcdefdeadbeefcafebabeffffffff800000007fffffff12345678#512
#guard e5 (.vinserti64x4 h20 h16 h17 255) h20 == 0x0123456789abcdefdeadbeefcafebabeffffffff800000007fffffff123456780f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
#guard e5 (.vinserti64x4 h16 h16 h16 1) h16 == 0x0f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba98765432100f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
#guard e5 (.vinserti64x4 (.lo .xmm5) (.lo .xmm0) (.lo .xmm1) 1) (.lo .xmm5) == 0x0123456789abcdefdeadbeefcafebabeffffffff800000007fffffff123456780f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
#guard e5 (.vpternlogq h20 h16 h17 0x96) h20 == 0xfb5d00fdf1e2f5c17407ebbacc0cccdd8787878787878787ecb946139fc23568f1c297a43d0e5b68e280a0e0b297e0f589abcdef7edcba987edcba989b9f9b97#512
#guard e5 (.vpternlogq h16 h17 h18 0xD2) h16 == 0xfb5d00fdf1e2f5c17407ebbacc0cccdd8787878787878787ecb946139fc23568f1c297a43d0e5b68e280a0e0b297e0f589abcdef7edcba987edcba989b9f9b97#512
#guard e5 (.vpternlogq h17 h16 h17 0x1B) h17 == 0xf05000f00102050120024110cc0c00110706050403020100eca844009b821108f0c09280340412002000000030014041000000007edcba9800000000898b8987#512
#guard e5 (.vpternlogq (.lo .xmm5) (.lo .xmm0) h17 0xCA) (.lo .xmm5) == 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff00112233445566770f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
#guard e5 (.vprorq h20 h16 1) h20 == 0x05d6f806ff76fd676f56df7780607ff7c44cd55de66ef77f80089119a22ab33b078f169e25ad34bc61e970f843cb52dac4d5e6f78091a2b37f6e5d4c3b2a1908#512
#guard e5 (.vprorq h17 h17 63) h17 == 0x1e1e1e1fe1e1e1e0aaab555466679998e1c3a587694b2d0f26af37be48d159c002468acf13579bdebd5b7ddf95fd757dffffffff00000001fffffffe2468acf0#512
#guard e5 (.vprorq (.lo .xmm5) h16 0) (.lo .xmm5) == 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff00112233445566770f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
-- The count is taken modulo 64.
#guard e5 (.vprorq h20 (.lo .xmm1) 77) h20 == 0x87807878787f87876662aaad5551999eb43f870e961da52c67009abcdef923456f78091a2b3c4d5ed5f6f56df77e57f50007fffffffc0000b3c3fffffff891a2#512
#guard e5 (.vpsraq h20 h16 0) h20 == A
#guard e5 (.vpsraq h20 h16 1) h20 == 0x05d6f806ff76fd67ef56df7780607ff7c44cd55de66ef77f00089119a22ab33b078f169e25ad34bce1e970f843cb52dac4d5e6f78091a2b3ff6e5d4c3b2a1908#512
#guard e5 (.vpsraq h20 h16 52) h20 == 0x00000000000000bafffffffffffffdeafffffffffffff889000000000000000100000000000000f1fffffffffffffc3dfffffffffffff89affffffffffffffed#512
#guard e5 (.vpsraq h20 h16 63) h20 == 0x0000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff#512
#guard e5 (.vpsraq h17 h17 13) h17 == 0x00007878787f87870002aaad5551999effff870e961da52c00009abcdef923450000091a2b3c4d5efffef56df77e57f5fffffffffffc00000003fffffff891a2#512
#guard e5 (.vpsraq (.lo .xmm5) (.lo .xmm0) 52) (.lo .xmm5) == 0x00000000000000bafffffffffffffdeafffffffffffff889000000000000000100000000000000f1fffffffffffffc3dfffffffffffff89affffffffffffffed#512
-- A count above 63 fills each quadword with its sign.
#guard e5 (.vpsraq h20 h16 64) h20 == 0x0000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff#512
#guard e5 (.vpsraq h20 h16 200) h20 == 0x0000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff#512
#guard e5 (.vmovdqa64 h20 h17) h20 == B
#guard e5 (.vmovdqa64 (.lo .xmm5) h17) (.lo .xmm5) == B
-- Nothing but the destination changes.
#guard (fun t : State => (z5 t h16, z5 t h17, z5 t h18, z5 t (.lo .xmm0), z5 t (.lo .xmm5), t.gpr .rdi,
    t.mem.readW 0x100 512, t.cf, t.mxcsr)) ((E5Op.vpmadd52 true h20 h16 h17).exec sE) ==
  (A, B, -1, A, -1, 0x100, B, none, 0x1F80)

/-- `zmm20` after the instruction `i`. -/
def m5 (i : Instr) : Option (BitVec 512) := (exec i sE).map fun t => z5 t h20

#guard m5 (.e5op (.bin .vpaddq h20 h16 h17)) == some 0x1abcff1defdeebbe3403699933f4ccba797b7d7f818385861368be1268be1357104172a3d5063767a280a0e05295607289abcdee812345677edcba9788888888#512
-- `vpbroadcastq ymm20, [rdi + 8]`: bits 511:256 are zeroed.
#guard m5 (.evBroadcastLoad h20 { base := .rdi, disp := 8 }) == some 0x0000000000000000000000000000000000000000000000000000000000000000ffffffff80000000ffffffff80000000ffffffff80000000ffffffff80000000#512
#guard (exec (.evBroadcastLoad (.lo .xmm5) { base := .rdi, disp := 8 }) sE).map (fun t => z5 t (.lo .xmm5)) ==
  some 0x0000000000000000000000000000000000000000000000000000000000000000ffffffff80000000ffffffff80000000ffffffff80000000ffffffff80000000#512
#guard m5 (.e5InsertLoad h20 h16 { base := .rdi } 0) == some 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff00112233445566770123456789abcdefdeadbeefcafebabeffffffff800000007fffffff12345678#512
#guard m5 (.e5InsertLoad h20 h16 { base := .rdi } 1) == some 0x0123456789abcdefdeadbeefcafebabeffffffff800000007fffffff123456780f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
#guard m5 (.e5InsertLoad h20 h16 { base := .rdi } 254) == some 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff00112233445566770123456789abcdefdeadbeefcafebabeffffffff800000007fffffff12345678#512
-- The loads must be readable: 8 bytes and 32 bytes.
#guard (m5 (.evBroadcastLoad h20 { base := .rdi, disp := -8 })).isNone
#guard (m5 (.evBroadcastLoad h20 { base := .rdi, disp := 56 })).isSome
#guard (m5 (.evBroadcastLoad h20 { base := .rdi, disp := 57 })).isNone
#guard (m5 (.e5InsertLoad h20 h16 { base := .rdi, disp := 32 } 1)).isSome
#guard (m5 (.e5InsertLoad h20 h16 { base := .rdi, disp := 33 } 1)).isNone
-- `vmovdqu64 zmm20, [rdi]`: the 64 bytes, which must be readable.
#guard m5 (.e5Load h20 { base := .rdi }) == some B
#guard (exec (.e5Load (.lo .xmm5) { base := .rdi }) sE).map (fun t => z5 t (.lo .xmm5)) == some B
#guard (m5 (.e5Load h20 { base := .rdi, disp := 1 })).isNone
-- `vbroadcasti64x4 zmm20, [rdi]`: 32 bytes are read.
#guard m5 (.e5Broadcast h20 { base := .rdi }) == some 0x0123456789abcdefdeadbeefcafebabeffffffff800000007fffffff123456780123456789abcdefdeadbeefcafebabeffffffff800000007fffffff12345678#512
#guard (m5 (.e5Broadcast h20 { base := .rdi, disp := 32 })).isSome
#guard (m5 (.e5Broadcast h20 { base := .rdi, disp := 33 })).isNone

/-- The 32 bytes at `0x200` after `vextracti64x4 [rdi + 0x100], zmm r, imm8`. -/
def x5 (r : VReg) (imm : BitVec 8) : Option (BitVec 256) :=
  (exec (.e5ExtractStore { base := .rdi, disp := 0x100 } r imm) sE).map fun t => t.mem.readW 0x200 256

#guard x5 h17 0 == some 0x0123456789abcdefdeadbeefcafebabeffffffff800000007fffffff12345678#256
#guard x5 h17 1 == some 0x0f0f0f0ff0f0f0f05555aaaa3333ccccf0e1d2c3b4a5968713579bdf2468ace0#256
#guard x5 h16 3 == some 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff0011223344556677#256
#guard x5 (.lo .xmm0) 1 == some 0x0badf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff0011223344556677#256
-- Only the 32 bytes are written, which must be writable, and no register changes.
#guard (exec (.e5ExtractStore { base := .rdi, disp := 0x100 } h17 1) sE).map
  (fun t => (t.mem.readW 0x220 256, z5 t h17, z5 t h16, t.mem.readW 0x100 512)) == some (0, B, A, B)
#guard (x5 h17 0).isSome && (exec (.e5ExtractStore { base := .rdi } h17 0) sE).isNone
#guard (exec (.e5ExtractStore { base := .rdi, disp := 0x120 } h17 0) sE).isSome
#guard (exec (.e5ExtractStore { base := .rdi, disp := 0x121 } h17 0) sE).isNone
-- `vmovdqu64 [rdi + 0x100], zmm17`: the 64 bytes, which must be writable, and no register changes.
#guard (exec (.e5Store { base := .rdi, disp := 0x100 } h17) sE).map
  (fun t => (t.mem.readW 0x200 512, z5 t h17, z5 t h16, t.mem.readW 0x100 512)) == some (B, B, A, B)
#guard (exec (.e5Store { base := .rdi, disp := 0x100 } (.lo .xmm0)) sE).map (·.mem.readW 0x200 512) == some A
#guard (exec (.e5Store { base := .rdi, disp := 0x101 } h17) sE).isNone && (exec (.e5Store { base := .rdi } h17) sE).isNone

/-! ### Printing, encoding and CPU features -/

#guard Instr.asm (.e5op (.bin .vpaddq h20 h16 h17)) == ["vpaddq zmm20, zmm16, zmm17"]
#guard Instr.asm (.e5op (.bin .vpxorq (.lo .xmm0) (.lo .xmm0) (.lo .xmm0))) == ["vpxorq zmm0, zmm0, zmm0"]
#guard Instr.asm (.e5op (.bin .vpandq (.lo .xmm9) (.hi .xmm25) (.lo .xmm14))) == ["vpandq zmm9, zmm25, zmm14"]
#guard Instr.asm (.e5op (.bin .vporq (.hi .xmm30) (.lo .xmm1) (.lo .xmm8))) == ["vporq zmm30, zmm1, zmm8"]
#guard Instr.asm (.e5op (.bin .vpshufb (.lo .xmm9) (.hi .xmm25) (.lo .xmm14))) == ["vpshufb zmm9, zmm25, zmm14"]
#guard Instr.asm (.e5op (.shift .vpsllq h20 h16 13)) == ["vpsllq zmm20, zmm16, 13"]
#guard Instr.asm (.e5op (.shift .vpsrlq (.lo .xmm5) (.hi .xmm31) 52)) == ["vpsrlq zmm5, zmm31, 52"]
#guard Instr.asm (.e5op (.shift .vpsrad (.hi .xmm17) (.hi .xmm25) 3)) == ["vpsrad zmm17, zmm25, 3"]
#guard Instr.asm (.e5op (.vpermq h20 h16 249)) == ["vpermq zmm20, zmm16, 249"]
#guard Instr.asm (.e5op (.vpmadd52 false h18 h16 h17)) == ["vpmadd52luq zmm18, zmm16, zmm17"]
#guard Instr.asm (.e5op (.vpmadd52 true (.hi .xmm31) (.lo .xmm5) (.lo .xmm9))) == ["vpmadd52huq zmm31, zmm5, zmm9"]
#guard Instr.asm (.e5op (.vinserti64x4 h20 h16 h17 1)) == ["vinserti64x4 zmm20, zmm16, ymm17, 1"]
#guard Instr.asm (.e5op (.vpternlogq h20 h16 h17 150)) == ["vpternlogq zmm20, zmm16, zmm17, 150"]
#guard Instr.asm (.e5op (.vprorq h20 h16 63)) == ["vprorq zmm20, zmm16, 63"]
#guard Instr.asm (.e5op (.vpsraq h20 h16 63)) == ["vpsraq zmm20, zmm16, 63"]
#guard Instr.asm (.e5op (.vmovdqa64 (.lo .xmm3) h16)) == ["vmovdqa64 zmm3, zmm16"]
#guard Instr.asm (.e5Load h20 { base := .r10, disp := 64 }) == ["vmovdqu64 zmm20, ZMMWORD PTR [r10+64]"]
#guard Instr.asm (.e5Store { base := .r11, disp := 8 } (.lo .xmm0)) == ["vmovdqu64 ZMMWORD PTR [r11+8], zmm0"]
#guard Instr.asm (.e5Broadcast h20 { base := .r10, disp := 64 }) == ["vbroadcasti64x4 zmm20, YMMWORD PTR [r10+64]"]
#guard Instr.asm (.evBroadcastLoad h20 { base := .rdi }) == ["vpbroadcastq ymm20, QWORD PTR [rdi]"]
#guard Instr.asm (.e5InsertLoad h17 h17 { base := .r8, disp := 3744 } 1) ==
  ["vinserti64x4 zmm17, zmm17, YMMWORD PTR [r8+3744], 1"]
#guard Instr.asm (.e5ExtractStore { base := .r11, disp := 3712 } (.lo .xmm0) 1) ==
  ["vextracti64x4 YMMWORD PTR [r11+3712], zmm0, 1"]

-- The bytes GNU as 2.42 assembles the printed text to (the memory form of
-- `vpbroadcastq` with `{evex}`, as the model's is the EVEX form of every
-- register).
#guard Instr.encode (.e5op (.bin .vpaddq h20 h16 h17)) == some [[0x62, 0xa1, 0xfd, 0x40, 0xd4, 0xe1]]
#guard Instr.encode (.e5op (.bin .vpshufb h20 h16 h17)) == some [[0x62, 0xa2, 0x7d, 0x40, 0x00, 0xe1]]
#guard Instr.encode (.e5op (.bin .vpshufb (.lo .xmm9) (.hi .xmm25) (.lo .xmm14))) == some [[0x62, 0x52, 0x35, 0x40, 0x00, 0xce]]
#guard Instr.encode (.e5op (.bin .vpsubq h20 h16 h17)) == some [[0x62, 0xa1, 0xfd, 0x40, 0xfb, 0xe1]]
#guard Instr.encode (.e5op (.bin .vpsubq (.lo .xmm1) (.lo .xmm2) (.lo .xmm3))) ==
  some [[0x62, 0xf1, 0xed, 0x48, 0xfb, 0xcb]]
#guard Instr.asm (.e5op (.bin .vpsubq h20 h16 h17)) == ["vpsubq zmm20, zmm16, zmm17"]
#guard Instr.encode (.e5op (.bin .vpaddq (.lo .xmm1) (.lo .xmm2) (.lo .xmm3))) ==
  some [[0x62, 0xf1, 0xed, 0x48, 0xd4, 0xcb]]
#guard Instr.encode (.e5op (.bin .vpxorq (.lo .xmm0) (.lo .xmm0) (.lo .xmm0))) ==
  some [[0x62, 0xf1, 0xfd, 0x48, 0xef, 0xc0]]
#guard Instr.encode (.e5op (.bin .vpxorq (.hi .xmm31) (.hi .xmm31) (.hi .xmm31))) ==
  some [[0x62, 0x01, 0x85, 0x40, 0xef, 0xff]]
#guard Instr.encode (.e5op (.bin .vpandq (.lo .xmm9) (.hi .xmm25) (.lo .xmm14))) ==
  some [[0x62, 0x51, 0xb5, 0x40, 0xdb, 0xce]]
#guard Instr.encode (.e5op (.bin .vporq (.hi .xmm30) (.lo .xmm1) (.lo .xmm8))) ==
  some [[0x62, 0x41, 0xf5, 0x48, 0xeb, 0xf0]]
#guard Instr.encode (.e5op (.shift .vpsllq h20 h16 13)) == some [[0x62, 0xb1, 0xdd, 0x40, 0x73, 0xf0, 0x0d]]
#guard Instr.encode (.e5op (.shift .vpsrlq (.lo .xmm5) (.hi .xmm31) 52)) ==
  some [[0x62, 0x91, 0xd5, 0x48, 0x73, 0xd7, 0x34]]
#guard Instr.encode (.e5op (.shift .vpsrlq h16 (.lo .xmm0) 52)) == some [[0x62, 0xf1, 0xfd, 0x40, 0x73, 0xd0, 0x34]]
#guard Instr.encode (.e5op (.shift .vpsrad (.hi .xmm17) (.hi .xmm25) 3)) ==
  some [[0x62, 0x91, 0x75, 0x40, 0x72, 0xe1, 0x03]]
#guard Instr.encode (.e5op (.shift .vpslld (.lo .xmm5) (.lo .xmm0) 7)) == some [[0x62, 0xf1, 0x55, 0x48, 0x72, 0xf0, 0x07]]
#guard Instr.encode (.e5op (.vpermq h20 h16 249)) == some [[0x62, 0xa3, 0xfd, 0x48, 0x00, 0xe0, 0xf9]]
#guard Instr.encode (.e5op (.vpermq (.lo .xmm3) (.lo .xmm12) 27)) ==
  some [[0x62, 0xd3, 0xfd, 0x48, 0x00, 0xdc, 0x1b]]
#guard Instr.encode (.e5op (.vpmadd52 false h18 h16 h17)) == some [[0x62, 0xa2, 0xfd, 0x40, 0xb4, 0xd1]]
#guard Instr.encode (.e5op (.vpmadd52 true h18 h16 h17)) == some [[0x62, 0xa2, 0xfd, 0x40, 0xb5, 0xd1]]
#guard Instr.encode (.e5op (.vpmadd52 false (.lo .xmm0) (.lo .xmm14) (.hi .xmm23))) ==
  some [[0x62, 0xb2, 0x8d, 0x48, 0xb4, 0xc7]]
#guard Instr.encode (.e5op (.vpmadd52 true (.hi .xmm31) (.lo .xmm5) (.lo .xmm9))) ==
  some [[0x62, 0x42, 0xd5, 0x48, 0xb5, 0xf9]]
#guard Instr.encode (.e5op (.vinserti64x4 h20 h16 h17 1)) == some [[0x62, 0xa3, 0xfd, 0x40, 0x3a, 0xe1, 0x01]]
#guard Instr.encode (.e5op (.vinserti64x4 (.lo .xmm12) (.lo .xmm12) (.hi .xmm31) 1)) ==
  some [[0x62, 0x13, 0x9d, 0x48, 0x3a, 0xe7, 0x01]]
#guard Instr.encode (.e5op (.vinserti64x4 (.lo .xmm3) h20 (.lo .xmm1) 0)) ==
  some [[0x62, 0xf3, 0xdd, 0x40, 0x3a, 0xd9, 0x00]]
#guard Instr.encode (.e5op (.vpternlogq (.lo .xmm3) (.lo .xmm12) (.lo .xmm9) 210)) ==
  some [[0x62, 0xd3, 0x9d, 0x48, 0x25, 0xd9, 0xd2]]
#guard Instr.encode (.e5op (.vpternlogq (.hi .xmm31) (.lo .xmm5) (.hi .xmm25) 210)) ==
  some [[0x62, 0x03, 0xd5, 0x48, 0x25, 0xf9, 0xd2]]
#guard Instr.encode (.e5op (.vprorq h20 h16 63)) ==
  some [[0x62, 0xb1, 0xdd, 0x40, 0x72, 0xc0, 0x3f]]
#guard Instr.encode (.e5op (.vprorq (.lo .xmm3) (.lo .xmm12) 1)) ==
  some [[0x62, 0xd1, 0xe5, 0x48, 0x72, 0xc4, 0x01]]
#guard Instr.encode (.e5op (.vprorq (.hi .xmm31) (.lo .xmm9) 44)) ==
  some [[0x62, 0xd1, 0x85, 0x40, 0x72, 0xc1, 0x2c]]
#guard Instr.encode (.e5op (.vpternlogq h20 h16 h17 150)) ==
  some [[0x62, 0xa3, 0xfd, 0x40, 0x25, 0xe1, 0x96]]
#guard Instr.encode (.e5op (.vpsraq h20 h16 63)) ==
  some [[0x62, 0xb1, 0xdd, 0x40, 0x72, 0xe0, 0x3f]]
#guard Instr.encode (.e5op (.vpsraq (.lo .xmm3) (.lo .xmm12) 52)) ==
  some [[0x62, 0xd1, 0xe5, 0x48, 0x72, 0xe4, 0x34]]
#guard Instr.encode (.e5op (.vpsraq (.hi .xmm31) (.lo .xmm9) 1)) ==
  some [[0x62, 0xd1, 0x85, 0x40, 0x72, 0xe1, 0x01]]
#guard Instr.encode (.e5op (.vmovdqa64 h20 h16)) ==
  some [[0x62, 0xa1, 0xfd, 0x48, 0x6f, 0xe0]]
#guard Instr.encode (.e5op (.vmovdqa64 (.lo .xmm3) (.lo .xmm12))) ==
  some [[0x62, 0xd1, 0xfd, 0x48, 0x6f, 0xdc]]
#guard Instr.encode (.e5op (.vmovdqa64 (.hi .xmm31) (.lo .xmm9))) ==
  some [[0x62, 0x41, 0xfd, 0x48, 0x6f, 0xf9]]
-- A displacement that is a multiple of the operand's size and fits a byte
-- once divided by it is one byte (`disp8*N`: `N = 8` for the quadword, 32
-- for the 32 bytes, 64 for the 64 bytes).
#guard Instr.encode (.evBroadcastLoad h20 { base := .rdi }) == some [[0x62, 0xe2, 0xfd, 0x28, 0x59, 0x27]]
#guard Instr.encode (.evBroadcastLoad (.hi .xmm31) { base := .r9, disp := 8 }) ==
  some [[0x62, 0x42, 0xfd, 0x28, 0x59, 0x79, 0x01]]
#guard Instr.encode (.evBroadcastLoad (.lo .xmm12) { base := .r9, disp := 3712 }) ==
  some [[0x62, 0x52, 0xfd, 0x28, 0x59, 0xa1, 0x80, 0x0e, 0x00, 0x00]]
#guard Instr.encode (.evBroadcastLoad (.lo .xmm3) { base := .rax, index := some .rcx, scale := 8, disp := 16 }) ==
  some [[0x62, 0xf2, 0xfd, 0x28, 0x59, 0x5c, 0xc8, 0x02]]
#guard Instr.encode (.evBroadcastLoad (.lo .xmm3) { base := .rdi, disp := 2040 }) ==
  some [[0x62, 0xf2, 0xfd, 0x28, 0x59, 0x9f, 0xf8, 0x07, 0x00, 0x00]]
#guard Instr.encode (.e5InsertLoad h20 h16 { base := .rdi } 1) == some [[0x62, 0xe3, 0xfd, 0x40, 0x3a, 0x27, 0x01]]
#guard Instr.encode (.e5InsertLoad h17 h17 { base := .r8, disp := 3744 } 1) ==
  some [[0x62, 0xc3, 0xf5, 0x40, 0x3a, 0x48, 0x75, 0x01]]
#guard Instr.encode (.e5InsertLoad (.lo .xmm2) (.lo .xmm2) { base := .r10, disp := 32 } 1) ==
  some [[0x62, 0xd3, 0xed, 0x48, 0x3a, 0x52, 0x01, 0x01]]
#guard Instr.encode (.e5InsertLoad (.lo .xmm2) (.lo .xmm9) { base := .r10, disp := 16 } 0) ==
  some [[0x62, 0xd3, 0xb5, 0x48, 0x3a, 0x92, 0x10, 0x00, 0x00, 0x00, 0x00]]
#guard Instr.encode (.e5ExtractStore { base := .rsi } h17 1) == some [[0x62, 0xe3, 0xfd, 0x48, 0x3b, 0x0e, 0x01]]
#guard Instr.encode (.e5ExtractStore { base := .r11, disp := 3712 } (.lo .xmm0) 1) ==
  some [[0x62, 0xd3, 0xfd, 0x48, 0x3b, 0x43, 0x74, 0x01]]
#guard Instr.encode (.e5ExtractStore { base := .r11, disp := 64 } (.hi .xmm29) 1) ==
  some [[0x62, 0x43, 0xfd, 0x48, 0x3b, 0x6b, 0x02, 0x01]]
#guard Instr.encode (.e5ExtractStore { base := .r11, disp := 8 } (.lo .xmm5) 0) ==
  some [[0x62, 0xd3, 0xfd, 0x48, 0x3b, 0xab, 0x08, 0x00, 0x00, 0x00, 0x00]]
#guard Instr.encode (.e5Load h20 { base := .rdi }) ==
  some [[0x62, 0xe1, 0xfe, 0x48, 0x6f, 0x27]]
#guard Instr.encode (.e5Load (.lo .xmm2) { base := .r10, disp := 64 }) ==
  some [[0x62, 0xd1, 0xfe, 0x48, 0x6f, 0x52, 0x01]]
#guard Instr.encode (.e5Load (.hi .xmm31) { base := .r11, index := some .rcx, scale := 8, disp := 3712 }) ==
  some [[0x62, 0x41, 0xfe, 0x48, 0x6f, 0x7c, 0xcb, 0x3a]]
#guard Instr.encode (.e5Load (.lo .xmm9) { base := .rsp, disp := 8 }) ==
  some [[0x62, 0x71, 0xfe, 0x48, 0x6f, 0x8c, 0x24, 0x08, 0x00, 0x00, 0x00]]
#guard Instr.encode (.e5Store { base := .rsi } h17) ==
  some [[0x62, 0xe1, 0xfe, 0x48, 0x7f, 0x0e]]
#guard Instr.encode (.e5Store { base := .r11, disp := 8192 } (.lo .xmm0)) ==
  some [[0x62, 0xd1, 0xfe, 0x48, 0x7f, 0x83, 0x00, 0x20, 0x00, 0x00]]
#guard Instr.encode (.e5Store { base := .r11, disp := 8 } (.hi .xmm29)) ==
  some [[0x62, 0x41, 0xfe, 0x48, 0x7f, 0xab, 0x08, 0x00, 0x00, 0x00]]
#guard Instr.encode (.e5Broadcast h20 { base := .rdi }) ==
  some [[0x62, 0xe2, 0xfd, 0x48, 0x5b, 0x27]]
#guard Instr.encode (.e5Broadcast (.lo .xmm2) { base := .r10, disp := 64 }) ==
  some [[0x62, 0xd2, 0xfd, 0x48, 0x5b, 0x52, 0x02]]
#guard Instr.encode (.e5Broadcast (.hi .xmm31) { base := .r10, disp := 136 }) ==
  some [[0x62, 0x42, 0xfd, 0x48, 0x5b, 0xba, 0x88, 0x00, 0x00, 0x00]]

#guard isa.requires (.e5op (.bin .vpaddq h20 h16 h17)) == ["avx512f"]
#guard isa.requires (.e5op (.bin .vpshufb h20 h16 h17)) == ["avx512bw", "avx512f"]
#guard isa.requires (.e5op (.shift .vpsrlq h20 h16 52)) == ["avx512f"]
#guard isa.requires (.e5op (.vpermq h20 h16 0)) == ["avx512f"]
#guard isa.requires (.e5op (.vinserti64x4 h20 h16 h17 1)) == ["avx512f"]
#guard isa.requires (.e5op (.vpternlogq h20 h16 h17 150)) == ["avx512f"]
#guard isa.requires (.e5op (.vprorq h20 h16 1)) == ["avx512f"]
#guard isa.requires (.e5op (.vpmadd52 false h18 h16 h17)) == ["avx512ifma", "avx512f"]
#guard isa.requires (.e5op (.vpmadd52 true h18 h16 h17)) == ["avx512ifma", "avx512f"]
#guard isa.requires (.evBroadcastLoad h20 { base := .rdi }) == ["avx512f", "avx512vl"]
#guard isa.requires (.e5InsertLoad h20 h16 { base := .rdi } 1) == ["avx512f"]
#guard isa.requires (.e5ExtractStore { base := .rdi } h17 1) == ["avx512f"]
#guard isa.requires (.e5op (.vpsraq h20 h16 1)) == ["avx512f"]
#guard isa.requires (.e5op (.vmovdqa64 h20 h16)) == ["avx512f"]
#guard isa.requires (.e5Load h20 { base := .rdi }) == ["avx512f"]
#guard isa.requires (.e5Store { base := .rdi } h17) == ["avx512f"]
#guard isa.requires (.e5Broadcast h20 { base := .rdi }) == ["avx512f"]
-- Each memory form's address is observed.
#guard addrs (.evBroadcastLoad h20 { base := .rdi, disp := 8 }) sE == [0x108]
#guard addrs (.e5InsertLoad h20 h16 { base := .rdi, disp := 32 } 1) sE == [0x120]
#guard addrs (.e5ExtractStore { base := .rdi, disp := 0x100 } h17 1) sE == [0x200]
#guard addrs (.e5Load h20 { base := .rdi, disp := 32 }) sE == [0x120]
#guard addrs (.e5Store { base := .rdi, disp := 0x100 } h17) sE == [0x200]
#guard addrs (.e5Broadcast h20 { base := .rdi, disp := 32 }) sE == [0x120]
#guard addrs (.e5op (.vpmadd52 true h18 h16 h17)) sE == []

/-! ## VPERMT2D, VPMULDQ, VPSUBD and VPMINUD

Each expected value was computed by the instruction, in C inline assembly, on an
Intel Xeon with AVX512F (Granite Rapids), on `A`, `B`
and `I`, whose doublewords are indices of both tables, in range and out of it.
The bytes of each encoding are GNU as's (Binutils 2.42) for the printed text. -/

def I : BitVec 512 := 0x123456780000000300000018000000080000003e00000011000000010000001e0000000780000011ffffffff000000200000000f000000100000001f00000000#512

/-- `s` with `I` in `zmm2`. -/
def sI : State :=
  { s with
    xmm := fun r => if r = .xmm2 then I.extractLsb' 0 128 else s.xmm r
    ymmHi := fun r => if r = .xmm2 then I.extractLsb' 128 128 else s.ymmHi r
    zmmHi := fun r => if r = .xmm2 then I.extractLsb' 256 256 else s.zmmHi r }

/-- `zmm d` after `vpermt2d zmm d, zmm a, zmm b`, from `sI`. -/
def t2d (d a b : XReg) : BitVec 512 := ((ZOp.vpermt2d d a b).exec sI).zmm d

#guard bin .vpmuldq == 0x00101e6c5b5c412000269a09cc2799a80f0d0a06696d727909b7f33f87e99c20dd2b8afb6b058f0818ee68ae86cbc398ff6e5d4c80000000086a1c970b88d780#512
#guard bin .vpsubd == 0xfc9ee0fe0dfd09de89581445cd8d332297b7d7f818385878ecb986541fecb9970dfae7d5c1ae9b89e5252301bc97eaf689abcdf0812345677edcba99641fdb98#512
#guard bin .vpminud == 0x0badf00df0f0f0f05555aaaa00c0ffee8899aabbb4a59687001122332468ace0012345674b5a6978c3d2e1f08796a5b489abcdef012345677fffffff12345678#512
-- The first table is the destination, the second the last operand.
#guard t2d .xmm0 .xmm2 .xmm1 == 0x2468ace089abcdef2468ace044556677f0f0f0f07ffffffffedcba98f0f0f0f00f1e2d3c7fffffff0f0f0f0f765432100badf00d123456780f0f0f0f76543210#512
#guard t2d .xmm1 .xmm2 .xmm0 == 0x44556677ffffffff445566772468ace0feedfacefedcba987ffffffffeedface01234567fedcba980badf00d123456780f0f0f0f765432100badf00d12345678#512
#guard t2d .xmm0 .xmm1 .xmm2 == 0x0badf00d00000000ccddeeff00c0ffee89abcdef0f1e2d3c12345678765432100f1e2d3c0badf00d0badf00d000000031234567876543210123456780000001e#512
#guard t2d .xmm5 .xmm2 .xmm0 == 0x44556677ffffffff44556677fffffffffeedfacefedcba98fffffffffeedfacefffffffffedcba980badf00dffffffffffffffff765432100badf00dffffffff#512
-- In place: the destination is also the indices, or the second table.
#guard t2d .xmm0 .xmm0 .xmm1 == 0xdeadbeeffeedface0badf00dfeedfacef0e1d2c30f0f0f0fffffffff012345673333cccc2468ace012345678cafebabe0badf00d0f1e2d3c2468ace012345678#512
#guard t2d .xmm0 .xmm1 .xmm0 == 0x0badf00d76543210ccddeeff00c0ffee89abcdef0f1e2d3c0badf00d765432100f1e2d3c0badf00d0badf00dfeedface0badf00d765432100badf00d44556677#512
-- Only the destination changes.
#guard ((ZOp.vpermt2d .xmm5 .xmm2 .xmm0).exec sI).zmm .xmm2 == I && ((ZOp.vpermt2d .xmm5 .xmm2 .xmm0).exec sI).zmm .xmm0 == A

-- Printing and encoding.
#guard Instr.asm (.zop (.vpermt2d .xmm3 .xmm12 .xmm9)) == ["vpermt2d zmm3, zmm12, zmm9"]
#guard Instr.asm (.zop (.zbin .vpmuldq .xmm3 .xmm12 .xmm9)) == ["vpmuldq zmm3, zmm12, zmm9"]
#guard Instr.asm (.zop (.zbin .vpsubd .xmm3 .xmm12 .xmm9)) == ["vpsubd zmm3, zmm12, zmm9"]
#guard Instr.asm (.zop (.zbin .vpminud .xmm3 .xmm12 .xmm9)) == ["vpminud zmm3, zmm12, zmm9"]
#guard Instr.encode (.zop (.vpermt2d .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf2, 0x7d, 0x48, 0x7e, 0xe9]]
#guard Instr.encode (.zop (.vpermt2d .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd2, 0x1d, 0x48, 0x7e, 0xd9]]
#guard Instr.encode (.zop (.zbin .vpmuldq .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf2, 0xfd, 0x48, 0x28, 0xe9]]
#guard Instr.encode (.zop (.zbin .vpmuldq .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd2, 0x9d, 0x48, 0x28, 0xd9]]
#guard Instr.encode (.zop (.zbin .vpsubd .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf1, 0x7d, 0x48, 0xfa, 0xe9]]
#guard Instr.encode (.zop (.zbin .vpsubd .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd1, 0x1d, 0x48, 0xfa, 0xd9]]
#guard Instr.encode (.zop (.zbin .vpminud .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf2, 0x7d, 0x48, 0x3b, 0xe9]]
#guard Instr.encode (.zop (.zbin .vpminud .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd2, 0x1d, 0x48, 0x3b, 0xd9]]
#guard [ZOp.vpermt2d .xmm5 .xmm0 .xmm1, .zbin .vpmuldq .xmm5 .xmm0 .xmm1, .zbin .vpsubd .xmm5 .xmm0 .xmm1,
  .zbin .vpminud .xmm5 .xmm0 .xmm1].all fun o => isa.requires (.zop o) == ["avx512f"]

/-! ## `E5DOp` and VPERMT2D on `zmm0`–`zmm31`

Each expected value was computed by the instruction, in C inline assembly, on
an Intel Xeon (Sapphire Rapids), with `A`, `B` and `I` in `zmm16`, `zmm17`
and `zmm18` and in `zmm0`, `zmm1` and `zmm2`, and all ones in `zmm5` and
`zmm20`; the encodings are GNU as's. -/

#guard e5 (.dbin .vpaddd h20 h16 h17) h20 == 0x1abcff1cefdeebbe3403699933f4ccba797b7d7e818385861368be1268be1357104172a3d5063767a280a0df5295607289abcdee812345677edcba9788888888#512
#guard e5 (.dbin .vpsubd h20 h16 h17) h20 == 0xfc9ee0fe0dfd09de89581445cd8d332297b7d7f818385878ecb986541fecb9970dfae7d5c1ae9b89e5252301bc97eaf689abcdf0812345677edcba99641fdb98#512
#guard e5 (.dbin .vpminud h20 h16 h17) h20 == 0x0badf00df0f0f0f05555aaaa00c0ffee8899aabbb4a59687001122332468ace0012345674b5a6978c3d2e1f08796a5b489abcdef012345677fffffff12345678#512
#guard e5 (.dbin .vpmuldq h20 h16 h17) h20 == 0x00101e6c5b5c412000269a09cc2799a80f0d0a06696d727909b7f33f87e99c20dd2b8afb6b058f0818ee68ae86cbc398ff6e5d4c80000000086a1c970b88d780#512
#guard e5 (.dbin .vpmulld h20 h16 h17) h20 == 0xb404d3c35b5c4120008680b6cc2799a879757271696d7279d6f6ab6d87e99c20a2895f246b058f0824c10f1086cbc3987654321180000000012345680b88d780#512
#guard e5 (.dbin .vpsubd h20 (.lo .xmm0) h17) h20 == 0xfc9ee0fe0dfd09de89581445cd8d332297b7d7f818385878ecb986541fecb9970dfae7d5c1ae9b89e5252301bc97eaf689abcdf0812345677edcba99641fdb98#512
#guard e5 (.dbin .vpmuldq h20 h16 (.lo .xmm1)) h20 == 0x00101e6c5b5c412000269a09cc2799a80f0d0a06696d727909b7f33f87e99c20dd2b8afb6b058f0818ee68ae86cbc398ff6e5d4c80000000086a1c970b88d780#512

/-- `sI` with `A`, `B` and `I` in `zmm16`, `zmm17` and `zmm18` too. -/
def sEI : State :=
  { sI with
    ymmH := fun r => if r = .xmm18 then I.extractLsb' 0 256 else sE.ymmH r
    zmmHiH := fun r => if r = .xmm18 then I.extractLsb' 256 256 else sE.zmmHiH r }

/-- `zmm r` after `op`, from `sEI`. -/
def e5I (op : E5Op) (r : VReg) : BitVec 512 := z5 (op.exec sEI) r

-- The first table is the destination, the second the last operand; the
-- destination may also be the indices, or the second table.
#guard e5I (.vpermt2d h16 h18 h17) h16 == 0x2468ace089abcdef2468ace044556677f0f0f0f07ffffffffedcba98f0f0f0f00f1e2d3c7fffffff0f0f0f0f765432100badf00d123456780f0f0f0f76543210#512
#guard e5I (.vpermt2d h17 h18 h16) h17 == 0x44556677ffffffff445566772468ace0feedfacefedcba987ffffffffeedface01234567fedcba980badf00d123456780f0f0f0f765432100badf00d12345678#512
#guard e5I (.vpermt2d h16 (.lo .xmm2) (.lo .xmm1)) h16 == 0x2468ace089abcdef2468ace044556677f0f0f0f07ffffffffedcba98f0f0f0f00f1e2d3c7fffffff0f0f0f0f765432100badf00d123456780f0f0f0f76543210#512
#guard e5I (.vpermt2d h16 h17 h18) h16 == 0x0badf00d00000000ccddeeff00c0ffee89abcdef0f1e2d3c12345678765432100f1e2d3c0badf00d0badf00d000000031234567876543210123456780000001e#512
#guard e5I (.vpermt2d h16 h16 h17) h16 == 0xdeadbeeffeedface0badf00dfeedfacef0e1d2c30f0f0f0fffffffff012345673333cccc2468ace012345678cafebabe0badf00d0f1e2d3c2468ace012345678#512
#guard e5I (.vpermt2d h16 h17 h16) h16 == 0x0badf00d76543210ccddeeff00c0ffee89abcdef0f1e2d3c0badf00d765432100f1e2d3c0badf00d0badf00dfeedface0badf00d765432100badf00d44556677#512
#guard e5I (.vpermt2d (.lo .xmm5) h18 h17) (.lo .xmm5) == 0x2468ace0ffffffff2468ace0fffffffff0f0f0f07ffffffffffffffff0f0f0f0ffffffff7fffffff0f0f0f0fffffffffffffffff123456780f0f0f0fffffffff#512
-- Only the destination changes.
#guard z5 ((E5Op.vpermt2d h20 h18 h16).exec sEI) h18 == I && z5 ((E5Op.vpermt2d h20 h18 h16).exec sEI) h16 == A

-- Printing and encoding.
#guard Instr.asm (.e5op (.dbin .vpaddd h20 h16 h17)) == ["vpaddd zmm20, zmm16, zmm17"]
#guard Instr.encode (.e5op (.dbin .vpaddd h20 h16 h17)) ==
  some [[0x62, 0xa1, 0x7d, 0x40, 0xfe, 0xe1]]
#guard Instr.asm (.e5op (.dbin .vpsubd h20 h16 h17)) == ["vpsubd zmm20, zmm16, zmm17"]
#guard Instr.encode (.e5op (.dbin .vpsubd h20 h16 h17)) ==
  some [[0x62, 0xa1, 0x7d, 0x40, 0xfa, 0xe1]]
#guard Instr.asm (.e5op (.dbin .vpminud h20 h16 h17)) == ["vpminud zmm20, zmm16, zmm17"]
#guard Instr.encode (.e5op (.dbin .vpminud h20 h16 h17)) ==
  some [[0x62, 0xa2, 0x7d, 0x40, 0x3b, 0xe1]]
#guard Instr.asm (.e5op (.dbin .vpmuldq h20 h16 h17)) == ["vpmuldq zmm20, zmm16, zmm17"]
#guard Instr.encode (.e5op (.dbin .vpmuldq h20 h16 h17)) ==
  some [[0x62, 0xa2, 0xfd, 0x40, 0x28, 0xe1]]
#guard Instr.asm (.e5op (.dbin .vpmulld h20 h16 h17)) == ["vpmulld zmm20, zmm16, zmm17"]
#guard Instr.encode (.e5op (.dbin .vpmulld h20 h16 h17)) ==
  some [[0x62, 0xa2, 0x7d, 0x40, 0x40, 0xe1]]
#guard Instr.asm (.e5op (.vpermt2d h20 h16 h17)) == ["vpermt2d zmm20, zmm16, zmm17"]
#guard Instr.encode (.e5op (.vpermt2d h20 h16 h17)) ==
  some [[0x62, 0xa2, 0x7d, 0x40, 0x7e, 0xe1]]
#guard Instr.asm (.e5op (.dbin .vpaddd (.lo .xmm3) (.lo .xmm12) (.hi .xmm25))) == ["vpaddd zmm3, zmm12, zmm25"]
#guard Instr.encode (.e5op (.dbin .vpaddd (.lo .xmm3) (.lo .xmm12) (.hi .xmm25))) ==
  some [[0x62, 0x91, 0x1d, 0x48, 0xfe, 0xd9]]
#guard Instr.asm (.e5op (.dbin .vpsubd (.hi .xmm31) (.lo .xmm5) (.lo .xmm9))) == ["vpsubd zmm31, zmm5, zmm9"]
#guard Instr.encode (.e5op (.dbin .vpsubd (.hi .xmm31) (.lo .xmm5) (.lo .xmm9))) ==
  some [[0x62, 0x41, 0x55, 0x48, 0xfa, 0xf9]]
#guard Instr.asm (.e5op (.dbin .vpminud (.lo .xmm9) (.hi .xmm25) (.lo .xmm14))) == ["vpminud zmm9, zmm25, zmm14"]
#guard Instr.encode (.e5op (.dbin .vpminud (.lo .xmm9) (.hi .xmm25) (.lo .xmm14))) ==
  some [[0x62, 0x52, 0x35, 0x40, 0x3b, 0xce]]
#guard Instr.asm (.e5op (.dbin .vpmuldq (.lo .xmm3) (.lo .xmm12) (.lo .xmm9))) == ["vpmuldq zmm3, zmm12, zmm9"]
#guard Instr.encode (.e5op (.dbin .vpmuldq (.lo .xmm3) (.lo .xmm12) (.lo .xmm9))) ==
  some [[0x62, 0xd2, 0x9d, 0x48, 0x28, 0xd9]]
#guard Instr.asm (.e5op (.dbin .vpmulld (.hi .xmm31) (.lo .xmm5) (.hi .xmm25))) == ["vpmulld zmm31, zmm5, zmm25"]
#guard Instr.encode (.e5op (.dbin .vpmulld (.hi .xmm31) (.lo .xmm5) (.hi .xmm25))) ==
  some [[0x62, 0x02, 0x55, 0x48, 0x40, 0xf9]]
#guard Instr.asm (.e5op (.vpermt2d (.hi .xmm31) (.lo .xmm5) (.hi .xmm25))) == ["vpermt2d zmm31, zmm5, zmm25"]
#guard Instr.encode (.e5op (.vpermt2d (.hi .xmm31) (.lo .xmm5) (.hi .xmm25))) ==
  some [[0x62, 0x02, 0x55, 0x48, 0x7e, 0xf9]]
#guard Instr.asm (.e5op (.vpermt2d (.lo .xmm3) (.lo .xmm12) (.lo .xmm9))) == ["vpermt2d zmm3, zmm12, zmm9"]
#guard Instr.encode (.e5op (.vpermt2d (.lo .xmm3) (.lo .xmm12) (.lo .xmm9))) ==
  some [[0x62, 0xd2, 0x1d, 0x48, 0x7e, 0xd9]]
#guard Instr.asm (.e5op (.vpermt2d (.lo .xmm9) (.hi .xmm25) (.lo .xmm14))) == ["vpermt2d zmm9, zmm25, zmm14"]
#guard Instr.encode (.e5op (.vpermt2d (.lo .xmm9) (.hi .xmm25) (.lo .xmm14))) ==
  some [[0x62, 0x52, 0x35, 0x40, 0x7e, 0xce]]
#guard [E5Op.vpermt2d h20 h16 h17, .dbin .vpaddd h20 h16 h17, .dbin .vpsubd h20 h16 h17, .dbin .vpminud h20 h16 h17,
  .dbin .vpmuldq h20 h16 h17, .dbin .vpmulld h20 h16 h17].all fun o =>
    isa.requires (.e5op o) == ["avx512f"] && addrs (.e5op o) sEI == []

/-! ## VPMULLD

The expected value was computed by the instruction, in C inline assembly, on an
Intel Xeon with AVX512F (Emerald Rapids), on `A` and `B`. The bytes of each
encoding are GNU as's (Binutils 2.42) for the printed text. -/

#guard bin .vpmulld == 0xb404d3c35b5c4120008680b6cc2799a879757271696d7279d6f6ab6d87e99c20a2895f246b058f0824c10f1086cbc3987654321180000000012345680b88d780#512
#guard Instr.asm (.zop (.zbin .vpmulld .xmm3 .xmm12 .xmm9)) == ["vpmulld zmm3, zmm12, zmm9"]
#guard Instr.encode (.zop (.zbin .vpmulld .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf2, 0x7d, 0x48, 0x40, 0xe9]]
#guard Instr.encode (.zop (.zbin .vpmulld .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd2, 0x1d, 0x48, 0x40, 0xd9]]
#guard isa.requires (.zop (.zbin .vpmulld .xmm5 .xmm0 .xmm1)) == ["avx512f"]
#guard Instr.mcdt (.zop (.zbin .vpmulld .xmm5 .xmm0 .xmm1))

/-! ## VPADDW, VPSUBW, VPMULLW, VPMULHW and VPMADDWD

Each expected value was computed by the instruction, in C inline assembly, on an
Intel Xeon with AVX512BW (Granite Rapids), on `A` and `B`. The bytes of each
encoding are GNU as's (Binutils 2.42) for the printed text. -/

#guard bin .vpaddw == 0x1abcff1cefddebbe3402699933f3ccba797a7d7e818285861368be1268bd1357104172a3d5053767a27fa0df5294607289aacdee812345677edbba9788888888#512
#guard bin .vpsubw == 0xfc9ee0fe0dfd09de89581445cd8d332297b8d7f818385878ecba86541fedb9970dfbe7d5c1af9b89e5252301bc98eaf689accdf0812345677eddba996420db98#512
#guard bin .vpmullw == 0xd223d3c32e304120607180b6664099a87e7972716e71727948c7ab6db6889c202f1a5f247f1e8f0870ea0f10e2d4c398765532118000000001244568f110d780#512
#guard bin .vpmulhw == 0x00afff0f0010004ef4e415b000260003070d0f110f0d07010001f29f09b7deba00110c43dd2beb5f07d507a418ee186d00000000ff6e0000ff6e0000086910e8#512
#guard bin .vpmaddwd == 0xffbfa5e6005e6f500a94e1270029ffe8161ef0ea160ee0eaf2a0f434e87252a80c548e3ec88b0e260f797ffa315ca66c0000a866ff6e8000ff6e468c1952c890#512

#guard Instr.asm (.zop (.zbin .vpaddw .xmm3 .xmm12 .xmm9)) == ["vpaddw zmm3, zmm12, zmm9"]
#guard Instr.asm (.zop (.zbin .vpsubw .xmm3 .xmm12 .xmm9)) == ["vpsubw zmm3, zmm12, zmm9"]
#guard Instr.asm (.zop (.zbin .vpmullw .xmm3 .xmm12 .xmm9)) == ["vpmullw zmm3, zmm12, zmm9"]
#guard Instr.asm (.zop (.zbin .vpmulhw .xmm3 .xmm12 .xmm9)) == ["vpmulhw zmm3, zmm12, zmm9"]
#guard Instr.asm (.zop (.zbin .vpmaddwd .xmm3 .xmm12 .xmm9)) == ["vpmaddwd zmm3, zmm12, zmm9"]
#guard Instr.encode (.zop (.zbin .vpaddw .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf1, 0x7d, 0x48, 0xfd, 0xe9]]
#guard Instr.encode (.zop (.zbin .vpaddw .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd1, 0x1d, 0x48, 0xfd, 0xd9]]
#guard Instr.encode (.zop (.zbin .vpsubw .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf1, 0x7d, 0x48, 0xf9, 0xe9]]
#guard Instr.encode (.zop (.zbin .vpsubw .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd1, 0x1d, 0x48, 0xf9, 0xd9]]
#guard Instr.encode (.zop (.zbin .vpmullw .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf1, 0x7d, 0x48, 0xd5, 0xe9]]
#guard Instr.encode (.zop (.zbin .vpmullw .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd1, 0x1d, 0x48, 0xd5, 0xd9]]
#guard Instr.encode (.zop (.zbin .vpmulhw .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf1, 0x7d, 0x48, 0xe5, 0xe9]]
#guard Instr.encode (.zop (.zbin .vpmulhw .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd1, 0x1d, 0x48, 0xe5, 0xd9]]
#guard Instr.encode (.zop (.zbin .vpmaddwd .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf1, 0x7d, 0x48, 0xf5, 0xe9]]
#guard Instr.encode (.zop (.zbin .vpmaddwd .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd1, 0x1d, 0x48, 0xf5, 0xd9]]
#guard [ZBinOp.vpaddw, .vpsubw, .vpmullw, .vpmulhw, .vpmaddwd].all fun o =>
  isa.requires (.zop (.zbin o .xmm5 .xmm0 .xmm1)) == ["avx512bw"]

/-! ## VPADDB and VPACKSSDW

Each expected value was computed by the instruction, in C inline assembly, on an
Intel Xeon with AVX512BW (Sapphire Rapids), on `A` and `B`. The bytes of each
encoding are GNU as's (Binutils 2.42) for the printed text. -/

#guard bin .vpaddb == 0x1abcff1ceeddeabe3302689933f3cbba787a7c7e808284861368bd1268bd1257104172a3d4053667a17f9fdf51945f7288aaccee812345677ddbb99788888888#512
#guard bin .vpackssdw == 0x7fff80007fff7fff7fff800080007fff800080007fff7fff800080007fff7fff7fff8000800080007fff7fff80008000ffff80007fff7fff80007fff80007fff#512
#guard Instr.asm (.zop (.zbin .vpaddb .xmm3 .xmm12 .xmm9)) == ["vpaddb zmm3, zmm12, zmm9"]
#guard Instr.asm (.zop (.zbin .vpackssdw .xmm3 .xmm12 .xmm9)) == ["vpackssdw zmm3, zmm12, zmm9"]
#guard Instr.encode (.zop (.zbin .vpaddb .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf1, 0x7d, 0x48, 0xfc, 0xe9]]
#guard Instr.encode (.zop (.zbin .vpaddb .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd1, 0x1d, 0x48, 0xfc, 0xd9]]
#guard Instr.encode (.zop (.zbin .vpackssdw .xmm5 .xmm0 .xmm1)) == some [[0x62, 0xf1, 0x7d, 0x48, 0x6b, 0xe9]]
#guard Instr.encode (.zop (.zbin .vpackssdw .xmm3 .xmm12 .xmm9)) == some [[0x62, 0xd1, 0x1d, 0x48, 0x6b, 0xd9]]
#guard [ZBinOp.vpaddb, .vpackssdw].all fun o => isa.requires (.zop (.zbin o .xmm5 .xmm0 .xmm1)) == ["avx512bw"]

/-! ## The opmask registers

Each expected value was computed on an Intel Xeon with AVX-512F, in C inline
assembly: `kmovw k3, eax`, `kmovw ecx, k3`, `kxorw k2, k3, k4` and `kmovd k1,
edx` (each read back with `kmovq r64, k`), `vpblendmq zmm2 {k3}, zmm0, zmm1`
and `vpbroadcastq zmm5 {k6}, QWORD PTR [rdi+13]` (from all ones in `zmm5`).
The encodings are GNU as's. -/

/-- `s` with `v` in opmask register `k`. -/
def sK (k : KReg) (v : BitVec 64) : State := s.setK k v

#guard ((exec (.kmovwK .k3 .rax) (sk 0x1234ABCD)).map (·.kreg .k3)) == some 0xABCD
#guard ((exec (.kmovwR .rcx .k3) ({ sK .k3 0xFFFF0000ABCD1234 with gpr := fun _ => -1 })).map
  (·.gpr .rcx)) == some 0x1234
#guard ((exec (.kxorw .k2 .k3 .k4) ((sK .k3 0xFFFF0000ABCD1234).setK .k4 0x00F0F0F0F0F0FF00)).map
  (·.kreg .k2)) == some 0xED34
-- What the sequences the model treats as one instruction leave in `k1`:
-- `kmovw k1, eax`, `kmovq k1, rax` and `kmovd k1, eax`.
#guard ((exec (.kLoad .rax .xmm5 { base := .rdi }) (sk 0x1234ABCD)).map (·.kreg .k1)) == some 0xABCD
#guard ((exec (.kLoad8 .rax .xmm5 { base := .rdi }) (sk 0)).map (·.kreg .k1)) == some 0
#guard ((exec (.vpcompressw .xmm5 .rax .xmm1) (sk 0xFFFFFFFF89ABCDEF)).map (·.kreg .k1)) == some 0x89ABCDEF
#guard ((exec (.evMaskAddQ .rax (.lo .xmm5) (.lo .xmm0) (.lo .xmm1)) (sK .k1 7)).map (·.kreg .k1)) == some 0

/-- `zmm2` after `vpblendmq zmm2 {k3}, zmm0, zmm1`, with `k` in `k3`. -/
def blend (k : BitVec 64) : Option (BitVec 512) :=
  (exec (.vpblendmq (.lo .xmm2) .k3 (.lo .xmm0) (.lo .xmm1)) (sK .k3 k)).map (·.zmm .xmm2)

#guard blend 0xA5 == some 0x0f0f0f0ff0f0f0f0deadbeef00c0ffeef0e1d2c3b4a5968700112233445566770f1e2d3c4b5a6978deadbeefcafebabe89abcdef012345677fffffff12345678#512
-- Only bits 7:0 of the mask are used.
#guard blend 0x1234FFA5 == blend 0xA5
-- With `k0`, which encodes no write mask, the model has no semantics.
#guard (exec (.vpblendmq (.lo .xmm2) .k0 (.lo .xmm0) (.lo .xmm1)) s).isNone
-- It observes nothing.
#guard addrs (.vpblendmq (.lo .xmm2) .k3 (.lo .xmm0) (.lo .xmm1)) (sK .k3 0xA5) == []

/-- `zmm5` after `vpbroadcastq zmm5 {k6}, QWORD PTR [rdi+disp]`, with `k` in
`k6`. -/
def kbcst (k : BitVec 64) (disp : Int) : Option (BitVec 512) :=
  (exec (.kBroadcastLoad (.lo .xmm5) .k6 { base := .rdi, disp := disp }) (sK .k6 k)).map (·.zmm .xmm5)

#guard kbcst 0x5A 13 == some 0xfffffffffffffffff08796a5b489abcdfffffffffffffffff08796a5b489abcdf08796a5b489abcdfffffffffffffffff08796a5b489abcdffffffffffffffff#512
#guard kbcst 0x12345A 13 == kbcst 0x5A 13
-- The model reads the quadword whatever the mask: the processor did not
-- fault on a masked-off quadword of a page mapped `PROT_NONE`, where the
-- model does.
#guard (kbcst 0 64).isNone
#guard (exec (.kBroadcastLoad (.lo .xmm5) .k0 { base := .rdi }) s).isNone
-- It leaks its address and bits 7:0 of its mask.
#guard addrs (.kBroadcastLoad (.lo .xmm5) .k6 { base := .rdi, disp := 13 }) (sK .k6 0x12345A) == [0x10D, 0x5A]

/-- `zmm5` after `vpaddq ymm5 {k3}, ymm0, ymm1` (`vpsubq` when `sub`), with
`k` in `k3`. -/
def kaddsub (sub : Bool) (k : BitVec 64) : Option (BitVec 512) :=
  (exec (.kAddSub sub (.lo .xmm5) .k3 (.lo .xmm0) (.lo .xmm1)) (sK .k3 k)).map (·.zmm .xmm5)

#guard kaddsub false 0x5 == some 0x0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffa280a0e052956072ffffffffffffffff7edcba9788888888#512
-- Only bits 3:0 of the mask are used.
#guard kaddsub false 0x1234FFA5 == kaddsub false 0x5
#guard kaddsub true 0xA == some 0x00000000000000000000000000000000000000000000000000000000000000000dfae7d4c1ae9b89ffffffffffffffff89abcdef81234567ffffffffffffffff#512
#guard (exec (.kAddSub false (.lo .xmm5) .k0 (.lo .xmm0) (.lo .xmm1)) s).isNone
-- It observes nothing.
#guard addrs (.kAddSub true (.lo .xmm5) .k3 (.lo .xmm0) (.lo .xmm1)) (sK .k3 0xA5) == []

/-- `zmm5` after `vpaddq ymm5 {k6}, ymm0, QWORD PTR [rdi+disp]{1to4}`
(`vpsubq` when `sub`), with `k` in `k6`. -/
def kaddsubB (sub : Bool) (k : BitVec 64) (disp : Int) : Option (BitVec 512) :=
  (exec (.kAddSubBcst sub (.lo .xmm5) .k6 (.lo .xmm0) { base := .rdi, disp := disp }) (sK .k6 k)).map
    (·.zmm .xmm5)

#guard kaddsubB true 0x6 13 == some 0x0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffd34b4b4ad30cf9e7992437494c99999affffffffffffffff#512
#guard kaddsubB false 0xF 13 == some 0x0000000000000000000000000000000000000000000000000000000000000000ffa5c3e1ffe41545b45a78963c2051817a336494b5acf134ef64513e2adddddd#512
-- The model reads the quadword whatever the mask, as for `kBroadcastLoad`.
#guard (kaddsubB false 0 64).isNone
#guard (exec (.kAddSubBcst false (.lo .xmm5) .k0 (.lo .xmm0) { base := .rdi }) s).isNone
-- It leaks its address and bits 7:0 of its mask.
#guard addrs (.kAddSubBcst true (.lo .xmm5) .k6 (.lo .xmm0) { base := .rdi, disp := 13 }) (sK .k6 0x12345A) ==
  [0x10D, 0x5A]

#guard Instr.encode (.kmovwK .k3 .rax) == some [[0xc5, 0xf8, 0x92, 0xd8]]
#guard Instr.encode (.kmovwK .k7 .r9) == some [[0xc4, 0xc1, 0x78, 0x92, 0xf9]]
#guard Instr.encode (.kmovwR .rcx .k3) == some [[0xc5, 0xf8, 0x93, 0xcb]]
#guard Instr.encode (.kmovwR .r10 .k6) == some [[0xc5, 0x78, 0x93, 0xd6]]
#guard Instr.encode (.kxorw .k1 .k1 .k1) == some [[0xc5, 0xf4, 0x47, 0xc9]]
#guard Instr.encode (.kxorw .k2 .k3 .k4) == some [[0xc5, 0xe4, 0x47, 0xd4]]
#guard Instr.encode (.vpblendmq (.lo .xmm2) .k3 (.lo .xmm0) (.lo .xmm1)) ==
  some [[0x62, 0xf2, 0xfd, 0x4b, 0x64, 0xd1]]
#guard Instr.encode (.vpblendmq (.hi .xmm20) .k7 (.hi .xmm17) (.hi .xmm30)) ==
  some [[0x62, 0x82, 0xf5, 0x47, 0x64, 0xe6]]
#guard Instr.encode (.vpblendmq (.lo .xmm9) .k1 (.lo .xmm9) (.hi .xmm25)) ==
  some [[0x62, 0x12, 0xb5, 0x49, 0x64, 0xc9]]
#guard Instr.encode (.kBroadcastLoad (.lo .xmm5) .k6 { base := .rdi, disp := 13 }) ==
  some [[0x62, 0xf2, 0xfd, 0x4e, 0x59, 0xaf, 0x0d, 0x00, 0x00, 0x00]]
#guard Instr.encode (.kBroadcastLoad (.hi .xmm21) .k2 { base := .rdi, disp := 64 }) ==
  some [[0x62, 0xe2, 0xfd, 0x4a, 0x59, 0x6f, 0x08]]
#guard Instr.encode (.kBroadcastLoad (.lo .xmm12) .k4 { base := .r8, index := some .r9, scale := 8, disp := 1024 }) ==
  some [[0x62, 0x12, 0xfd, 0x4c, 0x59, 0xa4, 0xc8, 0x00, 0x04, 0x00, 0x00]]
#guard Instr.encode (.kAddSub false (.lo .xmm5) .k6 (.lo .xmm7) (.lo .xmm9)) ==
  some [[0x62, 0xd1, 0xc5, 0x2e, 0xd4, 0xe9]]
#guard Instr.encode (.kAddSub true (.hi .xmm21) .k2 (.hi .xmm30) (.lo .xmm3)) ==
  some [[0x62, 0xe1, 0x8d, 0x22, 0xfb, 0xeb]]
#guard Instr.encode (.kAddSubBcst false (.lo .xmm5) .k6 (.lo .xmm7) { base := .rdi, disp := 16 }) ==
  some [[0x62, 0xf1, 0xc5, 0x3e, 0xd4, 0x6f, 0x02]]
#guard Instr.encode (.kAddSubBcst true (.hi .xmm22) .k1 (.hi .xmm17)
    { base := .r8, index := some .r9, scale := 8, disp := 1024 }) ==
  some [[0x62, 0x81, 0xf5, 0x31, 0xfb, 0xb4, 0xc8, 0x00, 0x04, 0x00, 0x00]]
#guard Instr.encode (.kAddSubBcst true (.lo .xmm2) .k7 (.lo .xmm3) { base := .rdi, disp := 13 }) ==
  some [[0x62, 0xf1, 0xe5, 0x3f, 0xfb, 0x97, 0x0d, 0x00, 0x00, 0x00]]
#guard Instr.asm (.kAddSub true (.hi .xmm21) .k2 (.hi .xmm30) (.lo .xmm3)) == ["vpsubq ymm21 {k2}, ymm30, ymm3"]
#guard Instr.asm (.kAddSubBcst false (.lo .xmm5) .k6 (.lo .xmm7) { base := .rdi, disp := 16 }) ==
  ["vpaddq ymm5 {k6}, ymm7, QWORD PTR [rdi+16]{1to4}"]
#guard [Instr.kAddSub false (.lo .xmm0) .k1 (.lo .xmm0) (.lo .xmm0),
  .kAddSubBcst true (.lo .xmm0) .k1 (.lo .xmm0) { base := .rdi }].all
  fun i => isa.requires i == ["avx512f", "avx512vl"]
#guard Instr.asm (.kmovwK .k7 .r9) == ["kmovw k7, r9d"]
#guard Instr.asm (.kmovwR .r10 .k6) == ["kmovw r10d, k6"]
#guard Instr.asm (.kxorw .k2 .k3 .k4) == ["kxorw k2, k3, k4"]
#guard Instr.asm (.vpblendmq (.hi .xmm20) .k7 (.hi .xmm17) (.hi .xmm30)) == ["vpblendmq zmm20 {k7}, zmm17, zmm30"]
#guard Instr.asm (.kBroadcastLoad (.lo .xmm5) .k6 { base := .rdi, disp := 13 }) ==
  ["vpbroadcastq zmm5 {k6}, QWORD PTR [rdi+13]"]
#guard [Instr.kmovwK .k1 .rax, .kmovwR .rax .k1, .kxorw .k1 .k1 .k1,
  .vpblendmq (.lo .xmm0) .k1 (.lo .xmm0) (.lo .xmm0), .kBroadcastLoad (.lo .xmm0) .k1 { base := .rdi }].all
  fun i => isa.requires i == ["avx512f"]

/-! ## The register-only `EVEX` forms that act on bytes, words and doublewords, and the shuffles beside them

Each expected value was computed on an Intel Xeon 6975P-C (Granite Rapids) by
the encoding itself, from the inputs of `sN`, with every other register the
state has compared too, and the bytes of each encoding are LLVM's for the
printed text (`clang -target x86_64-unknown-linux-gnu`, LLVM 23). -/

/-- Shift counts and indices: as doublewords and as quadwords, some are the
width of the element or above. -/
def N : BitVec 512 :=
  0x000000000000001100000001ffffffff000000000000000d0000000000000040000000000000003f0000000000000020000000000000001f0000000000000005#512

/-- `sE`, with `N` in `zmm19`, and two values to broadcast in `rax` and `r9`. -/
def sN : State :=
  { sE with
    gpr := fun r => if r = .rax then 0x123456789abcdef0 else if r = .r9 then 0xfedcba9876543281 else sE.gpr r
    ymmH := fun r => if r = .xmm19 then N.extractLsb' 0 256 else sE.ymmH r
    zmmHiH := fun r => if r = .xmm19 then N.extractLsb' 256 256 else sE.zmmHiH r }

def h19 : VReg := .hi .xmm19

def allRegs : List Reg :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def allVRegs : List VReg :=
  [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13,
    .xmm14, .xmm15].map .lo ++
  [HReg.xmm16, .xmm17, .xmm18, .xmm19, .xmm20, .xmm21, .xmm22, .xmm23, .xmm24, .xmm25, .xmm26, .xmm27, .xmm28,
    .xmm29, .xmm30, .xmm31].map .hi
def allKRegs : List KReg := [.k0, .k1, .k2, .k3, .k4, .k5, .k6, .k7]

#guard z5 sN h19 == N && z5 sN h16 == A && z5 sN h17 == B && z5 sN h20 == -1

/-- Whether `i` prints as `asm`, encodes as `code`, accesses no memory and,
from `sN`, leaves `v` in `zmm d` and everything else as it was. -/
def gives (i : Instr) (asm : String) (code : List Nat) (d : VReg) (v : BitVec 512) : Bool :=
  i.asm == [asm] && i.encode == some [code] && addrs i sN == [] && (exec i sN).any fun t =>
    allVRegs.all (fun r => z5 t r == if r = d then v else z5 sN r) && allRegs.all (fun r => t.gpr r == sN.gpr r) &&
    allKRegs.all (fun k => t.kreg k == sN.kreg k) && t.mem.readW 0x100 512 == B &&
    (t.cf, t.zf, t.sf, t.of, t.mxcsr) == (none, none, none, none, 0x1F80)

#guard gives (.e5op (.bin .vpsubq h20 h16 h17)) "vpsubq zmm20, zmm16, zmm17" [0x62, 0xa1, 0xfd, 0x40, 0xfb, 0xe1] h20
  0xfc9ee0fe0dfd09de89581444cd8d332297b7d7f818385878ecb986541fecb9970dfae7d4c1ae9b89e5252300bc97eaf689abcdef812345677edcba99641fdb98#512
#guard gives (.e5op (.bin .vpaddb h20 h16 h17)) "vpaddb zmm20, zmm16, zmm17" [0x62, 0xa1, 0x7d, 0x40, 0xfc, 0xe1] h20
  0x1abcff1ceeddeabe3302689933f3cbba787a7c7e808284861368bd1268bd1257104172a3d4053667a17f9fdf51945f7288aaccee812345677ddbb99788888888#512
#guard gives (.e5op (.bin .vpaddw h20 h16 h17)) "vpaddw zmm20, zmm16, zmm17" [0x62, 0xa1, 0x7d, 0x40, 0xfd, 0xe1] h20
  0x1abcff1cefddebbe3402699933f3ccba797a7d7e818285861368be1268bd1357104172a3d5053767a27fa0df5294607289aacdee812345677edbba9788888888#512
#guard gives (.e5op (.bin .vpsubb h20 h16 h17)) "vpsubb zmm20, zmm16, zmm17" [0x62, 0xa1, 0x7d, 0x40, 0xf8, 0xe1] h20
  0xfc9ee1fe0efd0ade89581445cd8d332298b8d8f818385878edba875420edba970efbe8d5c2af9c89e5252301bd98ebf68aaccef0812345677fddbb996420dc98#512
#guard gives (.e5op (.bin .vpsubusb h20 h16 h17)) "vpsubusb zmm20, zmm16, zmm17" [0x62, 0xa1, 0x7d, 0x40, 0xd8, 0xe1]
  h20
  0x9ee1000e000a0089581445008d3322000000001838587800000000200000000e00000000000000002523010000000000000000002345677f00000064200000#512
#guard gives (.e5op (.bin .vpandd h20 h16 h17)) "vpandd zmm20, zmm16, zmm17" [0x62, 0xa1, 0x7d, 0x40, 0xdb, 0xe1] h20
  0xb0d000df0e0f0c05405aaaa0000cccc8081828384858687001102130440246001020524090a4968c280a0e08296a0b489abcdef000000007edcba9812141210#512
#guard gives (.e5op (.bin .vpandnd h20 h16 h17)) "vpandnd zmm20, zmm16, zmm17" [0x62, 0xa1, 0x7d, 0x40, 0xdf, 0xe1]
  h20
  0x4020f020010003001500000333300007060504030201000134699cc202888800021404380a184871c2d1e0f48681a0a76543210800000000123456700204468#512
#guard gives (.e5op (.bin .vpxord h20 h16 h17)) "vpxord zmm20, zmm16, zmm17" [0x62, 0xa1, 0x7d, 0x40, 0xef, 0xe1] h20
  0x4a2ff020e1d0a3e8bf8144533f3332278787878787878781346b9ec603dca970e3d685bc2f1a4971d7f5f1f4d681f0a76543210812345678123456764606468#512
#guard gives (.e5op (.bin .vpord h20 h16 h17)) "vpord zmm20, zmm16, zmm17" [0x62, 0xa1, 0x7d, 0x40, 0xeb, 0xe1] h20
  0xfafff0ffefdfafedffdbeef33f3ffeef8f9fafbfcfdfeff1357bbff647deef70f3f6d7fcbfbedffdfffffffcffebfbeffffffff81234567ffffffff76747678#512
#guard gives (.e5op (.bin .vpmaxud h20 h16 h17)) "vpmaxud zmm20, zmm16, zmm17" [0x62, 0xa2, 0x7d, 0x40, 0x3f, 0xe1]
  h20
  0xf0f0f0ffeedfacedeadbeef3333ccccf0e1d2c3ccddeeff13579bdf445566770f1e2d3c89abcdefdeadbeefcafebabeffffffff80000000fedcba9876543210#512
#guard gives (.e5op (.bin .vpmaxub h20 h16 h17)) "vpmaxub zmm20, zmm16, zmm17" [0x62, 0xa1, 0x7d, 0x40, 0xde, 0xe1]
  h20
  0xfadf00ffef0faf0deadbeef33c0ffeef0e1d2c3ccddeeff13579bdf4468ace00f23456789abcdefded2e1f0cafebabeffffffff80234567feffffff76545678#512
#guard gives (.e5op (.bin .vpsadbw h20 h16 h17)) "vpsadbw zmm20, zmm16, zmm17" [0x62, 0xa1, 0x7d, 0x40, 0xf6, 0xe1]
  h20
  0x1c2000000000000024f0000000000000200000000000000026000000000000001c0000000000000012e000000000000025a000000000000025e#512
#guard gives (.e5op (.bin .vpmaddubsw h20 h16 h17)) "vpmaddubsw zmm20, zmm16, zmm17"
  [0x62, 0xa2, 0x7d, 0x40, 0x04, 0xe1] h20
  0xac80ed3e150e3807fff800026409bdce4f9b4e58000800005c7ec032c18cfa804292445bf41e31da204b60ee25aa47afeccfe44ff8000007d26feae195c184c#512
#guard gives (.e5op (.bin .vpmaddwd h20 h16 h17)) "vpmaddwd zmm20, zmm16, zmm17" [0x62, 0xa1, 0x7d, 0x40, 0xf5, 0xe1]
  h20
  0xffbfa5e6005e6f500a94e1270029ffe8161ef0ea160ee0eaf2a0f434e87252a80c548e3ec88b0e260f797ffa315ca66c0000a866ff6e8000ff6e468c1952c890#512
#guard gives (.eop (.bin .vpaddb h20 h16 h17)) "vpaddb ymm20, ymm16, ymm17" [0x62, 0xa1, 0x7d, 0x20, 0xfc, 0xe1] h20
  0x104172a3d4053667a17f9fdf51945f7288aaccee812345677ddbb99788888888#512
#guard gives (.eop (.xbin .vpaddb (.lo .xmm5) h17 (.lo .xmm0))) "vpaddb xmm5, xmm17, xmm0"
  [0x62, 0xf1, 0x75, 0x00, 0xfc, 0xe8] (.lo .xmm5) 0x88aaccee812345677ddbb99788888888#512
#guard gives (.eop (.bin .vpmaddubsw h20 h16 h17)) "vpmaddubsw ymm20, ymm16, ymm17"
  [0x62, 0xa2, 0x7d, 0x20, 0x04, 0xe1] h20 0x4292445bf41e31da204b60ee25aa47afeccfe44ff8000007d26feae195c184c#512
#guard gives (.eop (.xbin .vpmaddubsw (.lo .xmm5) h17 (.lo .xmm0))) "vpmaddubsw xmm5, xmm17, xmm0"
  [0x62, 0xf2, 0x75, 0x00, 0x04, 0xe8] (.lo .xmm5) 0x8000bc4400800000db268000195c184c#512
#guard gives (.eop (.bin .vpandnd h20 h16 h17)) "vpandnd ymm20, ymm16, ymm17" [0x62, 0xa1, 0x7d, 0x20, 0xdf, 0xe1] h20
  0x21404380a184871c2d1e0f48681a0a76543210800000000123456700204468#512
#guard gives (.eop (.xbin .vpandnd (.lo .xmm5) h17 (.lo .xmm0))) "vpandnd xmm5, xmm17, xmm0"
  [0x62, 0xf1, 0x75, 0x00, 0xdf, 0xe8] (.lo .xmm5) 0x12345678000000064402000#512
#guard gives (.e5op (.shift .vpsllw h20 h16 3)) "vpsllw zmm20, zmm16, 3" [0x62, 0xb1, 0x5d, 0x40, 0x71, 0xf0, 0x03]
  h20
  0x5d688068f768d670f568f7780600ff7044c855d866e877f80088119822a833b878f069e05ad04bc01e900f803cb02da04d586f7809182b38f6e0d4c0b2a09080#512
#guard gives (.e5op (.shift .vpsllw h20 h16 16)) "vpsllw zmm20, zmm16, 16" [0x62, 0xb1, 0x5d, 0x40, 0x71, 0xf0, 0x10]
  h20 0x0#512
#guard gives (.e5op (.shift .vpsrlw h20 h16 3)) "vpsrlw zmm20, zmm16, 3" [0x62, 0xb1, 0x5d, 0x40, 0x71, 0xd0, 0x03]
  h20
  0x1751e011fdd1f591bd517dd00181ffd11131557199b1ddf00020446088a0cce01e305a7096b0d2f187a1c3e10f214b6113519bd002408ac1fdb17530eca0642#512
#guard gives (.e5op (.shift .vpsrlw h20 h16 15)) "vpsrlw zmm20, zmm16, 15" [0x62, 0xb1, 0x5d, 0x40, 0x71, 0xd0, 0x0f]
  h20
  0x1000100010001000100000001000100010001000100000000000000000000000000000000000100010001000100010001000000000001000100000000#512
#guard gives (.eop (.shift .vpsllw h20 h16 3)) "vpsllw ymm20, ymm16, 3" [0x62, 0xb1, 0x5d, 0x20, 0x71, 0xf0, 0x03] h20
  0x78f069e05ad04bc01e900f803cb02da04d586f7809182b38f6e0d4c0b2a09080#512
#guard gives (.eop (.shift .vpsrld h20 h16 5)) "vpsrld ymm20, ymm16, 5" [0x62, 0xb1, 0x5d, 0x20, 0x72, 0xd0, 0x05] h20
  0x78f169025ad34b061e970f043cb52d044d5e6f00091a2b07f6e5d403b2a190#512
#guard gives (.eop (.xshift .vpsrlw h20 h16 3)) "vpsrlw xmm20, xmm16, 3" [0x62, 0xb1, 0x5d, 0x00, 0x71, 0xd0, 0x03]
  h20 0x113519bd002408ac1fdb17530eca0642#512
#guard gives (.eop (.xshift .vpsllq (.lo .xmm5) (.lo .xmm1) 9)) "vpsllq xmm5, xmm1, 9" [0xc5, 0xd1, 0x73, 0xf1, 0x09]
  (.lo .xmm5) 0xffffff0000000000fffffe2468acf000#512
#guard gives (.e5op (.vvar .vpsllvd h20 h16 h19)) "vpsllvd zmm20, zmm16, zmm19" [0x62, 0xa2, 0x7d, 0x40, 0x47, 0xe3]
  h20
  0xbadf00df59c0000bd5b7dde000000008899aabbbddfe00000112233000000000f1e2d3c00000000c3d2e1f00000000089abcdef80000000fedcba98ca864200#512
#guard gives (.e5op (.vvar .vpsrlvd h20 h16 h19)) "vpsrlvd zmm20, zmm16, zmm19" [0x62, 0xa2, 0x7d, 0x40, 0x45, 0xe3]
  h20
  0xbadf00d00007f766f56df77000000008899aabb000666ef00112233000000000f1e2d3c00000000c3d2e1f00000000089abcdef00000000fedcba9803b2a190#512
#guard gives (.e5op (.vvar .vpsllvq h20 h16 h19)) "vpsllvq zmm20, zmm16, zmm19" [0x62, 0xa2, 0xfd, 0x40, 0x47, 0xe3]
  h20
  0xe01bfddbf59c000000000000000000003557799bbddfe000000000000000000000000000000000008796a5b4000000008091a2b380000000db97530eca864200#512
#guard gives (.e5op (.vvar .vpsrlvq h20 h16 h19)) "vpsrlvq zmm20, zmm16, zmm19" [0x62, 0xa2, 0xfd, 0x40, 0x45, 0xe3]
  h20
  0x5d6f806ff760000000000000000000444cd55de66ef0000000000000000000000000000000000000000c3d2e1f00000000113579bde07f6e5d4c3b2a190#512
#guard gives (.e5op (.valignd h20 h16 h17 3)) "valignd zmm20, zmm16, zmm17, 3"
  [0x62, 0xa3, 0x7d, 0x40, 0x03, 0xe1, 0x03] h20
  0x1234567fedcba98765432100f0f0f0ff0f0f0f05555aaaa3333ccccf0e1d2c3b4a5968713579bdf2468ace00123456789abcdefdeadbeefcafebabeffffffff#512
#guard gives (.e5op (.valignd h20 h16 h17 29)) "valignd zmm20, zmm16, zmm17, 29"
  [0x62, 0xa3, 0x7d, 0x40, 0x03, 0xe1, 0x1d] h20
  0xc0ffee8899aabbccddeeff00112233445566770f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba98765432100f0f0f0ff0f0f0f05555aaaa#512
#guard gives (.e5op (.valignq h20 h16 h17 5)) "valignq zmm20, zmm16, zmm17, 5"
  [0x62, 0xa3, 0xfd, 0x40, 0x03, 0xe1, 0x05] h20
  0x112233445566770f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba98765432100f0f0f0ff0f0f0f05555aaaa3333ccccf0e1d2c3b4a59687#512
#guard gives (.e5op (.valignq h20 h16 h17 14)) "valignq zmm20, zmm16, zmm17, 14"
  [0x62, 0xa3, 0xfd, 0x40, 0x03, 0xe1, 0x0e] h20
  0x8899aabbccddeeff00112233445566770f1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba98765432100f0f0f0ff0f0f0f05555aaaa3333cccc#512
#guard gives (.e5op (.vpternlogd h19 h16 h17 0xD8)) "vpternlogd zmm19, zmm16, zmm17, 216"
  [0x62, 0xa3, 0x7d, 0x40, 0x25, 0xd9, 0xd8] h19
  0xb0d000df0e0f0c15405aaabccccffff808182838485868f001102130440246001020524090a4978c280a0e08296a0b489abcdef0000001f7edcba9812141215#512
#guard gives (.eop (.xternlogd h19 h16 h17 0xD8)) "vpternlogd xmm19, xmm16, xmm17, 216"
  [0x62, 0xa3, 0x7d, 0x00, 0x25, 0xd9, 0xd8] h19 0x89abcdef0000001f7edcba9812141215#512
#guard gives (.e5op (.vpermd h20 h19 h16)) "vpermd zmm20, zmm19, zmm16" [0x62, 0xa2, 0x65, 0x40, 0x36, 0xe0] h20
  0x76543210fedcba98fedcba980badf00d76543210deadbeef7654321076543210765432100badf00d7654321076543210765432100badf00d76543210c3d2e1f0#512
#guard gives (.e5op (.vpermd (.lo .xmm5) h16 (.lo .xmm1))) "vpermd zmm5, zmm16, zmm1"
  [0x62, 0xf2, 0x7d, 0x40, 0x36, 0xe9] (.lo .xmm5)
  0x5555aaaaf0f0f0f00f0f0f0ff0f0f0f0f0e1d2c30f0f0f0fffffffff012345673333cccc2468ace012345678cafebabe0f0f0f0f012345672468ace012345678#512
#guard gives (.e5op (.vpermi2d h19 h16 h17)) "vpermi2d zmm19, zmm16, zmm17" [0x62, 0xa2, 0x7d, 0x40, 0x76, 0xd9] h19
  0x765432107ffffffffedcba980f0f0f0f76543210deadbeef7654321076543210765432100f0f0f0f7654321076543210765432100f0f0f0f76543210c3d2e1f0#512
-- The expected values of `vprolvq` (register and memory forms), `vpermqv`,
-- `vpermi2q` and `vpblendmq` were computed on an Intel Xeon (Sapphire Rapids
-- or later, AVX-512F) by the encodings themselves.
#guard gives (.e5op (.vprolvq h20 h16 h19)) "vprolvq zmm20, zmm16, zmm19" [0x62, 0xa2, 0xfd, 0x40, 0x15, 0xe3] h20
  0xe01bfddbf59c175b6f56df7780607ff73557799bbddff1130011223344556677078f169e25ad34bc8796a5b4c3d2e1f08091a2b3c4d5e6f7db97530eca86421f#512
#guard gives (.e5op (.vpermqv h20 h19 h16)) "vpermq zmm20, zmm19, zmm16" [0x62, 0xa2, 0xe5, 0x40, 0x36, 0xe0] h20
  0x89abcdef012345670badf00dfeedface8899aabbccddeefffedcba98765432100badf00dfeedfacefedcba98765432100badf00dfeedface8899aabbccddeeff#512
#guard gives (.e5op (.vpermi2q h19 h16 h17)) "vpermi2q zmm19, zmm16, zmm17" [0x62, 0xa2, 0xfd, 0x40, 0x76, 0xd9] h19
  0x89abcdef012345670f0f0f0ff0f0f0f0f0e1d2c3b4a59687fedcba98765432100f0f0f0ff0f0f0f0fedcba98765432100f0f0f0ff0f0f0f08899aabbccddeeff#512
#guard gives (.e5op (.vpmovzxbd h20 h16)) "vpmovzxbd zmm20, xmm16" [0x62, 0xa2, 0x7d, 0x48, 0x31, 0xe0] h20
  0x89000000ab000000cd000000ef00000001000000230000004500000067000000fe000000dc000000ba0000009800000076000000540000003200000010#512
#guard gives (.e5op (.vpmovzxbw h20 h16)) "vpmovzxbw zmm20, ymm16" [0x62, 0xa2, 0x7d, 0x48, 0x30, 0xe0] h20
  0xf001e002d003c004b005a0069007800c300d200e100f00087009600a500b4008900ab00cd00ef000100230045006700fe00dc00ba00980076005400320010#512
#guard gives (.e5op (.vextracti32x4 h20 h16 3)) "vextracti32x4 xmm20, zmm16, 3"
  [0x62, 0xa3, 0x7d, 0x48, 0x39, 0xc4, 0x03] h20 0xbadf00dfeedfacedeadbeef00c0ffee#512
#guard gives (.e5op (.vextracti32x4 h20 h16 6)) "vextracti32x4 xmm20, zmm16, 6"
  [0x62, 0xa3, 0x7d, 0x48, 0x39, 0xc4, 0x06] h20 0x8899aabbccddeeff0011223344556677#512
#guard gives (.e5op (.vextracti64x4 h20 h16 1)) "vextracti64x4 ymm20, zmm16, 1"
  [0x62, 0xa3, 0xfd, 0x48, 0x3b, 0xc4, 0x01] h20 0xbadf00dfeedfacedeadbeef00c0ffee8899aabbccddeeff0011223344556677#512
#guard gives (.e5op (.vextracti64x4 h20 h16 2)) "vextracti64x4 ymm20, zmm16, 2"
  [0x62, 0xa3, 0xfd, 0x48, 0x3b, 0xc4, 0x02] h20 0xf1e2d3c4b5a6978c3d2e1f08796a5b489abcdef01234567fedcba9876543210#512
#guard gives (.eop (.vextracti32x4 h20 h16 1)) "vextracti32x4 xmm20, ymm16, 1"
  [0x62, 0xa3, 0x7d, 0x28, 0x39, 0xc4, 0x01] h20 0xf1e2d3c4b5a6978c3d2e1f08796a5b4#512
#guard gives (.eop (.vextracti32x4 h20 h16 2)) "vextracti32x4 xmm20, ymm16, 2"
  [0x62, 0xa3, 0x7d, 0x28, 0x39, 0xc4, 0x02] h20 0x89abcdef01234567fedcba9876543210#512
#guard gives (.e5op (.vgf2p8affineqb h20 h16 h17 0x63)) "vgf2p8affineqb zmm20, zmm16, zmm17, 99"
  [0x62, 0xa3, 0xfd, 0x40, 0xce, 0xe1, 0x63] h20
  0x6c6c636c6c9c636c6caf9350636c63639c63639c639c9c6363639c9c93936c6c0af50af50af50af552bd41aec42bd7387c7c7c7c6c6c6c6c4dbded1dcc3c6c9c#512
#guard gives (.e5op (.vgf2p8affineqb (.lo .xmm5) h17 (.lo .xmm0) 0)) "vgf2p8affineqb zmm5, zmm17, zmm0, 0"
  [0x62, 0xf3, 0xf5, 0x40, 0xce, 0xe8, 0x00] (.lo .xmm5)
  0xbbbbbbbb20202020292923230c0c06066969696969696969cccccccc3c3c3c3c55aaaa55aa5555aa99965aaac355aa5affffffff0f000000f0ffffffaa99aa96#512
#guard gives (.e5op (.vpbroadcastr .b h20 .rax)) "vpbroadcastb zmm20, eax" [0x62, 0xe2, 0x7d, 0x48, 0x7a, 0xe0] h20
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0#512
#guard gives (.e5op (.vpbroadcastr .w h20 .r9)) "vpbroadcastw zmm20, r9d" [0x62, 0xc2, 0x7d, 0x48, 0x7b, 0xe1] h20
  0x32813281328132813281328132813281328132813281328132813281328132813281328132813281328132813281328132813281328132813281328132813281#512
#guard gives (.e5op (.vpbroadcastr .d h20 .rax)) "vpbroadcastd zmm20, eax" [0x62, 0xe2, 0x7d, 0x48, 0x7c, 0xe0] h20
  0x9abcdef09abcdef09abcdef09abcdef09abcdef09abcdef09abcdef09abcdef09abcdef09abcdef09abcdef09abcdef09abcdef09abcdef09abcdef09abcdef0#512
#guard gives (.e5op (.vpbroadcastr .q h20 .r9)) "vpbroadcastq zmm20, r9" [0x62, 0xc2, 0xfd, 0x48, 0x7c, 0xe1] h20
  0xfedcba9876543281fedcba9876543281fedcba9876543281fedcba9876543281fedcba9876543281fedcba9876543281fedcba9876543281fedcba9876543281#512

-- The `EVEX.256` and `EVEX.128` forms do to their lanes what the `EVEX.512`
-- form does, and zero the rest.
#guard [EBinOp.vpaddq, .vpsubq, .vpxorq, .vpandq, .vporq, .vpshufb, .vpaddb, .vpaddw, .vpsubb, .vpsubusb,
    .vpandd, .vpandnd, .vpxord, .vpord, .vpmaxud, .vpmaxub, .vpsadbw, .vpmaddubsw, .vpmaddwd].all fun op =>
  let v := z5 ((E5Op.bin op h20 h16 h17).exec sN) h20
  z5 ((EOp.bin op h20 h16 h17).exec sN) h20 == (v.setWidth 256).setWidth 512 &&
    z5 ((EOp.xbin op h20 h16 h17).exec sN) h20 == (v.setWidth 128).setWidth 512
#guard [ZShiftOp.vpsllq, .vpsrlq, .vpslld, .vpsrld, .vpsrad, .vpsllw, .vpsrlw].all fun op =>
  let v := z5 ((E5Op.shift op h20 h16 3).exec sN) h20
  z5 ((EOp.shift op h20 h16 3).exec sN) h20 == (v.setWidth 256).setWidth 512 &&
    z5 ((EOp.xshift op h20 h16 3).exec sN) h20 == (v.setWidth 128).setWidth 512

-- Bytes and words need AVX512BW, doublewords and quadwords AVX512F, and the
-- 256-bit and 128-bit forms AVX512VL as well.
#guard [EBinOp.vpaddb, .vpaddw, .vpsubb, .vpsubusb, .vpmaxub, .vpsadbw, .vpmaddubsw, .vpmaddwd].all fun op =>
  isa.requires (.e5op (.bin op h20 h16 h17)) == ["avx512bw", "avx512f"] &&
    isa.requires (.eop (.bin op h20 h16 h17)) == ["avx512bw", "avx512vl"] &&
    isa.requires (.eop (.xbin op h20 h16 h17)) == ["avx512bw", "avx512vl"]
#guard [EBinOp.vpandd, .vpandnd, .vpxord, .vpord, .vpmaxud].all fun op =>
  isa.requires (.e5op (.bin op h20 h16 h17)) == ["avx512f"] &&
    isa.requires (.eop (.bin op h20 h16 h17)) == ["avx512f", "avx512vl"] &&
    isa.requires (.eop (.xbin op h20 h16 h17)) == ["avx512f", "avx512vl"]
#guard [ZShiftOp.vpsllw, .vpsrlw].all fun op =>
  isa.requires (.e5op (.shift op h20 h16 3)) == ["avx512bw", "avx512f"] &&
    isa.requires (.eop (.shift op h20 h16 3)) == ["avx512bw", "avx512vl"] &&
    isa.requires (.eop (.xshift op h20 h16 3)) == ["avx512bw", "avx512vl"]
#guard [E5Op.vpmovzxbw h20 h16, .vpbroadcastr .b h20 .rax, .vpbroadcastr .w h20 .rax].all fun op =>
  isa.requires (.e5op op) == ["avx512bw", "avx512f"]
#guard [E5Op.vvar .vpsllvd h20 h16 h19, .vvar .vpsrlvq h20 h16 h19, .valignd h20 h16 h17 3, .valignq h20 h16 h17 5,
    .vpternlogd h20 h16 h17 1, .vpermd h20 h19 h16, .vpermi2d h19 h16 h17, .vprolvq h20 h16 h19, .vpermqv h20 h19 h16,
    .vpermi2q h19 h16 h17, .vpmovzxbd h20 h16,
    .vextracti32x4 h20 h16 3, .vextracti64x4 h20 h16 1, .vpbroadcastr .d h20 .rax, .vpbroadcastr .q h20 .rax].all
  fun op => isa.requires (.e5op op) == ["avx512f"]
#guard isa.requires (.e5op (.vgf2p8affineqb h20 h16 h17 0)) == ["gfni", "avx512f"]
#guard [EOp.xternlogd h20 h16 h17 1, .vextracti32x4 h20 h16 1].all fun op =>
  isa.requires (.eop op) == ["avx512f", "avx512vl"]

/-! ## The opmask instructions, the masked forms, and the memory forms beside them

Each expected value was computed on an Intel Xeon 6975P-C (Granite Rapids) by
the encoding itself, from the inputs of `sM`, with every other register the
state has compared too, and the bytes of each encoding are LLVM's for the
printed text (LLVM 23), as above. -/

def h21 : VReg := .hi .xmm21
def h22 : VReg := .hi .xmm22

/-- The 64 bytes at `rdi` in `sK`, some of them changed. -/
def P : BitVec 512 :=
  0x260123b7936dc823fe26b48e6ac520fb29b18d67c21df82cae8864bf1af52fab8761bc17f232a8825eb914ef35a5815bb611ec38a27c58b30ee93b9f7b55b00b#512
/-- `A`, with the same bytes changed. -/
def Q : BitVec 512 :=
  0x0bad0f0dffed7acede52beee0040ffee7799abbb4cddee00001022b3445599770e1ead3c4ba56979c352e1f07896a4b409abcd10012245e7fedc45987754b210#512

/-- `sN`, with inputs for the opmask, masked and memory forms: 64 KiB of memory
at `0x10000000`, writable, whose byte `i` is `37 * i + 11`; `rdi` 256 bytes
into it and `rbx` 8 bytes below it; `P` in `zmm21` and `Q` in `zmm22`; and
masks in `k1`–`k6`. -/
def sM : State :=
  { sN with
    gpr := fun r => match r with
      | .rdi => 0x10000100 | .rbx => 0x0ffffff8 | .rcx => 0x1122334480000000 | .rdx => 0xffffffff00000001
      | .r8 => 0x5500000000 | _ => sN.gpr r
    cf := some true, zf := some false, sf := some true, of := some true
    ymmH := fun r => if r = .xmm21 then P.extractLsb' 0 256 else if r = .xmm22 then Q.extractLsb' 0 256 else sN.ymmH r
    zmmHiH := fun r =>
      if r = .xmm21 then P.extractLsb' 256 256 else if r = .xmm22 then Q.extractLsb' 256 256 else sN.zmmHiH r
    kreg := fun k => match k with
      | .k1 => 0xa5c30ff08001f35a | .k2 => 0x0123456789abcdef | .k3 => 0x5a3cf00f7ffe0ca5
      | .k5 => 0x5555555555555555 | .k6 => 0x8400 | _ => 0
    mem := fun a => BitVec.ofNat 8 ((a - 0x10000000).toNat * 37 + 11)
    rd := [], wr := [⟨0x10000000, 65536⟩] }

/-- What an instruction changes: at most one register of each kind, the 64
bytes at an address, and the flags CF, ZF, SF and OF, here those of `sM`. -/
structure Changes where
  z : Option (VReg × BitVec 512) := none
  g : Option (Reg × BitVec 64) := none
  k : Option (KReg × BitVec 64) := none
  m : Option (Addr × BitVec 512) := none
  fl : List Bool := [true, false, true, true]

/-- Whether `i` prints as `asm`, encodes as `code`, and from `sM` changes `c`
and nothing else of the registers and of the 256 bytes around `rdi` and
around the start of the memory. -/
def givesK (i : Instr) (asm : String) (code : List Nat) (c : Changes) : Bool :=
  i.asm == [asm] && i.encode == some [code] && (exec i sM).any fun t =>
    allVRegs.all (fun r => z5 t r == (c.z.toList.lookup r).getD (z5 sM r)) &&
    allRegs.all (fun r => t.gpr r == (c.g.toList.lookup r).getD (sM.gpr r)) &&
    allKRegs.all (fun k => t.kreg k == (c.k.toList.lookup k).getD (sM.kreg k)) &&
    [0x10000080, 0x0fffff80].all (fun b : Addr => (List.range 256).all fun n =>
      let a := b + BitVec.ofNat 64 n
      t.mem a == match c.m with
        | some (d, v) => if (a - d).toNat < 64 then v.extractLsb' (8 * (a - d).toNat) 8 else sM.mem a
        | none => sM.mem a) &&
    [t.cf, t.zf, t.sf, t.of] == c.fl.map some && t.mxcsr == 0x1F80

#guard givesK (.kop (.kmovq .k7 .r9)) "kmovq k7, r9" [0xc4, 0xc1, 0xfb, 0x92, 0xf9]
  { k := some (.k7, 0xfedcba9876543281) }
#guard givesK (.kop (.knotq .k7 .k1)) "knotq k7, k1" [0xc4, 0xe1, 0xf8, 0x44, 0xf9]
  { k := some (.k7, 0x5a3cf00f7ffe0ca5) }
#guard givesK (.kop (.kshiftrq .k7 .k1 16)) "kshiftrq k7, k1, 16" [0xc4, 0xe3, 0xf9, 0x31, 0xf9, 0x10]
  { k := some (.k7, 0xa5c30ff08001) }
#guard givesK (.kop (.kshiftrq .k7 .k1 63)) "kshiftrq k7, k1, 63" [0xc4, 0xe3, 0xf9, 0x31, 0xf9, 0x3f]
  { k := some (.k7, 0x1) }
#guard givesK (.kop (.kshiftrq .k7 .k1 64)) "kshiftrq k7, k1, 64" [0xc4, 0xe3, 0xf9, 0x31, 0xf9, 0x40] {  }
#guard givesK (.kop (.kbin .kandnq .k7 .k1 .k2)) "kandnq k7, k1, k2" [0xc4, 0xe1, 0xf4, 0x42, 0xfa]
  { k := some (.k7, 0x20400709aa0ca5) }
#guard givesK (.kop (.kbin .korq .k7 .k1 .k2)) "korq k7, k1, k2" [0xc4, 0xe1, 0xf4, 0x45, 0xfa]
  { k := some (.k7, 0xa5e34ff789abffff) }
#guard givesK (.kop (.kbin .kxorq .k7 .k1 .k2)) "kxorq k7, k1, k2" [0xc4, 0xe1, 0xf4, 0x47, 0xfa]
  { k := some (.k7, 0xa4e04a9709aa3eb5) }
#guard givesK (.kortestq .k1 .k2) "kortestq k1, k2" [0xc4, 0xe1, 0xf8, 0x98, 0xca]
  { fl := [false, false, false, false] }
#guard givesK (.kortestq .k1 .k3) "kortestq k1, k3" [0xc4, 0xe1, 0xf8, 0x98, 0xcb]
  { fl := [true, false, false, false] }
#guard givesK (.kortestq .k4 .k4) "kortestq k4, k4" [0xc4, 0xe1, 0xf8, 0x98, 0xe4]
  { fl := [false, true, false, false] }
#guard givesK (.kortestq .k1 .k4) "kortestq k1, k4" [0xc4, 0xe1, 0xf8, 0x98, 0xcc]
  { fl := [false, false, false, false] }
#guard givesK (.kmovqR .r11 .k1) "kmovq r11, k1" [0xc4, 0x61, 0xfb, 0x93, 0xd9]
  { g := some (.r11, 0xa5c30ff08001f35a) }
#guard givesK (.kop (.vpmovb2m .k7 h16)) "vpmovb2m k7, zmm16" [0x62, 0xb2, 0x7e, 0x48, 0x29, 0xf8]
  { k := some (.k7, 0x6ff7ff0000fff0f0) }
#guard givesK (.kop (.cmp .vptestmb .k7 .k0 h16 h22)) "vptestmb k7, zmm16, zmm22" [0x62, 0xb2, 0x7d, 0x40, 0x26, 0xfe]
  { k := some (.k7, 0xdfb77e7dfbf7efdf) }
#guard givesK (.kop (.cmp .vptestmb .k7 .k1 h16 h22)) "vptestmb k7 {k1}, zmm16, zmm22"
  [0x62, 0xb2, 0x7d, 0x41, 0x26, 0xfe] { k := some (.k7, 0x85830e708001e35a) }
#guard givesK (.kop (.cmp .vptestnmb .k7 .k0 h16 h22)) "vptestnmb k7, zmm16, zmm22"
  [0x62, 0xb2, 0x7e, 0x40, 0x26, 0xfe] { k := some (.k7, 0x2048818204081020) }
#guard givesK (.kop (.cmp .vptestnmb .k7 .k1 h16 h22)) "vptestnmb k7 {k1}, zmm16, zmm22"
  [0x62, 0xb2, 0x7e, 0x41, 0x26, 0xfe] { k := some (.k7, 0x2040018000001000) }
#guard givesK (.kop (.cmp .vpcmpeqb .k7 .k0 h16 h22)) "vpcmpeqb k7, zmm16, zmm22" [0x62, 0xb1, 0x7d, 0x40, 0x74, 0xfe]
  { k := some (.k7, 0xd5ab56ad5ab56ad5) }
#guard givesK (.kop (.cmp .vpcmpeqb .k7 .k1 h16 h22)) "vpcmpeqb k7 {k1}, zmm16, zmm22"
  [0x62, 0xb1, 0x7d, 0x41, 0x74, 0xfe] { k := some (.k7, 0x858306a000016250) }
#guard givesK (.kop (.cmp .vpcmpubNlt .k7 .k0 h16 h22)) "vpcmpub k7, zmm16, zmm22, 5"
  [0x62, 0xb3, 0x7d, 0x40, 0x3e, 0xfe, 0x05] { k := some (.k7, 0xf7ffdfeddafffef5) }
#guard givesK (.kop (.cmp .vpcmpubNlt .k7 .k1 h16 h22)) "vpcmpub k7 {k1}, zmm16, zmm22, 5"
  [0x62, 0xb3, 0x7d, 0x41, 0x3e, 0xfe, 0x05] { k := some (.k7, 0xa5c30fe08001f250) }
#guard givesK (.kop (.cmp .vpcmpubNle .k7 .k0 h16 h22)) "vpcmpub k7, zmm16, zmm22, 6"
  [0x62, 0xb3, 0x7d, 0x40, 0x3e, 0xfe, 0x06] { k := some (.k7, 0x22548940804a9420) }
#guard givesK (.kop (.cmp .vpcmpubNle .k7 .k1 h16 h22)) "vpcmpub k7 {k1}, zmm16, zmm22, 6"
  [0x62, 0xb3, 0x7d, 0x41, 0x3e, 0xfe, 0x06] { k := some (.k7, 0x2040094080009000) }
#guard givesK (.kcmpLoad .vptestmb .k7 .k0 h21 { base := .rdi }) "vptestmb k7, zmm21, ZMMWORD PTR [rdi]"
  [0x62, 0xf2, 0x55, 0x40, 0x26, 0x3f] { k := some (.k7, 0xdfbf7efdfbf7efdf) }
#guard givesK (.kcmpLoad .vptestmb .k7 .k1 h21 { base := .rdi }) "vptestmb k7 {k1}, zmm21, ZMMWORD PTR [rdi]"
  [0x62, 0xf2, 0x55, 0x41, 0x26, 0x3f] { k := some (.k7, 0x85830ef08001e35a) }
#guard givesK (.kcmpLoad .vptestnmb .k7 .k0 h21 { base := .rdi }) "vptestnmb k7, zmm21, ZMMWORD PTR [rdi]"
  [0x62, 0xf2, 0x56, 0x40, 0x26, 0x3f] { k := some (.k7, 0x2040810204081020) }
#guard givesK (.kcmpLoad .vptestnmb .k7 .k1 h21 { base := .rdi }) "vptestnmb k7 {k1}, zmm21, ZMMWORD PTR [rdi]"
  [0x62, 0xf2, 0x56, 0x41, 0x26, 0x3f] { k := some (.k7, 0x2040010000001000) }
#guard givesK (.kcmpLoad .vpcmpeqb .k7 .k0 h21 { base := .rdi }) "vpcmpeqb k7, zmm21, ZMMWORD PTR [rdi]"
  [0x62, 0xf1, 0x55, 0x40, 0x74, 0x3f] { k := some (.k7, 0xd5ab56ad5ab56ad5) }
#guard givesK (.kcmpLoad .vpcmpeqb .k7 .k1 h21 { base := .rdi }) "vpcmpeqb k7 {k1}, zmm21, ZMMWORD PTR [rdi]"
  [0x62, 0xf1, 0x55, 0x41, 0x74, 0x3f] { k := some (.k7, 0x858306a000016250) }
#guard givesK (.kcmpLoad .vpcmpubNlt .k7 .k0 h21 { base := .rdi }) "vpcmpub k7, zmm21, ZMMWORD PTR [rdi], 5"
  [0x62, 0xf3, 0x55, 0x40, 0x3e, 0x3f, 0x05] { k := some (.k7, 0xdfaf7ebdfaf7ebdf) }
#guard givesK (.kcmpLoad .vpcmpubNlt .k7 .k1 h21 { base := .rdi }) "vpcmpub k7 {k1}, zmm21, ZMMWORD PTR [rdi], 5"
  [0x62, 0xf3, 0x55, 0x41, 0x3e, 0x3f, 0x05] { k := some (.k7, 0x85830eb08001e35a) }
#guard givesK (.kcmpLoad .vpcmpubNle .k7 .k0 h21 { base := .rdi }) "vpcmpub k7, zmm21, ZMMWORD PTR [rdi], 6"
  [0x62, 0xf3, 0x55, 0x40, 0x3e, 0x3f, 0x06] { k := some (.k7, 0xa042810a042810a) }
#guard givesK (.kcmpLoad .vpcmpubNle .k7 .k1 h21 { base := .rdi }) "vpcmpub k7 {k1}, zmm21, ZMMWORD PTR [rdi], 6"
  [0x62, 0xf3, 0x55, 0x41, 0x3e, 0x3f, 0x06] { k := some (.k7, 0x8108000810a) }
#guard givesK (.ekop (.bin .vpaddb h16 h17) h19 .k1 false) "vpaddb zmm19 {k1}, zmm16, zmm17"
  [0x62, 0xa1, 0x7d, 0x41, 0xfc, 0xd9]
  { z := some (h19, 0x1a00ff0000dd00be33020001ffffcbba00000000808284861368bd1200000040100000000000003f000000000000007288aaccee0000456700db009788008805) }
#guard givesK (.ekop (.bin .vpaddb h16 h17) h19 .k1 true) "vpaddb zmm19 {k1}{z}, zmm16, zmm17"
  [0x62, 0xa1, 0x7d, 0xc1, 0xfc, 0xd9]
  { z := some (h19, 0x1a00ff0000dd00be330200000000cbba00000000808284861368bd12000000001000000000000000000000000000007288aaccee0000456700db009788008800) }
#guard givesK (.ekop (.bin .vpaddw h16 h17) h19 .k1 false) "vpaddw zmm19 {k1}, zmm16, zmm17"
  [0x62, 0xa1, 0x7d, 0x41, 0xfd, 0xd9]
  { z := some (h19, 0x1abc00000000001100000001ffffffff000000000000000d0000000000001357104172a3d505376700000000529460720000cdee000045677edb000088880005) }
#guard givesK (.ekop (.bin .vpaddw h16 h17) h19 .k1 true) "vpaddw zmm19 {k1}{z}, zmm16, zmm17"
  [0x62, 0xa1, 0x7d, 0xc1, 0xfd, 0xd9]
  { z := some (h19, 0x1abc000000000000000000000000000000000000000000000000000000001357104172a3d505376700000000529460720000cdee000045677edb000088880000) }
#guard givesK (.ekop (.bin .vpaddq h16 h17) h19 .k1 false) "vpaddq zmm19 {k1}, zmm16, zmm17"
  [0x62, 0xa1, 0xfd, 0x41, 0xd4, 0xd9]
  { z := some (h19, 0x113403699933f4ccba000000000000000d1368be1268be1357104172a3d5063767000000000000002089abcdee812345670000000000000005) }
#guard givesK (.ekop (.bin .vpaddq h16 h17) h19 .k1 true) "vpaddq zmm19 {k1}{z}, zmm16, zmm17"
  [0x62, 0xa1, 0xfd, 0xc1, 0xd4, 0xd9]
  { z := some (h19, 0x3403699933f4ccba00000000000000001368be1268be1357104172a3d5063767000000000000000089abcdee812345670000000000000000) }
#guard givesK (.ekop (.vmovdqa32 h17) h19 .k1 false) "vmovdqa32 zmm19 {k1}, zmm17"
  [0x62, 0xa1, 0x7d, 0x49, 0x6f, 0xd9]
  { z := some (h19, 0xf0f0f0ff0f0f0f05555aaaa3333cccc000000000000000d13579bdf2468ace00000000089abcdef00000000cafebabeffffffff0000001f7fffffff00000005) }
#guard givesK (.ekop (.vmovdqa32 h17) h19 .k1 true) "vmovdqa32 zmm19 {k1}{z}, zmm17"
  [0x62, 0xa1, 0x7d, 0xc9, 0x6f, 0xd9]
  { z := some (h19, 0xf0f0f0ff0f0f0f05555aaaa3333cccc000000000000000013579bdf2468ace00000000089abcdef00000000cafebabeffffffff000000007fffffff00000000) }
#guard givesK (.ekop (.vmovdqu8 h17) h19 .k1 false) "vmovdqu8 zmm19 {k1}, zmm17" [0x62, 0xa1, 0x7f, 0x49, 0x6f, 0xd9]
  { z := some (h19, 0xf000f0000f000f055550001ffffcccc00000000b4a5968713579bdf00000040010000000000003f00000000000000beffffffff0000000000ff00ff12005605) }
#guard givesK (.ekop (.vmovdqu8 h17) h19 .k1 true) "vmovdqu8 zmm19 {k1}{z}, zmm17"
  [0x62, 0xa1, 0x7f, 0xc9, 0x6f, 0xd9]
  { z := some (h19, 0xf000f0000f000f0555500000000cccc00000000b4a5968713579bdf00000000010000000000000000000000000000beffffffff0000000000ff00ff12005600) }
#guard givesK (.ekop (.vpblendmb h16 h17) h19 .k1 false) "vpblendmb zmm19 {k1}, zmm16, zmm17"
  [0x62, 0xa2, 0x7d, 0x41, 0x66, 0xd9]
  { z := some (h19, 0xfad0f0dfef0faf05555beef00c0cccc8899aabbb4a5968713579bdf44556677011e2d3c4b5a6978c3d2e1f08796a5beffffffff01230000feffbaff12545610) }
#guard givesK (.ekop (.vpblendmb h16 h17) h19 .k1 true) "vpblendmb zmm19 {k1}{z}, zmm16, zmm17"
  [0x62, 0xa2, 0x7d, 0xc1, 0x66, 0xd9]
  { z := some (h19, 0xf000f0000f000f0555500000000cccc00000000b4a5968713579bdf00000000010000000000000000000000000000beffffffff0000000000ff00ff12005600) }
#guard givesK (.ekop (.vpblendmq h16 h17) h20 .k1 false) "vpblendmq zmm20 {k1}, zmm16, zmm17"
  [0x62, 0xa2, 0xfd, 0x41, 0x64, 0xe1]
  { z := some (h20, 0x0badf00dfeedface5555aaaa3333cccc8899aabbccddeeff13579bdf2468ace00123456789abcdefc3d2e1f08796a5b4ffffffff80000000fedcba9876543210) }
#guard givesK (.ekop (.vpblendmq h16 h17) h20 .k1 true) "vpblendmq zmm20 {k1}{z}, zmm16, zmm17"
  [0x62, 0xa2, 0xfd, 0xc1, 0x64, 0xe1]
  { z := some (h20, 0x00000000000000005555aaaa3333cccc000000000000000013579bdf2468ace00123456789abcdef0000000000000000ffffffff800000000000000000000000) }
#guard givesK (.emem .vmovdqu32 h20 { base := .rdi }) "vmovdqu32 zmm20, ZMMWORD PTR [rdi]"
  [0x62, 0xe1, 0x7e, 0x48, 0x6f, 0x27]
  { z := some (h20, 0x2601dcb7926d4823fed9b48f6a4520fbd6b18c67421df8d3ae89643f1af5d0ab86613c17f2cda8835e3914efcaa5805b3611ecc7a27d58330ee9c49f7a55300b) }
#guard givesK (.emem .vmovdqa64 h20 { base := .rdi }) "vmovdqa64 zmm20, ZMMWORD PTR [rdi]"
  [0x62, 0xe1, 0xfd, 0x48, 0x6f, 0x27]
  { z := some (h20, 0x2601dcb7926d4823fed9b48f6a4520fbd6b18c67421df8d3ae89643f1af5d0ab86613c17f2cda8835e3914efcaa5805b3611ecc7a27d58330ee9c49f7a55300b) }
#guard givesK (.emem .vbroadcasti32x4 h20 { base := .rdi }) "vbroadcasti32x4 zmm20, XMMWORD PTR [rdi]"
  [0x62, 0xe2, 0x7d, 0x48, 0x5a, 0x27]
  { z := some (h20, 0x3611ecc7a27d58330ee9c49f7a55300b3611ecc7a27d58330ee9c49f7a55300b3611ecc7a27d58330ee9c49f7a55300b3611ecc7a27d58330ee9c49f7a55300b) }
#guard givesK (.emem .vpbroadcastd h20 { base := .rdi }) "vpbroadcastd zmm20, DWORD PTR [rdi]"
  [0x62, 0xe2, 0x7d, 0x48, 0x58, 0x27]
  { z := some (h20, 0x7a55300b7a55300b7a55300b7a55300b7a55300b7a55300b7a55300b7a55300b7a55300b7a55300b7a55300b7a55300b7a55300b7a55300b7a55300b7a55300b) }
#guard givesK (.emem .vpbroadcastq h20 { base := .rdi }) "vpbroadcastq zmm20, QWORD PTR [rdi]"
  [0x62, 0xe2, 0xfd, 0x48, 0x59, 0x27]
  { z := some (h20, 0xee9c49f7a55300b0ee9c49f7a55300b0ee9c49f7a55300b0ee9c49f7a55300b0ee9c49f7a55300b0ee9c49f7a55300b0ee9c49f7a55300b0ee9c49f7a55300b) }
#guard givesK (.emem .vpmovzxbq h20 { base := .rdi }) "vpmovzxbq zmm20, QWORD PTR [rdi]"
  [0x62, 0xe2, 0x7d, 0x48, 0x32, 0x27]
  { z := some (h20, 0xe00000000000000e900000000000000c4000000000000009f000000000000007a00000000000000550000000000000030000000000000000b) }
#guard givesK (.emem .xmovdqu64 h20 { base := .rdi }) "vmovdqu64 xmm20, XMMWORD PTR [rdi]"
  [0x62, 0xe1, 0xfe, 0x08, 0x6f, 0x27] { z := some (h20, 0x3611ecc7a27d58330ee9c49f7a55300b) }
#guard givesK (.emem (.bin .vpsubb h16) h20 { base := .rdi }) "vpsubb zmm20, zmm16, ZMMWORD PTR [rdi]"
  [0x62, 0xe1, 0x7d, 0x40, 0xf8, 0x27]
  { z := some (h20, 0xe5ac14566c80b2abe0d40a60967bdff3b2e81e548ac0f62c5288bef42a6096cc89bdf125598dc1f56599cd01bdf12559539ae1285fa6ed34f0f3f6f9fcff0205) }
-- `dbin` does to what it loads what its register form does to a register.
#guard [E5DOp.vpaddd, .vpsubd, .vpminud, .vpmuldq, .vpmulld].all fun op =>
  let r := (exec (.emem .vmovdqu32 h17 { base := .rdi }) sM).map fun s => z5 ((E5Op.dbin op h20 h16 h17).exec s) h20
  r.isSome && (exec (.emem (.dbin op h16) h20 { base := .rdi }) sM).map (z5 · h20) == r
#guard Instr.asm (.emem (.dbin .vpaddd h16) h20 { base := .rdi }) == ["vpaddd zmm20, zmm16, ZMMWORD PTR [rdi]"]
#guard Instr.encode (.emem (.dbin .vpaddd h16) h20 { base := .rdi }) == some [[0x62, 0xe1, 0x7d, 0x40, 0xfe, 0x27]]
#guard Instr.asm (.emem (.dbin .vpmuldq h16) h20 { base := .rdi, disp := 64 }) ==
  ["vpmuldq zmm20, zmm16, ZMMWORD PTR [rdi+64]"]
#guard Instr.encode (.emem (.dbin .vpmuldq h16) h20 { base := .rdi, disp := 64 }) ==
  some [[0x62, 0xe2, 0xfd, 0x40, 0x28, 0x67, 0x01]]
#guard givesK (.emem (.xbin .vpsubb h16) h20 { base := .rdi }) "vpsubb xmm20, xmm16, XMMWORD PTR [rdi]"
  [0x62, 0xe1, 0x7d, 0x00, 0xf8, 0x27] { z := some (h20, 0x539ae1285fa6ed34f0f3f6f9fcff0205) }
#guard givesK (.emem (.vpternlogd h16 0xD8) h19 { base := .rdi })
  "vpternlogd zmm19, zmm16, DWORD PTR [rdi]{1to16}, 216" [0x62, 0xe3, 0x7d, 0x50, 0x25, 0x1f, 0xd8]
  { z := some (h19, 0xa0530097a45301a5a05300b85eafffe0811200b4855200f00112003405520430a1420084a50203c42502000021420200801000b000100177a54300872543004) }
#guard givesK (.emem (.vprolvq h16) h20 { base := .rdi }) "vprolvq zmm20, zmm16, ZMMWORD PTR [rdi]"
  [0x62, 0xe2, 0xfd, 0x40, 0x15, 0x27]
  { z := some (h20, 0xf76fd6705d6f806f76f56df7780607ff55de66ef77fc44cdab33b80089119a2278f169e25ad34bc0843cb52da61e970f2b3c4d5e6f78091ae5d4c3b2a19087f6) }
#guard isa.requires (.emem (.vprolvq h16) h20 { base := .rdi }) == ["avx512f"]
#guard givesK (.emem (.xternlogd h16 0xD8) h19 { base := .rdi }) "vpternlogd xmm19, xmm16, DWORD PTR [rdi]{1to4}, 216"
  [0x62, 0xe3, 0x7d, 0x10, 0x25, 0x1f, 0xd8] { z := some (h19, 0x801000b000100177a54300872543004) }
#guard givesK (.evMaskLoad8 true h20 .k1 { base := .rdi }) "vmovdqu8 zmm20 {k1}{z}, ZMMWORD PTR [rdi]"
  [0x62, 0xe1, 0x7f, 0xc9, 0x6f, 0x27]
  { z := some (h20, 0x2600dc00006d0023fed90000000020fb00000000421df8d3ae89643f000000008600000000000000000000000000005b3611ecc70000583300e9009f7a003000) }
#guard (exec (.evMaskLoad8 true h20 .k1 { base := .rbx }) sM).isNone
#guard givesK (.evMaskLoad8 true h20 .k6 { base := .rbx }) "vmovdqu8 zmm20 {k6}{z}, ZMMWORD PTR [rbx]"
  [0x62, 0xe1, 0x7f, 0xce, 0x6f, 0x23] { z := some (h20, 0xe000000005500000000000000000000) }
#guard givesK (.evMaskLoad8 false h20 .k1 { base := .rdi }) "vmovdqu8 xmm20 {k1}{z}, XMMWORD PTR [rdi]"
  [0x62, 0xe1, 0x7f, 0x89, 0x6f, 0x27] { z := some (h20, 0x3611ecc70000583300e9009f7a003000) }
#guard (exec (.evMaskLoad8 false h20 .k1 { base := .rbx }) sM).isNone
#guard givesK (.evMaskLoad8 false h20 .k6 { base := .rbx }) "vmovdqu8 xmm20 {k6}{z}, XMMWORD PTR [rbx]"
  [0x62, 0xe1, 0x7f, 0x8e, 0x6f, 0x23] { z := some (h20, 0xe000000005500000000000000000000) }
#guard givesK (.evMaskStore8 { base := .rdi } .k1 h16) "vmovdqu8 ZMMWORD PTR [rdi] {k1}, zmm16"
  [0x62, 0xe1, 0x7f, 0x49, 0x7f, 0x07]
  { m := some (0x10000100, 0xb01f0b792ed48cedeadb48f6a45ffeed6b18c67ccddeeff001122331af5d0ab0f613c17f2cda8835e3914efcaa580b489abcdefa27d45670edcc4987655320b) }
#guard givesK (.evMaskStore8 { base := .rbx } .k6 h16) "vmovdqu8 ZMMWORD PTR [rbx] {k6}, zmm16"
  [0x62, 0xe1, 0x7f, 0x4e, 0x7f, 0x03]
  { m := some (0xffffff8, 0xfed9b48f6a4520fbd6b18c67421df8d3ae89643f1af5d0ab86613c17f2cda8835e3914efcaa5805b3611ecc7a27d583389e9c49f7a23300be6c19c77522d08e3) }
#guard givesK (.e5Store32 { base := .rdi } h17) "vmovdqu32 ZMMWORD PTR [rdi], zmm17"
  [0x62, 0xe1, 0x7e, 0x48, 0x7f, 0x0f]
  { m := some (0x10000100, 0xf0f0f0ff0f0f0f05555aaaa3333ccccf0e1d2c3b4a5968713579bdf2468ace00123456789abcdefdeadbeefcafebabeffffffff800000007fffffff12345678) }
#guard givesK (.evStore128 { base := .rdi } h17) "vmovdqu64 XMMWORD PTR [rdi], xmm17"
  [0x62, 0xe1, 0xfe, 0x08, 0x7f, 0x0f]
  { m := some (0x10000100, 0x2601dcb7926d4823fed9b48f6a4520fbd6b18c67421df8d3ae89643f1af5d0ab86613c17f2cda8835e3914efcaa5805bffffffff800000007fffffff12345678) }
#guard givesK (.kmovqLoad .k7 { base := .rdi }) "kmovq k7, QWORD PTR [rdi]" [0xc4, 0xe1, 0xf8, 0x90, 0x3f]
  { k := some (.k7, 0xee9c49f7a55300b) }
#guard givesK (.kmovqStore { base := .rdi } .k1) "kmovq QWORD PTR [rdi], k1" [0xc4, 0xe1, 0xf8, 0x91, 0x0f]
  { m := some (0x10000100, 0x2601dcb7926d4823fed9b48f6a4520fbd6b18c67421df8d3ae89643f1af5d0ab86613c17f2cda8835e3914efcaa5805b3611ecc7a27d5833a5c30ff08001f35a) }
#guard givesK (.evmovqR .r11 h16) "vmovq r11, xmm16" [0x62, 0xc1, 0xfd, 0x08, 0x7e, 0xc3]
  { g := some (.r11, 0xfedcba9876543210) }
#guard givesK (.neg32 .rax) "neg eax" [0xf7, 0xd8] { g := some (.rax, 0x65432110), fl := [true, false, false, false] }
#guard givesK (.neg32 .rcx) "neg ecx" [0xf7, 0xd9] { g := some (.rcx, 0x80000000) }
#guard givesK (.neg32 .rdx) "neg edx" [0xf7, 0xda] { g := some (.rdx, 0xffffffff), fl := [true, false, true, false] }
#guard givesK (.neg32 .r8) "neg r8d" [0x41, 0xf7, 0xd8] { g := some (.r8, 0x0), fl := [false, true, false, false] }

-- A mask on doublewords: `x ||| x` is `x`.
#guard [false, true].all fun z =>
  let r := (exec (.ekop (.bin .vpord h17 h17) h19 .k1 z) sM).map (z5 · h19)
  r.isSome && r == (exec (.ekop (.vmovdqa32 h17) h19 .k1 z) sM).map (z5 · h19)

-- `vmovdqa64` faults unless its address is a multiple of 64; the others need
-- no alignment. All need their bytes to be readable, or writable.
#guard (exec (.emem .vmovdqa64 h20 { base := .rdi, disp := 32 }) sM).isNone
#guard (exec (.emem .vmovdqu32 h20 { base := .rdi, disp := 13 }) sM).isSome
#guard [Instr.emem .vmovdqu32 h20 { base := .rbx }, .emem .vbroadcasti32x4 h20 { base := .rbx },
    .emem .vpbroadcastd h20 { base := .rbx }, .emem (.bin .vpaddb h16) h20 { base := .rbx },
    .emem (.xbin .vpaddb h16) h20 { base := .rbx }, .kcmpLoad .vpcmpeqb .k7 .k0 h16 { base := .rbx },
    .e5Store32 { base := .rbx } h16, .evStore128 { base := .rbx } h16, .kmovqLoad .k7 { base := .rbx },
    .kmovqStore { base := .rbx } .k1].all fun i => (exec i sM).isNone
-- `k0` as the mask of a compare is no mask; the model does not run the other
-- masked forms with it, as `vpblendmq`.
#guard [Instr.ekop (.vmovdqu8 h16) h20 .k0 true, .evMaskLoad8 true h20 .k0 { base := .rdi },
    .evMaskStore8 { base := .rdi } .k0 h16].all fun i => (exec i sM).isNone

-- An access leaks its address, and a masked one its mask as well: as much of
-- it as the instruction uses. Registers alone leak nothing.
#guard addrs (.emem .vmovdqu32 h20 { base := .rdi, disp := 64 }) sM == [0x10000140]
#guard addrs (.kmovqLoad .k7 { base := .rdi }) sM == [0x10000100] && addrs (.kmovqStore { base := .rdi } .k1) sM == [0x10000100]
#guard addrs (.e5Store32 { base := .rdi } h16) sM == [0x10000100] && addrs (.evStore128 { base := .rdi } h16) sM == [0x10000100]
#guard addrs (.kcmpLoad .vpcmpeqb .k7 .k1 h16 { base := .rdi }) sM == [0x10000100, 0xa5c30ff08001f35a]
#guard addrs (.kcmpLoad .vpcmpeqb .k7 .k0 h16 { base := .rdi }) sM == [0x10000100, 0xffffffffffffffff]
#guard addrs (.evMaskLoad8 true h20 .k1 { base := .rdi }) sM == [0x10000100, 0xa5c30ff08001f35a]
#guard addrs (.evMaskLoad8 false h20 .k1 { base := .rdi }) sM == [0x10000100, 0xf35a]
#guard addrs (.evMaskStore8 { base := .rdi } .k1 h16) sM == [0x10000100, 0xa5c30ff08001f35a]
#guard [Instr.kop (.kmovq .k7 .rax), .kop (.cmp .vpcmpeqb .k7 .k1 h16 h17), .kortestq .k1 .k2, .kmovqR .r11 .k1,
    .ekop (.vmovdqu8 h16) h20 .k1 true, .evmovqR .r11 h16, .neg32 .rax].all fun i => addrs i sM == []

#guard [Instr.kop (.kmovq .k7 .rax), .kop (.knotq .k7 .k1), .kop (.kshiftrq .k7 .k1 1), .kop (.kbin .korq .k7 .k1 .k2),
    .kop (.vpmovb2m .k7 h16), .kop (.cmp .vptestmb .k7 .k0 h16 h17), .kortestq .k1 .k2, .kmovqR .r11 .k1,
    .kmovqLoad .k7 { base := .rdi }, .kmovqStore { base := .rdi } .k1, .kcmpLoad .vpcmpeqb .k7 .k1 h16 { base := .rdi },
    .ekop (.vmovdqu8 h16) h20 .k1 true, .ekop (.vpblendmb h16 h17) h20 .k1 false, .ekop (.bin .vpaddw h16 h17) h20 .k1 true,
    .emem (.bin .vpaddb h16) h20 { base := .rdi }, .evMaskLoad8 true h20 .k1 { base := .rdi },
    .evMaskStore8 { base := .rdi } .k1 h16].all fun i => isa.requires i == ["avx512bw", "avx512f"]
#guard [Instr.ekop (.vmovdqa32 h16) h20 .k1 true, .ekop (.vpblendmq h16 h17) h20 .k1 true, .ekop (.bin .vpandd h16 h17) h20 .k1 true, .emem .vmovdqu32 h20 { base := .rdi },
    .emem .vmovdqa64 h20 { base := .rdi }, .emem .vbroadcasti32x4 h20 { base := .rdi }, .emem .vpbroadcastd h20 { base := .rdi },
    .emem .vpbroadcastq h20 { base := .rdi }, .emem .vpmovzxbq h20 { base := .rdi }, .emem (.bin .vpaddq h16) h20 { base := .rdi },
    .emem (.dbin .vpaddd h16) h20 { base := .rdi }, .emem (.vpternlogd h16 1) h20 { base := .rdi }, .e5Store32 { base := .rdi } h16, .evmovqR .r11 h16].all
  fun i => isa.requires i == ["avx512f"]
#guard [Instr.emem (.xbin .vpaddb h16) h20 { base := .rdi }, .evMaskLoad8 false h20 .k1 { base := .rdi }].all
  fun i => isa.requires i == ["avx512bw", "avx512vl"]
#guard [Instr.emem .xmovdqu64 h20 { base := .rdi }, .emem (.xbin .vpaddq h16) h20 { base := .rdi },
    .emem (.xternlogd h16 1) h20 { base := .rdi }, .evStore128 { base := .rdi } h16].all
  fun i => isa.requires i == ["avx512f", "avx512vl"]
#guard isa.requires (.neg32 .rax) == []

end VG.Test.Avx512
