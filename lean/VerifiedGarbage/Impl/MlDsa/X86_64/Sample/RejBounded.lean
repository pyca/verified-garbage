module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Common
public import VerifiedGarbage.Impl.MlKem.X86_64.Cbd
public import VerifiedGarbage.Impl.MlKem.X86_64.Sample4

/-!
# ML-DSA on x86-64: `vg_mldsa_rej_bounded_poly`

`rejBoundedShort(seed = rdi, eta = esi, a = rdx, scratch = rcx, ready = r8d)
-> eax` (see `Common.lean` for the layout) squeezes 272 bytes of SHAKE256 of
the 66 bytes of the seed (2 blocks) to `scratch + 840`, unless `ready` says
that they and the Keccak state are there (`Streams.lean`), and samples from
them in two steps, neither of which branches on a half-byte:

1. `rbLoop` copies the half-bytes that `CoeffFromHalfByte` accepts (`b < 15`
   for `η = 2`, `b < 9` for `η = 4`), each to a word of the list at
   `r9 = scratch + 1384`, in their order. It stores every half-byte at the end
   of the list, `rdi` words long, and then makes the list longer by the carry
   of the comparison with the bound (`rbNib`), so that the next half-byte
   overwrites one that is not accepted. Each iteration takes a few bytes
   (`u`), and the loop ends once there are 256 half-bytes, or no more bytes:
   the list has at most 255 half-bytes before an iteration, and so at most
   263 after it. With AVX2, `rbLoopY` takes 8 bytes at a time, moving the
   accepted half-bytes of each 4 together with `vpshufb`, as ML-KEM's sampler
   does its coefficients (at most 271 half-bytes). With AVX-512, `rbLoopZ`
   takes 16 bytes at a time, compressing with `vpcompressw` the numbers of the
   accepted half-bytes, which are public, and not the half-bytes (at most 287).
2. `rbExpand` makes the first 256 half-bytes `b` coefficients, eight at a time:
   `η - (b mod 5)` or `η - b`, modulo `q`, to the 256 doublewords at `a`. With
   AVX2, `rbExpandY` makes them sixteen at a time, as `rbExpandZ` does with
   AVX-512, from a table of the sixteen coefficients in registers.

If the 272 bytes have fewer than 256 half-bytes to accept, `rbMore` squeezes
272 more of the same stream, to 544 (4 blocks; the least bound of FIPS 204
Appendix C is 481 bytes, the contract's largest 1088), and continues the list
with theirs. Each `η` has its own code (`rbShort η`, chosen by a branch on the
public `η`). It returns whether there are 256 coefficients.

The addresses of the stores and the number of iterations depend only on which
half-bytes are accepted, which the contract lets it leak, not on the
coefficients.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Sample

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_ xb xmov bcast)
open VG.Impl.MlKem.X86_64.Sample4 (vputA vputB)
open VG.Impl.Sha3.X86_64.X4 (vb)

/-- The half-bytes `CoeffFromHalfByte` accepts: those less than this. -/
def rbBound : Nat → BitVec 32
  | 2 => 15
  | _ => 9

/-- Where the accepted half-bytes are kept, in `scratch`. -/
def oNib : Nat := 1384

/-- The half-byte `r` to the end of the list, kept there if it is accepted. -/
def rbNib (η : Nat) (r : Reg) : List Instr :=
  [.store16 { base := .r9, index := some .rdi, scale := 2 } r, .alu32 .cmp r (.imm (rbBound η)), .alu .adc .rdi (.imm 0)]

/-- The low half-byte of byte `k` of the iteration in `rdx`, and the high one in `rax`. -/
def rbLoad (k : Nat) : List Instr :=
  [.movzx8 .rax (at_ .rsi k), .mov32 .rdx (.reg .rax), .alu32 .and .rdx (.imm 15), .shift32 .shr .rax 4]

/-- The two half-bytes of byte `k` of the iteration. -/
def rbByte (η k : Nat) : Prog isa :=
  .seq (.block (rbLoad k)) (.seq (.block (rbNib η .rdx)) (.block (rbNib η .rax)))

/-- The half-bytes of the `n` bytes from byte `k` of the iteration. -/
def rbBytes (η : Nat) : Nat → Nat → Prog isa
  | 0, _ => .block []
  | n + 1, k => .seq (rbByte η k) (rbBytes η n (k + 1))

/-- `u` bytes less, with ZF set if there are 256 half-bytes or no more bytes. -/
def rbEnd (u : Nat) : List Instr :=
  [.alu .sub .rcx (.imm (BitVec.ofNat 32 u)), .alu .cmp .rdi (.imm 256), .alu .sbb .rax (.reg .rax),
    .alu .and .rax (.reg .rcx)]

/-- The step over `u` bytes, with ZF set if there are 256 half-bytes or no more bytes. -/
def rbStepEnd (u : Nat) : List Instr := .alu .add .rsi (.imm (BitVec.ofNat 32 u)) :: rbEnd u

/-- The accepted half-bytes of the `rcx` bytes at `rsi`, until there are 256, `u` bytes at a time. -/
def rbLoop (η u : Nat) : Prog isa := .loop (.seq (rbBytes η u 0) (.block (rbStepEnd u))) .ne

/-- The constants of `rbCandY`, four quadwords each: the `vpshufb` mask that puts
byte `4 l + i` in words `2i` and `2i + 1` of lane `l`, then 15 and 9 in every word;
and those of `rbExpandY`: 2, 4, the low half of `q` and its high half in every word, and
in each lane the `vpshufb` table of `b mod 5`. -/
def rbTblY : List (BitVec 64) :=
  [0x8001800180008000, 0x8003800380028002, 0x8005800580048004, 0x8007800780068006] ++
    List.replicate 4 0x000F000F000F000F ++ List.replicate 4 0x0009000900090009 ++
    List.replicate 4 0x0002000200020002 ++ List.replicate 4 0x0004000400040004 ++
    List.replicate 4 0xE001E001E001E001 ++ List.replicate 4 0x007F007F007F007F ++
    [0x0201000403020100, 0x0004030201000403, 0x0201000403020100, 0x0004030201000403]

def rbTblName : String := "VG_MLDSA_BOUNDED_TBL"

/-- The row of `rbTblY` that has `rbBound η`. -/
def rbRow : Nat → Nat
  | 2 => 32
  | _ => 64

/-- The constants of `rbCandY`, and the address of the table of `vputA` and `vputB`. -/
def rbConstsY (η : Nat) : List Instr :=
  [.leaSym .r11 rbTblName, .vmovdquTbl .xmm8 (at_ .r11 0) rbTblName rbTblY,
    .vmovdquTbl .xmm9 (at_ .r11 32) rbTblName rbTblY, .vmovdquTbl .xmm10 (at_ .r11 (rbRow η)) rbTblName rbTblY,
    .leaSym .r11 Impl.MlKem.X86_64.Sample4.tblName]

/-- The 16 half-bytes of the 8 bytes at `rsi` in the words of `ymm0`, and in `eax` the masks of those
accepted, as `Sample4.vcand` gives them. -/
def rbCandY : List Instr :=
  [.vbroadcasti128 .xmm0 (at_ .rsi 0), vb .vpshufb .xmm0 .xmm0 .xmm8,
    .vop (.vshift .psrlw .l256 .xmm1 .xmm0 4), .vop (.vpblendw .l256 .xmm0 .xmm0 .xmm1 0xAA),
    vb .vpand .xmm0 .xmm0 .xmm9, vb .vpcmpgtw .xmm1 .xmm10 .xmm0, vb .vpacksswb .xmm1 .xmm1 .xmm1,
    .vpmovmskb .l256 .rax .xmm1]

/-- `rbLoop` with AVX2, 8 bytes at a time: an iteration stores the 16 half-bytes' accepted ones at the
end of the list, those of each 4 bytes with eight words (`vputA`, `vputB`). -/
def rbLoopY (η : Nat) : Prog isa :=
  .seq (.block (rbConstsY η)) (.seq
    (.loop (.seq (.block rbCandY) (.seq (.block (vputA .r9)) (.seq (.block (vputB .r9 8)) (.block (rbEnd 8))))) .ne)
    (.block [.vop .vzeroupper]))

/-- The pointers and the count of `rbLoop`, for the 272 bytes at `scratch + off`. -/
def rbArgs (off : Nat) : List Instr :=
  [.mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 off)), .mov .r9 (.reg .rbx),
    .alu .add .r9 (.imm (BitVec.ofNat 32 oNib)), .mov32 .rcx (.imm 272)]

/-- Squeeze 272 more bytes of the same stream, and continue the list. -/
def rbMore (η : Nat) : Prog isa :=
  .seq (.block saveCount) (.seq (squeezeMore .scalar 136 1112 272)
    (.seq (.block (rbArgs 1112 ++ ([.mov .rdi (.mem (at_ .rbx 2016))] : List Instr))) (rbLoop η 1)))

/-- `xmm0 ← xmm0 - s` in the words that are more than `g`. -/
def rbSub (g s : XReg) : List Instr := [xmov .xmm1 .xmm0, xb .pcmpgtw .xmm1 g, xb .pand .xmm1 s, xb .psubw .xmm0 .xmm1]

/-- The constants of `rbExpand` in every word. -/
def rbConsts : Nat → List Instr
  | 2 => bcast .xmm4 0x00020002 ++ bcast .xmm5 0xE001E001 ++ bcast .xmm6 0x007F007F ++
      bcast .xmm7 0x00090009 ++ bcast .xmm8 0x000A000A ++ bcast .xmm9 0x00040004 ++ bcast .xmm10 0x00050005
  | _ => bcast .xmm4 0x00040004 ++ bcast .xmm5 0xE001E001 ++ bcast .xmm6 0x007F007F

/-- `xmm0 ← xmm0 mod 5` for `η = 2`. -/
def rbMod : Nat → List Instr
  | 2 => rbSub .xmm7 .xmm8 ++ rbSub .xmm9 .xmm10
  | _ => []

/-- `η - xmm0` modulo `q`: the low words in `xmm1`, the high ones in `xmm2`. -/
def rbEta : List Instr :=
  [xmov .xmm1 .xmm4, xb .psubw .xmm1 .xmm0, xmov .xmm2 .xmm1, .xop (.shift .psraw .xmm2 15), xmov .xmm3 .xmm2,
    xb .pand .xmm3 .xmm5, xb .paddw .xmm1 .xmm3, xb .pand .xmm2 .xmm6]

/-- Eight half-bytes at `rsi` to coefficients at `rdx`. -/
def rbExpandBody (η : Nat) : List Instr :=
  ([.movdquLoad .xmm0 (at_ .rsi 0)] : List Instr) ++ rbMod η ++ rbEta ++
    ([xmov .xmm0 .xmm1, xb .punpcklwd .xmm0 .xmm2, xb .punpckhwd .xmm1 .xmm2, .movdquStore (at_ .rdx 0) .xmm0,
      .movdquStore (at_ .rdx 16) .xmm1, .alu .add .rsi (.imm 16), .alu .add .rdx (.imm 32), .alu .sub .rcx (.imm 1)] :
      List Instr)

/-- The first 256 half-bytes to the coefficients at `r15`. -/
def rbExpand (η : Nat) : Prog isa :=
  .seq (.block (rbConsts η ++ ([.mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 oNib)), .mov .rdx (.reg .r15),
      .mov32 .rcx (.imm 32)] : List Instr)))
    (.loop (.block (rbExpandBody η)) .ne)

/-- The row of `rbTblY` that has `η`. -/
def rbEtaRow : Nat → Nat
  | 2 => 96
  | _ => 128

/-- The constants of `rbExpandBodyY`. -/
def rbExpandConstsY (η : Nat) : List Instr :=
  [.leaSym .r11 rbTblName, .vmovdquTbl .xmm4 (at_ .r11 (rbEtaRow η)) rbTblName rbTblY,
    .vmovdquTbl .xmm5 (at_ .r11 160) rbTblName rbTblY, .vmovdquTbl .xmm6 (at_ .r11 192) rbTblName rbTblY,
    .vmovdquTbl .xmm7 (at_ .r11 224) rbTblName rbTblY]

/-- `ymm0 ← ymm0 mod 5` for `η = 2`. -/
def rbModY : Nat → List Instr
  | 2 => [vb .vpshufb .xmm0 .xmm7 .xmm0]
  | _ => []

/-- `η - ymm0` modulo `q`: the doublewords of the low halves of the lanes in `ymm1`, of the high ones in `ymm0`. -/
def rbEtaY : List Instr :=
  [vb .vpsubw .xmm0 .xmm4 .xmm0, .vop (.vshift .psraw .l256 .xmm2 .xmm0 15), vb .vpand .xmm1 .xmm2 .xmm5,
    vb .vpaddw .xmm0 .xmm0 .xmm1, vb .vpand .xmm2 .xmm2 .xmm6, vb .vpunpcklwd .xmm1 .xmm0 .xmm2,
    vb .vpunpckhwd .xmm0 .xmm0 .xmm2]

/-- Sixteen half-bytes at `rsi` to coefficients at `rdx`. -/
def rbExpandBodyY (η : Nat) : List Instr :=
  ([.vmovdquLoad .l256 .xmm0 (at_ .rsi 0), .vop (.vpermq .xmm0 .xmm0 0xD8)] : List Instr) ++ rbModY η ++ rbEtaY ++
    ([.vmovdquStore .l256 (at_ .rdx 0) .xmm1, .vmovdquStore .l256 (at_ .rdx 32) .xmm0, .alu .add .rsi (.imm 32),
      .alu .add .rdx (.imm 64), .alu .sub .rcx (.imm 1)] : List Instr)

/-- `rbExpand` with AVX2. -/
def rbExpandY (η : Nat) : Prog isa :=
  .seq (.block (rbExpandConstsY η ++ ([.mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 oNib)),
      .mov .rdx (.reg .r15), .mov32 .rcx (.imm 16)] : List Instr)))
    (.seq (.loop (.block (rbExpandBodyY η)) .ne) (.block [.vop .vzeroupper]))

/-- Save the ordinary sampler layout. -/
def rbShortPro : List Instr :=
  [.alu32 .cmp .r8 (.imm 0), .store (at_ .rcx 2024) .rbx, .store (at_ .rcx 2032) .r15, .store (at_ .rcx 2040) .r12,
    .mov .rbx (.reg .rcx), .mov .r15 (.reg .rdx), .mov .rcx (.reg .rdi), .mov32 .r8 (.imm 66)]

/-- The first 272 bytes of output, unless they are there. -/
def rbStream : Prog isa := .ite .e (spongeStream 136 272) (.block [.mov32 .r12 (.imm 136)])

/-- The sampler for `η`, with the first loop `first` and the last, which makes the coefficients, `last`. -/
def rbShort (first last : Prog isa) (η : Nat) : Prog isa :=
  .seq (.block rbShortPro) (.seq rbStream
    (.seq (.block (rbArgs 840 ++ ([.alu32 .xor .rdi (.reg .rdi)] : List Instr))) (.seq first
      (.seq (.block [.alu .cmp .rdi (.imm 256)]) (.seq (.ite .b (rbMore η) (.block []))
        (.seq last (.block (retJ ++ epi))))))))

/-- The sampler with the first loop `first η` and the last `last η`. -/
def rejBoundedWith (first last : Nat → Prog isa) : Prog isa :=
  .seq (.block [.alu32 .cmp .rsi (.imm 2)]) (.ite .e (rbShort (first 2) (last 2) 2) (rbShort (first 4) (last 4) 4))

/-! ## AVX-512 -/

/-- The words of the static of `rbLoopZ` and `rbExpandZ`, four in each quadword: 0 to 31; then for `η = 2`,
and again for `η = 4`, the low halves of the coefficients of the sixteen half-bytes, and their high halves. -/
def rbTblZ : List (BitVec 64) :=
  [0x0003000200010000, 0x0007000600050004, 0x000B000A00090008, 0x000F000E000D000C,
    0x0013001200110010, 0x0017001600150014, 0x001B001A00190018, 0x001F001E001D001C,
    0xE000000000010002, 0x000000010002DFFF, 0x00010002DFFFE000, 0x0002DFFFE0000000,
    0x007F000000000000, 0x000000000000007F, 0x00000000007F007F, 0x0000007F007F0000,
    0x0001000200030004, 0xDFFEDFFFE0000000, 0xDFFADFFBDFFCDFFD, 0xDFF6DFF7DFF8DFF9,
    0x0000000000000000, 0x007F007F007F0000, 0x007F007F007F007F, 0x007F007F007F007F]

def rbTblZName : String := "VG_MLDSA_BOUNDED_TBL_AVX512"

/-- `v` in every quadword of `zmm r`. -/
def rbConstZ (r : XReg) (v : BitVec 64) : List Instr :=
  [.movImm64 .rax v, .vop (.vmovq r .rax), .zop (.vpbroadcastq r r)]

/-- `rbBound η` in every word. -/
def rbBoundZ : Nat → BitVec 64
  | 2 => 0x000F000F000F000F
  | _ => 0x0009000900090009

/-- The constants of an iteration of `rbLoopZ`: `j` in word `j`, `j / 4` in it (`vpermw` reads five bits
of an index), its shift, 15, and `rbBound η`. -/
def rbConstsZ (η : Nat) : List Instr :=
  [.leaSym .r11 rbTblZName, .vmovdqu32Tbl .xmm8 (at_ .r11 0) rbTblZName rbTblZ, .zop (.vshift .vpsrlq .xmm9 .xmm8 2)] ++
    (rbConstZ .xmm10 0x000C000800040000 ++ (rbConstZ .xmm11 0x000F000F000F000F ++ rbConstZ .xmm12 (rbBoundZ η)))

/-- The 32 half-bytes of the 16 bytes at `rsi` in the words of `zmm0`, and the mask of those accepted in `eax`. -/
def rbCandZ : List Instr :=
  [.vmovdqu32Load .xmm0 (at_ .rsi 0), .zop (.vpermw .xmm0 .xmm9 .xmm0), .zop (.vpsrlvw .xmm0 .xmm0 .xmm10),
    .zop (.zbin .vpandq .xmm0 .xmm0 .xmm11), .vpcmpltuw .rax .xmm0 .xmm12]

/-- The accepted half-bytes to the bottom of `zmm0`, and how many they are to `rax`. What a compression moves
must be public: here the numbers of the accepted half-bytes, by which `vpermw` then moves the half-bytes. -/
def rbCompZ : List Instr :=
  [.vpcompressw .xmm1 .rax .xmm8, .popcnt .rax .rax, .zop (.vpermw .xmm0 .xmm1 .xmm0)]

/-- `rbLoop` with AVX-512, 16 bytes at a time. -/
def rbLoopZ (η : Nat) : Prog isa :=
  .seq (.block (rbConstsZ η)) (.seq
    (.loop (.seq (.block rbCandZ) (.seq (.block rbCompZ) (.block (
      ([.vmovdqu32Store { base := .r9, index := some .rdi, scale := 2 } .xmm0, .alu .add .rdi (.reg .rax)] : List Instr) ++
        rbStepEnd 16)))) .ne)
    (.block [.vop .vzeroupper]))

/-- The row of `rbTblZ` that has the coefficients for `η`. -/
def rbCoefRow : Nat → Nat
  | 2 => 64
  | _ => 128

/-- The constants of `rbExpandBodyZ`: `j / 2` in word `j`, 16 in the odd words, and the coefficients. -/
def rbExpandConstsZ (η : Nat) : List Instr :=
  [.leaSym .r11 rbTblZName, .vmovdqu32Tbl .xmm8 (at_ .r11 0) rbTblZName rbTblZ,
    .vmovdqu32Tbl .xmm11 (at_ .r11 (rbCoefRow η)) rbTblZName rbTblZ, .zop (.vshift .vpsrlq .xmm9 .xmm8 1)] ++
    rbConstZ .xmm10 0x0010000000100000

/-- Sixteen half-bytes at `rsi` to coefficients at `rdx`, each half of a coefficient a word of the table. -/
def rbExpandBodyZ : List Instr :=
  [.vmovdqu32Load .xmm0 (at_ .rsi 0), .zop (.vpermw .xmm0 .xmm9 .xmm0), .zop (.zbin .vporq .xmm0 .xmm0 .xmm10),
    .zop (.vpermw .xmm0 .xmm0 .xmm11), .vmovdqu32Store (at_ .rdx 0) .xmm0, .alu .add .rsi (.imm 32),
    .alu .add .rdx (.imm 64), .alu .sub .rcx (.imm 1)]

/-- `rbExpand` with AVX-512. -/
def rbExpandZ (η : Nat) : Prog isa :=
  .seq (.block (rbExpandConstsZ η ++ ([.mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 oNib)),
      .mov .rdx (.reg .r15), .mov32 .rcx (.imm 16)] : List Instr)))
    (.seq (.loop (.block rbExpandBodyZ) .ne) (.block [.vop .vzeroupper]))

def rejBoundedShort : Prog isa := rejBoundedWith (fun η => rbLoop η 4) rbExpand

def rejBoundedAvx2 : Prog isa := rejBoundedWith rbLoopY rbExpandY

/-- With AVX-512 and its VBMI2, which has `vpcompressw`. -/
def rejBoundedVbmi2 : Prog isa := rejBoundedWith rbLoopZ rbExpandZ

end VG.Impl.MlDsa.X86_64.Sample
