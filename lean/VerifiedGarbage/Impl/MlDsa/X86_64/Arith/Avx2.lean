module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx2

/-!
# ML-DSA on x86-64: the polynomial arithmetic with AVX2

The polynomial arithmetic on eight coefficients at a time, four in each 128-bit lane of
AVX2 registers: in each lane, the VEX.256 form of SSE2 code (`toY`,
`Impl/MlKem/X86_64/Avx.lean`) does what that code does to an `xmm`
register, with `q`, `-q⁻¹ mod 2³²` (and `2⁶⁴ mod q`) in both lanes of
`ymm15`, `ymm14` (and `ymm11`) (`yconsts`).

The layers of the NTT (`Lazy.lean`) and its inverse (`Montgomery.lean`), each
a pass over `f` with `rdx` at the coefficients it loads and `r8` at the byte
of its zetas in a static table, at `r9`, that holds them in the order the
layers take them (`zetaYTab`):

* `len ≥ 8` (`ylay`): each block with its zeta in both lanes of `ymm13`
  (`zeta8`), and `len / 8` times the butterflies of the eight
  coefficients `w[j]` and the eight `w[j + len]`;
* `len = 4` (`ylay4`): two blocks at a time, their lower halves gathered
  into `ymm0` and their upper halves into `ymm1` by `vperm2i128`, with the
  zeta of each in a lane of `ymm13`;
* `len = 2` and `len = 1` (`ylay2`, `ylay1`): in each lane `l`, what
  `vlay2` and `vlay1` do to `xmm0` and `xmm1` (or `xmm2`), with lane `l` of
  the two loads of 32 bytes holding the coefficients at `16l` and
  `32 + 16l`, and the zetas of the blocks there in lane `l` of `ymm13`.

`NTT⁻¹` takes the zetas of a layer from the last to the first, so it reads the
same table backwards (`zeta2R`, `zeta1R`). As in the SSE2 code,
the products load the last eight coefficients of `h` to
`ymm6` first; the loop stores the first 248, and the last eight are stored
last. Every function clears the upper halves of
the vector registers before returning (`vzeroupper`). Every address and
branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith

open VG.X86_64
open VG.Impl.MlKem.X86_64 (xb xmov rcxLoop toY yconst)

/-- `q` in the doublewords of `ymm15` and `-q⁻¹ mod 2³²` in those of `ymm14`. -/
def yconsts : List Instr := yconst .xmm15 8380417 ++ yconst .xmm14 4236238847

/-- `vzeroupper`. -/
def yepi : List Instr := [.vop .vzeroupper]

/-! ## The NTT and its inverse -/

/-- The zetas times `2³² mod q` in the order the layers take them, eight
doublewords (a register) at a time but for the layers with `len ≥ 8`: zetas
`0, …, 31` twice each; for `len = 4`, the zetas of two blocks in the lanes; for
`len = 2`, those of four blocks, twice each, and for `len = 1`, those of
eight, in the order in which `gath2` and `gath1` leave the blocks. -/
def zetaYTab (j : Nat) : Nat :=
  zmTab (if j < 64 then j / 2 else if j < 192 then 32 + (j - 64) / 4
    else if j < 320 then 64 + 4 * ((j - 192) / 8) + j / 4 % 2 + 2 * (j % 4 / 2)
    else 128 + 8 * ((j - 320) / 8) + 2 * (j / 4 % 2) + j % 4 + 2 * (j % 4 / 2))

/-- The name of the static table of `zetaYTab`'s 448 doublewords. -/
def zetaYTbl : String := "VG_MLDSA_ZETAS_AVX2"

/-- The 32 bytes at `r8` of the table, whose address is in `r9`, to `ymm13`. -/
def zld : Instr :=
  .vmovdquTbl .xmm13 { base := .r9, index := some .r8 } zetaYTbl (tabWords zetaYTab 448)

/-- Zetas that are the same in both doublewords of each quadword of `ymm13`
to `ymm12` too. -/
def zdup : Instr := .vop (.vmovdqa .l256 .xmm12 .xmm13)

/-- The zeta of a layer with `len ≥ 8`, in every doubleword of `ymm13` and `ymm12`. -/
def zeta8 : List Instr := [zld, .vop (.vpermq .xmm13 .xmm13 0), zdup]

/-- The zetas of the layers with `len = 4` and `len = 2` of `NTT`. -/
def zeta2 : List Instr := [zld, zdup]

/-- Those of `NTT⁻¹`, whose blocks take the zetas in decreasing order. -/
def zeta2R : List Instr := [zld, .vop (.vpermq .xmm13 .xmm13 0x1B), zdup]

/-- The zetas of the layer with `len = 1` of `NTT`, their odd doublewords in
the even ones of `ymm12`. -/
def zeta1 : List Instr := zld :: toY [.xop (.pshufd .xmm12 .xmm13 0xF5)]

/-- Those of `NTT⁻¹`. -/
def zeta1R : List Instr :=
  zld :: .vop (.vpermq .xmm13 .xmm13 0x1B) :: toY [.xop (.pshufd .xmm13 .xmm13 0xB1), .xop (.pshufd .xmm12 .xmm13 0xF5)]

/-- `rdx` at the first coefficient and `r8` at byte `o` of the table. -/
def ylayPre (o : Nat) : List Instr := [.mov .rdx (.reg .rdi), .mov32 .r8 (.imm (BitVec.ofNat 32 o))]

/-- A layer with `len ≥ 8` and butterflies `bf`: its `128 / len` blocks, with
the zeta of the first at byte `o` of the table and that of the next `dz`
bytes further. -/
def ylay (bf : List Instr) (len o : Nat) (dz : BitVec 32) : Prog isa :=
  .seq (.block (ylayPre o ++ ([.mov32 .rax (.imm (BitVec.ofNat 32 (128 / len)))] : List Instr))) <|
  .loop (.seq (.block (zeta8 ++ ([.alu .add .r8 (.imm dz)] : List Instr)))
    (.seq (rcxLoop (len / 8) (([.vmovdquLoad .l256 .xmm0 (at_ .rdx 0),
        .vmovdquLoad .l256 .xmm1 (at_ .rdx (4 * len))] : List Instr) ++ toY bf ++
        ([.vmovdquStore .l256 (at_ .rdx 0) .xmm0, .vmovdquStore .l256 (at_ .rdx (4 * len)) .xmm3,
          .alu .add .rdx (.imm 32)] : List Instr)))
      (.block [.alu .add .rdx (.imm (BitVec.ofNat 32 (4 * len))), .alu .sub .rax (.imm 1)]))) .ne

/-- The layer with `len = 4`, two blocks at a time, with their zetas from the
table (`zl`), the first at byte `o`, the next `dz` bytes further. -/
def ylay4 (bf : List Instr) (o : Nat) (zl : List Instr) (dz : BitVec 32) : Prog isa :=
  .seq (.block (ylayPre o)) <|
  rcxLoop 16 (([.vmovdquLoad .l256 .xmm4 (at_ .rdx 0), .vmovdquLoad .l256 .xmm5 (at_ .rdx 32)] : List Instr) ++ zl ++
    ([.alu .add .r8 (.imm dz), .vop (.vperm2i128 .xmm0 .xmm4 .xmm5 0x20),
      .vop (.vperm2i128 .xmm1 .xmm4 .xmm5 0x31)] : List Instr) ++ toY bf ++
    ([.vop (.vperm2i128 .xmm4 .xmm0 .xmm3 0x20), .vop (.vperm2i128 .xmm5 .xmm0 .xmm3 0x31),
      .vmovdquStore .l256 (at_ .rdx 0) .xmm4, .vmovdquStore .l256 (at_ .rdx 32) .xmm5,
      .alu .add .rdx (.imm 64)] : List Instr))

/-- `vlay2`'s gathering of the halves of two blocks (`Ntt.lean`). -/
def gath2 : List Instr := [xmov .xmm2 .xmm0, xb .punpcklqdq .xmm0 .xmm1, xb .punpckhqdq .xmm2 .xmm1, xmov .xmm1 .xmm2]

/-- `vlay2`'s interleaving back. -/
def scat2 : List Instr := [xmov .xmm1 .xmm0, xb .punpcklqdq .xmm0 .xmm3, xb .punpckhqdq .xmm1 .xmm3]

/-- The layer with `len = 2`, four blocks at a time: in each lane, `vlay2`'s
two (`gath2`, `bf`, `scat2`), with their zetas as in `ylay4`. -/
def ylay2 (bf : List Instr) (o : Nat) (zl : List Instr) (dz : BitVec 32) : Prog isa :=
  .seq (.block (ylayPre o)) <|
  rcxLoop 16 (([.vmovdquLoad .l256 .xmm0 (at_ .rdx 0), .vmovdquLoad .l256 .xmm1 (at_ .rdx 32)] : List Instr) ++ zl ++
    ([.alu .add .r8 (.imm dz)] : List Instr) ++ toY (gath2 ++ bf ++ scat2) ++
    ([.vmovdquStore .l256 (at_ .rdx 0) .xmm0, .vmovdquStore .l256 (at_ .rdx 32) .xmm1, .alu .add .rdx (.imm 64)] : List Instr))

/-- `vlay1`'s gathering of the pairs of four blocks (`Ntt.lean`). -/
def gath1 : List Instr :=
  [.xop (.pshufd .xmm0 .xmm0 0xD8), .xop (.pshufd .xmm2 .xmm2 0xD8), xmov .xmm1 .xmm0,
    xb .punpcklqdq .xmm0 .xmm2, xb .punpckhqdq .xmm1 .xmm2]

/-- `vlay1`'s interleaving back. -/
def scat1 : List Instr := [xmov .xmm1 .xmm0, xb .punpckldq .xmm0 .xmm3, xb .punpckhdq .xmm1 .xmm3]

/-- The layer with `len = 1`, eight blocks at a time: in each lane,
`vlay1`'s four, with their zetas as in `ylay4`. -/
def ylay1 (bf : List Instr) (o : Nat) (zl : List Instr) (dz : BitVec 32) : Prog isa :=
  .seq (.block (ylayPre o)) <|
  rcxLoop 16 (([.vmovdquLoad .l256 .xmm0 (at_ .rdx 0), .vmovdquLoad .l256 .xmm2 (at_ .rdx 32)] : List Instr) ++ zl ++
    ([.alu .add .r8 (.imm dz)] : List Instr) ++ toY (gath1 ++ bf ++ scat1) ++
    ([.vmovdquStore .l256 (at_ .rdx 0) .xmm0, .vmovdquStore .l256 (at_ .rdx 32) .xmm1, .alu .add .rdx (.imm 64)] : List Instr))

/-- The address of the table, and the constants. -/
def ypro : List Instr := .leaSym .r9 zetaYTbl :: yconsts

/-! ## Products -/

/-- The constants and `2⁶⁴ mod q` in the doublewords of `ymm11`. -/
def ymulPro : List Instr := yconsts ++ yconst .xmm11 2365951

/-- The coefficients of `f`, `g` and `h` to `ymm3`, `ymm13` and `ymm5`. -/
def ymulLoads : List Instr :=
  [.vmovdquLoad .l256 .xmm3 (at_ .rsi 0), .vmovdquLoad .l256 .xmm13 (at_ .rdx 0),
    .vmovdquLoad .l256 .xmm5 (at_ .rdi 0)]

/-- Store `ymm3` to `h` and advance the three pointers. -/
def ymulTail : List Instr :=
  [.vmovdquStore .l256 (at_ .rdi 0) .xmm3, .alu .add .rdi (.imm 32), .alu .add .rsi (.imm 32),
    .alu .add .rdx (.imm 32)]

/-- The last eight coefficients, with those of `h` in `ymm6`, to `ymm3`. -/
def ymulLast (core : List Instr) : List Instr :=
  ([.vmovdquLoad .l256 .xmm3 (at_ .rsi 0), .vmovdquLoad .l256 .xmm13 (at_ .rdx 0),
    .vop (.vmovdqa .l256 .xmm5 .xmm6)] : List Instr) ++ toY core

/-- `mulFn` on eight coefficients at a time. -/
def ymulFn (core : List Instr) : Prog isa :=
  .seq (.block [.mov .r8 (.reg .rdi), .vmovdquLoad .l256 .xmm6 (at_ .rdi 992)])
    (.seq (.seq (.block ymulPro) (.seq (rcxLoop 31 (ymulLoads ++ toY core ++ ymulTail)) (.block (ymulLast core))))
      (.block (([.vmovdquStore .l256 (at_ .rdi 0) .xmm3] : List Instr) ++ yepi)))

/-! ## Sums and differences -/

/-- The body of `add` and `sub` on eight coefficients at a time. -/
def yaccBody (op : XBinOp) (fix : List Instr) : List Instr :=
  ([.vmovdquLoad .l256 .xmm0 (at_ .rdi 0), .vmovdquLoad .l256 .xmm1 (at_ .rsi 0)] : List Instr) ++ toY (xb op .xmm0 .xmm1 :: fix) ++
    ([.vmovdquStore .l256 (at_ .rdi 0) .xmm0, .alu .add .rdi (.imm 32), .alu .add .rsi (.imm 32)] : List Instr)

def addAvx2 : Prog isa :=
  .seq (.block (yconst .xmm15 8380417)) (.seq (rcxLoop 32 (yaccBody .paddd (vcsub .xmm0 .xmm2))) (.block yepi))

def subAvx2 : Prog isa :=
  .seq (.block (yconst .xmm15 8380417)) (.seq (rcxLoop 32 (yaccBody .psubd (vcadd .xmm0 .xmm2))) (.block yepi))

end VG.Impl.MlDsa.X86_64.Arith
