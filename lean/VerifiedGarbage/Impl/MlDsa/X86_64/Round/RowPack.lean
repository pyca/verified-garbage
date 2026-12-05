module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Small
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx2
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.W1

/-!
# ML-DSA on x86-64: the rows of `t`, rounded and packed

`rowPack(t = rdi, s = rsi, pk = rdx, sk = rcx)` (`vg_mldsa_row_pack`) adds the
polynomials at `t` and `s`, and writes `SimpleBitPack` of the high bits that
`Power2Round` gives to `pk` (320 bytes) and `BitPack` of the low ones to `sk`
(416 bytes).

With `u = (t + s mod q) + 2¹² - 1`, the high bits are `⌊u / 2¹³⌋`, and the
field of the low bits `t₀`, `2¹² - t₀`, is the low 13 bits of `¬u` (`fieldsX`).
`packssdw` puts the fields of eight coefficients in words and `pmaddwd` joins
each two, in the doublewords of `xmm0` and `xmm5`.

With SSE2, shifts of each quadword join its two doublewords, and general
registers the rest (`put`). With AVX2 (`y`), each lane does what SSE2 does,
`vpermq` puts the doublewords in order, and the code is
`vg_mldsa_bit_pack_avx2`'s for fields of 20 and of 26 bits (`putY`).

Every address and branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Round.RowPack

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_ xb xmov yconst)
open VG.Impl.MlDsa.X86_64.Arith (vcsub)
open VG.Impl.MlDsa.X86_64.Arith.Small (em wid cst opM)
open VG.Impl.Sha3.X86_64.X4 (vb)

/-- With AVX2, the counts of `join` (`ymm9` for 20 bits; `ymm8` and `ymm7` for 26, whose high quadword of each
lane is left `2⁴` times the pair) and 0 (`ymm4`). -/
def cntY : List Instr :=
  yconst .xmm9 12 ++ (([.vop (.vshift .psrlq .l256 .xmm9 .xmm9 32)] : List Instr) ++ (yconst .xmm8 6 ++
    (([.vop (.vshift .psrlq .l256 .xmm8 .xmm8 32)] : List Instr) ++ (yconst .xmm7 2 ++
      ([.vop (.vshift .psrlq .l256 .xmm7 .xmm7 32), .vop (.vpblendd .l256 .xmm7 .xmm8 .xmm7 0xCC), vb .vpxor .xmm4 .xmm4 .xmm4] : List Instr)))))

/-- The constants: `q`, `2¹² - 1` and `2¹³ - 1` in each doubleword, the factors that join fields, and `cntY`. -/
def csts (y : Bool) : List Instr :=
  cst y .xmm15 8380417 ++ (cst y .xmm14 4095 ++ (cst y .xmm12 8191 ++ (cst y .xmm11 (1024 * 65536 + 1) ++
    (cst y .xmm10 (8192 * 65536 + 1) ++ (bif y then cntY else [])))))

/-- `r - q` if `r` is at least `q`: with AVX2, `vcsubS`'s code (which the polynomial arithmetic's
`Backend` imports this module to call), the smaller of `r` and `r - q`, unsigned. -/
def red (y : Bool) (r : XReg) : List Instr :=
  bif y then [xmov .xmm2 r, xb .psubd .xmm2 .xmm15, xb .pminud r .xmm2] else vcsub r .xmm2

/-- The fields of the sums in `xmm0` and `xmm1`, joined in pairs: the high bits in `xmm0`, the low ones in `xmm5`. -/
def fieldsX (y : Bool) : List Instr :=
  red y .xmm0 ++ (red y .xmm1 ++
    ([xb .paddd .xmm0 .xmm14, xb .paddd .xmm1 .xmm14, xmov .xmm5 .xmm0, xb .pandn .xmm5 .xmm12, xmov .xmm2 .xmm1, xb .pandn .xmm2 .xmm12,
      xb .packssdw .xmm5 .xmm2, xb .pmaddwd .xmm5 .xmm10, .xop (.shift .psrld .xmm0 13), .xop (.shift .psrld .xmm1 13),
      xb .packssdw .xmm0 .xmm1, xb .pmaddwd .xmm0 .xmm11] : List Instr))

/-- The fields of the next eight coefficients of each lane. -/
def fields (y : Bool) : List Instr :=
  W1.ld y .xmm0 (at_ .rdi 0) ++ (opM y .paddd .vpaddd .xmm0 (at_ .rsi 0) ++ (W1.ld y .xmm1 (at_ .rdi (wid y)) ++
    (opM y .paddd .vpaddd .xmm1 (at_ .rsi (wid y)) ++ em y (fieldsX y))))

/-- The doublewords of `r`, `2d` bits each, to the `d` bytes at `r8`. -/
def put (r : XReg) (d : Nat) : List Instr :=
  ([xmov .xmm1 r, .xop (.shift .psrlq .xmm1 32), .xop (.shift .psllq .xmm1 (BitVec.ofNat 8 (2 * d))), .xop (.shift .psllq r 32),
    .xop (.shift .psrlq r 32), xb .por r .xmm1, .movqR .r10 r, xb .punpckhqdq r r, .movqR .rax r] : List Instr) ++ Pack.packJoin d

/-- The counts of `join` for fields of `d` bits. -/
def cnts (d : Nat) : XReg × XReg := if d = 20 then (.xmm9, .xmm9) else (.xmm8, .xmm7)

/-- The doublewords of `ymm r`, `d` bits each, to the `d` bytes at `r8`. -/
def putY (r : XReg) (d : Nat) : List Instr :=
  ([.vop (.vpermq .xmm0 r 0xD8), .vop (.vvar .vpsllvd .l256 .xmm0 .xmm0 (cnts d).1), .vop (.vvar .vpsrlvq .l256 .xmm0 .xmm0 (cnts d).2)] : List Instr) ++
    Pack.packHi d

/-- Both encodings of the group, to `rdx` and `r9`. -/
def puts (y : Bool) : List Instr :=
  ([.mov .r8 (.reg .rdx)] : List Instr) ++ ((bif y then putY .xmm0 20 else put .xmm0 10) ++
    (([.mov .r8 (.reg .r9)] : List Instr) ++ (bif y then putY .xmm5 26 else put .xmm5 13)))

/-- Eight coefficients of each lane. -/
def step (y : Bool) : List Instr :=
  fields y ++ (puts y ++ ([.alu .add .rdi (.imm (BitVec.ofNat 32 (2 * wid y))), .alu .add .rsi (.imm (BitVec.ofNat 32 (2 * wid y))),
    .alu .add .rdx (.imm (bif y then 20 else 10)), .alu .add .r9 (.imm (bif y then 26 else 13)), .alu .sub .rcx (.imm 1)] : List Instr))

/-- `vg_mldsa_row_pack`, with AVX2 if `y`. -/
def rowPack (y : Bool) : Prog isa :=
  .seq (.block (([.mov .r9 (.reg .rcx)] : List Instr) ++ (csts y ++ ([.mov32 .rcx (.imm (bif y then 16 else 32))] : List Instr))))
    (.seq (.loop (.block (step y)) .ne) (.block (bif y then [.vop .vzeroupper] else [])))

end VG.Impl.MlDsa.X86_64.Round.RowPack
