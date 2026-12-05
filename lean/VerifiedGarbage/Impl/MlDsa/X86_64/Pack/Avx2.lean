module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Encode
public import VerifiedGarbage.Impl.MlKem.X86_64.Avx
public import VerifiedGarbage.Impl.Sha3.X86_64.X4

/-!
# ML-DSA on x86-64: the encodings with AVX2

## `vg_mldsa_bit_unpack_avx2` and `vg_mldsa_unpack_t1_avx2`

`vg_mldsa_bit_unpack` and `vg_mldsa_unpack_t1` (`Encode.lean`), eight
coefficients at a time: fields of `d` bits, from `d` bytes. The low lane of a
register is loaded from the start of the `d` bytes and the high one from their
last 16 (or 8, or all of them, for narrower fields), so that no load leaves
them. `vpshufb` puts the three bytes from the one field `j` starts in, which
hold all of it, in doubleword `j`, and `vpsrlvd` and `vpand` leave the field.

## `vg_mldsa_simple_bit_pack_avx2` and `vg_mldsa_bit_pack_avx2`

`vg_mldsa_simple_bit_pack` and `vg_mldsa_bit_pack`, eight coefficients at a
time, to `d` bytes. Shifts of each doubleword and quadword join the fields of
each quadword (`pairs`). For at most 13 bits, the two quadwords of a lane join
in one, and the two lanes in general registers (`packJoin`). For 18 and 20,
the two quadwords of a lane join in its low `d / 2` bytes, and two stores of 16
bytes write the group: its first, and its last.

Every address and branch depends only on the pointers and the width.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Pack

open VG.X86_64
open VG.Impl.MlKem.X86_64 (yconst)
open VG.Impl.Sha3.X86_64.X4 (vb)

/-- For each `d`, the mask of `vpshufb` and the counts of `vpsrlvd`. -/
def unpackTab : List (BitVec 64) :=
  [0x8002010080020100, 0x8003020180020100, 0x8003020180030201, 0x8004030280040302,
    0x0000000300000000, 0x0000000100000006, 0x0000000700000004, 0x0000000500000002,
    0x8002010080020100, 0x8003020180030201, 0x8004030280040302, 0x8005040380050403,
    0x0000000400000000, 0x0000000400000000, 0x0000000400000000, 0x0000000400000000,
    0x8003020180020100, 0x8005040380040302, 0x8006050480050403, 0x8008070680070605,
    0x0000000200000000, 0x0000000600000004, 0x0000000200000000, 0x0000000600000004,
    0x8003020180020100, 0x8006050480050403, 0x8005040380030201, 0x8008070680060504,
    0x0000000500000000, 0x0000000700000002, 0x0000000100000004, 0x0000000300000006,
    0x8004030280020100, 0x8008070680060504, 0x800b0a0980090807, 0x800f0e0d800d0c0b,
    0x0000000200000000, 0x0000000600000004, 0x0000000200000000, 0x0000000600000004,
    0x8004030280020100, 0x8009080780070605, 0x800a090880080706, 0x800f0e0d800d0c0b,
    0x0000000400000000, 0x0000000400000000, 0x0000000400000000, 0x0000000400000000]

/-- Its name. -/
def unpackTabName : String := "VG_MLDSA_UNPACK_TBL"

/-- The part of the table for fields of `d` bits. -/
def unpackRow (d : Nat) : Nat := if d = 3 then 0 else if d = 4 then 1 else if d = 10 then 2 else if d = 13 then 3 else if d = 18 then 4 else 5

/-- The constants for fields of `d` bits: the mask (`ymm2`), the counts (`ymm3`) and `2ᵈ - 1` (`ymm4`). -/
def unpackCst (d : Nat) : List Instr :=
  [.leaSym .rax unpackTabName, .vmovdquTbl .xmm2 (at_ .rax (64 * unpackRow d)) unpackTabName unpackTab,
    .vmovdquTbl .xmm3 (at_ .rax (64 * unpackRow d + 32)) unpackTabName unpackTab] ++ yconst .xmm4 (BitVec.ofNat 32 (2 ^ d - 1))

/-- The eight bytes from byte `o` of the group (or all of it, if it is shorter) into `rax`. Uses `r11`. -/
def ldG (d o : Nat) : List Instr :=
  if 8 ≤ d then [.mov .rax (.mem (at_ .rdi o))]
  else if d = 4 then [.mov32 .rax (.mem (at_ .rdi 0))]
  else [.movzx8 .rax (at_ .rdi 2), .shift .shl .rax 16, .movzx16 .r11 (at_ .rdi 0), .alu .add .rax (.reg .r11)]

/-- The bytes of a group into the lanes of `ymm0`. -/
def ldV (d : Nat) : List Instr :=
  (if 16 ≤ d then [.vmovdquLoad .l128 .xmm0 (at_ .rdi 0), .vmovdquLoad .l128 .xmm1 (at_ .rdi (d - 16))]
    else ldG d 0 ++ (([.vop (.vmovq .xmm0 .rax)] : List Instr) ++ (ldG d (d - 8) ++ ([.vop (.vmovq .xmm1 .rax)] : List Instr)))) ++
    ([.vop (.vinserti128 .xmm0 .xmm0 .xmm1 1)] : List Instr)

/-- Eight coefficients, from the `d` bytes at `rdi` to `rsi`. -/
def unpackVec (fin : List Instr) (d : Nat) : List Instr :=
  ldV d ++ (([vb .vpshufb .xmm0 .xmm0 .xmm2, .vop (.vvar .vpsrlvd .l256 .xmm0 .xmm0 .xmm3), vb .vpand .xmm0 .xmm0 .xmm4] : List Instr) ++
    (fin ++ ([.vmovdquStore .l256 (at_ .rsi 0) .xmm0,
      .alu .add .rdi (.imm (BitVec.ofNat 32 d)), .alu .add .rsi (.imm 32), .alu .sub .rcx (.imm 1)] : List Instr)))

def unpackVecs (pre fin : List Instr) (d : Nat) : Prog isa :=
  .seq (.block (unpackCst d ++ (pre ++ ([.mov32 .rcx (.imm 32)] : List Instr)))) (.loop (.block (unpackVec fin d)) .ne)

/-- `b = B` (`ymm5`) and `q` (`ymm6`). -/
def buCst (B : Nat) : List Instr := yconst .xmm5 (BitVec.ofNat 32 B) ++ yconst .xmm6 qImm

/-- `b - x` modulo `q` of the fields `x` in `ymm0`. -/
def buFinY : List Instr :=
  [vb .vpsubd .xmm0 .xmm5 .xmm0, .vop (.vshift .psrad .l256 .xmm1 .xmm0 31), vb .vpand .xmm1 .xmm1 .xmm6, vb .vpaddd .xmm0 .xmm0 .xmm1]

/-- `vg_mldsa_bit_unpack_avx2`. -/
def bitUnpackAvx2 : Prog isa :=
  .seq (.block [.mov32 .rcx (.reg .rcx), .mov .rsi (.reg .r8)])
    (.seq (sel .rcx 131072 (unpackVecs (buCst 131072) buFinY 18) (sel .rcx 524288 (unpackVecs (buCst 524288) buFinY 20)
      (sel .rcx 4096 (unpackVecs (buCst 4096) buFinY 13) (sel .rcx 4 (unpackVecs (buCst 4) buFinY 4) (unpackVecs (buCst 2) buFinY 3)))))
      (.block [.vop .vzeroupper]))

/-- `vg_mldsa_unpack_t1_avx2`. -/
def unpackT1Avx2 : Prog isa := .seq (unpackVecs [] [.vop (.vshift .pslld .l256 .xmm0 .xmm0 13)] 10) (.block [.vop .vzeroupper])

/-! ## Packing -/

/-- The counts of `vpsrlvq` in `pairs`. -/
def pairC (d : Nat) : XReg := if d = 18 then .xmm3 else .xmm2

/-- The constants for fields of `d` bits: `32 - d` in each quadword (`ymm2`), for 18 bits the same but 4 less in
the high quadword of each lane (`ymm3`), and 0 (`ymm4`). -/
def packCst (d : Nat) : List Instr :=
  yconst .xmm2 (BitVec.ofNat 32 (32 - d)) ++ (([.vop (.vshift .psrlq .l256 .xmm2 .xmm2 32)] : List Instr) ++
    ((if d = 18 then yconst .xmm3 (BitVec.ofNat 32 (32 - d - 4)) ++
      ([.vop (.vshift .psrlq .l256 .xmm3 .xmm3 32), .vop (.vpblendd .l256 .xmm3 .xmm2 .xmm3 0xCC)] : List Instr) else []) ++
      ([vb .vpxor .xmm4 .xmm4 .xmm4] : List Instr)))

/-- The two fields of each quadword of `ymm0`, joined; for 18 bits, `2⁴` times that in the high quadword of each lane. -/
def pairs (d : Nat) : List Instr :=
  [.vop (.vvar .vpsllvd .l256 .xmm0 .xmm0 .xmm2), .vop (.vvar .vpsrlvq .l256 .xmm0 .xmm0 (pairC d))]

/-- The `d` bytes of the group to `[r8]`, for `d ≤ 13`. -/
def packLo (d : Nat) : List Instr :=
  ([vb .vpunpckhqdq .xmm1 .xmm0 .xmm0, .vop (.vshift .psllq .l256 .xmm1 .xmm1 (BitVec.ofNat 8 (2 * d))), vb .vpor .xmm0 .xmm0 .xmm1,
    .movqR .r10 .xmm0, .vop (.vextracti128 .xmm0 .xmm0 1), .movqR .rax .xmm0] : List Instr) ++ packJoin d

/-- The `d` bytes of the group to `[r8]`, for 18, 20 and 26. -/
def packHi (d : Nat) : List Instr :=
  [.vop (.vpblendd .l256 .xmm1 .xmm0 .xmm4 0x33), .vop (.vshift .psrldq .l256 .xmm1 .xmm1 (BitVec.ofNat 8 (8 - d / 4))),
    .vop (.vpblendd .l256 .xmm0 .xmm0 .xmm4 0xCC), vb .vpor .xmm0 .xmm0 .xmm1, .vmovdquStore .l128 (at_ .r8 0) .xmm0,
    .vop (.vextracti128 .xmm1 .xmm0 1), .vop (.vshift .pslldq .l128 .xmm1 .xmm1 (BitVec.ofNat 8 (16 - d / 2))),
    .vop (.vshift .psrldq .l128 .xmm0 .xmm0 (BitVec.ofNat 8 (d - 16))), .vop (.vbin .vpor .l128 .xmm0 .xmm0 .xmm1),
    .vmovdquStore .l128 (at_ .r8 (d - 16)) .xmm0]

/-- Eight coefficients at `rdi`, to `d` bytes at `r8`. -/
def packVecY (fin : List Instr) (d : Nat) : List Instr :=
  ([.vmovdquLoad .l256 .xmm0 (at_ .rdi 0)] : List Instr) ++ (fin ++ (pairs d ++ ((if d ≤ 13 then packLo d else packHi d) ++
    ([.alu .add .rdi (.imm 32), .alu .add .r8 (.imm (BitVec.ofNat 32 d)), .alu .sub .rcx (.imm 1)] : List Instr))))

def packVecsY (pre fin : List Instr) (d : Nat) : Prog isa :=
  .seq (.block (packCst d ++ (pre ++ ([.mov32 .rcx (.imm 32)] : List Instr)))) (.loop (.block (packVecY fin d)) .ne)

/-- `vg_mldsa_simple_bit_pack_avx2`. -/
def simpleBitPackAvx2 : Prog isa :=
  .seq (.block [.mov32 .rsi (.reg .rsi), .mov .r8 (.reg .rdx)])
    (.seq (sel .rsi 15 (packVecsY [] [] 4) (sel .rsi 43 (packVecsY [] [] 6) (packVecsY [] [] 10))) (.block [.vop .vzeroupper]))

/-- `vg_mldsa_bit_pack_avx2`. -/
def bitPackAvx2 : Prog isa :=
  .seq (.block [.mov32 .rdx (.reg .rdx), .mov .r8 (.reg .rcx)])
    (.seq (sel .rdx 131072 (packVecsY (buCst 131072) buFinY 18) (sel .rdx 524288 (packVecsY (buCst 524288) buFinY 20)
      (sel .rdx 4096 (packVecsY (buCst 4096) buFinY 13) (sel .rdx 4 (packVecsY (buCst 4) buFinY 4) (packVecsY (buCst 2) buFinY 3)))))
      (.block [.vop .vzeroupper]))

end VG.Impl.MlDsa.X86_64.Pack
