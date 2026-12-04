module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Encode
public import VerifiedGarbage.Impl.MlKem.X86_64.Avx
public import VerifiedGarbage.Impl.Sha3.X86_64.X4

/-!
# ML-DSA on x86-64: `vg_mldsa_bit_unpack_avx2`

`bitUnpackAvx2(v = rdi, b = ecx, f = r8)` is `vg_mldsa_bit_unpack` for `b` of
`2¹⁷` and `2¹⁹`, eight coefficients at a time: fields of `d = 18` or `20`
bits, from `d` bytes. The low lane of a register is loaded from the start of
the `d` bytes and the high one from 16 bytes before their end, so that no load
leaves them. `vpshufb` puts the three bytes from the one field `j` starts in,
which hold all of it, in doubleword `j`, and `vpsrlvd` and `vpand` leave the
field. The coefficient is `b` minus it, plus `q` if that is negative. Every
address and branch depends only on the pointers and `b`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Pack

open VG.X86_64
open VG.Impl.MlKem.X86_64 (yconst)
open VG.Impl.Sha3.X86_64.X4 (vb)

/-- For `d` of 18 and 20, the mask of `vpshufb` and the counts of `vpsrlvd`. -/
def unpackTab : List (BitVec 64) :=
  [0x8004030280020100, 0x8008070680060504, 0x800b0a0980090807, 0x800f0e0d800d0c0b,
    0x0000000200000000, 0x0000000600000004, 0x0000000200000000, 0x0000000600000004,
    0x8004030280020100, 0x8009080780070605, 0x800a090880080706, 0x800f0e0d800d0c0b,
    0x0000000400000000, 0x0000000400000000, 0x0000000400000000, 0x0000000400000000]

/-- Its name. -/
def unpackTabName : String := "VG_MLDSA_UNPACK_TBL"

/-- The constants for fields of `d` bits: the mask (`ymm2`), the counts (`ymm3`), `2ᵈ - 1` (`ymm4`),
`b = 2ᵈ⁻¹` (`ymm5`) and `q` (`ymm6`). -/
def unpackCst (d : Nat) : List Instr :=
  [.leaSym .rax unpackTabName, .vmovdquTbl .xmm2 (at_ .rax (32 * (d - 18))) unpackTabName unpackTab,
    .vmovdquTbl .xmm3 (at_ .rax (32 * (d - 18) + 32)) unpackTabName unpackTab] ++
    yconst .xmm4 (BitVec.ofNat 32 (2 ^ d - 1)) ++ yconst .xmm5 (BitVec.ofNat 32 (2 ^ (d - 1))) ++ yconst .xmm6 qImm

/-- Eight coefficients, from the `d` bytes at `rdi` to `rsi`. -/
def unpackVec (d : Nat) : List Instr :=
  [.vmovdquLoad .l128 .xmm0 (at_ .rdi 0), .vmovdquLoad .l128 .xmm1 (at_ .rdi (d - 16)),
    .vop (.vinserti128 .xmm0 .xmm0 .xmm1 1), vb .vpshufb .xmm0 .xmm0 .xmm2, .vop (.vvar .vpsrlvd .l256 .xmm0 .xmm0 .xmm3),
    vb .vpand .xmm0 .xmm0 .xmm4, vb .vpsubd .xmm0 .xmm5 .xmm0, .vop (.vshift .psrad .l256 .xmm1 .xmm0 31),
    vb .vpand .xmm1 .xmm1 .xmm6, vb .vpaddd .xmm0 .xmm0 .xmm1, .vmovdquStore .l256 (at_ .rsi 0) .xmm0,
    .alu .add .rdi (.imm (BitVec.ofNat 32 d)), .alu .add .rsi (.imm 32), .alu .sub .rcx (.imm 1)]

def unpackVecs (d : Nat) : Prog isa :=
  .seq (.block (unpackCst d ++ ([.mov32 .rcx (.imm 32)] : List Instr))) (.loop (.block (unpackVec d)) .ne)

/-- `vg_mldsa_bit_unpack_avx2`. -/
def bitUnpackAvx2 : Prog isa :=
  .seq (.block [.mov32 .rcx (.reg .rcx), .mov .rsi (.reg .r8)])
    (.seq (sel .rcx 131072 (unpackVecs 18) (unpackVecs 20)) (.block [.vop .vzeroupper]))

end VG.Impl.MlDsa.X86_64.Pack
