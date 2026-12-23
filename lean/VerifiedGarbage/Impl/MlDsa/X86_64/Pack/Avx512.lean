module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Avx2
public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx512

/-!
# ML-DSA on x86-64: `vg_mldsa_bit_unpack` with AVX-512

`vg_mldsa_bit_unpack_avx512` decodes fields of 18 or 20 bits sixteen at a time,
from `2d` bytes. Two loads, of their first and of their last 32 bytes, stay
within them. `vpermw` puts the two words that hold field `j` in doubleword `j`,
a product with a power of two moves the field to its top, and a shift down
leaves it alone. Narrower fields, which signing and verification decode only
from keys, are `vg_mldsa_bit_unpack_avx2`'s.

Every address and branch depends only on the pointers and the width.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Pack.Avx512

open VG VG.X86_64
open VG.Impl.MlKem.X86_64 (at_ rcxLoop)
open VG.Impl.MlDsa.X86_64.Arith (yepi)
open VG.Impl.MlDsa.X86_64.Arith.Avx512 (zb zadd)
open VG.Impl.MlDsa.X86_64.Round.Avx512 (zconst zsh zst)

/-- Word `w` of the `2d` bytes, among those of the two loads. -/
def at2 (d w : Nat) : Nat := if w < 16 then w else 32 + w - d

/-- The indices of `vpermw` for fields of `d` bits, two for each field. -/
def ixw (d i : Nat) : Nat := at2 d (d * (i / 2) / 16 + i % 2)

/-- The factor of field `j`. -/
def fac (d j : Nat) : Nat := 2 ^ (32 - d - d * j % 16)

/-- The two rows for fields of `d` bits. -/
def rowsOf (d : Nat) : List (BitVec 64) :=
  ((List.range 8).map fun i => BitVec.ofNat 64 (ixw d (4 * i) + 2 ^ 16 * ixw d (4 * i + 1) + 2 ^ 32 * ixw d (4 * i + 2) +
    2 ^ 48 * ixw d (4 * i + 3))) ++
  (List.range 8).map fun i => BitVec.ofNat 64 (fac d (2 * i) + 2 ^ 32 * fac d (2 * i + 1))

def tab : List (BitVec 64) := rowsOf 18 ++ rowsOf 20

def tbl : String := "VG_MLDSA_UNPACK_AVX512"

def trow (d : XReg) (k : Nat) : Instr := .vmovdqu32Tbl d (at_ .rax (64 * k)) tbl tab

/-- Sixteen coefficients, from the `2d` bytes at `rdi` to `rsi`. -/
def vec (d : Nat) : List Instr :=
  [.vmovdquLoad .l256 .xmm0 (at_ .rdi 0), .vmovdquLoad .l256 .xmm1 (at_ .rdi (2 * d - 32)), .zop (.vshufi32x4 .xmm0 .xmm0 .xmm1 0x44),
    .zop (.vpermw .xmm0 .xmm2 .xmm0), zb .vpmulld .xmm0 .xmm0 .xmm3, zsh .vpsrld .xmm0 .xmm0 (32 - d),
    zb .vpsubd .xmm0 .xmm5 .xmm0, zb .vpaddd .xmm1 .xmm0 .xmm6, zb .vpminud .xmm0 .xmm0 .xmm1, zst .rsi .xmm0,
    .alu .add .rdi (.imm (BitVec.ofNat 32 (2 * d))), zadd .rsi 1]

/-- All of them, less from `B`, with the rows from `k`. -/
def vecs (B d k : Nat) : Prog isa :=
  .seq (.block ([.leaSym .rax tbl, trow .xmm2 k, trow .xmm3 (k + 1)] ++ zconst .xmm5 (BitVec.ofNat 32 B) ++ zconst .xmm6 qImm))
    (rcxLoop 16 (vec d))

/-- `vg_mldsa_bit_unpack_avx512`. -/
def bitUnpackZ : Prog isa :=
  .seq (.block [.mov32 .rcx (.reg .rcx), .mov .rsi (.reg .r8)])
    (.seq (sel .rcx 131072 (vecs 131072 18 0) (sel .rcx 524288 (vecs 524288 20 2)
      (sel .rcx 4096 (unpackVecs (buCst 4096) buFinY 13) (sel .rcx 4 (unpackVecs (buCst 4) buFinY 4) (unpackVecs (buCst 2) buFinY 3)))))
      (.block yepi))

def unpacker : Unpacker := ("vg_mldsa_bit_unpack_avx512", bitUnpackZ)

end VG.Impl.MlDsa.X86_64.Pack.Avx512
