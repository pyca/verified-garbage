module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx512

/-!
# ML-DSA on x86-64: `vg_mldsa_row_pack` with AVX-512

`rowPackZ(t = rdi, s = rsi, pk = rdx, sk = rcx)` (`vg_mldsa_row_pack_avx512`)
does what `RowPack.lean`'s code does, 32 coefficients at a time, to 40 bytes at
`pk` and 52 at `sk`.

With `u = (t + s mod q) + 2¹² - 1`, the high bits are bits 13 to 22 of `u`, and
the field of the low ones is bits 0 to 12, inverted. Fields next to each other
come from merging: a mask (`sel`) takes the low bits of each quadword as they
are, and those above from further up. That joins the fields of two
coefficients, whose doublewords `vpermt2d` then puts together, and again those
of four. The quadwords that this leaves have 40 or 52 bits:

* 40 bits are five bytes, which a byte shuffle and `vpermw` gather.
* 52 bits are not whole bytes. Each quadword is rotated to where its bits are
  within a word of the output, so that `vpermw` can place its four words, those
  of the even and of the odd quadwords apart, and a mask takes each bit from the
  one or the other, inverted.

Every address and branch depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Round.RowPackZ

open VG VG.X86_64
open VG.Impl.MlKem.X86_64 (rcxLoop at_)
open VG.Impl.MlDsa.X86_64.Arith (yepi)
open VG.Impl.MlDsa.X86_64.Arith.Avx512 (zb zadd)
open VG.Impl.MlDsa.X86_64.Round.Avx512 (zconst zsh)

/-! ## The table -/

/-- 64 bits, those for which `f` holds. -/
def bitsQ (f : Nat → Bool) : BitVec 64 := (List.range 64).foldl (fun a t => bif f t then a ||| (1#64 <<< t) else a) 0

/-- A quadword of the values `f i` of `w` bits. -/
def packQ (w : Nat) (f : Nat → Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range (64 / w)).foldl (fun a i => a + 2 ^ (w * i) * f i) 0)

/-- The eight quadwords of a row, from their numbers. -/
def rowQ (f : Nat → BitVec 64) : List (BitVec 64) := (List.range 8).map f

/-- How far quadword `j` of 52 bits is rotated. -/
def rot (j : Nat) : Nat := 52 * j % 16

/-- The word that goes to word `w` of the output, of the quadwords with parity `p`. -/
def src (p w : Nat) : Nat :=
  let j := if 16 * w / 52 % 2 = p then 16 * w / 52 else (16 * w + 15) / 52
  (4 * j + (w - 52 * j / 16)) % 32

/-- The rows: the even doublewords; the low 20 bits of each quadword; the bytes of 40 bits, and their words; the low 26
bits of each quadword; the rotations; the words of the even and of the odd quadwords, and the bits of the even ones. -/
def tab : List (BitVec 64) :=
  rowQ (fun j => packQ 32 fun i => 2 * (2 * j + i)) ++
  rowQ (fun _ => bitsQ (· < 20)) ++
  rowQ (fun j => packQ 8 fun i => if 8 * (j % 2) + i < 10 then (8 * (j % 2) + i) / 5 * 8 + (8 * (j % 2) + i) % 5 else 128) ++
  rowQ (fun j => packQ 16 fun i => if 4 * j + i < 20 then (4 * j + i) / 5 * 8 + (4 * j + i) % 5 else 31) ++
  rowQ (fun _ => bitsQ (· < 26)) ++
  rowQ (fun j => BitVec.ofNat 64 (rot j)) ++
  rowQ (fun j => packQ 16 fun i => src 0 (4 * j + i)) ++
  rowQ (fun j => packQ 16 fun i => src 1 (4 * j + i)) ++
  rowQ (fun j => bitsQ fun t => (64 * j + t) / 52 % 2 == 0)

def tbl : String := "VG_MLDSA_ROW_PACK_AVX512"

/-- Row `k` to `d`. -/
def trow (d : XReg) (k : Nat) : Instr := .vmovdqu32Tbl d (at_ .r11 (64 * k)) tbl tab

/-! ## The code -/

/-- The bits of `x` that `m` has, and in the place of the others those `n` further up in the quadword. -/
def sel (x m : XReg) (n : Nat) : List Instr := [zsh .vpsrlq .xmm1 x n, .zop (.vpternlogd x .xmm1 m 0xE4)]

/-- `u` of the sixteen coefficients at `64 k`, to `d`. -/
def uOf (d : XReg) (k : Nat) : List Instr :=
  [.vmovdqu32Load d (at_ .rdi (64 * k)), .vmovdqu32Load .xmm0 (at_ .rsi (64 * k)), zb .vpaddd d d .xmm0,
    zb .vpsubd .xmm0 d .xmm15, zb .vpminud d d .xmm0, zb .vpaddd d d .xmm14]

/-- The high bits of 32 coefficients, next to each other in `xmm1`. -/
def hi : List Instr :=
  ([zsh .vpsrlq .xmm0 .xmm3 13] ++ sel .xmm0 .xmm12 22) ++ (([zsh .vpsrlq .xmm2 .xmm4 13] ++ sel .xmm2 .xmm12 22) ++
    ([.zop (.vpermt2d .xmm0 .xmm13 .xmm2)] ++ (sel .xmm0 .xmm9 12 ++ [zb .vpshufb .xmm0 .xmm0 .xmm10, .zop (.vpermw .xmm1 .xmm11 .xmm0)])))

/-- The fields of their low bits, next to each other in `xmm0`. -/
def lo : List Instr :=
  sel .xmm3 .xmm7 19 ++ (sel .xmm4 .xmm7 19 ++ ([.zop (.vpermt2d .xmm3 .xmm13 .xmm4)] ++ (sel .xmm3 .xmm8 6 ++
    ([trow .xmm2 5, .zop (.vprolvq .xmm3 .xmm3 .xmm2)] ++
      [trow .xmm0 6, .zop (.vpermw .xmm0 .xmm0 .xmm3), trow .xmm1 7, .zop (.vpermw .xmm1 .xmm1 .xmm3),
        trow .xmm2 8, .zop (.vpternlogd .xmm0 .xmm1 .xmm2 0x1B)]))))

/-- 32 coefficients. -/
def step : List Instr :=
  (uOf .xmm3 0 ++ uOf .xmm4 1) ++ (hi ++ ([.kStore8 (at_ .rdx 0) .rax .xmm1] ++ (lo ++ ([.kStore8 (at_ .r9 0) .r8 .xmm0] ++
    [zadd .rdi 2, zadd .rsi 2, .alu .add .rdx (.imm 40), .alu .add .r9 (.imm 52)]))))

/-- The constants. -/
def csts : List Instr :=
  zconst .xmm15 qImm ++ (zconst .xmm14 4095 ++ (zconst .xmm12 1023 ++ (zconst .xmm7 8191 ++
    ([.leaSym .r11 tbl] ++ ([trow .xmm13 0] ++ ([trow .xmm9 1] ++ ([trow .xmm10 2] ++ ([trow .xmm11 3] ++ ([trow .xmm8 4] ++
      ([.movImm64 .rax (BitVec.ofNat 64 (2 ^ 40 - 1))] ++ [.movImm64 .r8 (BitVec.ofNat 64 (2 ^ 52 - 1))]))))))))))

/-- `vg_mldsa_row_pack_avx512`. -/
def rowPackZ : Prog isa :=
  .seq (.block ([.mov .r9 (.reg .rcx)] ++ csts)) (.seq (rcxLoop 8 step) (.block yepi))

end VG.Impl.MlDsa.X86_64.Round.RowPackZ
