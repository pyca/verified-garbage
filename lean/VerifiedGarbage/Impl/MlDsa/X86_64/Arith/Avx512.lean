module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery

/-!
# ML-DSA on x86-64: the NTT, its inverse and a row's sum of products with AVX-512

Sixteen signed coefficients in each register, in `(-b q, b q)` for a `b` that
grows with the layers, as in the AVX2 code (`Lazy.lean`, `Montgomery.lean`).

A coefficient `x` is multiplied by `ζ` as Shoup does by a constant: with
`z = ζ` in `(-q/2, q/2)`, and `z' = z · 2³² / q` rounded from the table too,
the high doubleword `h` of `x z'` is about `x z / q`, so that `x z - h q`,
of which the low doublewords suffice, is the product, in `(-q/4, 5q/4)` for any
`x` (`zmul`). Only `h` needs the products of quadwords.

The table (`zTab`) has 124 rows of 64 bytes, and `r9` its address. Its zetas
are in the order `NTT` takes them, and `NTT⁻¹` reads them backwards.

* `len ≥ 16`: two layers at once, on four registers of coefficients 64 (or
  16) apart, with each zeta in a whole register (`zquad`).
* `len < 16`: a layer at a time (`zfwd`, `zfwd1`), in each group of 32
  coefficients. The coefficients of a group are in an order of their own after
  each layer: a layer permutes them so that each butterfly is between doublewords
  of the same place of two registers, and stores them in that order. For `len`
  of 8, 4 and 2 the permutation is the same one, `rot`; the last layer
  puts the coefficients back in order.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith.Avx512

open VG VG.X86_64
open VG.Impl.MlKem.X86_64 (rcxLoop)

/-! ## The table -/

/-- The place of the doubleword that a permutation puts at place `p` of two
registers: the top four bits of `p`, rotated by one. -/
def rot (p : Nat) : Nat := p % 2 + 2 * (p / 4) + 16 * (p / 2 % 2)

/-- `p` with its lowest and its highest bit exchanged. -/
def swp (p : Nat) : Nat := p % 16 / 2 * 2 + p / 16 + 16 * (p % 2)

/-- The coefficient (of its group) at place `p` in the layer `8 / 2ˡ`. -/
def place : Nat → Nat → Nat
  | 0, p => rot p
  | l + 1, p => place l (rot p)

/-- What a doubleword of the table is. -/
inductive Cst
  /-- `q`. -/
  | q
  /-- The index `i` of a permutation. -/
  | ix (i : Nat)
  /-- The multiple of `q` subtracted from an `x` with `⌊x / 2²³⌋ = i` modulo 32: `i q`, or for a negative `x` `(i - 33) q`. -/
  | kq (i : Nat)
  /-- The constant `zc k`, in `(-q/2, q/2)`. -/
  | z (k : Nat)
  /-- `z k` times `2³² / q`, rounded. -/
  | zn (k : Nat)
  deriving DecidableEq, Inhabited

/-- The constants of `Cst.z`, in `[0, q)`: the zeta `k`, or for `k = 256` zeta 1 times `2³²/256`, and for `k = 257` `2³²/256`. -/
def zc (k : Nat) : Nat := if k = 256 then 294725 else if k = 257 then 16382 else 1753 ^ Spec.MlDsa.bitRev8 k % 8380417

/-- `c` in `[0, q)`, as a doubleword in `(-q/2, q/2)`. -/
def centered (c : Nat) : Nat := if c ≤ 4190208 then c else 2 ^ 32 - (8380417 - c)

/-- `centered c · 2³² / q`, rounded, as a doubleword. -/
def quot (c : Nat) : Nat := (2 ^ 33 * c + 8380417) / 16760834 % 2 ^ 32

def Cst.val : Cst → Nat
  | .q => 8380417
  | .ix i => i
  | .kq i => (if i < 16 then i * 8380417 else 2 ^ 32 - (33 - i) * 8380417)
  | .z k => centered (zc k)
  | .zn k => quot (zc k)

/-- Two rows for each `k` of `ks`, `z` and `zn`. -/
def zrows (ks : List Nat) (f : Nat → Nat → Nat) : List (List Cst) :=
  ks.flatMap fun k => [(List.range 16).map fun e => .z (f k e), (List.range 16).map fun e => .zn (f k e)]

/-- The two rows of the permutation `f`. -/
def ixrows (f : Nat → Nat) : List (List Cst) :=
  [(List.range 16).map fun e => .ix (f e), (List.range 16).map fun e => .ix (f (16 + e))]

/-- The zeta of place `p` in group `j` of the last layer. -/
def zlast (j p : Nat) : Nat := 128 + (32 * j + place 2 (swp p)) / 2

/-- The rows of the table. In the last layer, whose zetas differ within a pair, `zn` has a row for the even
places and one for the odd places, at the even ones. -/
def rows : List (List Cst) :=
  [(List.range 16).map fun _ => .q, (List.range 16).map fun e => .ix (e / 2 * 2 + 1 + 16 * (e % 2)),
    (List.range 16).map fun e => .kq e, (List.range 16).map fun e => .kq (16 + e)] ++
  ixrows rot ++ ixrows swp ++ ixrows (fun p => swp (rot p)) ++ ixrows (fun p => 31 - place 2 (swp p)) ++
  zrows [1, 2, 3] (fun k _ => k) ++
  zrows [4, 8, 9, 5, 10, 11, 6, 12, 13, 7, 14, 15] (fun k _ => k) ++ zrows [256, 257] (fun k _ => k) ++
  (List.range 3).flatMap (fun l =>
    zrows (List.range 8) (fun j p => 16 * 2 ^ l + (32 * j + place l p) / (16 / 2 ^ l)) ++
      ixrows (fun p => place 2 (if l = 0 then 31 - p else p))) ++
  (List.range 8).flatMap fun j => [(List.range 16).map fun p => .z (zlast j p), (List.range 16).map fun p => .zn (zlast j (p / 2 * 2)),
    (List.range 16).map fun p => .zn (zlast j (p / 2 * 2 + 1))]

/-- The table, four coefficients in two words. -/
def zTab : List (BitVec 64) :=
  rows.flatMap fun r => (List.range 8).map fun i =>
    BitVec.ofNat 64 ((r.getD (2 * i) .q).val + 2 ^ 32 * (r.getD (2 * i + 1) .q).val)

/-- The name of the table. -/
def zTbl : String := "VG_MLDSA_ZETAS_AVX512"

/-! ## Instructions -/

/-- `op d, a, b`. -/
def zb (op : ZBinOp) (d a b : XReg) : Instr := .zop (.zbin op d a b)

/-- `d ← a`. -/
def zmov (d a : XReg) : Instr := .zop (.vmovdqa64 d a)

/-- Row `k` of the table to `d`. -/
def zrow (d : XReg) (k : Nat) : Instr := .vmovdqu32Tbl d { base := .r9, disp := 64 * k } zTbl zTab

/-- Row `k` of the table from `r8` to `d`. -/
def zrow8 (d : XReg) (k : Nat) : Instr := .vmovdqu32Tbl d { base := .r9, index := some .r8, disp := 64 * k } zTbl zTab

/-- The sixteen coefficients `k` registers after `rdx` to `d`, and back. -/
def zload (d : XReg) (k : Nat) : Instr := .vmovdqu32Load d (at_ .rdx (64 * k))
def zstore (k : Nat) (r : XReg) : Instr := .vmovdqu32Store (at_ .rdx (64 * k)) r

/-- `d ← d · ζ`, with the zetas `z`. The even doublewords of `n0` and `n1` have the `zn` of the zetas at the
even and at the odd places (`xmm9` has the indices of the high doublewords of the products). -/
def zmul (d z n0 n1 : XReg) : List Instr :=
  [.zop (.vshift .vpsrlq .xmm4 d 32), zb .vpmuldq .xmm2 d n0, zb .vpmuldq .xmm4 .xmm4 n1, .zop (.vpermt2d .xmm2 .xmm9 .xmm4),
    zb .vpmulld d d z, zb .vpmulld .xmm2 .xmm2 .xmm15, zb .vpsubd d d .xmm2]

/-- The butterflies of Algorithm 41, `a ← a + ζ b` and `o ← a - ζ b`. -/
def zbf (a b o z zn : XReg) : List Instr := zmul b z zn zn ++ [zb .vpsubd o a b, zb .vpaddd a a b]

/-- Those of Algorithm 42, `a ← a + b` and `o ← ζ (b - a)`. -/
def zibf (a b o z zn : XReg) : List Instr := [zb .vpsubd o b a, zb .vpaddd a a b] ++ zmul o z zn zn

/-- The doublewords of `xmm0` and `xmm3` that the indices `i` and `j` choose, to
`xmm0` and `xmm1`. -/
def zperm (i j : XReg) : List Instr :=
  [zmov .xmm1 .xmm0, .zop (.vpermt2d .xmm1 j .xmm3), .zop (.vpermt2d .xmm0 i .xmm3)]

/-- `x ← x mod q` for `x` in `(-11q, 11q)`: a multiple of `q` that `⌊x / 2²³⌋`
chooses leaves `[0, 2q)`. -/
def zred (x : XReg) : List Instr :=
  [.zop (.vshift .vpsrlq .xmm4 x 23), zmov .xmm2 .xmm10, .zop (.vpermt2d .xmm2 .xmm4 .xmm11), zb .vpsubd x x .xmm2,
    zb .vpsubd .xmm2 x .xmm15, zb .vpminud x x .xmm2]

/-- `x ← x mod q` for `x` in `(-q, 2q)`. -/
def zcadd (x : XReg) : List Instr :=
  [zb .vpaddd .xmm2 x .xmm15, zb .vpminud x x .xmm2, zb .vpsubd .xmm2 x .xmm15, zb .vpminud x x .xmm2]

/-- `rdx` at the first coefficient. -/
def zfirst : Instr := .mov .rdx (.reg .rdi)

/-- `r8` at row `k` of the table. -/
def zat (k : Nat) : Instr := .mov32 .r8 (.imm (BitVec.ofNat 32 (64 * k)))

/-- `k` registers (or rows) on, and back. -/
def zadd (r : Reg) (k : Nat) : Instr := .alu .add r (.imm (BitVec.ofNat 32 (64 * k)))
def zsub (k : Nat) : Instr := .alu .sub .r8 (.imm (BitVec.ofNat 32 (64 * k)))

/-- The address of the table, `q` and the indices of `zmul`, the first coefficient and row `k`. -/
def zpro (k : Nat) : List Instr := [.leaSym .r9 zTbl, zrow .xmm15 0, zrow .xmm9 1, zfirst, zat k]

/-- Three zetas, from row `r8`. -/
def zeta3 : List Instr :=
  [zrow8 .xmm7 0, zrow8 .xmm8 1, zrow8 .xmm10 2, zrow8 .xmm11 3, zrow8 .xmm12 4, zrow8 .xmm13 5]

/-- Four registers of coefficients `16 d` apart. -/
def zload4 (d : Nat) : List Instr := [zload .xmm0 0, zload .xmm1 d, zload .xmm5 (2 * d), zload .xmm6 (3 * d)]

/-! ## `NTT` -/

/-- Two layers on four registers, with the zeta of the first in `xmm7` and those of the second in `xmm10` and `xmm12`. -/
def zquad (d : Nat) : List Instr :=
  zload4 d ++ zbf .xmm0 .xmm5 .xmm3 .xmm7 .xmm8 ++ zbf .xmm1 .xmm6 .xmm5 .xmm7 .xmm8 ++
    zbf .xmm0 .xmm1 .xmm6 .xmm10 .xmm11 ++ zbf .xmm3 .xmm5 .xmm1 .xmm12 .xmm13 ++
    [zstore 0 .xmm0, zstore d .xmm6, zstore (2 * d) .xmm3, zstore (3 * d) .xmm1]

/-- A group of 32 coefficients in a layer with `len` of 8, 4 or 2. -/
def zfwd : List Instr :=
  [zload .xmm0 0, zload .xmm3 1] ++ zperm .xmm5 .xmm6 ++ [zrow8 .xmm13 0, zrow8 .xmm12 1] ++
    zbf .xmm0 .xmm1 .xmm3 .xmm13 .xmm12 ++ [zstore 0 .xmm0, zstore 1 .xmm3, zadd .rdx 2, zadd .r8 2]

/-- A group of the last layer, whose zetas differ within a pair. -/
def zfwd1 : List Instr :=
  [zload .xmm0 0, zload .xmm3 1] ++ zperm .xmm5 .xmm6 ++ [zrow8 .xmm13 0, zrow8 .xmm12 1, zrow8 .xmm14 2] ++
    zmul .xmm1 .xmm13 .xmm12 .xmm14 ++ [zb .vpsubd .xmm3 .xmm0 .xmm1, zb .vpaddd .xmm0 .xmm0 .xmm1] ++
    zred .xmm0 ++ zred .xmm3 ++ zperm .xmm7 .xmm8 ++ [zstore 0 .xmm0, zstore 1 .xmm1, zadd .rdx 2, zadd .r8 3]

/-- A loop of three iterations, counted in `rax`. -/
def rax3 (c : Prog isa) : Prog isa :=
  .seq (.block [.mov32 .rax (.imm 3)]) (.loop (.seq c (.block [.alu .sub .rax (.imm 1)])) .ne)

def ntt : Prog isa :=
  .seq (.block (zpro 12 ++ zeta3)) <| .seq (rcxLoop 4 (zquad 4 ++ [zadd .rdx 1])) <|
  .seq (.block [zfirst, zat 18]) <| .seq (rcxLoop 4 (zeta3 ++ zquad 1 ++ [zadd .rdx 4, zadd .r8 6])) <|
  .seq (.block [zrow .xmm5 4, zrow .xmm6 5, zat 46]) <|
  .seq (rax3 (.seq (.block [zfirst]) (.seq (rcxLoop 8 zfwd) (.block [zadd .r8 2])))) <|
  .seq (.block [zrow .xmm5 6, zrow .xmm6 7, zrow .xmm7 8, zrow .xmm8 9, zrow .xmm10 2, zrow .xmm11 3, zfirst]) <|
  .seq (rcxLoop 8 zfwd1) (.block yepi)

/-! ## `NTT⁻¹` -/

/-- Two layers of `NTT⁻¹` on four registers, with the zetas of `zquad`. -/
def zinv4 (z0 z1 : XReg) : List Instr :=
  zibf .xmm0 .xmm1 .xmm3 .xmm12 .xmm13 ++ zibf .xmm5 .xmm6 .xmm1 .xmm10 .xmm11 ++
    zibf .xmm0 .xmm5 .xmm6 z0 z1 ++ zibf .xmm3 .xmm1 .xmm5 z0 z1

def zstore4 (d : Nat) : List Instr :=
  [zstore 0 .xmm0, zstore d .xmm3, zstore (2 * d) .xmm6, zstore (3 * d) .xmm5]

/-- A group of 32 coefficients in the first layer. -/
def zinv1 : List Instr :=
  [zload .xmm0 0, zload .xmm3 1] ++ zperm .xmm5 .xmm6 ++
    [zb .vpaddd .xmm3 .xmm0 .xmm1, zb .vpsubd .xmm0 .xmm0 .xmm1, zrow8 .xmm13 0, zrow8 .xmm12 1, zrow8 .xmm14 2] ++
    zmul .xmm0 .xmm13 .xmm12 .xmm14 ++ zperm .xmm7 .xmm8 ++ [zstore 0 .xmm0, zstore 1 .xmm1, zadd .rdx 2, zsub 3]

/-- A group in a layer with `len` of 2, 4 or 8. -/
def zinv : List Instr :=
  [zload .xmm0 0, zload .xmm1 1, zrow8 .xmm13 0, zrow8 .xmm12 1, zb .vpaddd .xmm3 .xmm0 .xmm1,
    zb .vpsubd .xmm0 .xmm0 .xmm1] ++ zmul .xmm0 .xmm13 .xmm12 .xmm12 ++ zperm .xmm5 .xmm6 ++
    [zstore 0 .xmm0, zstore 1 .xmm1, zadd .rdx 2, zsub 2]

def nttInv : Prog isa :=
  .seq (.block (zpro 121 ++ [zrow .xmm5 10, zrow .xmm6 11, zrow .xmm7 6, zrow .xmm8 7])) <|
  .seq (rcxLoop 8 zinv1) <| .seq (.block [zadd .r8 1]) <|
  .seq (rax3 (.seq (.block [zrow8 .xmm5 0, zrow8 .xmm6 1, zsub 2, zfirst]) (rcxLoop 8 zinv))) <|
  .seq (.block [zfirst, zat 36]) <|
  .seq (rcxLoop 4 (zeta3 ++ zload4 1 ++ zinv4 .xmm7 .xmm8 ++ zstore4 1 ++ [zadd .rdx 4, zsub 6])) <|
  .seq (.block ([zfirst] ++ [zrow .xmm10 14, zrow .xmm11 15, zrow .xmm12 16, zrow .xmm13 17, zrow .xmm7 42,
    zrow .xmm8 43, zrow .xmm14 44])) <|
  .seq (rcxLoop 4 (zload4 4 ++ zinv4 .xmm7 .xmm8 ++ [zrow .xmm1 45] ++ zmul .xmm0 .xmm14 .xmm1 .xmm1 ++
    zmul .xmm3 .xmm14 .xmm1 .xmm1 ++ zcadd .xmm0 ++ zcadd .xmm3 ++ zcadd .xmm6 ++ zcadd .xmm5 ++ zstore4 4 ++ [zadd .rdx 1]))
    (.block yepi)

/-! ## A row's sum of products -/

/-- `q` and `-q⁻¹ mod 2³²` in the doublewords of `xmm15` and `xmm14`. -/
def zconsts : List Instr :=
  yconsts ++ [.zop (.vpbroadcastq .xmm15 .xmm15), .zop (.vpbroadcastq .xmm14 .xmm14)]

/-- The coefficients of `a[j]` and `b[j]`, and the odd ones of both at the even places. -/
def dotLoads (j : Nat) : List Instr :=
  [.vmovdqu32Load .xmm0 (at_ .r10 (1024 * j)), .vmovdqu32Load .xmm1 (at_ .rdx (1024 * j)),
    .vmovshdupLoad .xmm2 (at_ .r10 (1024 * j)), .vmovshdupLoad .xmm3 (at_ .rdx (1024 * j))]

/-- The `j`th product, as `Arith.dotOp`: the first one starts the sums, the others are added to them. -/
def dotOp : Nat → List Instr
  | 0 => [zb .vpmuludq .xmm5 .xmm0 .xmm1, zb .vpmuludq .xmm6 .xmm2 .xmm3]
  | _ + 1 => [zb .vpmuludq .xmm0 .xmm0 .xmm1, zb .vpmuludq .xmm2 .xmm2 .xmm3, zb .vpaddq .xmm5 .xmm5 .xmm0,
      zb .vpaddq .xmm6 .xmm6 .xmm2]

/-- `d ← d + m q`, whose low doublewords are 0. -/
def zredc (d : XReg) : List Instr :=
  [zb .vpmuludq .xmm2 d .xmm14, zb .vpmuludq .xmm2 .xmm2 .xmm15, zb .vpaddq d d .xmm2]

/-- The sums times `2⁻³²`, merged into the doublewords of `xmm5` and reduced to `[0, q)`. -/
def dotRed : List Instr :=
  zredc .xmm5 ++ ([.zop (.vshift .vpsrlq .xmm5 .xmm5 32)] : List Instr) ++ zredc .xmm6 ++
    [zb .vporq .xmm5 .xmm5 .xmm6, zb .vpsubd .xmm2 .xmm5 .xmm15, zb .vpminud .xmm5 .xmm5 .xmm2]

/-- Sixteen coefficients of the sum of the `c` products, scaled by `2⁻³²`. -/
def dotBody (c : Nat) : List Instr :=
  (List.range c).flatMap (fun j => dotLoads j ++ dotOp j) ++ dotRed ++
    [.vmovdqu32Store (at_ .r8 0) .xmm5, zadd .r8 1, zadd .r10 1, zadd .rdx 1]

/-- `vg_mldsa_dot{c}_avx512`: the sum of the `c` products scaled by `2⁻³²`. -/
def dot (c : Nat) : Prog isa :=
  .seq (.block (zconsts ++ [.mov .r8 (.reg .rdi), .mov .r10 (.reg .rsi)])) (.seq (rcxLoop 16 (dotBody c)) (.block yepi))

end VG.Impl.MlDsa.X86_64.Arith.Avx512
