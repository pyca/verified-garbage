module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery

/-!
# ML-DSA on x86-64: the NTT, its inverse and a row's sum of products with AVX-512

Sixteen signed coefficients in each register, in `(-b q, b q)` for a `b` that
grows with the layers, as in the AVX2 code (`Shoup.lean`): `NTT` leaves its
output in `(-11q, 11q)`, and only `NTT⁻¹` reduces its own.

A coefficient `x` is multiplied by `ζ` as Shoup does by a constant: with
`z = ζ` in `(-q/2, q/2)`, and `z' = z · 2³² / q` rounded from the table too,
the high doubleword `h` of `x z'` is about `x z / q`, so that `x z - h q`,
of which the low doublewords suffice, is the product, in `(-q/4, 5q/4)` for any
`x` (`zmul`). Only `h` needs the products of quadwords.

The table (`zTab`) has 122 rows of 64 bytes, and `r9` its address. Its zetas
are in the order `NTT` takes them, and `NTT⁻¹` reads them backwards.

* `len ≥ 16`: `NTT⁻¹` does two layers at once, on four registers of
  coefficients 64 (or 16) apart. Each zeta is in a whole register.
* `len < 16`: a layer at a time, in each group of 32
  coefficients. The coefficients of a group are in an order of their own after
  each layer: a layer permutes them so that each butterfly is between doublewords
  of the same place of two registers, and keeps them in that order. For `len`
  of 8, 4 and 2 the permutation is the same one, `rot`; the last layer
  puts the coefficients back in order.

Both keep all coefficients in `zmm16`–`zmm31` (`zh`) from their loads to their
stores, a layer after the other, so that `NTT` reads them where they are
(`nttFrom`) and `ntt` calls it. `NTT⁻¹`'s layers with `len` of 2, 4 and 8
are one loop, whose zetas and permutations are rows from `r8`.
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
  [(List.range 16).map fun _ => .q, (List.range 16).map fun e => .ix (e / 2 * 2 + 1 + 16 * (e % 2))] ++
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

/-- The address of the table, `q` and the indices of `zmul`, and the first coefficient. -/
def zpro : List Instr := [.leaSym .r9 zTbl, zrow .xmm15 0, zrow .xmm9 1, zfirst]


/-! ## `NTT` -/

/-- The register of coefficients `16 i` to `16 i + 15` (in the order of a layer). -/
def zh : Nat → HReg
  | 0 => .xmm16 | 1 => .xmm17 | 2 => .xmm18 | 3 => .xmm19 | 4 => .xmm20 | 5 => .xmm21 | 6 => .xmm22 | 7 => .xmm23
  | 8 => .xmm24 | 9 => .xmm25 | 10 => .xmm26 | 11 => .xmm27 | 12 => .xmm28 | 13 => .xmm29 | 14 => .xmm30 | _ => .xmm31

/-- The sixteen coefficients `k` registers after `rdx` to `d`, and back. -/
def zhload (d : HReg) (k : Nat) : Instr := .e5Load (.hi d) (at_ .rdx (64 * k))
def zhstore (k : Nat) (r : HReg) : Instr := .e5Store (at_ .rdx (64 * k)) (.hi r)

/-- `d ← a`. -/
def zhmov (d : XReg) (a : HReg) : Instr := .e5op (.vmovdqa64 (.lo d) (.hi a))

/-- `d ← a - b` and `d ← a + b`. -/
def zhsub (d a : HReg) (b : XReg) : Instr := .e5op (.dbin .vpsubd (.hi d) (.hi a) (.lo b))
def zhadd (d a : HReg) (b : XReg) : Instr := .e5op (.dbin .vpaddd (.hi d) (.hi a) (.lo b))

/-- The doublewords of `d` and `b` that the indices `i` choose, to `d`. -/
def zhperm (d : VReg) (i : XReg) (b : HReg) : Instr := .e5op (.vpermt2d d (.lo i) (.hi b))

/-- The butterflies of Algorithm 41, `a ← a + ζ b` and `o ← a - ζ b`, with the zetas in `xmm13`
and their quotients in `xmm12` and `n1`. -/
def zhbf (a : HReg) (b : XReg) (o : HReg) (n1 : XReg) : List Instr :=
  zmul b .xmm13 .xmm12 n1 ++ [zhsub o a b, zhadd a a b]

/-- A layer with `len = 16 d`: `g` groups of `2 d` registers, each with the zeta of row `row k`. -/
def zlayer (d g : Nat) (row : Nat → Nat) : List Instr :=
  (List.range g).flatMap fun k => [zrow .xmm13 (row k), zrow .xmm12 (row k + 1)] ++
    (List.range d).flatMap fun j => zhmov .xmm3 (zh (2 * d * k + j + d)) :: zhbf (zh (2 * d * k + j)) .xmm3 (zh (2 * d * k + j + d)) .xmm12

/-- The doublewords of registers `2 k` and `2 k + 1` that the indices `i` and `j` choose, to
the first and to `xmm0`. -/
def zhpair (k : Nat) (i j : XReg) : List Instr :=
  [zhmov .xmm0 (zh (2 * k)), zhperm (.lo .xmm0) j (zh (2 * k + 1)), zhperm (.hi (zh (2 * k))) i (zh (2 * k + 1))]

/-- A layer with `len` of 8, 4 or 2, whose zetas are from row `r`. -/
def zfwd (r : Nat) : List Instr :=
  (List.range 8).flatMap fun k => zhpair k .xmm5 .xmm6 ++ [zrow .xmm13 (r + 2 * k), zrow .xmm12 (r + 2 * k + 1)] ++
    zhbf (zh (2 * k)) .xmm0 (zh (2 * k + 1)) .xmm12

/-- The last layer, whose zetas differ within a pair, and the stores. -/
def zfwd1 : List Instr :=
  (List.range 8).flatMap fun k => zhpair k .xmm5 .xmm6 ++
    [zrow .xmm13 (98 + 3 * k), zrow .xmm12 (99 + 3 * k), zrow .xmm14 (100 + 3 * k)] ++
    zhbf (zh (2 * k)) .xmm0 (zh (2 * k + 1)) .xmm14 ++ zhpair k .xmm7 .xmm8 ++
    [zhstore (2 * k) (zh (2 * k)), zstore (2 * k + 1) .xmm0]

/-- A loop of three iterations, counted in `rax`. -/
def rax3 (c : Prog isa) : Prog isa :=
  .seq (.block [.mov32 .rax (.imm 3)]) (.loop (.seq c (.block [.alu .sub .rax (.imm 1)])) .ne)

/-- `NTT` of the polynomial at `rdx`, to `rdi`. -/
def nttFrom : Prog isa :=
  .seq (.block (((List.range 16).map fun k => zhload (zh k) k) ++ zpro)) <|
  .seq (.block (zlayer 8 1 (fun _ => 10) ++ zlayer 4 2 (fun k => 12 + 2 * k) ++ zlayer 2 4 (fun k => 16 + 6 * k) ++
    zlayer 1 8 (fun k => 18 + 6 * (k / 2) + 2 * (k % 2)))) <|
  .seq (.block ([zrow .xmm5 2, zrow .xmm6 3] ++ zfwd 44 ++ zfwd 62 ++ zfwd 80)) <|
  .seq (.block ([zrow .xmm5 4, zrow .xmm6 5, zrow .xmm7 6, zrow .xmm8 7] ++ zfwd1)) (.block yepi)

/-- `NTT` in place. -/
def ntt : Prog isa := inPlace "vg_mldsa_ntt_from_avx512" nttFrom

/-! ## `NTT⁻¹` -/

/-- `d ← a + b` and `d ← a - b`, of any of the thirty-two registers, and `d ← a`. -/
def zvadd (d a b : VReg) : Instr := .e5op (.dbin .vpaddd d a b)
def zvsub (d a b : VReg) : Instr := .e5op (.dbin .vpsubd d a b)
def zvmov (d a : VReg) : Instr := .e5op (.vmovdqa64 d a)

/-- `o ← x · ζ`, as `zmul`, into one of `zmm16`–`zmm31` (`x` is left a product of its own). -/
def zmulh (o : HReg) (x z n0 n1 : XReg) : List Instr :=
  (zmul x z n0 n1).take 6 ++ [zvsub (.hi o) (.lo x) (.lo .xmm2)]

/-- The first layer (`len = 1`) of the group of registers `2 k` and `2 k + 1`: from the order of the
coefficients to that of the next layer. The indices of the permutations are in `xmm5`–`xmm8`. -/
def zinv1 (k : Nat) : List Instr :=
  [zhmov .xmm1 (zh (2 * k)), zhperm (.lo .xmm1) .xmm6 (zh (2 * k + 1)), zhperm (.hi (zh (2 * k))) .xmm5 (zh (2 * k + 1)),
    zvsub (.lo .xmm0) (.hi (zh (2 * k))) (.lo .xmm1), zvadd (.hi (zh (2 * k))) (.hi (zh (2 * k))) (.lo .xmm1),
    zrow .xmm13 (119 - 3 * k), zrow .xmm12 (120 - 3 * k), zrow .xmm14 (121 - 3 * k)] ++
    zmulh (zh (2 * k + 1)) .xmm0 .xmm13 .xmm12 .xmm14 ++
    [zhmov .xmm1 (zh (2 * k + 1)), zhperm (.lo .xmm1) .xmm7 (zh (2 * k)), zhperm (.hi (zh (2 * k + 1))) .xmm8 (zh (2 * k)),
      zvmov (.hi (zh (2 * k))) (.lo .xmm1)]

/-- The group of registers `2 k` and `2 k + 1` in a layer with `len` of 2, 4 or 8, its zetas from row `r8`, and
the indices of its permutation in `xmm5` and `xmm6`. -/
def zinv (k : Nat) : List Instr :=
  [zrow8 .xmm13 (16 - 2 * k), zrow8 .xmm12 (17 - 2 * k),
    zvsub (.lo .xmm0) (.hi (zh (2 * k))) (.hi (zh (2 * k + 1))), zvadd (.hi (zh (2 * k))) (.hi (zh (2 * k))) (.hi (zh (2 * k + 1)))] ++
    zmulh (zh (2 * k + 1)) .xmm0 .xmm13 .xmm12 .xmm12 ++
    [zhmov .xmm1 (zh (2 * k + 1)), zhperm (.lo .xmm1) .xmm5 (zh (2 * k)), zhperm (.hi (zh (2 * k + 1))) .xmm6 (zh (2 * k)),
      zvmov (.hi (zh (2 * k))) (.lo .xmm1)]

/-- The butterfly of Algorithm 42 on registers `a` and `b`, `a ← a + b` and `b ← ζ (b - a)`. -/
def zibfh (a b : Nat) (z zn : XReg) : List Instr :=
  [zvsub (.lo .xmm0) (.hi (zh b)) (.hi (zh a)), zvadd (.hi (zh a)) (.hi (zh a)) (.hi (zh b))] ++ zmulh (zh b) .xmm0 z zn zn

/-- The layers with `len` of 16 and 32 on registers `4 t` to `4 t + 3`. -/
def zinv16 (t : Nat) : List Instr :=
  [zrow .xmm7 (34 - 6 * t), zrow .xmm8 (35 - 6 * t), zrow .xmm10 (36 - 6 * t), zrow .xmm11 (37 - 6 * t),
    zrow .xmm12 (38 - 6 * t), zrow .xmm13 (39 - 6 * t)] ++
  zibfh (4 * t) (4 * t + 1) .xmm12 .xmm13 ++ zibfh (4 * t + 2) (4 * t + 3) .xmm10 .xmm11 ++
  zibfh (4 * t) (4 * t + 2) .xmm7 .xmm8 ++ zibfh (4 * t + 1) (4 * t + 3) .xmm7 .xmm8

/-- The last layer of registers `a` and `b`, into `s` and `d`, its sums scaled by `xmm14` and `xmm1`,
reduced and stored. -/
def zinvLast (a b : Nat) (s d : XReg) : List Instr :=
  [zvsub (.lo d) (.hi (zh b)) (.hi (zh a)), zvadd (.lo s) (.hi (zh a)) (.hi (zh b))] ++ zmul d .xmm7 .xmm8 .xmm8 ++
    zmul s .xmm14 .xmm1 .xmm1 ++ zcadd s ++ zcadd d ++ [zstore a s, zstore b d]

/-- The layers with `len` of 64 and 128 on registers `t`, `t + 4`, `t + 8` and `t + 12`. -/
def zinv64 (t : Nat) : List Instr :=
  zibfh t (t + 4) .xmm12 .xmm13 ++ zibfh (t + 8) (t + 12) .xmm10 .xmm11 ++
    zinvLast t (t + 8) .xmm0 .xmm3 ++ zinvLast (t + 4) (t + 12) .xmm5 .xmm6

/-- `NTT⁻¹` of the polynomial at `rdi`, in place. -/
def nttInv : Prog isa :=
  .seq (.block ([zfirst] ++ ((List.range 16).map fun k => zhload (zh k) k) ++ zpro ++
    [zrow .xmm5 8, zrow .xmm6 9, zrow .xmm7 4, zrow .xmm8 5] ++ (List.range 8).flatMap zinv1 ++ [zat 96])) <|
  .seq (rax3 (.block ([zsub 18, zrow8 .xmm5 18, zrow8 .xmm6 19] ++ (List.range 8).flatMap zinv))) <|
  .seq (.block ((List.range 4).flatMap zinv16)) <|
  .seq (.block ([zrow .xmm10 12, zrow .xmm11 13, zrow .xmm12 14, zrow .xmm13 15, zrow .xmm7 40,
    zrow .xmm8 41, zrow .xmm14 42, zrow .xmm1 43] ++ (List.range 4).flatMap zinv64)) (.block yepi)

/-! ## A row's sum of products -/

/-- `q` and `-q⁻¹ mod 2³²` in the doublewords of `xmm15` and `xmm14`. -/
def zconsts : List Instr :=
  yconsts ++ [.zop (.vpbroadcastq .xmm15 .xmm15), .zop (.vpbroadcastq .xmm14 .xmm14)]

/-- The coefficients of `a[j]` and `b[j]`, and the odd ones of both at the even places. -/
def dotLoads (j : Nat) : List Instr :=
  [.vmovdqu32Load .xmm0 (at_ .r10 (1024 * j)), .vmovdqu32Load .xmm1 (at_ .rdx (1024 * j)),
    .vmovshdupLoad .xmm2 (at_ .r10 (1024 * j)), .vmovshdupLoad .xmm3 (at_ .rdx (1024 * j))]

/-- The `j`th product, as `Arith.dotOpS`: the first one starts the sums, the others are added to them. -/
def dotOp : Nat → List Instr
  | 0 => [zb .vpmuldq .xmm5 .xmm0 .xmm1, zb .vpmuldq .xmm6 .xmm2 .xmm3]
  | _ + 1 => [zb .vpmuldq .xmm0 .xmm0 .xmm1, zb .vpmuldq .xmm2 .xmm2 .xmm3, zb .vpaddq .xmm5 .xmm5 .xmm0,
      zb .vpaddq .xmm6 .xmm6 .xmm2]

/-- `d ← d + m q` for a signed `m`, whose low doublewords are 0. -/
def zredc (d : XReg) : List Instr :=
  [zb .vpmuludq .xmm2 d .xmm14, zb .vpmuldq .xmm2 .xmm2 .xmm15, zb .vpaddq d d .xmm2]

/-- The sums times `2⁻³²`, merged into the doublewords of `xmm5`, in `(-q, q)`. -/
def dotRed : List Instr :=
  zredc .xmm5 ++ ([.zop (.vshift .vpsrlq .xmm5 .xmm5 32)] : List Instr) ++ zredc .xmm6 ++
    [zb .vporq .xmm5 .xmm5 .xmm6]

/-- Sixteen coefficients of the sum of the `c` products, scaled by `2⁻³²`. -/
def dotBody (c : Nat) : List Instr :=
  (List.range c).flatMap (fun j => dotLoads j ++ dotOp j) ++ dotRed ++
    [.vmovdqu32Store (at_ .r8 0) .xmm5, zadd .r8 1, zadd .r10 1, zadd .rdx 1]

/-- `vg_mldsa_dot{c}_avx512`: the sum of the `c` products scaled by `2⁻³²`. -/
def dot (c : Nat) : Prog isa :=
  .seq (.block (zconsts ++ [.mov .r8 (.reg .rdi), .mov .r10 (.reg .rsi)])) (.seq (rcxLoop 16 (dotBody c)) (.block yepi))

end VG.Impl.MlDsa.X86_64.Arith.Avx512
