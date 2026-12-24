module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv

/-!
# Short Weierstrass curves on x86-64: inversion with the update in IFMA lanes

`InvCfg.invI P` is `InvCfg.inv P` for six words (`P.seed` given), with the
update of `f`, `g`, `a`, `b` done by AVX-512 IFMA in the four lanes of `ymm`
registers while the next batch's divsteps run on the general-purpose
registers, one batch behind them.

* The numbers: `X j` (`ymm16 + j`, `j < 8`) holds limb `j` (52 bits, `j < 7`;
  the top one signed, plus `2^51`) of `f`, `g`, `a`, `b` in its lanes `0 … 3`.
* A batch's divsteps (`17` of `51`, then `18`) run on the low words of the
  previous batch's `f`, `g` in `r14`, `r15`, in chunks of `15` (`chunkR`):
  `pchunk`'s steps (`pstepL`, with `lea` for `g + f`), their low words and
  matrix in registers.
* The update by the matrix `(u, v, q, r)` (`update`): `X := (D X + A X' + T m) / 2^52`,
  where `X'` swaps lanes `0, 1` and `2, 3`, `D = (-2u, -2r, -u, -r)`,
  `A = (-2v, -2q, -v, -q)` (`build`, from `r9`–`r12` negated), and `T` is
  `a`'s and `b`'s Montgomery factor (`0` in lanes `0, 1`): `f, g := -M (f, g) / 2^51`
  exactly, and `a, b := -M (a, b) / 2^52` modulo `m`, which stays in `(-m, 2m)`
  as each row of `M` has `|u| + |v| ≤ 2^51`. Negative matrix entries take
  their operand off the high halves (the sign masks `MD`, `MA`), the top
  limb's `2^51` is taken off at limbs `7` and `6` (`UNB`, `UNB6`).
* The batch's update runs with the next batch's steps spread among them
  (`spread`); the next batch's low words (`lowWords`) are computed from the
  matrix and the low limbs of the update, as `-(M F >> 51)`.
* The first update is by `2^51 I` (the low words `-f`, `-g`), and each
  multiplies `a`'s factor by `2`: the seed is `2^19 R² mod m` (`seedOfI`).
* The end: `a` into the words at `sA`, the sign of `f` at the top of `sF`, then
  `InvCfg.finish`.

The registers: `rbx` (`~d`), `rax`, `rcx`, `rdx`, `rsi`, `r8`–`r15`;
`ymm6`–`ymm9`, `ymm11`–`ymm13`, `ymm16`–`ymm31`, none of `xmm0`–`xmm5` (the
caller's saved registers) or `xmm10`. The working area at `tbl` (`448`
bytes): `m`'s limbs (`MT`), `m' = -m⁻¹ mod 2^64` (`MI`), limbs `0 … 2` of the
update (`CW`), the low words' words (`ST`), constants and the batches' count.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

namespace InvIfma

/-! ## Registers and slots -/

/-- Vector register `n` (`6`–`9`, `11`–`13`, `16`–`31`). -/
def vr : Nat → VReg
  | 6 => .lo .xmm6 | 7 => .lo .xmm7 | 8 => .lo .xmm8 | 9 => .lo .xmm9
  | 11 => .lo .xmm11 | 12 => .lo .xmm12 | 13 => .lo .xmm13
  | 16 => .hi .xmm16 | 17 => .hi .xmm17 | 18 => .hi .xmm18 | 19 => .hi .xmm19
  | 20 => .hi .xmm20 | 21 => .hi .xmm21 | 22 => .hi .xmm22 | 23 => .hi .xmm23
  | 24 => .hi .xmm24 | 25 => .hi .xmm25 | 26 => .hi .xmm26 | 27 => .hi .xmm27
  | 28 => .hi .xmm28 | 29 => .hi .xmm29 | 30 => .hi .xmm30 | _ => .hi .xmm31

/-- Limb `j` of the four numbers. -/
def X (j : Nat) : VReg := vr (16 + j)
def rD : VReg := vr 24
def rA : VReg := vr 25
def rMD : VReg := vr 26
def rMA : VReg := vr 27
def rT : VReg := vr 28
def rO1 : VReg := vr 29
def rSum : VReg := vr 30
def rCarry : VReg := vr 31
def rTmp : VReg := vr 6
def rO2 : VReg := vr 7
def rLow : VReg := vr 8
def rUnb : VReg := vr 9
def rMask : VReg := vr 11
def rP2 : VReg := vr 12
def rUnb6 : VReg := vr 13

/-- The swapped limb's register at limb `j`: `rO1` and `rO2` in turn. -/
def oReg (j : Nat) : VReg := if j % 2 = 0 then rO1 else rO2

/-- The slots, from the working area `D`: `m`'s limbs (`8 × 32` bytes, lanes `(0, 0, m_j, m_j)`). -/
def oMT (D : Nat) : Nat := D
/-- `(0, 0, m', m')`. -/
def oMI (D : Nat) : Nat := D + 256
/-- Limbs `0 … 2` of the last update. -/
def oCW (D : Nat) : Nat := D + 288
/-- The low words' words: `f` (two) and `g` (two). -/
def oST (D : Nat) : Nat := D + 384
/-- `2^51`. -/
def oBS (D : Nat) : Nat := D + 416
/-- `2^52 - 1`. -/
def oMS (D : Nat) : Nat := D + 424
/-- The batches' count. -/
def oCnt (D : Nat) : Nat := D + 432
/-- The limbs at the end (`8 × 32` bytes). -/
def oXE (D : Nat) : Nat := D + 168

/-! ## Vector instructions -/

def mlo (d a b : VReg) : Instr := .eop (.vpmadd52 false d a b)
def mhi (d a b : VReg) : Instr := .eop (.vpmadd52 true d a b)
def mloM (d a : VReg) (o : Nat) : Instr := .evMadd52Load false d a (sc o)
def mhiM (d a : VReg) (o : Nat) : Instr := .evMadd52Load true d a (sc o)
def vadd (d a b : VReg) : Instr := .eop (.bin .vpaddq d a b)
def vsub (d a b : VReg) : Instr := .eop (.bin .vpsubq d a b)
def vand (d a b : VReg) : Instr := .eop (.bin .vpandq d a b)
def vxor (d a b : VReg) : Instr := .eop (.bin .vpxorq d a b)
def vor (d a b : VReg) : Instr := .eop (.bin .vporq d a b)
def vperm (d a : VReg) (o : BitVec 8) : Instr := .eop (.vpermq d a o)
def vsra (d a : VReg) (n : BitVec 8) : Instr := .eop (.vpsraq d a n)
def vsrl (d a : VReg) (n : BitVec 8) : Instr := .eop (.shift .vpsrlq d a n)
def vsll (d a : VReg) (n : BitVec 8) : Instr := .eop (.shift .vpsllq d a n)

/-! ## The update -/

/-- Limb `j` of the update: from the high halves of limb `j`'s products and
the low halves of limb `j + 1`'s, less the operands of negative entries, plus
the carry; limb `j + 1`'s swapped register into `on`. -/
def limb (D j : Nat) (o on : VReg) : List Instr :=
  [vand rTmp (X j) rMD, vand rLow o rMA, vadd rTmp rTmp rLow, vxor rSum rSum rSum, vxor rP2 rP2 rP2,
    mhi rSum rD (X j), mhi rP2 rA o, mhiM rSum rT (oMT D + 32 * j)] ++
  (if j < 7 then [vperm on (X (j + 1)) 0xb1, mlo rP2 rD (X (j + 1)), mlo rSum rA on, mloM rP2 rT (oMT D + 32 * (j + 1))]
    else []) ++
  [vadd rSum rSum rP2, vsub rSum rSum rTmp] ++
  (if j = 6 then [vsub rSum rSum rUnb6] else []) ++
  (if j < 7 then [vadd rSum rSum rCarry, vsra rCarry rSum 52, vand (X j) rSum rMask]
    else [vsub rSum rSum rUnb, vadd (X j) rSum rCarry])

/-- `X := (D X + A X' + T m) / 2^52`: limb `0`'s low halves (from `2^52 - 1`,
so that their carry counts `T m`'s low half) give `T` (`+ m'`, from `MI`) and
the first carry. -/
def update (D : Nat) : List Instr :=
  [vperm rO1 (X 0) 0xb1, .eop (.vmovdqa64 rLow rMask), mlo rLow rD (X 0), mlo rLow rA rO1, vsrl rCarry rLow 52,
    .evLoad rT (sc (oMI D)), mloM rT rLow (oMI D)] ++
  (List.range 8).flatMap fun j => limb D j (oReg j) (oReg (j + 1))

/-- Limbs `0 … 2` of the update into `CW`. -/
def cwStores (D : Nat) : List Instr := (List.range 3).map fun j => .evStore (sc (oCW D + 32 * j)) (X j)

/-! ## The matrix in lanes -/

/-- `dst = (2a, 2b, a, b)`, through `rTmp`, `rO2` and `rLow`. -/
def buildOne (dst : VReg) (a b : Reg) : List Instr :=
  [.eop (.vmovq rTmp a), .eop (.vmovq rO2 b), vperm rLow rO2 0x51, vor rLow rLow rTmp, vperm rTmp rTmp 0x44,
    vperm rO2 rO2 0x11, vor rTmp rTmp rO2, vadd dst rTmp rLow]

/-- `D`, `A` from `r9`–`r12` (negated), their sign masks, and `UNB`, `UNB6`. -/
def build (D : Nat) : List Instr :=
  buildOne rD .r9 .r12 ++ buildOne rA .r10 .r11 ++
  [vsra rMD rD 63, vsra rMA rA 63, vadd rLow rD rA, vsra rUnb rLow 1, .evBroadcastLoad rTmp (sc (oBS D)),
    vsub rUnb rUnb rTmp, vsll rUnb6 rLow 63, vsrl rUnb6 rUnb6 12]

def negs : List Instr := [.neg .r9, .neg .r10, .neg .r11, .neg .r12]

/-- The last batch's matrix (`18` steps) times `2^33`. -/
def shl33 : List Instr := [.shift .shl .r9 33, .shift .shl .r10 33, .shift .shl .r11 33, .shift .shl .r12 33]

/-! ## The next batch's low words -/

/-- Words `w0`, `w1` of a lane of `CW` (limbs `0 … 2`): `l0 + 2^52 l1`, `l1 / 2^12 + 2^40 l2`. -/
def lwWords (D lane w0 w1 : Nat) : List Instr :=
  [.mov .rcx (.mem (sc (oCW D + lane))), .mov .rax (.mem (sc (oCW D + 32 + lane))), .mov .rdx (.reg .rax),
    .shift .shl .rax 52, .alu .or .rcx (.reg .rax), .store (sc w0) .rcx, .shift .shr .rdx 12,
    .mov .rax (.mem (sc (oCW D + 64 + lane))), .shift .shl .rax 40, .alu .or .rdx (.reg .rax), .store (sc w1) .rdx]

/-- `dst = -((a F + b G) >> 51) mod 2^64`, from `F`'s and `G`'s two words at `ST`. -/
def lwOut (D : Nat) (a b dst : Reg) : List Instr :=
  [.mov .rcx (.mem (sc (oST D))), .mov .rax (.reg a), .mul .rcx, .mov .rsi (.reg .rax), .mov .r8 (.reg .rdx),
    .mov .rax (.mem (sc (oST D + 8))), .imul .rax a, .alu .add .r8 (.reg .rax),
    .mov .rax (.reg a), .shift .sar .rax 63, .alu .and .rax (.reg .rcx), .alu .sub .r8 (.reg .rax),
    .mov .rcx (.mem (sc (oST D + 16))), .mov .rax (.reg b), .mul .rcx, .alu .add .rsi (.reg .rax),
    .alu .adc .r8 (.reg .rdx),
    .mov .rax (.mem (sc (oST D + 24))), .imul .rax b, .alu .add .r8 (.reg .rax),
    .mov .rax (.reg b), .shift .sar .rax 63, .alu .and .rax (.reg .rcx), .alu .sub .r8 (.reg .rax),
    .shld .r8 .rsi 13, .neg .r8, .mov dst (.reg .r8)]

/-- `r14`, `r15`: the low words of the next batch's `f`, `g`. -/
def lowWords (D : Nat) : List Instr :=
  lwWords D 0 (oST D) (oST D + 8) ++ lwWords D 8 (oST D + 16) (oST D + 24) ++
  lwOut D .r9 .r10 .r14 ++ lwOut D .r11 .r12 .r15

/-! ## The divsteps -/

/-- `pstepCode`, with `t = g + f` by `lea`. -/
def pstepL (j : Nat) (g t : Reg) : List Instr :=
  [.lea t { base := g, index := some .r8 }, .mov .rdx (.reg g), .alu .sub .rdx (.reg .r8),
    .mov .rcx (.imm (-2)), .alu .sub .rcx (.reg .rbx), .mov .rsi (.reg g), .shift .shl .rsi (63 - j),
    .cmov .e t (.reg g), .alu .add .rsi (.reg .rbx), .cmov .b t (.reg .rdx), .cmov .b .r8 (.reg g),
    .cmov .b .rbx (.reg .rcx), .alu .add .r8 (.reg .r8), .alu .sub .rbx (.imm 2)]

/-- Steps `0 … n - 1`, the `g` row then moved back to `r13`. -/
def pstepsL (n : Nat) : List Instr :=
  (List.range n).flatMap (fun j => pstepL j (gReg j) (gReg (j + 1))) ++
    (if n % 2 = 1 then [.mov .r13 (.reg .rax)] else [])

/-- The rows' start from the low words in `r14`, `r15`. -/
def psetR : List Instr :=
  [.mov .r8 (.reg .r14), .alu .and .r8 (.imm 0x7fff), .movImm64 .rax (2 ^ 31), .alu .add .r8 (.reg .rax),
    .mov .r13 (.reg .r15), .alu .and .r13 (.imm 0x7fff), .movImm64 .rax (2 ^ 47), .alu .add .r13 (.reg .rax)]

/-- `r14 = (u r14 + v r15) >> n`, `r15 = (q r14 + r r15) >> n` (modulo `2^64`), through `rax`, `rdx`. -/
def plowR (n : Nat) : List Instr :=
  [.mov .rax (.reg .r14), .imul .rax .r8, .mov .rdx (.reg .r15), .imul .rdx .rcx, .alu .add .rax (.reg .rdx),
    .shift .shr .rax n, .imul .r14 .r13, .imul .r15 .rsi, .alu .add .r15 (.reg .r14), .shift .shr .r15 n,
    .mov .r14 (.reg .rax)]

/-- `pcol` by `imul`, through `rax` and `rdx`. -/
def pcolI (x y : Reg) : List Instr :=
  [.mov .rax (.reg .r13), .imul .rax x, .imul x .r8, .mov .rdx (.reg .rcx), .imul .rdx y, .alu .add x (.reg .rdx),
    .imul y .rsi, .alu .add y (.reg .rax)]

def pcompI : List Instr := pcolI .r9 .r11 ++ pcolI .r10 .r12

/-- A chunk of `n` steps from the low words in `r14`, `r15`. -/
def chunkR (n : Nat) (first last : Bool) : List Instr :=
  psetR ++ pstepsL n ++ pext ++ (if last then [] else plowR n) ++ (if first then pfirst else pcompI)

/-- A batch's `51` steps. -/
def stepsFull : List Instr :=
  chunkR 15 true false ++ chunkR 15 false false ++ chunkR 15 false false ++ chunkR 6 false true

/-- The last batch's `18` steps. -/
def stepsLast : List Instr := chunkR 15 true false ++ chunkR 3 false true

/-! ## Spreading the update among the steps -/

/-- How many of `m` instructions come before the `i + 1`-th of `n`. -/
def spreadAt (m n i : Nat) : Nat := min m (i * m / n + 1)

/-- `U` spread evenly among `S`, each in its order. -/
def spread (U S : List Instr) : List Instr :=
  (S.zipIdx.flatMap fun (s, i) =>
    let a := if i = 0 then 0 else spreadAt U.length S.length (i - 1)
    (U.drop a).take (spreadAt U.length S.length i - a) ++ [s]) ++
  U.drop (spreadAt U.length S.length (S.length - 1))

/-- A batch's update (with `CW`) and divsteps. -/
def iter (D : Nat) (steps : List Instr) : List Instr :=
  [.alu .xor .rbx (.imm (-1))] ++ spread (update D ++ cwStores D) steps ++ [.alu .xor .rbx (.imm (-1))]

/-- A batch of `51` steps, then the next's low words and matrix, and the count. -/
def batchFull (D : Nat) : List Instr :=
  iter D stepsFull ++ lowWords D ++ negs ++ build D ++ [.decMem (sc (oCnt D))]

/-- The batch of `18` steps. -/
def batchLast (D : Nat) : List Instr := iter D stepsLast ++ shl33 ++ negs ++ build D

/-! ## The start and the end -/

/-- Limb `j` of the six words at `src` into `rax`, through `rdx`; `rcx = 2^52 - 1`, `r8 = 2^51`. -/
def limbOf (src j : Nat) : List Instr :=
  match j with
  | 0 => [.mov .rax (.mem (sc src)), .alu .and .rax (.reg .rcx)]
  | 5 => [.mov .rax (.mem (sc (src + 32))), .shift .shr .rax 4, .alu .and .rax (.reg .rcx)]
  | 7 => [.mov .rax (.mem (sc (src + 40))), .shift .shr .rax 44, .alu .add .rax (.reg .r8)]
  | _ =>
    let w := 52 * j / 64
    [.mov .rax (.mem (sc (src + 8 * (w + 1)))), .mov .rdx (.mem (sc (src + 8 * w))),
      .shld .rax .rdx (64 - 52 * j % 64), .alu .and .rax (.reg .rcx)]

/-- The limbs of `m`, `x`, `0`, the seed into `X`; `CW`; `m`'s table and `m'`. -/
def stage (P : InvCfg) (sd md : Nat) : List Instr :=
  let D := P.tbl
  [.movImm64 .rax (2 ^ 51), .store (sc (oBS D)) .rax, .movImm64 .rax (2 ^ 52 - 1), .store (sc (oMS D)) .rax,
    .evBroadcastLoad rMask (sc (oMS D)), .movImm64 .rcx (2 ^ 52 - 1), .movImm64 .r8 (2 ^ 51)] ++
  ((List.range 8).flatMap fun j =>
    limbOf P.M.mo j ++ [.store (sc (D + 32 * j)) .rax] ++ limbOf P.base j ++ [.store (sc (D + 32 * j + 8)) .rax] ++
    limbOf sd j ++ [.store (sc (D + 32 * j + 24)) .rax] ++
    (if j = 7 then [.store (sc (D + 32 * j + 16)) .r8]
      else [.alu32 .xor .rax (.reg .rax), .store (sc (D + 32 * j + 16)) .rax])) ++
  (List.range 8).map (fun j => .evLoad (X j) (sc (D + 32 * j))) ++ cwStores D ++
  ((List.range 8).flatMap fun j =>
    [.mov .rax (.mem (sc (D + 32 * j)))] ++ (if j = 7 then [.alu .sub .rax (.reg .r8)] else []) ++
    [.store (sc (oMT D + 32 * j + 16)) .rax, .store (sc (oMT D + 32 * j + 24)) .rax, .alu32 .xor .rax (.reg .rax),
      .store (sc (oMT D + 32 * j)) .rax, .store (sc (oMT D + 32 * j + 8)) .rax]) ++
  [.mov .rax (.mem (sc md)), .store (sc (oMI D + 16)) .rax, .store (sc (oMI D + 24)) .rax,
    .alu32 .xor .rax (.reg .rax), .store (sc (oMI D)) .rax, .store (sc (oMI D + 8)) .rax]

/-- The start: the limbs, the first update's matrix `2^51 I`, the first low
words, `d = 1` and the count of full batches. -/
def start (P : InvCfg) (sd md : Nat) : List Instr :=
  stage P sd md ++
  [.movImm64 .r9 (2 ^ 51), .mov .r12 (.reg .r9), .alu32 .xor .r10 (.reg .r10), .alu32 .xor .r11 (.reg .r11)] ++
  lowWords P.tbl ++ negs ++ build P.tbl ++
  [.mov32 .rbx (.imm 1), .mov32 .rax (.imm 17), .store (sc (oCnt P.tbl)) .rax]

/-- Word `i` of `a` (seven, in two's complement) from its limbs `L j` at
`XE`, into `[sA + 8 i]`, through `rax`, `rcx` and `r8`. -/
def aWord (P : InvCfg) (i : Nat) : List Instr :=
  let L (j : Nat) : Src := .mem (sc (oXE P.tbl + 32 * j + 16))
  let st : List Instr := [.store (sc (P.sA + 8 * i)) .r8]
  match i with
  | 0 => [.mov .r8 L0, .mov .rax (L 1), .shift .shl .rax 52, .alu .or .r8 (.reg .rax)] ++ st
  | 1 => [.mov .r8 (L 1), .shift .shr .r8 12, .mov .rax (L 2), .shift .shl .rax 40, .alu .or .r8 (.reg .rax)] ++ st
  | 2 => [.mov .r8 (L 2), .shift .shr .r8 24, .mov .rax (L 3), .shift .shl .rax 28, .alu .or .r8 (.reg .rax)] ++ st
  | 3 => [.mov .r8 (L 3), .shift .shr .r8 36, .mov .rax (L 4), .shift .shl .rax 16, .alu .or .r8 (.reg .rax)] ++ st
  | 4 => [.mov .r8 (L 4), .shift .shr .r8 48, .mov .rax (L 5), .shift .shl .rax 4, .alu .or .r8 (.reg .rax),
      .mov .rax (L 6), .shift .shl .rax 56, .alu .or .r8 (.reg .rax)] ++ st
  | 5 => [.mov .rcx (L 7), .alu .sub .rcx (.reg .r9), .mov .r8 (L 6), .shift .shr .r8 8, .mov .rax (.reg .rcx),
      .shift .shl .rax 44, .alu .or .r8 (.reg .rax)] ++ st
  | _ => [.mov .r8 (.reg .rcx), .shift .sar .r8 20] ++ st
where L0 : Src := .mem (sc (oXE P.tbl + 16))

/-- The end: the last update; the sign of `f` into `r10`, then into the top
word of `sF`; `a`'s words into `sA`; `finish`. At the end `f` is `1`, `-1` or
(for `x = 0`, after an odd number of updates) `-m`, whose top limb is below
`-1`: the mask is all ones exactly when the top limb less `2^51` is `-1`, so
that `finish` selects `a = 0` for `x = 0`, as `finish` needs. -/
def finishI (P : InvCfg) : List Instr :=
  update P.tbl ++
  [.evStore (sc (oCW P.tbl)) (X 7), .mov .r10 (.mem (sc (oCW P.tbl))), .alu .sub .r10 (.mem (sc (oBS P.tbl))),
    .alu .add .r10 (.imm 1), .mov .rax (.reg .r10), .neg .rax, .alu .or .rax (.reg .r10), .shift .sar .rax 63,
    .alu .xor .rax (.imm (-1)), .mov .r10 (.reg .rax)] ++
  (List.range 8).map (fun j => .evStore (sc (oXE P.tbl + 32 * j)) (X j)) ++
  [.vop .vzeroupper, .movImm64 .r9 (2 ^ 51)] ++
  (List.range 7).flatMap (aWord P) ++
  [.store (sc (P.sF + 8 * P.M.n)) .r10] ++ P.finish

end InvIfma

namespace InvCfg

open InvIfma

variable (P : InvCfg)

/-- The seed of the inversion in lanes: `2^19 R² mod m`. -/
def seedOfI (m : Nat) : Nat := 2 ^ 19 * (2 ^ (64 * P.M.n)) ^ 2 % m

/-- `[acc] = [base]^(p - 2)`, for six words and a seed: `17` batches of `51`
divsteps and one of `18` (`885`), the updates in IFMA lanes. -/
def invI : Prog isa :=
  match P.seed with
  | some (sd, md) =>
    .seq (.block (start P sd md)) (.seq (.loop (.block (batchFull P.tbl)) .ne) (.block (batchLast P.tbl ++ finishI P)))
  | none => .block []

end InvCfg

end VG.Impl.Weierstrass.X86_64
