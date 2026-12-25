module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv
public import VerifiedGarbage.Impl.Weave

/-!
# Short Weierstrass curves on x86-64: inversion with the update in IFMA lanes

`InvCfg.invI P` is `InvCfg.inv P` for six or nine words (`P.seed` given),
with the update of `f`, `g`, `a`, `b` done by AVX-512 IFMA in the four lanes
of `ymm` registers while the next batch's divsteps run on the
general-purpose registers, one batch behind them. Its shape (`Shape`) is
P-384's for six words and P-521's for nine.

* The numbers: `X j` (`ymm16 + j`, `j < L`: `8` limbs for six words, `11`
  for nine) holds limb `j` (52 bits, `j < L - 1`; the top one signed, plus
  `2^51`) of `f`, `g`, `a`, `b` in its lanes `0 … 3`.
* A batch's divsteps (`full` batches of `51`, then one of `lastN`: `17` and
  `18` for six words, `23` and `28` for nine) run on the low words of the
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
  limb's `2^51` is taken off at limbs `L - 1` and `L - 2` (`UNB`, and `UNB6`
  from the slot `oU6`).
* The batch's update runs with the next batch's steps spread among them
  (`Impl.Weave.weave`); the next batch's low words (`lowWords`) are computed from the
  matrix and the low limbs of the update, as `-(M F >> 51)`.
* The first update is by `2^51 I` (the low words `-f`, `-g`), and each
  multiplies `a`'s factor by `2`: the seed is `2^(full + 2) R² mod m`
  (`seedOfI`).
* The end: `a` into the words at `sA`, the sign of `f` at the top of `sF`, then
  `InvCfg.finish`.

The registers: `rbx` (`~d`), `rax`, `rcx`, `rdx`, `rsi`, `r8`–`r15`;
`ymm6`–`ymm9`, `ymm11`–`ymm31`, none of `xmm0`–`xmm5` (the caller's saved
registers) or `xmm10`. The working area at `tbl` (`32 L + 184` bytes, within
the `64 n + 64` of `InvCfg.inv`'s): `m`'s limbs (`MT`), `m' = -m⁻¹ mod 2^64`
(`MI`), limbs `0 … 2` of the update (`CW`), the low words' words (`ST`, then
`UNB6` until the next update), constants and the batches' count.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

namespace InvIfma

/-! ## Shapes -/

/-- The shape of an inversion: `L` limbs of `52` bits for `W` words, `full`
batches of `51` divsteps and a last one of `lastN` (`15 < lastN ≤ 30`). -/
structure Shape where
  L : Nat
  W : Nat
  full : Nat
  lastN : Nat

/-- Six words (P-384): `17 · 51 + 18 = 885` divsteps. -/
def Shape.p384 : Shape := ⟨8, 6, 17, 18⟩

/-- Nine words (P-521): `23 · 51 + 28 = 1201` divsteps. -/
def Shape.p521 : Shape := ⟨11, 9, 23, 28⟩

/-- The shape for `n` words. -/
def Shape.ofN (n : Nat) : Shape := if n = 9 then .p521 else .p384

/-! ## Registers and slots -/

/-- Vector register `n` (`6`–`9`, `11`–`31`). -/
def vr : Nat → VReg
  | 6 => .lo .xmm6 | 7 => .lo .xmm7 | 8 => .lo .xmm8 | 9 => .lo .xmm9
  | 11 => .lo .xmm11 | 12 => .lo .xmm12 | 13 => .lo .xmm13 | 14 => .lo .xmm14 | 15 => .lo .xmm15
  | 16 => .hi .xmm16 | 17 => .hi .xmm17 | 18 => .hi .xmm18 | 19 => .hi .xmm19
  | 20 => .hi .xmm20 | 21 => .hi .xmm21 | 22 => .hi .xmm22 | 23 => .hi .xmm23
  | 24 => .hi .xmm24 | 25 => .hi .xmm25 | 26 => .hi .xmm26 | 27 => .hi .xmm27
  | 28 => .hi .xmm28 | 29 => .hi .xmm29 | 30 => .hi .xmm30 | _ => .hi .xmm31

/-- Limb `j` of the four numbers (`j < 11`). -/
def X (j : Nat) : VReg := vr (16 + j)
def rD : VReg := vr 27
def rA : VReg := vr 28
def rMD : VReg := vr 29
def rMA : VReg := vr 30
def rT : VReg := vr 31
def rO1 : VReg := vr 6
def rSum : VReg := vr 7
def rCarry : VReg := vr 8
def rTmp : VReg := vr 9
def rO2 : VReg := vr 11
def rLow : VReg := vr 12
def rUnb : VReg := vr 13
def rMask : VReg := vr 14
def rP2 : VReg := vr 15

/-- The swapped limb's register at limb `j`: `rO1` and `rO2` in turn. -/
def oReg (j : Nat) : VReg := if j % 2 = 0 then rO1 else rO2

variable (S : Shape)

/-- The slots, from the working area `D`: `m`'s limbs (`L × 32` bytes, lanes `(0, 0, m_j, m_j)`). -/
def oMT (D : Nat) : Nat := D
/-- `(0, 0, m', m')`. -/
def oMI (D : Nat) : Nat := D + 32 * S.L
/-- Limbs `0 … 2` of the last update. -/
def oCW (D : Nat) : Nat := D + 32 * S.L + 32
/-- The low words' words: `f` (two) and `g` (two); then `UNB6` (`oU6`). -/
def oST (D : Nat) : Nat := D + 32 * S.L + 128
/-- `UNB6`, from the matrix to the next update, in the low words' slot. -/
def oU6 (D : Nat) : Nat := oST S D
/-- `2^51`. -/
def oBS (D : Nat) : Nat := D + 32 * S.L + 160
/-- `2^52 - 1`. -/
def oMS (D : Nat) : Nat := D + 32 * S.L + 168
/-- The batches' count. -/
def oCnt (D : Nat) : Nat := D + 32 * S.L + 176
/-- The limbs at the end (`L × 32` bytes), past `a`'s `W + 1` words at `sA` (`InvCfg.sA`). -/
def oXE (D : Nat) : Nat := D + 24 * (S.W + 1)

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
  (if j < S.L - 1 then
    [vperm on (X (j + 1)) 0xb1, mlo rP2 rD (X (j + 1)), mlo rSum rA on, mloM rP2 rT (oMT D + 32 * (j + 1))]
    else []) ++
  [vadd rSum rSum rP2, vsub rSum rSum rTmp] ++
  (if j = S.L - 2 then [.evLoad rLow (sc (oU6 S D)), vsub rSum rSum rLow] else []) ++
  (if j < S.L - 1 then [vadd rSum rSum rCarry, vsra rCarry rSum 52, vand (X j) rSum rMask]
    else [vsub rSum rSum rUnb, vadd (X j) rSum rCarry])

/-- `X := (D X + A X' + T m) / 2^52`: limb `0`'s low halves (from `2^52 - 1`,
so that their carry counts `T m`'s low half) give `T` (`+ m'`, from `MI`) and
the first carry. -/
def update (D : Nat) : List Instr :=
  [vperm rO1 (X 0) 0xb1, .eop (.vmovdqa64 rLow rMask), mlo rLow rD (X 0), mlo rLow rA rO1, vsrl rCarry rLow 52,
    .evLoad rT (sc (oMI S D)), mloM rT rLow (oMI S D)] ++
  (List.range S.L).flatMap fun j => limb S D j (oReg j) (oReg (j + 1))

/-- Limbs `0 … 2` of the update into `CW`. -/
def cwStores (D : Nat) : List Instr := (List.range 3).map fun j => .evStore (sc (oCW S D + 32 * j)) (X j)

/-! ## The matrix in lanes -/

/-- `dst = (2a, 2b, a, b)`, through `rTmp`, `rO2` and `rLow`. -/
def buildOne (dst : VReg) (a b : Reg) : List Instr :=
  [.eop (.vmovq rTmp a), .eop (.vmovq rO2 b), vperm rLow rO2 0x51, vor rLow rLow rTmp, vperm rTmp rTmp 0x44,
    vperm rO2 rO2 0x11, vor rTmp rTmp rO2, vadd dst rTmp rLow]

/-- `D`, `A` from `r9`–`r12` (negated), their sign masks, `UNB`, and `UNB6` into its slot. -/
def build (D : Nat) : List Instr :=
  buildOne rD .r9 .r12 ++ buildOne rA .r10 .r11 ++
  [vsra rMD rD 63, vsra rMA rA 63, vadd rLow rD rA, vsra rUnb rLow 1, .evBroadcastLoad rTmp (sc (oBS S D)),
    vsub rUnb rUnb rTmp, vsll rLow rLow 63, vsrl rLow rLow 12, .evStore (sc (oU6 S D)) rLow]

def negs : List Instr := [.neg .r9, .neg .r10, .neg .r11, .neg .r12]

/-- The last batch's matrix (`lastN` steps) times `2^(51 - lastN)`. -/
def shlLast : List Instr :=
  [.shift .shl .r9 (51 - S.lastN), .shift .shl .r10 (51 - S.lastN), .shift .shl .r11 (51 - S.lastN),
    .shift .shl .r12 (51 - S.lastN)]

/-! ## The next batch's low words -/

/-- Words `w0`, `w1` of a lane of `CW` (limbs `0 … 2`): `l0 + 2^52 l1`, `l1 / 2^12 + 2^40 l2`. -/
def lwWords (D lane w0 w1 : Nat) : List Instr :=
  [.mov .rcx (.mem (sc (oCW S D + lane))), .mov .rax (.mem (sc (oCW S D + 32 + lane))), .mov .rdx (.reg .rax),
    .shift .shl .rax 52, .alu .or .rcx (.reg .rax), .store (sc w0) .rcx, .shift .shr .rdx 12,
    .mov .rax (.mem (sc (oCW S D + 64 + lane))), .shift .shl .rax 40, .alu .or .rdx (.reg .rax), .store (sc w1) .rdx]

/-- `dst = -((a F + b G) >> 51) mod 2^64`, from `F`'s and `G`'s two words at `ST`. -/
def lwOut (D : Nat) (a b dst : Reg) : List Instr :=
  [.mov .rcx (.mem (sc (oST S D))), .mov .rax (.reg a), .mul .rcx, .mov .rsi (.reg .rax), .mov .r8 (.reg .rdx),
    .mov .rax (.mem (sc (oST S D + 8))), .imul .rax a, .alu .add .r8 (.reg .rax),
    .mov .rax (.reg a), .shift .sar .rax 63, .alu .and .rax (.reg .rcx), .alu .sub .r8 (.reg .rax),
    .mov .rcx (.mem (sc (oST S D + 16))), .mov .rax (.reg b), .mul .rcx, .alu .add .rsi (.reg .rax),
    .alu .adc .r8 (.reg .rdx),
    .mov .rax (.mem (sc (oST S D + 24))), .imul .rax b, .alu .add .r8 (.reg .rax),
    .mov .rax (.reg b), .shift .sar .rax 63, .alu .and .rax (.reg .rcx), .alu .sub .r8 (.reg .rax),
    .shld .r8 .rsi 13, .neg .r8, .mov dst (.reg .r8)]

/-- `r14`, `r15`: the low words of the next batch's `f`, `g`. -/
def lowWords (D : Nat) : List Instr :=
  lwWords S D 0 (oST S D) (oST S D + 8) ++ lwWords S D 8 (oST S D + 16) (oST S D + 24) ++
  lwOut S D .r9 .r10 .r14 ++ lwOut S D .r11 .r12 .r15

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

/-- The last batch's `lastN` steps. -/
def stepsLast : List Instr := chunkR 15 true false ++ chunkR (S.lastN - 15) false true

/-- A batch's update (with `CW`) and divsteps. -/
def iter (D : Nat) (steps : List Instr) : List Instr :=
  [.alu .xor .rbx (.imm (-1))] ++ Impl.Weave.weave (update S D ++ cwStores S D) steps ++ [.alu .xor .rbx (.imm (-1))]

/-- The count of full batches left, in `xmm0`, less one, through `rax`: in a register rather than
in memory, so that it stays public where the working space's address is not known to the
constant-time check (after code that moves `rdi` by a register). -/
def cntDec : List Instr :=
  [.movqR .rax .xmm0, .alu .sub .rax (.imm 1), .xop (.movq .xmm0 .rax)]

/-- A batch of `51` steps, then the next's low words and matrix, and the count. -/
def batchFull (D : Nat) : List Instr :=
  iter S D stepsFull ++ lowWords S D ++ negs ++ build S D ++ cntDec

/-- The last batch. -/
def batchLast (D : Nat) : List Instr := iter S D (stepsLast S) ++ shlLast S ++ negs ++ build S D

/-! ## The start and the end -/

/-- Limb `j` of the `W` words at `src` into `rax`, through `rdx`; `rcx = 2^52 - 1`, `r8 = 2^51`. -/
def limbOf (src j : Nat) : List Instr :=
  let w := 52 * j / 64
  let b := 52 * j % 64
  if j = S.L - 1 then [.mov .rax (.mem (sc (src + 8 * w))), .shift .shr .rax b, .alu .add .rax (.reg .r8)]
  else if b = 0 then [.mov .rax (.mem (sc (src + 8 * w))), .alu .and .rax (.reg .rcx)]
  else if b + 52 ≤ 64 then [.mov .rax (.mem (sc (src + 8 * w))), .shift .shr .rax b, .alu .and .rax (.reg .rcx)]
  else
    [.mov .rax (.mem (sc (src + 8 * (w + 1)))), .mov .rdx (.mem (sc (src + 8 * w))),
      .shld .rax .rdx (64 - b), .alu .and .rax (.reg .rcx)]

/-- The limbs of `m`, `x`, `0`, the seed into `X`; `CW`; `m`'s table and `m'`. -/
def stage (P : InvCfg) (sd md : Nat) : List Instr :=
  let D := P.tbl
  [.movImm64 .rax (2 ^ 51), .store (sc (oBS S D)) .rax, .movImm64 .rax (2 ^ 52 - 1), .store (sc (oMS S D)) .rax,
    .evBroadcastLoad rMask (sc (oMS S D)), .movImm64 .rcx (2 ^ 52 - 1), .movImm64 .r8 (2 ^ 51)] ++
  ((List.range S.L).flatMap fun j =>
    limbOf S P.M.mo j ++ [.store (sc (D + 32 * j)) .rax] ++ limbOf S P.base j ++ [.store (sc (D + 32 * j + 8)) .rax] ++
    limbOf S sd j ++ [.store (sc (D + 32 * j + 24)) .rax] ++
    (if j = S.L - 1 then [.store (sc (D + 32 * j + 16)) .r8]
      else [.alu32 .xor .rax (.reg .rax), .store (sc (D + 32 * j + 16)) .rax])) ++
  (List.range S.L).map (fun j => .evLoad (X j) (sc (D + 32 * j))) ++ cwStores S D ++
  ((List.range S.L).flatMap fun j =>
    [.mov .rax (.mem (sc (D + 32 * j)))] ++ (if j = S.L - 1 then [.alu .sub .rax (.reg .r8)] else []) ++
    [.store (sc (oMT D + 32 * j + 16)) .rax, .store (sc (oMT D + 32 * j + 24)) .rax, .alu32 .xor .rax (.reg .rax),
      .store (sc (oMT D + 32 * j)) .rax, .store (sc (oMT D + 32 * j + 8)) .rax]) ++
  [.mov .rax (.mem (sc md)), .store (sc (oMI S D + 16)) .rax, .store (sc (oMI S D + 24)) .rax,
    .alu32 .xor .rax (.reg .rax), .store (sc (oMI S D)) .rax, .store (sc (oMI S D + 8)) .rax]

/-- The start: the limbs, the first update's matrix `2^51 I`, the first low
words, `d = 1` and the count of full batches. -/
def start (P : InvCfg) (sd md : Nat) : List Instr :=
  stage S P sd md ++
  [.movImm64 .r9 (2 ^ 51), .mov .r12 (.reg .r9), .alu32 .xor .r10 (.reg .r10), .alu32 .xor .r11 (.reg .r11)] ++
  lowWords S P.tbl ++ negs ++ build S P.tbl ++
  [.mov32 .rbx (.imm 1), .mov32 .rax (.imm (S.full : Int)), .xop (.movq .xmm0 .rax)]

/-- Word `i` of `a` (`W + 1`, in two's complement) from its limbs `L j` at
`XE`, into `[sA + 8 i]`, through `rax`, `rcx` and `r8`: the low limb's bits
from bit `a` and the next one's shifted up `b`; word `4` takes three limbs;
the word below the top takes the top limb less `2^51` into `rcx` (`r9 =
2^51`), and the top word is `rcx` shifted down. -/
def aWord (P : InvCfg) (i : Nat) : List Instr :=
  let L (j : Nat) : Src := .mem (sc (oXE S P.tbl + 32 * j + 16))
  let st : List Instr := [.store (sc (P.sA + 8 * i)) .r8]
  let k := 64 * i / 52
  let a := 64 * i - 52 * k
  let b := 52 * (k + 1) - 64 * i
  if i = 0 then [.mov .r8 (L 0), .mov .rax (L 1), .shift .shl .rax 52, .alu .or .r8 (.reg .rax)] ++ st
  else if i = 4 then
    [.mov .r8 (L 4), .shift .shr .r8 48, .mov .rax (L 5), .shift .shl .rax 4, .alu .or .r8 (.reg .rax),
      .mov .rax (L 6), .shift .shl .rax 56, .alu .or .r8 (.reg .rax)] ++ st
  else if i = S.W then [.mov .r8 (.reg .rcx), .shift .sar .r8 (64 * i - 52 * (S.L - 1))] ++ st
  else if k + 1 = S.L - 1 then
    [.mov .rcx (L (S.L - 1)), .alu .sub .rcx (.reg .r9), .mov .r8 (L k), .shift .shr .r8 a, .mov .rax (.reg .rcx),
      .shift .shl .rax b, .alu .or .r8 (.reg .rax)] ++ st
  else [.mov .r8 (L k), .shift .shr .r8 a, .mov .rax (L (k + 1)), .shift .shl .rax b, .alu .or .r8 (.reg .rax)] ++ st

/-- The end: the last update; the sign of `f` into `r10`, then into the top
two words of `sF` (a number of magnitude below `2^(64 n)`, of that sign);
`a`'s words into `sA`; `finish`. At the end `f` is `1`, `-1` or (for `x = 0`,
after an odd number of updates) `-m`, whose top limb is below `-1`: the mask
is all ones exactly when the top limb less `2^51` is `-1`, so that `finish`
selects `a = 0` for `x = 0`, as `finish` needs. -/
def finishI (P : InvCfg) : List Instr :=
  update S P.tbl ++
  [.evStore (sc (oCW S P.tbl)) (X (S.L - 1)), .mov .r10 (.mem (sc (oCW S P.tbl))),
    .alu .sub .r10 (.mem (sc (oBS S P.tbl))),
    .alu .add .r10 (.imm 1), .mov .rax (.reg .r10), .neg .rax, .alu .or .rax (.reg .r10), .shift .sar .rax 63,
    .alu .xor .rax (.imm (-1)), .mov .r10 (.reg .rax)] ++
  (List.range S.L).map (fun j => .evStore (sc (oXE S P.tbl + 32 * j)) (X j)) ++
  [.vop .vzeroupper, .movImm64 .r9 (2 ^ 51)] ++
  (List.range (S.W + 1)).flatMap (aWord S P) ++
  [.store (sc (P.sF + 8 * P.M.n)) .r10, .store (sc (P.sF + 8 * P.M.n - 8)) .r10] ++ P.finish

end InvIfma

namespace InvCfg

open InvIfma

variable (P : InvCfg)

/-- The shape of `P`'s inversion in lanes. -/
def shape : Shape := Shape.ofN P.M.n

/-- The seed of the inversion in lanes: `2^(full + 2) R² mod m`. -/
def seedOfI (m : Nat) : Nat := 2 ^ (P.shape.full + 2) * (2 ^ (64 * P.M.n)) ^ 2 % m

/-- `[acc] = [base]^(p - 2)`, for six or nine words and a seed: `full`
batches of `51` divsteps and one of `lastN`, the updates in IFMA lanes. -/
def invI : Prog isa :=
  match P.seed with
  | some (sd, md) =>
    .seq (.block (start P.shape P sd md))
      (.seq (.loop (.block (batchFull P.shape P.tbl)) .ne) (.block (batchLast P.shape P.tbl ++ finishI P.shape P)))
  | none => .block []

/-- The name of `invI`'s function: `vg_inv6_ifma`, `vg_inv9_ifma`. -/
def invIName : String := s!"vg_inv{P.M.n}_ifma"

end InvCfg

end VG.Impl.Weierstrass.X86_64
