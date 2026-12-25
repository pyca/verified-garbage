module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE
public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.Call

/-!
# Short Weierstrass curves on PPC64LE: inversion by divsteps

`[acc] = [base]^(p - 2)` for a prime `p`, as the inverse of `[base]` (zero
for zero) by Bernstein–Yang divsteps in batches of `N = 60`
(`Proof/Divstep/TcS.lean`'s `invRunS`), then one Montgomery multiplication by
a constant: the algorithm of `Impl/Weierstrass/AArch64/Inv.lean` and
`Impl/Weierstrass/X86_64/Inv.lean`. Nothing depends on the numbers but
through masks.

* `f`, `g`: `n + 1` words each (two's complement), from `(p, x)`.
* `a`, `b`: `n + 1` words each (two's complement) in `(-p, 2p)`, from
  `(0, 1)`; `f ≡ x a K`, `g ≡ x b K` modulo `p`.
* a batch: from `E = ~d` (at `[sE]`) and the low words of `f` and `g`, `N`
  divsteps in packed chunks (`chunkBody`, four times in a loop) give the matrix `(u, v, q, r)` (at
  `[sM]`); `(f, g) := (u f + v g, q f + r g) / 2^N` exactly,
  `(a, b) := (u a + v b, q a + r b) / 2^64` by one word of Montgomery
  reduction (`mredS`), which stays in `(-p, 2p)` as `|u| + |v| ≤ 2^N`.
* the end: `a` into `[0, p)` (`normC`), `f = ±1`, `res = ±a ≡ x⁻¹ 2^(-4 B)`,
  and `acc = res C / R` for `C = 2^(4 B) R³ mod p`, by a call of the
  modulus's multiplication.

The model has neither a conditional move nor an arithmetic right shift: a
step's choices are masks, `0 - CA` for its swap (the carry of
`Proof/Divstep/PackedDef.lean`'s `pstep`) and `CA - 1` after `0 - x` for an
odd `g`, and the mask of a word's sign is `0 - (x >> 63)`. The signed
products of the matrix and the numbers are unsigned products (`mul`,
`mulhu`) of the entry's magnitude and the number's words, each complemented
for a negative entry, column by column in registers (`linR`).

The code uses `r0`, `r4`–`r12` and `r31` (the count of the chunks): what the
modulus's functions may write, and `r31`. `f`, `g`, `a`, `b` and the staged
`f'`, `g'` are in the table (`tbl`, `6 (n + 1)` words); the
temporary `t` (`n + 2` words), the batch's matrix and `E` are in the field
arithmetic's own working space (`wk`), which only the final multiplication,
after them, also writes.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

open VG.PPC64LE VG.Impl.Mont VG.Impl.Weierstrass

namespace Inv

/-- `d := v`, a 64-bit constant. -/
def imm64 (d : Reg) (v : BitVec 64) : List Instr :=
  [.lis d (v.extractLsb' 48 16), .ori d d (v.extractLsb' 32 16), .lsl d d 32,
   .oris d d (v.extractLsb' 16 16), .ori d d (v.extractLsb' 0 16)]

/-! ## Packed divsteps

A batch's `60` divsteps run in chunks of `n ≤ 15` steps (four of `15`),
each from the low words of `f` and `g` at `[t]` and `[t + 8]`: with
`P = [t] mod 2^15 + 2^31` and `Q = [t + 8] mod 2^15 + 2^47` (`pset`), the
rows `u P + v Q` and `q P + r Q` of the chunk's matrix, modulo `2^64`, in
`r8` and the `g` row's register, are updated as `(f, g)` would be, doubled
rather than halved (`pstepCode`), as `Proof/Divstep/PackedDef.lean`'s
`pstep`. `E = ~d` is in `r11`, and `r12` is zero. -/

/-- Divstep `j` of a chunk: `E` in `r11`, the rows in `r8` and `g`, the next
`g` row into `t`. `r4 = g << (63 - j)`; adding `E` to it carries for the
swap, whose carry `CA` gives `r7 = 2 CA` and the mask `r5 = -CA`; `0 - r4`
borrows unless `r4 = 0`, which gives `r6 = CA - 1`, the mask of an odd `g`. `t` is `g`, `g + f`, or on a swap `g - f`;
`E` becomes `-4 - E` on a swap and `E - 2` if not; `f` becomes `g` on a swap,
and is doubled. -/
def pstepCode (j : Nat) (g t : Reg) : List Instr :=
  [.lsl .r4 g (63 - j), .addc .r0 .r4 .r11, .adde .r5 .r12 .r12, .add .r7 .r5 .r5, .sub .r5 .r12 .r5,
    .subc .r6 .r12 .r4, .sube .r6 .r12 .r12,
    .logic .xor .r0 .r8 .r5, .sub .r0 .r0 .r5, .logic .and .r0 .r0 .r6, .add t g .r0,
    .logic .xor .r11 .r11 .r5, .sub .r11 .r11 .r5, .subi .r11 .r11 2, .sub .r11 .r11 .r7,
    .logic .xor .r7 .r8 g, .logic .and .r7 .r7 .r5, .logic .xor .r8 .r8 .r7, .add .r8 .r8 .r8]

/-- The `g` row's register before step `j`: `r9` and `r10` in turn. -/
def gReg (j : Nat) : Reg := if j % 2 = 0 then .r9 else .r10

/-- Steps `0 … n - 1`, the `g` row then moved back to `r9`. -/
def pstepsCode (n : Nat) : List Instr :=
  (List.range n).flatMap (fun j => pstepCode j (gReg j) (gReg (j + 1))) ++
    (if n % 2 = 1 then [mov .r9 .r10] else [])

/-- The rows' start: `r8 = [t] mod 2^15 + 2^31`, `r9 = [t + 8] mod 2^15 + 2^47`,
and `r12 = 0`. -/
def pset (t : Nat) : List Instr :=
  [.li .r12 0, .load .d .r8 wb t, .lsl .r8 .r8 49, .lsr .d .r8 .r8 49, .li .r0 1, .lsl .r0 .r0 31,
    .add .r8 .r8 .r0, .load .d .r9 wb (t + 8), .lsl .r9 .r9 49, .lsr .d .r9 .r9 49, .lsl .r0 .r0 16,
    .add .r9 .r9 .r0]

/-- The matrix `u, v, q, r` into `r8`, `r4`, `r9`, `r6`, from the rows in `r8`,
`r9`, once `2^30 + 2^45 + 2^61` (in `r7`) is added. -/
def pext : List Instr :=
  [.lis .r7 0x2000, .ori .r7 .r7 0x2000, .lsl .r7 .r7 32, .oris .r7 .r7 0x4000,
    .add .r8 .r8 .r7, .add .r9 .r9 .r7,
    .lsr .d .r4 .r8 47, .subi .r4 .r4 16384, .lsl .r8 .r8 17, .lsr .d .r8 .r8 48, .subi .r8 .r8 16384,
    .lsr .d .r6 .r9 47, .subi .r6 .r6 16384, .lsl .r9 .r9 17, .lsr .d .r9 .r9 48, .subi .r9 .r9 16384]

/-- A column `(x, y)` of words, times the chunk's matrix, then `sh` (a shift
or nothing): `[x] = u [x] + v [y]`, `[y] = q [x] + r [y]` (modulo `2^64`),
through `r0`, `r5`, `r7` and `r10`. -/
def pcolBy (x y : Nat) (sh : List Instr) : List Instr :=
  [.load .d .r5 wb x, .load .d .r7 wb y,
    .mul .r0 .r8 .r5, .mul .r10 .r4 .r7, .add .r0 .r0 .r10] ++ sh ++ [.store .d .r0 wb x,
    .mul .r0 .r9 .r5, .mul .r10 .r6 .r7, .add .r0 .r0 .r10] ++ sh ++ [.store .d .r0 wb y]

/-- The low words at `[t]`, `[t + 8]` times the chunk's matrix, shifted
right by its `n` steps. -/
def plow (n t : Nat) : List Instr := pcolBy t (t + 8) [.lsr .d .r0 .r0 n]

/-- The first chunk's matrix is the batch's: `[m] = (u, v, q, r)`. -/
def pfirst (m : Nat) : List Instr :=
  [.store .d .r8 wb m, .store .d .r4 wb (m + 8), .store .d .r9 wb (m + 16), .store .d .r6 wb (m + 24)]

/-- The batch's matrix at `[m]` times the chunk's, column by column. -/
def pcomp (m : Nat) : List Instr := pcolBy m (m + 16) [] ++ pcolBy (m + 8) (m + 24) []

/-- A chunk of `n` steps, from the low words at `[t]`, `[t + 8]`: the low
words updated unless it is the last, and the matrix at `[m]` the batch's if
it is the first. -/
def pchunk (t m n : Nat) (first last : Bool) : List Instr :=
  pset t ++ pstepsCode n ++ pext ++ (if last then [] else plow n t) ++
    (if first then pfirst m else pcomp m)

/-! ## Numbers of several words in the working space -/

/-- `d = 0 - (s >> 63)`, the mask of `s`'s sign, through `z`. -/
def maskOf (d s z : Reg) : List Instr := [.lsr .d d s 63, .li z 0, .sub d z d]

/-- `[o] = 0`, through `r4`. -/
def zeroAt (o : Nat) : List Instr := [.li .r4 0, .store .d .r4 wb o]

/-- `k` zero words from `[o]`. -/
def zeros : Nat → Nat → List Instr
  | 0, _ => []
  | k + 1, o => zeroAt o ++ zeros k (o + 8)

/-! ### The signed linear combination

`[T] = w [x] + w' [y]`, signed, modulo `2^(64 K)`, column by column (`linR`):
with `|w|` in `r5` and the mask of its sign in `r6`, `|w'|` in `r7` and its
mask in `r8`, `w x ≡ |w| (x ⊕ mask) + (|w| & mask)` modulo `2^(64 K)`
(`x ⊕ mask` word by word, `x`'s words past `k` zero); each column's two
products are added to the accumulator `r9`, `r10`, whose low word is the
column's. -/

/-- `a = |[w]|` and `mk` the mask of its sign, through `r0`. -/
def absMask (w : Nat) (a mk : Reg) : List Instr :=
  [.load .d a wb w, .lsr .d .r0 a 63, .li mk 0, .sub mk mk .r0, .logic .xor a a mk, .sub a a mk]

/-- The accumulator's start: `r9 = (|w| & mask) + (|w'| & mask')`, `r10 = 0`. -/
def linInit : List Instr :=
  [.logic .and .r9 .r5 .r6, .logic .and .r0 .r7 .r8, .add .r9 .r9 .r0, .li .r10 0]

/-- `r9, r10 += a · ([x] ⊕ mk)`, through `r0` and `r4`. -/
def linTerm (a mk : Reg) (x : Nat) : List Instr :=
  [.load .d .r4 wb x, .logic .xor .r4 .r4 mk, .mul .r0 a .r4, .mulhu .r4 a .r4,
    .addc .r9 .r9 .r0, .adde .r10 .r10 .r4]

/-- `r9, r10 += a · mk`: a word past the number's, zero, `⊕` the mask. -/
def linTermTop (a mk : Reg) : List Instr :=
  [.mul .r0 a mk, .mulhu .r4 a mk, .addc .r9 .r9 .r0, .adde .r10 .r10 .r4]

/-- `[T] = r9`, and the accumulator shifted down a word. -/
def linOut (T : Nat) : List Instr := [.store .d .r9 wb T, mov .r9 .r10, .li .r10 0]

/-- Column `i`. -/
def linCol (T x y i : Nat) : List Instr :=
  linTerm .r5 .r6 (x + 8 * i) ++ linTerm .r7 .r8 (y + 8 * i) ++ linOut (T + 8 * i)

/-- Column `k`, past the numbers' words. -/
def linColTop (T k : Nat) : List Instr :=
  linTermTop .r5 .r6 ++ linTermTop .r7 .r8 ++ linOut (T + 8 * k)

/-- Columns `0 … i - 1`. -/
def linCols (T x y : Nat) : Nat → List Instr
  | 0 => []
  | i + 1 => linCols T x y i ++ linCol T x y i

/-- `[T] = [w] [x] + [w'] [y]`, signed, modulo `2^(64 K)` (`k ≤ K ≤ k + 1`),
through `r0` and `r4`–`r10`. -/
def linR (w w' T x y k K : Nat) : List Instr :=
  absMask w .r5 .r6 ++ absMask w' .r7 .r8 ++ linInit ++ linCols T x y k ++
    (if k < K then linColTop T k else [])

/-- `[d] = (r4 >> 60) + (r0 << 4)`: a word of a shift right by 60, from the
low word in `r4` and the high word in `r0`. -/
def shrTail (d : Nat) : List Instr :=
  [.lsr .d .r4 .r4 60, .lsl .r0 .r0 4, .add .r4 .r4 .r0, .store .d .r4 wb d]

/-- Word `i` of `[src] / 2^60`, from words `i` and `i + 1`. -/
def shrStep (dst src i : Nat) : List Instr :=
  [.load .d .r4 wb (src + 8 * i), .load .d .r0 wb (src + 8 * (i + 1))] ++ shrTail (dst + 8 * i)

/-- `[dst] = [src] / 2^60` (arithmetic, `L` words each): the top word's
high word is its sign's mask. -/
def shr60 (dst src L : Nat) : List Instr :=
  (List.range (L - 1)).flatMap (shrStep dst src) ++
    [.load .d .r4 wb (src + 8 * (L - 1))] ++ maskOf .r0 .r4 .r5 ++ shrTail (dst + 8 * (L - 1))

/-! ### Montgomery reduction by a word -/

/-- `[t] += k [mo]`, `n` words, the carry out in `r7`: `k` in `r5`, through
`r0`, `r4` and `r6`. -/
def memRowW (t mo : Nat) : Nat → List Instr
  | 0 => []
  | i + 1 => memRowW t mo i ++
    [.load .d .r4 wb (mo + 8 * i), .mul .r0 .r5 .r4, .mulhu .r4 .r5 .r4, .load .d .r6 wb (t + 8 * i),
      .addc .r0 .r0 .r6, .addze .r4 .r4, .addc .r0 .r0 .r7, .addze .r7 .r4, .store .d .r0 wb (t + 8 * i)]

/-- `[dst] = mredRaw [t]` (`n + 1` words, signed; `[t]` of `n + 1` words,
signed, with room for one more): `[t] += k m` for `k = t₀ (-m⁻¹) mod 2^64`
(`[t]` sign-extended to `n + 2` words), then its words `1 … n + 1`. -/
def mredS (M : Mod) (dst t : Nat) : List Instr :=
  [.load .d .r4 wb t] ++ imm64 .r5 M.minv ++ [.mul .r5 .r4 .r5] ++
  [.load .d .r4 wb (t + 8 * M.n)] ++ maskOf .r0 .r4 .r6 ++ [.store .d .r0 wb (t + 8 * (M.n + 1)), .li .r7 0] ++
  memRowW t M.mo M.n ++
  [.load .d .r4 wb (t + 8 * M.n), .addc .r4 .r4 .r7, .store .d .r4 wb (t + 8 * M.n),
    .load .d .r4 wb (t + 8 * (M.n + 1)), .addze .r4 .r4, .store .d .r4 wb (t + 8 * (M.n + 1))] ++
  copy (M.n + 1) dst (t + 8)

/-! ### Into `[0, m)` -/

/-- `[x] += [mo] & r8` (`n` words, then the carry into word `n`), through
`r4` and `r5`. -/
def addMaskW (x mo : Nat) : Nat → List Instr
  | 0 => []
  | i + 1 => addMaskW x mo i ++
    [.load .d .r4 wb (mo + 8 * i), .logic .and .r4 .r4 .r8, .load .d .r5 wb (x + 8 * i),
      if i = 0 then .addc .r5 .r5 .r4 else .adde .r5 .r5 .r4, .store .d .r5 wb (x + 8 * i)]

/-- `[x] += m` (`n + 1` words) if it is negative. -/
def addIfNeg (M : Mod) (x : Nat) : List Instr :=
  [.load .d .r4 wb (x + 8 * M.n)] ++ maskOf .r8 .r4 .r5 ++ addMaskW x M.mo M.n ++
    [.load .d .r5 wb (x + 8 * M.n), .addze .r5 .r5, .store .d .r5 wb (x + 8 * M.n)]

/-- `[x] -= [mo]` (`n` words, then the borrow from word `n`), through `r4`,
`r5`, and `r12 = 0`. -/
def subW (x mo : Nat) : Nat → List Instr
  | 0 => []
  | i + 1 => subW x mo i ++
    [.load .d .r4 wb (mo + 8 * i), .load .d .r5 wb (x + 8 * i),
      if i = 0 then .subc .r5 .r5 .r4 else .sube .r5 .r5 .r4, .store .d .r5 wb (x + 8 * i)]

/-- `[x] -= m` (`n + 1` words). -/
def subP (M : Mod) (x : Nat) : List Instr :=
  [.li .r12 0] ++ subW x M.mo M.n ++
    [.load .d .r5 wb (x + 8 * M.n), .sube .r5 .r5 .r12, .store .d .r5 wb (x + 8 * M.n)]

/-- `[x]` (`n + 1` words, signed, in `(-m, 2m)`) brought into `[0, m)`: plus
`m` if negative, less `m`, and plus `m` if that is negative. -/
def normC (M : Mod) (x : Nat) : List Instr :=
  addIfNeg M x ++ subP M x ++ addIfNeg M x

/-! ## The configuration -/

/-- Inversion's configuration: the field, the result and input slots, the
table's slots (`6 n + 6` words), the own working space's (`n + 7` words),
the number of batches, the final constant `C` and `Cn = m - C`. -/
structure InvCfg where
  M : Mod
  acc : Nat
  base : Nat
  tbl : Nat
  wk : Nat
  B : Nat
  C : Nat
  Cn : Nat

namespace InvCfg

variable (P : InvCfg)

/-- Words of `f`, `g` (`n + 1`). -/
def L : Nat := P.M.n + 1

/-- The slots (byte offsets): `f`, `g`, `a`, `b`, the staging `f'`, `g'`
(`n + 1` words each), and the constant `C` (in `f'`'s place), in the table;
the temporary `t` (`n + 2` words), the batch's matrix (four words) and `E`
in the own working space. -/
def sF : Nat := P.tbl
def sG : Nat := P.tbl + 8 * P.L
def sA : Nat := P.tbl + 16 * P.L
def sB : Nat := P.sA + 8 * P.L
def sNF : Nat := P.sB + 8 * P.L
def sNG : Nat := P.sNF + 8 * P.L
def sC : Nat := P.sNF
def sT : Nat := P.wk
def sM : Nat := P.wk + 8 * (P.M.n + 2)
def sE : Nat := P.sM + 32

/-- `E = ~1`, the count of chunks `r31 = 4 B`; `f = m`, `g = x` (a zero word on top),
`a = 0`, `b = 1`. -/
def init : List Instr :=
  [.li .r4 0, .subi .r4 .r4 2, .store .d .r4 wb P.sE, .li .r31 (4 * P.B)] ++
    copy P.M.n P.sF P.M.mo ++ zeroAt (P.sF + 8 * P.M.n) ++
    copy P.M.n P.sG P.base ++ zeroAt (P.sG + 8 * P.M.n) ++
    zeros P.L P.sA ++ zeros P.L P.sB ++ [.li .r4 1, .store .d .r4 wb P.sB]

/-- A batch's start: the low words of `f`, `g` into `[sT]`, `[sT + 8]`, and
`r11 = E`. -/
def batchStart : List Instr :=
  copy 1 P.sT P.sF ++ copy 1 (P.sT + 8) P.sG ++ [.load .d .r11 wb P.sE]

/-- A batch's start: the low words of `f`, `g` at `[sT]`, `[sT + 8]`, `r11 = E`,
and its matrix at `[sM]` the identity. -/
def wordsStart : List Instr :=
  P.batchStart ++ [.li .r4 1, .store .d .r4 wb P.sM, .store .d .r4 wb (P.sM + 24), .li .r4 0,
    .store .d .r4 wb (P.sM + 8), .store .d .r4 wb (P.sM + 16)]

/-- A chunk of `15` divsteps, its matrix composed into the batch's; the count
`r31` (of chunks) less one, and `r0 = r31 mod 4`, zero after the batch's
fourth chunk. -/
def chunkBody : List Instr :=
  pchunk P.sT P.sM 15 false false ++ [decCounter, .li .r0 3, .logic .and .r0 .r31 .r0]

/-- `(f, g) := (u f + v g, q f + r g) / 2^60`. -/
def fgUpdate : List Instr :=
  linR P.sM (P.sM + 8) P.sT P.sF P.sG P.L P.L ++ shr60 P.sNF P.sT P.L ++
  linR (P.sM + 16) (P.sM + 24) P.sT P.sF P.sG P.L P.L ++ shr60 P.sNG P.sT P.L ++
  copy P.L P.sF P.sNF ++ copy P.L P.sG P.sNG

/-- `(a, b) := (u a + v b, q a + r b) / 2^64`, congruent modulo `m`, in
`(-m, 2m)`; `a` staged in `f'`. -/
def abUpdate : List Instr :=
  linR P.sM (P.sM + 8) P.sT P.sA P.sB P.L P.L ++ mredS P.M P.sNF P.sT ++
  linR (P.sM + 16) (P.sM + 24) P.sT P.sA P.sB P.L P.L ++ mredS P.M P.sB P.sT ++
  copy P.L P.sA P.sNF

/-- A batch: its `60` divsteps, four chunks in a loop, `E` back to `[sE]`, and
the updates of `f`, `g`, `a`, `b` by its matrix. -/
def batch : Prog isa :=
  .seq (.block P.wordsStart) (.seq (.loop (.block P.chunkBody) (.nonzero .d .r0))
    (.block ([.store .d .r11 wb P.sE] ++ P.fgUpdate ++ P.abUpdate)))

/-- The end but for its product: `a` into `[0, m)`; `f = ±1`; `[C] = C` if
`f > 0`, else `Cn = m - C`, by the mask of the sign of `f`'s top word in
`r6`. -/
def finishHead : List Instr :=
  normC P.M P.sA ++ [.load .d .r4 wb (P.sF + 8 * P.M.n)] ++ maskOf .r6 .r4 .r5 ++
  ((List.range P.M.n).flatMap fun i =>
    imm64 .r4 (BitVec.ofNat 64 (P.C >>> (64 * i))) ++ imm64 .r5 (BitVec.ofNat 64 (P.Cn >>> (64 * i))) ++
      [.logic .xor .r5 .r5 .r4, .logic .and .r5 .r5 .r6, .logic .xor .r4 .r4 .r5,
        .store .d .r4 wb (P.sC + 8 * i)])

/-- `[acc] = [base]^(m - 2)`, the product by a call of `S`'s multiplication. -/
def inv (S : Impl.Weierstrass.Mont.Modulus) : Prog isa :=
  .seq (.block P.init) (.seq (.loop P.batch more) (.seq (.block P.finishHead) (mulCall S P.acc P.sA P.sC)))

/-- `inv` as the code of a function of its own: its call of `S`'s
multiplication writes the link register, so it keeps it at `sv` in the
working space around it (through `r0`). -/
def fn (S : Impl.Weierstrass.Mont.Modulus) (sv : Nat) : Prog isa :=
  .seq (.block [.mflr .r0, .store .d .r0 wb sv]) (.seq (P.inv S) (.block [.load .d .r0 wb sv, .mtlr .r0]))

/-- A call of the function `S.fn "inv"`, whose code is `fn P S sv`. -/
def call (S : Impl.Weierstrass.Mont.Modulus) (sv : Nat) : Prog isa := .call (S.fn "inv") (P.fn S sv)

/-- The inversion modulo `m` (`n ≤ 9` words): `10` batches for up to 256
bits, `13` for 320, `15` for 384, `20` for 512 and `21` for 521
(`Proof/Divstep/Iter.lean`'s `divsteps_words`), and `C = 2^(4 B) R³ mod m`. -/
def ofMod (M : Mod) (acc base tbl wk m : Nat) : InvCfg :=
  let B := if M.n ≤ 4 then 10 else if M.n ≤ 5 then 13 else if M.n ≤ 6 then 15 else if M.n ≤ 8 then 20 else 21
  let C := 2 ^ (4 * B) * (2 ^ (64 * M.n)) ^ 3 % m
  { M, acc, base, tbl, wk, B, C, Cn := m - C }

end InvCfg

end Inv

end VG.Impl.Weierstrass.PPC64LE
