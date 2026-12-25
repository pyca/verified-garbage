module

public import VerifiedGarbage.Impl.AArch64Sh
public import VerifiedGarbage.Impl.Weierstrass.AArch64

/-!
# Short Weierstrass curves on AArch64: inversion by divsteps

`[acc] = [base]^(p - 2)` for a prime `p` (`InvCfg.inv`), as the inverse of
`[base]` (zero for zero) by Bernstein–Yang divsteps in batches of `N = 59`
(`Proof/Divstep/Tc.lean`'s `invRun`), then one Montgomery multiplication by
a constant. Nothing depends on the numbers but through masks.

* `f`, `g`: `n + 1` words each (two's complement), from `(p, x)`.
* `a`, `b`: `n + 1` words each (two's complement) in `(-p, 2p)`, from
  `(0, 1)`; `f ≡ x a K`, `g ≡ x b K` modulo `p` (`Proof/Divstep/TcS.lean`'s
  `invRunS`).
* a batch: `d` in `x1` and the low words of `f` and `g`, `N` packed
  divsteps in chunks (`pwords`, `Proof/Divstep/PackedDef.lean`'s `pstep`)
  give the matrix `(u, v, q, r)` (`x4`–`x7`); `(f, g) := (u f + v g, q f + r g) / 2^N`
  exactly (`fgFn`), `(a, b) := (u a + v b, q a + r b) / 2^64` by one word of
  Montgomery reduction (`abFn`), which stays in `(-p, 2p)` as `|u| + |v| ≤ 2^N`.
* the end: `a` into `[0, p)` (`normC`), `f = ±1`, `res = ±a ≡ x⁻¹ 2^(-5 B)`,
  and `acc = res C / R` for `C = 2^(5 B) R³ mod p`.

The batches with `a`, `b` in `[0, p)` of `n` words (`batch`, reducing them
fully, `mredC`) remain for the P-256 inversions built on them.

The words of `f`, `g`, `a`, `b` and the temporaries are in the table area of
the powers' configuration (`tbl`, `9 n` words).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

/-! ## The word divstep

`d` in `x1`, the words of `f` and `g` in `x2`, `x3`, the matrix `u, v, q, r`
in `x4`–`x7`. -/

/-! ## Packed divsteps

A batch's `59` divsteps run in chunks of `n ≤ 15` steps (`15, 15, 15, 14`),
each from the low words of `f` and `g` in `x2` and `x3`: with
`P = f mod 2^15 + 2^31` and `Q = g mod 2^15 + 2^47` (`pset`), the rows
`u P + v Q` and `q P + r Q` of the chunk's matrix, modulo `2^64`, in `x8`
and the `g` row's register (`x9` and `x10` in turn), are updated as
`(f, g)` would be, doubled rather than halved (`pstepCode`), as
`Proof/Divstep/PackedDef.lean`'s `pstep`. Their bits below 15 are `2^j f_j`
and `2^j g_j`'s, so step `j`'s parity is bit `j` of the `g` row, and their
bits from 31 and 47 are `u` and `v` (`q` and `r`) plus `2^14` once
`2^30 + 2^45 + 2^61` is added (`pext`). `1 - d` is in `x1` (`flipD`). Each
chunk's matrix updates the low words (`plow`) and multiplies the batch's so
far in `x4`–`x7` (`pcomp`). The constants of `pext` stay in `x13` and `x17`. -/

/-- Divstep `j` of a chunk: `1 - d` in `x1`, the rows in `x8` and `g`; the next
`g` row into `t`. The `ccmp` leaves `mi` for an odd `g` and `d ≥ 0`
(`1 - d - 2 < 0`), the swap: `t` is `g`, `g + f`, or on a swap `g - f`, `f`
becomes `g` on a swap and is doubled, and `1 - d` is negated on a swap (`d`
becomes `2 - d`) and less `2` if not (`d + 2`). -/
def pstepCode (j : Nat) (g t : Reg) : List Instr :=
  [.add .x t g .x8, .sub .x .x11 g .x8, .tstImm g 1 ((64 - j) % 64) 0, .cselc .x t t g .ne,
    .ccmp .x .x1 2 0 .ne, .cselc .x t .x11 t .mi, .add .x .x16 g g, .add .x .x8 .x8 .x8,
    .cselc .x .x8 .x16 .x8 .mi, .subImm .x .x12 .x1 2, .csneg .x .x1 .x12 .x1 .pl]

/-- The `g` row's register before step `j`: `x9` and `x10` in turn. -/
def gReg (j : Nat) : Reg := if j % 2 = 0 then .x9 else .x10

/-- Steps `0 … n - 1`. -/
def pstepsCode (n : Nat) : List Instr :=
  (List.range n).flatMap fun j => pstepCode j (gReg j) (gReg (j + 1))

/-- The rows' start: `x8 = x2 mod 2^15 + 2^31`, `x9 = x3 mod 2^15 + 2^47`. -/
def pset : List Instr :=
  [.andImm .x8 .x2 1 0 14, .andImm .x9 .x3 1 0 14, .orrImm .x8 .x8 1 33 0, .orrImm .x9 .x9 1 17 0]

/-- `x13 = 2^30 + 2^45 + 2^61`, `x17 = 2^14`. -/
def pextK : List Instr :=
  [.movz .x .x13 0x4000 1, .movk .x .x13 0x2000 2, .movk .x .x13 0x2000 3, .movz .x .x17 0x4000 0]

/-- The matrix `u, v, q, r` into `x8`, `x11`, `g`, `g'`, from the rows in
`x8` and `g`: what makes their fields nonnegative in `x13` and `2^14` in
`x17` (`pextK`). -/
def pext (g g' : Reg) : List Instr :=
  [.add .x .x8 .x8 .x13, .add .x g g .x13,
    .lsr .x .x11 .x8 47, .sub .x .x11 .x11 .x17, .ubfx .x8 .x8 31 16, .sub .x .x8 .x8 .x17,
    .lsr .x g' g 47, .sub .x g' g' .x17, .ubfx g g 31 16, .sub .x g g .x17]

/-- `x2 = (u x2 + v x3) >> n`, `x3 = (q x2 + r x3) >> n` (modulo `2^64`). -/
def plow (n : Nat) (g g' : Reg) : List Instr :=
  [.mul .x .x12 .x2 .x8, .madd .x .x12 .x3 .x11 .x12, .mul .x .x16 .x2 g, .madd .x .x16 .x3 g' .x16,
    .lsr .x .x2 .x12 n, .lsr .x .x3 .x16 n]

/-- The first chunk's matrix is the batch's so far. -/
def pfirst (g g' : Reg) : List Instr :=
  [.mov .x4 .x8, .mov .x5 .x11, .mov .x6 g, .mov .x7 g']

/-- The batch's matrix times the chunk's: `(x4, x6) = (u x4 + v x6, q x4 + r x6)`
and `(x5, x7)` alike. -/
def pcomp (g g' : Reg) : List Instr :=
  [.mul .x .x16 g .x4, .mul .x .x12 .x11 .x6, .madd .x .x4 .x8 .x4 .x12, .madd .x .x6 g' .x6 .x16,
    .mul .x .x16 g .x5, .mul .x .x12 .x11 .x7, .madd .x .x5 .x8 .x5 .x12, .madd .x .x7 g' .x7 .x16]

/-- A chunk of `n` steps: the low words updated unless it is the last, and
the matrix the batch's if it is the first. -/
def pchunk (n : Nat) (first last : Bool) : List Instr :=
  pset ++ pstepsCode n ++ pext (gReg n) (gReg (n + 1)) ++
    (if last then [] else plow n (gReg n) (gReg (n + 1))) ++
    (if first then pfirst (gReg n) (gReg (n + 1)) else pcomp (gReg n) (gReg (n + 1)))

/-- `x1 = 1 - x1`, through `x12`. -/
def flipD : List Instr := [.movz .x .x12 1 0, .sub .x .x1 .x12 .x1]

/-- A batch's `59` divsteps from `d` in `x1` and the low words of `f` and
`g` in `x2`, `x3`: `d` back in `x1` and the matrix in `x4`–`x7`. -/
def pwords : List Instr :=
  pextK ++ flipD ++ pchunk 15 true false ++ pchunk 15 false false ++ pchunk 15 false false ++ pchunk 14 false true ++
    flipD

/-- `pwords`, called: every inversion by divsteps of `59` steps a batch shares it. `x30` is kept in
`v31` meanwhile. -/
def divsteps : Prog isa := linked .v31 (.call "vg_divsteps59" (.block pwords))

/-! ## Numbers of several words in memory

At byte offsets of `x0`, little-endian; through `x2`, `x3`, `x8`–`x10`, with
`x12 = 0`. -/

/-- `[dst] = 0` (`k` words). -/
def zerosW (dst k : Nat) : List Instr := (List.range k).map fun i => st .x12 (dst + 8 * i)

/-- Word `i` of `w [src]`: `x10` the high word carried. -/
def mulwStep (w : Reg) (dst src i : Nat) : List Instr :=
  if i = 0 then [ld .x2 src, .mul .x .x8 w .x2, .umulh .x10 w .x2, st .x8 dst]
  else [ld .x2 (src + 8 * i), .mul .x .x8 w .x2, .umulh .x9 w .x2, .adds .x .x8 .x8 .x10,
    .adc .x .x10 .x9 .x12, st .x8 (dst + 8 * i)]

/-- `[dst] = w [src] mod 2^(64 K)` (`[dst]` of `K` words, `[src]` of `1 ≤ k ≤ K`):
`x10` carries the high word. -/
def mulw (w : Reg) (dst src k K : Nat) : List Instr :=
  (List.range k).flatMap (mulwStep w dst src) ++
  (if k < K then st .x10 (dst + 8 * k) :: zerosW (dst + 8 * (k + 1)) (K - k - 1) else [])

/-- Word `i` of `[dst] += w [src]`: `x10` the high word carried. -/
def mulAddStep (w : Reg) (dst src i : Nat) : List Instr :=
  [ld .x2 (src + 8 * i), .mul .x .x8 w .x2, .umulh .x9 w .x2, .adds .x .x8 .x8 .x10,
    .adc .x .x9 .x9 .x12, ld .x3 (dst + 8 * i), .adds .x .x3 .x3 .x8, .adc .x .x10 .x9 .x12,
    st .x3 (dst + 8 * i)]

/-- Word `k + 1 + i` of the carry's propagation. -/
def carryStep (dst k i : Nat) : List Instr :=
  [ld .x3 (dst + 8 * (k + 1 + i)), .adcs .x .x3 .x3 .x12, st .x3 (dst + 8 * (k + 1 + i))]

/-- `[dst] += w [src] mod 2^(64 K)` (`[dst]` of `K` words, `[src]` of `k ≤ K`):
`x10` carries the high word. -/
def mulAdd (w : Reg) (dst src k K : Nat) : List Instr :=
  [.movz .x .x10 0 0] ++ (List.range k).flatMap (mulAddStep w dst src) ++
  (if k < K then
    [ld .x3 (dst + 8 * k), .adds .x .x3 .x3 .x10, st .x3 (dst + 8 * k)] ++
    (List.range (K - k - 1)).flatMap (carryStep dst k)
  else [])

/-- Word `i + 1` of `[dst] -= 2^64 ([src] & m)`. -/
def subShStep (m : Reg) (dst src i : Nat) : List Instr :=
  [ld .x3 (dst + 8 * (i + 1)), ld .x2 (src + 8 * i), .logic .and .x .x2 .x2 m,
    if i = 0 then .subs .x .x3 .x3 .x2 else .sbcs .x .x3 .x3 .x2, st .x3 (dst + 8 * (i + 1))]

/-- `[dst] -= 2^64 ([src] & m) mod 2^(64 K)` (`[dst]` of `K ≥ 2` words, words
`0 … K - 2` of `[src]`; the mask `m` all ones or zero). -/
def subSh (m : Reg) (dst src K : Nat) : List Instr :=
  (List.range (K - 1)).flatMap (subShStep m dst src)

/-- `d = -(src >> 63)`, the mask of `src`'s sign (`x12 = 0`). -/
def maskOf (d src : Reg) : List Instr := [.lsr .x d src 63, .sub .x d .x12 d]

/-- `x9 = -(x3 >> 63)`, the mask of `x3`'s sign. -/
def sgnMask : List Instr := [.lsr .x .x9 .x3 63, .sub .x .x9 .x12 .x9]

/-- Word `i` of `[src] / 2^59`, from words `i` and `i + 1`. -/
def shrStep (dst src i : Nat) : List Instr :=
  [ld .x2 (src + 8 * i), ld .x3 (src + 8 * (i + 1)), .extr .x .x8 .x3 .x2 59, st .x8 (dst + 8 * i)]

/-- `[dst] = [src] / 2^59` (arithmetic, `L` words each). -/
def shr59 (dst src L : Nat) : List Instr :=
  (List.range (L - 1)).flatMap (shrStep dst src) ++
  [ld .x3 (src + 8 * (L - 1))] ++ sgnMask ++
  [.extr .x .x8 .x9 .x3 59, st .x8 (dst + 8 * (L - 1))]

/-- `[t] = w [x] + w' [y]`, signed, modulo `2^(64 K)`: unsigned products, less
`2^64 [x]` for a negative `w` (mask `mw`) and `2^64 [y]` for a negative `w'`. -/
def lin (w w' mw mw' : Reg) (t x y k K : Nat) : List Instr :=
  mulw w t x k K ++ mulAdd w' t y k K ++ subSh mw t x K ++ subSh mw' t y K

/-- Word `i` of a copy. -/
def copyStep (dst src i : Nat) : List Instr := [ld .x2 (src + 8 * i), st .x2 (dst + 8 * i)]

/-- `[dst] = [src]` (`k` words) through `x2`. -/
def copyW (dst src k : Nat) : List Instr := (List.range k).flatMap (copyStep dst src)

/-- Word `i` of `p & m` (`m` a mask, or none), `0` for `i = n`, into `x2`. -/
def opnd (m : Option Reg) (mo n i : Nat) : List Instr :=
  if i < n then ld .x2 (mo + 8 * i) :: (match m with | some r => [.logic .and .x .x2 .x2 r] | none => [])
  else [.add .x .x2 .x12 .x12]

/-- Word `i` of `[d] ± (p & m)`. -/
def chainStep (sub : Bool) (m : Option Reg) (d mo n i : Nat) : List Instr :=
  [ld .x3 (d + 8 * i)] ++ opnd m mo n i ++
  [if sub then (if i = 0 then .subs .x .x3 .x3 .x2 else .sbcs .x .x3 .x3 .x2)
    else (if i = 0 then .adds .x .x3 .x3 .x2 else .adcs .x .x3 .x3 .x2), st .x3 (d + 8 * i)]

/-- `[d] = [d] ± (p & m) mod 2^(64 (n + 1))` (`n + 1` words; `p` the `n` words at `mo`). -/
def chain (sub : Bool) (m : Option Reg) (d mo n : Nat) : List Instr :=
  (List.range (n + 1)).flatMap (chainStep sub m d mo n)

/-- `m = -p⁻¹ mod 2^64` into `r`: a constant, or the word the caller stored at `md`. -/
def minvCode (r : Reg) (M : Mod) (md : Option Nat) : List Instr :=
  match md with
  | none => const64 r M.minv
  | some d => [ld r d]

/-- `k = t₀ m mod 2^64` into `x16`, and `[t]` sign-extended to `n + 2` words. -/
def mredHead (M : Mod) (t : Nat) (md : Option Nat := none) : List Instr :=
  [ld .x2 t] ++ minvCode .x17 M md ++ [.mul .x .x16 .x2 .x17, ld .x3 (t + 8 * M.n)] ++ sgnMask ++
  [st .x9 (t + 8 * (M.n + 1))]

/-- `[t + 8]` (`n + 1` words, signed, in `(-p, 2p)`) brought into `[0, p)`:
plus `p` if negative, less `p`, and plus `p` if that is negative. -/
def normC (M : Mod) (t : Nat) : List Instr :=
  ([ld .x3 (t + 8 * (M.n + 1))] ++ sgnMask) ++ chain false (some .x9) (t + 8) M.mo M.n ++
  chain true none (t + 8) M.mo M.n ++
  ([ld .x3 (t + 8 * (M.n + 1))] ++ sgnMask) ++ chain false (some .x9) (t + 8) M.mo M.n

/-- `[dst] = mred [t]` (`n` words; `[t]` of `n + 1` words, signed, with room
for one more): `[t] += k p` for `k = t₀ m mod 2^64` (`[t]` sign-extended to
`n + 2` words), then `r =` words `1 … n + 1` brought into `[0, p)` (`normC`). -/
def mredC (M : Mod) (dst t : Nat) : List Instr :=
  mredHead M t ++ mulAdd .x16 t M.mo M.n (M.n + 2) ++ normC M t ++ copyW dst (t + 8) M.n

/-! ## A batch's update, called

`(f, g)` and then `(a, b)` by the matrix `(u, v; q, r)` in `x4`–`x7`, in
place, both rows in one pass over the words, at any number of words: two
functions (`fgFn`, `abFn`) that every inversion shares. Each word of a row
adds the two products of a signed and an unsigned word, those of unsigned
words less `2^64` times the word for a negative factor, and the row's signed
carry (`updRow`). A row's word `i` is stored once word `i + 1` is known, so
at one word below its operand's, which has been read: the first word's store
is to the word below the number. -/

/-- The masks of the matrix's signs in `x9`–`x12`, and no carries in `x13`, `x14`. -/
def updHead : List Instr :=
  [.asr .x .x9 .x4 63, .asr .x .x10 .x5 63, .asr .x .x11 .x6 63, .asr .x .x12 .x7 63, .movz .x .x13 0 0,
    .movz .x .x14 0 0]

/-- A row's next word, in `x8`: `w x2 + w' x3 + c`, signed in `w` and `w'` (masks
`m` and `m'` of their signs) and the carry `c`, which it leaves in `c`. -/
def updRow (w w' m m' c : Reg) : List Instr :=
  [.mul .x .x8 w .x2, .umulh .x16 w .x2, .logic .and .x .x17 .x2 m, .sub .x .x16 .x16 .x17] ++
  [.mul .x .x17 w' .x3, .adds .x .x8 .x8 .x17, .umulh .x17 w' .x3, .adc .x .x16 .x16 .x17,
    .logic .and .x .x17 .x3 m', .sub .x .x16 .x16 .x17] ++
  [.asr .x .x17 c 63, .adds .x .x8 .x8 c, .adc .x c .x16 .x17]

/-- The two rows' next words of the numbers whose pointers are `p` and `x21`. -/
def updLoad (p : Reg) : List Instr := [.ldr .x .x2 p 8, .ldr .x .x3 .x21 8]

/-- A row of `fgFn`: the word before, in `l`, shifted by `59` with this one's low bits. -/
def fgRow (w w' m m' c l d : Reg) : List Instr :=
  updRow w w' m m' c ++ [.extr .x .x17 .x8 l 59, .str .x .x17 d 0, .mov l .x8]

/-- A word of `fgFn`. -/
def fgStep : List Instr :=
  updLoad .x24 ++ fgRow .x4 .x5 .x9 .x10 .x13 .x15 .x24 ++ fgRow .x6 .x7 .x11 .x12 .x14 .x23 .x21 ++
  [.addImm .x .x24 .x24 8, .addImm .x .x21 .x21 8, .subImm .x .x22 .x22 1]

/-- The top words of `fgFn`. -/
def fgEnd : List Instr :=
  [.asr .x .x17 .x15 59, .str .x .x17 .x24 0, .asr .x .x17 .x23 59, .str .x .x17 .x21 0]

/-- `([x24 + 8], [x21 + 8]) := (u f + v g, q f + r g) / 2^59`, of `x22` words each, signed. -/
def fgFn : Prog isa :=
  .seq (.block updHead) (.seq (.loop (.block fgStep) (.nonzero .x .x22)) (.block fgEnd))

/-- The Montgomery factors `x24 = (u a₀ + v b₀) m`, `x25 = (q a₀ + r b₀) m`, for `m` in `x8`,
and no carries in `x15`, `x23`. -/
def abHead : List Instr :=
  updLoad .x0 ++ [.mul .x .x24 .x4 .x2, .madd .x .x24 .x5 .x3 .x24, .mul .x .x24 .x24 .x8,
    .mul .x .x25 .x6 .x2, .madd .x .x25 .x7 .x3 .x25, .mul .x .x25 .x25 .x8, .movz .x .x15 0 0, .movz .x .x23 0 0]

/-- `x8 += k [x1] + h`, the carry in `h`. -/
def abRed (k h : Reg) : List Instr :=
  [.ldr .x .x17 .x1 0, .mul .x .x16 k .x17, .umulh .x17 k .x17, .adds .x .x16 .x16 h,
    .csinc .x .x17 .x17 .x17 .lo, .adds .x .x8 .x8 .x16, .csinc .x h .x17 .x17 .lo]

/-- A row of `abFn`. -/
def abRow (w w' m m' c k h d : Reg) : List Instr := updRow w w' m m' c ++ abRed k h ++ [.str .x .x8 d 0]

/-- A word of `abFn`. -/
def abStep : List Instr :=
  updLoad .x0 ++ abRow .x4 .x5 .x9 .x10 .x13 .x24 .x15 .x0 ++ abRow .x6 .x7 .x11 .x12 .x14 .x25 .x23 .x21 ++
  [.addImm .x .x0 .x0 8, .addImm .x .x21 .x21 8, .addImm .x .x1 .x1 8, .subImm .x .x22 .x22 1]

/-- A row's two top words, from the numbers' signed top words in `x2`, `x3`. -/
def abTop (w w' c h d : Reg) : List Instr :=
  [.mul .x .x8 w .x2, .madd .x .x8 w' .x3 .x8, .add .x .x8 .x8 c, .asr .x .x16 .x8 63, .adds .x .x8 .x8 h,
    .csinc .x .x16 .x16 .x16 .lo, .str .x .x8 d 0, .str .x .x16 d 8]

/-- `([x0 + 8], [x21 + 8]) := (u a + v b, q a + r b) / 2^64`, congruent modulo `p` (`x22` words
at `x1`), for `a`, `b` of `x22 + 1` words, signed, and `x8 = -p⁻¹ mod 2^64` (not `x16` or `x17`, which
the linker's veneer of a call may change). -/
def abFn : Prog isa :=
  .seq (.block (updHead ++ abHead)) (.seq (.loop (.block abStep) (.nonzero .x .x22))
    (.block (updLoad .x0 ++ abTop .x4 .x5 .x13 .x15 .x0 ++ abTop .x6 .x7 .x14 .x23 .x21)))

/-- `r = x0 + o`. -/
def ptrTo (r : Reg) (o : Nat) : List Instr :=
  if o < 4096 then [.addImm .x r .x0 o] else [.movz .x r (BitVec.ofNat 16 o) 0, .add .x r r .x0]

/-! ## The configuration -/

/-- Inversion's configuration: the field, the result and input slots, the
table area of `9 n` words, the number of batches, and the final constant; for
an inversion that several curves share (`seed`), where the caller has stored
the constants it needs: the seed `2^(5 B) R² mod m` (`n` words) and
`-m⁻¹ mod 2⁶⁴`, whose code names no constant of the modulus. -/
structure InvCfg where
  M : Mod
  acc : Nat
  base : Nat
  tbl : Nat
  B : Nat
  C : Nat
  Cn : Nat
  seed : Option (Nat × Nat) := none

namespace InvCfg

variable (P : InvCfg)

/-- Words of `f`, `g` (`n + 1`). -/
def L : Nat := P.M.n + 1

/-- The slots (byte offsets): `f`, `g`, `a`, `b`, the staging `f'`, `g'`, the
temporary `t` (`n + 2` words), and the constant `C`. -/
def sF : Nat := P.tbl
def sG : Nat := P.tbl + 8 * P.L
def sA : Nat := P.tbl + 16 * P.L
def sB : Nat := P.sA + 8 * P.M.n
def sNF : Nat := P.sB + 8 * P.M.n
def sNG : Nat := P.sNF + 8 * P.L
def sT : Nat := P.sNG + 8 * P.L
def sC : Nat := P.sNF

/-- `x11 = 1`, `x12 = 0`, `x1 = d = 1`, `x19 = B`; `f = p`, `g = x`, `a = 0`, `b = 1`. -/
def init : List Instr :=
  [.movz .x .x11 1 0, .movz .x .x12 0 0, .movz .x .x1 1 0,
    .movz .x .x19 (BitVec.ofNat 16 P.B) 0] ++
  copyW P.sF P.M.mo P.M.n ++ [st .x12 (P.sF + 8 * P.M.n)] ++
  copyW P.sG P.base P.M.n ++ [st .x12 (P.sG + 8 * P.M.n)] ++
  zerosW P.sA P.M.n ++ zerosW P.sB P.M.n ++ [st .x11 P.sB]

/-- A batch's start: the low words of `f`, `g` (at `F`, `G`) and the identity. -/
def batchStartAt (F G : Nat) : List Instr :=
  [decCounter, .movz .x .x11 1 0, .movz .x .x12 0 0, ld .x2 F, ld .x3 G,
    .movz .x .x4 1 0, .movz .x .x5 0 0, .movz .x .x6 0 0, .movz .x .x7 1 0]

/-- `batchStartAt` for the slots of `batch`. -/
def batchStart : List Instr := batchStartAt P.sF P.sG

/-- `(f, g) := (u f + v g, q f + r g) / 2^59`, staged in `[nf]`, `[ng]`, through `[t]`. -/
def fgUpdateAt (nf ng t : Nat) : List Instr :=
  maskOf .x16 .x4 ++ maskOf .x17 .x5 ++ lin .x4 .x5 .x16 .x17 t P.sF P.sG P.L P.L ++
    shr59 nf t P.L ++
  maskOf .x16 .x6 ++ maskOf .x17 .x7 ++ lin .x6 .x7 .x16 .x17 t P.sF P.sG P.L P.L ++
    shr59 ng t P.L ++
  copyW P.sF nf P.L ++ copyW P.sG ng P.L

/-- `(f, g) := (u f + v g, q f + r g) / 2^59`. -/
def fgUpdate : List Instr := P.fgUpdateAt P.sNF P.sNG P.sT

/-- `(a, b) := (u a + v b, q a + r b) / 2^64 mod p`; `a` staged in `f'`. -/
def abUpdate : List Instr :=
  maskOf .x16 .x4 ++ maskOf .x17 .x5 ++ lin .x4 .x5 .x16 .x17 P.sT P.sA P.sB P.M.n P.L ++
    mredC P.M P.sNF P.sT ++
  maskOf .x16 .x6 ++ maskOf .x17 .x7 ++ lin .x6 .x7 .x16 .x17 P.sT P.sA P.sB P.M.n P.L ++
    mredC P.M P.sB P.sT ++
  copyW P.sA P.sNF P.M.n

/-- A batch. -/
def batch : Prog isa :=
  .seq (.block P.batchStart) (.seq (.block pwords) (.block ((.movz .x .x12 0 0 :: P.fgUpdate) ++ P.abUpdate)))

/-- The end: `f = ±1` at `F`; `[c] = C` if `f > 0`, else `Cn = p - C`, and `acc = a [c] / R`, `a` at `A`. -/
def finishAt (F A c : Nat) : List Instr :=
  [.movz .x .x12 0 0, ld .x3 F] ++ sgnMask ++
  ((List.range P.M.n).flatMap fun i =>
    const64 .x2 (BitVec.ofNat 64 (P.C >>> (64 * i))) ++ const64 .x3 (BitVec.ofNat 64 (P.Cn >>> (64 * i))) ++
    [.logic .eor .x .x3 .x3 .x2, .logic .and .x .x3 .x3 .x9, .logic .eor .x .x2 .x2 .x3, st .x2 (c + 8 * i)]) ++
  Mont.AArch64.mul P.M P.acc A c

/-- The end, the constant in `[sC]`. -/
def finish : List Instr := P.finishAt P.sF P.sA P.sC

/-- The inversion modulo `m` (`n ≤ 8` words, or `m ≤ 2^521`): `10` batches for up to 256
bits, `13` for 320, `15` for 384, `20` for 512 and `21` for 521 (`Proof/Divstep/Iter.lean`'s
`divsteps_words`), and `C = 2^(5 B) R³ mod m`. -/
def ofMod (M : Mod) (acc base tbl m : Nat) : InvCfg :=
  let B := if M.n ≤ 4 then 10 else if M.n ≤ 5 then 13 else if M.n ≤ 6 then 15 else if M.n ≤ 8 then 20 else 21
  let C := 2 ^ (5 * B) * (2 ^ (64 * M.n)) ^ 3 % m
  { M, acc, base, tbl, B, C, Cn := m - C }

/-! ## Signed `a`, `b`

`inv` keeps `a`, `b` signed in `n + 1` words, in `(-p, 2p)` (`Proof/Divstep/TcS.lean`'s
`invRunS`): a batch reduces them by one word of Montgomery reduction (`abFn`),
which keeps them there as `|u| + |v| ≤ 2^59`, and only the end brings `a` into
`[0, p)` (`normC`). Its slots: `f`, `g`, `a`, `b` of `n + 1` words each, with a
word below each, which the updates write; `d` during `abFn`; and the
callee-saved registers that the updates change: `4 n + 14` words of the table's
`9 n`. The constant `C` is in `b`'s place. The batches of `batch` (`a`, `b` in `[0, p)`
of `n` words) remain for the P-256 inversions built on them. -/

def sFS : Nat := P.tbl + 8
def sGS : Nat := P.sFS + 8 * (P.L + 1)
def sAS : Nat := P.sGS + 8 * (P.L + 1)
def sBS : Nat := P.sAS + 8 * (P.L + 1)
def sD : Nat := P.sBS + 8 * P.L
def sR : Nat := P.sD + 8

/-- Where `-m⁻¹ mod 2⁶⁴` is, for a seeded inversion. -/
def md : Option Nat := P.seed.map Prod.snd

/-- `a = 0`, and `b = 1`, or the seed (`n + 1` words each). -/
def initAB : List Instr :=
  zerosW P.sAS P.L ++
  match P.seed with
  | none => zerosW P.sBS P.L ++ [st .x11 P.sBS]
  | some (sd, _) => copyW P.sBS sd P.M.n ++ [st .x12 (P.sBS + 8 * P.M.n)]

/-- `x11 = 1`, `x12 = 0`, `x1 = d = 1`, `x19 = B`; `f = p`, `g = x`, `a = 0`, and
`b = 1`, or the seed (`n + 1` words each). -/
def initS : List Instr :=
  [.movz .x .x11 1 0, .movz .x .x12 0 0, .movz .x .x1 1 0,
    .movz .x .x19 (BitVec.ofNat 16 P.B) 0] ++
  copyW P.sFS P.M.mo P.M.n ++ [st .x12 (P.sFS + 8 * P.M.n)] ++
  copyW P.sGS P.base P.M.n ++ [st .x12 (P.sGS + 8 * P.M.n)] ++
  P.initAB

/-- The arguments of `fgFn`. -/
def fgArgs : List Instr :=
  ptrTo .x24 (P.sFS - 8) ++ ptrTo .x21 (P.sGS - 8) ++ [.movz .x .x22 (BitVec.ofNat 16 P.L) 0]

/-- The arguments of `abFn`, `d` kept in memory. `x0` becomes `a`'s pointer, for want
of another register that every caller has saved. -/
def abArgs : List Instr :=
  [st .x1 P.sD] ++ ptrTo .x21 (P.sBS - 8) ++ ptrTo .x1 P.M.mo ++
    [.movz .x .x22 (BitVec.ofNat 16 P.M.n) 0] ++ minvCode .x8 P.M P.md ++
    [.movz .x .x24 (BitVec.ofNat 16 (P.sAS - 8)) 0, .add .x .x0 .x0 .x24]

/-- `x0`, which `abFn` leaves `n` words on, and `d` back. -/
def abBack : List Instr :=
  [.movz .x .x17 (BitVec.ofNat 16 (P.sAS - 8 + 8 * P.M.n)) 0, .sub .x .x0 .x0 .x17, ld .x1 P.sD]

/-- A batch, `a`, `b` signed. -/
def batchS : Prog isa :=
  .seq (.block (batchStartAt P.sFS P.sGS))
    (.seq divsteps (.seq (.block P.fgArgs) (.seq (linked .v31 (.call "vg_inv_fg" fgFn))
      (.seq (.block P.abArgs) (.seq (linked .v31 (.call "vg_inv_ab" abFn)) (.block P.abBack))))))

/-- The callee-saved registers that the updates change, but the counter, for fewer
than nine words: on nine, the callers keep them, which their products change too. -/
def saveRegs : List Instr :=
  if 9 ≤ P.M.n then []
  else [st .x21 P.sR, st .x22 (P.sR + 8), st .x23 (P.sR + 16), st .x24 (P.sR + 24), st .x25 (P.sR + 32)]

/-- The registers of `saveRegs`, brought back. -/
def restoreRegs : List Instr :=
  if 9 ≤ P.M.n then []
  else [ld .x21 P.sR, ld .x22 (P.sR + 8), ld .x23 (P.sR + 16), ld .x24 (P.sR + 24), ld .x25 (P.sR + 32)]

/-- A seeded inversion's end: `acc = a`, below `p`, or `-a mod p` if `f < 0`. -/
def finishSeed : List Instr :=
  zerosW P.sGS P.M.n ++ (Mont.AArch64.sub P.M P.acc P.sGS P.sAS ++
    ([.movz .x .x12 0 0] ++ ([ld .x3 (P.sFS + 8 * P.M.n)] ++ (maskOf .x3 .x3 ++ sel P.M.n P.acc P.sAS P.acc))))

/-- The end: `a` into `[0, p)`, then `finish` with the constant in `b`'s place.
A seeded inversion's `a` is already the result up to the sign of `f` (`f = p` for
`x = 0`, whose top word is zero): `acc = -a mod p`, then `a` selected instead if `f ≥ 0`. -/
def finishS : List Instr :=
  .movz .x .x12 0 0 :: normC P.M (P.sAS - 8) ++
  match P.seed with
  | none => P.finishAt P.sFS P.sAS P.sBS
  | some _ => P.finishSeed

/-- The seed of a shared inversion modulo `m`: `2^(5 B) R² mod m`, the factor
`b` starts at so that `a` ends as the result (`finish`'s `C / R`). -/
def seedOf (m : Nat) : Nat := 2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 2 % m

/-- `ofMod`, for an inversion that several curves share: the constants it
reads at `sd` (the seed, `n` words) and `md` (`-m⁻¹ mod 2⁶⁴`). -/
def ofModS (M : Mod) (acc base tbl m sd md : Nat) : InvCfg :=
  { ofMod M acc base tbl m with seed := some (sd, md) }

/-- `[acc] = [base]^(p - 2)`, by scalar divsteps (`InvNeon.lean`'s `InvCfg.inv`
chooses it or the NEON core). -/
def invScalar : Prog isa :=
  .seq (.block (P.initS ++ P.saveRegs)) (.seq (.loop P.batchS (.nonzero .x .x19))
    (.block (P.restoreRegs ++ P.finishS)))

end InvCfg

end VG.Impl.Weierstrass.AArch64
