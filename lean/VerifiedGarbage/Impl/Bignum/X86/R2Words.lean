module

public import VerifiedGarbage.Impl.Bignum.X86.PublicRt

/-!
# `2^(10 B) mod M` by word steps (i686)

For the modulus `M` (number 0) of `n_len` bytes, `W' = ⌈n_len / 4⌉` words
up to its top word, which is not zero, and the width `B = 8 ⌈n_len / 8⌉`:
number 4 set to `2^(32 (W' - 1))`, below `M`, then `⌊10 B / 32⌋ - (W' - 1)`
steps `x := x 2^32 mod M`, each a step of long division (Knuth, TAOCP vol. 2,
§4.3.1, Algorithm D), which leave `2^(32 ⌊10 B / 32⌋) mod M`:

* the quotient `q = ⌊x 2^32 / M⌋` is that of `2^z x 2^32` by `2^z M`, for
  the leading zeros `z` of `M`'s top word, whose top word `d` has its top bit
  set: `q̂ = min(⌊(u₂ 2^32 + u₁) / d⌋, 2^32 - 1)` from the top words `u₂`, `u₁`
  of `2^z x` gives `q ≤ q̂ ≤ q + 2`; `2^z` (`p`) and `d` once (`norm`), by
  doublings under a mask, and `u₂`, `u₁` each step by products with `p`
  (`top`), so that `M` and `x` are never shifted;
* `⌊(u₂ 2^32 + u₁) / d⌋` by the reciprocal `v = ⌊(2^64 - 1) / d⌋ - 2^32`
  (Möller and Granlund, "Improved division by invariant integers", IEEE Trans.
  Computers 60(2), 2011, Algorithm 4), with its two corrections by masks
  (`quot`); `v` once, by restoring division, a bit at a time (`recip`);
* `t = x 2^32 - q̂ M` over `W' + 1` words in two's complement (`mulSub`),
  whose carry `hi(q̂ Mᵢ + c) + borrow` fits a word and is kept in the next
  word of `t`;
* `q̂` refined to the 3-by-2 estimate `min(⌊U / D⌋, 2^32 - 1)` from the top
  three words `U` of `2^z x` and the top two `D` of `2^z M`, which gives
  `q ≤ q̂ ≤ q + 1`, by `U - q̂ D` over three words and two corrections by
  masks (`refine3`);
* `M` added to `t` if it is negative, once, by a mask (`addBack`);
* `t` back into `x` (`copyBack`).

Every branch and address depends only on `n_len`: the counts are fixed
(31 doublings, 32 bits) or the lengths', and the arithmetic on `M`'s words is
branch-free. Widths are computed from the arguments and kept in registers,
never read back from the working area, so that the taint analysis sees every
address as public; only the steps' count is, which the proof of constant
time relates by its value. The working area's header holds `p`
(160), `d` (164), `v` (168), the mask of `u₂ = d` (172), the steps left
(176), `q̂` (180), `u₀` (184), `u₂` (188) and `d₁` (192), and `t` is
number 5.
-/

@[expose] public section
namespace VG.Impl.Bignum.X86.R2Words
open VG VG.X86 VG.Impl.Mont.X86 VG.Impl.Bignum.X86.PublicRt

def seqs : List (Prog isa) → Prog isa
  | [] => .block []
  | [c] => c
  | c :: cs => .seq c (seqs cs)

/-! The scalars' header words, from a base `h`: `R2Words`' own are at `h = 160`; `quot` and
`refine3` take the base, so that a working area with another header can run them. -/

def oP (h : Nat := 160) : Nat := h
def oD (h : Nat := 160) : Nat := h + 4
def oV (h : Nat := 160) : Nat := h + 8
def oMask (h : Nat := 160) : Nat := h + 12
def oSteps (h : Nat := 160) : Nat := h + 16
def oQ (h : Nat := 160) : Nat := h + 20
def oU0 (h : Nat := 160) : Nat := h + 24
def oU2 (h : Nat := 160) : Nat := h + 28
def oD1 (h : Nat := 160) : Nat := h + 32

/-- A header word. -/
def hd (o : Nat) : MemOp := at_ .edi o

/-- `r = 4 W' = 4 ⌈n_len / 4⌉`, for `n_len` at `op` (`R2Words`' own: argument 1). -/
def width4 (r : Reg) (op : MemOp := argAt 0 1) : List Instr :=
  [.mov r (.mem op), .alu .add r (.imm 3), .shift .shr r 2, .alu .add r (.reg r), .alu .add r (.reg r)]

/-- `r = edi + 256 + j B + 4 W' - 4 i`, a pointer to word `W' - i` of number
`j`, and `t = 4 W'`. -/
def topPtr (r : Reg) (j i : Nat) (t : Reg) : List Instr :=
  slotPtr r j t ++ width4 t ++ [.alu .add r (.reg t), .alu .sub r (.imm (BitVec.ofNat 32 (4 * i)))]

/-! ## `p = 2^z` and `d` -/

/-- A doubling of `esi` and then `eax` where the top bit of `eax` is clear,
the mask formed from `eax` for each; `edx` counts down. -/
def normBit : List Instr :=
  [.mov .ecx (.reg .eax), .shift .shr .ecx 31, .alu .sub .ecx (.imm 1), .alu .and .ecx (.reg .esi),
    .alu .add .esi (.reg .ecx), .mov .ecx (.reg .eax), .shift .shr .ecx 31, .alu .sub .ecx (.imm 1),
    .alu .and .ecx (.reg .eax), .alu .add .eax (.reg .ecx), .alu .sub .edx (.imm 1)]

/-- `p = 2^z` at 160 for the leading zeros `z` of `M`'s top word
`M[W' - 1]`, by 31 doublings under a mask; `d = M[W' - 1] p +
hi(M[W' - 2] p)` at 164; and `d₁ = lo(M[W' - 2] p) + hi(M[W' - 3] p)`, the
next word of `2^z M`, at 192. -/
def norm : Prog isa := seqs [
  .block (topPtr .ebx 0 3 .ecx ++
    [.mov .eax (.mem (at_ .ebx 8)), .mov .esi (.imm 1), .mov .edx (.imm 31)]),
  .loop (.block normBit) .ne,
  .block [.store (hd oP) .esi, .mov .ecx (.reg .eax), .mov .eax (.mem (at_ .ebx 4)), .mul .esi,
    .alu .add .ecx (.reg .edx), .store (hd oD) .ecx, .mov .ecx (.reg .eax), .mov .eax (.mem (at_ .ebx 0)),
    .mul .esi, .alu .add .ecx (.reg .edx), .store (hd oD1) .ecx]]

/-! ## `v` -/

/-- A bit of restoring division by `d` (`esi`) of the remainder `r < d`
(`edx`) and a one bit: `d` is subtracted from `2 r + 1` where `r ≥ d - 1 - r`
(a mask in `ebx`, from a comparison that cannot wrap), `r := 2 r + 1 - d` or
`2 r + 1`; the quotient `ecx := 2 ecx + 1` if so, `2 ecx` otherwise; and the
count `edi` down. -/
def divBit : List Instr :=
  [.mov .eax (.reg .esi), .alu .sub .eax (.imm 1), .alu .sub .eax (.reg .edx), .alu .cmp .edx (.reg .eax),
    .alu .sbb .ebx (.reg .ebx), .alu .xor .ebx (.imm (-1)), .alu .add .edx (.reg .edx), .alu .add .edx (.imm 1),
    .mov .eax (.reg .esi), .alu .and .eax (.reg .ebx), .alu .sub .edx (.reg .eax),
    .alu .add .ecx (.reg .ecx), .alu .sub .ecx (.reg .ebx), .alu .sub .edi (.imm 1)]

/-- `v = ⌊((2^32 - 1 - d) 2^32 + 2^32 - 1) / d⌋` at 168, by 32 bits of
restoring division; `edi` counts them, and is set back from argument 4. -/
def recip : Prog isa := seqs [
  .block [.mov .esi (.mem (hd oD)), .mov .edx (.reg .esi), .alu .xor .edx (.imm (-1)), .mov .ecx (.imm 0),
    .mov .edi (.imm 32)],
  .loop (.block divBit) .ne,
  .block [.mov .edi (.mem (argAt 0 4)), .store (hd oV) .ecx]]

/-! ## A step -/

/-- From `ebx` at `x[W' - 4]`: `u₁` at 172, and `u₂` into `eax` and at 188, the words `W' - 2` and
`W' - 1` of `2^z x` for `x` number 4: `lo(x[W' - 2] p) + hi(x[W' - 3] p)` and
`lo(x[W' - 1] p) + hi(x[W' - 2] p)`; and the word `W' - 3`, `u₀ =
lo(x[W' - 3] p) + hi(x[W' - 4] p)`, at 184. -/
def topWords : List Instr :=
  [.mov .esi (.mem (hd oP)), .mov .eax (.mem (at_ .ebx 0)), .mul .esi, .mov .ecx (.reg .edx),
    .mov .eax (.mem (at_ .ebx 4)), .mul .esi, .alu .add .eax (.reg .ecx), .mov .ecx (.reg .edx),
    .store (hd oU0) .eax,
    .mov .eax (.mem (at_ .ebx 8)), .mul .esi, .alu .add .eax (.reg .ecx), .mov .ecx (.reg .edx),
    .mov .ebx (.mem (at_ .ebx 12)), .store (hd oMask) .eax,
    .mov .eax (.reg .ebx), .mul .esi, .alu .add .eax (.reg .ecx), .store (hd oU2) .eax]

/-- `topWords` from a pointer to `x[W' - 4]`. -/
def top : List Instr := topPtr .ebx 4 4 .ecx ++ topWords

/-- `q̂` at 180 from `u₂` (`eax`) and `u₁` (172): the mask of `u₂ = d`
(as `u₂ ≤ d`, of `d - u₂ < 1`) at 180 and `u₂` cleared under it; `(q₁, q₀)
= v u₂ + (u₂, u₁)`, the candidate `q₁ + 1` (`ebx`) and its remainder `r =
u₁ - (q₁ + 1) d mod 2^32` (`edx`); one less and `r + d` if `r > q₀`, one
more if then `r ≥ d`; and all ones where `u₂ = d`. -/
def quot (h : Nat := 160) : List Instr :=
  [.mov .ecx (.mem (hd (oD h))), .alu .sub .ecx (.reg .eax), .alu .cmp .ecx (.imm 1), .alu .sbb .ecx (.reg .ecx),
    .store (hd (oQ h)) .ecx, .alu .xor .ecx (.imm (-1)), .alu .and .eax (.reg .ecx),
    .mov .ecx (.reg .eax), .mov .eax (.mem (hd (oV h))), .mul .ecx, .alu .add .eax (.mem (hd (oMask h))),
    .alu .adc .edx (.reg .ecx),
    .mov .ebx (.reg .edx), .alu .add .ebx (.imm 1), .mov .ecx (.reg .eax), .mov .eax (.reg .ebx),
    .mov .esi (.mem (hd (oD h))), .mul .esi, .mov .edx (.mem (hd (oMask h))), .alu .sub .edx (.reg .eax),
    .alu .cmp .ecx (.reg .edx), .alu .sbb .eax (.reg .eax), .alu .add .ebx (.reg .eax),
    .alu .and .eax (.reg .esi), .alu .add .edx (.reg .eax),
    .mov .eax (.reg .esi), .alu .sub .eax (.imm 1), .alu .cmp .eax (.reg .edx), .alu .adc .ebx (.imm 0),
    .alu .or .ebx (.mem (hd (oQ h))), .store (hd (oQ h)) .ebx]

/-- `t = U - q̂ D` over three words, into `eax`, `ecx`, `esi`, for `q̂` (180),
`U = (u₂, u₁, u₀)` (188, 172, 184) and `D = (d, d₁)` (164, 192): `q̂ D` into
`edx`, `eax`, `ebx`, and its subtraction. -/
def quot3 (h : Nat := 160) : List Instr :=
  [.mov .ecx (.mem (hd (oQ h))), .mov .eax (.mem (hd (oD1 h))), .mul .ecx, .mov .ebx (.reg .eax), .mov .esi (.reg .edx),
    .mov .eax (.mem (hd (oD h))), .mul .ecx, .alu .add .eax (.reg .esi), .alu .adc .edx (.imm 0),
    .mov .esi (.mem (hd (oU0 h))), .alu .sub .esi (.reg .ebx), .mov .ecx (.mem (hd (oMask h))), .alu .sbb .ecx (.reg .eax),
    .mov .eax (.mem (hd (oU2 h))), .alu .sbb .eax (.reg .edx)]

/-- If `t` is negative (the top bit of `eax`): `q̂ := q̂ - 1` (180) and
`t := t + D`, by a mask. -/
def fix3 (h : Nat := 160) : List Instr :=
  [.mov .edx (.reg .eax), .alu .add .edx (.reg .edx), .alu .sbb .edx (.reg .edx),
    .mov .ebx (.mem (hd (oQ h))), .alu .add .ebx (.reg .edx), .store (hd (oQ h)) .ebx,
    .mov .ebx (.reg .edx), .alu .and .ebx (.mem (hd (oD1 h))), .alu .and .edx (.mem (hd (oD h))),
    .alu .add .esi (.reg .ebx), .alu .adc .ecx (.reg .edx), .alu .adc .eax (.imm 0)]

/-- `q̂` at 180 refined to the 3-by-2 estimate `min(⌊U / D⌋, 2^32 - 1)`, which
is at least the quotient `q` and at most `q + 1`, by `quot3` and `fix3`
twice. -/
def refine3 (h : Nat := 160) : List Instr := quot3 h ++ fix3 h ++ fix3 h

/-- `mulSub`'s pointers: `ebx` at `M`, `esi` at `x`, `ecx = q̂`, and `edi`
at `t`. -/
def subPtrs : List Instr :=
  slotPtr .ebx 0 .edx ++ slotPtr .esi 4 .edx ++ [.mov .ecx (.mem (hd oQ))] ++ slotPtr .edi 5 .edx

/-- Word 0 of `t = x 2^32 - q̂ M`: `0 - lo(q̂ M₀)`, and the carry
`hi(q̂ M₀) + borrow` into the next word of `t`, which word 1 replaces once it
has read it; then `ebx` at `M₁` and `edi` at `t₁`. -/
def subHead : List Instr :=
  [.mov .eax (.mem (at_ .ebx 0)), .mul .ecx, .store (at_ .edi 4) .edx, .mov .edx (.imm 0),
    .alu .sub .edx (.reg .eax), .store (at_ .edi 0) .edx, .alu .sbb .eax (.reg .eax), .mov .edx (.mem (at_ .edi 4)),
    .alu .sub .edx (.reg .eax), .store (at_ .edi 4) .edx, .alu .add .ebx (.imm 4), .alu .add .edi (.imm 4)]

/-- Word `i` of `t`: `x[i - 1] - lo(q̂ Mᵢ + c)` for the carry `c` in it, and
the carry `hi(q̂ Mᵢ + c) + borrow` into the next. -/
def subWord : List Instr :=
  [.mov .eax (.mem (at_ .ebx 0)), .mul .ecx, .alu .add .eax (.mem (at_ .edi 0)), .alu .adc .edx (.imm 0),
    .store (at_ .edi 4) .edx, .mov .edx (.mem (at_ .esi 0)), .alu .sub .edx (.reg .eax), .store (at_ .edi 0) .edx,
    .alu .sbb .eax (.reg .eax), .mov .edx (.mem (at_ .edi 4)), .alu .sub .edx (.reg .eax), .store (at_ .edi 4) .edx,
    .alu .add .ebx (.imm 4), .alu .add .esi (.imm 4), .alu .add .edi (.imm 4)]

/-- Whether `ebx` is still below `M`'s word `W'`: the borrow of
`ebx - ws - 256 - n_len`, for `ws` and `n_len` the arguments 4 and 1. -/
def subTest : List Instr :=
  [.mov .eax (.reg .ebx), .alu .sub .eax (.mem (argAt 0 4)), .alu .sub .eax (.imm 256), .alu .cmp .eax (.mem (argAt 0 1))]

/-- A word of `mulSub`'s loop, and whether another follows. -/
def subBody : List Instr := subWord ++ subTest

/-- Word `W'` of `t`: `x[W' - 1] - c`; and `edi` set back from argument 4. -/
def subTop : List Instr :=
  [.mov .edx (.mem (at_ .esi 0)), .alu .sub .edx (.mem (at_ .edi 0)), .store (at_ .edi 0) .edx,
    .mov .edi (.mem (argAt 0 4))]

/-- `t := x 2^32 - q̂ M` over `W' + 1` words, modulo `2^(32 (W' + 1))`. -/
def mulSub : Prog isa := seqs [.block (subPtrs ++ subHead), .loop (.block subBody) .b, .block subTop]

/-- The mask of `t`'s sign (the top bit of its word `W'`) into `ecx`, no
carry in `esi`; `ebx` at `M`, `edx` at `t`, `edi` counting `4 W'` bytes. -/
def addHead : List Instr :=
  slotPtr .ebx 0 .edx ++ slotPtr .edx 5 .eax ++ width4 .edi ++
  [.mov .eax (.reg .edx), .alu .add .eax (.reg .edi), .mov .eax (.mem (at_ .eax 0)), .alu .add .eax (.reg .eax),
    .alu .sbb .ecx (.reg .ecx), .mov .esi (.imm 0)]

/-- Word `i` of `t := t + (M & mask)`, the carry in `esi` (a mask). -/
def addBody : List Instr :=
  [.mov .eax (.mem (at_ .ebx 0)), .alu .and .eax (.reg .ecx), .alu .add .esi (.reg .esi),
    .alu .adc .eax (.mem (at_ .edx 0)), .store (at_ .edx 0) .eax, .alu .sbb .esi (.reg .esi),
    .alu .add .ebx (.imm 4), .alu .add .edx (.imm 4), .alu .sub .edi (.imm 4)]

/-- Word `W'` of `t` plus the carry; `edi` set back from argument 4. -/
def addTop : List Instr :=
  [.mov .eax (.mem (at_ .edx 0)), .alu .sub .eax (.reg .esi), .store (at_ .edx 0) .eax,
    .mov .edi (.mem (argAt 0 4))]

/-- `t := t + M` if `t` is negative, modulo `2^(32 (W' + 1))`. -/
def addBack : Prog isa := seqs [.block addHead, .loop (.block addBody) .ne, .block addTop]

/-- The `W'` words of `t` into `x`; `edi` set back from argument 4. -/
def copyBack : Prog isa := seqs [
  .block (slotPtr .esi 5 .edx ++ slotPtr .edx 4 .eax ++ width4 .edi),
  .loop (.block [.mov .eax (.mem (at_ .esi 0)), .store (at_ .edx 0) .eax, .alu .add .esi (.imm 4),
    .alu .add .edx (.imm 4), .alu .sub .edi (.imm 4)]) .ne,
  .block [.mov .edi (.mem (argAt 0 4))]]

/-- `x := x 2^32 mod M`. -/
def step : Prog isa := seqs [.block (top ++ quot ++ refine3), mulSub, addBack, copyBack]

/-- The steps' count `⌊5 B / 16⌋ - W' + 1` at 176. -/
def count : List Instr :=
  widthB 0 .eax ++ [.mov .ecx (.reg .eax), .alu .add .eax (.reg .ecx), .alu .add .eax (.reg .eax),
    .alu .add .eax (.reg .ecx), .shift .shr .eax 4, .alu .add .eax (.imm 1)] ++ width4 .edx ++
  [.shift .shr .edx 2, .alu .sub .eax (.reg .edx), .store (hd oSteps) .eax]

/-- The steps, their count at 176. -/
def stepLoop : Prog isa :=
  .loop (.seq step (.block [.mov .eax (.mem (hd oSteps)), .alu .sub .eax (.imm 1), .store (hd oSteps) .eax])) .ne

/-! ## `2^(10 B) mod M` -/

/-- Number 4 set to `2^(32 (W' - 1))`. -/
def seedX : Prog isa :=
  .seq (zero 4) (.block (topPtr .eax 4 1 .ecx ++ [.mov .edx (.imm 1), .store (at_ .eax 0) .edx]))

/-- The count of `tail`'s doublings, `16 (B / 8 mod 2)`, stored at 176. -/
def tailHead : List Instr :=
  widthB 0 .esi ++ [.shift .shr .esi 3, .alu .and .esi (.imm 1), .alu .add .esi (.reg .esi),
    .alu .add .esi (.reg .esi), .alu .add .esi (.reg .esi), .alu .add .esi (.reg .esi), .store (hd oSteps) .esi]

/-- One of `tail`'s doublings, and the count at 176 down one. -/
def tailBody : Prog isa :=
  .seq (doubleStep 4) (.block [.mov .eax (.mem (hd oSteps)), .alu .sub .eax (.imm 1), .store (hd oSteps) .eax])

/-- `10 B mod 32 = 16 (B / 8 mod 2)` doublings of number 4 modulo `M`,
counted at 176. -/
def tail : Prog isa := .seq (.block tailHead) (.ite .e (.block []) (.loop tailBody .ne))

/-- What the steps need: `p`, `d`, `v`, `x = 2^(32 (W' - 1))` and the
steps' count. -/
def prep : Prog isa := seqs [norm, recip, seedX, .block count]

/-- Number 4 set to `2^(10 B) mod M`. -/
def run : Prog isa := .seq prep (.seq stepLoop tail)

/-! ## The step's pieces with `ebp`, which `WordModRt` and `RecoverDetRt` still run -/

/-- `q̂` at 180 from `u₂` (`eax`) and `u₁` (`ebp`): the mask of `u₂ = d`
(as `u₂ ≤ d`, of `d - u₂ < 1`) at 172 and `u₂` cleared under it; `(q₁, q₀)
= v u₂ + (u₂, u₁)`, the candidate `q₁ + 1` (`ebx`) and its remainder `r =
u₁ - (q₁ + 1) d mod 2^32` (`edx`); one less and `r + d` if `r > q₀`, one
more if then `r ≥ d`; and all ones where `u₂ = d`. -/
def quotE (h : Nat := 160) : List Instr :=
  [.mov .ecx (.mem (hd (oD h))), .alu .sub .ecx (.reg .eax), .alu .cmp .ecx (.imm 1), .alu .sbb .ecx (.reg .ecx),
    .store (hd (oMask h)) .ecx, .alu .xor .ecx (.imm (-1)), .alu .and .eax (.reg .ecx),
    .mov .ecx (.reg .eax), .mov .eax (.mem (hd (oV h))), .mul .ecx, .alu .add .eax (.reg .ebp),
    .alu .adc .edx (.reg .ecx),
    .mov .ebx (.reg .edx), .alu .add .ebx (.imm 1), .mov .ecx (.reg .eax), .mov .eax (.reg .ebx),
    .mov .esi (.mem (hd (oD h))), .mul .esi, .mov .edx (.reg .ebp), .alu .sub .edx (.reg .eax),
    .alu .cmp .ecx (.reg .edx), .alu .sbb .eax (.reg .eax), .alu .add .ebx (.reg .eax),
    .alu .and .eax (.reg .esi), .alu .add .edx (.reg .eax),
    .mov .eax (.reg .esi), .alu .sub .eax (.imm 1), .alu .cmp .eax (.reg .edx), .alu .adc .ebx (.imm 0),
    .alu .or .ebx (.mem (hd (oMask h))), .store (hd (oQ h)) .ebx]

/-- `t = U - q̂ D` over three words, into `eax`, `ebp`, `esi`, for `q̂` (180)
into `ecx`, `U = (u₂, u₁, u₀)` (188, `ebp`, 184) and `D = (d, d₁)` (164,
192): `q̂ D` into `edx`, `eax`, `ebx`, and its subtraction. -/
def quot3E (h : Nat := 160) : List Instr :=
  [.mov .ecx (.mem (hd (oQ h))), .mov .eax (.mem (hd (oD1 h))), .mul .ecx, .mov .ebx (.reg .eax), .mov .esi (.reg .edx),
    .mov .eax (.mem (hd (oD h))), .mul .ecx, .alu .add .eax (.reg .esi), .alu .adc .edx (.imm 0),
    .mov .esi (.mem (hd (oU0 h))), .alu .sub .esi (.reg .ebx), .alu .sbb .ebp (.reg .eax),
    .mov .eax (.mem (hd (oU2 h))), .alu .sbb .eax (.reg .edx)]

/-- If `t` is negative (the top bit of `eax`): `q̂ := q̂ - 1` and `t := t + D`,
by a mask. -/
def fix3E (h : Nat := 160) : List Instr :=
  [.mov .edx (.reg .eax), .alu .add .edx (.reg .edx), .alu .sbb .edx (.reg .edx), .alu .add .ecx (.reg .edx),
    .mov .ebx (.reg .edx), .alu .and .ebx (.mem (hd (oD1 h))), .alu .and .edx (.mem (hd (oD h))),
    .alu .add .esi (.reg .ebx), .alu .adc .ebp (.reg .edx), .alu .adc .eax (.imm 0)]

/-- `q̂` at 180 refined to the 3-by-2 estimate `min(⌊U / D⌋, 2^32 - 1)`, which
is at least the quotient `q` and at most `q + 1`, by `quot3` and `fix3`
twice. -/
def refine3E (h : Nat := 160) : List Instr := quot3E h ++ fix3E h ++ fix3E h ++ [.store (hd (oQ h)) .ecx]

/-- Word `i` of `t`: `x[i - 1] - lo(q̂ Mᵢ + c)` for the carry `c` in it, and
the carry `hi(q̂ Mᵢ + c) + borrow` into the next. -/
def subBodyE : List Instr :=
  [.mov .eax (.mem (at_ .ebx 0)), .mul .ecx, .alu .add .eax (.mem (at_ .ebp 0)), .alu .adc .edx (.imm 0),
    .store (at_ .ebp 4) .edx, .mov .edx (.mem (at_ .esi 0)), .alu .sub .edx (.reg .eax), .store (at_ .ebp 0) .edx,
    .alu .sbb .eax (.reg .eax), .mov .edx (.mem (at_ .ebp 4)), .alu .sub .edx (.reg .eax), .store (at_ .ebp 4) .edx,
    .alu .add .ebx (.imm 4), .alu .add .esi (.imm 4), .alu .add .ebp (.imm 4), .alu .sub .edi (.imm 4)]

/-- Word `i` of `t := t + (M & mask)`, the carry in `esi` (a mask). -/
def addBodyE : List Instr :=
  [.mov .eax (.mem (at_ .ebx 0)), .alu .and .eax (.reg .ecx), .alu .add .esi (.reg .esi),
    .alu .adc .eax (.mem (at_ .ebp 0)), .store (at_ .ebp 0) .eax, .alu .sbb .esi (.reg .esi),
    .alu .add .ebx (.imm 4), .alu .add .ebp (.imm 4), .alu .sub .edi (.imm 4)]

end VG.Impl.Bignum.X86.R2Words
