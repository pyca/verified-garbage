module

public import VerifiedGarbage.TCB.RISCV64.Isa
public import VerifiedGarbage.Impl.Bignum.Layout

/-!
# Montgomery multiplication on RISC-V

The arithmetic of `[o] = [a] [b] R⁻¹ mod m` for `R = 2^(64 w)`, on numbers of
`w` words of 64 bits, least significant first, in the working space of
`Impl/Bignum/Layout.lean`: the modulus `m` at `a7`, the accumulator `T`
(`w + 1` words) at `a5` and a temporary (`w` words) at `a6`, with `o`, `a`
and `b` at `a2`, `a3` and `a4`, `w` in `t0` and `-m⁻¹ mod 2⁶⁴` in `t1`;
`m`, the accumulator and the temporary are the layout's arrays 0, 2 and 3.

The multiplication is finely integrated operand scanning (FIOS) in radix
`2⁶⁴`, as on PPC64LE (`Impl/Bignum/PPC64LE/MontMul.lean`), with the carries
out of each addition by `sltu` (the sum is below an operand exactly when it
wrapped). For each word `aᵢ` of `a`, one pass over `T`, `b` and `m` computes
`T := (T + aᵢ b + u m) / 2⁶⁴`:

* word 0: `s₀ = t₀ + aᵢ b₀ mod 2⁶⁴` and the first carry `c`, the high word
  of `t₀ + aᵢ b₀`; `u = s₀ (-m⁻¹) mod 2⁶⁴`, so that `s₀ + u m₀` is a multiple
  of `2⁶⁴`, and the second carry `d = (s₀ + u m₀) / 2⁶⁴`;
* words `j = 1` to `w - 1`: `x = tⱼ + aᵢ bⱼ + c` and `y = x mod 2⁶⁴ + u mⱼ +
  d`, each below `2¹²⁸`, `c` and `d` their high words and the low word of `y`
  stored at word `j - 1`; `(w - 1) mod 4` words one at a time, then the
  others four at a time;
* word `w`: `t_w + c + d`, stored at words `w - 1` and `w`.

Each high word of a product is at most `2⁶⁴ - 2`, so adding a carry bit to
it does not wrap.

After the `w` rounds, `T < 2 m` and `T 2^(64 w) ≡ a b (mod m)`. Then `T - m`
is computed into the temporary word by word, the borrow a bit (`sltu`), and
the borrow out of the top word `t_w` selects `T` or `T - m` with a mask.

Every loop counts a register down from a public count (`w + 1`, `w`, `(w -
1) mod 4`, `(w - 1) / 4`), and every address is a base plus a constant, the
bases advanced by 8 per word, so only the bases and `w` affect timing.

Registers: in the rounds, `a1` the rounds left, `t3`, `t4`, `a0` the
pointers into the accumulator, `b` and `m`, `t5` the words (or groups of
four) left, `t6` `aᵢ`, `t2` `u`, `a4` and `s1` the carries `c` and `d`,
`a6` and `a7` the words `bⱼ` and `mⱼ` of the step, each loaded a step ahead
(so word `w` of each is read, within its slot), `s2`, `s3` temporaries and
`s4` the carry bit of an addition; `a0` and `t4` point at `m` and `b`
between the rounds, rewound after each (so `b`'s base in `a4` is free for the
carry `c` during the rounds and restored from `t4` after them), and `a6`,
`a7` are recomputed from `a5` and `w` after them, as their slots are laid
out. In the final subtraction, `t3`, `t4`, `a0` the pointers, `t5` the words
left, `t6` and `s1` the borrows of a word, `s4` the borrow, then the mask.
The code writes `a0`, `a1`, `a3`, `t2`–`t6` and `s1`–`s4` (and `a4`, `a6`,
`a7`, which it restores), and the memory of `[o]`, the accumulator and the
temporary. It leaves `s0` alone.
-/

@[expose] public section

namespace VG.Impl.Bignum.RISCV64

open VG.RISCV64 VG.Impl.Bignum

/-! ## Loops -/

/-- `do body; cnt -= 1 while cnt ≠ 0`, for `cnt` at least 1. -/
def countLoop (cnt : Reg) (body : List Instr) : Prog isa :=
  .loop (.block (body ++ ([.addi cnt cnt (-1)] : List Instr))) (.nonzero cnt)

/-- `if t5 ≠ 0` then `t5` times `body`. -/
def countLoop? (body : List Instr) : Prog isa :=
  .ite (.zero .t5) (.block []) (countLoop .t5 body)

/-- The accumulator's first `w + 1` words := 0, the rounds' count `w` into
`a1` and their pointers at `m` and `b` into `a0` and `t4`. -/
def zeroAcc : Prog isa :=
  .seq (.block [.addi .a1 .t0 0, .addi .t3 .a5 0, .addi .t5 .t0 1, .li .t6 0, .addi .a0 .a7 0,
      .addi .t4 .a4 0])
    (countLoop .t5 [.store .d .t6 .t3 0, .addi .t3 .t3 8])

/-! ## A round -/

/-- The start of a round, for `aᵢ` at `a3` (advanced): `aᵢ` into `t6`;
`s₀ = t₀ + aᵢ b₀ mod 2⁶⁴` into `s2` and the high word of `t₀ + aᵢ b₀` (the
first carry, `c`) into `a4`; `u = s₀ (-m⁻¹) mod 2⁶⁴` into `t2`; `(s₀ + u m₀) /
2⁶⁴` (the second carry, `d`: the low word is 0) into `s1`; the pointer `t3`
at word 0 of `T` (`t4` and `a0` are at word 0 of `b` and `m`); `b₁` and `m₁`
into `a6` and `a7`, for word 1. -/
def fiosHead : List Instr :=
  [.load .d .t6 .a3 0, .addi .a3 .a3 8, .load .d .s3 .t4 0, .load .d .s2 .a5 0,
    .load .d .a6 .t4 8, .load .d .a7 .a0 8,
    .mul .a4 .t6 .s3, .mulhu .s3 .t6 .s3, .add .s2 .s2 .a4, .sltu .s4 .s2 .a4, .add .a4 .s3 .s4,
    .mul .t2 .s2 .t1,
    .load .d .s3 .a0 0, .mul .s1 .t2 .s3, .mulhu .s3 .t2 .s3, .add .s1 .s1 .s2, .sltu .s4 .s1 .s2,
    .add .s1 .s3 .s4,
    .addi .t3 .a5 0]

/-- Word `j` of a round, the pointers at word `j - 1` less `k`: `x = tⱼ + aᵢ
bⱼ + c` (`tⱼ` at `t3 + k + 8`, `bⱼ` in `a6`), `c` := its high word and `y = x
mod 2⁶⁴ + u mⱼ + d` (`mⱼ` in `a7`), `d` := its high word, and its low word
stored at `t3 + k`: word `j - 1` of `(T + aᵢ b + u m) / 2⁶⁴`; `bⱼ₊₁` and
`mⱼ₊₁` (at `t4 + k + 16` and `a0 + k + 16`) into `a6` and `a7`. -/
def fiosStep (k : Nat) : List Instr :=
  [.mul .s2 .t6 .a6, .mulhu .s3 .t6 .a6, .mul .s4 .t2 .a7, .load .d .a6 .t3 (k + 8),
    .add .a4 .a4 .a6, .sltu .a6 .a4 .a6, .add .s2 .s2 .a4, .mulhu .a7 .t2 .a7, .add .s1 .s1 .s2,
    .sltu .a4 .s2 .a4, .add .s4 .s4 .s1, .add .s3 .s3 .a6, .add .a4 .s3 .a4, .load .d .a6 .t4 (k + 16),
    .sltu .s2 .s1 .s2, .add .s2 .a7 .s2, .load .d .a7 .a0 (k + 16), .sltu .s3 .s4 .s1,
    .add .s1 .s2 .s3, .store .d .s4 .t3 k]

/-- `U` words of a round, and the pointers advanced past them. -/
def fiosGroup (U : Nat) : List Instr :=
  (List.range U).flatMap (fun k => fiosStep (8 * k)) ++
    [.addi .t3 .t3 ((8 * U : Nat) : Int), .addi .t4 .t4 ((8 * U : Nat) : Int), .addi .a0 .a0 ((8 * U : Nat) : Int)]

/-- The words of a round are done four at a time. -/
def unroll : Nat := 4

/-- `(w - 1) mod 4` into `t5`. -/
def fiosRem : List Instr := [.addi .t5 .t0 (-1), .logicImm .and .t5 .t5 3]

/-- `(w - 1) / 4` into `t5`. -/
def fiosQuot : List Instr := [.addi .t5 .t0 (-1), .shift .srl .d .t5 .t5 2]

/-- Word `w` (above `t3`, at word `w - 1`) plus both carries, stored at words
`w - 1` and `w`. -/
def fiosTop : List Instr :=
  [.load .d .s2 .t3 8, .add .a4 .a4 .s2, .sltu .s4 .a4 .s2, .add .a4 .a4 .s1, .sltu .s3 .a4 .s1,
    .add .s4 .s4 .s3, .store .d .a4 .t3 0, .store .d .s4 .t3 8]

/-- `a0` and `t4` back from word `w - 1` of `m` and `b` to word 0. -/
def fiosRewind : List Instr := [.shift .sll .d .s2 .t0 3, .addi .s2 .s2 (-8), .sub .a0 .a0 .s2, .sub .t4 .t4 .s2]

/-- One round: `T := (T + aᵢ b + u m) / 2⁶⁴`, finely integrated (FIOS): words
`1` to `w - 1` one at a time (`(w - 1) mod 4` of them), then four at a
time; then `a0` rewound. -/
def round : Prog isa :=
  .seq (.block (fiosHead ++ fiosRem))
    (.seq (countLoop? (fiosGroup 1)) (.seq (.block fiosQuot) (.seq (countLoop? (fiosGroup unroll))
      (.seq (.block fiosTop) (.block fiosRewind)))))

/-- The `w` rounds, counted by `a1`, `a0` at `m`. -/
def rounds : Prog isa :=
  .loop (.seq round (.block [.addi .a1 .a1 (-1)])) (.nonzero .a1)

/-! ## The final subtraction -/

/-- The first block of `subMod64`: its pointers, count and borrow. -/
def subMod64Init : List Instr := [.addi .t3 .a5 0, .addi .t4 .a6 0, .addi .a0 .a7 0, .addi .t5 .t0 0, .li .s4 0]

/-- `subMod64` after its first block: the words, then the top word. -/
def subMod64Rest : Prog isa :=
  .seq (countLoop .t5 [.load .d .s2 .t3 0, .load .d .s3 .a0 0, .sltu .t6 .s2 .s3,
      .sub .s2 .s2 .s3, .sltu .s1 .s2 .s4, .sub .s2 .s2 .s4, .logic .or .s4 .t6 .s1,
      .store .d .s2 .t4 0, .addi .t3 .t3 8, .addi .t4 .t4 8, .addi .a0 .a0 8])
    (.block [.load .d .s2 .t3 0, .sltu .t6 .s2 .s4, .li .s1 0, .sub .s4 .s1 .t6])

/-- `[tmp] = T - m` over `w` words, the borrow in `s4`, then `s4` := all
ones if `T < m` (the top word `t_w` is below the borrow), else 0. -/
def subMod64 : Prog isa := .seq (.block subMod64Init) subMod64Rest

/-- `[o] = mask ? T : [tmp]`, word by word, the mask in `s4`. -/
def selectAcc64 : Prog isa :=
  .seq (.block [.addi .t3 .a5 0, .addi .t4 .a6 0, .addi .a0 .a2 0, .addi .t5 .t0 0])
    (countLoop .t5 [.load .d .s2 .t4 0, .load .d .s3 .t3 0, .logic .xor .s3 .s3 .s2,
      .logic .and .s3 .s3 .s4, .logic .xor .s3 .s3 .s2, .store .d .s3 .a0 0,
      .addi .t3 .t3 8, .addi .t4 .t4 8, .addi .a0 .a0 8])

/-- `a6` and `a7` back at the temporary and `m`, the slots after and two
before the accumulator's (`a5`), of `8 (w + 2)` bytes each. -/
def restoreBases : List Instr :=
  [.shift .sll .d .s2 .t0 3, .addi .s2 .s2 16, .add .a6 .a5 .s2, .shift .sll .d .s3 .s2 1, .sub .a7 .a5 .s3]

/-- `subMod64` after `a4` is back at `b` (from `t4`) and `restoreBases`, in its
first block. -/
def restoreSubMod64 : Prog isa :=
  .seq (.block (.addi .a4 .t4 0 :: (restoreBases ++ subMod64Init))) subMod64Rest

/-- `[o] = [a] [b] R⁻¹ mod m`, for `R = 2^(64 w)`, the bases in the
registers; `a4` back at `b` (from `t4`) after the rounds. -/
def tail : Prog isa := .seq zeroAcc (.seq rounds (.seq restoreSubMod64 selectAcc64))

end VG.Impl.Bignum.RISCV64
