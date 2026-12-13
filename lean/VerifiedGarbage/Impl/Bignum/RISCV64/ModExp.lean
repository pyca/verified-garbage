module

public import VerifiedGarbage.Impl.Bignum.RISCV64.PublicChecked
public import VerifiedGarbage.Impl.Bignum.RISCV64.MontSqr
public import VerifiedGarbage.Impl.Bignum.RISCV64.Pow57
public import VerifiedGarbage.Impl.Bignum.RISCV64.WinSelect

/-!
# Modular exponentiation by a secret exponent on RISC-V: four-bit windows

`powWin`: `x^d mod m` into array 4, for `x` in array 4 and the exponent `d`'s
`s10 ≥ 1` bytes at `s9`, most significant first, as PPC64LE's
`ModExp.powWin`, in a working space of 24 arrays of the public-key
operation's layout (`PublicChecked.lean`: `a7` array 0's base, `s5` an
array's size, `t0` `w`, `t1` `-m⁻¹ mod 2⁶⁴`): `m` in array 0, `R² mod m` in
array 1, `x` and then the result in array 4, the selected entry in array 5,
the power `a` in array 6, 1 in array 7, and the table `T_j = x^j R mod m` in
arrays `8 + j` for `j < 16`. Arrays 2 and 3 are the Montgomery
multiplications' accumulator and temporary, and together the product of a
squaring (`MontSqr.lean`'s `sqrTail`, with array 5, free between windows, its
temporary).

Each byte of the exponent is two windows, one loop of them (`windowW`), as
`powWin57`'s: four Montgomery squares of `a`, counted down in `s10`, then
`a := a T_d` for the window's digit `d` (`digit`, from `s10`), `T_d` selected
by a masked scan of the whole table (`WinSelect.lean`), so that no address and
no branch depends on `d`.

For `w = 8 q`, `2 ≤ q ≤ 6` (moduli of 1024 to 3072 bits), `powWin57` is used
instead, with the windows' arithmetic in radix `2⁵⁷` (`Pow57.lean`) and the
table as above, but of `x^j 2^(64 w + q) mod m`.

`powWinFn` is `powWin` as the function `vg_bignum_pow_win`, which its
callers share (`powWinCall`).

Registers: `s7` the exponent's bits (or, building the table, the entry), `s9`
the exponent's pointer, `s10` its bytes left, and `a1` the digit (`select`).
-/

@[expose] public section

namespace VG.Impl.Bignum.RISCV64.ModExp

open VG.RISCV64 VG.Impl.Bignum VG.Impl.Bignum.RISCV64 VG.Impl.Bignum.RISCV64.PublicChecked

/-- `[o] := [a]² R⁻¹ mod m`: `sqrTail` with the bases, the temporary `p`. -/
def sqrOp (o a p : Nat) : Prog isa :=
  .seq (.block (base .a2 o ++ base .a3 a ++ base .a5 2 ++ base .a6 p)) sqrTail

/-- `vg_bignum_mont_sqr`: `sqrTail` as a function of its own, which the
callers of `sqrOpC` share. `w` and `-m⁻¹ mod 2⁶⁴` arrive in `a0` and `a1` (a
call leaves `t0`–`t6` unknown), and it moves them to `t0` and `t1`, where
`sqrTail` reads them and leaves them.

The squaring starts 8 bytes past the function's start, which is 64-byte
aligned (`align 6`): the two moves and two `mv t2, t2` (2 bytes each, run
once a call) place it there. Its rows' loops then start at 6 and 20 mod 64
(the cross products' and the reduction's), as the squares inside RSA's
public-exponent loop have them on `main`. That is a measurement on the C910
(`riscv64` Benchmarks runs 49093066430 and 49093068878), not a rule: there,
the same code with these loops at 14 and 28 mod 64 was 1.2% slower, and with
every loop at 0 mod 64 4–7% slower. -/
def sqrFn : Prog isa :=
  .seq (.block [.align 6])
    (.seq (.block [.addi .t0 .a0 0, .addi .t1 .a1 0, .addi .t2 .t2 0, .addi .t2 .t2 0])
      sqrTail)

/-- A call of `vg_bignum_mont_sqr`, `w` and `-m⁻¹ mod 2⁶⁴` passed from `t0`
and `t1`: as `sqrTail`, but for `ra`. -/
def sqrCall : Prog isa :=
  .seq (.block [.addi .a0 .t0 0, .addi .a1 .t1 0]) (.call "vg_bignum_mont_sqr" sqrFn)

/-- `sqrOp`, by a call of `vg_bignum_mont_sqr`. -/
def sqrOpC (o a p : Nat) : Prog isa :=
  .seq (.block (base .a2 o ++ base .a3 a ++ base .a5 2 ++ base .a6 p)) sqrCall

/-- `sqrOpC`, then `ra := a7`: for code that keeps a copy of array 0's base
in `ra`, which the call writes. -/
def sqrOpCR (o a p : Nat) : Prog isa := .seq (sqrOpC o a p) (.block [.addi .ra .a7 0])

/-- `s4 :=` all ones. -/
def ones : List Instr := [.li .s4 (-1)]

/-- `[o] := [a]`, for `o` other than `a`. -/
def copy (o a : Nat) : Prog isa :=
  .seq (.block (ones ++ base .a5 a ++ base .a6 a ++ base .a2 o)) selectAcc64

/-- `rd :=` the base of table entry `rj`: array `8 + rj`. -/
def entry (rd rj : Reg) : List Instr := [.addi .t2 rj 8, .mul .t2 .t2 .s5, .add rd .t2 .a7]

/-- Table entry `s7 := [6]`. -/
def toEntry : Prog isa :=
  .seq (.block (ones ++ entry .a2 .s7 ++ base .a5 6 ++ base .a6 6)) selectAcc64

/-- The table: `T_0 = R mod m`, `T_1 = x R mod m`, then `a := a T_1` into
each entry from 2 to 15 (`s7` the entry); then `a := T_0`. -/
def table : Prog isa :=
  .seq one (.seq (montOp 8 1 7) (.seq (montOp 9 4 1) (.seq (copy 6 9) (.seq (.block [.li .s7 2])
    (.seq (.loop (.seq (montOp 6 6 9) (.seq toEntry
        (.block [.addi .s7 .s7 1, .addi .t2 .s7 (-16)]))) (.nonzero .t2))
      (copy 6 8))))))

/-- Array 5 `:= T_d`, for the digit `d` in `a1`, by a scan of the whole table
(`WinSelect.lean`). -/
def select : Prog isa := .seq (.block [.addi .t6 .a1 0]) (WinSelect.winSelect 5 8)

/-- `t0 := w`, from the arrays' size `s5 = 8 (w + 2)`. -/
def wOfSize : List Instr := [.shift .srl .d .t0 .s5 3, .addi .t0 .t0 (-2)]

/-! ## In radix `2⁵⁷` -/

open Pow57

/-- `2^q` in array 7, for `w = 8 q`. -/
def pow2q : Prog isa :=
  .seq one (.block (base .t3 7 ++ [.shift .srl .d .t2 .t0 3, .li .s0 1, .shiftReg .sll .d .s0 .s0 .t2,
    .store .d .s0 .t3 0]))

/-- The table `T_j = x^j R' mod m`, for `R' = 2^(64 w + q)`. -/
def table57 : Prog isa :=
  .seq pow2q (.seq (montOp 8 7 1) (.seq (montOp 4 4 1) (.seq (copy 6 8) (.seq (.block [.li .s7 1])
    (.loop (.seq (montOp 6 6 4) (.seq toEntry (.block [.addi .s7 .s7 1, .addi .t2 .s7 (-16)]))) (.nonzero .t2))))))

/-- `M := m` and `A := T_0`. -/
def init57 : Prog isa :=
  .seq (.block pads) (.seq (copy 5 0) (.seq (unpackFrom atM) (.seq (copy 5 8) (unpackFrom atA))))

/-- The window's digit into `t6`, and the exponent's pointer moved after a byte's second one: `s10` is four times
the windows left. -/
def digit : List Instr :=
  [.load .b .t6 .s9 0, .shift .srl .d .t2 .s10 2, .logicImm .and .t2 .t2 1, .shift .sll .d .s0 .t2 2,
    .shiftReg .srl .d .t6 .t6 .s0, .logicImm .and .t6 .t6 15, .logicImm .xor .t2 .t2 1, .add .s9 .s9 .t2]

/-- `A := A E R'⁻¹ mod m` for array 5's number `E`. -/
def mulE : Prog isa := .seq (unpackFrom atE) mulOp57

/-- A window: four squares, then `A := A T_d`. -/
def window57 : Prog isa :=
  .seq (.loop (.seq sqrOp57 (.block [.addi .s10 .s10 (-1), .logicImm .and .t2 .s10 3])) (.nonzero .t2))
    (.seq (.block digit) (.seq (WinSelect.winSelect 5 8) mulE))

/-- Out of Montgomery form: `A R'⁻¹` (at most `m`) into array 6, then reduced, by `R² mod m` and 1, into array 4. -/
def exit57 : Prog isa :=
  .seq one (.seq (copy 5 7) (.seq mulE (.seq pack (.seq one (.seq (montOp 6 6 1) (montOp 4 7 6))))))

/-- A window, `s10` four times the windows left: four squares, counting `s10` down, then
`a := a T_d` for the window's digit (`digit`). -/
def windowW : Prog isa :=
  .seq (.loop (.seq (sqrOp 6 6 5) (.block [.addi .s10 .s10 (-1), .logicImm .and .t2 .s10 3])) (.nonzero .t2))
    (.seq (.block digit) (.seq (WinSelect.winSelect 5 8) (montOp 6 6 5)))

/-- `x^d mod m` into array 4, for `d`'s `s10` bytes at `s9`: the table, the
windows of every byte (`s10` four times the windows left), then out of
Montgomery form. -/
def powWin : Prog isa :=
  .seq table (.seq (.block [.shift .sll .d .s10 .s10 3]) (.seq (.loop windowW (.nonzero .s10)) (montOp 4 6 7)))

/-- `powWin` in radix `2⁵⁷`, for `w = 8 q` with `2 ≤ q ≤ 6`. -/
def powWin57 : Prog isa :=
  .seq table57 (.seq init57 (.seq (.block [.shift .sll .d .s10 .s10 3]) (.seq (.loop window57 (.nonzero .s10)) exit57)))

/-- `t2 := 0` if `powWin57` may be used: `w = 8 q`, `16 ≤ w ≤ 48` and fewer than `2³²` bytes of exponent. -/
def may57 : List Instr :=
  [.logicImm .and .t2 .t0 7, .addi .t3 .t0 (-16), .li .t4 33, .sltu .t3 .t3 .t4, .logicImm .xor .t3 .t3 1,
    .logic .or .t2 .t2 .t3, .shift .srl .d .t3 .s10 32, .logic .or .t2 .t2 .t3]

/-- `powWin` as the function `name`, which a call enters with `ra` and
`t0`–`t6` changed: it computes `w` (`wOfSize`) and `-m⁻¹ mod 2⁶⁴` (`minv`)
again, and uses `powWin57` where it may. The caller's `ra` is lost, as with any call. -/
def powWinCall (name : String) : Prog isa :=
  .call name (.seq (.block (wOfSize ++ minv ++ may57)) (.ite (.zero .t2) powWin57 powWin))

/-- `powWin` as the function `vg_bignum_pow_win`, which DSA and RSA's CRT
call. -/
def powWinFn : Prog isa := powWinCall "vg_bignum_pow_win"

end VG.Impl.Bignum.RISCV64.ModExp
