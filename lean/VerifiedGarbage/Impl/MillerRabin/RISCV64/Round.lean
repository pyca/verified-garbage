module

public import VerifiedGarbage.Impl.Bignum.RISCV64.ModExp
public import VerifiedGarbage.Impl.Bignum.RISCV64.WinSelect
public import VerifiedGarbage.Impl.StackScratch.RISCV64

/-!
# The shared Miller–Rabin round on RISC-V

`vg_miller_rabin_round(ws = a0, ws_len = a1)`, from a prepared working space
in the compact representation (`Proof.MillerRabin.Round.compact`), as on
PPC64LE (`Impl/MillerRabin/PPC64LE/Round.lean`): the candidate `c` in array
0, the witness `b R mod c` in array 5, `R mod c` in array 9, `c − R mod c` in
array 10, the exponent `E = (c − 1) / 2^σ` in array 27, followed by `l =
2^(v₂(c − 1) mod 64)`; the table of `T_j = b^j R mod c` goes in arrays 11 to
26, and `y` in array 6.

The algorithm is the AArch64 and PPC64LE rounds' (proven against
`Proof/RsaKeyGen/MrWindow.lean`): the table; then for each window of four
bits of `E` from its top, four squarings, each or'ing the flag `P` with `y =
−1`, then `y := y T_d` and, if `d ≠ 0`, `P := y = 1 ∨ y = −1`; then three
more squarings, the flag or'ed with `y = −1` under the mask of `σ > j`. `P`
is a mask: nothing branches on a secret value, and `T_d` is selected by a
scan of the whole table (`WinSelect.lean`).

The squarings are calls of `vg_bignum_mont_sqr` (`ModExp.sqrOpC`: `MontSqr.lean`'s
`sqrTail`, its product in arrays 2 and 3, its temporary array 5, which the
selection overwrites anyway), the multiplications calls of
`vg_bignum_mont_tail` (`PublicChecked.montOpC`), in the public-key
operation's registers: `a7` array 0's base, `s5`
the arrays' size, `t0` `w`, `t1` `-c⁻¹ mod 2⁶⁴` (header word 7). Copies
are `selectAcc64`'s masked copies; a comparison `or`s the `xor`s of the words,
four at a time, and its mask is `(that = 0) − 1`, by `sltu`.

Registers kept across the multiplications: `s6` the flag, `s7` the word of
`E` being scanned, `s8` its address, `s9` the words left, `s10` the windows
left, `s11` the digit (or, building the table, the entry). The callee-saved
registers are saved in a frame of `frameBytes` bytes on the stack
(`withStackScratch`, its address in `t2`): the round writes no header word.
-/

@[expose] public section

namespace VG.Impl.MillerRabin.RISCV64

open VG.RISCV64 VG.Impl.Bignum VG.Impl.Bignum.RISCV64
open VG.Impl.Bignum.RISCV64.PublicChecked (base montOpC)
open VG.Impl.Bignum.RISCV64.ModExp (sqrOpC copy)

/-! ## The arrays -/

def aY : Nat := 6
def aW : Nat := 5
def aOne : Nat := 9
def aMinus : Nat := 10
def aTab : Nat := 11
def aE : Nat := 27

/-! ## Saving the callee-saved registers -/

/-- The frame's size: the eleven callee-saved registers but `s0`, the frame
pointer, which the code never writes, rounded up to 16 bytes. -/
def frameBytes : Nat := 96

/-- The callee-saved registers, in the order they are saved. -/
def saved (i : Nat) : Reg :=
  [.s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11].getD i .s1

/-- Save them in the frame at `t2`. -/
def save : List Instr := (List.range 11).map (fun i => .store .d (saved i) .t2 (8 * i))

/-- Restore them, from the frame at `sp`. -/
def restore : List Instr := .addSp .t2 0 :: (List.range 11).map (fun i => .load .d (saved i) .t2 (8 * i))

/-- Array 0's base in `a7`, `w` in `t0`, the arrays' size `8 (w + 2)` in `s5`
and `-c⁻¹ mod 2⁶⁴` in `t1`, from the working space at `a0`. -/
def setup : List Instr :=
  [.addi .a7 .a0 hdrBytes, .load .d .t0 .a0 (8 * sW), .shift .sll .d .s5 .t0 3, .addi .s5 .s5 16,
    .load .d .t1 .a0 (8 * sMinv)]

/-! ## Copies, selections, comparisons -/

/-- `rd :=` the base of table entry `rj`: array `11 + rj`, through `t2`. -/
def entry (rd rj : Reg) : List Instr := [.addi .t2 rj aTab, .mul .t2 .t2 .s5, .add rd .t2 .a7]

/-- Table entry `s11 := [a]`. -/
def toEntry (a : Nat) : Prog isa :=
  .seq (.block ([.li .s4 (-1)] ++ entry .a2 .s11 ++ base .a5 a ++ base .a6 a)) selectAcc64

/-- The pointers of `eqMask` at arrays `a` and `b`, the groups `⌈w / 4⌉` in
`t5`, and `s3` the bytes from the first group to the second, `8 ((w - 1) mod 4
+ 1)`. -/
def eqInit (a b : Nat) : List Instr :=
  base .t3 a ++ base .t4 b ++
    [.addi .t5 .t0 3, .shift .srl .d .t5 .t5 2, .addi .s3 .t0 (-1), .logicImm .and .s3 .s3 3,
      .addi .s3 .s3 1, .shift .sll .d .s3 .s3 3, .li .a5 0]

/-- Word `k` past the pointers compared. -/
def eqWord (k : Nat) : List Instr :=
  [.load .d .s1 .t3 (8 * k), .load .d .s2 .t4 (8 * k), .logic .xor .s1 .s1 .s2, .logic .or .a5 .a5 .s1]

/-- `n` words compared. -/
def eqWords (n : Nat) : List Instr := (List.range n).flatMap eqWord

/-- The pointers at the next group, 4 words after this one but after the
first. -/
def eqNext : List Instr := [.add .t3 .t3 .s3, .add .t4 .t4 .s3, .li .s3 32]

/-- `d :=` all ones if the `w ≥ 4` words of arrays `a` and `b` are equal, else
0: the `or` of their `xor`s is zero, and `(0 <u that) − 1` the mask. The words
are compared in groups of four, from word 0 and then up to the last word, so
the first two groups may overlap. It writes `t3`–`t5`, `s0`–`s3` and `d`. -/
def eqMask (d : Reg) (a b : Nat) : Prog isa :=
  .seq (.block (eqInit a b))
    (.seq (countLoop .t5 (eqWords 4 ++ eqNext))
      (.block [.li .s1 0, .sltu .s1 .s1 .a5, .addi d .s1 (-1)]))

/-! ## The table -/

/-- `T_0 := R mod c`, `T_1 := y := b R mod c`, then `y := y b` into each
entry from 2 to 15, then `y := R mod c`. -/
def table : Prog isa :=
  .seq (.block [.li .s11 0]) (.seq (toEntry aOne) (.seq (.block [.li .s11 1]) (.seq (toEntry aW)
    (.seq (copy aY aW) (.seq (.block [.li .s11 2])
      (.seq (.loop (.seq (montOpC aY aY aW) (.seq (toEntry aY) (.block [.addi .s11 .s11 1, .addi .t2 .s11 (-16)])))
          (.nonzero .t2))
        (copy aY aOne)))))))

/-! ## A window -/

/-- `y := y²`, the flag or'ed with `y = −1`. -/
def square : Prog isa :=
  .seq (sqrOpC aY aY aW) (.seq (eqMask .a3 aY aMinus) (.block [.logic .or .s6 .s6 .a3]))

/-- `T_d` into array 5, `d` in `s11`. -/
def select : Prog isa := .seq (.block [.addi .t6 .s11 0]) (WinSelect.winSelect aW aTab)

/-- After `y := y T_d`: the flag `P := d ≠ 0 ? (y = 1 ∨ y = −1) : P`. -/
def update : Prog isa :=
  .seq (eqMask .a3 aY aMinus) (.seq (eqMask .a4 aY aOne)
    (.block [.logic .or .a3 .a3 .a4, .li .t2 0, .sltu .t3 .t2 .s11, .sub .t3 .t2 .t3,
      .logic .xor .a3 .a3 .s6, .logic .and .a3 .a3 .t3, .logic .xor .s6 .s6 .a3]))

/-- One window, its digit at the top of `s7`: four squarings, `y := y T_d`,
the flag, then `s7 := s7 << 4`. -/
def window : Prog isa :=
  .seq square (.seq square (.seq square (.seq square
    (.seq (.block [.shift .srl .d .s11 .s7 60]) (.seq select (.seq (montOpC aY aY aW)
      (.seq update (.block [.shift .sll .d .s7 .s7 4]))))))))

/-! ## The exponent -/

/-- The windows of `E`, its words from the top, 16 windows each. -/
def windows : Prog isa :=
  .seq (.block ([.li .s6 0, .addi .s9 .t0 0] ++ base .s8 aE ++ [.shift .sll .d .t2 .t0 3, .add .s8 .s8 .t2]))
    (.loop (.seq (.block [.addi .s8 .s8 (-8), .load .d .s7 .s8 0, .li .s10 16])
        (.seq (.loop (.seq window (.block [.addi .s10 .s10 (-1)])) (.nonzero .s10))
          (.block [.addi .s9 .s9 (-1)])))
      (.nonzero .s9))

/-- `d :=` the 64-bit constant whose four 16-bit quarters are all `h`
(`h < 2^16`), through `tmp`: `lui`/`addi` build `h`, then two shifts and
`or`s repeat it. -/
def repeat16 (d tmp : Reg) (h : Nat) : List Instr :=
  let hi := (h + 0x800) / 0x1000
  [.lui d (BitVec.ofNat 20 hi), .addi d d ((h : Int) - (hi * 0x1000 : Nat)),
    .shift .sll .d tmp d 16, .logic .or d d tmp, .shift .sll .d tmp d 32, .logic .or d d tmp]

/-- The mask of `σ > j`: `l & K ≠ 0` for `l` the word after `E`, `K`'s
nibbles `0xD`, `0x9` or `0x1` for `j = 1, 2, 3`. -/
def sigK (j : Nat) : Nat := if j = 1 then 0xDDDD else if j = 2 then 0x9999 else 0x1111

/-- `t3 :=` the word `l` after `E`'s `w` words. -/
def loadL : List Instr := base .t3 aE ++ [.shift .sll .d .t2 .t0 3, .add .t3 .t3 .t2, .load .d .t3 .t3 0]

/-- A squaring after the windows: `y := y²`, the flag or'ed with `y = −1`
under the mask of `σ > j`. -/
def last (j : Nat) : Prog isa :=
  .seq (sqrOpC aY aY aW) (.seq (eqMask .a3 aY aMinus)
    (.block (loadL ++ repeat16 .t4 .t5 (sigK j) ++ [.logic .and .t3 .t3 .t4, .li .t2 0, .sltu .t3 .t2 .t3,
      .sub .t3 .t2 .t3, .logic .and .a3 .a3 .t3, .logic .or .s6 .s6 .a3])))

/-- The round: the table, the windows, the three squarings. -/
def core : Prog isa :=
  .seq table (.seq windows (.seq (last 1) (.seq (last 2) (last 3))))

/-- The header word the return address is kept in across the calls: word
23, the flag's word of the compact representation, which the round may write
(`Proof.MillerRabin.Round.Keeps`). -/
def hRa : Nat := 8 * 23

/-- `vg_miller_rabin_round`: the flag's low bit returned. The squarings and
multiplications call `vg_bignum_mont_sqr` and `vg_bignum_mont_tail`, which
write `ra`, so the return address is kept in the header word `hRa`, through
`t2 = a7 - hdrBytes`. -/
def round : Prog isa :=
  Impl.StackScratch.RISCV64.withStackScratch frameBytes .t2
    (.seq (.block (save ++ setup)) (.seq (.block [.addi .t2 .a7 (-(hdrBytes : Int)), .store .d .ra .t2 hRa]) (.seq core
      (.seq (.block [.addi .t2 .a7 (-(hdrBytes : Int)), .load .d .ra .t2 hRa])
        (.block ([.li .a0 1, .logic .and .a0 .a0 .s6] ++ restore))))))

end VG.Impl.MillerRabin.RISCV64
