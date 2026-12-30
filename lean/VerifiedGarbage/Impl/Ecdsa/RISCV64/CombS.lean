module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP

/-!
# `[k]G` by the signed comb with one XYZZ accumulator and a narrower top comb, on RISC-V: the parts

`vg_<curve>_mul_g(ws)`: `R = [k]G` for the scalar `k < n` at `K`'s slot, by
two rounds of Hamburg's comb (`Proof/Weierstrass/HambShort.lean`) over the
`N = 2 (w J + w')` bits of `B = k + c₀` (`c₀ = (2^N - 1 - n) / 2`, at `KC`
as `CombH.Cfg.prep` sets it): in round `i`, `J` combs of `w` teeth, comb `c`'s
teeth the bits `2 w c + i + 2 j` (`j < w`), then a top comb of `w'` teeth from
bit `2 w J + i`.

The table (`Impl/<Curve>/HComb2Table.lean`, in Montgomery's form, `16 n`
bytes an entry) has `J` rows of `2^(w - 1)` entries and the top comb's row of
`2^(w' - 1)`. An entry is selected as `CombH`'s is: the window of `B` at the
comb's first bit, its digit (`digit`: the low teeth's number, complemented
for a clear top tooth, whose mask goes to `PT`), the masks of the number's
bits, and each quadword by a tree of selections (`Comb.scans`), without a secret
address; then `y = -y` by the mask (`Comb.Cfg.negate`).

One XYZZ accumulator `(X, Y, ZZ, ZZZ)` in `R` and `TX`'s slot: round `1`'s
top comb's entry is loaded (`ZZ = ZZZ = 1`), its other combs from `J - 1`
down to `0` are added by the incomplete mixed addition (`maddZIP`,
madd-2008-s), the accumulator is doubled (`dblZAIP`, dbl-2008-s-1, for any
`a`), round `0`'s combs are added, its top comb first; then `R` goes to
homogeneous coordinates in place (`ztohIP`), and to `(0 : 1 : 0)` if its `Z`
is zero (`zeroFix`). Every addition but the last is exact
(`gamb_r1`, `gamb_r0`); the last is exact unless `k ≡ d (mod n)` for the
bottom comb's round-0 digit `d` (`gamb_last`), which the curve's proof rules
out. The rounds and the functions are in `Impl/Ecdsa/RISCV64/CombSFix.lean`.

The only branches are on the counter `s1`, and every address is `s5` plus a
constant (plus `8 (p >>> 6)` for the window's words) or the table's address
plus a constant (plus a row's bytes times the counter).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.CombS

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64
open VG.Impl.Ecdsa.RISCV64.Comb (KC)
open VG.Impl.Ecdsa.RISCV64.CombH (horner)

namespace Cfg

variable (c : Cfg)

/-- From the window in `t6`, a comb of `w` teeth 2 bits apart: its `w - 1`
low teeth by Horner's rule in `t2`, the top tooth's mask (all ones if it is
clear) to `PT`'s slot and `t3`, and the entry's number in `t2`, the low
teeth complemented in `w - 1` bits by that mask. -/
def digit (w : Nat) : List Instr :=
  horner 0 (w - 1) ++
  [.shift .srl .d .t3 .t6 (2 * (w - 1)), .logicImm .and .t3 .t3 1, .addi .t3 .t3 (-1)] ++ sdAt .t3 wb (c.sl PT) ++
  [.shift .srl .d .t4 .t3 (65 - w), .logic .xor .t2 .t2 .t4]

/-- The bytes of a row of `2^(w - 1)` entries. -/
def rowBytes (w : Nat) : Nat := 2 ^ (w - 1) * Comb.Cfg.eb c

/-- From the comb's first bit in `t0` and its row's address, by `row` (into
`a0`), the signed entry of `w` teeth to `D`: the window, the digit, the
masks, the row, the `2 n` quadwords, `y = -y` by the top tooth. -/
def entry (w : Nat) (row : List Instr) : Prog isa :=
  .seq (.block (CombH.Cfg.window c ++ digit c w ++ (List.range (w - 1)).flatMap Comb.Cfg.maskOfBit ++ row)) <|
  .seq (Comb.scans (w - 1) (Comb.Cfg.eb c) (2 * c.n) (c.sl DX)) (Comb.Cfg.negate c)

/-- The accumulator: `R`, and `ZZZ` at `TX`'s slot. -/
def acc : Pt := c.pt RX RY RZ

/-- `(R, ZZZ) += D` by the incomplete XYZZ mixed addition. -/
def madd : Prog isa := fprog c.FP (maddZIP c.rcbSlots (acc c) (c.pt DX DY DZ) (c.sl TX))

/-- `R = (0 : 1 : 0)` if its `Z` is zero: the `or` of `Z`'s words, the mask of
its being zero in `a7`, and `X`, `Y` selected by it. -/
def zeroFix : List Instr :=
  [.li .t0 0] ++ (List.range c.n).flatMap (fun j => ldAt .t1 wb (c.sl RZ + 8 * j) ++ [.logic .or .t0 .t0 .t1]) ++
  [.li .t1 0, .sltu .t0 .t1 .t0, .addi .a7 .t0 (-1)] ++
  sel c.n (c.sl RX) (c.sl RX) (c.sl ZERO) ++ sel c.n (c.sl RY) (c.sl RY) (c.sl ONEP)

end Cfg

/-- `c₀ = (2^N - 1 - n) / 2` for the order `n` and `N = 2 (w J + w')`. -/
def sC0 (n w J w' : Nat) : Nat := (2 ^ (2 * (w * J + w')) - 1 - n) / 2

end VG.Impl.Ecdsa.RISCV64.CombS
