module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP

/-!
# `[k]G` by the signed comb with one XYZZ accumulator and a narrower top comb, on RISC-V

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
bits, and each quadword by a tree of selections (`scan`), without a secret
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
out.

The only branches are on the counter `s1`, and every address is `s0` plus a
constant (plus `8 (p >>> 6)` for the window's words) or the table's address
plus a constant (plus a row's bytes times the counter).
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.CombS

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64
open VG.Impl.Ecdsa.RISCV64.Comb (KC treeRegs treeAt)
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

/-- Quadword `q` of the entry among the `2^L` at `a0` selected by the masks of
the number's bits, to `D`'s word `q`; by `treeAt`, as a row of six-word
entries passes offset 2047 (the same code as `tree` where it does not). -/
def scan (L q : Nat) : List Instr :=
  treeAt .a0 (Comb.Cfg.eb c) L (8 * q) treeRegs ++ sdAt .t0 wb (c.sl DX + 8 * q)

/-- The bytes of a row of `2^(w - 1)` entries. -/
def rowBytes (w : Nat) : Nat := 2 ^ (w - 1) * Comb.Cfg.eb c

/-- From the comb's first bit in `t0` and its row's address, by `row` (into
`a0`), the signed entry of `w` teeth to `D`: the window, the digit, the
masks, the row, the `2 n` quadwords, `y = -y` by the top tooth. -/
def entry (w : Nat) (row : List Instr) : Prog isa :=
  .seq (.block (CombH.Cfg.window c ++ digit c w ++ (List.range (w - 1)).flatMap Comb.Cfg.maskOfBit ++ row ++
    (List.range (2 * c.n)).flatMap (scan c (w - 1)))) (Comb.Cfg.negate c)

/-- The accumulator: `R`, and `ZZZ` at `TX`'s slot. -/
def acc : Pt := c.pt RX RY RZ

/-- `(R, ZZZ) += D` by the incomplete XYZZ mixed addition. -/
def madd : Prog isa := fprog c.FP (maddZIP c.rcbSlots (acc c) (c.pt DX DY DZ) (c.sl TX))

/-- Comb `s1 - 1` of round `i` (`w` teeth): `s1 -= 1`, its first bit
`2 w s1 + i` to `t0`, its row `s4 + s1 rowBytes` to `a0`, the entry, added. -/
def step (w i : Nat) : Prog isa :=
  .seq (.block (decCounter :: [.li .t1 (2 * w : Nat), .mul .t0 ctr .t1, .addi .t0 .t0 i])) <|
  .seq (entry c w (liAt .t1 (rowBytes c w) ++ [.mul .t5 ctr .t1, .add .a0 .s4 .t5])) (madd c)

/-- Round `i`'s top comb (`w'` teeth, from bit `2 w J + i`, the row after the
`J` rows of `w` teeth): loaded into the accumulator in the first round
(`ZZ = ZZZ = 1`), else added. -/
def top (w J w' i : Nat) (fst : Bool) : Prog isa :=
  .seq (.block (liAt .t0 (2 * w * J + i))) <|
  .seq (entry c w' ([.li .t1 (J : Nat)] ++ liAt .t5 (rowBytes c w) ++ [.mul .t5 .t1 .t5, .add .a0 .s4 .t5])) <|
    if fst then
      .block (copy c.n (c.sl RX) (c.sl DX) ++ copy c.n (c.sl RY) (c.sl DY) ++ copy c.n (c.sl RZ) (c.sl ONEP) ++
        copy c.n (c.sl TX) (c.sl ONEP))
    else madd c

/-- Round `i`: its top comb, then combs `J - 1` down to `0`. -/
def round (w J w' i : Nat) (fst : Bool) : Prog isa :=
  .seq (top c w J w' i fst) <| .seq (.block [.li ctr (J : Nat)]) (.loop (step c w i) more)

/-- `R = (0 : 1 : 0)` if its `Z` is zero: the `or` of `Z`'s words, the mask of
its being zero in `a7`, and `X`, `Y` selected by it. -/
def zeroFix : List Instr :=
  [.li .t0 0] ++ (List.range c.n).flatMap (fun j => ldAt .t1 wb (c.sl RZ + 8 * j) ++ [.logic .or .t0 .t0 .t1]) ++
  [.li .t1 0, .sltu .t0 .t1 .t0, .addi .a7 .t0 (-1)] ++
  sel c.n (c.sl RX) (c.sl RX) (c.sl ZERO) ++ sel c.n (c.sl RY) (c.sl RY) (c.sl ONEP)

/-- The comb's body: `B`, round `1`, the doubling, round `0`, then `R` in
homogeneous coordinates, or `(0 : 1 : 0)` for `O`. -/
def body (w J w' c0 : Nat) : Prog isa :=
  .seq (.block (CombH.Cfg.prep c c0)) <| .seq (round c w J w' 1 true) <|
  .seq (fprog c.FP (dblZAIP c.rcbSlots (acc c) (c.sl TX))) <| .seq (round c w J w' 0 false) <|
  .seq (fprog c.FP (ztohIP (acc c) (c.sl TX))) (.block (zeroFix c))

/-- `vg_<curve>_mul_g(ws = a0)`: the table's address (`lla`, first, into
`t0`, then `s4`), `s0`, `s1`, `s4` and `ra` kept around the body, with the
working space's base in `s0`. -/
def combFn (sym : String) (w J w' c0 : Nat) : Prog isa :=
  .seq (.block ([.lla .t0 sym] ++ sdAt .s0 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++
    sdAt .ra .a0 (c.mulSave + 16) ++ sdAt .s4 .a0 (c.mulSave + 24) ++ [.addi .s0 .a0 0, .addi .s4 .t0 0])) <|
  .seq (body c w J w' c0) (.block (ldAt .ra .s0 (c.mulSave + 16) ++ ldAt .s4 .s0 (c.mulSave + 24) ++
    ldAt .s1 .s0 (c.mulSave + 8) ++ ldAt .s0 .s0 c.mulSave))

end Cfg

/-- `c₀ = (2^N - 1 - n) / 2` for the order `n` and `N = 2 (w J + w')`. -/
def sC0 (n w J w' : Nat) : Nat := (2 ^ (2 * (w * J + w')) - 1 - n) / 2

end VG.Impl.Ecdsa.RISCV64.CombS
