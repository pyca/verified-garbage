module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.WindowU
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb
public import VerifiedGarbage.Impl.P521.HComb6STable
public import VerifiedGarbage.Impl.Weierstrass.CombForm
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP

/-!
# `[k]G` on P-521 by Hamburg's signed comb on RISC-V, in 58-bit limbs

`vg_p521_mul_g(ws)`: `R = [k]G` for the scalar `k` at `K`'s slot, on
`vg_p521_mul`'s layout and field arithmetic
(`Impl/Ecdsa/RISCV64/WindowU.lean`: elements of nine 58-bit limbs), by two
rounds of Hamburg's comb (`Proof/Weierstrass/HambShort.lean`) over the
`N = 522` bits of `B = k + c₀` (`c₀ = (2⁵²² - 1 - n) / 2`): in round `i`, 43
combs of 6 teeth, comb `c`'s teeth the bits `12 c + i + 2 j` (`j < 6`), then a
top comb of 3 teeth from bit `516 + i`, from the table
`Impl/P521/HComb6STable.lean`: rows `0 … 42` the combs' (32 entries), row 43
the top comb's (4 entries). Row `r` of the static `VG_P521_HCOMB6S` holds its
affine points (entry `e`: `x` then `y`, nine words each, in Montgomery's form,
144 bytes), 4608 bytes a row.

`B` goes to `KC`'s slot (ten words, `CombH.Cfg.prep`); one, `a` and `b`, in
Montgomery's form, to limbs (`convIn`). An entry is selected from the window of
`B` at the comb's first bit (`CombH.Cfg.window`): its digit (`digit`: the low
teeth's number, complemented for a clear top tooth, whose mask is kept at
`MS`), the masks of the number's bits, and each of its 18 quadwords by a tree
of selections without a secret address (`scanFull`, `scanTop`); then its
coordinates go to limbs (`toU`), and `y = -y` by the mask.

One XYZZ accumulator `(X, Y, ZZ, ZZZ)` in `R` and `TX`'s slot: round `1`'s top
comb's entry is loaded (`ZZ = ZZZ = 1`), its other combs from 42 down to 0 are
added by the incomplete mixed addition (`maddZIP`), the accumulator is doubled
(`dblZAIP`), round `0`'s combs are added, its top comb first; then `R` goes to
homogeneous coordinates in place (`ztohIP`) and back to Montgomery's form
(`convOut`). Every addition is exact for `1 ≤ k < n` (`gamb_r1`, `gamb_r0`,
`gamb_last`, and the curve's check of the last).

The only branches are on the counter, and every address is `s0` plus a
constant (plus `8 (p >>> 6)` for the window's words) or the table's address
plus a constant (plus `4608` times the counter). The table's address is in
`s4`, as in `Comb.lean`'s functions.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.CombU

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64
open VG.Impl.Ecdsa.RISCV64.WindowU (c F S toU setIn UONE UA UB convOut)
open VG.Impl.Ecdsa.RISCV64.Comb (KC maskReg treeRegs pick tree)
open VG.Impl.Ecdsa.RISCV64.CombH (horner)

/-- The full combs. -/
def nc : Nat := 43

/-- The bytes of an entry. -/
def eb : Nat := 144

/-- Where the top tooth's mask is kept, after `B`'s ten words. -/
def MS : Nat := c.sl KC + 80

/-- The selection of quadword `q` among `2 ^ L` groups of eight entries,
from the group at `a7` on, into the first of the registers: a group by
`tree` over the masks of bits 0 to 2, `a7` then on to the next, and two
halves' selections by the mask of bit `3 + L`. -/
def groups (q : Nat) : Nat → List Reg → List Instr
  | 0, rs => tree .a7 eb 3 (8 * q) rs ++ [.addi .a7 .a7 (8 * eb)]
  | L + 1, a :: b :: rs => groups q L (a :: b :: rs) ++ groups q L (b :: rs) ++ pick a b (maskReg (3 + L))
  | _, _ => []

/-- From the window in `t6`, a comb of `w` teeth 2 bits apart: its `w - 1`
low teeth by Horner's rule in `t2`, the top tooth's mask (all ones if it is
clear) to `MS` and `t3`, and the entry's number in `t2`, the low teeth
complemented in `w - 1` bits by that mask. -/
def digit (w : Nat) : List Instr :=
  horner 0 (w - 1) ++
  [.shift .srl .d .t3 .t6 (2 * (w - 1)), .logicImm .and .t3 .t3 1, .addi .t3 .t3 (-1)] ++ sdAt .t3 wb MS ++
  [.shift .srl .d .t4 .t3 (65 - w), .logic .xor .t2 .t2 .t4]

/-- Quadword `q` of a full comb's entry, among the 32 of the row at `a0`, to
`D` at `8 q`. -/
def scanFull (q : Nat) : List Instr :=
  .addi .a7 .a0 0 :: (groups q 2 treeRegs ++ [.store .d .t0 wb (c.sl DX + 8 * q)])

/-- Quadword `q` of the top comb's entry, among the 4 of the row at `a0`, to
`D` at `8 q`. -/
def scanTop (q : Nat) : List Instr :=
  tree .a0 eb 2 (8 * q) treeRegs ++ [.store .d .t0 wb (c.sl DX + 8 * q)]

/-- From the comb's first bit in `t0` and its row's address, by `row` (into
`a0`), the signed entry of `w` teeth to `D`, in limbs: the window, the
digit, the masks, the row, the 18 quadwords (`scans`), both coordinates to
limbs, `y = -y` by the top tooth (through `ACC`'s slot). -/
def entry (w : Nat) (row scans : List Instr) : Prog isa :=
  .seq (.block (CombH.Cfg.window c ++ digit w ++ (List.range (w - 1)).flatMap Comb.Cfg.maskOfBit ++ row ++
    scans)) <|
  progs [toU (c.sl DX) (c.sl DX), toU (c.sl DY) (c.sl DY), subCall F (c.sl ACC) (c.sl ZERO) (c.sl DY),
    .block (ldAt .a7 wb MS ++ sel 9 (c.sl DY) (c.sl DY) (c.sl ACC))]

/-- The accumulator: `R`, and `ZZZ` at `TX`'s slot. -/
def acc : Pt := c.pt RX RY RZ

/-- `(R, ZZZ) += D` by the incomplete XYZZ mixed addition. -/
def madd : Prog isa := fprog F (maddZIP S acc (c.pt DX DY DZ) (c.sl TX))

/-- Row `s1` of the table (the table's address in `s4`), of 32 entries of
144 bytes, in `a0`: `4608 s1` as `4096 s1 + 512 s1`. -/
def rowFull : List Instr := [.shift .sll .d .t0 ctr 12, .shift .sll .d .t1 ctr 9, .add .t0 .t0 .t1, .add .a0 .s4 .t0]

/-- The top comb's row, 43, in `a0`. -/
def rowTop : List Instr :=
  [.li .t5 (nc : Nat), .shift .sll .d .t0 .t5 12, .shift .sll .d .t1 .t5 9, .add .t0 .t0 .t1, .add .a0 .s4 .t0]

/-- Comb `s1 - 1` of round `i`: `s1 -= 1`, its first bit `12 s1 + i` to `t0`,
its entry, added. -/
def step (i : Nat) : Prog isa :=
  .seq (.block (decCounter :: [.li .t1 12, .mul .t0 ctr .t1, .addi .t0 .t0 i])) <|
  .seq (entry 6 rowFull ((List.range 18).flatMap scanFull)) madd

/-- Round `i`'s top comb (3 teeth, from bit `516 + i`): loaded into the
accumulator in the first round (`ZZ = ZZZ = 1`), else added. -/
def top (i : Nat) (fst : Bool) : Prog isa :=
  .seq (.block (liAt .t0 (516 + i))) <|
  .seq (entry 3 rowTop ((List.range 18).flatMap scanTop)) <|
    if fst then
      .block (copy 9 (c.sl RX) (c.sl DX) ++ copy 9 (c.sl RY) (c.sl DY) ++ copy 9 (c.sl RZ) (c.sl UONE) ++
        copy 9 (c.sl TX) (c.sl UONE))
    else madd

/-- Round `i`: its top comb, then combs 42 down to 0. -/
def round (i : Nat) (fst : Bool) : Prog isa :=
  .seq (top i fst) <| .seq (.block [.li ctr (nc : Nat)]) (.loop (step i) more)

/-- In: one, `a` and `b` to limbs (`b` into `UB`). -/
def convIn : Prog isa :=
  .seq (.block setIn) <|
  progs [toU (c.sl UONE) (c.sl ONEP), toU (c.sl UA) (c.sl AP), toU (c.sl UB) (c.sl Ecdh.RISCV64.BP)]

/-- `c₀ = (2⁵²² - 1 - n) / 2` for P-521's order and the comb's `N = 522` bits. -/
def c0 : Nat := (2 ^ 522 - 1 - Spec.P521.curve.n) / 2

/-- The comb's body: `B = k + c₀`, the constants to limbs, round 1, the
doubling, round 0, then `R` in homogeneous coordinates. -/
def body : Prog isa :=
  .seq (.block (CombH.Cfg.prep c c0)) <| .seq convIn <| .seq (round 1 true) <|
  .seq (fprog F (dblZAIP S acc (c.sl TX))) <| .seq (round 0 false) (fprog F (ztohIP acc (c.sl TX)))

/-- The table's symbol. -/
def p521Sym : String := "VG_P521_HCOMB6S"

/-- The words of the comb's tables (`Impl/P521/HComb6STable.lean`), in
Montgomery's form. -/
@[irreducible] def p521CombWords : List (BitVec 64) :=
  tcombWords 9 (2 ^ 576) Spec.P521.curve.p Impl.P521.hcomb6s

def p521CombConsts : List (String × List (BitVec 64)) := [(p521Sym, p521CombWords)]

/-- `vg_p521_mul_g(ws = a0)`: the table's address (`lla`, first, into `t0`,
then `s4`), `s0`, `s1`, `s4` and `ra` kept around the body, with the working
space's base in `s0`, and `R` back in Montgomery's form. -/
def mulGP521 : Prog isa :=
  .seq (.block ([.lla .t0 p521Sym] ++ sdAt .s0 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++
    sdAt .ra .a0 (c.mulSave + 16) ++ sdAt .s4 .a0 (c.mulSave + 24) ++ [.addi .s0 .a0 0, .addi .s4 .t0 0])) <|
  .seq body <|
  .seq convOut (.block (ldAt .ra .s0 (c.mulSave + 16) ++ ldAt .s4 .s0 (c.mulSave + 24) ++
    ldAt .s1 .s0 (c.mulSave + 8) ++ ldAt .s0 .s0 c.mulSave))

/-- The name of `vg_p521_mul_g`. -/
def mulGP521Name : String := "vg_p521_mul_g"

end VG.Impl.Ecdsa.RISCV64.CombU
