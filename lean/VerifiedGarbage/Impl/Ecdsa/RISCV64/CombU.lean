module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.WindowU
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb
public import VerifiedGarbage.Impl.P521.HComb4Table
public import VerifiedGarbage.Impl.Weierstrass.CombForm

/-!
# `[k]G` on P-521 by Hamburg's signed comb on RISC-V, in 58-bit limbs

`vg_p521_mul_g(ws)`: `R = [k]G` for the scalar `k` at `K`'s slot, on
`vg_p521_mul`'s layout and field arithmetic
(`Impl/Ecdsa/RISCV64/WindowU.lean`: elements of nine 58-bit limbs), by
Hamburg's signed comb: 19 combs of 7 teeth 4 bits apart, in 4 rounds, over
`B = k + c₀` (`c₀ = (2⁵³² - 1 - n) / 2`), from the table the other targets
share (`Impl/P521/HComb4Table.lean`): rows `0 … 18` the combs', then rows
`19 … 21` comb 18's times 2, 4 and 8. Row `r` of the static `VG_P521_HCOMB`
holds 64 affine points (entry `e`: `x` then `y`, nine words each, in
Montgomery's form, 144 bytes), 9216 bytes a row.

`B` goes to `KC`'s slot (ten words, `CombH.Cfg.prep`); one, `a` and `b`, in
Montgomery's form, to limbs (`convIn`). Then, for the counter `s1 = j` from
76 down to 1, a step:

1. `s1 -= 1`, and for `q = s1`, the round `i` and the comb `c`, a round's
   combs in ascending order (`posS`), the window of `B` from bit `28 c + i`
   (`CombH.Cfg.window`), its six low teeth and the top tooth's mask `σ`
   (all ones for a clear top tooth), kept at `MS` across the calls, and the
   masks of the entry's number's six bits;
2. the row: `c`, but `18 + i` for the top comb (`rowSel`); each of the
   entry's 18 quadwords selected from its 64 entries without a secret
   address (`scans`): eight groups of eight entries, each by `Comb.tree`
   over the masks of bits 0 to 2 at `a7`, which steps through the groups,
   then the pairs, the fours and the two by the masks of bits 3, 4 and 5
   (`groups`); the entry to `D`'s first two slots;
3. `D`'s coordinates to limbs (`toU`), `Z = 1`, `-y` (the field's
   subtraction from zero, into `ACC`'s slot) and `y = -y` by `σ`;
4. (`tailS`) the top combs' entries, already scaled by `2^i`, into `T`
   without doublings; the others' into the Jacobian accumulator `J` (slots
   53 to 55, past `UC`), doubled before each round but the first, by the
   incomplete additions for `a = -3`.

At the end `R = J + T` by Algorithm 4 (`CombH.Cfg.endA`, `b` in limbs at
`UB`), back in Montgomery's form (`convOut`), as `vg_p521_mul`'s does.
The only branches are on the counter, and every address is `s5` plus a
constant (plus `8 (p >>> 6)` for the window's words) or the table's address
plus a constant (plus `9216 r`): only the pointers may affect timing. The
table's address is in `s4`, as in `Comb.lean`'s functions.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.CombU

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64
open VG.Impl.Ecdsa.RISCV64.WindowU (c F S toU setIn UONE UA UB convOut)
open VG.Impl.Ecdsa.RISCV64.Comb (KC maskReg treeRegs pick tree)

/-- The combs. -/
def nc : Nat := 19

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

/-- One quadword of the entry selected from the row at `a7`, to `a0`; then the
next one's addresses (`a7` back by the row less 8 bytes, `8 (1 - 8 eb)`), and
in `t1` the end of `D`'s first two slots. -/
def scanStep : List Instr :=
  groups 0 3 treeRegs ++
    [.store .d .t0 .a0 0, .addi .a0 .a0 8, .li .t2 (1 - 8 * (eb : Int)), .shift .sll .d .t2 .t2 3, .add .a7 .a7 .t2,
     .addi .t1 wb ((c.sl DX + 144 : Nat) : Int)]

/-- The 18 quadwords of the entry selected from the row at `a0`, to `D`: a
loop, whose end is told from the address in `a0`, as the selection leaves no
register for a counter. -/
def scans : Prog isa :=
  .seq (.block [.addi .a7 .a0 0, .addi .a0 wb ((c.sl DX : Nat) : Int)]) (.loop (.block scanStep) (.ne .a0 .t1))

/-- `t6`'s bits `d, d + 4, …, d + 4 (k - 1)`, by Horner's rule from the
top, into `t2` (through `t1`). -/
def horner4 : Nat → Nat → List Instr
  | _, 0 => [.li .t2 0]
  | d, k + 1 => horner4 (d + 4) k ++
      [.shift .srl .d .t1 .t6 d, .logicImm .and .t1 .t1 1, .add .t2 .t2 .t2, .add .t2 .t2 .t1]

/-- From the window in `t6`: the six low teeth (bits 0, 4, …, 20) in `t2`,
the top tooth's (bit 24) mask, all ones if it is clear, to `MS` and `t3`,
and the entry's number in `t2`: the low teeth, complemented in six bits by
that mask. -/
def digit : List Instr :=
  horner4 0 6 ++
  [.shift .srl .d .t3 .t6 24, .logicImm .and .t3 .t3 1, .addi .t3 .t3 (-1)] ++ sdAt .t3 wb MS ++
  [.shift .srl .d .t4 .t3 58, .logic .xor .t2 .t2 .t4]

/-- For `q = s1`: the round `i = [q ≥ nc] + [q ≥ 2 nc] + [q ≥ 3 nc]` to
`t1`, the comb `c = nc - 1 - (q - nc i)` to `t5` and `p = 28 c + i` to `t0`
(through `t2`). -/
def posS : List Instr :=
  [.li .t1 0] ++
  liAt .t0 nc ++ [.sltu .t2 ctr .t0, .logicImm .xor .t2 .t2 1, .add .t1 .t1 .t2] ++
  liAt .t0 (2 * nc) ++ [.sltu .t2 ctr .t0, .logicImm .xor .t2 .t2 1, .add .t1 .t1 .t2] ++
  liAt .t0 (3 * nc) ++ [.sltu .t2 ctr .t0, .logicImm .xor .t2 .t2 1, .add .t1 .t1 .t2] ++
  liAt .t0 nc ++ [.mul .t2 .t1 .t0, .sub .t5 ctr .t2] ++
  liAt .t2 (nc - 1) ++ [.sub .t5 .t2 .t5] ++ liAt .t2 28 ++ [.mul .t0 .t5 .t2, .add .t0 .t0 .t1]

/-- The row in `t5`: the comb `c`, but `nc - 1 + i` for the top comb, whose
round `i`'s entries are scaled by `2^i` (`posS` again, for `t1`). -/
def rowSel : List Instr :=
  posS ++ liAt .t2 (nc - 1) ++
  [.logic .xor .t2 .t5 .t2, .li .t3 1, .sltu .t2 .t2 .t3, .mul .t2 .t2 .t1, .add .t5 .t5 .t2]

/-- Row `r` of the table (`r` in `t5`, the table's address in `s4`), of 64
entries of 144 bytes, in `a0`: `9216 r` as `8192 r + 1024 r`. -/
def row : List Instr :=
  [.shift .sll .d .t0 .t5 13, .shift .sll .d .t1 .t5 10, .add .t0 .t0 .t1, .add .a0 .s4 .t0]

/-- The entry of the step, in Montgomery's form, to `D`'s first two slots:
its comb and bit (a round's combs in ascending order), the window, the
digit, the masks, the row and the 18 quadwords. -/
def selectA : Prog isa :=
  .seq (.block (posS ++ CombH.Cfg.window c ++ digit ++ (List.range 6).flatMap Comb.Cfg.maskOfBit ++ rowSel ++ row))
    scans

/-- `D`: the entry in limbs with `Z = 1`, and `y = -y` by the mask at `MS`. -/
def entry : Prog isa :=
  progs [toU (c.sl DX) (c.sl DX), toU (c.sl DY) (c.sl DY), .block (copy 9 (c.sl DZ) (c.sl UONE)),
    subCall F (c.sl ACC) (c.sl ZERO) (c.sl DY),
    .block (ldAt .a7 wb MS ++ sel 9 (c.sl DY) (c.sl DY) (c.sl ACC))]

/-- The accumulator of the combs below the top, past `UC`'s slot. -/
def accJ : Pt := c.pt 53 54 55

/-- After the signed entry `D`, by the comb (`posS`) and the counter `q`:
round 3's top comb sets `T = D`, the others' add `D` to `T`; round 3's first
comb sets `J = D`; every other comb adds `D` to `J`, a round's first after
`J = 2 J`. -/
def tailS : Prog isa :=
  .seq (.block (posS ++ liAt .t0 (nc - 1))) <|
  .ite (.eq .t5 .t0)
    (.seq (.block (liAt .t0 (3 * nc))) <|
      .ite (.eq ctr .t0) (.block (CombH.Cfg.cpPt c (c.pt TX TY TZ) (c.pt DX DY DZ)))
        (fprog F (maddJ S (c.pt TX TY TZ) (c.pt DX DY DZ) (c.pt TX TY TZ)))) <|
  .seq (.block (liAt .t0 (4 * nc - 1))) <|
  .ite (.eq ctr .t0) (.block (CombH.Cfg.cpPt c accJ (c.pt DX DY DZ))) <|
  .seq (.block [.li .t0 0]) <|
  .seq (.ite (.eq .t5 .t0) (fprog F (dblJMul S accJ accJ)) (.block [])) <|
  fprog F (maddJ S accJ (c.pt DX DY DZ) accJ)

/-- One step, from `s1 = j`: `s1 -= 1`, the signed entry `D`, then
`tailS`. -/
def stepA : Prog isa :=
  .seq (.block [decCounter]) (.seq selectA (.seq entry tailS))

/-- In: one, `a` and `b` to limbs (`b` into `UB`, for Algorithms 4 and 5). -/
def convIn : Prog isa :=
  .seq (.block setIn) <|
  progs [toU (c.sl UONE) (c.sl ONEP), toU (c.sl UA) (c.sl AP), toU (c.sl UB) (c.sl Ecdh.RISCV64.BP)]

/-- `c₀` for P-521's order and `N = 532` bits (`hC0`'s `14 · 38`). -/
def c0 : Nat := CombH.hC0 Spec.P521.curve.n 38

/-- The comb's body: `B = k + c₀`, the constants to limbs, the 76 steps
(`4 nc`), then `R = J + T`. -/
def bodyA : Prog isa :=
  .seq (.seq (.block (CombH.Cfg.prep c c0)) <|
    .seq convIn <|
    .seq (.block [.li ctr (4 * nc)])
      (.loop stepA more)) (CombH.Cfg.endA c F S accJ)

/-- The table's symbol. -/
def p521Sym : String := "VG_P521_HCOMB"

/-- The words of P-521's tables for Hamburg's comb in 4 rounds
(`Impl/P521/HComb4Table.lean`: 19 combs, then the top comb's scaled rows), in
Montgomery's form. -/
@[irreducible] def p521CombWords : List (BitVec 64) :=
  tcombWords 9 (2 ^ 576) Spec.P521.curve.p (Impl.P521.hcomb4 ++ Impl.P521.hcomb4S)

def p521CombConsts : List (String × List (BitVec 64)) := [(p521Sym, p521CombWords)]

/-- `vg_p521_mul_g(ws = a0)`: the table's address (`lla`, first, into `t0`,
then `s4`), `s5`, `s1`, `s4` and `ra` kept around the body, with the working
space's base in `s5`, and `R` back in Montgomery's form. -/
def mulGP521 : Prog isa :=
  .seq (.block ([.lla .t0 p521Sym] ++ sdAt .s5 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++
    sdAt .ra .a0 (c.mulSave + 16) ++ sdAt .s4 .a0 (c.mulSave + 24) ++ [.addi .s5 .a0 0, .addi .s4 .t0 0])) <|
  .seq bodyA <|
  .seq convOut (.block (ldAt .ra .s5 (c.mulSave + 16) ++ ldAt .s4 .s5 (c.mulSave + 24) ++
    ldAt .s1 .s5 (c.mulSave + 8) ++ ldAt .s5 .s5 c.mulSave))

/-- The name of `vg_p521_mul_g`. -/
def mulGP521Name : String := "vg_p521_mul_g"

end VG.Impl.Ecdsa.RISCV64.CombU
