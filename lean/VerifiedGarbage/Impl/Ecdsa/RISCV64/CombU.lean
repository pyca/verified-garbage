module

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.WindowU
public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Comb
public import VerifiedGarbage.Impl.P521.HCombTable
public import VerifiedGarbage.Impl.Weierstrass.CombForm

/-!
# `[k]G` on P-521 by Hamburg's signed comb on RISC-V, in 58-bit limbs

`vg_p521_mul_g(ws)`: `R = [k]G` for the scalar `k` at `K`'s slot, on
`vg_p521_mul`'s layout and field arithmetic
(`Impl/Ecdsa/RISCV64/WindowU.lean`: elements of nine 58-bit limbs), by
Hamburg's signed comb as `Impl/Ecdsa/RISCV64/Comb.lean`'s `CombH` computes it
for the other curves: 38 combs of 7 teeth 2 bits apart, in 2 rounds, over
`B = k + c₀` (`c₀ = (2⁵³² - 1 - n) / 2`), from the table the other targets
share (`Impl/P521/HCombTable.lean`). Row `c` of the static `VG_P521_HCOMB`
holds 64 affine points (entry `e`: `x` then `y`, nine words each, in
Montgomery's form, 144 bytes), 9216 bytes a row.

`B` goes to `KC`'s slot (ten words, `CombH.Cfg.prep`); one, `a` and `b`, in
Montgomery's form, to limbs (`convIn`). Then, for the counter `s1 = j` from
76 down to 1, a step:

1. for `j = 38`, between the rounds, `R = 2 R` (`D = R`, then `R + D` by
   Algorithm 4 for `a = -3`);
2. `s1 -= 1`, and for `q = s1`, the comb and the bit (`CombH.Cfg.pos`), the
   window of `B` (`CombH.Cfg.window`), its six low teeth and the top
   tooth's mask `σ` (all ones for a clear top tooth), kept at `MS` across
   the calls, and the masks of the entry's number's six bits;
3. each of the entry's 18 quadwords selected from row `c`'s 64 entries
   without a secret address (`scanWord`): eight groups of eight entries,
   each by `Comb.tree` over the masks of bits 0 to 2 at `a7`, which steps
   through the groups, then the pairs, the fours and the two by the masks of
   bits 3, 4 and 5 (`groups`); the entry to `D`'s first two slots;
4. `D`'s coordinates to limbs (`toU`), `Z = 1`, `-y` (the field's
   subtraction from zero, into `T`'s first slot) and `y = -y` by `σ`;
5. `R = D` for the first entry (`q = 75`), else `T = R + D` by Algorithm 5
   (the mixed addition for `a = -3`, `b` in limbs at `UB`), copied to `R`.

`R` then goes back to Montgomery's form (`convOut`), as `vg_p521_mul`'s does.

The only branches are on the counter, and every address is `s0` plus a
constant (plus `8 (p >>> 6)` for the window's words) or the table's address
plus a constant (plus `9216 c`): only the pointers may affect timing. The
table's address is in `s4`, as in `Comb.lean`'s functions.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.CombU

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64
open VG.Impl.Ecdsa.RISCV64.WindowU (c F S toU setIn UONE UA UB convOut)
open VG.Impl.Ecdsa.RISCV64.Comb (KC maskReg treeRegs pick tree)
open VG.Impl.Ecdsa.RISCV64.CombH (horner)
open VG.Impl.Ecdsa.RISCV64.WindowA.Cfg (copyPt)

/-- The combs. -/
def nc : Nat := 38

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

/-- Quadword `q` of the entry selected from the row at `a0`, to `D` at `8 q`. -/
def scanWord (q : Nat) : List Instr :=
  .addi .a7 .a0 0 :: (groups q 3 treeRegs ++ [.store .d .t0 wb (c.sl DX + 8 * q)])

/-- From the window in `t6`: the six low teeth (bits 0, 2, …, 10) in `t2`,
the top tooth's (bit 12) mask, all ones if it is clear, to `MS` and `t3`,
and the entry's number in `t2`: the low teeth, complemented in six bits by
that mask. -/
def digit : List Instr :=
  horner 0 6 ++
  [.shift .srl .d .t3 .t6 12, .logicImm .and .t3 .t3 1, .addi .t3 .t3 (-1)] ++ sdAt .t3 wb MS ++
  [.shift .srl .d .t4 .t3 58, .logic .xor .t2 .t2 .t4]

/-- Row `c` of the table (`c` in `t5`, the table's address in `s4`), of 64
entries of 144 bytes, in `a0`: `9216 c` as `8192 c + 1024 c`. -/
def row : List Instr :=
  [.shift .sll .d .t0 .t5 13, .shift .sll .d .t1 .t5 10, .add .t0 .t0 .t1, .add .a0 .s4 .t0]

/-- The entry of the step, in Montgomery's form, to `D`'s first two slots:
its comb and bit, the window, the digit, the masks, the row and the 18
quadwords. -/
def select : List Instr :=
  CombH.Cfg.pos nc ++ CombH.Cfg.window c ++ digit ++ (List.range 6).flatMap Comb.Cfg.maskOfBit ++ row ++
    (List.range 18).flatMap scanWord

/-- `D`: the entry in limbs with `Z = 1`, and `y = -y` by the mask at `MS`. -/
def entry : Prog isa :=
  progs [toU (c.sl DX) (c.sl DX), toU (c.sl DY) (c.sl DY), .block (copy 9 (c.sl DZ) (c.sl UONE)),
    subCall F (c.sl TX) (c.sl ZERO) (c.sl DY),
    .block (ldAt .a7 wb MS ++ sel 9 (c.sl DY) (c.sl DY) (c.sl TX))]

/-- `T = R + D` by the form for `a = -3` (`D` affine if `aff`: Algorithm 5,
else 4; `b` in limbs at `UB`), copied to `R`. -/
def addR (aff : Bool) : Prog isa :=
  .seq (fprog F (CombForm.m3.ops aff S (c.pt RX RY RZ) (c.pt DX DY DZ) (c.pt TX TY TZ)))
    (.block (copyPt c (c.pt RX RY RZ) (c.pt TX TY TZ)))

/-- `R = 2 R`: `D = R`, then `R = R + D`. -/
def dbl : Prog isa :=
  .seq (.block (copyPt c (c.pt DX DY DZ) (c.pt RX RY RZ))) (addR false)

/-- One step, from `s1 = j`: `R = 2 R` for `j = 38`, `s1 -= 1`, the signed
entry `D`, then `R = D` for the first, else `R = R + D`. -/
def step : Prog isa :=
  .seq (.block (liAt .t0 nc)) <|
  .seq (.ite (.eq ctr .t0) dbl (.block [])) <|
  .seq (.block (decCounter :: select)) <|
  .seq entry <|
  .seq (.block (liAt .t0 (2 * nc - 1)))
    (.ite (.eq ctr .t0) (.block (copyPt c (c.pt RX RY RZ) (c.pt DX DY DZ))) (addR true))

/-- In: one, `a` and `b` to limbs (`b` into `UB`, for Algorithms 4 and 5). -/
def convIn : Prog isa :=
  .seq (.block setIn) <|
  progs [toU (c.sl UONE) (c.sl ONEP), toU (c.sl UA) (c.sl AP), toU (c.sl UB) (c.sl Ecdh.RISCV64.BP)]

/-- `c₀` for P-521's order and 38 combs. -/
def c0 : Nat := CombH.hC0 Spec.P521.curve.n nc

/-- The comb's body: `B = k + c₀`, the constants to limbs, then the 76
steps. -/
def body : Prog isa :=
  .seq (.block (CombH.Cfg.prep c c0)) <|
  .seq convIn <|
  .seq (.block [.li ctr (2 * nc)])
    (.loop step more)

/-- The table's symbol. -/
def p521Sym : String := "VG_P521_HCOMB"

/-- The words of P-521's tables for Hamburg's comb (`Impl/P521/HCombTable.lean`,
38 combs), in Montgomery's form. -/
@[irreducible] def p521CombWords : List (BitVec 64) :=
  tcombWords 9 (2 ^ 576) Spec.P521.curve.p Impl.P521.hcomb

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
