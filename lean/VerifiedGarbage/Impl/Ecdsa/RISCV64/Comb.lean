module

public import VerifiedGarbage.Impl.Ecdsa.P256.RISCV64
public import VerifiedGarbage.Impl.Ecdh.RISCV64
public import VerifiedGarbage.Impl.P256.HCombTable
public import VerifiedGarbage.Impl.Ecdsa.P384.RISCV64
public import VerifiedGarbage.Impl.P384.HCombTable
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Impl.Weierstrass.CombForm

/-!
# `[k]G` by signed combs on RISC-V

`vg_<curve>_mul_g(ws)`: `R = [k]G` for the scalar `k` at `K`'s slot, on the
layout of `Impl/Ecdsa/RISCV64.lean`, by Hamburg's signed comb (`CombH`,
below) for P-224, P-256, P-384, secp256k1 and brainpoolP224r1/P256r1.

This first part is what its entries' selection shares with P-521's comb
(`Impl/Ecdsa/RISCV64/CombU.lean`) and the joint tables: each quadword of an
entry selected from a table's 64 entries (`scanWord`) without a secret
address, by a tree of selections `a XOR ((a XOR b) AND m)` (`pick`) by the
masks of the entry's number's bits (`maskOfBit`, `maskReg`), every load an
aligned `ld` (the table's address is a multiple of 64, `Abi.withConsts`) at
an offset below 2048; the negation of `y` by the digit's sign's mask
(`negate`); and the seven-bit window of the copy of `k` (`window`), which
P-521's comb takes.

The function takes the table's address first (`lla`), and keeps it in `s4`,
which its callers do not use (the taint analysis takes a register restored
from memory for a secret); it keeps `s0`, `s1`, `s4` and `ra` past the
numbered slots (`mulSave`, slot 45, as `vg_<curve>_mul` does), and the copy
of `k` in slot 46.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.Comb

open VG.RISCV64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64

/-- The slot of the copy of `k`, which a zero word follows. -/
def KC := 46

/-- The register of the mask of bit `c` of the entry's number (`c < 6`). -/
def maskReg : Nat → Reg
  | 0 => .a1 | 1 => .a2 | 2 => .a3 | 3 => .a4 | 4 => .a5 | _ => .a6

/-- The registers of the selections. -/
def treeRegs : List Reg := [.t0, .t1, .t2, .t3, .t4, .t5, .t6]

/-- `a := a XOR ((a XOR b) AND m)`: `b` where `m` is all ones, `a` where it
is zero. Clobbers `b`. -/
def pick (a b m : Reg) : List Instr := [.logic .xor b b a, .logic .and b b m, .logic .xor a a b]

/-- The selection among the `2 ^ L` quadwords at `base + o + stride e`
(`e < 2 ^ L`) by the masks of bits `0 … L - 1`, into the first of the
registers `rs` (`L + 1` of them, all clobbered): the two halves'
selections, then the second where bit `L - 1`'s mask is set. -/
def tree (base : Reg) (stride : Nat) : Nat → Nat → List Reg → List Instr
  | 0, o, a :: _ => [.load .d a base o]
  | L + 1, o, a :: b :: rs =>
    tree base stride L o (a :: b :: rs) ++ tree base stride L (o + stride * 2 ^ L) (b :: rs) ++
      pick a b (maskReg L)
  | _, _, _ => []

/-- `tree` with its loads by `ldAt`, for offsets up to 4094: the same code
where they are below 2048. -/
def treeAt (base : Reg) (stride : Nat) : Nat → Nat → List Reg → List Instr
  | 0, o, a :: _ => ldAt a base o
  | L + 1, o, a :: b :: rs =>
    treeAt base stride L o (a :: b :: rs) ++ treeAt base stride L (o + stride * 2 ^ L) (b :: rs) ++
      pick a b (maskReg L)
  | _, _, _ => []

namespace Cfg

variable (c : Cfg)

/-- The bytes of an entry. -/
def eb : Nat := 16 * c.n

/-- Quadword `q` of the entry selected, into `t0`, then to `D` at `8 q`.
For four words, the 32 entries at `a0` and the 32 at `a7`, then by the mask
of bit 5. For more (whose 32 entries pass offset 2047), four groups of 16:
at `a0`, then at `a7` set to `a0` plus 16, 32 and 48 entries, by the masks
of bits 0 to 3, then the pairs by bit 4's and the two by bit 5's. -/
def scanWord (q : Nat) : List Instr :=
  if c.n = 4 then
    tree .a0 (eb c) 5 (8 * q) treeRegs ++ tree .a7 (eb c) 5 (8 * q) treeRegs.tail ++ pick .t0 .t1 (maskReg 5) ++
      [.store .d .t0 wb (c.sl DX + 8 * q)]
  else
    tree .a0 (eb c) 4 (8 * q) treeRegs ++
      addAt .a7 .a0 (16 * eb c) ++ tree .a7 (eb c) 4 (8 * q) treeRegs.tail ++ pick .t0 .t1 (maskReg 4) ++
      addAt .a7 .a0 (32 * eb c) ++ tree .a7 (eb c) 4 (8 * q) treeRegs.tail ++
      addAt .a7 .a0 (48 * eb c) ++ tree .a7 (eb c) 4 (8 * q) treeRegs.tail.tail ++
      pick .t1 .t2 (maskReg 4) ++ pick .t0 .t1 (maskReg 5) ++ sdAt .t0 wb (c.sl DX + 8 * q)

/-- The window `k_j` into `t2`, for `j` in `s1`: the funnel shift of the
words `7j >>> 6` and the next of the copy of `k`, by `7j mod 64`. -/
def window : List Instr :=
  [.shift .sll .d .t0 ctr 3, .sub .t0 .t0 ctr,
   .shift .srl .d .t1 .t0 6, .shift .sll .d .t1 .t1 3, .add .t1 .t1 wb] ++
  ldAt .t2 .t1 (c.sl KC) ++ ldAt .t3 .t1 (c.sl KC + 8) ++
  [.shiftReg .srl .d .t2 .t2 .t0, .logicImm .xor .t4 .t0 63,
   .shift .sll .d .t3 .t3 1, .shiftReg .sll .d .t3 .t3 .t4,
   .logic .or .t2 .t2 .t3, .logicImm .and .t2 .t2 127]

/-- The mask of bit `b` of `t2` into `maskReg b`. -/
def maskOfBit (b : Nat) : List Instr :=
  [.shift .sll .d (maskReg b) .t2 (63 - b), .shift .sra .d (maskReg b) (maskReg b) 63]

/-- `y = -y` if the digit is negative, by its sign's mask. -/
def negate : Prog isa :=
  .seq (subCall c.FP (c.sl ACC) (c.sl ZERO) (c.sl DY))
    (.block ([.load .d .a7 wb (c.sl PT)] ++ sel c.n (c.sl DY) (c.sl DY) (c.sl ACC)))

end Cfg

end VG.Impl.Ecdsa.RISCV64.Comb

/-!
## `[k]G` by Hamburg's signed comb on RISC-V (`CombH`)

`vg_<curve>_mul_g(ws)`: `R = [k]G` for the scalar `k` at `K`'s slot, on the
layout of `Impl/Ecdsa/RISCV64.lean`, by Hamburg's signed comb
(`Proof/Weierstrass/Hamburg.lean`) of `nc` combs of 7 teeth 2 bits apart, in
2 rounds, over `B = k + c₀` (`c₀ = (2^N - 1 - n) / 2`, `N = 14 nc`), with
the selection of an entry above. In round `i`, comb `c`'s teeth are the bits
`14 c + i + 2 j` of `B` (`j < 7`): the top tooth is the digit's sign, and the
other six (complemented for a clear top tooth) number the entry of comb
`c`'s row of the static `VG_<CURVE>_HCOMB` (`Impl/<Curve>/HCombTable.lean`:
row `c` of 64 entries, `x` then `y`, `n` words each, in Montgomery's form,
`16 n` bytes), the affine point of the top tooth set.

`B` goes to `KC`'s slot (`n + 1` words: `k` plus `c₀`, whose words are set
at `DX` first, by a chain of additions with their carries). Then, for the
counter `s1 = j` from `2 nc` down to 1, a step:

1. for `j = nc`, between the rounds, `R = 2 R` (`D = R`, then `R + D`);
2. `s1 -= 1`, and for `q = s1`, the round `i = [q ≥ nc]` and the comb
   `c = q - nc i` (`t5`), the window of `B` from bit `p = 14 c + i`
   (`window`: the funnel shift of the two words holding it, as
   `Comb.Cfg.window`'s), its six low teeth by Horner's rule (`horner`), the top
   tooth's mask `σ` (all ones for a clear top tooth) to `PT`'s slot, and the
   entry's number, the low teeth or their complement in six bits;
3. the entry of row `c` to `D`, without a secret address (`maskOfBit`
   and `scanWord`), `Z = 1`, and `y = -y` by `σ`
   (`Comb.Cfg.negate`);
4. `R = D` for the first entry (`q = 2 nc - 1`), else `R = R + D`.

The additions are those of the curve's `CombForm`: an entry, whose `Z` is
one, by the mixed addition for `a = -3` (Algorithm 5, with `b` at slot 40)
or `a = 0` (Algorithm 8, with `3b` at `B3P`), else, and for the doubling, by
the complete addition (Algorithm 4 for `a = -3`, else Algorithm 1 with `a`
at `AP`). The code of an entry, of an addition and of the doubling is in the
program once.

The only branches are on the counter, and every address is `s0` plus a
constant (plus `8 (p >>> 6)` for the window's words) or the table's address
plus a constant (plus `16 n 64 c`): only the pointers may affect timing.
-/

namespace VG.Impl.Ecdsa.RISCV64.CombH

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdsa.RISCV64
open VG.Impl.Ecdsa.RISCV64.Comb (KC)

/-- `t6`'s bits `d, d + 2, …, d + 2 (k - 1)`, by Horner's rule from the
top, into `t2` (through `t1`). -/
def horner : Nat → Nat → List Instr
  | _, 0 => [.li .t2 0]
  | d, k + 1 => horner (d + 2) k ++
      [.shift .srl .d .t1 .t6 d, .logicImm .and .t1 .t1 1, .add .t2 .t2 .t2, .add .t2 .t2 .t1]

namespace Cfg

variable (c : Cfg)

/-- The slots of the form `f`'s additions: `b` at slot 40 for `a = -3`,
else `a` at `AP` and `3b` at `B3P`. -/
def slotsOf : CombForm → RcbSlots
  | .m3 => c.rcb3Slots
  | _ => c.rcbSlots

/-- `B = k + c₀` to `KC`'s slot: the `n + 1` words of `c₀` at `DX`, then
word `j` of the sum, `k`'s (zero past its `n` words) plus `c₀`'s plus the
carry `t3`, its carry out to `t3` (through `t0`–`t2` and `t4`). -/
def addWord (j : Nat) : List Instr :=
  (if j < c.n then ldAt .t0 wb (c.sl K + 8 * j) else [.li .t0 0]) ++ ldAt .t1 wb (c.sl DX + 8 * j) ++
    [.add .t0 .t0 .t1, .sltu .t2 .t0 .t1, .add .t0 .t0 .t3, .sltu .t4 .t0 .t3, .logic .or .t3 .t2 .t4] ++
    sdAt .t0 wb (c.sl KC + 8 * j)

/-- Words `0 … j - 1` of the sum, from the carry `0`. -/
def addWords : Nat → List Instr
  | 0 => [.li .t3 0]
  | j + 1 => addWords j ++ addWord c j

/-- `B = k + c₀`, `n + 1` words, to `KC`'s slot. -/
def prep (c0 : Nat) : List Instr :=
  Ecdh.RISCV64.setConst (c.n + 1) (c.sl DX) c0 ++ addWords c (c.n + 1)

/-- For the counter `q = s1` (after the decrement): the comb `c` to `t5`,
and `p = 14 c + i` to `t0`, for the round `i = [q ≥ nc]` and
`c = q - nc i`. -/
def pos (nc : Nat) : List Instr :=
  liAt .t0 nc ++
  [.sltu .t1 ctr .t0, .logicImm .xor .t1 .t1 1, .mul .t2 .t1 .t0, .sub .t5 ctr .t2,
   .shift .sll .d .t0 .t5 4, .shift .sll .d .t2 .t5 1, .sub .t0 .t0 .t2, .add .t0 .t0 .t1]

/-- The bits `p … p + 63` of `B` into `t6`, for `p` in `t0` (`p + 13` bits
within `B`'s words): the funnel shift of the words `p >>> 6` and the next,
by `p mod 64`. -/
def window : List Instr :=
  [.shift .srl .d .t1 .t0 6, .shift .sll .d .t1 .t1 3, .add .t1 .t1 wb] ++
  ldAt .t2 .t1 (c.sl KC) ++ ldAt .t3 .t1 (c.sl KC + 8) ++
  [.shiftReg .srl .d .t2 .t2 .t0, .logicImm .xor .t4 .t0 63,
   .shift .sll .d .t3 .t3 1, .shiftReg .sll .d .t3 .t3 .t4, .logic .or .t6 .t2 .t3]

/-- From the window in `t6`: the six low teeth (bits 0, 2, …, 10) in `t2`,
the top tooth's (bit 12) mask, all ones if it is clear, to `PT`'s slot and
`t3`, and the entry's number in `t2`: the low teeth, complemented in six
bits by that mask. -/
def digit : List Instr :=
  horner 0 6 ++
  [.shift .srl .d .t3 .t6 12, .logicImm .and .t3 .t3 1, .addi .t3 .t3 (-1)] ++ sdAt .t3 wb (c.sl PT) ++
  [.shift .srl .d .t4 .t3 58, .logic .xor .t2 .t2 .t4]

/-- Row `c` of the table (`c` in `t5`, the table's address in `s4`), of 64
entries of `16 n` bytes: for four words, `a0` and `a7 = a0 + 2048`; for
six, `a0` (`6144 c` as `4096 c + 2048 c`). -/
def row : List Instr :=
  if c.n = 4 then [.shift .sll .d .t0 .t5 12, .add .a0 .s4 .t0, .addi .a7 .a0 2047, .addi .a7 .a7 1]
  else [.shift .sll .d .t0 .t5 12, .shift .sll .d .t1 .t5 11, .add .t0 .t0 .t1, .add .a0 .s4 .t0]

/-- The entry of the step: its comb and bit, the window, the digit, the
masks, the row, the `2 n` quadwords, then `Z = 1`. -/
def select (nc : Nat) : List Instr :=
  pos nc ++ window c ++ digit c ++ (List.range 6).flatMap Comb.Cfg.maskOfBit ++ row c ++
    (List.range (2 * c.n)).flatMap (Comb.Cfg.scanWord c) ++ copy c.n (c.sl DZ) (c.sl ONEP)

/-- `T = R + D` by the form `f` (`D` affine if `aff`), copied to `R`. -/
def addR (f : CombForm) (aff : Bool) : Prog isa :=
  .seq (fprog c.FP (f.ops aff (slotsOf c f) (c.pt RX RY RZ) (c.pt DX DY DZ) (c.pt TX TY TZ)))
    (.block (copy c.n (c.sl RX) (c.sl TX) ++ copy c.n (c.sl RY) (c.sl TY) ++ copy c.n (c.sl RZ) (c.sl TZ)))

/-- `R = 2 R`: `D = R`, then `R = R + D`. -/
def dbl (f : CombForm) : Prog isa :=
  .seq (.block (copy c.n (c.sl DX) (c.sl RX) ++ copy c.n (c.sl DY) (c.sl RY) ++ copy c.n (c.sl DZ) (c.sl RZ)))
    (addR c f false)

/-- One step, from `s1 = j`: `R = 2 R` for `j = nc`, `s1 -= 1`, the signed
entry `D`, then `R = D` for the first, else `R = R + D`. -/
def step (f : CombForm) (nc : Nat) : Prog isa :=
  .seq (.block (liAt .t0 nc)) <|
  .seq (.ite (.eq ctr .t0) (dbl c f) (.block [])) <|
  .seq (.block (decCounter :: select c nc)) <|
  .seq (Comb.Cfg.negate c) <|
  .seq (.block (liAt .t0 (2 * nc - 1)))
    (.ite (.eq ctr .t0)
      (.block (copy c.n (c.sl RX) (c.sl DX) ++ copy c.n (c.sl RY) (c.sl DY) ++ copy c.n (c.sl RZ) (c.sl DZ)))
      (addR c f true))

/-- The comb's body: `B`, then the `2 nc` steps. -/
def body (f : CombForm) (nc c0 : Nat) : Prog isa :=
  .seq (.block (prep c c0 ++ [.li ctr (2 * nc)])) (.loop (step c f nc) more)

/-- `vg_<curve>_mul_g(ws = a0)`: the table's address (`lla`, first, into
`t0`, then `s4`), `s0`, `s1`, `s4` and `ra` kept around the body, with the
working space's base in `s0`. -/
def combFn (sym : String) (f : CombForm) (nc c0 : Nat) : Prog isa :=
  .seq (.block ([.lla .t0 sym] ++ sdAt .s0 .a0 c.mulSave ++ sdAt .s1 .a0 (c.mulSave + 8) ++
    sdAt .ra .a0 (c.mulSave + 16) ++ sdAt .s4 .a0 (c.mulSave + 24) ++ [.addi .s0 .a0 0, .addi .s4 .t0 0])) <|
  .seq (body c f nc c0) (.block (ldAt .ra .s0 (c.mulSave + 16) ++ ldAt .s4 .s0 (c.mulSave + 24) ++
    ldAt .s1 .s0 (c.mulSave + 8) ++ ldAt .s0 .s0 c.mulSave))

end Cfg

/-- `c₀ = (2^N - 1 - n) / 2` for the order `n` and the comb's `N = 14 nc`
bits. -/
def hC0 (n nc : Nat) : Nat := (2 ^ (14 * nc) - 1 - n) / 2

end VG.Impl.Ecdsa.RISCV64.CombH

namespace VG.Impl.Ecdsa.RISCV64.Comb

open VG.RISCV64 VG.Impl.Weierstrass VG.Impl.Ecdsa.RISCV64

/-! ## P-256 -/

/-- The table's symbol. -/
def p256Sym : String := "VG_P256_HCOMB"

/-- The words of P-256's tables for Hamburg's comb (`Impl/P256/HCombTable.lean`,
19 combs), in Montgomery's form. -/
@[irreducible] def p256CombWords : List (BitVec 64) :=
  tcombWords 4 (2 ^ 256) Spec.P256.curve.p Impl.P256.hcomb

def p256CombConsts : List (String × List (BitVec 64)) := [(p256Sym, p256CombWords)]

/-- `vg_p256_mul_g`: Hamburg's comb of 19 combs, with the mixed addition
for `a = -3`. -/
def mulGP256 : Prog isa :=
  CombH.Cfg.combFn p256 p256Sym (CombForm.ofA Spec.P256.curve.p Spec.P256.curve.a) 19
    (CombH.hC0 Spec.P256.curve.n 19)

/-- The name of `vg_p256_mul_g`. -/
def mulGP256Name : String := "vg_p256_mul_g"

/-! ## P-384 -/

/-- The table's symbol. -/
def p384Sym : String := "VG_P384_HCOMB"

/-- The words of P-384's tables for Hamburg's comb (`Impl/P384/HCombTable.lean`,
28 combs), in Montgomery's form. -/
@[irreducible] def p384CombWords : List (BitVec 64) :=
  tcombWords 6 (2 ^ 384) Spec.P384.curve.p Impl.P384.hcomb

def p384CombConsts : List (String × List (BitVec 64)) := [(p384Sym, p384CombWords)]

/-- `vg_p384_mul_g`: Hamburg's comb of 28 combs, with the mixed addition
for `a = -3`. -/
def mulGP384 : Prog isa :=
  CombH.Cfg.combFn p384 p384Sym (CombForm.ofA Spec.P384.curve.p Spec.P384.curve.a) 28
    (CombH.hC0 Spec.P384.curve.n 28)

/-- The name of `vg_p384_mul_g`. -/
def mulGP384Name : String := "vg_p384_mul_g"

end VG.Impl.Ecdsa.RISCV64.Comb
