module

public import VerifiedGarbage.TCB.PPC64LE.Isa

/-!
# ML-KEM: the coefficient-wise primitives on PPC64LE

The coefficients are `u32`s in memory, loaded with `lwz` (zero-extended) and
stored with `stw` (the low word); the arithmetic is on all 64 bits, where a
coefficient and the sum or product of two never wraps around.

A value `u` in `(-q, q)` (as a 64-bit two's complement number) is reduced
into `[0, q)` without a branch by `fixup`: `c = u >> 63` (1 if `u` is
negative), then `u + c·q`, with `q` kept in a register. A sum `a + b` of
reduced values is reduced as `fixup (a + b - q)`, a difference as
`fixup (a - b)`.

* `vg_mlkem_add(f = r3, g = r4)`, `vg_mlkem_sub(f = r3, g = r4)`: on
  vectors of four coefficients, as `lxvd2x` loads them (`r5` the offset of
  the row, `r10` counting the 64 rows), with `q` in every word of `v0`
  (`qWords`). A sum `a + b` is reduced as `min(a + b, a + b - q)`
  (`vminuw`): when `a + b < q`, the difference wraps around to a larger
  word. A difference is reduced in the same way from `a + q - b`, which is
  in `(0, 2q)`. The loops' bodies (`vaddBody`, `vsubBody`) only need `q` in
  `v0`, so that ML-DSA's functions, with its `q`, are the same loops.
* `addBody`, `subBody`: the same on one coefficient in general registers
  (`fixup`), for ML-DSA's `vg_mldsa_add` and `vg_mldsa_sub`, with `q` in
  `r8`, `r3` and `r4` advancing and `r5` counting.

Every address is a pointer plus a constant, and every branch depends on a
counter: only the pointers can affect timing.
-/

@[expose] public section

namespace VG.Impl.MlKem.PPC64LE

open VG.PPC64LE

/-- `r := r + q` if `r` is negative, with `q` in `rq` and `t` a temporary. -/
def fixup (r t rq : Reg) : List Instr := [.lsr .d t r 63, .mul t t rq, .add r r t]

/-! ## Addition and subtraction -/

/-- The end of an iteration over coefficients: store, `f` and `g` advance,
`r5` counts down. -/
def accTail : List Instr :=
  [.store .w .r6 .r3 0, .addi .r3 .r3 4, .addi .r4 .r4 4, .subi .r5 .r5 1]

def addBody : List Instr :=
  [.load .w .r6 .r3 0, .load .w .r7 .r4 0, .add .r6 .r6 .r7, .sub .r6 .r6 .r8] ++
    fixup .r6 .r7 .r8 ++ accTail

def subBody : List Instr :=
  [.load .w .r6 .r3 0, .load .w .r7 .r4 0, .sub .r6 .r6 .r7] ++ fixup .r6 .r7 .r8 ++ accTail

/-! ## Addition and subtraction, four coefficients at a time -/

/-- `v0 := q` in every word (`13 · 2⁸ + 1`), through `v7`. -/
def qWords : List Instr :=
  [.vop (.splatImm true .v0 13), .vop (.splatImm true .v7 8), .vop (.rlw .v0 .v0 .v7),
   .vop (.splatImm true .v7 1), .vop (.add false .v0 .v0 .v7)]

/-- The row at offset `r5` of `f` and of `g` in `v6` and `v7`. -/
def vrows : List Instr := [.lxvd2x .v6 .r3 .r5, .lxvd2x .v7 .r4 .r5]

/-- `v6 := min(v6, v6 - q)`, word by word, through `v7`; the row stored, the
offset advances, `r10` counts down. -/
def vtail : List Instr :=
  [.vop (.sub true .v7 .v6 .v0), .vop (.minu true .v6 .v6 .v7), .stxvd2x .v6 .r3 .r5, .addi .r5 .r5 16,
   .subi .r10 .r10 1]

def vaddBody : List Instr := vrows ++ [.vop (.add false .v6 .v6 .v7)] ++ vtail

def vsubBody : List Instr := vrows ++ [.vop (.add false .v6 .v6 .v0), .vop (.sub true .v6 .v6 .v7)] ++ vtail

/-- The loop over the 64 rows, with `q` in every word of `v0`. -/
def vloop (body : List Instr) : Prog isa :=
  .seq (.block [.li .r5 0, .li .r10 64]) (.loop (.block body) (.nonzero .d .r10))

def add : Prog isa := .seq (.block qWords) (vloop vaddBody)

def sub : Prog isa := .seq (.block qWords) (vloop vsubBody)

end VG.Impl.MlKem.PPC64LE
