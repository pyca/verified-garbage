module

public import VerifiedGarbage.Impl.X448.X86_64.Adx
public import VerifiedGarbage.Impl.Mont.X86_64
public import VerifiedGarbage.Impl.Outline.X86_64

/-!
# X448: x86-64 multiplications and squarings as functions

`baselineCall` and `adxCall`: the multiplications and squarings of `baseline`
and `adx` with pointers to their operands in registers (`ptr`), so that their
code is the same for every operand and `Code.outline` makes a function of it
(`baselineFns`, `adxFns`); the result is returned in `r8–r14` and stored by
the caller. They write `rsi` and `rbx` besides the registers of `Field`,
which their callers keep (`keepIn`, `keepField`). The baseline's reads the
second operand first, through `rcx`, which the arithmetic overwrites
afterwards.

A pointer is a copy of `rdi` and an addition, which processors that eliminate
moves run as one micro-operation: an offset as an immediate, added to `rdi`
or indexing it, made the ladder 2% slower on Zen 3.

The squarings of the inversion's steps (`sqnMulFn`) stay inline.
-/

@[expose] public section

namespace VG.Impl.X448.X86_64

open VG.X86_64
open VG.Impl.Mont.X86_64 (mA mB reloc)

/-- `r = rdi + a`. -/
def ptr (r : Reg) (a : Nat) : List Instr := [.mov r (.reg .rdi), .alu .add r (.imm (BitVec.ofNat 32 a))]

/-- The code of `[o] = [a] · [b]` but its stores. -/
def mulCore (F : Field) (a b : Nat) : List Instr := (F.mul 0 a b).take ((F.mul 0 a b).length - 7)

/-- The code of `[o] = [a]²` but its stores. -/
def sqrCore (F : Field) (a : Nat) : List Instr := (F.sqr 0 a).take ((F.sqr 0 a).length - 7)

/-! ## The baseline's -/

/-- `r8–r14` = the product of the elements at `rsi` and `rcx`. -/
def mulBody : List Instr := reloc [(mA, .rsi), (mB, .rcx)] (mulCore baseline mA mB)

/-- `r8–r14` = the square of the element at `rsi`. -/
def sqrBody : List Instr := reloc [(mA, .rsi)] (sqrCore baseline mA)

/-- The baseline, its multiplications and squarings by functions. -/
def baselineCall : Field where
  mul o a b := ptr .rsi a ++ ptr .rcx b ++ mulBody ++ stores o W
  sqr o a := ptr .rsi a ++ sqrBody ++ stores o W
  a24 := baseline.a24

/-- The functions of the baseline's multiplication and squaring. -/
def baselineFns : List OutFn :=
  [{ name := "vg_gf448_r64_mul"
     starts := fun i _ => match i with
       | .mov .r8 (.mem { base := .rcx, .. }) => true
       | _ => false
     len := mulBody.length - 1 },
   { name := "vg_gf448_r64_sqr"
     starts := fun i _ => match i with
       | .mov .r8 (.mem { base := .rsi, .. }) => true
       | _ => false
     len := sqrBody.length - 1 }]

/-! ## BMI2 and ADX's -/

/-- `r8–r14` = the product of the elements at `rsi` and `rbx`. -/
def mulXBody : List Instr := reloc [(mA, .rsi), (mB, .rbx)] (mulCore adx mA mB)

/-- `r8–r14` = the square of the element at `rsi`. -/
def sqrXBody : List Instr := reloc [(mA, .rsi)] (sqrCore adx mA)

/-- BMI2 and ADX's, its multiplications and squarings by functions. -/
def adxCall : Field where
  mul o a b := ptr .rsi a ++ ptr .rbx b ++ mulXBody ++ stores o W
  sqr o a := ptr .rsi a ++ sqrXBody ++ stores o W
  a24 := adx.a24

/-- The functions of `adx`'s multiplication and squaring: they start by
clearing the window and `rbp`, then read a word through `rbx` or, after two
stores, `rsi`. -/
def adxFns : List OutFn :=
  [{ name := "vg_gf448_r64_mul" ++ "_adx"
     starts := fun i l => match i, (l[7]? : Option Instr) with
       | .alu32 .xor .r8 _, some (.mov .rdx (.mem { base := .rbx, .. })) => true
       | _, _ => false
     len := mulXBody.length - 1 },
   { name := "vg_gf448_r64_sqr" ++ "_adx"
     starts := fun i l => match i, (l[8]? : Option Instr) with
       | .alu32 .xor .r9 _, some (.mov .rdx (.mem { base := .rsi, .. })) => true
       | _, _ => false
     len := sqrXBody.length - 1 }]

/-! ## The functions -/

/-- `F`, but a multiplication keeps `rbx` and `rsi`. -/
def keepField (F : Field) : Field where
  mul o a b := keepIn ++ F.mul o a b ++ keepOut
  sqr o a := keepIn ++ F.sqr o a ++ keepOut
  a24 := F.a24

/-- `vg_x448`, its multiplications and squarings inline: by `Fc` but in the
inversion's steps, which are `F`'s. -/
def x448Flat (F Fc : Field) (suffix : String) : Prog isa :=
  x448Of (keepField Fc) (ladderCall Fc ("vg_x448_ladder" ++ suffix)) (invertCall F ("vg_gf448_r64_sqn_mul" ++ suffix))

/-- `x448Flat`, for `vg_x448_base`. -/
def x448BaseFlat (F Fc : Field) (suffix : String) : Prog isa :=
  x448BaseOf (keepField Fc) (ladderCall Fc ("vg_x448_ladder" ++ suffix)) (invertCall F ("vg_gf448_r64_sqn_mul" ++ suffix))

def x448 : Prog isa := (x448Flat baseline baselineCall "").outline baselineFns
def x448Base : Prog isa := (x448BaseFlat baseline baselineCall "").outline baselineFns
def x448Adx : Prog isa := (x448Flat adx adxCall "_adx").outline adxFns
def x448BaseAdx : Prog isa := (x448BaseFlat adx adxCall "_adx").outline adxFns

end VG.Impl.X448.X86_64
