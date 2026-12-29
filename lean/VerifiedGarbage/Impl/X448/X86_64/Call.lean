module

public import VerifiedGarbage.Impl.X86_64Parts
public import VerifiedGarbage.Impl.X448.X86_64.Adx
public import VerifiedGarbage.Impl.Mont.X86_64
public import VerifiedGarbage.Impl.Outline.X86_64.Words

/-!
# X448: x86-64 multiplications and squarings as functions

`baselineCall` and `adxCall`: the multiplications and squarings of `baseline`
and `adx` with pointers to their operands in registers (`ptr`), so that their
code is the same for every operand, a function's (`baselineParts`,
`adxParts`); the result is returned in `r8–r14` and stored by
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

/-! ## The functions, called -/

/-- Field multiplications in parts, of which one is a function's code. -/
structure PartField where
  mul : Nat → Nat → Nat → List Part
  sqr : Nat → Nat → List Part
  a24 : Nat → Nat → List Instr

/-- The multiplications in place. -/
def PartField.flat (G : PartField) : Field where
  mul o a b := flatParts (G.mul o a b)
  sqr o a := flatParts (G.sqr o a)
  a24 := G.a24

/-- A multiplication keeping `rbx` and `rsi`. -/
def PartField.keep (G : PartField) : PartField where
  mul o a b := .code keepIn :: G.mul o a b ++ [.code keepOut]
  sqr o a := .code keepIn :: G.sqr o a ++ [.code keepOut]
  a24 := G.a24

def FItem.parts (G : PartField) : FItem → List Part
  | .code l => [.code l]
  | .mul o a b => G.mul o a b
  | .sqr o a => G.sqr o a
  | .a24 o a => [.code (G.a24 o a)]

/-- The pieces' code, their multiplications and squarings called. -/
def callItems (G : PartField) (is : List FItem) : Prog isa := callParts (is.flatMap (FItem.parts G))

/-- `baselineCall` in parts. -/
def baselineParts : PartField where
  mul o a b := [.code (ptr .rsi a ++ ptr .rcx b), .fn "vg_gf448_r64_mul" mulBody, .code (stores o W)]
  sqr o a := [.code (ptr .rsi a), .fn "vg_gf448_r64_sqr" sqrBody, .code (stores o W)]
  a24 := baseline.a24

/-- `adxCall` in parts. -/
def adxParts : PartField where
  mul o a b := [.code (ptr .rsi a ++ ptr .rbx b), .fn "vg_gf448_r64_mul_adx" mulXBody, .code (stores o W)]
  sqr o a := [.code (ptr .rsi a), .fn "vg_gf448_r64_sqr_adx" sqrXBody, .code (stores o W)]
  a24 := adx.a24

/-- The code without field multiplications that `vg_x448` and `vg_x448_base` have, with every field arithmetic: the body of
the loop over the scalar's bytes, the ladder's initial values, the swap after it and the encoding of the result. -/
def shared : List X86_64.Shared := [
  Impl.Outline.X86_64.fixed "vg_x448_scalar_bits" bitsBody,
  Impl.Outline.X86_64.fixed "vg_x448_ladder_init" ladderInit,
  Impl.Outline.X86_64.fixed "vg_x448_last_swap" lastSwap,
  Impl.Outline.X86_64.fixed "vg_x448_encode" encodeX]

/-- `x448Flat`, the multiplications `G` and the code of `shared` called. -/
def x448With (F : Field) (G : PartField) (suffix : String) : Prog isa :=
  (x448Of G.keep.flat (ladderCall G.flat ("vg_x448_ladder" ++ suffix) (callItems G))
    (invertCall F ("vg_gf448_r64_sqn_mul" ++ suffix)) (callItems G.keep)).outline (fun _ => []) (fun _ => false) shared

/-- `x448BaseFlat`, the multiplications `G` and the code of `shared` called. -/
def x448BaseWith (F : Field) (G : PartField) (suffix : String) : Prog isa :=
  (x448BaseOf G.keep.flat (ladderCall G.flat ("vg_x448_ladder" ++ suffix) (callItems G))
    (invertCall F ("vg_gf448_r64_sqn_mul" ++ suffix)) (callItems G.keep)).outline (fun _ => []) (fun _ => false) shared

def x448 : Prog isa := x448With baseline baselineParts ""
def x448Base : Prog isa := x448BaseWith baseline baselineParts ""
def x448Adx : Prog isa := x448With adx adxParts "_adx"
def x448BaseAdx : Prog isa := x448BaseWith adx adxParts "_adx"

end VG.Impl.X448.X86_64
