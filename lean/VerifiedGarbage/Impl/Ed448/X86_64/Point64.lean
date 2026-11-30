module

public import VerifiedGarbage.Impl.X448.X86_64.Call
public import VerifiedGarbage.Impl.X86_64Parts
public import VerifiedGarbage.Impl.Ed448.Formulas
public import VerifiedGarbage.Spec.Ed448

/-!
# Ed448's point doubling and affine addition on x86-64, as functions

`vg_ed448_r64_point_double(ws)` and `vg_ed448_r64_point_add_affine(ws)`
(`ws` in `rdi`, where the Ed448 code keeps it)
run the field programs that code inlined, with X448's field arithmetic on
seven 64-bit words, whose multiplications and squarings they call
(`Impl/X448/X86_64/Call.lean`): RFC 8032's doubling (`doubleOps`) of slots 0–2, and the
addition of `(x : y : 1)`, `x` and `y` in slots 8 and 9, to slots 0–2, into
slots 3–5 (`addAffineOps`): `addOps` with `A = Z₁` for `Z₁ Z₂`, one product
fewer. The product by `d = -39081` uses X448's seven-by-one-word
multiplier after negation, instead of a full field multiplication. Each keeps the callee-saved registers the field arithmetic writes
(`rbp`, `r12`–`r15`) in `xmm0`–`xmm4`, and `rbx` and `rsi`, which the
multiplications write, in `xmm6` and `xmm7`, which are caller-saved, and
restores them. It never writes `rdi`, every address is `rdi` plus a
constant, and it has no branch: only the pointer may affect timing.
-/

@[expose] public section

namespace VG.Impl.Ed448.X86_64

open VG.X86_64
open VG.Impl.X448.X86_64 (slot Field keepIn keepOut baselineCall baselineFns)

/-! ## Field programs on the slots -/

/-- The code of a field operation (`Impl/Ed448/Formulas.lean`), with the field
multiplications `F`. -/
def fopCode (F : Field) : FOp → List Instr
  | .mul o a b => F.mul (slot o) (slot a) (slot b)
  | .sqr o a => F.sqr (slot o) (slot a)
  | .add o a b => Impl.X448.X86_64.add (slot o) (slot a) (slot b)
  | .sub o a b => Impl.X448.X86_64.sub (slot o) (slot a) (slot b)

def fieldCode (F : Field) (ops : List FOp) : List Instr := ops.flatMap (fopCode F)

/-- The code of straight-line pieces: instructions, or a field program. -/
inductive Item where
  | code (l : List Instr)
  | ops (l : List FOp)

/-- An item's instructions, with the field multiplications `F`. -/
def Item.flat (F : Field) : Item → List Instr
  | .code l => l
  | .ops l => fieldCode F l

/-- The items' code in place. -/
def inPlace (F : Field) (is : List Item) : Prog isa := .block (is.flatMap (Item.flat F))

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

/-- The parts of a field operation. -/
def PartField.op (G : PartField) : FOp → List Part
  | .mul o a b => G.mul (slot o) (slot a) (slot b)
  | .sqr o a => G.sqr (slot o) (slot a)
  | op => [.code (fopCode G.flat op)]

def Item.parts (G : PartField) : Item → List Part
  | .code l => [.code l]
  | .ops l => l.flatMap G.op

/-- The items' code, their multiplications and squarings called. -/
def inCalls (G : PartField) (is : List Item) : Prog isa := callParts (is.flatMap (Item.parts G))

/-- `T = R + (x : y : 1)` into slots 3–5, for `R` in slots 0–2, `x` and `y` in
slots 8 and 9, and `d` in slot 11: `addOps` with `A = Z₁ Z₂ = Z₁`, so that slot 2
stands for `A` and `B = Z₁²`. -/
def addAffineOps : List FOp := [
  .sqr 13 2, .mul 14 0 8, .mul 15 1 9, .mul 16 11 14, .mul 16 16 15,
  .sub 17 13 16, .add 18 13 16, .add 19 0 1, .add 20 8 9, .mul 19 19 20, .mul 20 2 17,
  .sub 19 19 14, .sub 19 19 15, .mul 3 20 19, .mul 20 2 18, .sub 19 15 14, .mul 4 20 19,
  .mul 5 17 18]

namespace Point64

/-- The callee-saved registers the field arithmetic writes, and the `xmm` register each is
kept in. -/
def kept : List (Reg × XReg) :=
  [(.rbp, .xmm0), (.r12, .xmm1), (.r13, .xmm2), (.r14, .xmm3), (.r15, .xmm4)]

def saves : List Instr := kept.map fun (r, x) => .xop (.movq x r)

def restores : List Instr := kept.map fun (r, x) => .movqR r x

/-- Multiply slot 14 by Ed448's `d = -39081` into slot 16, using the
seven-by-one-word multiplier shared with X448. Only slot 16 is changed. -/
def mulD : List Instr :=
  Impl.X448.X86_64.sub (slot 16) (slot 14) (slot 14) ++
  Impl.X448.X86_64.sub (slot 16) (slot 16) (slot 14) ++
  Impl.X448.X86_64.baseline.a24 (slot 16) (slot 16)

/-- Affine addition with the multiplication by `d` specialized. -/
def addCodeWith (F : Field) : List Instr :=
  fieldCode F (addAffineOps.take 3) ++ mulD ++
  fieldCode F (addAffineOps.drop 4)

/-- A function running the field program `ops`, its products written out. -/
def fnWith (F : Field) (ops : List FOp) : Prog isa :=
  .block (saves ++ keepIn ++ fieldCode F ops ++ keepOut ++ restores)

def doubleFnWith (F : Field) : Prog isa := fnWith F doubleOps
def addFnWith (F : Field) : Prog isa := .block (saves ++ keepIn ++ addCodeWith F ++ keepOut ++ restores)

/-- `vg_ed448_r64_point_double`: slots 0–2 doubled. -/
def doubleFn : Prog isa := (doubleFnWith baselineCall).outline baselineFns

/-- `vg_ed448_r64_point_add_affine`: slots 0–2 plus `(x : y : 1)` from slots 8–9, into 3–5. -/
def addFn : Prog isa := (addFnWith baselineCall).outline baselineFns

def doubleCall : Prog isa := .call "vg_ed448_r64_point_double" doubleFn
def addCall : Prog isa := .call "vg_ed448_r64_point_add_affine" addFn

/-- The point operations a caller runs: the doubling and the affine addition. -/
structure Ops where
  dbl : Prog isa
  add : Prog isa

/-- The operations as calls of the functions. -/
def calls : Ops := ⟨doubleCall, addCall⟩

end Point64

end VG.Impl.Ed448.X86_64
