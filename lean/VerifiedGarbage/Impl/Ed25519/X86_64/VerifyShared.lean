module

public import VerifiedGarbage.Impl.Ed25519.X86_64.Verify
public import VerifiedGarbage.Impl.Outline.X86_64.Field

/-!
# Ed25519's verification with shared functions, on x86-64

`verifyEquation` runs as `verifyEquationWith` does, with the code that it has
several times, or that the implementations have in common, in functions:

* the parts that one run of the verification goes through once (the powers and
  the decoding of the two points, the table of `A`'s multiples, the scalars'
  digits and the last comparison), whose field operations are in turn calls of
  functions that take the operands' offsets in registers (`Code.outline`);
* the additions and the doubling without `T`, which those with `T` call.

The field operations of the windows stay written out, since they run for every
bit of the scalars.
-/

@[expose] public section

namespace VG.Impl.Ed25519.X86_64

open VG.X86_64
open VG.Impl.X25519.X86_64 (sc)

namespace Shared

/-! ## The field operations -/

section
open VG.Impl.Outline.X86_64 VG.Impl.Mont.X86_64

/-- `P.code`'s last four instructions, the stores, after the result's offset is taken from the register `r`. -/
def storesAfter (l : List Instr) (marks : List Nat) (args : List Arg) (ps : List (Nat × Ptr)) (r : Reg) : Piece :=
  { pre := l.take (l.length - 4), post := l.drop (l.length - 4), marks, args, ps, out := some (r, mO) }

/-- A product of `Impl.X25519.X86_64.baseline`. -/
def mulPiece (c : Nat → Nat → Nat → List Instr) : Piece :=
  storesAfter (c mO mA mB) [mA, mB, mO] [.one .rsi mB, .swap .rbx mA mO] [(mB, .reg .rsi), (mA, .low .rbx)] .rbx

/-- A square of `Impl.X25519.X86_64.baseline`. -/
def sqrPiece (c : Nat → Nat → List Instr) : Piece :=
  storesAfter (c mO mA) [mA, mO] [.swap .rbx mA mO] [(mA, .low .rbx)] .rbx

/-- A product of `Impl.X25519.X86_64.adx`. -/
def mulXPiece (c : Nat → Nat → Nat → List Instr) : Piece :=
  storesAfter (c mO mA mB) [mA, mB, mO] [.one .r15 mA, .swap .rbx mB mO] [(mA, .reg .r15), (mB, .low .rbx)] .rbx

/-- A square of `Impl.X25519.X86_64.adx`. -/
def sqrXPiece (c : Nat → Nat → List Instr) : Piece :=
  { pre := c mO mA, marks := [mA, mO], args := [.one .r15 mA, .one .rbx mO], ps := [(mA, .reg .r15), (mO, .reg .rbx)] }

/-- A sum or a difference, which leaves `rbx` alone. -/
def sumPiece (c : Nat → Nat → Nat → List Instr) : Piece :=
  storesAfter (c mO mA mB) [mA, mB, mO] [.one .rcx mB, .swap .rdx mA mO] [(mB, .reg .rcx), (mA, .low .rdx)] .rdx

/-- Whether `l` reads one of the registers `D` before it writes it. -/
def readsFirst : List Instr → List Reg → Bool
  | _, [] => false
  | [], _ => false
  | i :: l, q :: D => match deadStep i (q :: D) with
    | none => true
    | some D => readsFirst l D

/-- `f`, but not where the rest of the block reads a register that it leaves another value in: `rbx`, where a loop
counts in it. -/
def unlessRead (f : X86_64.Shared) : X86_64.Shared :=
  { f with site := fun l => (f.site l).filter fun p => !readsFirst (l.drop p.1) f.dirty }

/-- The sums and differences. -/
def sums : List X86_64.Shared := [
  indexed "vg_gf25519_add_at" (sumPiece Impl.X25519.X86_64.add),
  indexed "vg_gf25519_add_lazy_at" (sumPiece Impl.X25519.X86_64.addL),
  indexed "vg_gf25519_sub_at" (sumPiece Impl.X25519.X86_64.sub),
  indexed "vg_gf25519_sub_lazy_at" (sumPiece Impl.X25519.X86_64.subL)]

/-- The baseline's products and squares. -/
def products : List X86_64.Shared := [
  indexed "vg_gf25519_mul_at" (mulPiece Impl.X25519.X86_64.baseline.mul),
  indexed "vg_gf25519_sqr_at" (sqrPiece Impl.X25519.X86_64.baseline.sqr),
  indexed "vg_gf25519_mul2_at" (mulPiece Impl.X25519.X86_64.baseline.mul2),
  indexed "vg_gf25519_sqr2_at" (sqrPiece Impl.X25519.X86_64.baseline.sqr2)]

/-- Those with BMI2 and ADX. -/
def productsX : List X86_64.Shared := [
  indexed "vg_gf25519_mul_at_adx" (mulXPiece Impl.X25519.X86_64.adx.mul),
  indexed "vg_gf25519_sqr_at_adx" (sqrXPiece Impl.X25519.X86_64.adx.sqr),
  indexed "vg_gf25519_mul2_at_adx" (mulXPiece Impl.X25519.X86_64.adx.mul2),
  indexed "vg_gf25519_sqr2_at_adx" (sqrXPiece Impl.X25519.X86_64.adx.sqr2)]

/-- The functions that `n` calls: those that run once in a verification call them all, but for the decoding of a
point, which keeps the sign in `rbx`. -/
def fnsOf (n : String) : List X86_64.Shared :=
  if n = "vg_ed25519_point_equal" then products ++ sums
  else if n = "vg_ed25519_point_equal_adx" then productsX ++ sums
  else if n ∈ ["vg_ed25519_decode_powers", "vg_ed25519_verify_table"] then products.map unlessRead ++ sums
  else if n ∈ ["vg_ed25519_decode_powers_adx", "vg_ed25519_verify_table_adx"] then productsX.map unlessRead ++ sums
  else if n ∈ ["vg_ed25519_point_decode", "vg_ed25519_point_decode_adx"] then sums
  else []

end

/-! ## The additions and the doubling -/

/-- The slot 3, `T`, from the products of slots `a` and `b`. -/
def mulT (fld : Arith) (a b : Slot) : List Instr := (FieldOp.mul 3 a b).code fld

/-- The cached addition but for `T`, whose factors it leaves in slots 12 and 15. -/
def addCore (fld : Arith) : Prog isa :=
  .call ("vg_ed25519_r64_add_cached_core" ++ fld.suffix) (.block (fieldCode fld (addCachedOps false)))

/-- `Point64.addFn`, calling `addCore`. -/
def addFn (fld : Arith) (t : Bool) : Prog isa :=
  .seq (.block Point64.saves) (.seq (addCore fld)
    (.block (if t then mulT fld 12 15 ++ Point64.restores else Point64.restores)))

/-- `Point64.addCall`, calling `addCore`. -/
def addCall (fld : Arith) (t : Bool) : Prog isa := .call (Point64.addName t fld.suffix) (addFn fld t)

/-- The point operations as calls. -/
def calls (fld : Arith) : Point64.Ops := ⟨Point64.doubleCall fld, addCall fld, Point64.addAffineCall fld⟩

/-- An addition's code after its saves, whose product for `T` stays written out: in the table's loop, whose counter is
in `rbx`. -/
def written : Prog isa → Bool
  | .seq (.call n _) (.block _) => n ∈ ["vg_ed25519_r64_add_cached_core", "vg_ed25519_r64_add_cached_core_adx"]
  | _ => false

/-- `calls`, but the additions written out, for the table, which has one. -/
def tableOps (fld : Arith) : Point64.Ops := { calls fld with add := addFn fld }

/-- The chain's doubling but for `T`, whose factors it leaves in slots 11 and 14. -/
def dblCore (fld : Arith) : Prog isa :=
  .call ("vg_ed25519_r64_double_chain" ++ fld.suffix) (.block (fieldCode fld (dblOpsH false)))

/-- `dblAt`, calling `dblCore`. -/
def dblAt (fld : Arith) : Prog isa :=
  .seq (.block digitsAt) (.ite .ne (.seq (dblCore fld) (.block (mulT fld 11 14))) (dblCore fld))

/-- `stepAt`, with those calls. -/
def stepAt (fld : Arith) : Prog isa :=
  .seq (.block batchBegin) (.seq (dblAt fld) (.seq (addsAt (calls fld) (addAffIn fld)) (.block batchTest)))

/-! ## The equation -/

/-- `verifyEquationPoints`, its stages as calls. -/
def points (fld : Arith) (win : Prog isa) : Prog isa :=
  .seq (.block windowSetup)
    (.seq (.call ("vg_ed25519_verify_table" ++ fld.suffix) (aTable fld (tableOps fld)))
    (.seq (.block (windowInit fld)) (.seq skipZero (.seq (.call "vg_ed25519_verify_recode" recodeAll)
    (.seq win (.seq (.block (negR fld)) (.call ("vg_ed25519_point_equal" ++ fld.suffix) (pointEqual fld))))))))

/-- A call of `pointDecode`. -/
def decodeCall (fld : Arith) : Prog isa := .call ("vg_ed25519_point_decode" ++ fld.suffix) (pointDecode fld)

/-- `verifyDecodeR`, its stages as calls. -/
def decodeR (fld : Arith) (win : Prog isa) : Prog isa :=
  .seq (.block powerRestore) (.seq (.block [.mov .rdx (.mem (sc 7944))]) (.seq (decodeCall fld)
    (decodedThen (.seq (.block (pointTableWrite 7552)) (points fld win)))))

/-- `verifyDecodeA`, its stages as calls. -/
def decodeA (fld : Arith) (win : Prog isa) : Prog isa :=
  .seq (.call ("vg_ed25519_decode_powers" ++ fld.suffix) (decodePowers fld))
    (.seq (.block [.mov .rdx (.mem (sc 7936))]) (.seq (decodeCall fld)
    (decodedThen (.seq (.block (pointTableWrite 7424)) (decodeR fld win)))))

/-- `verifyEquationWith`, its stages as calls. -/
def equation (fld : Arith) (win : Prog isa) : Prog isa :=
  .seq (.block verifySetup) (.seq
    (.seq (.block verifyScalar) (.ite .b (decodeA fld win) recoverInvalid))
    (.block (([.mov .rdx (.reg .rdi)] : List Instr) ++ scalarRestore)))

end Shared

/-- `windowsWith`, calling the point operations with the field multiplications `fld`. -/
def windows (fld : Arith) : Prog isa :=
  .seq (.loop skipTop .ne) (.seq (addsAt (Shared.calls fld) (Shared.addCall fld false)) (.seq (.block batchTest)
    (.ite .ne (.loop (Shared.stepAt fld) .ne) (.block []))))

/-- Verification, calling its stages, the point operations and the field operations of its stages. ADX and IFMA
share the ADX functions. The calls are at most two deep. -/
def verifyEquation (fld : Arith) (win : Prog isa) : Prog isa :=
  (Shared.equation fld win).outline Shared.fnsOf Shared.written []

end VG.Impl.Ed25519.X86_64
