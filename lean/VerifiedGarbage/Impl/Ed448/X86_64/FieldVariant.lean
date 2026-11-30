module

public import VerifiedGarbage.Impl.Xdh.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ed448.X86_64.Point64
public import VerifiedGarbage.Impl.X448.X86_64.Call

/-! Ed448 field backends, shared by point operations and every caller. -/

@[expose] public section

namespace VG.Impl.Ed448.X86_64

open VG.X86_64

inductive FieldVariant where
  | scalar
  | adx
  deriving DecidableEq

namespace Point64

def doubleAdxFn : Prog isa := (doubleFnWith Impl.X448.X86_64.adxCall).outline Impl.X448.X86_64.adxFns
def addAdxFn : Prog isa := (addFnWith Impl.X448.X86_64.adxCall).outline Impl.X448.X86_64.adxFns

end Point64

namespace FieldVariant

open VG.Impl.X448.X86_64 (keepIn keepOut ptr mulBody sqrBody mulXBody sqrXBody stores W)

def field : FieldVariant → Impl.X448.X86_64.Field
  | .scalar => Impl.X448.X86_64.baseline
  | .adx => Impl.X448.X86_64.adx

def suffix : FieldVariant → String
  | .scalar => ""
  | .adx => "_adx"

def doubleFn : FieldVariant → Prog isa
  | .scalar => Point64.doubleFn
  | .adx => Point64.doubleAdxFn

def addFn : FieldVariant → Prog isa
  | .scalar => Point64.addFn
  | .adx => Point64.addAdxFn

def powName (v : FieldVariant) : String := "vg_gf448_r64_sqn_mul" ++ v.suffix

def calls (v : FieldVariant) : Point64.Ops :=
  ⟨.call ("vg_ed448_r64_point_double" ++ v.suffix) v.doubleFn,
   .call ("vg_ed448_r64_point_add_affine" ++ v.suffix) v.addFn⟩

/-- The field arithmetic by functions, which the point functions call. -/
def callField : FieldVariant → Impl.X448.X86_64.Field
  | .scalar => Impl.X448.X86_64.baselineCall
  | .adx => Impl.X448.X86_64.adxCall

/-- The multiplications, keeping `rbx` and `rsi`, in parts: the functions'
code, and around it the operands' pointers and the result's stores. -/
def partField : FieldVariant → PartField
  | .scalar => {
      mul := fun o a b => [.code (keepIn ++ (ptr .rsi a ++ ptr .rcx b)), .fn "vg_gf448_r64_mul" mulBody,
        .code (stores o W ++ keepOut)]
      sqr := fun o a => [.code (keepIn ++ ptr .rsi a), .fn "vg_gf448_r64_sqr" sqrBody, .code (stores o W ++ keepOut)]
      a24 := Impl.X448.X86_64.baselineCall.a24 }
  | .adx => {
      mul := fun o a b => [.code (keepIn ++ (ptr .rsi a ++ ptr .rbx b)), .fn "vg_gf448_r64_mul_adx" mulXBody,
        .code (stores o W ++ keepOut)]
      sqr := fun o a => [.code (keepIn ++ ptr .rsi a), .fn "vg_gf448_r64_sqr_adx" sqrXBody,
        .code (stores o W ++ keepOut)]
      a24 := Impl.X448.X86_64.adxCall.a24 }

/-- The multiplications of `partField` in place. -/
def mulField (v : FieldVariant) : Impl.X448.X86_64.Field := v.partField.flat

end FieldVariant
end VG.Impl.Ed448.X86_64

namespace VG.Impl.X448.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_x448_exchange`, with the field arithmetic `v`, as emitted: its code, then its cleanup. -/
def x448 (v : Impl.Ed448.X86_64.FieldVariant) : Prog isa := scrubAll .sse 32 32 (VG.Impl.Xdh.X86_64.exchange ("vg_x448" ++ v.suffix)
    (match v with | .scalar => _root_.VG.Impl.X448.X86_64.x448 | .adx => _root_.VG.Impl.X448.X86_64.x448Adx) 56)

/-- `vg_x448_base`, with the field arithmetic `v`, as emitted: its code, then its cleanup. -/
def x448Base (v : Impl.Ed448.X86_64.FieldVariant) : Prog isa := scrubAll .sse 0 16
    (match v with | .scalar => _root_.VG.Impl.X448.X86_64.x448Base | .adx => _root_.VG.Impl.X448.X86_64.x448BaseAdx)

end VG.Impl.X448.X86_64.Fn
