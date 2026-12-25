module

public import VerifiedGarbage.Impl.Xdh.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ed448.X86_64.Point64
public import VerifiedGarbage.Impl.X448.X86_64.Call
public import VerifiedGarbage.Impl.Frame.X86_64

/-! Ed448 field backends, shared by point operations and every caller. -/

@[expose] public section

namespace VG.Impl.Ed448.X86_64

open VG.X86_64

inductive FieldVariant where
  | scalar
  | adx
  deriving DecidableEq

namespace Point64

def doubleAdxFn : Prog isa := doubleFnWith Impl.X448.X86_64.adxCall (inCalls Impl.X448.X86_64.adxParts)
def addAdxFn : Prog isa := addFnWith Impl.X448.X86_64.adxCall (inCalls Impl.X448.X86_64.adxParts)

end Point64

namespace FieldVariant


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

/-- The field arithmetic's functions, called. -/
def parts : FieldVariant → Impl.X448.X86_64.PartField
  | .scalar => Impl.X448.X86_64.baselineParts
  | .adx => Impl.X448.X86_64.adxParts

/-- The multiplications, keeping `rbx` and `rsi`, in parts. -/
def partField (v : FieldVariant) : Impl.X448.X86_64.PartField := v.parts.keep

/-- The multiplications of `partField` in place. -/
def mulField (v : FieldVariant) : Impl.X448.X86_64.Field := v.partField.flat

end FieldVariant
end VG.Impl.Ed448.X86_64

namespace VG.Impl.X448.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_x448_exchange`, with the field arithmetic `v`, as emitted: its code, then its cleanup. -/
def x448.body (v : Impl.Ed448.X86_64.FieldVariant) : Prog isa := scrubAll .sse 32 32 (VG.Impl.Xdh.X86_64.exchange ("vg_x448" ++ v.suffix)
    (match v with | .scalar => _root_.VG.Impl.X448.X86_64.x448 | .adx => _root_.VG.Impl.X448.X86_64.x448Adx) 56)

/-- `vg_x448_base`, with the field arithmetic `v`, as emitted: its code, then its cleanup. -/
def x448Base.body (v : Impl.Ed448.X86_64.FieldVariant) : Prog isa := scrubAll .sse 0 16
    (match v with | .scalar => _root_.VG.Impl.X448.X86_64.x448Base | .adx => _root_.VG.Impl.X448.X86_64.x448BaseAdx)

/-- `x448.body` in a frame with a record (`Impl.Frame.X86_64.framed`), with
records in the functions it calls that call others (`recordCalls`). -/
def x448 (v : Impl.Ed448.X86_64.FieldVariant) : Prog isa :=
  Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 2 (x448.body v))

/-- `x448Base.body` in a frame with a record (`Impl.Frame.X86_64.framed`), with
a record in the function it calls that calls others (`recordCalls`). -/
def x448Base (v : Impl.Ed448.X86_64.FieldVariant) : Prog isa :=
  Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 1 (x448Base.body v))

end VG.Impl.X448.X86_64.Fn
