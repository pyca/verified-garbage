module

public import VerifiedGarbage.Impl.X25519.X86_64.Record
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Ed25519.X86_64.CombZmm
public import VerifiedGarbage.Impl.Ed25519.X86_64.PointEncode
public import VerifiedGarbage.Impl.Ed25519.X86_64.ScalarBase
public import VerifiedGarbage.Impl.Ed25519.X86_64.InvCall
public import VerifiedGarbage.Impl.Frame.X86_64


/-! X25519(k, 9) with Ed25519's fixed-base comb and the map (Z + Y)/(Z - Y).
The expanded scalar is clamped as in RFC 7748 before the comb reads it. -/

@[expose] public section

namespace VG.Impl.X25519.X86_64.Base
open VG VG.X86_64 VG.Impl.Ed25519.X86_64

def clampBits : List Instr :=
  [.alu32 .xor .rax (.reg .rax), .store8 (sc 768) .rax, .store8 (sc 769) .rax,
    .store8 (sc 770) .rax, .store8 (sc 1023) .rax,
    .mov32 .rax (.imm 1), .store8 (sc 1022) .rax]

def uOps : List FieldOp := [.add 0 2 1, .sub 2 2 1]

def uEncode (fld : Arith) : Prog isa :=
  .seq (.block (fieldCode fld uOps)) (.seq (pointAffine fld) (.block (freeze 64)))

/-- The scalar's bits, clamped, `[k]B` by the comb `comb`, and its u-coordinate. -/
def engineOf (fld : Arith) (comb : Prog isa) : Prog isa :=
  .seq (scalarBasePrepare fld) (.seq (.block clampBits)
    (.seq comb (uEncode fld)))

def engine (fld : Arith) : Prog isa := engineOf fld (combMultiply fld)

def x25519Base (fld : Arith) : Prog isa := scalarBaseWith (engine fld)

/-- With BMI2's and ADX's field multiplications, and the comb's entries selected with AVX2
(`combSelectY`). -/
def x25519BaseAdx : Prog isa :=
  scalarBaseWith (engineOf VG.Impl.X25519.X86_64.adx (combMultiply VG.Impl.X25519.X86_64.adx combSelectY))

/-- With the comb of AVX512_IFMA in `zmm` registers (`Ed25519.X86_64.Zmm.combMultiply`, called), and
BMI2's and ADX's field multiplications for the rest. -/
def x25519BaseIfma : Prog isa :=
  scalarBaseWith (engineOf VG.Impl.X25519.X86_64.adx (Zmm.combCall VG.Impl.X25519.X86_64.adx))

/-- `uEncode` as emitted, its inversion's divsteps called (`pointAffineC`). -/
def uEncodeC (fld : Arith) : Prog isa :=
  .seq (.block (fieldCode fld uOps)) (.seq (pointAffineC fld) (.block (freeze 64)))

/-- `engineOf` as emitted. -/
def engineOfC (fld : Arith) (comb : Prog isa) : Prog isa :=
  .seq (scalarBasePrepare fld) (.seq (.block clampBits)
    (.seq comb (uEncodeC fld)))

/-- `x25519Base` as emitted. -/
def x25519BaseC (fld : Arith) : Prog isa := scalarBaseWith (engineOfC fld (combMultiply fld))

/-- `x25519BaseAdx` as emitted. -/
def x25519BaseAdxC : Prog isa :=
  scalarBaseWith (engineOfC VG.Impl.X25519.X86_64.adx (combMultiply VG.Impl.X25519.X86_64.adx combSelectY))

/-- `x25519BaseIfma` as emitted. -/
def x25519BaseIfmaC : Prog isa :=
  scalarBaseWith (engineOfC VG.Impl.X25519.X86_64.adx (Zmm.combCall VG.Impl.X25519.X86_64.adx))

end VG.Impl.X25519.X86_64.Base

namespace VG.Impl.X25519.X86_64.Base.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `vg_x25519_base` as emitted: its code, then its cleanup. -/
def x25519Base.body : Prog isa := scrubAll .sse 0 16 (_root_.VG.Impl.X25519.X86_64.Base.x25519BaseC VG.Impl.X25519.X86_64.baseline)

/-- `x25519Base.body` in a frame with a record (`Impl.Frame.X86_64.framed`), the functions it calls
saving theirs (`record`). -/
def x25519Base : Prog isa :=
  Impl.Frame.X86_64.framed (record 2 x25519Base.body)

/-- `vg_x25519_base_adx` as emitted: its code, then its cleanup. -/
def x25519BaseAdx.body : Prog isa := scrubAll .avx 0 16 _root_.VG.Impl.X25519.X86_64.Base.x25519BaseAdxC

/-- `x25519BaseAdx.body` in a frame with a record (`Impl.Frame.X86_64.framed`), the functions it calls
saving theirs (`record`). -/
def x25519BaseAdx : Prog isa :=
  Impl.Frame.X86_64.framed (record 2 x25519BaseAdx.body)

/-- `vg_x25519_base_ifma` as emitted: its code, then its cleanup. -/
def x25519BaseIfma.body : Prog isa := scrubAll .avx 0 16 _root_.VG.Impl.X25519.X86_64.Base.x25519BaseIfmaC

/-- `x25519BaseIfma.body` in a frame with a record (`Impl.Frame.X86_64.framed`), the functions it calls
saving theirs (`record`). -/
def x25519BaseIfma : Prog isa :=
  Impl.Frame.X86_64.framed (record 2 x25519BaseIfma.body)

end VG.Impl.X25519.X86_64.Base.Fn
