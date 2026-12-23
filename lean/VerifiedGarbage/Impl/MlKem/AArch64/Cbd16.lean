module
public import VerifiedGarbage.TCB.AArch64.Isa


/-! # ML-KEM CBD2 in sixteen byte lanes

A half-byte `f` of the input gives the coefficient `f₀ + f₁ - f₂ - f₃`, modulo
`q`. `code16` (`vg_mlkem16_cbd2`) looks up its low and high bytes with two TBLs
(`tables`), which ZIP1 and ZIP2 interleave into 16-bit coefficients.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Cbd16
open VG.AArch64

def constant (v : VReg) (a : VArr) (n : Nat) : List Instr :=
 [.movz .x .x9 (BitVec.ofNat 16 n) 0,.vop (.dup a v .x9)]
/-- The low half-bytes of `v0` in `v2`, and the high ones in `v3`. -/
def prepare : List Instr :=
 [.vop (.logic .and .v2 .v0 .v21),.vop (.shift .ushr .b16 .v3 .v0 4)]

/-- The tables of `code16`: in byte `f`, the low (`v16`) and high (`v17`) bytes of the
coefficient of the half-byte `f`, `f₀ + f₁ - f₂ - f₃` modulo `q`. -/
def tables : List Instr :=
 [.movz .x .x9 0x0100 0,.movk .x .x9 0x0201 1,.movk .x .x9 0x0100 3,.vop (.dup .d2 .v16 .x9),
 .movz .x .x9 0x0100 1,.movk .x .x9 0x00FF 2,.vop (.ins .d2 .v16 1 .x9),
 .movz .x .x9 0x000D 2,.vop (.dup .d2 .v17 .x9),
 .movz .x .x9 0x000D 0,.movk .x .x9 0x0D0C 2,.movk .x .x9 0x000D 3,.vop (.ins .d2 .v17 1 .x9)]
def grp16 (off : Nat) : List Instr :=
 [.vop (.tbl .v5 .v16 .v4),.vop (.tbl .v6 .v17 .v4),.vop (.perm .zip1 .b16 .v7 .v5 .v6),
 .vop (.perm .zip2 .b16 .v5 .v5 .v6),.strq .v7 .x1 off,.strq .v5 .x1 (off+16)]
def half16 (off : Nat) (part : VPermOp) : List Instr :=
 [.vop (.perm part .b16 .v4 .v2 .v3)] ++ grp16 off
def body16 : List Instr :=
 [.ldrq .v0 .x0 0] ++ prepare ++
 half16 0 .zip1 ++ half16 32 .zip2 ++
 [.addImm .x .x0 .x0 16,.addImm .x .x1 .x1 64,.subImm .x .x10 .x10 1]
def code16 : Prog isa :=
 .seq (.block (tables ++
 constant .v21 .b16 0x0f ++
 [.movz .x .x10 8 0])) (.loop (.block body16) (.nonzero .x .x10))

end VG.Impl.MlKem.AArch64.Cbd16
