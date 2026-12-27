module

public import VerifiedGarbage.Impl.Ed25519.X86.Field

@[expose] public section

namespace VG.Impl.Ed25519.X86
open VG VG.X86 VG.Impl.X25519.X86

def wordOr (o j : Nat) : List Instr :=
  [.mov .edx (.mem (sc (o + 4 * j))), .alu .or .eax (.reg .edx)]

def wordsZero (o : Nat) : List Instr :=
  [.mov .eax (.imm 0)] ++ (List.range 8).flatMap (wordOr o) ++ [.alu .test .eax (.reg .eax)]

/-- Whether slot `a` is zero, its reduction summing in `t`. -/
def fieldZero (a : Slot) (t : Reg := .ebp) : List Instr := freeze (offset a) t ++ wordsZero (offset a)
def fieldEqual (a b : Slot) (t : Reg := .ebp) : List Instr := fieldCode [.sub 21 a b] ++ fieldZero 21 t

end VG.Impl.Ed25519.X86
