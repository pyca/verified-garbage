module

public import VerifiedGarbage.Impl.Mont.X86

/-! # Linear-time reduction by a public 64-bit exponent on i686

ECX and EBX hold the low and high words of a remainder below the exponent.
ESI holds the next candidate
bits, most significant first. Shift in one bit, find the borrow of
subtracting the exponent, and subtract the exponent under a mask combining
the 64-bit carry and borrow.
The modulus's native words are read at fixed public workspace offsets.
-/

@[expose] public section
namespace VG.Impl.RsaKeyGen.X86.Mod64
open VG VG.X86 VG.Impl.Mont.X86

def shift : List Instr :=
  [.alu .add .esi (.reg .esi), .alu .adc .ecx (.reg .ecx), .alu .adc .ebx (.reg .ebx),
    .alu .sbb .edx (.reg .edx)]

/-- The 64-bit borrow of the remainder minus the exponent, folded into the
mask `edx`; the difference itself is discarded. -/
def subtract (exponent : Nat) : List Instr :=
  [.mov .eax (.reg .ecx), .alu .sub .eax (.mem (sc exponent)),
    .mov .eax (.reg .ebx), .alu .sbb .eax (.mem (sc (exponent + 4))),
    .alu .adc .edx (.imm 0), .alu .sub .edx (.imm 1)]

/-- The exponent, masked by `edx`, subtracted from the remainder. -/
def select (exponent : Nat) : List Instr :=
  [.mov .eax (.mem (sc (exponent + 4))), .alu .and .eax (.reg .edx), .alu .and .edx (.mem (sc exponent)),
    .alu .sub .ecx (.reg .edx), .alu .sbb .ebx (.reg .eax)]

def bit (exponent : Nat) : List Instr := shift ++ subtract exponent ++ select exponent

end VG.Impl.RsaKeyGen.X86.Mod64
