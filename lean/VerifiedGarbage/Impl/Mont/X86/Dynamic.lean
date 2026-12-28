module

public import VerifiedGarbage.Impl.Mont.X86.Words

/-!
# Runtime-modulus Montgomery arithmetic on 32-bit x86

The word count and workspace offsets are public code parameters. Unlike
fixed-curve arithmetic, the negative inverse is loaded from the workspace,
so the same code handles independently supplied DSA domain parameters.
-/

@[expose] public section

namespace VG.Impl.Mont.X86.Dynamic

open VG VG.X86 VG.Impl.Mont.X86

/-- The reduction digit, from the low accumulator word and the runtime
negative inverse at `inv`, to the multiplier word `[mult]`. Neither value
affects control flow. -/
def redDigit (acc inv mult : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .ebx acc)), .mov .edx (.mem (sc inv)),
   .mul .edx, .store (sc mult) .eax]

/-- `[ebx + acc + d] += [mult] · [ecx + b + d]`, with the carry word in
`[mult + 4]`, the word after the multiplier. The accumulator's word is added
before the carry, so that the carry from one word to the next passes through
one addition (`add`, `adc`) rather than two. -/
def macW (acc b mult d : Nat) : List Instr :=
  [.mov .eax (.mem (sc mult)), .mov .edx (.mem (at_ .ecx (b + d))), .mul .edx,
    .alu .add .eax (.mem (at_ .ebx (acc + d))), .alu .adc .edx (.imm 0),
    .alu .add .eax (.mem (sc (mult + 4))), .alu .adc .edx (.imm 0),
    .store (at_ .ebx (acc + d)) .eax, .store (sc (mult + 4)) .edx]

/-- The words `j` and `j + 1` that `ecx` points to, then both pointers move
up two words: the loop's own instructions run once for two words. -/
def mulStepW (N acc b mult : Nat) : List Instr :=
  macW acc b mult 0 ++ macW acc b mult 4 ++
    [.alu .add .ecx (.imm 8), .alu .add .ebx (.imm 8),
      .mov .eax (.reg .edi), .alu .add .eax (.imm (BitVec.ofNat 32 (4 * N))), .alu .cmp .ecx (.reg .eax)]

/-- The carry word `[mult + 4]` added into the window's words `N` and `N + 1`. -/
def carryUpW (acc N mult : Nat) : List Instr :=
  [.mov .eax (.mem (at_ .ebx (acc + 4 * N))), .alu .add .eax (.mem (sc (mult + 4))),
    .store (at_ .ebx (acc + 4 * N)) .eax, .mov .eax (.mem (at_ .ebx (acc + 4 * N + 4))),
    .alu .adc .eax (.imm 0), .store (at_ .ebx (acc + 4 * N + 4)) .eax]

/-- The window `+= [mult] · [b]`, `N` words (an even number), with its
carry, through `ecx`. -/
def mulRowW (acc b N mult : Nat) : Prog isa :=
  .seq (.block [.mov .eax (.imm 0), .store (sc (mult + 4)) .eax, .mov .ecx (.reg .edi)]) <|
  .seq (.loop (.block (mulStepW N acc b mult)) .ne)
    (.block (.alu .sub .ebx (.imm (BitVec.ofNat 32 (4 * N))) :: carryUpW acc N mult))

/-- A CIOS row once its multiplier `a_i` is in `[mult]`. -/
def rowTail (N acc b mo inv mult : Nat) : Prog isa :=
  .seq (mulRowW acc b N mult) <|
  .seq (.block (redDigit acc inv mult)) <|
  .seq (mulRowW acc mo N mult)
    (.block [.alu .add .ebx (.imm 4), .mov .edx (.reg .edi),
      .alu .add .edx (.imm (BitVec.ofNat 32 (4 * N))), .alu .cmp .ebx (.reg .edx)])

/-- One CIOS row with the runtime inverse at `[inv]`, its multipliers in
`[mult]`. -/
def row (N acc a b mo inv mult : Nat) : Prog isa :=
  .seq (.block [.mov .eax (.mem (at_ .ebx a)), .store (sc mult) .eax]) (rowTail N acc b mo inv mult)

/-- `[o] = [a] [b] R⁻¹ mod m`, with the runtime inverse at `[inv]`. The
rows keep their multiplier and carry in the first two words of `[M.tmp]`,
the row's window at `ebx`, and leave `esi` and `ebp` alone. -/
def mul (M : Mod) (inv acc o a b : Nat) : Prog isa :=
  .seq (zerosW acc (2 * words M + 1)) <|
  .seq (.block [.mov .ebx (.reg .edi)]) <|
  .seq (.loop (row (words M) acc a b M.mo inv M.tmp) .ne)
    (csubW M (acc + 4 * words M) o)

end VG.Impl.Mont.X86.Dynamic
