module

public import VerifiedGarbage.TCB.X86.Isa

/-!
# A scratch buffer on the stack (x86)

`withStackScratch bytes n c` runs code `c`, written for a function whose
arguments take `n` four-byte slots on the stack followed by a scratch buffer
argument, without that argument: it allocates a frame of `bytes` bytes on the
stack and lays out in it what `c` expects to find at and above `esp` on
entry: a word standing for the return address, a copy of the function's
arguments, and the address of the buffer, which is the rest of the frame.

`withStackScratchWiped bytes n words c` is the same, but zeroes the first
`words` doublewords of the buffer after its code (`wipe`: 16 bytes at a time
through a zeroed `xmm0`, the last doublewords through `ecx`; `wipeL`: from
128 bytes, the granules by a loop of 64 bytes a pass), for a function
whose working space may hold secrets that its caller would otherwise wipe.
-/

@[expose] public section

namespace VG.Impl.StackScratch.X86

open VG.X86

/-- `mov eax, [esp + bytes + 4 + 4j]; mov [esp + 4 + 4j], eax`: copy argument
slot `j` from the caller's frame into this one. -/
def copyArg (bytes j : Nat) : List Instr :=
  [.mov .eax (.mem ⟨.esp, bytes + 4 + 4 * j⟩), .store ⟨.esp, 4 + 4 * j⟩ .eax]

/-- Copy the `n` argument slots, and pass the buffer, at `esp + 8 + 4n`, as
the next argument. -/
def setArgs (bytes n : Nat) : List Instr :=
  (List.range n).flatMap (copyArg bytes) ++
    [.mov .eax (.reg .esp), .alu .add .eax (.imm (BitVec.ofNat 32 (8 + 4 * n))),
      .store ⟨.esp, 4 + 4 * n⟩ .eax]

/-- `c`, with its scratch buffer in a frame of `bytes` bytes on the stack. -/
def withStackScratch (bytes n : Nat) (c : Prog isa) : Prog isa :=
  .frame (.alloc bytes) (.seq (.block (setArgs bytes n)) c) (.free bytes)

/-- `mov [esp + off + 4k], ecx` for each `k < words`. -/
def wipeStores (off words : Nat) : List Instr :=
  (List.range words).map fun k => .store ⟨.esp, off + 4 * k⟩ .ecx

/-- `movdqu [esp + off + 16k], xmm0` for each `k < n`. -/
def wipeStores16 (off n : Nat) : List Instr :=
  (List.range n).map fun k => .movdquStore ⟨.esp, off + 16 * k⟩ .xmm0

/-- Zeroes the `words` doublewords at `esp + off`: four at a time through
`xmm0`, the last through `ecx`. -/
def wipe (off words : Nat) : List Instr :=
  .xop (.bin .pxor .xmm0 .xmm0) :: .mov .ecx (.imm 0) ::
    (wipeStores16 off (words / 4) ++ wipeStores (off + 16 * (words / 4)) (words % 4))

/-- The fewest 16-byte granules (1024 bytes) that `wipeL` zeroes with a loop:
a loop costs a few nanoseconds a call, which in smaller buffers (the
digests' and HMACs') is a percent of a short message's time. -/
def loopMin : Nat := 64

/-- One pass of `wipeL`'s loop: `ecx` 64 bytes lower, the 64 bytes at
`ecx + off` zeroed, and ZF set if `ecx` has reached `esp`. -/
def loopBody (off : Nat) : List Instr :=
  [.alu .sub .ecx (.imm 64), .movdquStore ⟨.ecx, off⟩ .xmm0, .movdquStore ⟨.ecx, off + 16⟩ .xmm0,
   .movdquStore ⟨.ecx, off + 32⟩ .xmm0, .movdquStore ⟨.ecx, off + 48⟩ .xmm0, .alu .cmp .ecx (.reg .esp)]

/-- What `wipeL` runs before its loop: `xmm0` and `ecx` zeroed, the
granules above the `64 (words / 16)` bytes the loop zeroes and the
doublewords left over stored as `wipe` stores them, and `ecx` at
`esp + 64 (words / 16)`, where the loop starts. -/
def wipeHead (off words : Nat) : List Instr :=
  .xop (.bin .pxor .xmm0 .xmm0) :: .mov .ecx (.imm 0) ::
    (wipeStores16 (off + 64 * (words / 16)) (words / 4 % 4) ++ wipeStores (off + 16 * (words / 4)) (words % 4) ++
      [.mov .ecx (.reg .esp), .alu .add .ecx (.imm (BitVec.ofNat 32 (64 * (words / 16))))])

/-- Zeroes the `words` doublewords at `esp + off`, as `wipe` does, but those
of at least `loopMin` granules (and fewer than `2 ^ 20` doublewords, so that
`ecx` never wraps) by a loop of 64 bytes a pass, from the top down
(`loopBody`), all but the top `words / 4 % 4` granules and the doublewords
left over, which it zeroes first; it leaves `ecx` zero. -/
def wipeL (off words : Nat) : Prog isa :=
  if loopMin ≤ words / 4 ∧ words < 2 ^ 20 then
    .seq (.block (wipeHead off words)) (.seq (.loop (.block (loopBody off)) .ne) (.block [.mov .ecx (.imm 0)]))
  else .block (wipe off words)

/-- The stores of `wipeL`'s loop from `ecx = esp + 64 q`, unrolled in its
order: for `j` from `q - 1` down to `0`, the 64 bytes at `esp + off + 64 j`. -/
def passesR (off : Nat) : Nat → List Instr
  | 0 => []
  | j + 1 => [.movdquStore ⟨.esp, off + 64 * j⟩ .xmm0, .movdquStore ⟨.esp, off + 64 * j + 16⟩ .xmm0,
      .movdquStore ⟨.esp, off + 64 * j + 32⟩ .xmm0, .movdquStore ⟨.esp, off + 64 * j + 48⟩ .xmm0] ++ passesR off j

/-- What the residue analysis sees in place of `wipeL off words`, which it
cannot follow through `ecx`: the same stores, in the same order, from `esp`,
then `ecx` and the flags as the loop leaves them (`cmp ecx, esp` of equal
values, then `ecx` zero). It is never emitted:
`Proof/Framework/X86/ScrubSelWiped.lean` shows that a run of `wipeL` ends
where a run of it does. -/
def wipeR (off words : Nat) : List Instr :=
  if loopMin ≤ words / 4 ∧ words < 2 ^ 20 then
    .xop (.bin .pxor .xmm0 .xmm0) :: .mov .ecx (.imm 0) ::
      (wipeStores16 (off + 64 * (words / 16)) (words / 4 % 4) ++ wipeStores (off + 16 * (words / 4)) (words % 4) ++
        (passesR off (words / 16) ++ [.mov .ecx (.reg .esp), .alu .cmp .ecx (.reg .esp), .mov .ecx (.imm 0)]))
  else wipe off words

/-- `withStackScratchWiped`, its wipe as the residue analysis sees it
(`wipeR`). -/
def withStackScratchWipedR (bytes n words : Nat) (c : Prog isa) : Prog isa :=
  withStackScratch bytes n (.seq c (.block (wipeR (8 + 4 * n) words)))

/-- `withStackScratch`, zeroing the first `words` doublewords of the buffer
(at `esp + 8 + 4n`) after the code (`wipeL`). -/
def withStackScratchWiped (bytes n words : Nat) (c : Prog isa) : Prog isa :=
  withStackScratch bytes n (.seq c (wipeL (8 + 4 * n) words))

end VG.Impl.StackScratch.X86
