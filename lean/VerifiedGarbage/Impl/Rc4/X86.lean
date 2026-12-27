module

public import VerifiedGarbage.TCB.X86.Isa
public import VerifiedGarbage.Impl.StackScratch.X86
public import VerifiedGarbage.Impl.Scrub.X86

/-!
# RC4 on baseline x86 (32-bit)

As on x86-64 (`Impl/Rc4/X86_64.lean`), with the 256-byte table at `edi`
visited as 64 doublewords: a secret-indexed lookup keeps, with masks made by
`sub` and `sbb`, the doubleword that holds the byte and then the byte of it;
a secret-indexed replacement stores every doubleword back, XORed with a
masked difference that is nonzero only in the selected byte. Only the
doubleword addresses, the PRGA index `i`, the key offset, the pointers and
the lengths are public.

Every argument is on the stack (cdecl), and no stack is used below them:
our caller's `ebx`, `esi`, `edi` and `ebp` are saved in the first 16 bytes
of `scratch` (the stream function keeps `j` at `scratch[16]` during the
keystream lookup) and restored from it at the end. Registers: the table at `edi`, the public index `i` in `esi`, the
secret index of a lookup or replacement in `ebx`, its result in `eax`;
`ecx` and `edx` are scratch; `ebp` is not written. Both functions keep `j`
in `ebx`, and a public count at `scratch[44]` (`oCnt`): initialization the
key offset, the stream function the count of bytes done, which it reads
before it writes the data byte and stores after, so that the analysis of
constant time still knows it public. Both read the other arguments from the
stack.
-/

@[expose] public section

namespace VG.Impl.Rc4.X86

open VG.X86

/-- `[base + offset]`. -/
def at_ (base : Reg) (offset : Nat) : MemOp := { base, disp := offset }

/-- An immediate. -/
def imm (n : Nat) : Src := .imm (BitVec.ofNat 32 n)

/-- The offset in `scratch` of the key offset or the count of bytes done. -/
def oCnt : Nat := 44

/-- `edx` := all ones if `ebx XOR 4k < 4` (byte `ebx` is in doubleword `k`), else 0. -/
def rowMask (k : Nat) : List Instr :=
  [.mov .edx (.reg .ebx), .alu .xor .edx (imm (4 * k)), .alu .sub .edx (imm 4),
   .alu .sbb .edx (.reg .edx)]

/-- `edx` := all ones if `ebx AND 3 = j`, else 0. -/
def laneMask (j : Nat) : List Instr :=
  [.mov .edx (.reg .ebx), .alu .and .edx (imm 3), .alu .xor .edx (imm j),
   .alu .sub .edx (imm 1), .alu .sbb .edx (.reg .edx)]

/-- Keep doubleword `k` in `ecx` if it holds byte `ebx`. -/
def gatherStep (k : Nat) : List Instr :=
  rowMask k ++ ([.alu .and .edx (.mem (at_ .edi (4 * k))), .alu .or .ecx (.reg .edx)] : List Instr)

/-- Keep byte `j` of the doubleword in `ecx` (shifted down by `8j` so far) in
`eax` if it is byte `ebx`. -/
def pickStep (j : Nat) : List Instr :=
  laneMask j ++ ([.alu .and .edx (.reg .ecx), .alu .or .eax (.reg .edx), .shift .shr .ecx 8] :
    List Instr)

/-- The byte of the table at `edi` indexed by the low byte `ebx`, into `eax`.
Clobbers `ecx`, `edx` and the flags. -/
def lookup : List Instr :=
  ([.mov .ecx (imm 0)] : List Instr) ++ (List.range 64).flatMap gatherStep ++
    ([.mov .eax (imm 0)] : List Instr) ++ (List.range 4).flatMap pickStep ++
    ([.alu .and .eax (imm 255)] : List Instr)

/-- Shift the difference in `ecx` up a byte and add the byte in `eax` if `j`
is the lane of `ebx`. -/
def spreadStep (j : Nat) : List Instr :=
  laneMask j ++ ([.alu .and .edx (.reg .eax), .shift .ror .ecx 24, .alu .or .ecx (.reg .edx)] :
    List Instr)

/-- XOR doubleword `k` with the difference in `ecx` if it holds byte `ebx`,
and store it back. -/
def scatterStep (k : Nat) : List Instr :=
  rowMask k ++ ([.alu .and .edx (.reg .ecx), .alu .xor .edx (.mem (at_ .edi (4 * k))),
    .store (at_ .edi (4 * k)) .edx] : List Instr)

/-- The lanes 3 down to 0. -/
def lanesDown : List Nat := [3, 2, 1, 0]

/-- `edx` := the byte at the public index `esi` of the table. -/
def loadI : List Instr := [.mov .edx (.reg .edi), .alu .add .edx (.reg .esi), .movzx8 .edx (at_ .edx 0)]

/-- Replace the byte of the table at `edi` indexed by the low byte of `ebx`
with the byte at the public index `esi`, returning its original value in
`eax`. Clobbers `ecx`, `edx` and the flags. -/
def replace : List Instr :=
  lookup ++ loadI ++ ([.alu .xor .eax (.reg .edx), .mov .ecx (imm 0)] : List Instr) ++
    lanesDown.flatMap spreadStep ++ loadI ++ ([.alu .xor .eax (.reg .edx)] : List Instr) ++
    (List.range 64).flatMap scatterStep

/-! ## Our caller's registers -/

/-- Save our caller's `ebx`, `esi`, `edi` and `ebp` at the start of `scratch`
(the fourth argument), through `ecx`. -/
def save : List Instr :=
  [.mov .ecx (.mem (at_ .esp 16)), .store (at_ .ecx 0) .ebx, .store (at_ .ecx 4) .esi,
   .store (at_ .ecx 8) .edi, .store (at_ .ecx 12) .ebp]

/-- Restore them, through `ecx`. -/
def restore : List Instr :=
  [.mov .ecx (.mem (at_ .esp 16)), .mov .ebx (.mem (at_ .ecx 0)), .mov .esi (.mem (at_ .ecx 4)),
   .mov .edi (.mem (at_ .ecx 8)), .mov .ebp (.mem (at_ .ecx 12))]

/-! ## Initialization: `vg_rc4_init(key, key_len, ctx, scratch)` -/

/-- Store the identity permutation, a byte at a time. -/
def identityStep : List Instr :=
  [.mov .edx (.reg .edi), .alu .add .edx (.reg .esi), .mov .eax (.reg .esi),
   .store8 (at_ .edx 0) .al, .alu .add .esi (imm 1), .alu .cmp .esi (imm 256)]

/-- `j += S[i] + key[off]`, with the key offset `off` read from
`scratch[44]`. -/
def scheduleHead : List Instr :=
  loadI ++ ([.alu .add .ebx (.reg .edx), .mov .ecx (.mem (at_ .esp 16)), .mov .ecx (.mem (at_ .ecx oCnt)),
    .mov .edx (.mem (at_ .esp 4)), .alu .add .edx (.reg .ecx),
    .movzx8 .edx (at_ .edx 0), .alu .add .ebx (.reg .edx), .alu .and .ebx (imm 255)] : List Instr)

/-- `S[i]` stored, and the next key offset to `scratch[44]` (0 at the key
length, without a branch: `edx` is zeroed after the comparison, so that the
mask `sbb` makes of it is visibly public). The key offset is read before
`S[i]` is stored and stored after it: a store of a secret at an address the
analysis of constant time does not know forgets what it knows of memory.
The arguments are loaded into a register before they are compared: the
analysis follows public values in memory only through `mov`. -/
def nextOff : List Instr :=
  [.mov .ecx (.mem (at_ .esp 16)), .mov .ecx (.mem (at_ .ecx oCnt)),
   .mov .edx (.reg .edi), .alu .add .edx (.reg .esi), .store8 (at_ .edx 0) .al,
   .alu .add .ecx (imm 1), .mov .edx (.mem (at_ .esp 8)), .alu .cmp .ecx (.reg .edx),
   .mov .edx (imm 0), .alu .sbb .edx (.reg .edx), .alu .and .ecx (.reg .edx),
   .mov .edx (.mem (at_ .esp 16)), .store (at_ .edx oCnt) .ecx]

/-- `j += S[i] + key[off]`, the swap, the next key offset, and `i`. -/
def scheduleStep : List Instr :=
  scheduleHead ++ replace ++ nextOff ++ ([.alu .add .esi (imm 1), .alu .cmp .esi (imm 256)] : List Instr)

/-- Key scheduling after the key-length check. -/
def initValid : Prog isa :=
  .seq (.block (save ++ ([.mov .edi (.mem (at_ .esp 12)), .mov .esi (imm 0)] : List Instr)))
    (.seq (.loop (.block identityStep) .ne)
      (.seq (.block [.mov .esi (imm 0), .mov .ebx (imm 0), .mov .ecx (.mem (at_ .esp 16)),
          .store (at_ .ecx oCnt) .ebx])
        (.seq (.loop (.block scheduleStep) .ne)
          (.block (([.mov .eax (imm 0), .store8 (at_ .edi 256) .al, .store8 (at_ .edi 257) .al] :
            List Instr) ++ restore)))))

/-- Checked key scheduling: CF is set by `key_len - 1 < 256`; invalid
lengths return 1, valid lengths 0. -/
def init : Prog isa :=
  .seq (.block [.mov .eax (.mem (at_ .esp 8)), .alu .sub .eax (imm 1), .alu .cmp .eax (imm 256)])
    (.ite .ae (.block [.mov .eax (imm 1)]) initValid)

/-! ## The stream function: `vg_rc4_apply(ctx, data, len, scratch)` -/

/-- The PRGA index `i` to `eax`, and the length tested. -/
def entry : List Instr :=
  [.mov .edx (.mem (at_ .esp 4)), .movzx8 .eax (at_ .edx 256), .mov .ecx (.mem (at_ .esp 12)),
   .alu .test .ecx (.reg .ecx)]

/-- The table to `edi`, the PRGA indices to `esi` and `ebx`, and no bytes
done at `scratch[44]`. -/
def start : List Instr :=
  [.mov .esi (.reg .eax), .mov .edi (.mem (at_ .esp 4)), .movzx8 .ebx (at_ .edi 257),
   .mov .ecx (.mem (at_ .esp 16)), .mov .edx (imm 0), .store (at_ .ecx oCnt) .edx]

/-- The data byte at the count of bytes done (`scratch[44]`) exclusive-ored
with `eax`, the count incremented and compared with the length, and `j`
back to `ebx` from `scratch[16]`. The count is stored after the data byte:
a store to data forgets what the analysis of constant time knows of memory. -/
def xorData : List Instr :=
  [.mov .ecx (.mem (at_ .esp 16)), .mov .ebx (.mem (at_ .ecx oCnt)),
   .mov .edx (.mem (at_ .esp 8)), .alu .add .edx (.reg .ebx), .movzx8 .ecx (at_ .edx 0),
   .alu .xor .ecx (.reg .eax), .store8 (at_ .edx 0) .cl,
   .alu .add .ebx (imm 1), .mov .edx (.mem (at_ .esp 16)), .store (at_ .edx oCnt) .ebx,
   .mov .ecx (.mem (at_ .esp 12)), .alu .cmp .ebx (.reg .ecx), .mov .ebx (.mem (at_ .edx 16))]

/-- `S[i] := S[j]` (`eax`; the address in `esi`, restored after), the index
of the keystream byte, `S[i] + S[j]`, to `ebx`, and `j` to `scratch[16]`.
The count of bytes done is held in `ecx` while `S[i]` is stored, and stored
again after it. -/
def swapI : List Instr :=
  [.mov .ecx (.mem (at_ .esp 16)), .mov .ecx (.mem (at_ .ecx oCnt)),
   .alu .add .esi (.reg .edi), .store8 (at_ .esi 0) .al, .alu .sub .esi (.reg .edi),
   .alu .add .eax (.reg .edx), .alu .and .eax (imm 255),
   .mov .edx (.mem (at_ .esp 16)), .store (at_ .edx oCnt) .ecx, .store (at_ .edx 16) .ebx,
   .mov .ebx (.reg .eax)]

/-- One PRGA step: `i += 1`, `j += S[i]`, the swap, then the keystream byte
`S[S[i] + S[j]]` (with `j` kept in `scratch[16]` meanwhile) XORed into data
byte `scratch[44]` (`xorData`). -/
def applyStep : List Instr :=
  ([.alu .add .esi (imm 1), .alu .and .esi (imm 255)] : List Instr) ++ loadI ++
    ([.alu .add .ebx (.reg .edx), .alu .and .ebx (imm 255)] : List Instr) ++ replace ++ loadI ++
    swapI ++ lookup ++ xorData

/-- Store the PRGA indices back. -/
def finish : List Instr :=
  [.mov .eax (.reg .esi), .store8 (at_ .edi 256) .al, .mov .eax (.reg .ebx),
   .store8 (at_ .edi 257) .al]

/-- Streaming XOR, preserving the permutation and both PRGA indices. `i`
is loaded first, while only caller-saved registers are written: the
function may leak it. -/
def apply : Prog isa :=
  .seq (.block entry)
    (.ite .e (.block [])
      (.seq (.block (save ++ start))
        (.seq (.loop (.block applyStep) .ne) (.block (finish ++ restore)))))

end VG.Impl.Rc4.X86

/-! ## The functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86.scrubAll rb W`, or
`Impl.Scrub.X86.scrub rb` for code without a frame or calls): the `W` bytes
of stack below `esp` that its contract reserves zeroed, and the registers
a callee may change cleared but the `rb` bits of the result, so that it
returns without secret residue. -/

namespace VG.Impl.Rc4.X86.Fn

open VG.X86

/-- `Spec.Rc4.initApi`'s function as emitted. -/
def init : Prog isa :=
  Impl.Scrub.X86.scrubAll 32 84 (Impl.StackScratch.X86.withStackScratch 84 3 Impl.Rc4.X86.init)

/-- `Spec.Rc4.applyApi`'s function as emitted. -/
def apply : Prog isa :=
  Impl.Scrub.X86.scrubAll 0 84 (Impl.StackScratch.X86.withStackScratch 84 3 Impl.Rc4.X86.apply)

end VG.Impl.Rc4.X86.Fn
