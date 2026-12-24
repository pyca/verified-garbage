module

public import VerifiedGarbage.Impl.Argon2.X86_64.InitialBody
public import VerifiedGarbage.Impl.Argon2.X86_64.Parameters

/-! The complete System V entry point, including u32 argument normalization. -/

@[expose] public section

namespace VG.Impl.Argon2.X86_64.Derive

variable [Compressor] [Caller]

open VG VG.X86_64
open VG.Impl.Argon2.X86_64.HPrime (at_)

/-- The registers the entry pushes, one frame each: the callee-saved ones but
`rbp`, which no code here writes, and `r11` in its place, which keeps the
frame's layout. -/
def saved : List Reg := [.rbx, .r11, .r12, .r13, .r14, .r15]

def normalize (offset : Nat) : List Instr :=
  [.mov .rax (.mem (at_ .rsp offset)), .mov32 .rax (.reg .rax), .store (at_ .rsp offset) .rax]

def setup : List Instr :=
  [.mov32 .rdi (.reg .rdi), .mov32 .r9 (.reg .r9),
    .store (at_ .rsp 72) .r9, .store (at_ .rsp 80) .r8,
    .store (at_ .rsp 88) .rcx, .store (at_ .rsp 96) .rdx,
    .store (at_ .rsp 104) .rsi, .store (at_ .rsp 112) .rdi,
    .mov .rbx (.mem (at_ .rsp 248))]

def normalizeArgs : List Nat → Prog isa
  | [] => .block []
  | [d] => .block (normalize d)
  | d :: e :: ds => .seq (.block (normalize d)) (normalizeArgs (e :: ds))

def prepareLocal : Prog isa := .seq (.block setup) (normalizeArgs [176, 184, 192])

/-- Copy the twelve read-only caller stack arguments into private slots.
The original stack pointer is 320 bytes above this local frame. -/
def copyArg (j : Nat) : List Instr :=
  [.mov .rax (.mem (at_ .rsp (328 + 8 * j))), .store (at_ .rsp (176 + 8 * j)) .rax]

def copyArgs : List Instr := (List.range 12).flatMap copyArg

def prepare : Prog isa := .seq (.block copyArgs) prepareLocal

/-- One nested frame per saved register restores every register separately.
The inner thirty-four words reserve the 272-byte private argument/hash frame. -/
def frame (body : Prog isa) : List Reg → Prog isa
  | [] => .frame (.push (List.replicate 34 .rax)) body (.pop .rax 34)
  | r :: rs => .frame (.push [r]) (frame body rs) (.pop r 1)

def body (name : String) (hash : HPrime.Hash) : Prog isa :=
  .seq prepare (.seq Parameters.code (InitialBody.code name hash))

def code (name : String) (hash : HPrime.Hash) : Prog isa := frame (body name hash) saved

end VG.Impl.Argon2.X86_64.Derive
