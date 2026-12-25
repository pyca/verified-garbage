module

public import VerifiedGarbage.Impl.ForwardCall.X86_64

/-!
# A call that forwards a function's stack arguments and the addresses of functions (x86-64)

`forwardS bytes m fns name body` is `forward bytes m name body` that also
stores the addresses of the functions `fns` in the frame's words above the
copies of the `m` stack arguments: the callee, which calls them indirectly
through those words (`call qword ptr [rsp + disp]`), finds them there, just
above its stack arguments. It passes them through `rax`, as the copies.
-/

@[expose] public section

namespace VG.Impl.ForwardCall.X86_64

open VG.X86_64

/-- `lea r11, [rip + n]`, then `c`: the code a proof runs in place of the code
`c` of a function `n` that a caller calls through a slot by `r11`
(`mov r11, [rsp + d]; call r11`, `Proof/Framework/X86_64/SlotCalls.lean`,
`Slotted.slotR`), which reaches `c` with the address of `n` in `r11`. Never
emitted. -/
def leaCall (n : String) (c : Prog isa) : Prog isa := .seq (.block [.leaSym .r11 n]) c

/-- `lea rax, [rip + n]; mov [rsp + 8j], rax`: the address of the function
`n` into word `j` of this frame. -/
def storeAddr (j : Nat) (n : String) : List Instr :=
  [.leaSym .rax n, .store { base := .rsp, disp := ((8 * j : Nat) : Int) } .rax]

/-- The addresses of the functions `fns` into the words of this frame from
word `j` up. -/
def storeAddrs : Nat → List String → List Instr
  | _, [] => []
  | j, n :: ns => storeAddr j n ++ storeAddrs (j + 1) ns

/-- A call of `name`, whose code is `body`, with this function's `m` stack
arguments copied into a frame of `bytes` bytes, and above them the addresses
of `fns`. -/
def forwardS (bytes m : Nat) (fns : List String) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.subRsp bytes) (.seq (.block (copies bytes m ++ storeAddrs m fns)) (.call name body)) (.addRsp bytes)

/-- `forwardS`, for a function whose stack arguments sit `g` bytes higher
than where its caller left them as seen from its own stack (in Go's frame
record, `goFramed`, 16): it copies them from `g` bytes higher (`forwardG`). -/
def forwardSG (bytes g m : Nat) (fns : List String) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.subRsp bytes) (.seq (.block (copies (bytes + g) m ++ storeAddrs m fns)) (.call name body)) (.addRsp bytes)

/-- A call of `name`, whose code is `body`, whose arguments are all in
registers, with the addresses of `fns` in the words of a frame of `bytes`
bytes from word `j` up. -/
def forwardAt (bytes j : Nat) (fns : List String) (name : String) (body : Prog isa) : Prog isa :=
  .frame (.subRsp bytes) (.seq (.block (storeAddrs j fns)) (.call name body)) (.addRsp bytes)

end VG.Impl.ForwardCall.X86_64
