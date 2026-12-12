module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Selectors (x86-64)

A *selector* (`TCB/Code.lean`, "Tail jumps and selectors") is what a call
makes a direct call of in place of an indirect call: a function that compares
the address its caller leaves in `r11` with the address of each of its
candidates in turn, formed in `r10` (`lea r10, [rip + f]; cmp r11, r10`), and
leaves by a tail jump (`jmp f`, `Code.tail`) to the first that is equal, or to
the last, which it does not compare. It writes `r10` and the flags alone, and
pushes nothing: the candidate returns to the selector's caller.

`code reach fs` is the selector of the candidates `fs` (names and code, in
the order of the interface's variant list, `Proof/Variants/<Iface>/<Target>.lean`),
of which a call may reach the `j`-th where `reach j`: the tail jumps to the
others are ones the model does not take (`Instr.jmpSym`), and only those a
call may reach count toward its caller's CPU features. Every call of a
selector prints the same, whatever `reach` is, as the emitter requires of
every call of a function (`Rust.checkCalls`). A call site leaves the address
in `r11` (`mov r11, [m]` or `lea r11, [rip + f]`) and calls the selector
(`call`). `Proof/Framework/X86_64/Select.lean` proves that such a call runs
as the call of the candidate whose address is in `r11`.
-/

@[expose] public section

namespace VG.Impl.Select.X86_64

open VG.X86_64

/-- `lea r10, [rip + f]; cmp r11, r10`: compares `r11` with the address of `f`. -/
def cmpAddr (f : String) : List Instr := [.leaSym .r10 f, .alu .cmp .r11 (.reg .r10)]

/-- The selector of the candidates `fs`, the first of which is candidate `j`:
a tail jump to each in turn where `r11` holds its address, and to the last
otherwise. The model takes the jump to candidate `i` where `reach i`. -/
def codeAt (reach : Nat → Bool) (j : Nat) : List (String × Prog isa) → Prog isa
  | [] => .block []
  | [(f, c)] => Code.tail (.jmpSym f (reach j)) c
  | (f, c) :: fs =>
    .seq (.block (cmpAddr f)) (.ite .e (Code.tail (.jmpSym f (reach j)) c) (codeAt reach (j + 1) fs))

/-- The selector of the candidates `fs`, which a call may leave by the jump to
candidate `i` where `reach i`. -/
abbrev code (reach : Nat → Bool) (fs : List (String × Prog isa)) : Prog isa := codeAt reach 0 fs

/-- A call of the selector `sel` of the candidates `fs` that reaches candidate
`k` alone: the code of a call through a selector of the address in `r11`,
where it is candidate `k`'s. -/
abbrev call (sel : String) (k : Nat) (fs : List (String × Prog isa)) : Prog isa :=
  .call sel (code (· == k) fs)

/-- The comparisons the selector of the candidates `fs` makes before its
jump to candidate `k`. -/
def prefixAt : List (String × Prog isa) → Nat → List Instr
  | [], _ | [_], _ => []
  | (f, _) :: _ :: _, 0 => cmpAddr f
  | (f, _) :: g :: gs, k + 1 => cmpAddr f ++ prefixAt (g :: gs) k

/-- The code a call of candidate `k` of `fs`, `n`, through a selector runs
from the call on: the address of `n` in `r11` (`lea r11, [rip + n]`), the
selector's comparisons, and then `n`'s code `c`. A proof of code that calls
`n` with this code in place of `c` (code that is never emitted) is one of the
call through the selector (`Proof/Framework/X86_64/Select.lean`), which runs
through the same states. -/
def prefixed (n : String) (fs : List (String × Prog isa)) (k : Nat) (c : Prog isa) : Prog isa :=
  .seq (.block (.leaSym .r11 n :: prefixAt fs k)) c

end VG.Impl.Select.X86_64
