module

public import VerifiedGarbage.Spec.Sha1
public import VerifiedGarbage.TCB.X86.Isa

/-!
# SHA-1 compression function: x86 (32-bit) implementation

`vg_sha1_compress(state, blocks, n, scratch)`, cdecl: the arguments are at
`[esp + 4]`, `[esp + 8]`, `[esp + 12]` and `[esp + 16]`.

The same structure as the x86-64 implementation, with fewer registers, and
without `ebp`:
* `esi` points to the scratch buffer and `edi` is the one temporary, which
  leaves four registers, `eax`, `ebx`, `ecx` and `edx`, for the working
  variables. Each round's `a`, `b` and `c` are in three of them, and its `d`
  and `e` in `scratch[64..72)`: `d` is only read, as an operand of `fₜ`, and
  `e` only added once. The round computes `Wₜ` in the fourth register, adds
  `e` and the rest of the sum into it, and that register holds the new `a`;
  `c`, the new `d`, is stored over `e`. In round `t`, variable `k < 3` is in
  `var t k`, the sum in `var t 3`, and `d` and `e` at `dOff t` and `eOff t`.
* The message schedule is a 16-word window in `scratch[0..64)`; the block
  pointer and the count of blocks left are kept in `scratch[84..92)`, and the
  state pointer is read from its argument slot when needed.
* Each round adds `Wₜ`, `e`, `fₜ(b, c, d)` (as one or two terms), `ROTL⁵(a)`
  and `Kₜ`: the same sum as the specification's, in another order.
  `Maj(b, c, d)` is the sum of the disjoint `b ∧ c` and `(b ⊕ c) ∧ d`, so it
  needs no second temporary.
* `ebx`, `esi` and `edi` are saved in `scratch[72..84)` and restored on exit.
* `esp` and the arguments (the pointers and the block count) are public; no
  address and no branch depends on anything else.
-/

@[expose] public section

namespace VG.Impl.Sha1.X86

open VG.X86
open VG.Spec.Sha1 (K)

/-- The registers holding the working variables `a`, `b`, `c` and the round's sum. -/
def work : List Reg := [.eax, .ebx, .ecx, .edx]

/-- The register holding working variable `k` (`a = 0`, `b = 1`, `c = 2`), or
the sum (`k = 3`), in round `t`. -/
def var (t k : Nat) : Reg := work.getD ((k + 4 - t % 4) % 4) .eax

/-- The temporary. -/
def T : Reg := .edi

/-- The scratch buffer's address. -/
def B : Reg := .esi

def at_ (b : Reg) (d : Nat) : MemOp := { base := b, disp := d }

/-- Where `d` and `e` are kept in round `t`. -/
def dOff (t : Nat) : Nat := 64 + 4 * (t % 2)
def eOff (t : Nat) : Nat := 64 + 4 * ((t + 1) % 2)

/-- `W[i mod 16]` in the scratch buffer. -/
def slot (i : Nat) : MemOp := at_ B (4 * (i % 16))

/-- Where the block pointer and the count of blocks left are kept in the scratch buffer. -/
def bpOff : Nat := 84
def nOff : Nat := 88

/-- Leave `Wₜ` in the sum's register `X` and in its slot. The operations are
in the order of the specification; `ROTL¹` is a rotation right by 31. -/
def scheduleTo (X : Reg) (t : Nat) : List Instr :=
  if t < 16 then [
    .mov X (.mem (at_ B bpOff)),
    .mov X (.mem (at_ X (4 * t))),
    .bswap X,
    .store (slot t) X]
  else [
    -- Wₜ₋₃ ⊕ Wₜ₋₈ ⊕ Wₜ₋₁₄ ⊕ Wₜ₋₁₆
    .mov X (.mem (slot (t + 13))),
    .alu .xor X (.mem (slot (t + 8))),
    .alu .xor X (.mem (slot (t + 2))),
    .alu .xor X (.mem (slot t)),
    .shift .ror X 31,
    .store (slot t) X]

def schedule (t : Nat) : List Instr := scheduleTo (var t 3) t

/-- The logical functions of §4.1.1. -/
inductive Fn | ch | parity | maj
  deriving DecidableEq

/-- The function `fₜ` of round `t`. -/
def fn (t : Nat) : Fn :=
  if t < 20 then .ch else if t < 40 then .parity else if t < 60 then .maj else .parity

/-- `e := e + f(b, c, d)`, through `T`, with `d` in memory. -/
def fcode (f : Fn) (b c : Reg) (d : MemOp) (e : Reg) : List Instr :=
  match f with
  | .ch => -- `Ch(b, c, d)`, as `((c ⊕ d) ∧ b) ⊕ d`
    [.mov T (.reg c), .alu .xor T (.mem d), .alu .and T (.reg b), .alu .xor T (.mem d), .alu .add e (.reg T)]
  | .parity => [.mov T (.reg b), .alu .xor T (.reg c), .alu .xor T (.mem d), .alu .add e (.reg T)]
  | .maj => -- `Maj(b, c, d)`, as `(b ∧ c) + ((b ⊕ c) ∧ d)`
    [.mov T (.reg b), .alu .and T (.reg c), .alu .add e (.reg T),
      .mov T (.reg b), .alu .xor T (.reg c), .alu .and T (.mem d), .alu .add e (.reg T)]

/-- The rest of round `t`: `e := e + ROTL⁵(a) + Kₜ`, and `b` becomes
`ROTL³⁰(b)`. `ROTLⁿ` is a rotation right by `32 - n`. -/
def sum (t : Nat) (a b e : Reg) : List Instr := [
  .mov T (.reg a),
  .shift .ror T 27,
  .alu .add e (.reg T),
  .alu .add e (.imm (K t)),
  .shift .ror b 2]

/-- Round `t`, with `Wₜ` in the sum's register, which becomes `Wₜ + e +
fₜ(b, c, d) + ROTL⁵(a) + Kₜ`, the new `a`; `c`, the new `d`, is stored over
`e`. -/
def round (t : Nat) : List Instr :=
  .alu .add (var t 3) (.mem (at_ B (eOff t))) ::
    (fcode (fn t) (var t 1) (var t 2) (at_ B (dOff t)) (var t 3) ++
    (sum t (var t 0) (var t 1) (var t 3) ++ [.store (at_ B (eOff t)) (var t 2)]))

/-- Rounds `0 … n-1`. -/
def rounds : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (rounds n) (.block (schedule n ++ round n))

/-- The callee-saved registers, and where they are saved (`esi`, the base, last). -/
def saved : List (Reg × Nat) := [(.ebx, 72), (.edi, 80), (.esi, 76)]

/-- Save the callee-saved registers, point `esi` at the scratch buffer, keep
the block pointer and count there, and set ZF if there are no blocks. -/
def prologue : List Instr :=
  ([.mov .eax (.mem (at_ .esp 16))] : List Instr) ++
  saved.map (fun (r, d) => .store (at_ .eax d) r) ++
  ([.mov B (.reg .eax),
   .mov .ecx (.mem (at_ .esp 8)), .store (at_ B bpOff) .ecx,
   .mov .ecx (.mem (at_ .esp 12)), .store (at_ B nOff) .ecx,
   .alu .test .ecx (.reg .ecx)] : List Instr)

/-- Restore the callee-saved registers (`esi`, the base, last). -/
def epilogue : List Instr := saved.map fun (r, d) => .mov r (.mem (at_ B d))

/-- Load the hash value: `a`, `b` and `c` into their registers, `d` and `e`
into their words (`80 % 4 = 0` and `80 % 2 = 0`, so the variables are in the
same places after the 80 rounds). -/
def load : List Instr := [
  .mov T (.mem (at_ .esp 4)),
  .mov .eax (.mem (at_ T 0)), .mov .ebx (.mem (at_ T 4)), .mov .ecx (.mem (at_ T 8)),
  .mov .edx (.mem (at_ T 12)), .store (at_ B 64) .edx,
  .mov .edx (.mem (at_ T 16)), .store (at_ B 68) .edx]

/-- Add the working variables into the hash value. -/
def update : List Instr := [
  .mov T (.mem (at_ .esp 4)),
  .alu .add .eax (.mem (at_ T 0)), .alu .add .ebx (.mem (at_ T 4)), .alu .add .ecx (.mem (at_ T 8)),
  .mov .edx (.mem (at_ B 64)), .alu .add .edx (.mem (at_ T 12)),
  .store (at_ T 0) .eax, .store (at_ T 4) .ebx, .store (at_ T 8) .ecx, .store (at_ T 12) .edx,
  .mov .edx (.mem (at_ B 68)), .alu .add .edx (.mem (at_ T 16)), .store (at_ T 16) .edx]

/-- Advance to the next block and decrement the count (setting ZF when it hits 0). -/
def advance : List Instr :=
  [.mov .eax (.mem (at_ B bpOff)), .alu .add .eax (.imm 64), .store (at_ B bpOff) .eax,
   .mov .eax (.mem (at_ B nOff)), .alu .sub .eax (.imm 1), .store (at_ B nOff) .eax]

/-- One block. -/
def body : Prog isa := .seq (.block load) (.seq (rounds 80) (.block (update ++ advance)))

def compress : Prog isa :=
  .seq (.block prologue) (.seq (.ite .e (.block []) (.loop body .ne)) (.block epilogue))

end VG.Impl.Sha1.X86
