module

public import VerifiedGarbage.TCB.Print

/-!
# Unwind information

**Trusted.** A stack walk that starts inside a function (a sampling
profiler's, a debugger's, a crash reporter's) finds the function's caller by
the function's unwind information: for each instruction, where the
*canonical frame address* (CFA, the stack pointer before the call
instruction) is, where the return address is, and where each callee-saved
register's value on entry is (DWARF, "Call Frame Information"). The emitter
writes it as assembler directives (`.cfi_*`, `Unwind.function`), for a
target whose driver gives it the target's `Unwind.Target`: the data of the
rules (`Spec`) with a proof that they hold (`Sound`), at every point of every
run of the code. So the directives are as proven as the code: what is
trusted is the meaning of `Sound`, below, and that the printer writes it
(`function`).

## The points of a run

`Runs M c s ctx s'`: running `c` from `s` reaches a point of its own code,
between two of its machine instructions, in the state `s'`, inside the frames
`ctx` that `c` pushed there and has not popped (innermost first). The points
are the start of every piece of code (`start`: the first instruction of a
block, a frame's push, an `ite`'s or a loop's branch, a call), the point after
each instruction of a block (`block`), and the end of every piece of code
that ran (`done`: a frame's pop follows the end of its body, the return the
end of the function). A call is one point before it and one after: the called
function's instructions are its own, with unwind information of their own.
`Enters M c s b s₁` says where those start: running `c` from `s` calls the
code `b`, entered in the state `s₁`.

What `Runs` does not reach is inside an instruction of the model that the
printer writes as more than one machine instruction. The printer writes no
such instruction that moves the stack pointer but the push and pop of a frame,
for which `function` writes the CFA after each machine instruction. Each
line of a frame's pop moves the stack pointer by an equal share of the frame:
on x86-64, one `pop r64` (8 bytes, SDM Vol. 2, "POP") per register, or one
`add rsp, n`. The target says how far each line of a frame's push has moved
it (`Spec.pushTaken`, unproven, as the shares are): on x86-64, one `push r64`
(8 bytes, "PUSH") per register, or the `sub rsp, n` of each step of a large
frame, each followed by its probe (`test`), which does not move it. But the push of a frame whose size is in a register (`Spec.chain`), a loop
that moves the stack pointer a page at a time: the target says what the CFA
is after each of its machine instructions (`Spec.chainPush`, unproven, as
the shares are), from the registers that hold the stack pointer before it.

## What is proven

`Sound u`: from an entry state that satisfies `u.entryOk` (on x86-64: the
writable regions are apart from the return address and the stack the code
uses), at every point,

* the stack pointer on entry is the one at the point plus the bytes of the
  frames around it (`Spec.cfa`), but for a frame that stores a back chain
  (`Spec.chain`, a frame whose size is in a register), whose push stored the
  stack pointer before it at the one it left: the stack pointer outside it
  is the 8 bytes there. So the CFA is the stack pointer plus `u.callBytes`
  plus the bytes of the frames around the point, or, inside a frame that
  stores a back chain, the back chain (the 8 bytes above the stack pointer
  by the frames inside it) plus `u.callBytes` plus the bytes of the frames
  around that one: the stack pointer on entry plus the bytes the call
  instruction stored, as the directives say (`ruleLine`: through the back
  chain, a DWARF expression, DWARF 5 §6.4.2.2, `DW_CFA_def_cfa_expression`,
  which both libunwinds evaluate);
* the return address, the `u.callBytes` bytes the call stored at the stack
  pointer on entry (`u.load8`), is unchanged;
* every callee-saved register (`u.saved`) that the code preserves
  (`Spec.preserves`: every instruction of the code, or of what it calls,
  that may write it runs inside a frame whose push saves it, `u.saves`)
  holds its value on entry in the slot of the outermost such frame around
  the point (`Spec.savedIn`), and outside them in the register itself: the
  directives say where (`.cfi_offset` after the frame's push of it,
  `.cfi_same_value` after its pop: the rule it had in the caller, "same
  value"), and say of every other callee-saved register that its value is
  not known (`.cfi_undefined`), in a function called from outside the
  library: an internal function, which only the library's verified code
  calls, says nothing of it, which a walk reads as "same value", an
  unproven value (see `function`);

and every function the code calls is entered in a state that satisfies
`u.entryOk` for its code (`Enters`), so that its own unwind information holds
too. The emitter writes them only for code that satisfies `u.codeOk` (on
x86-64, that no instruction but a frame's push and pop writes the stack
pointer), and checks that removing them from a function's lines gives
`Printer.function`'s (`checkUnwind`, `TCB/Rust.lean`).

A frame saves registers by pushing them, the first at the stack pointer less
`u.callBytes`, each in the `u.callBytes` bytes below the one before (the
target's push instruction, of a register as wide as an address): so the
`k`-th (from 0) of a frame around which the frames take `d` bytes is at the
CFA less `u.callBytes + d + u.callBytes * (k + 1)`.

This describes the return address at a fixed distance from the CFA, so it is
for a target whose call instruction stores it on the stack (x86-64): a target
that keeps it in a register needs a rule for it (`Spec` would gain one).
-/

@[expose] public section

namespace VG.Unwind

variable (M : ISA)

/-- Running the code from a state reaches a point of its own code in a state,
inside the frames (innermost first) it pushed and has not popped: see the
module docs. -/
inductive Runs : Prog M → M.State → List M.Instr → M.State → Prop
  | start {c s} : Runs c s [] s
  | done {c s t s'} : Exec M c s t s' → Runs c s [] s'
  | block {is s s' t} (k : Nat) : execBlock M (is.take k) s = some (s', t) →
      Runs (.block is) s [] s'
  | seqL {c₁ c₂ s ctx s'} : Runs c₁ s ctx s' → Runs (.seq c₁ c₂) s ctx s'
  | seqR {c₁ c₂ s s₁ t ctx s'} : Exec M c₁ s t s₁ → Runs c₂ s₁ ctx s' →
      Runs (.seq c₁ c₂) s ctx s'
  | iteT {c th el s ctx s'} : M.eval c s = some true → Runs th s ctx s' →
      Runs (.ite c th el) s ctx s'
  | iteF {c th el s ctx s'} : M.eval c s = some false → Runs el s ctx s' →
      Runs (.ite c th el) s ctx s'
  | loopBody {body c s ctx s'} : Runs body s ctx s' → Runs (.loop body c) s ctx s'
  | loopNext {body c s s₁ t ctx s'} : Exec M body s t s₁ → M.eval c s₁ = some true →
      Runs (.loop body c) s₁ ctx s' → Runs (.loop body c) s ctx s'
  | frame {i body j s s₁ ctx s'} : M.push i s = some s₁ → Runs body s₁ ctx s' →
      Runs (.frame i body j) s (ctx ++ [i]) s'

/-- Running the code from a state calls the code `b`, which it enters in the
state `s₁`: a call or an indirect call of its own code, as `Exec` runs them. -/
inductive Enters : Prog M → M.State → Prog M → M.State → Prop
  | call {n b s s₁} : M.call s = some s₁ → Enters (.call n b) s b s₁
  | icall {i n b nx s s₁} : M.icall i s = some (M.fnAddr s n) → M.call s = some s₁ →
      Enters (.icall i n b nx) s b s₁
  | icallNext {i n b n' b' nx s b₀ s₁ a} : M.icall i s = some a → a ≠ M.fnAddr s n →
      Enters (.icall i n' b' nx) s b₀ s₁ → Enters (.icall i n b (.icall i n' b' nx)) s b₀ s₁
  | seqL {c₁ c₂ s b s₁} : Enters c₁ s b s₁ → Enters (.seq c₁ c₂) s b s₁
  | seqR {c₁ c₂ s s₂ t b s₁} : Exec M c₁ s t s₂ → Enters c₂ s₂ b s₁ → Enters (.seq c₁ c₂) s b s₁
  | iteT {c th el s b s₁} : M.eval c s = some true → Enters th s b s₁ → Enters (.ite c th el) s b s₁
  | iteF {c th el s b s₁} : M.eval c s = some false → Enters el s b s₁ → Enters (.ite c th el) s b s₁
  | loopBody {body c s b s₁} : Enters body s b s₁ → Enters (.loop body c) s b s₁
  | loopNext {body c s s₂ t b s₁} : Exec M body s t s₂ → M.eval c s₂ = some true →
      Enters (.loop body c) s₂ b s₁ → Enters (.loop body c) s b s₁
  | frame {i body j s s₂ b s₁} : M.push i s = some s₂ → Enters body s₂ b s₁ →
      Enters (.frame i body j) s b s₁

/-- What the rules of a target are made of (see the module docs). -/
structure Spec where
  /-- The bytes the call instruction stores at the stack pointer, the return
  address: the CFA is the stack pointer on entry plus these. -/
  callBytes : Nat
  /-- The bytes the push of a frame takes below the stack pointer
  (`Emitter.frameBytes`). -/
  frameBytes : M.Instr → Nat
  /-- The stack pointer. -/
  sp : M.State → BitVec 64
  /-- The `callBytes` bytes of memory at an address. -/
  load8 : M.State → BitVec 64 → BitVec 64
  /-- The callee-saved registers the rules describe, by DWARF number (other
  than the stack pointer, which the CFA describes). -/
  saved : List Nat
  /-- The value of the register of a DWARF number. -/
  reg : M.State → Nat → BitVec 64
  /-- Whether an instruction may write the register of a DWARF number. -/
  clobbers : M.Instr → Nat → Bool
  /-- The registers, by DWARF number, that the push of a frame saves, in the
  order it pushes them; `[]` for every other instruction. -/
  saves : M.Instr → List Nat
  /-- The code whose rules the emitter writes. -/
  codeOk : Prog M → Bool
  /-- The entry states of the code from which the rules hold. -/
  entryOk : Prog M → M.State → Prop
  /-- Whether the push of a frame stores the stack pointer before it, the
  *back chain*, at the stack pointer it leaves: a frame whose size is in a
  register, of which `frameBytes` gives the most. -/
  chain : M.Instr → Bool
  /-- The DWARF number of the stack pointer. -/
  spNum : Nat
  /-- The DWARF expression of the CFA after the `k`-th (from 1) line of the
  push of a frame that stores a back chain, at the depth `d` of the frames
  around it, if it changes there: `none` keeps the rule before the line.
  Before its first line the CFA is the stack pointer plus `callBytes + d`;
  after its last, `lower` writes the rule through the back chain. -/
  chainPush : M.Instr → Nat → Nat → Option (List Nat)
  /-- The bytes the push of a frame (that stores no back chain) has taken below
  the stack pointer after its `k`-th (from 1) printed line: `frameBytes` after
  its last. Unproven, as the printer's lines are: the target says it from
  what each line it prints for the push does. -/
  pushTaken : M.Instr → Nat → Nat

variable {M}

/-- The bytes the frames `ctx` take below the stack pointer. -/
def Spec.depth (u : Spec M) (ctx : List M.Instr) : Nat := (ctx.map u.frameBytes).sum

/-- The stack pointer outside the frames `ctx` (innermost first) in the state
`s`, where it is `a` inside them: each frame's push moved it by its bytes
(`frameBytes`), or stored it at the stack pointer it left (`chain`, the back
chain). -/
def Spec.cfa (u : Spec M) (s : M.State) : List M.Instr → BitVec 64 → BitVec 64
  | [], a => a
  | i :: is, a => u.cfa s is (if u.chain i then u.load8 s a else a + BitVec.ofNat 64 (u.frameBytes i))

/-- No instruction of `c`, nor of what it calls, may write the register `n`. -/
def Spec.keeps (u : Spec M) (c : Prog M) (n : Nat) : Bool := c.all fun i => !u.clobbers i n

/-- Every instruction of `c`, and of what it calls, that may write the
register `n` runs inside a frame whose push saves `n`. -/
def Spec.preserves (u : Spec M) (n : Nat) : Prog M → Bool
  | .block is => is.all (!u.clobbers · n)
  | .seq a b => u.preserves n a && u.preserves n b
  | .ite _ a b => u.preserves n a && u.preserves n b
  | .loop b _ => u.preserves n b
  | .call _ b => u.preserves n b
  | .frame i b j => (u.saves i).contains n || (!u.clobbers i n && !u.clobbers j n && u.preserves n b)
  | .icall i _ b nx => !u.clobbers i n && u.preserves n b && u.preserves n nx

/-- Some frame of `c`, or of what it calls, saves the register `n`: the only
registers whose rule the code's directives change from the initial one. -/
def Spec.savesSome (u : Spec M) (n : Nat) : Prog M → Bool
  | .block _ => false
  | .seq a b | .ite _ a b => u.savesSome n a || u.savesSome n b
  | .loop b _ | .call _ b => u.savesSome n b
  | .frame i b _ => (u.saves i).contains n || u.savesSome n b
  | .icall _ _ b nx => u.savesSome n b || u.savesSome n nx

/-- The outermost of the frames `ctx` (innermost first) whose push saves the
register `n`, if any: the bytes the frames outside it take, and the place of
`n` among the registers it pushes. -/
def Spec.savedIn (u : Spec M) (n : Nat) (ctx : List M.Instr) : Option (Nat × Nat) :=
  go ctx.reverse 0
where
  go : List M.Instr → Nat → Option (Nat × Nat)
    | [], _ => none
    | i :: is, d => match (u.saves i).idxOf? n with
      | some k => some (d, k)
      | none => go is (d + u.frameBytes i)

variable (M) in
/-- The rules `u` hold at every point of every run (see the module docs). -/
def Sound (u : Spec M) : Prop :=
  ∀ c s, u.codeOk c = true → u.entryOk c s →
    (∀ ctx s', Runs M c s ctx s' →
      u.cfa s' ctx (u.sp s') = u.sp s ∧
      u.load8 s' (u.sp s) = u.load8 s (u.sp s) ∧
      ∀ n ∈ u.saved, u.preserves n c = true →
        match u.savedIn n ctx with
        | none => u.reg s' n = u.reg s n
        | some (d, k) =>
          u.load8 s' (u.sp s - BitVec.ofNat 64 (d + u.callBytes * (k + 1))) = u.reg s n) ∧
    ∀ b s₁, Enters M c s b s₁ → u.entryOk b s₁

variable (M) in
/-- A target's rules with the proof that they hold, which the emitter's
driver gives it (`EmitTarget.WithUnwind.unwind`). -/
structure Target where
  spec : Spec M
  sound : Sound M spec

/-! ## Writing the rules -/

/-- Whether a line is a directive of the rules: the lines `function` adds to
`Printer.function`'s. -/
def isCfi : Line → Bool
  | .text l => l.startsWith ".cfi_"
  | _ => false

/-- The bytes of `n` in ULEB128 (DWARF 5 §7.6, "Variable Length Data"),
the low 7 bits first, each with its high bit set but the last's: for
`n < 2 ^ 70`, all the operands here are. -/
def uleb (n : Nat) : List Nat := go 10 n
where
  go : Nat → Nat → List Nat
    | 0, _ => []
    | f + 1, n => if n < 128 then [n] else (n % 128 + 128) :: go f (n / 128)

/-- The bytes of `n` in SLEB128 (DWARF 5 §7.6), the low 7 bits first, the
last group's bit 6 the sign: for `-2 ^ 69 ≤ n < 2 ^ 69`, all the operands
here are. -/
def sleb (n : Int) : List Nat := go 10 n
where
  go : Nat → Int → List Nat
    | 0, _ => []
    | f + 1, n => if -64 ≤ n ∧ n < 64 then [(n % 128).toNat]
      else ((n % 128).toNat + 128) :: go f (n / 128)

/-- `DW_OP_breg<r> off` (DWARF 5 §2.5.1.2, "Register Values", codes
`0x70`–`0x8f`, §7.7.1): pushes the value of the register of DWARF number
`r < 32` plus the signed `off`. -/
def bregOp (r : Nat) (off : Int) : List Nat := (0x70 + r) :: sleb off

/-- The directive making the DWARF expression `e` the CFA's rule,
`DW_CFA_def_cfa_expression` (code `0x0f`, DWARF 5 §6.4.2.2 and §7.24, its
operand a `DW_FORM_exprloc`: the expression's length in ULEB128, then its
bytes), which assemblers write with `.cfi_escape`. -/
def exprLine (e : List Nat) : Line :=
  .text (".cfi_escape " ++ ", ".intercalate (((0x0f :: uleb e.length) ++ e).map fun b =>
    "0x" ++ String.ofList (Nat.toDigits 16 b)))

/-- The directive putting the CFA `callBytes + d` bytes above the stack
pointer: `.cfi_def_cfa_offset`, but `.cfi_def_cfa` of the stack pointer in a
function with a frame that stores a back chain (`full`), where the rule
before it may be an expression, after which `DW_CFA_def_cfa_offset` is not
valid (DWARF 5 §6.4.2.2: it "is valid only if the current CFA rule is
defined to use a register and offset"). -/
def cfaLine (u : Spec M) (full : Bool) (d : Nat) : Line :=
  if full then .text s!".cfi_def_cfa {u.spNum}, {u.callBytes + d}"
  else .text s!".cfi_def_cfa_offset {u.callBytes + d}"

/-- The directive of the CFA at the depth `d` of the frames around a point,
counted from the innermost frame around it that stores a back chain, if
there is one (`ch`, at the depth `o` of the frames around that one): the CFA
is then `callBytes + o` bytes above the back chain, the 8 bytes `d` bytes
above the stack pointer, `DW_OP_breg<sp> d; DW_OP_deref;
DW_OP_plus_uconst callBytes + o` (DWARF 5 §2.5.1.2, §2.5.1.3, "DW_OP_deref
… pops the top stack entry and treats it as an address. The popped value is
replaced by the dereferenced value", of the size of an address, and
§2.5.1.4; codes `0x06` and `0x23`, §7.7.1). -/
def ruleLine (u : Spec M) (full : Bool) (ch : Option Nat) (d : Nat) : Line :=
  match ch with
  | none => cfaLine u full d
  | some o => exprLine (bregOp u.spNum d ++ [0x06, 0x23] ++ uleb (u.callBytes + o))

/-- The lines of a frame's push or pop, `ls`, each followed by the directive
of the CFA after it (`rule`), the `k`-th (from 1) of `n` at depth `at k`,
and the directives `more k`. -/
def withCfa (rule : Nat → Line) (ls : List Line) (at_ : Nat → Nat)
    (more : Nat → List Line := fun _ => []) : List Line :=
  (ls.zipIdx 1).flatMap fun (l, k) => [l, rule (at_ k)] ++ more k

/-- The directive saying the register `r` is `off` bytes below the CFA. -/
def offsetLine (r off : Nat) : Line := .text s!".cfi_offset {r}, -{off}"

/-- The directive saying the register `r` holds its value in the caller. -/
def sameLine (r : Nat) : Line := .text s!".cfi_same_value {r}"

/-- The directives of the registers `pres` at a point inside the frames
whose pushes saved the registers `sv` (each with its distance below the
CFA): where each is. -/
def rulesAt (pres : List Nat) (sv : List (Nat × Nat)) : List Line :=
  pres.map fun r => match sv.find? (·.1 == r) with
    | some (_, off) => offsetLine r off
    | none => sameLine r

/-- `Printer.lower`, at the depth `d` of the frames around the code (counted
from the frame that stores a back chain around it, if any: `ch`, see
`ruleLine`), inside the frames whose pushes saved the registers `sv` (each
with its distance below the CFA), with the directive of the CFA after each
line of a frame's push and pop, after each line of a push that saves a
register of `pres` not in `sv` the directive of where it is, after the line
of the frame's pop that loads it back the directive that it holds its value
again, the directives of the CFA and of the registers `pres` at the first
line of each cold branch's code (where the state is that of its `ite`, at
its own depth and inside its own frames: it is laid out after the return),
and the same lines otherwise.

The push of a frame that stores a back chain is followed, after each of its
lines, by the directive of the target's rule there (`chainPush`), if any,
and after the last by the rule through the back chain; its pop, of one
line, by the rule around the frame. -/
def lower (P : Printer M) (u : Spec M) (pres : List Nat) (full : Bool) :
    Prog M → Option Nat → Nat → Nat → List (Nat × Nat) → List Line × List Line × Nat
  | .block is, _, _, n, _ => (is.flatMap fun i => (P.symLines i).getD (P.instr i), [], n)
  | .seq c₁ c₂, ch, d, n, sv =>
    let (l₁, k₁, n) := lower P u pres full c₁ ch d n sv
    let (l₂, k₂, n) := lower P u pres full c₂ ch d n sv
    (l₁ ++ l₂, k₁ ++ k₂, n)
  | .ite c (.seq (.seq (.block []) (.block [])) t) e, ch, d, n, sv =>
    let lCold := labelNum n
    let lBack := labelNum (n + 1)
    let (le, ke, n) := lower P u pres full e ch d (n + 2) sv
    let (lt, kt, n) := lower P u pres full t ch d n sv
    (P.branch c (lCold ++ "f") ++ le ++ [.text (lBack ++ ":")],
      ke ++ [.text (lCold ++ ":"), ruleLine u full ch d] ++ rulesAt pres sv ++ lt ++
        [.text (P.jump (lBack ++ "b"))] ++ kt, n)
  | .ite c (.block []) e, ch, d, n, sv =>
    let lEnd := labelNum n
    let (le, ke, n) := lower P u pres full e ch d (n + 1) sv
    (P.branch c (lEnd ++ "f") ++ le ++ [.text (lEnd ++ ":")], ke, n)
  | .ite c t e, ch, d, n, sv =>
    let lThen := labelNum n
    let lEnd := labelNum (n + 1)
    let (le, ke, n) := lower P u pres full e ch d (n + 2) sv
    let (lt, kt, n) := lower P u pres full t ch d n sv
    (P.branch c (lThen ++ "f") ++ le ++ [.text (P.jump (lEnd ++ "f")), .text (lThen ++ ":")] ++
      lt ++ [.text (lEnd ++ ":")], ke ++ kt, n)
  | .loop body c, ch, d, n, sv =>
    let lTop := labelNum n
    let (lb, kb, n) := lower P u pres full body ch d (n + 1) sv
    ([.text (lTop ++ ":")] ++ lb ++ P.branch c (lTop ++ "b"), kb, n)
  | .call name _, _, _, n, _ => ([.call name], [], n)
  | .frame i body j, ch, d, n, sv =>
    let b := u.frameBytes i
    let li := (P.symLines i).getD (P.instr i)
    let lj := (P.symLines j).getD (P.instr j)
    if u.chain i then
      let (lb, kb, n) := lower P u pres full body (some d) 0 n sv
      ((li.zipIdx 1).flatMap (fun (l, k) => l :: ((u.chainPush i d k).map exprLine).toList) ++
          [ruleLine u full (some d) 0] ++ lb ++ withCfa (ruleLine u full ch) lj fun _ => d,
        kb, n)
    else
    let rs := u.saves i
    let new := (rs.zipIdx 1).filterMap fun (r, k) =>
      if pres.contains r && !sv.any (·.1 == r) then some (r, u.callBytes + d + u.callBytes * k)
      else none
    let (lb, kb, n) := lower P u pres full body ch (d + b) n (sv ++ new)
    (withCfa (ruleLine u full ch) li (fun k => d + u.pushTaken i k)
        (fun k => match new.find? (·.1 == rs.getD (k - 1) 0) with
          | some (r, off) => [offsetLine r off]
          | none => []) ++
      lb ++
      withCfa (ruleLine u full ch) lj (fun k => d + b - b * k / lj.length)
        (fun k => match new.find? (·.1 == rs.reverse.getD (k - 1) 0) with
          | some (r, _) => [sameLine r]
          | none => []), kb, n)
  | .icall i .., _, _, n, _ => ((P.symLines i).getD (P.instr i), [], n)

/-- The registers of `u.saved` whose rule is "not known" in the code `c`:
those it does not preserve (`Spec.preserves`). -/
def undefined (u : Spec M) (c : Prog M) : List Nat := u.saved.filter (!u.preserves · c)

/-- `Printer.function` with the rules of `c`: the directive opening its
unwind information (the CFA `callBytes` above the stack pointer, the return
address at the CFA less `callBytes`, every other register as in the caller:
the target's initial rules; in a function with a frame that stores a back
chain, every rule is `DW_CFA_def_cfa` or an expression, `cfaLine`), each
register it does not preserve as not
known if the function is called by code outside the library (`api`), the
lines `lower` gives for the registers it preserves and some frame of it
saves (the rule of any other is the initial one throughout), the return and
the cold branches' code, and the directive closing it.

A function only the library's verified code calls (not `api`, an internal
function) writes no directive for a register it does not preserve: a stack
walk then takes the register's value in the caller to be its value in the
function ("same value", the rule a compiler leaves a register its convention
makes caller-saved), which may not be the value the caller holds (the
function may keep it elsewhere, as its contract says, where the rules cannot
say). So the registers a walk gives for the frames of internal functions are
not what `Sound` claims, but those it preserves; it claims every register at
the boundary of a function called from outside (`api`), whose rules say
where its callers' callee-saved registers are, or that they are not known.
A walk only stops where the rule of the frame pointer is "not known"
(libunwind's x86-64 `unw_step`): this way it goes on through the frames of
internal functions, whatever registers they write, to the function called
from outside, whose rules decide whether it reaches its caller. -/
def function (P : Printer M) (u : Spec M) (api : Bool) (c : Prog M) : List Line :=
  let (l, k, _) := lower P u (u.saved.filter fun n => u.preserves n c && u.savesSome n c)
    (!c.all fun i => !u.chain i) c none 0 0 []
  [.text ".cfi_startproc"] ++
    (if api then (undefined u c).map (fun n => .text s!".cfi_undefined {n}") else []) ++
    l ++ P.ret ++ k ++ [.text ".cfi_endproc"]

/-- Why the rules cannot be written for `c` as `function` writes them, if
they cannot: `u.codeOk c` fails, or a frame's push or pop moves the stack
pointer by bytes that its machine instructions do not share equally (or it
has none), so that the CFA after each would not be the one `withCfa` writes,
or a frame that saves registers does not push or pop each with one machine
instruction of `u.callBytes` bytes, so that the directive after each would
not say where it is, or a frame that stores a back chain (`u.chain`) is
popped in more than one machine instruction (its pop loads the stack
pointer from the back chain: the rule after it is the one around the
frame), or is inside another, or around a frame that saves registers, whose
rules `lower` writes only through the stack pointer plus a constant, or as a
constant distance below the CFA. -/
def check (P : Printer M) (u : Spec M) (c : Prog M) : Option String :=
  if !u.codeOk c then some "its code does not satisfy the target's unwind rules' `codeOk`" else
  go false c
where
  go (inChain : Bool) : Prog M → Option String
    | .block _ | .call .. | .icall .. => none
    | .seq a b | .ite _ a b => (go inChain a).or (go inChain b)
    | .loop b _ => go inChain b
    | .frame i b j =>
      let li := ((P.symLines i).getD (P.instr i)).length
      let lj := ((P.symLines j).getD (P.instr j)).length
      let fb := u.frameBytes i
      let ns := (u.saves i).length
      if u.chain i then
        if inChain then some "a frame whose size is in a register is inside another"
        else if li == 0 || lj != 1 then
          some s!"a frame whose size is in a register is pushed in {li} instructions and popped in {lj}"
        else go true b
      else if li == 0 || lj == 0 || fb % li != 0 || fb % lj != 0 then
        some s!"a frame of {fb} bytes is pushed in {li} instructions and popped in {lj}"
      else if ns != 0 && (li != ns || lj != ns || fb != u.callBytes * ns) then
        some s!"a frame saving {ns} registers is pushed in {li} instructions and popped in {lj}"
      else if ns != 0 && inChain then
        some "a frame saving registers is inside a frame whose size is in a register"
      else go inChain b

end VG.Unwind
