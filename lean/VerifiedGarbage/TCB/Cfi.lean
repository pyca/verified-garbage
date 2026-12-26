module

public import VerifiedGarbage.TCB.Print

/-!
# Call frame information

**Trusted**, but only by stack walkers: assembler directives that say, at
every instruction of a function, where its caller's frame is, which the
assembler writes to `.eh_frame` (DWARF, version 5, §6.4, "Call Frame
Information"). They emit no code and change none, so what runs is the same
with them or without; were they wrong, a debugger or profiler that reads them
would show wrong callers. (Linux `perf`'s `--call-graph fp` reads none: it
follows `rbp`, `FpSafe`.)

`x86_64` adds them to a function's printed lines (`Printer.function`). It
reads the text of each line, and follows the canonical frame address (CFA):
on x86-64 "the value of `%rsp` ... in the previous frame" before the call
(psABI §3.7, "Stack Unwind Algorithm"), 8 above the return address. It is
`rsp` plus a constant until `mov rbp, rsp` has set the frame pointer, and
`rbp + 16` from there to the `pop rbp`, whatever `rsp` is. The code is
structured, and a frame's push and pop are around its body, so one state holds
at each instruction, however it is reached. The pass does not take that on
trust: at each label, and each branch to one, it compares the states, and code
after a `ret` or `jmp` (a cold branch's, `Code.iteCold`) starts in that of the
branch to it. Whatever it cannot describe is an error, on which the emitter
fails (`Rust.checkCfi`).

The other callee-saved registers may be saved anywhere (in the caller's
scratch buffers, say), so those a function may change are undefined in it: a
debugger then says that a caller's value is not known, rather than show a
wrong one. (`rbx` and `r12`–`r15`: those its text names, and all of them if it
calls, since an internal function need not keep them.)
-/

@[expose] public section

namespace VG.Cfi

/-- Where the CFA is, and whether the caller's `rbp` is in the frame record. -/
inductive Cfa
  /-- `rsp` plus `depth`; the caller's `rbp` is in `rbp`. -/
  | sp (depth : Nat)
  /-- Between `push rbp` and `mov rbp, rsp`: `rsp + 16`; the caller's `rbp` at `CFA - 16`. -/
  | pushed
  /-- `rbp + 16`; the caller's `rbp` at `CFA - 16`. -/
  | fp
  deriving DecidableEq, Repr

/-- The state at a function's first instruction. -/
def Cfa.entry : Cfa := .sp 8

/-- The directives that set the state, whatever it was. -/
def Cfa.set : Cfa → List String
  | .sp d => [s!".cfi_def_cfa rsp, {d}", ".cfi_restore rbp"]
  | .pushed => [".cfi_def_cfa rsp, 16", ".cfi_offset rbp, -16"]
  | .fp => [".cfi_def_cfa rbp, 16", ".cfi_offset rbp, -16"]

/-- The state after `rsp` moves down by `n`, and its directives: none once the
CFA is relative to `rbp`. -/
def Cfa.down (n : Int) : Cfa → Except String (Cfa × List String)
  | .fp => pure (.fp, [])
  | .pushed => throw "the stack pointer moves between `push rbp` and `mov rbp, rsp`"
  | .sp d =>
    if d + n < 8 then throw "the stack pointer moves above the return address"
    else pure (.sp (d + n).toNat, [s!".cfi_def_cfa_offset {d + n}"])

/-- The state after the instruction of text `t`, and its directives, given
whether the next one is `mov rbp, rsp`: the push before it saves a frame
record, and any other `push rbp` a register like the others (whose value it
still has). `ISA.fp` changes in no other way (`Code.fpSafe`). -/
def step (t : String) (record : Bool) (s : Cfa) : Except String (Cfa × List String) :=
  if t == "push rbp" && record then
    if s == .entry then pure (.pushed, [".cfi_def_cfa_offset 16", ".cfi_offset rbp, -16"])
    else throw "a frame record that is not right below the return address"
  else if t == "mov rbp, rsp" then
    if s == .pushed then pure (.fp, [".cfi_def_cfa_register rbp"])
    else throw "`mov rbp, rsp` not after `push rbp`"
  else if t == "pop rbp" then
    if s == .fp then pure (.entry, Cfa.entry.set) else throw "`pop rbp` without a frame record"
  else if t == "pop rsp" then
    if s == .fp then pure (s, []) else throw "a frame of unknown size outside a frame record"
  else if t.startsWith "push " then s.down 8
  else if t.startsWith "pop " then s.down (-8)
  else
    -- Any other instruction whose first operand is `rsp`.
    match t.splitOn "rsp, " with
    | [op, n] =>
      if op == "sub " || op == "add " then
        match n.toInt? with
        | some n => s.down (if op == "sub " then n else -n)
        | none => throw s!"`{t}`"
      else if op == "cmp " || op == "test " || op.contains ',' || op.contains '[' || s == .fp then
        pure (s, [])
      else throw s!"`{t}`"
    | _ => pure (s, [])

/-- The registers a function of the lines `ls` may change without saying where
the caller's value is (see the module docs). -/
def undefined (ls : List Line) : List String :=
  let calls := ls.any fun
    | .call _ => true
    | .code t _ | .text t => t.startsWith "call "
    | _ => false
  let names (part : String) := ls.any fun
    | .code t _ | .text t | .sym t _ _ => t.contains part
    | .call _ => false
  -- `bx` and `bl` are parts of `rbx` and `ebx`, or are `rbx`'s low 16 and 8
  -- bits; so are `r12d`'s and `r12b`'s of `r12`.
  [("rbx", ["bx", " bl", " bh"]), ("r12", ["r12"]), ("r13", ["r13"]), ("r14", ["r14"]),
    ("r15", ["r15"])].filterMap fun (r, parts) => if calls || parts.any names then some r else none

/-- `ls` with its directives, from the state `s`, `none` after an instruction
that does not fall through. `seen` has the state at each label so far, defined
or branched to, the latest first; `undef` the directives for `undefined`, not
yet written: they go where the frame record is set, or else at the start. -/
def go (undef : List String) : List Line → Option Cfa → Cfa → List (String × Cfa) →
    Except String (List Line)
  | [], none, _, _ => pure []
  | [], some _, _, _ => throw "the code runs off its end"
  | l :: ls, s, prev, seen => do
    let text := match l with
      | .text t | .code t _ => t
      | _ => ""
    if text.startsWith "." then return l :: (← go undef ls s prev seen)
    if text.endsWith ":" then
      let n := (text.dropEnd 1).toString
      let s' ← match s, seen.lookup n with
        | some s, some b =>
          if s == b then pure s else throw s!"label {n} is reached in two states"
        | some s, none => pure s
        | none, some b => pure b
        | none, none => throw s!"label {n} is only branched to from below"
      let ds := if s' == prev then [] else s'.set
      return l :: ds.map .text ++ (← go undef ls (some s') s' ((n, s') :: seen))
    let some s := s | throw s!"`{text}` cannot be reached"
    if text == "ret" then
      unless s == .entry do throw "`ret` with a frame open"
      return l :: (← go undef ls none prev seen)
    if text.startsWith "j" then
      let ref := (text.splitOn " ").getLastD ""
      let n := (ref.dropEnd 1).toString
      if let some b := seen.lookup n then
        unless b == s do throw s!"label {n} is reached in two states"
      let next := if text.startsWith "jmp " then none else some s
      return l :: (← go undef ls next prev ((n, s) :: seen))
    let record := match ls with
      | .code t _ :: _ => t == "mov rbp, rsp"
      | _ => false
    let (s', ds) ← step text record s
    let ds := if s' == .fp && s == .pushed then ds ++ undef else ds
    return l :: ds.map .text ++ (← go undef ls (some s') s' seen)

/-- The lines `ls` of a function (`Printer.function`) of the target `x86_64`
with its call frame information, or why it has none. -/
def x86_64 (ls : List Line) : Except String (List Line) := do
  let undef := (undefined ls).map (s!".cfi_undefined {·}")
  let record := ls.any fun | .code t _ => t == "mov rbp, rsp" | _ => false
  let body ← go undef ls (some .entry) .entry []
  return .text ".cfi_startproc" :: (if record then [] else undef.map .text) ++ body ++
    [.text ".cfi_endproc"]

/-- The lines `ls` of a function of the target named `t`, with its call frame
information if the target has any. -/
def lines (t : String) (ls : List Line) : Except String (List Line) :=
  if t == "x86_64" then x86_64 ls else pure ls

/-- Whether a line is a directive of this module's. -/
def isCfi : Line → Bool
  | .text t => t.startsWith ".cfi_"
  | _ => false

end VG.Cfi
