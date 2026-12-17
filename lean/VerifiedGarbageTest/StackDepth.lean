module

import VerifiedGarbage.TCB.Rust
meta import VerifiedGarbage.TCB.Rust
import VerifiedGarbageTest.RenderOnly
meta import VerifiedGarbageTest.RenderOnly
import VerifiedGarbage.TCB.AArch64.Print
meta import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.TCB.Arm.Print
meta import VerifiedGarbage.TCB.Arm.Print
import VerifiedGarbage.TCB.PPC64LE.Print
meta import VerifiedGarbage.TCB.PPC64LE.Print
import VerifiedGarbage.TCB.RISCV64.Print
meta import VerifiedGarbage.TCB.RISCV64.Print
import VerifiedGarbage.TCB.X86.Print
meta import VerifiedGarbage.TCB.X86.Print
import VerifiedGarbage.TCB.X86_64.Print
meta import VerifiedGarbage.TCB.X86_64.Print
import VerifiedGarbage.TCB.AArch64.Target
meta import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.TCB.Arm.Target
meta import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.TCB.PPC64LE.Target
meta import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.TCB.RISCV64.Target
meta import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.TCB.X86.Target
meta import VerifiedGarbage.TCB.X86.Target
import VerifiedGarbage.TCB.X86_64.Target
meta import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Sig

/-!
# The stack a function's calls and frames take (`Rust.checkStack`, #6397)
and how far apart they access it (`Rust.checkProbes`)

A contract is for an implementation whose calls and frames take at most some
bytes of stack (`Sig.contract`'s `stack`): no buffer overlaps those bytes, and
the documentation says so. The proof does not see that they do: an x86-64
function that calls another and is proven for no stack at all (`verified`) may
store the return address over one of its buffers. The emitter refuses it.

Nor does it see a guard page below the stack: code whose frames together are
larger, and that accesses none of them in between, may reach past it. The
printers access each frame as it is taken, and the emitter checks that they
do.
-/

namespace VG.Test.StackDepth
open VG

/-! ## What a push takes: how far it moves the stack pointer down -/

theorem x86_64_push {i : X86_64.Instr} {s s' : X86_64.State} (h : X86_64.push i s = some s') :
    s'.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (X86_64.emitter.frameBytes i) := by
  have regs : ∀ (rs : List X86_64.Reg) (s : X86_64.State),
      (X86_64.pushRegs s rs).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) := by
    intro rs
    induction rs with
    | nil => intro s; simp [X86_64.pushRegs]
    | cons r rs ih =>
      intro s
      rw [X86_64.pushRegs, ih, List.length_cons, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add,
        ← BitVec.sub_sub]
      rfl
  cases i <;> simp only [X86_64.push, reduceCtorEq] at h
  all_goals
    split at h <;> cases h
  · exact regs _ _
  · rfl

theorem x86_push {i : X86.Instr} {s s' : X86.State} (h : X86.push i s = some s') :
    s'.gpr .esp = s.gpr .esp - BitVec.ofNat 32 (X86.emitter.frameBytes i) := by
  have regs : ∀ (rs : List X86.Reg) (s : X86.State),
      (X86.pushRegs s rs).gpr .esp = s.gpr .esp - BitVec.ofNat 32 (4 * rs.length) := by
    intro rs
    induction rs with
    | nil => intro s; simp [X86.pushRegs]
    | cons r rs ih =>
      intro s
      rw [X86.pushRegs, ih, List.length_cons, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add,
        ← BitVec.sub_sub]
      rfl
  cases i <;> simp only [X86.push, reduceCtorEq] at h
  all_goals
    split at h <;> cases h
  all_goals first
    | exact regs _ _
    | rfl
    | exact (BitVec.sub_zero _).symm
    | (rename_i hd; exact ite_eq_right (Ne.symm hd.1))

theorem aarch64_push {i : AArch64.Instr} {s s' : AArch64.State} (h : AArch64.push i s = some s') :
    s'.sp = s.sp - BitVec.ofNat 64 (AArch64.emitter.frameBytes i) := by
  cases i <;> simp only [AArch64.push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals rfl

theorem arm_push {i : Arm.Instr} {s s' : Arm.State} (h : Arm.push i s = some s') :
    s'.sp = s.sp - BitVec.ofNat 32 (Arm.emitter.frameBytes i) := by
  cases i <;> simp only [Arm.push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals rfl

theorem riscv64_push {i : RISCV64.Instr} {s s' : RISCV64.State} (h : RISCV64.push i s = some s') :
    s'.sp = s.sp - BitVec.ofNat 64 (RISCV64.emitter.frameBytes i) := by
  cases i <;> simp only [RISCV64.push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals rfl

theorem ppc64le_push {i : PPC64LE.Instr} {s s' : PPC64LE.State} (h : PPC64LE.push i s = some s') :
    s'.sp = s.sp - BitVec.ofNat 64 (PPC64LE.emitter.frameBytes i) := by
  cases i <;> simp only [PPC64LE.push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals rfl

/-! ## What a call takes: how far it moves the stack pointer down -/

theorem x86_64_call {s s' : X86_64.State} (h : X86_64.call s = some s') :
    s'.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 X86_64.emitter.callBytes := by cases h; rfl

theorem x86_call {s s' : X86.State} (h : X86.call s = some s') :
    s'.gpr .esp = s.gpr .esp - BitVec.ofNat 32 X86.emitter.callBytes := by cases h; rfl

theorem aarch64_call {s s' : AArch64.State} (h : AArch64.call s = some s') :
    s'.sp = s.sp - BitVec.ofNat 64 AArch64.emitter.callBytes := by
  cases h; exact (BitVec.sub_zero _).symm

theorem arm_call {s s' : Arm.State} (h : Arm.call s = some s') :
    s'.sp = s.sp - BitVec.ofNat 32 Arm.emitter.callBytes := by
  cases h; exact (BitVec.sub_zero _).symm

theorem riscv64_call {s s' : RISCV64.State} (h : RISCV64.call s = some s') :
    s'.sp = s.sp - BitVec.ofNat 64 RISCV64.emitter.callBytes := by
  cases h; exact (BitVec.sub_zero _).symm

theorem ppc64le_call {s s' : PPC64LE.State} (h : PPC64LE.call s = some s') :
    s'.sp = s.sp - BitVec.ofNat 64 PPC64LE.emitter.callBytes := by
  cases h; exact (BitVec.sub_zero _).symm

/-! ## The depth of code -/

def x64 : EmitTarget := .of X86_64.target X86_64.emitter
def a64 : EmitTarget := .of AArch64.target AArch64.emitter

/-- A function with a frame of 24 bytes. -/
def f24 : Prog X86_64.isa := .frame (.push [.rbx, .rbp, .r12]) (.block []) (.pop .rbx 3)

-- Straight-line code takes none, a frame its bytes, a call its return address and what its
-- function takes, of a sequence or a choice the most of either.
#guard Rust.stackSeen x64 (.block []) [] == (0, [])
#guard Rust.stackSeen x64 f24 [] == (24, [])
#guard Rust.stackSeen x64 (.frame (.subRsp 40) f24 (.addRsp 40)) [] == (64, [])
#guard Rust.stackSeen x64 (.call "f" f24) [] == (32, [("f", 24)])
#guard Rust.stackSeen x64 (.seq (.call "f" f24) (.loop (.call "g" (.call "f" f24)) .e)) [] ==
  (40, [("g", 32), ("f", 24)])
#guard (Rust.stackSeen x64 (.ite .e (.block []) (.frame (.subRsp 8) (.call "f" f24) (.addRsp 8))) []).1 == 40
#guard (Rust.stackSeen x64 (.ite .e (.frame (.subRsp 8) (.call "f" f24) (.addRsp 8)) (.block [])) []).1 == 40
-- An indirect call takes what the function of its candidates that takes the most does.
#guard (Rust.stackSeen x64 (.icall (.callr .r11) "e" (.block []) (.icall (.callr .r11) "f" f24 (.block []))) []) ==
  (32, [("f", 24), ("e", 0)])
#guard (Rust.stackSeen x64 (.icall (.callr .r11) "f" f24 (.icall (.callr .r11) "e" (.block []) (.block []))) []).1 ==
  32
-- A call that leaves its return address in a register takes what its function does.
#guard (Rust.stackSeen a64 (.call "f" (.frame (.push .x30) (.block []) (.pop .x30))) []).1 == 16
#guard (Rust.stackSeen a64 (.frame (.push .x30) (.call "f" (.frame (.alloc 64) (.block []) (.free 64)))
  (.pop .x30)) []).1 == 80

/-! ## What a push accesses (`Emitter.frameAccesses`)

Each push that stores: the lowest byte it changes, of memory that is all zeros,
where every register is not. The load that follows an `alloc` on RISC-V,
AArch64 and Arm, and the `test` that follows one on x86 and a `subRsp` on
x86-64, change no memory, so the models leave them out: the printers' tests
show them (`Print.lean`, `AArch64Stack.lean`, `ArmStack.lean`, `X86Stack.lean`,
`X86_64Stack.lean`). -/

/-- The least `k < n` such that `m` is not zero `k` bytes above `sp`. -/
def lowest (m : Mem) (sp : Addr) (n : Nat) : Option Nat :=
  (List.range n).find? fun k => m (sp + BitVec.ofNat 64 k) != 0

def x64s : X86_64.State where
  gpr _ := 0x1111111111111111
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := []
  wr := []

#guard ([.push [.rbx], .push [.rbx, .rbp]] : List X86_64.Instr).all fun i =>
  (X86_64.push i x64s).map (fun t => lowest t.mem (t.gpr .rsp) 64) == (X86_64.emitter.frameAccesses i).min?

def x86s : X86.State where
  gpr _ := 0x11111111
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := []
  wr := []
  unknowns _ := 0x11111111

#guard ([.push [.ebx], .push [.ebx, .ebp], .symPush .ebx "x", .mcdtEnter .ebx] : List X86.Instr).all fun i =>
  (X86.push i x86s).map (fun t => lowest t.mem ((t.gpr .esp).setWidth 64) 64) == (X86.emitter.frameAccesses i).min?

def a64s : AArch64.State where
  gpr _ := 0x1111111111111111
  sp := 0x8000
  mem _ := 0
  rd := []
  wr := []

#guard ([.push .x30, .pushPair .x19 .x30 64] : List AArch64.Instr).all fun i =>
  (AArch64.push i a64s).map (fun t => lowest t.mem t.sp 64) == (AArch64.emitter.frameAccesses i).min?

def arms : Arm.State where
  gpr _ := 0x11111111
  sp := 0x8888
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := []
  wr := []

#guard ([.push [.r4, .lr]] : List Arm.Instr).all fun i =>
  (Arm.push i arms).map (fun t => lowest t.mem (Arm.State.addr t.sp) 64) == (Arm.emitter.frameAccesses i).min?

def rv64s : RISCV64.State where
  gpr _ := 0x1111111111111111
  sp := 0x8000
  mem _ := 0
  rd := []
  wr := []

#guard ([.push .ra] : List RISCV64.Instr).all fun i =>
  (RISCV64.push i rv64s).map (fun t => lowest t.mem t.sp 64) == (RISCV64.emitter.frameAccesses i).min?

def ppc64s : PPC64LE.State where
  gpr _ := 0x1111111111111111
  sp := 0x11111111
  lr := 0
  mem _ := 0
  rd := []
  wr := []

#guard ([.push .r30, .alloc 112] : List PPC64LE.Instr).all fun i =>
  (PPC64LE.push i ppc64s).map (fun t => lowest t.mem t.sp 64) == (PPC64LE.emitter.frameAccesses i).min?

-- PowerPC's `alloc` of more than a page, in steps of 1024, 4096 and 4096 bytes, stores a
-- back chain at the bottom of each: the stack pointer before it, of which the highest
-- is the stack pointer before the frame.
#guard (PPC64LE.push (.alloc 9216) ppc64s).map (fun t =>
    ([0, 4096, 8192, 9208].map fun k => t.mem.read (t.sp + BitVec.ofNat 64 k) 8,
      (List.range 9216).filter fun k => t.mem (t.sp + BitVec.ofNat 64 k) != 0)) ==
  some ([0x11111111 - 5120, 0x11111111 - 1024, 0x11111111, 0],
    [0, 4096, 8192].flatMap fun o => (List.range 4).map (o + ·))
#guard PPC64LE.emitter.frameAccesses (.alloc 9216) == [8192, 4096, 0]

-- Every push accesses the stack it takes, a page at most below what it accessed
-- before: of more than a page, in steps.
#guard ([.push .ra, .alloc 16, .alloc 4064, .alloc 16384] : List RISCV64.Instr).all
  fun i => !(RISCV64.emitter.frameAccesses i).isEmpty
#guard ([.push .x30, .pushPair .x19 .x30 64, .alloc 16, .alloc 4080, .alloc 16384] : List AArch64.Instr).all
  fun i => !(AArch64.emitter.frameAccesses i).isEmpty
#guard ([.push [.rbx], .subRsp 8, .subRsp 4088, .subRsp 16384] : List X86_64.Instr).all
  fun i => !(X86_64.emitter.frameAccesses i).isEmpty
#guard ([.push [.ebx], .alloc 4, .alloc 4092, .alloc 16384] : List X86.Instr).all
  fun i => !(X86.emitter.frameAccesses i).isEmpty
#guard ([.push [.r4, .lr], .alloc 8, .alloc 4088, .alloc 16384] : List Arm.Instr).all
  fun i => !(Arm.emitter.frameAccesses i).isEmpty
#guard RISCV64.emitter.frameAccesses (.alloc 16384) == [16320, 12240, 8160, 4080, 0]
#guard RISCV64.emitter.frameAccesses (.alloc 4064) == [0]
#guard AArch64.emitter.frameAccesses (.alloc 8192) == [4096, 0]
#guard X86_64.emitter.frameAccesses (.subRsp 10000) == [8192, 4096, 0]
#guard X86.emitter.frameAccesses (.alloc 4100) == [4096, 0]
#guard Arm.emitter.frameAccesses (.alloc 12288) == [8192, 4096, 0]

/-! ## How far code goes below what it has accessed (`Rust.checkProbes`) -/

def rv64 : EmitTarget := .of RISCV64.target RISCV64.emitter

/-- Nested frames of 272 and twice 2032 bytes. -/
def nested : Prog RISCV64.isa :=
  .frame (.alloc 272) (.frame (.alloc 2032) (.frame (.alloc 2032) (.block []) (.free 2032)) (.free 2032))
    (.free 272)

-- The frames of code, and of the functions it calls, each once.
#guard Rust.framesSeen rv64 nested [] == ([(272, [0]), (2032, [0]), (2032, [0])], [])
#guard Rust.framesSeen rv64 (.seq (.frame (.push .ra) (.call "f" nested) (.pop .ra)) (.call "f" nested)) [] ==
  ([(16, [8]), (272, [0]), (2032, [0]), (2032, [0])], ["f"])
#guard Rust.framesSeen x64 (.icall (.callr .r11) "e" (.block []) (.icall (.callr .r11) "f" f24 (.block []))) [] ==
  ([(24, [0])], ["f", "e"])

-- Each frame within a page of what was accessed before it.
#guard (Rust.checkFrames "riscv64" ((Rust.framesSeen rv64 nested []).1.map ("f", ·))) matches .ok _
#guard (Rust.checkFrames "riscv64" [("f", 4088, [0]), ("f", 16, [8])]) matches .ok _
#guard (Rust.checkFrames "riscv64" [("f", 4092, [0]), ("f", 16, [8])]) matches .error _
#guard (Rust.checkFrames "riscv64" [("f", 4092, [0]), ("f", 16, [0])]) matches .ok _
#guard (Rust.checkFrames "x86_64" [("f", 4088, [0]), ("f", 8, [0])]) matches .ok _
-- A frame of more than a page, each of whose steps is.
#guard (Rust.checkFrames "riscv64"
  [("f", 16384, RISCV64.emitter.frameAccesses (.alloc 16384)), ("f", 16, [8])]) matches .ok _
#guard (Rust.checkFrames "x86_64"
  [("f", 16384, X86_64.emitter.frameAccesses (.subRsp 16384)), ("f", 8, [0])]) matches .ok _
#guard (Rust.checkFrames "x86_64" [("f", 8192, [0]), ("f", 8, [0])]) matches .error _
#guard (Rust.checkFrames "x86_64" [("f", 8192, [4096, 0]), ("f", 8, [0])]) matches .ok _
#guard (Rust.checkFrames "x86_64" [("f", 8192, [4095, 0]), ("f", 8, [0])]) matches .error _
#guard (Rust.checkFrames "x86_64" [("f", 8192, [4096, 0]), ("f", 8, [1])]) matches .error _
-- An access above the lowest before it goes no further down.
#guard (Rust.checkFrames "x86_64" [("f", 8192, [4096, 0, 2048]), ("f", 8, [0])]) matches .ok _
#guard (Rust.checkFrames "x86_64" [("f", 12288, [8192, 0]), ("f", 8, [0])]) matches .error _
-- A frame that accesses none of it.
#guard match Rust.checkFrames "riscv64" [("f", 16, [8]), ("g", 1008, [])] with
  | .error e => e == "riscv64: a frame of 1008 bytes in g accesses none of the stack it takes \
      (`Emitter.frameAccesses`), so frames that nest could reach past the guard page below the stack"
  | .ok _ => false
-- Nor more than a page below.
#guard match Rust.checkFrames "riscv64" [("f", 4096, [0]), ("g", 16, [8])] with
  | .error e => e == "riscv64: a frame of 4096 bytes in f accesses the stack 0 bytes above its \
      bottom, 4104 bytes below what it or another frame (of 8) accessed before, more than the \
      4096 bytes of the guard page below the stack"
  | .ok _ => false

/-! ## A function that takes more stack than its contract is for -/

def sig : Sig := { params := [("buf", .array false .u8 8)] }

/-- The postcondition, which says nothing. -/
def Nothing (_ : Addr) : Prop := True

/-- The contract, for an implementation that takes `n` bytes of stack. -/
def contract (n : Nat) : Contract X86_64.isa :=
  sig.contract X86_64.abi (post := fun buf _ _ _ => Nothing buf) (stack := n)

/-- A call of a function that does nothing, which stores a return address. -/
def code : Prog X86_64.isa := .call "vg_test_nothing" (.block [])

/-- A state satisfying the precondition: `buf` at `0x1000`. -/
def sat : X86_64.State where
  gpr r := if r = .rdi then 0x1000 else if r = .rsp then 0x8000 else 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 8⟩]
  wr := []

/-- It runs from any state, storing the return address below `rsp`. -/
theorem runs (s : X86_64.State) : ∃ t s', Exec X86_64.isa code s t s' ∧
    s'.mem = s.mem.writeW (s.gpr .rsp - 8) (s.unknowns 0) :=
  ⟨_, _, .call rfl (.block rfl) (ite_eq_left ⟨rfl, rfl⟩), rfl⟩

/-- The proof is for any `n`: it does not see what the call takes. -/
theorem verified (n : Nat) (hsat : ∃ s, (contract n).pre s) : Verified X86_64.target code (contract n) := by
  refine ⟨fun s _ => ⟨_, _, .call rfl (.block rfl) (ite_eq_left ⟨rfl, rfl⟩), ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun r hr => ?_, ?_, rfl⟩
    · by_cases h : r = .rsp
      · subst h
        show s.gpr .rsp - 8 + 8 = _
        exact BitVec.sub_add_cancel ..
      · show (if r = .rsp then _ else if r = .rsp then _ else s.gpr r) = _
        rw [ite_eq_right h, ite_eq_right h]
    · exact Mem.readW_writeW_sep (by
        simp only [Mem.Sep]
        bv_omega) (by decide)
  · sig_post [contract, sig, X86_64.abi, X86_64.argRegs]
    exact True.intro
  · exact .of_leakage (fun s => [.addr (s.gpr .rsp - 8), .addr (s.gpr .rsp - 8)]) (fun s t s' _ e => by
        cases e with | call h₁ e h₂ => cases h₁; cases e with | block e => cases e; rfl)
      (fun _ _ _ _ h => by
        have : X86_64.abi.pub _ _ := h.1
        rw [this.1])
  · exact hsat

theorem sat0 : ∃ s, (contract 0).pre s := by
  refine ⟨sat, ?_⟩
  sig_pre [contract, sig, X86_64.abi, X86_64.argRegs, stackBelow, sat]
  exact ⟨Region.disjoint_of_sep (by decide), by decide⟩

theorem sat8 : ∃ s, (contract 8).pre s := by
  refine ⟨sat, ?_⟩
  sig_pre [contract, sig, X86_64.abi, X86_64.argRegs, stackBelow, sat]
  exact ⟨by decide, Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), by decide⟩

def artifact (n : Nat) (h : ∃ s, (contract n).pre s) : EmitArtifact where
  target := .of (renderOnly X86_64.target) X86_64.emitter
  api := { module := "test", name := "vg_test_stack", sig := sig, safety := ["None."], summary := "Nothing." }
  code := code
  contract := contract n
  verified := renderOnly_verified (verified n h)
  stack := n

def understated : EmitArtifact := artifact 0 sat0
def stated : EmitArtifact := artifact 8 sat8

#guard match Rust.checkStack [understated] with
  | .error e => e == "x86_64: the calls and frames of vg_test_stack take 8 bytes of stack, but its contract is for 0"
  | .ok _ => false
#guard (Rust.checkStack [stated]) matches .ok _
#guard (Rust.checkProbes [stated]) matches .ok _
-- Whatever the artifacts before it.
#guard !(Rust.checkStack [stated, understated]) matches .ok _

/-- What the contract for no stack lets the call do: the return address it
stores is over a buffer that the function may only read. -/
def overlapping : X86_64.State :=
  { sat with gpr := fun r => if r = .rdi then 0x1000 else if r = .rsp then 0x1008 else 0
             unknowns := fun _ => 1 }

example : (contract 0).pre overlapping ∧ overlapping.mem 0x1000 = 0 ∧
    ∃ t s', Exec X86_64.isa code overlapping t s' ∧ s'.mem 0x1000 = 1 := by
  obtain ⟨t, s', e, hm⟩ := runs overlapping
  refine ⟨?_, rfl, t, s', e, ?_⟩
  · sig_pre [contract, sig, X86_64.abi, X86_64.argRegs, stackBelow, overlapping, sat]
    exact ⟨Region.disjoint_of_sep (by decide), by decide⟩
  · rw [hm]; decide

-- The contract for the bytes it takes does not.
example : ¬ (contract 8).pre overlapping := by
  sig_pre [contract, sig, X86_64.abi, X86_64.argRegs, stackBelow, overlapping, sat]
  intro h
  exact h.2.2.1 0x1000 (by decide) (by decide)

end VG.Test.StackDepth
