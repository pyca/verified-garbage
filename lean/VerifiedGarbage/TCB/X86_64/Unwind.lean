module

public import VerifiedGarbage.TCB.X86_64.Print
public import VerifiedGarbage.TCB.Unwind

/-!
# The unwind rules of x86-64

**Trusted.** What `TCB/Unwind.lean` needs of x86-64 (`Unwind.Spec`):

* The call instruction stores the 8-byte return address at `rsp - 8` (SDM
  Vol. 2, "CALL": `Push(RIP)`): the CFA is `rsp + 8` on entry, the return
  address at `CFA - 8` (System V AMD64 psABI §3.7, "Stack Unwind Algorithm":
  the CFA is "the value of %rsp in the calling frame"), the rules
  `.cfi_startproc` begins with.
* A frame takes the bytes `emitter.frameBytes` gives (`push r64` 8 per
  register, `sub rsp, n` n).
* The callee-saved registers, other than `rsp`: `rbx`, `rbp`, `r12`–`r15`
  (psABI §3.2.1, Figure 3.4), DWARF registers 3, 6, 12, 13, 14 and 15 (psABI
  §3.6.2, Figure 3.36, "DWARF Register Number Mapping").
* What an instruction may write (`clobbers`): its destination register
  (`Instr.dst`), `rax` and `rdx` of `mul`, both of `mulx`, and the registers a
  frame's pop loads, and the scratch register of `allocDyn`. (Every other
  instruction writes no general-purpose register: `Proof/Framework/X86_64/Unwind.lean` proves it, as it proves the
  rest.)
* A frame that saves registers (`save rs`, SDM Vol. 2, "PUSH": each `push
  r64` stores 8 bytes below the last) saves those of `rs` (`saves`, by DWARF
  number), the first 8 bytes below the stack pointer before it, as
  `TCB/Unwind.lean` says.
* A frame whose size is in a register (`allocDyn r tmp max`, of at most
  `max + 8` bytes) stores the stack pointer before it, the back chain, at
  the stack pointer it leaves (`chain`), and its pop, `pop rsp` (`freeDyn`,
  SDM Vol. 2, "POP": "The POP ESP instruction increments the stack pointer
  (ESP) before data at the old top of stack is written into the
  destination"), loads it back: the CFA inside it is the back chain plus 8
  and the frames around it, a DWARF expression (`TCB/Unwind.lean`,
  `ruleLine`), and inside its push's loop it is computed from `tmp` and `r`
  (`allocDynCfa`). DWARF number 7 is `rsp` (psABI Figure 3.36).
* The rules are for code whose instructions write `rsp` only as the push and
  pop of a frame, whose every frame that saves registers is popped by
  loading the same registers back (`save rs` by `restore rs`), whose every
  frame of `allocDyn` is popped by `freeDyn` and is around no frame that
  saves registers (`codeOk`:
  every artifact's code, `Artifact.spSafe`), from
  an entry state whose writable regions are apart from the return address and
  from the stack below `rsp` that the code and what it calls use
  (`entryOk`, which every contract's precondition gives: `Sig.contract`'s
  `reserved`, `abi.reserved`).
-/

@[expose] public section

namespace VG.X86_64

/-- The DWARF numbers of `rbx`, `rbp`, `r12`–`r15`. -/
def unwindSaved : List Nat := [3, 6, 12, 13, 14, 15]

/-- The DWARF number of a general-purpose register (psABI §3.6.2, Figure
3.36). -/
def dwarfNum : Reg → Nat
  | .rax => 0
  | .rdx => 1
  | .rcx => 2
  | .rbx => 3
  | .rsi => 4
  | .rdi => 5
  | .rbp => 6
  | .rsp => 7
  | .r8 => 8
  | .r9 => 9
  | .r10 => 10
  | .r11 => 11
  | .r12 => 12
  | .r13 => 13
  | .r14 => 14
  | .r15 => 15

/-- The register of a DWARF number among `unwindSaved`, else `rax`. -/
def dwarfReg : Nat → Reg
  | 3 => .rbx
  | 6 => .rbp
  | 12 => .r12
  | 13 => .r13
  | 14 => .r14
  | 15 => .r15
  | _ => .rax

/-- Whether `i` may write the general-purpose register `r`. -/
def Instr.clobbersGpr (i : Instr) (r : Reg) : Bool :=
  match i with
  | .mul _ => r == .rax || r == .rdx
  | .mulx hi lo _ => r == hi || r == lo
  | .pop d _ => r == d
  | .restore rs => rs.contains r
  | .allocDyn _ t _ => r == t
  | _ => i.dst == some r

/-- The registers the push of a frame saves, by DWARF number, in the order it
pushes them. -/
def Instr.unwindSaves : Instr → List Nat
  | .save rs => rs.map dwarfNum
  | _ => []

/-- No frame of `c` saves registers (`unwindSaves`); the frames of what it
calls may. -/
def noSaves : Prog isa → Bool
  | .block _ | .call .. | .icall .. => true
  | .seq a b | .ite _ a b => noSaves a && noSaves b
  | .loop b _ => noSaves b
  | .frame i b _ => i.unwindSaves.isEmpty && noSaves b

/-- Every frame of `c` (and of what it calls) that saves registers is popped by
loading the same registers back, every frame whose size is in a register
(`allocDyn`) by loading the stack pointer from its back chain (`freeDyn`),
and none of the latter is around a frame that saves registers (whose slots
would not be a constant distance below the CFA). -/
def framesPaired : Prog isa → Bool
  | .block _ => true
  | .seq a b | .ite _ a b => framesPaired a && framesPaired b
  | .loop b _ | .call _ b => framesPaired b
  | .frame i b j =>
    (match i, j with
      | .allocDyn .., .freeDyn => noSaves b
      | .allocDyn .., _ => false
      | _, .freeDyn => false
      | .save rs, .restore rs' => rs == rs'
      | .save _, _ => false
      | _, .restore _ => false
      | _, _ => true) && framesPaired b
  | .icall _ _ b nx => framesPaired b && framesPaired nx

/-- Whether the push of a frame stores its back chain: `allocDyn`. -/
def Instr.unwindChain : Instr → Bool
  | .allocDyn .. => true
  | _ => false

/-- The DWARF expression of the CFA after the `k`-th line of `allocDyn r tmp
max`'s push at the depth `d` of the frames around it, where it changes
(`Unwind.Spec.chainPush`). With `S` the stack pointer before it and `v` the
value of `r`, its lines (`Instr.asm`) are

1. `mov tmp, rsp` (`tmp := S`), 2. `sub tmp, r` (`tmp := S − v`),
3. `add tmp, 4088` (`tmp := S − v + 4088`), 4. `jmp 5f`, 5. `4:`,
6. `sub rsp, 4096`, 7. the probe, 8. `5:`, 9. `cmp rsp, tmp`, 10. `ja 4b`,
11. `lea rsp, [tmp - 4096]` (`rsp := S − v − 8`),
12. `lea tmp, [rsp + r + 8]` (`tmp := S`), 13. `mov QWORD PTR [rsp], tmp`

(SDM Vol. 2, "MOV", "SUB", "ADD", "LEA", "CMP", "Jcc", "JMP", "TEST"; none
but 6 and 11 writes `rsp`, none writes `r`). Until the loop (lines 1–3)
`rsp` is `S`, the rule before the push; from line 4 to line 12, `rsp` moves
and `tmp + v` is `S + 4088`: the CFA, `S + 8 + d`, is `tmp + r + (d + 8 −
4088)`, `DW_OP_breg<tmp> (d + 8 − 4088); DW_OP_breg<r> 0; DW_OP_plus`
(DWARF 5 §2.5.1.2 and §2.5.1.4, code `0x22`); after line 12, `tmp` is `S`:
the CFA is `tmp + 8 + d` (an expression rather than `DW_CFA_def_cfa`, which
LLVM's libunwind does not take of register 0, `rax`, which it reads as no
register); after line 13 the back chain holds `S`, `TCB/Unwind.lean`'s rule
(`ruleLine`). -/
def allocDynCfa : Instr → Nat → Nat → Option (List Nat)
  | .allocDyn r tmp _, d, 3 => some (Unwind.bregOp (dwarfNum tmp) ((d : Int) + 8 - (probeStep - 8)) ++
      Unwind.bregOp (dwarfNum r) 0 ++ [0x22])
  | .allocDyn _ tmp _, d, 12 => some (Unwind.bregOp (dwarfNum tmp) ((d : Int) + 8))
  | _, _, _ => none

/-- The bytes of stack below `rsp` that `c` and what it calls use: its frames and
the return addresses its calls store. -/
def unwindDepth : Prog isa → Nat
  | .block _ => 0
  | .seq a b => max (unwindDepth a) (unwindDepth b)
  | .ite _ t e => max (unwindDepth t) (unwindDepth e)
  | .loop b _ => unwindDepth b
  | .call _ b => unwindDepth b + 8
  | .frame i b _ => unwindDepth b + emitter.frameBytes i
  | .icall _ _ b n => max (unwindDepth b + 8) (unwindDepth n)

/-- The entry states from which the rules of `c` hold: the stack below `rsp`
that `c` uses (`unwindDepth`) does not wrap around the address space, nor
reach the return address, and the writable regions are apart from both. -/
def unwindEntryOk (c : Prog isa) (s : State) : Prop :=
  unwindDepth c ≤ (s.gpr .rsp).toNat ∧ unwindDepth c + 8 ≤ 2 ^ 64 ∧
    ∀ r ∈ s.wr, r.Disjoint ⟨s.gpr .rsp, 8⟩ ∧
      r.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 (unwindDepth c), unwindDepth c⟩

/-- The bytes the push of a frame has taken below the stack pointer after the
`k`-th (from 1) line the printer writes for it (`Unwind.Spec.pushTaken`):
`push r64` takes 8 bytes (SDM Vol. 2, "PUSH"), one per register of `push rs`
and `save rs`; `subRsp` is printed as a `sub rsp, n` and a probe for each of
its steps (`frameSteps probeStep`, `TCB/X86_64/Print.lean`), and the probe,
`test`, writes no register (SDM Vol. 2, "TEST"): after the `k`-th line, the
first `(k + 1) / 2` steps are taken. -/
def Instr.pushTaken : Instr → Nat → Nat
  | .push _, k | .save _, k => 8 * k
  | .subRsp bytes, k => ((frameSteps probeStep bytes).take ((k + 1) / 2)).sum
  | _, _ => 0

/-- x86-64's unwind rules (see the module docs). -/
def unwindSpec : Unwind.Spec isa where
  callBytes := 8
  frameBytes := emitter.frameBytes
  sp s := s.gpr .rsp
  load8 s a := s.mem.readW a 64
  saved := unwindSaved
  reg s n := s.gpr (dwarfReg n)
  clobbers i n := i.clobbersGpr (dwarfReg n)
  saves := Instr.unwindSaves
  codeOk c := (c.all fun i => !isa.writesSp i) && framesPaired c
  entryOk := unwindEntryOk
  chain := Instr.unwindChain
  spNum := dwarfNum .rsp
  chainPush := allocDynCfa
  pushTaken := Instr.pushTaken

end VG.X86_64
