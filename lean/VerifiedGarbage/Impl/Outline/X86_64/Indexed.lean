module

public import VerifiedGarbage.Impl.Outline.X86_64.Words

/-!
# Code that differs only in its operands' offsets as shared functions, on x86-64

A field product or sum is the same code for every operand but for the
displacements it has them at. `indexed` makes any such code, written once at
the markers `mA`, `mB` and `mO`, a function that takes the operands' offsets
in registers (`Code.outline`).

Products leave few registers to hold offsets in, so one register can hold
two (`Ptr.low`, `Ptr.high`): each load then takes its operand's offset out of
it into the register it is about to write. The offset of the result, which is
stored after the last operand is read, can wait in the high half of a register
until then, its bytes swapped (`Arg.swap`), as `bswap` changes no flag.
-/

@[expose] public section

namespace VG.Impl.Outline.X86_64

open VG.X86_64 VG.Impl.Mont.X86_64

/-- Where the function has an operand's offset: a register, or its low or high half. -/
inductive Ptr
  | reg (r : Reg)
  | low (r : Reg)
  | high (r : Reg)

/-- An argument: the offset of the operand at a marker, or those of two in one register, the second in its
high half, for `swap` with its bytes swapped. -/
inductive Arg
  | one (r : Reg) (v : Nat)
  | two (r : Reg) (v w : Nat)
  | swap (r : Reg) (v w : Nat)

/-- The memory operand of the instructions that `indexed` supports. -/
def memOf : Instr → Option MemOp
  | .mov _ (.mem m) | .store m _ | .alu _ _ (.mem m) | .mulx _ _ (.mem m) | .adcx _ (.mem m) | .adox _ (.mem m)
  | .cmov _ _ (.mem m) => some m
  | _ => none

/-- The register that a load writes and does not read. -/
def loadReg : Instr → Reg
  | .mov d _ => d
  | .mulx hi _ _ => hi
  | _ => .rsp

/-- The marker of `marks` that the operand `[rdi + d]` is within 4096 bytes past, and the rest of `d`. -/
def markIn (marks : List Nat) (m : MemOp) : Option (Nat × Int) :=
  match m.index with
  | none => bif m.base == .rdi then
      (marks.find? fun (v : Nat) => decide ((v : Int) ≤ m.disp ∧ m.disp < v + 4096)).map fun (v : Nat) => (v, m.disp - v)
    else none
  | some _ => none

/-- The instruction with the marker of its operand, if it is at one, replaced by the marker's offset. -/
def atOffs (marks : List Nat) (off : Nat → Nat) (i : Instr) : Instr :=
  match (memOf i).bind (markIn marks) with
  | some (v, d) => i.mapMem fun _ => { base := .rdi, disp := off v + d }
  | none => i

/-- `[rdi + r + d]`. -/
def ixI (r : Reg) (d : Int) : MemOp := { base := .rdi, index := some r, disp := d }

/-- The instruction with its operand's offset, if it is at a marker, from where `ps` has the marker's. -/
def viaReg (marks : List Nat) (ps : List (Nat × Ptr)) (i : Instr) : List Instr :=
  match (memOf i).bind (markIn marks) with
  | none => [i]
  | some (v, d) => match ps.lookup v with
    | none => [i]
    | some (.reg r) => [i.mapMem fun _ => ixI r d]
    | some (.low r) => [.mov32 (loadReg i) (.reg r), i.mapMem fun _ => ixI (loadReg i) d]
    | some (.high r) => [.rorx (loadReg i) r 32, .mov32 (loadReg i) (.reg (loadReg i)), i.mapMem fun _ => ixI (loadReg i) d]

/-- The offset of the operand at the marker `v`: the displacement of the instruction of `l` where `code` first has it,
less what that is past the marker. -/
def offAt (code l : List Instr) (v : Nat) : Nat :=
  match code.findIdx? fun i => ((memOf i).bind (markIn [v])).isSome with
  | some k => match (code[k]?).bind memOf, (l[k]?).bind memOf with
    | some m, some m' => (m'.disp - (m.disp - v)).toNat
    | _, _ => 0
  | none => 0

/-- The register an argument is in. -/
def Arg.reg : Arg → Reg
  | .one r _ | .two r _ _ | .swap r _ _ => r

/-- The argument's value, where the markers' offsets are `off`. -/
def Arg.val (off : Nat → Nat) : Arg → BitVec 64
  | .one _ v => (BitVec.ofNat 32 (off v)).setWidth 64
  | .two _ v w => BitVec.ofNat 32 (off w) ++ BitVec.ofNat 32 (off v)
  | .swap _ v w => VG.X86_64.bswap32 (BitVec.ofNat 32 (off w)) ++ BitVec.ofNat 32 (off v)

/-- The instruction that sets it. -/
def Arg.set (off : Nat → Nat) (a : Arg) : Instr :=
  match a with
  | .one r v => .mov32 r (.imm (BitVec.ofNat 32 (off v)))
  | a => .movImm64 a.reg (a.val off)

/-- A piece of code written at the markers `marks`, and its function: `pre` with its operands' offsets from `ps`, then
`post`, with only the offset that an argument has swapped (`Arg.swap`), if any, in that argument's register. -/
structure Piece where
  pre : List Instr
  post : List Instr := []
  marks : List Nat
  args : List Arg
  ps : List (Nat × Ptr)
  /-- The register and the marker of `post`. -/
  out : Option (Reg × Nat) := none

/-- The code, at the markers. -/
def Piece.code (P : Piece) : List Instr := P.pre ++ P.post

/-- The function. -/
def Piece.body (P : Piece) : List Instr :=
  P.pre.flatMap (viaReg P.marks P.ps) ++ match P.out with
  | none => []
  | some (r, v) => .bswap r :: .mov32 r (.reg r) :: P.post.flatMap (viaReg P.marks [(v, .reg r)])

/-- The registers its arguments are in. -/
def Piece.regs (P : Piece) : List Reg := P.args.map Arg.reg

/-- The offsets `vs` of markers. -/
def offOf (vs : List (Nat × Nat)) (v : Nat) : Nat := (vs.lookup v).getD 0

/-- What `atOffs` and the comparison with it ask of an instruction, which is the same at every site: the kernel then
evaluates it once. -/
structure Template where
  instr : Instr
  key : Option Instr.Key
  mark : Option (Nat × Int)

def template (marks : List Nat) (i : Instr) : Template :=
  { instr := i, key := i.key, mark := (memOf i).bind (markIn marks) }

/-- Whether `j` is `t`'s instruction at the offsets `off` (`atOffs`). -/
def Template.same (off : Nat → Nat) (t : Template) (j : Instr) : Bool :=
  match t.key with
  | none => t.mark.isNone && t.instr == j
  | some p => match j.key with
    | none => false
    | some q => match t.mark with
      | none => p.same q
      | some (v, d) => Instr.Key.same { p with x := .mem { base := .rdi, disp := off v + d } } q

/-- Whether `l` begins with the instructions of `p` at the offsets `off`. -/
def beginsAt (off : Nat → Nat) : List Template → List Instr → Bool
  | [], _ => true
  | _ :: _, [] => false
  | t :: p, j :: l => t.same off j && beginsAt off p l

/-- `P.code` at the beginning of `l`, for the offsets that `l` has. -/
def Piece.site (P : Piece) (l : List Instr) : Option (Nat × List Instr) :=
  let vs := P.marks.map fun v => (v, offAt P.code l v)
  bif beginsAt (offOf vs) (P.code.map (template P.marks)) l && P.marks.all (fun v => decide (offOf vs v < 2 ^ 31)) then
    some (P.code.length, P.args.map (Arg.set (offOf vs)))
  else none

/-- `P` as the function `name`: it leaves its arguments in the registers that `P` does not write itself. -/
def indexed (name : String) (P : Piece) : Shared :=
  { name, body := P.body, dirty := (deadSteps P.code P.regs).getD P.regs, site := P.site,
    like := P.code }

/-! ## What makes the function run as the code (`indexed_ok`, `Proof/Framework/X86_64/OutlineIndexed.lean`) -/

/-- The operand of `i`, if it is at a marker, has its offset in a register of `K`, and `i` can take it from there. -/
def viaOk (marks : List Nat) (ps : List (Nat × Ptr)) (K : List Reg) (i : Instr) : Bool :=
  match (memOf i).bind (markIn marks) with
  | none => true
  | some (v, _) => match ps.lookup v with
    | none => false
    | some (.reg r) => K.contains r
    | some (.low r) | some (.high r) => K.contains r && loadReg i != .rdi && i.kills (loadReg i)

/-- `viaOk` of each instruction, `K` the registers that still have their arguments. -/
def allViaOk (marks : List Nat) (ps : List (Nat × Ptr)) : List Instr → List Reg → Bool
  | [], _ => true
  | i :: l, K => viaOk marks ps K i && allViaOk marks ps l (K.filter fun r => i.free r)

/-- The registers of `K` that no instruction of the list writes. -/
def keptBy (l : List Instr) (K : List Reg) : List Reg := l.foldl (fun K i => K.filter fun r => i.free r) K

/-- The arguments have the marker `v`'s offset where `p` says. -/
def ptrOk (args : List Arg) (v : Nat) (p : Ptr) : Bool :=
  args.any fun a => match p, a with
  | .reg r, .one r' v' | .low r, .two r' v' _ | .low r, .swap r' v' _ | .high r, .two r' _ v' => r == r' && v == v'
  | _, _ => false

/-- The registers are distinct, and not `rdi`. -/
def regsOk : List Reg → Bool
  | [] => true
  | r :: rs => r != .rdi && !rs.contains r && regsOk rs

/-- The conditions of `indexed_ok`. -/
def Piece.ok (P : Piece) : Bool :=
  regsOk P.regs && P.ps.all (fun p => ptrOk P.args p.1 p.2) && (deadSteps P.code P.regs).isSome &&
    allViaOk P.marks P.ps P.pre P.regs && match P.out with
    | none => P.post.isEmpty
    | some (r, v) => (keptBy P.pre P.regs).contains r && ((deadSteps P.pre P.regs).getD []).contains r &&
        P.args.any (fun a => match a with | .swap r' _ v' => r == r' && v == v' | _ => false) &&
        allViaOk P.marks [(v, .reg r)] P.post [r]

end VG.Impl.Outline.X86_64
