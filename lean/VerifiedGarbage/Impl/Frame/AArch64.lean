module

public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes

/-!
# A function with a frame record (AArch64)

`framed c` runs `c` in a frame that holds the function's frame record
(AAPCS64 6.4.6): `stp x29, x30, [sp, #-16]!`, `mov x29, sp`, `c`,
`ldp x29, x30, [sp], #16`. So while `c` runs, the frame pointer leads a
profiler to the function's caller.
-/

@[expose] public section

namespace VG.Impl.Frame.AArch64

open VG.AArch64

/-- `c`, in a frame of 16 bytes that holds its frame record. -/
def framed (c : Prog isa) : Prog isa :=
  .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) c) (.popPair .x29 .x30 16)

/-- `c`, in the frame Go's assembler writes for a function whose `TEXT` declares
none (`$0-0`, without `NOFRAME`; "Go's frames" at `push` in
`TCB/AArch64/Isa.lean`): `str x30, [sp, #-16]!`, `stur x29, [sp, #-8]`,
`sub x29, sp, #8`, `c`, `ldur x29, [sp, #-8]`, `ldr x30, [sp], #16`. The frame
record is the two words at `sp - 8`. -/
def goFramed (c : Prog isa) : Prog isa :=
  .frame (.strLrPre 16) (.frame .sturFp (.seq (.block [.subSp .x29 8]) c) .ldurFp) (.ldrLrPost 16)

/-- `c`, in the frame of a function of Go's or of any other. -/
def framedAs (go : Bool) (c : Prog isa) : Prog isa := match go with
  | false => framed c
  | true => goFramed c

/-! ## Frame records in the functions code calls -/

/-- Whether an instruction in a block names neither the stack pointer nor
the frame pointer: it does the same whatever they are. -/
def plainI : Instr → Bool
  | .ldrSp .. | .strSp .. | .addSp .. | .subSp .. => false
  | .add _ d n m | .sub _ d n m | .adds _ d n m | .adcs _ d n m | .subs _ d n m | .sbcs _ d n m | .adc _ d n m
  | .sbc _ d n m | .csel _ d n m | .cselc _ d n m _ | .csneg _ d n m _ | .logic _ _ d n m | .logicRor _ _ d n m _
  | .bicRor _ d n m _ | .extr _ d n m _ | .mul _ d n m | .umulh d n m | .umull d n m | .ldp d n m _
  | .stp d n m _ => !(d.isFp || n.isFp || m.isFp)
  | .madd _ d n m a | .umaddl d n m a => !(d.isFp || n.isFp || m.isFp || a.isFp)
  | .addImm _ d n _ | .subImm _ d n _ | .andImm d n _ _ _ | .ror _ d n _ | .lsr _ d n _ | .lsl _ d n _ | .clz _ d n
  | .rbit _ d n | .rev32 d n | .rev d n | .ldr _ d n _ | .str _ d n _ | .ldrb d n _ | .strb d n _ | .tst _ d n
  | .ldrTbl _ d n _ _ _ => !(d.isFp || n.isFp)
  | .adrSym d _ | .movz _ d _ _ | .movn _ d _ _ | .movk _ d _ _ | .umov _ d _ _ | .ldrq _ d _ | .strq _ d _
  | .ldpq _ _ d _ | .stpq _ _ d _ | .ldrqTbl _ d _ _ _ | .mrsDit d | .ccmp _ d _ _ _ | .vop (.dup _ _ d)
  | .vop (.ins _ _ _ d) => !d.isFp
  | .vop _ | .msrDitImm _ | .barrier _ | .align _ => true
  | .blr _ | .push _ | .pop _ | .pushPair .. | .popPair .. | .alloc _ | .free _ | .allocDyn .. | .freeDyn _
  | .strLrPre _ | .ldrLrPost _ | .sturFp | .ldurFp => false

/-- Whether a branch's register is not the frame pointer. -/
def plainC : Cond → Bool
  | .zero _ r | .nonzero _ r => !r.isFp

/-- Whether an instruction loads an argument passed on the stack (or one the
function's caller was passed), at an offset with room for 1023 frame records. -/
def argI : Instr → Bool
  | .ldrSp t off => !t.isFp && decide (off < 16384)
  | _ => false

/-- Whether the register an indirect call takes the function's address from is
not the frame pointer. -/
def plainT : Instr → Bool
  | .blr r => !r.isFp
  | _ => false

/-- Whether code opens no frame, never writes through the stack pointer or takes
its value, and does not name the frame pointer, in the functions it calls
included: from another stack pointer it does the same, if what it loads through
the stack pointer is at offsets that differ as much. A function called may be in
a frame that holds its frame record (`framed`) already, but not if the frames are
to be Go's (`go`): those are only among their own. -/
def plain : Prog isa → (go : Bool := false) → Bool
  | .block is, _ => is.all fun i => plainI i || argI i
  | .seq a b, go => plain a go && plain b go
  | .ite c t e, go => plainC c && plain t go && plain e go
  | .loop b c, go => plainC c && plain b go
  | .call _ (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16)), go =>
    !go && plain b go
  | .call _ b, go => plain b go
  | .icall i _ (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16)) nx, go =>
    plainT i && (!go && plain b go) && plain nx go
  | .icall i _ b nx, go => plainT i && plain b go && plain nx go
  | .frame .., _ => false

/-- Whether code calls a function. -/
def calls : Prog isa → Bool
  | .block _ => false
  | .seq a b => calls a || calls b
  | .ite _ t e => calls t || calls e
  | .loop b _ => calls b
  | .frame _ b _ => calls b
  | .call .. | .icall .. => true

/-- `i`, run with `j` frame records of 16 bytes between its stack pointer and
where it was without them. -/
def shiftI (j : Nat) : Instr → Instr
  | .ldrSp t off => .ldrSp t (off + 16 * j)
  | i => i

/-- `shiftI` in a block. -/
def shifted (j : Nat) (is : List Instr) : List Instr := match j with
  | 0 => is
  | j + 1 => is.map (shiftI (j + 1))

/-- `c`, run with `j` records between its stack pointer and where it was without
them, but none of its own. -/
def recordNone (j : Nat) : Prog isa → Prog isa
  | .block is => .block (shifted j is)
  | .seq a b => .seq (recordNone j a) (recordNone j b)
  | .ite c t e => .ite c (recordNone j t) (recordNone j e)
  | .loop b c => .loop (recordNone j b) c
  | .call n b => .call n (recordNone j b)
  | .frame i b k => .frame i (recordNone j b) k
  | .icall i n b nx => .icall i n (recordNone j b) (recordNone j nx)

/-- `c`, in which each function called saves a frame record (`framed`) if it
calls another and is `plain`, by its address or not: one proof serves them all
(`Proof/Framework/AArch64/Recorded.lean`). `f` does the same to the functions
such a function calls. `j` is how many records there are between the stack
pointer and where it was without them, which `f` is given with the record of the
function it is for: what is loaded from the stack above them, a function's
arguments, is as much further away. The functions named in `skip` save none,
which code without records calls too. The frames are Go's with `go`. -/
def recordWith (f : Nat → Prog isa → Prog isa) (skip : List String := []) (go : Bool := false) (j : Nat := 0) : Prog isa → Prog isa
  | .block is => .block (shifted j is)
  | .seq a b => .seq (recordWith f skip go j a) (recordWith f skip go j b)
  | .ite c t e => .ite c (recordWith f skip go j t) (recordWith f skip go j e)
  | .loop b c => .loop (recordWith f skip go j b) c
  | .call n b => .call n (if calls b && plain b go && !skip.contains n && decide (j < 1022) then framedAs go (f (j + 1) b)
      else recordWith f skip go j b)
  | .frame i b k => .frame i (recordWith f skip go j b) k
  | .icall i n b nx => .icall i n (if calls b && plain b go && !skip.contains n && decide (j < 1022) then framedAs go (f (j + 1) b)
      else recordWith f skip go j b) (recordWith f skip go j nx)

/-- `recordWith`, up to `d` functions that save a record nested in one another,
from `j` records down. -/
def recordFrom (skip : List String) (go : Bool) : Nat → Nat → Prog isa → Prog isa
  | 0, 0 => fun c => c
  | 0, j + 1 => recordNone (j + 1)
  | d + 1, j => recordWith (recordFrom skip go d) skip go j

/-- `recordFrom`, from none, or from the function's own (`j := 1`). -/
def recordCalls (d : Nat) (c : Prog isa) (skip : List String := []) (go : Bool := false) (j : Nat := 0) : Prog isa :=
  recordFrom skip go d j c

end VG.Impl.Frame.AArch64
