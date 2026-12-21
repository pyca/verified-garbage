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

/-- Whether code opens no frame, calls nothing indirectly, and is `plainI`
in every block, those of the functions it calls included. -/
def plain : Prog isa → Bool
  | .block is => is.all plainI
  | .seq a b => plain a && plain b
  | .ite c t e => plainC c && plain t && plain e
  | .loop b c => plainC c && plain b
  | .call _ b => plain b
  | .frame .. | .icall .. => false

/-- Whether code calls a function. -/
def calls : Prog isa → Bool
  | .block _ => false
  | .seq a b => calls a || calls b
  | .ite _ t e => calls t || calls e
  | .loop b _ => calls b
  | .frame _ b _ => calls b
  | .call .. | .icall .. => true

/-- `c`, in which each function called saves a frame record (`framed`) if it
calls another and is `plain`: it runs the same wherever the stack pointer is,
so one proof serves them all (`Proof/Framework/AArch64/Recorded.lean`). `f`
does the same to the functions such a function calls. The functions of a table
of functions stay as they are, as the code that takes one shares it with others,
and so do those named in `skip`, which code without records calls too. The
frames are Go's with `go`. -/
def recordWith (f : Prog isa → Prog isa) (skip : List String := []) (go : Bool := false) : Prog isa → Prog isa
  | .block is => .block is
  | .seq a b => .seq (recordWith f skip go a) (recordWith f skip go b)
  | .ite c t e => .ite c (recordWith f skip go t) (recordWith f skip go e)
  | .loop b c => .loop (recordWith f skip go b) c
  | .call n b => .call n (if calls b && plain b && !skip.contains n then framedAs go (f b) else recordWith f skip go b)
  | .frame i b j => .frame i (recordWith f skip go b) j
  | .icall i n b nx => .icall i n b (recordWith f skip go nx)

/-- `recordWith`, up to `d` functions that save a record nested in one another. -/
def recordCalls (d : Nat) (c : Prog isa) (skip : List String := []) (go : Bool := false) : Prog isa :=
  match d with
  | 0 => c
  | d + 1 => recordWith (recordCalls d · skip go) skip go c

end VG.Impl.Frame.AArch64
