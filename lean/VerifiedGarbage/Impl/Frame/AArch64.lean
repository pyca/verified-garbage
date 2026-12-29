module

public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public import VerifiedGarbage.Impl.Frame.AArch64.Frames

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

/-- `c`, which keeps data in a frame of its own, with its frame record; two of
them for Go's functions, whose frames have 16 bytes more (`toGo`,
`Impl/Frame/AArch64/Go.lean`). -/
def framedData (frames : Frames) (c : Prog isa) : Prog isa := match frames with
  | .rust => framed c
  | .go => framed (framed c)

/-- `c`, in the frame Go's assembler writes for a function whose `TEXT` declares
none (`$0-0`, without `NOFRAME`; "Go's frames" at `push` in
`TCB/AArch64/Isa.lean`): `str x30, [sp, #-16]!`, `stur x29, [sp, #-8]`,
`sub x29, sp, #8`, `c`, `ldur x29, [sp, #-8]`, `ldr x30, [sp], #16`. The frame
record is the two words at `sp - 8`. -/
def goFramed (c : Prog isa) : Prog isa :=
  .frame (.strLrPre 16) (.frame .sturFp (.seq (.block [.subSp .x29 8]) c) .ldurFp) (.ldrLrPost 16)

/-- `c`, in the frame of a function of Go's or of any other. -/
def framedAs (frames : Frames) (c : Prog isa) : Prog isa := match frames with
  | .rust => framed c
  | .go => goFramed c

/-! ## Frame records in the functions code calls -/

/-- Whether an instruction in a block names neither the stack pointer nor
the frame pointer: it does the same whatever they are. -/
def plainI : Instr → Bool
  | .ldrSp .. | .ldrbSp .. | .ldrSp32 .. | .ldpSp .. | .strSp .. | .strbSp .. | .strSp32 .. | .addSp .. | .subSp .. => false
  | .add _ d n m | .sub _ d n m | .adds _ d n m | .adcs _ d n m | .subs _ d n m | .sbcs _ d n m | .adc _ d n m
  | .sbc _ d n m | .csel _ d n m | .cselc _ d n m _ | .csinc _ d n m _ | .csneg _ d n m _ | .csinv _ d n m _ | .logic _ _ d n m | .logicRor _ _ d n m _
  | .bicRor _ d n m _ | .extr _ d n m _ | .mul _ d n m | .umulh d n m | .smulh d n m | .umull d n m | .ldp d n m _ | .ldp32 d n m _ | .ldpPost d n m _
  | .stp d n m _ | .stp32 d n m _ | .addShift _ _ d n m _ | .subShift _ _ d n m _ | .addsShift _ _ d n m _ | .subsShift _ _ d n m _ | .logicShift _ _ _ d n m _ | .bic _ d n m
  | .shiftv _ _ d n m | .ldrR _ d n m _ | .ldrshR d n m | .strR _ d n m _ => !(d.isFp || n.isFp || m.isFp)
  | .madd _ d n m a | .umaddl d n m a => !(d.isFp || n.isFp || m.isFp || a.isFp)
  | .addImm _ d n _ | .subImm _ d n _ | .andImm d n _ _ _ | .subsImm d n _ | .cmp d n | .cselz d n _ | .cselZr d n _ | .addZr d n | .subZr d n | .mov d n | .ror _ d n _ | .lsr _ d n _ | .lsl _ d n _ | .clz _ d n
  | .rbit _ d n | .rev32 d n | .rev d n | .ldr _ d n _ | .str _ d n _ | .ldrb d n _ | .strb d n _ | .tst _ d n
  | .ldrh d n _ | .ldrsh d n _ | .strh d n _ | .ldurh d n _ | .ldur _ d n _ | .stur _ d n _ | .ldrPost _ d n _
  | .ccmpR _ d n _ _ | .cmp32 d n | .cmpShift _ _ d n _ | .subsImm32 d n _ | .subsImm12 _ d n _ | .addImm12 _ d n _
  | .subImm12 _ d n _ | .andImm32 d n _ _ | .orrImm32 d n _ _ | .eorImm32 d n _ _ | .andsImm d n _ _ _ | .orrImm d n _ _ _ | .eorImm d n _ _ _ | .mov32 d n | .neg d n | .neg32 d n | .asr _ d n _
  | .ubfx d n _ _ | .bfxil d n _ _ | .strPost _ d n _ | .ldrdR _ d n _ | .strdR _ d n _ | .ld1PostR _ d n | .st1PostR _ d n
  | .ldrTbl _ d n _ _ _ => !(d.isFp || n.isFp)
  | .adrSym d _ | .movz _ d _ _ | .movn _ d _ _ | .movk _ d _ _ | .umov _ d _ _ | .ldrq _ d _ | .strq _ d _
  | .ldpq _ _ d _ | .stpq _ _ d _ | .strz d _ | .stpz d _ | .ldrqTbl _ d _ _ _ | .mrsDit d | .ccmp _ d _ _ _ | .vop (.dup _ _ d)
  | .tstImm d _ _ _ | .cmpImm d _ | .cmnImm d _ | .movBitmask d _ _ _ | .movZr d | .cset d _ | .umovH d _ _ | .ld1Post _ d | .ldurq _ d _
  | .cmpImm32 d _ | .cmpImm12 _ d _ | .sturq _ d _ | .ldrd _ d _ | .fmovDX _ d | .fmovXD d _
  | .umovB d _ _ | .fmovSW _ d | .fmovWS d _ | .ldrdPost _ d _ | .strdZr _ d | .ld1 _ d | .ld1x4 _ d | .ld1x4Post _ d | .ld1rPost _ d
  | .st1 _ d | .st1Post _ d | .st1x4 _ d | .st1x4Post _ d
  | .ldpqPost _ _ d _ | .stpqPost _ _ d _ | .vop (.ins _ _ _ d) => !d.isFp
  | .vop _ | .msrDitImm _ | .barrier _ | .align _ => true
  | .blr _ | .push _ | .pop _ | .pushPair .. | .popPair .. | .alloc _ | .free _ | .allocDyn .. | .freeDyn _
  | .strLrPre _ | .ldrLrPost _ | .sturFp | .ldurFp => false

/-- Whether a branch's register, if it reads one, is not the frame pointer. -/
def plainC : Cond → Bool
  | .zero _ r | .nonzero _ r | .bitClear r _ | .bitSet r _ => !r.isFp
  | .eq | .ne | .hs | .lo | .mi | .pl | .hi | .ls | .ge | .lt | .gt | .le => true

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

/-- Whether an instruction in a block names neither the stack pointer nor the
frame pointer, does not read or write memory, but for tables of constants, and
leaks no register. -/
def regI : Instr → Bool
  | .ldr .. | .str .. | .ldrb .. | .strb .. | .ldp .. | .stp .. | .ldp32 .. | .stp32 .. | .ldrq .. | .strq .. | .ldpq .. | .stpq ..
  | .ldrqTbl .. | .strz .. | .stpz .. | .ldrh .. | .ldrsh .. | .strh .. | .ldurh .. | .ldurq ..
  | .ldur .. | .stur .. | .ldrR .. | .ldrshR .. | .strR .. | .ldrPost .. | .ldpPost .. | .sturq .. | .ldrd .. | .ldpqPost .. | .stpqPost .. | .ld1Post ..
  | .strPost .. | .ldrdPost .. | .ldrdR .. | .strdR .. | .strdZr .. | .ld1 .. | .ld1PostR .. | .ld1x4 .. | .ld1x4Post .. | .ld1rPost ..
  | .st1 .. | .st1Post .. | .st1PostR .. | .st1x4 .. | .st1x4Post ..
  | .fmovDX .. | .fmovXD .. | .fmovSW .. | .fmovWS .. => false
  | i => plainI i

/-- Whether a block's only memory is `n` bytes at the stack pointer, of which it
reads only the words it has written, from `S` on. -/
def leafBlock (n : Nat) : List Nat → List Instr → Bool
  | _, [] => true
  | S, .strSp t off :: is => !t.isFp && decide (off + 8 ≤ n) && leafBlock n (if S.contains off then S else off :: S) is
  | S, .ldrSp t off :: is => !t.isFp && S.contains off && leafBlock n S is
  | S, i :: is => regI i && leafBlock n S is

/-- Whether code is a block in a frame of its own. -/
def isLeaf : Prog isa → Bool
  | .frame (.alloc _) (.block _) (.free _) => true
  | _ => false

/-- Whether code is a block in a frame of its own, its only memory: it does the
same wherever the frame is. -/
def leafOk : Prog isa → Bool
  | .frame (.alloc n) (.block is) (.free m) => n == m && leafBlock n [] is
  | _ => false

/-- Whether code opens no frame, never writes through the stack pointer or takes
its value, and does not name the frame pointer, in the functions it calls
included: from another stack pointer it does the same, if what it loads through
the stack pointer is at offsets that differ as much. A function called may be in
a frame that holds its frame record (`framed`) already, but not if the frames are
to be Go's: those are only among their own. With `lf`, it may also be a
block with data in a frame of its own (`leafOk`). -/
def plain : Prog isa → (fr : Frames := .rust) → (lf : Bool := false) → Bool
  | .block is, _, _ => is.all fun i => plainI i || argI i
  | .seq a b, fr, lf => plain a fr lf && plain b fr lf
  | .ite c t e, fr, lf => plainC c && plain t fr lf && plain e fr lf
  | .loop b c, fr, lf => plainC c && plain b fr lf
  | .call _ (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16)), fr, lf =>
    fr.isRust && plain b fr lf
  | .call _ (.frame (.alloc n) (.block is) (.free m)), fr, lf =>
    fr.isRust && lf && leafOk (.frame (.alloc n) (.block is) (.free m))
  | .call _ b, fr, lf => plain b fr lf
  | .icall i _ (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16)) nx, fr, lf =>
    plainT i && (fr.isRust && plain b fr lf) && plain nx fr lf
  | .icall i _ b nx, fr, lf => plainT i && plain b fr lf && plain nx fr lf
  | .frame .., _, _ => false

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
  | .call n b => .call n (if isLeaf b then b else recordNone j b)
  | .frame i b k => .frame i (recordNone j b) k
  | .icall i n b nx => .icall i n (recordNone j b) (recordNone j nx)

/-- `c`, in which each function called saves a frame record (`framed`) if it
calls another and is `plain`, by its address or not: one proof serves them all
(`Proof/Framework/AArch64/Recorded.lean`). `f` does the same to the functions
such a function calls. `j` is how many records there are between the stack
pointer and where it was without them, which `f` is given with the record of the
function it is for: what is loaded from the stack above them, a function's
arguments, is as much further away. The functions named in `skip` save none,
which code without records calls too. `fr` says whose frames they are. With `lf`, the
functions may call blocks with data in frames of their own (`plain`). -/
def recordWith (f : Nat → Prog isa → Prog isa) (skip : List String := []) (fr : Frames := .rust) (lf : Bool := false) (j : Nat := 0) : Prog isa → Prog isa
  | .block is => .block (shifted j is)
  | .seq a b => .seq (recordWith f skip fr lf j a) (recordWith f skip fr lf j b)
  | .ite c t e => .ite c (recordWith f skip fr lf j t) (recordWith f skip fr lf j e)
  | .loop b c => .loop (recordWith f skip fr lf j b) c
  | .call n b => .call n (if isLeaf b then b else if calls b && plain b fr lf && !skip.contains n && decide (j < 1022) then framedAs fr (f (j + 1) b)
      else recordWith f skip fr lf j b)
  | .frame i b k => .frame i (recordWith f skip fr lf j b) k
  | .icall i n b nx => .icall i n (if calls b && plain b fr lf && !skip.contains n && decide (j < 1022) then framedAs fr (f (j + 1) b)
      else recordWith f skip fr lf j b) (recordWith f skip fr lf j nx)

/-- `recordWith`, up to `d` functions that save a record nested in one another,
from `j` records down. -/
def recordFrom (skip : List String) (fr : Frames) (lf : Bool) : Nat → Nat → Prog isa → Prog isa
  | 0, 0 => fun c => c
  | 0, j + 1 => recordNone (j + 1)
  | d + 1, j => recordWith (recordFrom skip fr lf d) skip fr lf j

/-- `recordFrom`, from none, or from the function's own (`j := 1`). -/
def recordCalls (d : Nat) (c : Prog isa) (skip : List String := []) (fr : Frames := .rust) (j : Nat := 0) (lf : Bool := false) : Prog isa :=
  recordFrom skip fr lf d j c

end VG.Impl.Frame.AArch64
