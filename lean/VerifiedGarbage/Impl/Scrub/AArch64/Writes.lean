module

public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Scrub.CodeOnce

/-!
# The registers code writes (AArch64)

A function generic over the implementations of the functions it calls
clears, before returning, the registers its code may write, the functions it
calls included: `Clear.of` reads them off the code, so that the function as
emitted (`scrubAll W rb (Clear.of c) c`) is a definition here, whatever the
implementation. These are definitions on instructions and code only; that
code keeps every other register is `Clear.of_keeps`
(`Proof/Framework/AArch64/Scrub.lean`).
-/

@[expose] public section

namespace VG.AArch64

/-- The register an instruction writes, if it writes exactly one (a frame's
pop writes its register, `allocDyn` and `freeDyn` their scratch register);
none for `ldp`, `ldp32` and a pair frame's pop (`popPair`), which write two, and
`ldpPost`, which writes three (`dsts`). -/
def dstOf : Instr → Option Reg
  | .adds _ d .. | .adcs _ d .. | .subs _ d .. | .sbcs _ d .. | .adc _ d .. | .sbc _ d .. | .csel _ d .. | .umulh d .. | .smulh d .. | .umaddl d .. | .umull d .. | .adrSym d _ => some d
  | .add _ d .. | .sub _ d .. | .addImm _ d .. | .subImm _ d .. | .andImm d .. | .logic _ _ d .. | .logicRor _ _ d .. | .bicRor _ d .. | .ror _ d .. | .extr _ d ..
  | .lsr _ d .. | .lsl _ d .. | .madd _ d .. | .mul _ d .. | .rev32 d _ | .rev d _ | .clz _ d _ | .rbit _ d _ | .movz _ d .. | .movn _ d ..
  | .addSp d _ | .subSp d _ | .movk _ d .. | .ldr _ d .. | .ldrb d .. | .ldrSp d _ | .pop d | .allocDyn _ d _ | .freeDyn d | .umov _ d .. | .umovH d .. | .umovB d .. | .fmovXD d _ | .fmovWS d _ | .mrsDit d => some d
  | .ldrTbl _ d .. => some d
  | .ldrLrPost _ => some .x30
  | .ldurFp => some .x29
  | .cselc _ d .. | .csinc _ d .. | .csneg _ d .. | .csinv _ d .. | .cset d _ | .cselz d _ _ | .cselZr d _ _ | .addZr d _ | .subZr d _ | .ldrbSp d _ | .ldrSp32 d _ | .subsImm d .. | .mov d _ | .movBitmask d .. | .movZr d | .ldrh d .. | .ldrsh d .. | .ldurh d .. => some d
  | .subsImm32 d .. | .subsImm12 _ d .. | .addImm12 _ d .. | .subImm12 _ d .. | .addShift _ _ d .. | .subShift _ _ d .. | .addsShift _ _ d .. | .subsShift _ _ d ..
  | .logicShift _ _ _ d .. | .bic _ d .. | .andImm32 d .. | .orrImm32 d .. | .eorImm32 d .. | .andsImm d .. | .orrImm d .. | .eorImm d .. | .mov32 d _ | .neg d _ | .neg32 d _ | .asr _ d ..
  | .shiftv _ _ d .. | .ubfx d .. | .bfxil d .. | .ldur _ d .. | .ldrR _ d .. | .ldrshR d _ _ => some d
  | .ldpqPost _ _ d _ | .stpqPost _ _ d _ | .ld1Post _ d => some d
  | .strPost _ _ d _ | .ldrdPost _ d _ | .ld1PostR _ d _ | .ld1x4Post _ d | .ld1rPost _ d | .st1Post _ d | .st1PostR _ d _ | .st1x4Post _ d => some d
  | .str .. | .strb .. | .strSp .. | .strbSp .. | .strSp32 .. | .alloc _ | .free _ | .push _ | .vop _ | .ldrq .. | .ldrqTbl .. | .strq .. | .ldpq .. | .stpq .. | .tst .. | .ccmp ..
  | .tstImm .. | .cmp .. | .cmpImm .. | .cmnImm .. | .strh .. | .ldurq ..
  | .ccmpR .. | .cmp32 .. | .cmpImm32 .. | .cmpImm12 .. | .cmpShift .. | .stur .. | .strR .. | .sturq .. | .ldrd .. | .fmovDX .. | .fmovSW .. | .ldrPost ..
  | .ldrdR .. | .strdR .. | .strdZr .. | .ld1 .. | .ld1x4 .. | .st1 .. | .st1x4 ..
  | .ldp .. | .ldp32 .. | .ldpSp .. | .ldpPost .. | .stp .. | .stp32 .. | .strz .. | .stpz .. | .pushPair .. | .popPair .. | .strLrPre _ | .sturFp | .align _ | .blr _ | .msrDitImm _ | .barrier _ => none

/-- The general-purpose registers instruction `i` writes. -/
def dsts (i : Instr) : List Reg :=
  match i with
  | .ldp t1 t2 _ _ | .ldp32 t1 t2 _ _ | .ldpSp t1 t2 _ | .popPair t1 t2 _ | .ldrPost _ t1 t2 _ => [t1, t2]
  | .ldpPost t1 t2 n _ => [t1, t2, n]
  | _ => (dstOf i).toList

/-- Whether instruction `i` writes the general-purpose register `r`, one of
`dsts i`. The lemmas about the registers code keeps are stated with it (or
`dsts`), not with `dstOf`, which names only an instruction's single
destination. -/
def clobbers (i : Instr) (r : Reg) : Bool :=
  match i with
  | .ldp t1 t2 _ _ | .ldp32 t1 t2 _ _ | .ldpSp t1 t2 _ | .popPair t1 t2 _ | .ldrPost _ t1 t2 _ => r == t1 || r == t2
  | .ldpPost t1 t2 n _ => r == t1 || r == t2 || r == n
  | _ => dstOf i == some r

/-- Whether `r` is the frame pointer. -/
def Reg.isFp : Reg → Bool
  | .x29 => true
  | _ => false

/-- Whether instruction `i` writes the frame pointer, or is a push of a frame
that saves it (Go's is of two instructions, `strLrPre` and `sturFp`). -/
def Instr.usesFp : Instr → Bool
  | .ldp t1 t2 _ _ | .ldp32 t1 t2 _ _ | .ldpSp t1 t2 _ | .popPair t1 t2 _ | .pushPair t1 t2 _ | .ldrPost _ t1 t2 _ => t1.isFp || t2.isFp
  | .ldpPost t1 t2 n _ => t1.isFp || t2.isFp || n.isFp
  | .sturFp | .strLrPre _ => true
  | i => match dstOf i with
    | some d => d.isFp
    | none => false

/-- The registers a call changes: the link register, and the
intra-procedure-call scratch registers, which a linker veneer may change. -/
def linkRegs : List Reg := [.x16, .x17, .x30]

/-- Destination of an AdvSIMD instruction. -/
def VOp.dst : VOp → VReg
  | .mov d .. | .movi0 d | .moviB d _ | .dup _ d .. | .ins _ d .. | .dupS d .. => d
  | .logic _ d .. | .not d .. | .add _ d .. | .sub _ d .. | .shift _ _ d .. => d
  | .cmp _ _ d .. | .addv _ d _ | .uaddlv _ d _ => d
  | .addv8 d _ | .uaddlv8 d _ | .cnt8 d _ | .addpB d .. | .cmtstB d .. | .ushl _ d .. => d
  | .ext d .. | .rev _ d .. | .perm _ _ d .. | .tbl d .. | .tbl8 d .. => d
  | .dupE _ d .. | .insE _ d .. | .cmeq _ d .. | .bsel _ d .. | .tblN _ _ d .. => d
  | .umull _ d .. | .umlal _ d .. | .mul d .. | .mla d .. | .mls d .. => d
  | .umullH _ d .. | .umlalH _ d .. | .smlalH _ d .. | .smull _ d .. | .smlal _ d .. | .smullE d .. | .smlalE d .. | .uaddw _ d .. => d
  | .sqdmulh d .. | .umin d .. | .uminB d .. | .umaxB d .. | .mulH _ d .. | .mulHE _ d .. | .pmull _ d .. | .pmull8 _ d .. => d
  | .aese d .. | .aesd d .. | .aesmc d .. | .aesimc d .. => d
  | .sha1 _ d .. | .sha1h d .. | .sha1su0 d .. | .sha1su1 d .. => d
  | .sha256h d .. | .sha256h2 d .. | .sha256su0 d .. | .sha256su1 d .. => d
  | .sha512h d .. | .sha512h2 d .. | .sha512su0 d .. | .sha512su1 d .. => d
  | .sm4e d .. | .sm4ekey d .. => d
  | .sm3ss1 d .. | .sm3tt _ d .. | .sm3partw1 d .. | .sm3partw2 d .. => d
  | .eor3 d .. | .bcax d .. | .rax1 d .. | .xar d .. | .xarS d .. => d

/-- The vector register an instruction writes, if any: the first of those
`ldpq`, `ldpqPost`, `ld1x4` and `ld1x4Post` write (`vclobbers`). -/
def vdstOf : Instr → Option VReg
  | .vop op => some op.dst
  | .ldrq d .. | .ldurq d .. | .ldrd d .. | .fmovDX d _ | .ldrqTbl d .. | .ldpq d .. | .ldpqPost d .. | .ld1Post d _ => some d
  | .ldrdPost d .. | .ldrdR d .. | .ld1 d _ | .ld1PostR d .. | .ld1x4 d _ | .ld1x4Post d _ | .ld1rPost d _ | .fmovSW d _ => some d
  | _ => none

/-- Whether instruction `i` writes the vector register `r`. The lemmas about
the vector registers code keeps are stated with it, not with `vdstOf`, which
names only the first of those of `ldpq`, `ldpqPost`, `ld1x4` and `ld1x4Post`. -/
def vclobbers (i : Instr) (r : VReg) : Bool :=
  match i with
  | .ldpq t1 t2 _ _ | .ldpqPost t1 t2 _ _ => r == t1 || r == t2
  | .ld1x4 t _ | .ld1x4Post t _ => r == t || r == t.succ || r == t.succ.succ || r == t.succ.succ.succ
  | _ => vdstOf i == some r

end VG.AArch64

namespace VG.Impl.Scrub.AArch64

open VG.AArch64

/-- Whether code calls no function and has no frame: `Code.noCalls`, for
this module. -/
def codeNoCalls : Prog isa → Bool
  | .block _ => true
  | .seq a b => codeNoCalls a && codeNoCalls b
  | .ite _ t e => codeNoCalls t && codeNoCalls e
  | .loop b _ => codeNoCalls b
  | .call _ _ => false
  | .frame .. => false
  | .icall .. => false

/-- Whether an instruction of `c` meets `p`: of those of `VG.instrs c`, the
pushes and pops of its frames and the instructions of the functions it calls
included. It goes through the code of each function `c` calls once
(`Code.allOnce`): the emitter evaluates it for every register of every
function that states none, on code that calls a function at many places. -/
def codeAny (p : Instr → Bool) (c : Prog isa) : Bool := !c.allOnce fun i => !p i

/-- What the tail after `c` clears: the general-purpose registers of
`allGprs` that an instruction of `c` (callees included) may write, and the
link registers if `c` calls; the vector registers of `allVecs` and of
`hiVecs` that one may write. -/
def Clear.of (c : Prog isa) : Clear :=
  let calls := !codeNoCalls c
  { gprs := allGprs.filter fun q => codeAny (fun i => clobbers i q) c || (calls && linkRegs.contains q)
    vecs := allVecs.filter fun w => codeAny (fun i => vclobbers i w) c
    his := hiVecs.filter fun w => codeAny (fun i => vclobbers i w) c }

/-- `c`, which uses `W` bytes of stack and returns `rb` bits in `x0`, then its
cleanup, which clears the registers `c` may write (`Clear.of`) and zeroes
that stack: a function as emitted, of code that states no registers. -/
def scrubOf (W rb : Nat) (c : Prog isa) : Prog isa := scrubAll W rb (Clear.of c) c

/-- `scrubOf`, with the registers cleared by a call (`scrubAllC`). -/
def scrubOfC (W rb : Nat) (c : Prog isa) : Prog isa := scrubAllC W rb (Clear.of c) c

end VG.Impl.Scrub.AArch64
