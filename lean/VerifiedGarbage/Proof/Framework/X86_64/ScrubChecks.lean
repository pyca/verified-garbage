module

public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.Impl.Scrub.X86_64
public import VerifiedGarbage.Proof.Framework.CodeOnce
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# The checks of the scrub, compiled (x86-64)

The emitter evaluates the side conditions of the scrub of every x86-64
function (`scrubAll`, `scrubSel` and the others) on all of
its code: the level of its instructions (`Instr.vecLevel`), the stack it
uses (`Code.x86_64Depth`), the registers it writes (`Taint.clobbers`) and
what it leaves in MXCSR (`mxClass`). This module, which imports only the
trusted base and `CodeOnce`, holds their definitions, so that it can be
compiled (the library `NativeScrubX86_64`, `lakefile.toml`) and the emitter
run them as compiled code, an order of magnitude faster than in the
interpreter. What they mean is proven of them where it was, in the modules
that import this one: most of the x86-64 proofs, which a change here
rebuilds. The two checks that only the scrub's own modules use are in
`ScrubPaths.lean`.
-/

@[expose] public section

namespace VG

/-- The bytes of stack a frame's push takes. -/
def X86_64.Instr.frameBytes : X86_64.Instr → Nat
  | .push rs => 8 * rs.length
  | .subRsp bytes => bytes
  | .allocDyn _ _ max => max + 8
  | _ => 0

/-- Whether a frame's push is `allocDyn`, whose size is a register's. -/
def X86_64.Instr.dynFrame : X86_64.Instr → Bool
  | .allocDyn .. => true
  | _ => false

/-- The most stack below `rsp` that `c` uses at once, in bytes. -/
def Code.x86_64Depth : Prog X86_64.isa → Nat
  | .block _ => 0
  | .seq a b => max a.x86_64Depth b.x86_64Depth
  | .ite _ t e => max t.x86_64Depth e.x86_64Depth
  | .loop b _ => b.x86_64Depth
  | .call _ b => b.x86_64Depth + 8
  | .frame i b _ => b.x86_64Depth + i.frameBytes
  | .icall _ _ b n => max (b.x86_64Depth + 8) n.x86_64Depth

kernel_fn Code.x86_64Depth

end VG

namespace VG.X86_64

/-- Whether an instruction loads MXCSR. -/
def loadsMxcsr : Instr → Bool
  | .ldmxcsr _ => true
  | _ => false

namespace Taint

/-- The general-purpose register an instruction writes, if it writes exactly
one (none for stores and SSE instructions, and for `mul` and `mulx`, which
write two). -/
def dstOf : Instr → Option Reg
  | .mov d _ | .mov32 d _ | .alu _ d _ | .alu32 _ d _ | .shift32 _ d _ | .bswap32 d
  | .rorx32 d .. | .andn32 d .. | .rorx d .. | .andn d .. | .movzx8 d _ | .movzx16 d _ | .bswap d | .shift _ d _
  | .shiftCl _ d | .shiftx _ d .. | .movImm64 d _ | .leaSym d _ | .lea d _ | .inc d | .dec d | .adcx d _ | .adox d _ | .cmov _ d _
  | .vpmovmskb _ d _ | .vpcmpltuw d .. | .evCmpUq _ d .. | .movqR d _ | .pmovmskb d _ | .imul d _ | .imul3 d .. | .shld d .. | .btr d _ | .popcnt d _ | .bitScan _ d _ | .aluTbl _ d .. | .kmovwR d _
  | .movLow8 d _ | .movLow16 d _ | .movzx8r d _ | .movzx16r d _ | .movzx16rq d _ | .shl8 d _ | .lea32 d _
  | .inc32 d | .dec32 d | .neg d | .imul32 d _ | .bts32 d _ | .cmov32 _ d _
  | .bzhi d .. | .bextr d .. | .bts d _ | .rolCl d | .movzxAh d | .movsx16 d _ | .setcc _ d
  | .popcnt32 d _ | .bzhi32 d .. | .not32 d | .addLoad16 d _ | .movzxBh d | .vmovdR d _ | .vmovqR d _ | .pdep d ..
  | .kmovqR d _ | .evmovqR d _ | .neg32 d => some d
  | .store .. | .storeImm .. | .store32 .. | .store8 .. | .store16 .. | .movdquLoad .. | .movdquStore .. | .movdquTbl .. | .xop _
  | .vop _
  | .vmovdquLoad .. | .vmovdquStore .. | .vmovdquTbl .. | .vmovdqu32Tbl .. | .vbroadcasti128 .. | .vmovqLoad .. | .vpbroadcastqLoad .. | .vbinLoad .. | .zop _
  | .vmovdqu32Load .. | .vmovdqu32Store .. | .vbroadcasti32x4 .. | .vbroadcasti32x4H .. | .zbcst .. | .vpbroadcastdZ .. | .vmovshdupLoad .. | .zbcstd .. | .vpmadd52Load ..
  | .stmxcsr _ | .ldmxcsr _
  | .eop _ | .evLoad .. | .evStore .. | .evMadd52Load .. | .kLoad .. | .kStore .. | .kLoad8 .. | .kStore8 .. | .lfence
  | .e5op _ | .evMaskAddQ .. | .evBroadcastLoad .. | .e5InsertLoad .. | .e5ExtractStore ..
  | .e5Load .. | .e5Store .. | .e5Broadcast .. | .vpcompressw ..
  | .kmovwK .. | .kxorw .. | .vpblendmq .. | .kBroadcastLoad .. | .kAddSub .. | .kAddSubBcst ..
  | .mul _ | .mulx .. | .push _ | .pop .. | .subRsp _ | .addRsp _ | .allocDyn .. | .freeDyn
  | .callr _ | .callm _ | .storeImm8 .. | .movdqaStore .. | .cmp8 .. | .cmpMem .. | .bt32 ..
  | .cmpImm16 .. | .cmpMemImm .. | .aluStore .. | .orStoreImm .. | .incMem _ | .decMem _ | .movupsLoad .. | .movupsStore ..
  | .test8 .. | .vmovdStore .. | .vmovqStore .. | .vinserti128Load .. | .vextracti128Store ..
  | .vpbroadcastdLoad .. | .vpmovzxbwLoad .. | .epub .. | .epubLoad ..
  | .kop _ | .kmovqLoad .. | .kmovqStore .. | .kortestq .. | .kcmpLoad .. | .ekop .. | .emem .. | .ememTbl ..
  | .evMaskLoad8 .. | .evMaskStore8 .. | .e5Store32 .. | .evStore128 .. => none

/-- Whether an instruction may write the general-purpose register `r`. -/
def clobbers (i : Instr) (r : Reg) : Bool :=
  match i with
  | .mul _ => r == .rax || r == .rdx
  | .mulx hi lo _ => r == hi || r == lo
  -- The push and pop of a frame move `rsp`, and the pop loads `d`. A push of
  -- `rbp` alone saves a frame record (`isa.savesFp`), which only a function's
  -- own frame may: it counts as writing `rbp`, so that code that writes no
  -- `rbp` (`noFp`) saves no record either.
  | .push rs => r == .rsp || (rs == [.rbp] && r == .rbp)
  | .subRsp _ | .addRsp _ => r == .rsp
  | .pop d _ => r == .rsp || r == d
  -- A frame whose size is in a register keeps it, and leaves its scratch
  -- register the back chain.
  | .allocDyn _ t _ => r == .rsp || r == t
  | .freeDyn => r == .rsp
  | _ => dstOf i == some r

end Taint

/-- An instruction's level: see the module docs of `ResidueKeep.lean`. -/
def Instr.vecLevel : Instr → Nat
  | .vop _ | .vmovdquLoad .. | .vmovdquTbl .. | .vmovdqu32Tbl .. | .vbroadcasti128 .. | .vmovqLoad .. | .vpbroadcastqLoad .. | .vbinLoad ..
  | .vinserti128Load .. | .vpbroadcastdLoad .. | .vpmovzxbwLoad ..
  | .vpmadd52Load .. | .zop _ | .vmovdqu32Load .. | .vbroadcasti32x4 .. | .zbcst ..
  | .vmovshdupLoad .. | .vpbroadcastdZ .. | .zbcstd .. | .kLoad .. | .kLoad8 .. | .vpcompressw .. => 1
  | .vbroadcasti32x4H .. | .eop _ | .evLoad .. | .evMadd52Load .. | .ldmxcsr _
  | .e5op _ | .evMaskAddQ .. | .evBroadcastLoad .. | .e5InsertLoad .. | .e5Load .. | .e5Broadcast ..
  | .vpblendmq .. | .kBroadcastLoad .. | .kAddSub .. | .kAddSubBcst .. | .epub .. | .epubLoad ..
  | .ekop .. | .emem .. | .ememTbl .. | .evMaskLoad8 .. => 2
  | _ => 0

/-- The level of the vector registers alone: `vecLevel`, but `ldmxcsr`,
which writes only MXCSR, at level 0. -/
def Instr.vecLevelR (i : Instr) : Nat := if loadsMxcsr i then 0 else i.vecLevel

namespace RTaint

/-- The memory an instruction may write: its operand and width. -/
def storeW : Instr → Option (MemOp × Nat)
  | .store m _ | .storeImm m _ | .aluStore _ m _ | .orStoreImm m _ | .incMem m | .decMem m
  | .vmovqStore m _ | .kmovqStore m _ => some (m, 8)
  | .store32 m _ => some (m, 4)
  | .store8 m _ | .storeImm8 m _ => some (m, 1)
  | .store16 m _ => some (m, 2)
  | .movdquStore m _ | .movdqaStore m _ | .movupsStore m _ | .vextracti128Store m _ _ | .evStore128 m _ => some (m, 16)
  | .vmovdquStore .l128 m _ => some (m, 16)
  | .vmovdquStore .l256 m _ => some (m, 32)
  | .vmovdqu32Store m _ | .e5Store m _ | .e5Store32 m _ => some (m, 64)
  | .evStore m _ | .e5ExtractStore m _ _ => some (m, 32)
  | .stmxcsr m | .vmovdStore m _ => some (m, 4)
  | _ => none

/-- Whether an instruction may write memory: those of `storeW`, and the
masked stores. -/
def writesMem (i : Instr) : Bool :=
  (storeW i).isSome || match i with
    | .kStore .. | .kStore8 .. | .evMaskStore8 .. => true
    | _ => false

end RTaint

/-- `stmxcsr [m]; mov r32, [m]; and r32, 0xFFFF`: MXCSR, but for its
reserved bits, in `r`. -/
def mxcsrSave (m : MemOp) (r : Reg := .r11) : List Instr :=
  [.stmxcsr m, .mov32 r (.mem m), .alu32 .and r (.imm 0xFFFF)]

/-- `mov [m], r32; ldmxcsr [m]`: MXCSR from `r`. -/
def mxcsrRestore (m : MemOp) (r : Reg := .r11) : List Instr := [.store32 m r, .ldmxcsr m]

/-- The operand and register of a block that may be `mxcsrSave`. -/
def saveOp : List Instr → Option (MemOp × Reg)
  | .stmxcsr m :: .mov32 r _ :: _ => some (m, r)
  | _ => none

/-- The operand of a block that may be `mxcsrRestore`. -/
def restoreOp : List Instr → Option MemOp
  | .store32 m _ :: _ => some m
  | _ => none

/-- What code leaves in MXCSR: what it held on entry (`keep`), or that but
for its reserved bits (`mask`, what `mxcsrSave` then `mxcsrRestore` leave). -/
inductive MxC where
  | keep
  | mask
  deriving DecidableEq

/-- MXCSR after code of class `k`, from `x` on entry. -/
def MxC.app : MxC → BitVec 32 → BitVec 32
  | .keep, x => x
  | .mask, x => x &&& 0xFFFF

/-- The class of code of class `a`, then of class `b`. -/
def MxC.comp : MxC → MxC → MxC
  | .keep, .keep => .keep
  | _, _ => .mask

/-- `restores`, computed (with `Code.all`), for the emitter. -/
def restoresC (a b : Prog isa) : Bool :=
  match a, b with
  | .block is, .seq mid (.block js) =>
    match saveOp is, restoreOp js with
    | some (m, r), some m' =>
      is == mxcsrSave m r && js == mxcsrRestore m' r && mid.all fun i => !Taint.clobbers i r
    | _, _ => false
  | _, _ => false

/-- The class of what `c` leaves in MXCSR, if every path through it leaves
the same function of MXCSR on entry (see the module docs). -/
def mxClass : Prog isa → Option MxC
  | .block is => if is.all (fun i => !loadsMxcsr i) then some .keep else none
  | .seq a b =>
    if restoresC a b then some .mask else
    match mxClass a, mxClass b with
    | some x, some y => some (x.comp y)
    | _, _ => none
  | .ite _ t e =>
    match mxClass t, mxClass e with
    | some x, some y => if x = y then some x else none
    | _, _ => none
  | .loop b _ => mxClass b
  | .call _ b => mxClass b
  | .frame i b j => if !loadsMxcsr i && !loadsMxcsr j then mxClass b else none
  | .icall i _ b n =>
    if loadsMxcsr i then none else
    match mxClass b, mxClass n with
    | some x, some y => if x = y then some x else none
    | _, _ => none

end VG.X86_64
