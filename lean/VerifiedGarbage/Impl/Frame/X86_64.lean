module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# A function with a frame record (x86-64)

`framed c` runs `c` in a frame that holds the function's frame record (psABI
§3.2.2, Figure 3.3, "Stack Frame with Base Pointer"): `push rbp`,
`mov rbp, rsp`, then `push rbx` and `c`, `pop rbx`, `pop rbp`. So while `c`
runs, `rbp` points to the caller's `rbp`, right below the return address,
and the frame pointer leads a profiler to the function's caller. The push and
pop of `rbx` keep `rsp` where `c` expects it modulo 16 (8 below a multiple of
16, as on entry), and, unlike `sub rsp, 8`, leave the flags alone, which a
function's cleanup leaves defined (`NoResidue`).
-/

@[expose] public section

namespace VG.Impl.Frame.X86_64

open VG.X86_64

/-- `c`, in a frame of 16 bytes that holds its frame record. -/
def framed (c : Prog isa) : Prog isa :=
  .frame (.push [.rbp]) (.seq (.block [.mov .rbp (.reg .rsp)]) (.frame (.push [.rbx]) c (.pop .rbx 1)))
    (.pop .rbp 1)

/-- `c`, in a frame of 16 bytes that holds its frame record, as Go's
assembler writes the frame of a `TEXT` that declares 8 bytes and is not
`NOFRAME` (`TCB/X86_64/Go/Emit.lean`, `frame`): `push rbp`,
`mov rbp, rsp`, `sub rsp, 8`, then `c`, `add rsp, 8`, `pop rbp`. Code that
Go and Rust both run takes this frame, which is a System V frame record too.
`add rsp, 8` leaves the flags defined (`addRspFlags`), from `rsp` alone. -/
def goFramed (c : Prog isa) : Prog isa :=
  .frame (.push [.rbp]) (.seq (.block [.mov .rbp (.reg .rsp)]) (.frame (.subRsp 8) c (.addRsp 8)))
    (.pop .rbp 1)

/-- `c`, in a frame of 8 bytes that holds its frame record, for a function
that never uses the stack (`plain`), and so needs no alignment of it. -/
def framedP (c : Prog isa) : Prog isa :=
  .frame (.push [.rbp]) (.seq (.block [.mov .rbp (.reg .rsp)]) c) (.pop .rbp 1)

/-! ## Code that names neither `rsp` nor `rbp` -/

/-- A memory operand that does not use `q`. -/
def _root_.VG.X86_64.MemOp.noReg (q : Reg) (m : MemOp) : Bool := m.base != q && m.index != some q

/-- A source operand that does not use `q`. -/
def _root_.VG.X86_64.Src.noReg (q : Reg) : Src → Bool
  | .reg r => r != q
  | .imm _ => true
  | .mem m => m.noReg q

/-- A vector operation that does not touch `q`: those of vector registers
alone, and `vmovq` and `vmovd` from a register but `q`. -/
def _root_.VG.X86_64.VOp.regFree (q : Reg) : VOp → Bool
  | .vmovq _ r => r != q
  | .vmovd _ r => r != q
  | _ => true

/-- An `EVEX` operation that does not touch `q`: all but `vmovq` from
`q`. -/
def _root_.VG.X86_64.EOp.regFree (q : Reg) : EOp → Bool
  | .vmovq _ r => r != q
  | _ => true

/-- An `EVEX.512` operation that does not touch `q`: all but a broadcast
from `q`. -/
def _root_.VG.X86_64.E5Op.regFree (q : Reg) : E5Op → Bool
  | .vpbroadcastr _ _ r => r != q
  | _ => true

/-- An instruction that neither reads nor writes `q`, explicitly or
implicitly if `q` is `rsp` or `rbp` (a list; the others are `false`). -/
def _root_.VG.X86_64.Instr.regFree (q : Reg) : Instr → Bool
  | .mov d src | .mov32 d src | .alu _ d src | .alu32 _ d src | .adcx d src | .adox d src
  | .cmov _ d src => d != q && src.noReg q
  | .store m r | .store32 m r => m.noReg q && r != q
  | .shift _ d _ | .shift32 _ d _ | .shiftCl _ d => d != q
  | .mul r => r != q
  | .imul d r | .imul3 d r _ => d != q && r != q
  | .shld d r _ => d != q && r != q
  | .mulx hi lo src => hi != q && lo != q && src.noReg q
  | .movImm64 d _ => d != q
  | .bswap d | .bswap32 d | .vpmovmskb _ d _ => d != q
  | .rorx32 d r _ | .rorx d r _ => d != q && r != q
  | .andn32 d a b | .andn d a b => d != q && a != q && b != q
  | .xop (.movq _ r) => r != q
  | .xop _ => true
  | .movqR d _ => d != q
  | .movdquLoad _ m | .movdquStore m _ => m.noReg q
  | .movzx8 d m => d != q && m.noReg q
  | .movzx16 d m => d != q && m.noReg q
  | .store8 m r => m.noReg q && r != q
  | .store16 m r => m.noReg q && r != q
  | .leaSym d _ => d != q
  | .storeImm m _ | .storeImm8 m _ => m.noReg q
  | .lea d m => d != q && m.noReg q
  | .inc d | .dec d => d != q
  | .vop op => op.regFree q
  | .vbinLoad _ _ _ _ m | .vmovdquStore _ m _ => m.noReg q
  | .zop _ => true
  | .aluTbl _ d m .. => d != q && m.noReg q
  | .vpcmpltuw d .. => d != q
  | .vpcompressw _ k _ => k != q
  | .popcnt d r | .bitScan _ d r => d != q && r != q
  | .movdquTbl _ m .. | .vmovdquLoad _ _ m | .vmovdqu32Load _ m | .vmovdqu32Store m _
    | .vbroadcasti32x4 _ m | .vbroadcasti32x4H _ m | .vbroadcasti128 _ m | .vmovqLoad _ m | .vpbroadcastqLoad _ m | .vmovdquTbl _ m .. | .vmovdqu32Tbl _ m ..
    | .ememTbl _ _ m ..
    | .zbcst _ _ _ m | .zbcstd _ _ _ m | .vpbroadcastdZ _ m | .vmovshdupLoad _ m => m.noReg q
  | .kLoad8 r _ m | .kStore8 m r _ => m.noReg q && r != q
  | .eop op => op.regFree q
  | .evLoad _ m | .evBroadcastLoad _ m | .evStore m _ | .evMadd52Load _ _ _ m => m.noReg q
  | .e5op op => op.regFree q
  | .e5InsertLoad _ _ m _ | .e5ExtractStore m _ _ | .e5Load _ m | .e5Store m _ | .e5Broadcast _ m => m.noReg q
  | .evCmpUq _ d .. => d != q
  | .evMaskAddQ k .. => k != q
  | .kAddSub .. => true
  | .kAddSubBcst _ _ _ _ m => m.noReg q
  | _ => false

/-- An instruction that names neither `rsp` nor `rbp`. -/
def plainI (i : Instr) : Bool := i.regFree .rsp && i.regFree .rbp

/-- An indirect call by a register or memory operand that names neither
`rsp` nor `rbp`. -/
def plainT : Instr → Bool
  | .callr r => r != .rsp && r != .rbp
  | .callm m => m.noReg .rsp && m.noReg .rbp
  | _ => false

/-- Whether code opens no frame and names neither `rsp` nor `rbp`, in the
functions it calls included: run from another `rsp` and `rbp`, it does the
same, but for the return addresses its calls store. -/
def plain : Prog isa → Bool
  | .block is => is.all plainI
  | .seq a b => plain a && plain b
  | .ite _ t e => plain t && plain e
  | .loop b _ => plain b
  | .call _ b => plain b
  | .icall i _ b nx => plainT i && plain b && plain nx
  | .frame .. => false

/-- Whether code calls a function. -/
def calls : Prog isa → Bool
  | .block _ => false
  | .seq a b => calls a || calls b
  | .ite _ t e => calls t || calls e
  | .loop b _ => calls b
  | .frame _ b _ => calls b
  | .call .. | .icall .. => true

/-- `c`, in which each function called saves a frame record (`framedP`) if it
calls another and is `plain`, by its address or not: one proof serves them
all (`Proof/Framework/X86_64/Recorded.lean`). `f` does the same to the
functions such a function calls. The functions named in `skip` save none,
which code without records calls too. -/
def recordWith (f : Prog isa → Prog isa) (skip : List String := []) : Prog isa → Prog isa
  | .block is => .block is
  | .seq a b => .seq (recordWith f skip a) (recordWith f skip b)
  | .ite c t e => .ite c (recordWith f skip t) (recordWith f skip e)
  | .loop b c => .loop (recordWith f skip b) c
  | .call n b => .call n (if calls b && plain b && !skip.contains n then framedP (f b) else recordWith f skip b)
  | .frame i b k => .frame i (recordWith f skip b) k
  | .icall i n b nx => .icall i n (if calls b && plain b && !skip.contains n then framedP (f b)
      else recordWith f skip b) (recordWith f skip nx)

/-- `recordWith`, up to `d` functions that save a record nested in one
another. -/
def recordCalls : Nat → Prog isa → (skip : List String := []) → Prog isa
  | 0, c, _ => c
  | d + 1, c, skip => recordWith (fun b => recordCalls d b skip) skip c

end VG.Impl.Frame.X86_64
