module

public import VerifiedGarbage.Impl.Sha256.X86

/-!
# SHA-256 compression on x86 with SHA extensions

Eight XMM registers hold ABEF, CDGH, four message quads, the round operand,
and one temporary. The round constants and the endian mask are loaded from the
table `kTable` (`movdquTbl`), through its address in `edx`, which `symPush`
takes before the loop over the blocks, in a frame of the four bytes below the
return address: the compression function's only use of the stack. The saved
hash vectors live in the existing 112-byte scratch region; the callee-saved
GPRs are preserved.
SHA-NI and SSSE3 are required.
-/

@[expose] public section

namespace VG.Impl.Sha256.X86.ShaNi
open VG.X86
open VG.Spec.Sha256 (K)

def at_ (b : Reg) (d : Nat) : MemOp := { base := b, disp := d }
def msg (i : Nat) : XReg := [.xmm3, .xmm4, .xmm5, .xmm6].getD (i % 4) .xmm3

def kQuad (i : Nat) : BitVec 128 := ofDwords (K i) (K (i + 1)) (K (i + 2)) (K (i + 3))
def bswapMask : BitVec 128 := 0x0c0d0e0f08090a0b0405060700010203#128

/-- The name of the table of constants. -/
def kName : String := "VG_SHA256_SHANI_K"

/-- Word `k` of the table: `K₂ₖ` and `K₂ₖ₊₁` for `k < 32` (`K₂ₖ` in bits
31:0), so that the sixteen bytes at `16i` are `kQuad (4i)`, and the two
halves of `bswapMask` for `k = 32, 33`. -/
def kWord (k : Nat) : BitVec 64 :=
  if k < 32 then K (2 * k + 1) ++ K (2 * k)
  else if k = 32 then 0x0405060700010203#64 else 0x0c0d0e0f08090a0b#64

/-- The table of constants: the round constants, then the byte-swap mask. -/
def kTable : List (BitVec 64) := (List.range 34).map kWord

/-- The sixteen bytes at `d` of the table into `x`, through its address in `edx`. -/
def tbl (x : XReg) (d : Nat) : Instr := .movdquTbl x (at_ .edx d) kName kTable

/-- Initial message quads use the endian mask, from the table. -/
def schedule (i : Nat) : List Instr :=
  if i < 4 then
    [.movdquLoad (msg i) (at_ .edi (16 * i)), tbl .xmm0 256,
     .xop (.bin .pshufb (msg i) .xmm0)]
  else
    [.xop (.bin .sha256msg1 (msg i) (msg (i + 1))),
     .xop (.bin .movdqa .xmm7 (msg (i + 3))),
     .xop (.palignr .xmm7 (msg (i + 2)) 4),
     .xop (.bin .paddd (msg i) .xmm7),
     .xop (.bin .sha256msg2 (msg i) (msg (i + 3)))]

def roundOps (i : Nat) : List Instr :=
  [.xop (.bin .paddd .xmm0 (msg i)),
   .xop (.sha256rnds2 .xmm2 .xmm1),
   .xop (.pshufd .xmm0 .xmm0 0x0e),
   .xop (.sha256rnds2 .xmm1 .xmm2)]

def rounds4 (i : Nat) : List Instr := tbl .xmm0 (16 * i) :: roundOps i

def rounds : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (rounds n) (.block (schedule n ++ rounds4 n))

def saveHash : List Instr :=
  [.movdquStore (at_ .esi 32) .xmm1, .movdquStore (at_ .esi 48) .xmm2]

def finishBlock : List Instr :=
  [.movdquLoad .xmm7 (at_ .esi 32), .xop (.bin .paddd .xmm1 .xmm7),
   .movdquLoad .xmm7 (at_ .esi 48), .xop (.bin .paddd .xmm2 .xmm7),
   .alu .add .edi (.imm 64), .alu .sub .ebp (.imm 1)]

def body : Prog isa :=
  .seq (.block saveHash) (.seq (rounds 16) (.block finishBlock))

def prologue : List Instr := VG.Impl.Sha256.X86.prologue
def epilogue : List Instr := VG.Impl.Sha256.X86.epilogue

def loadState : List Instr :=
  [.movdquLoad .xmm1 (at_ .ebx 0), .movdquLoad .xmm2 (at_ .ebx 16),
   .xop (.pshufd .xmm1 .xmm1 0xb1), .xop (.pshufd .xmm2 .xmm2 0xb1),
   .xop (.bin .movdqa .xmm7 .xmm2), .xop (.bin .punpcklqdq .xmm7 .xmm1),
   .xop (.bin .punpckhqdq .xmm2 .xmm1), .xop (.bin .movdqa .xmm1 .xmm7)]

def load : List Instr := .mov .ebx (.mem (at_ .esp 4)) :: loadState

def store : List Instr :=
  [.xop (.bin .movdqa .xmm7 .xmm1), .xop (.bin .punpckhqdq .xmm7 .xmm2),
   .xop (.bin .punpcklqdq .xmm1 .xmm2), .xop (.pshufd .xmm7 .xmm7 0xb1),
   .xop (.pshufd .xmm1 .xmm1 0xb1),
   .movdquStore (at_ .ebx 0) .xmm7, .movdquStore (at_ .ebx 16) .xmm1]

/-- The table's address into `edx`, in a frame of the four bytes below the
return address. -/
def tableAddr : Prog isa := .frame (.symPush .edx kName) (.block []) (.pop .ecx 1)

def compress : Prog isa :=
  .seq (.block prologue)
    (.seq (.block load)
      (.seq (.ite .e (.block []) (.seq tableAddr (.loop body .ne))) (.block (store ++ epilogue))))
end VG.Impl.Sha256.X86.ShaNi
