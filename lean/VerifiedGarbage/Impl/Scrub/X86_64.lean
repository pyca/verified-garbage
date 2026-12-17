module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# Returning without secret residue (x86-64)

`scrubWith v retBits cs c` runs `c`, then clears everything `c` may have left
where its Rust caller cannot clear it (`X86_64.NoResidue`):

* the SSE registers, with `pxor x, x` (`v = .sse`, for code without VEX or
  EVEX instructions, which leaves their upper halves as the caller left
  them) or `vpxor x, x, x` (`v = .avx`, which also zeroes bits 511:128 of
  `zmm0`–`zmm15`); with `v = .evex`, for code that may write `zmm16`–`zmm31`
  or MXCSR, those registers too (`vpxorq z, z, z`), and MXCSR's status
  flags and reserved bits (`mxFix`), which leaves in it its control bits,
  those the code keeps (`abiPreserved`), with every status flag set, so
  that the flags code before it set stay set for the code after it (with
  the default control bits, that is `0x1FBF`, Intel's mitigation of MCDT:
  see "MCDT" in `TCB/X86_64/Isa.lean`);
* the stack below the stack pointer, within its `cs.sum` bytes (the stack
  `c`'s frames and calls use), in nested frames of the sizes `cs` (each
  less than a page, as `subRsp` requires), of a function of their own
  below the top 8 bytes, which its call's return address takes (`wipeC`),
  so that the function moves the stack pointer only for its own frames:
  the granules (16 bytes of `xmm0`,
  or 32 of `ymm0` for two, in a loop where there are many in a row (`chunk`),
  or the 8 bytes of `r11` at the bottom of a frame whose size is not a
  multiple of 16) at the offsets `ks` from the bottom, each frame from its
  top down. The granules are those an analysis of `c` finds may hold
  secrets (all of them, if `ks` lists them all): stack `c` itself wrote, so
  the stores touch no page `c` did not;
* the caller-saved general-purpose registers, with `xor r32, r32`, but the
  `retBits` low bits of `rax`, the result, whose upper bits it zeroes; the
  last `xor` leaves known flags.
-/

@[expose] public section

namespace VG.Impl.Scrub.X86_64

open VG.X86_64

/-- How the vector registers are cleared. -/
inductive VecLevel
  /-- `pxor`: for code that leaves bits 511:128 of the vector registers. -/
  | sse
  /-- `vpxor` (VEX.128): zeroes bits 511:128 of `zmm0`–`zmm15` too. -/
  | avx
  /-- As `avx`, with `vpxorq` (EVEX.512) of `zmm16`–`zmm31` and MXCSR's
  status flags cleared: for code that may write those. -/
  | evex
  deriving DecidableEq, Repr

def xregs : List XReg :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
   .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

def hregs : List HReg :=
  [.xmm16, .xmm17, .xmm18, .xmm19, .xmm20, .xmm21, .xmm22, .xmm23,
   .xmm24, .xmm25, .xmm26, .xmm27, .xmm28, .xmm29, .xmm30, .xmm31]

def zeroX : VecLevel → XReg → Instr
  | .sse, x => .xop (.bin .pxor x x)
  | .avx, x => .vop (.vbin .vpxor .l128 x x x)
  | .evex, x => .vop (.vbin .vpxor .l128 x x x)

/-- `vpxorq zmm, zmm, zmm`, of one of `zmm16`–`zmm31`. -/
def zeroH (h : HReg) : Instr := .e5op (.bin .vpxorq (.hi h) (.hi h) (.hi h))

/-- `zmm16`–`zmm31` zeroed, at the level `evex` alone. -/
def clearHigh : VecLevel → List Instr
  | .evex => hregs.map zeroH
  | _ => []

/-- At the level `evex`: MXCSR with its status flags (bits 5:0) set, which
nothing else clears, and its reserved bits (31:16,
as the code that restores it clears them: see "MXCSR" in
`TCB/X86_64/Isa.lean`) cleared, through 8 bytes of a frame of 16 below
the stack pointer; `r11` is left zero, as the wipe expects it. It is for code
that loads MXCSR, which no generated code but `vg_mcdt_enter` may
(`ci/check_mcdt.py`), so no generated code has it. It is Intel's sequence
around the instructions MCDT affects, around none: `stmxcsr` saves MXCSR,
whose saved value is masked and has its flags set (`and`, `or`); the
prologue loads `0x1FBF`; and the epilogue loads the saved value. -/
def mxFix : VecLevel → Prog isa
  | .evex => .frame (.subRsp 16) (.block [.stmxcsr { base := .rsp }, .mov32 .r11 (.mem { base := .rsp }),
      .alu32 .and .r11 (.imm 0xFFC0), .alu32 .or .r11 (.imm 0x3F), .store32 { base := .rsp } .r11,
      .mov32 .r11 (.imm 0x1FBF), .store32 { base := .rsp, disp := 4 } .r11,
      .ldmxcsr { base := .rsp, disp := 4 }, .lfence, .lfence, .ldmxcsr { base := .rsp },
      .alu32 .xor .r11 (.reg .r11)]) (.addRsp 16)
  | _ => .block []

def clearVec (v : VecLevel) : List Instr := xregs.map (zeroX v)

/-- `xor r32, r32`. -/
def zeroR (r : Reg) : Instr := .alu32 .xor r (.reg r)

/-- The caller-saved general-purpose registers but `rax`. -/
def scratchRegs : List Reg := [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- Clear the bits of `rax` above a result of `retBits` bits. -/
def retFix (retBits : Nat) : List Instr :=
  if retBits = 0 then [zeroR .rax]
  else if retBits < 32 then [.alu32 .and .rax (.imm (BitVec.ofNat 32 (2 ^ retBits - 1)))]
  else if retBits = 32 then [.mov32 .rax (.reg .rax)]
  else []

/-- `movdqu [rsp + off], xmm0`. -/
def zero16 (off : Nat) : Instr := .movdquStore { base := .rsp, disp := (off : Int) } .xmm0

/-- `vmovdqu [rsp + off], ymm0`. -/
def zero32 (off : Nat) : Instr := .vmovdquStore .l256 { base := .rsp, disp := (off : Int) } .xmm0

/-- Whether the wipe may store 32 bytes at a time, from `ymm0`: at every
level but `sse`, whose zeroing of `xmm0` (`zeroX`) zeroes `ymm0`. -/
def VecLevel.wide : VecLevel → Bool
  | .sse => false
  | _ => true

/-- `zero16` at `base + 16 * k`, unless its offset from the bottom of the
wiped stack (`off` plus its offset in the frame) is not in `ks`. -/
def store1 (ks : List Nat) (off base k : Nat) : List Instr :=
  if ks.contains (off + base + 16 * k) then [zero16 (base + 16 * k)] else []

/-- The 16-byte granules at `base + 16 * (k - 1)`, …, `base + 16`, `base`
zeroed, from the top down, but those whose offset from the bottom of the
wiped stack is not in `ks`: each with `zero16`, or, if `w`, a granule and the
one below it, both in `ks`, with one `zero32`. -/
def stores16 (w : Bool) (ks : List Nat) (off base : Nat) : Nat → List Instr
  | 0 => []
  | 1 => store1 ks off base 0
  | k + 2 =>
    if w && ks.contains (off + base + 16 * (k + 1)) && ks.contains (off + base + 16 * k) then
      zero32 (base + 16 * k) :: stores16 w ks off base k
    else store1 ks off base (k + 1) ++ stores16 w ks off base (k + 1)

/-- The 8-byte store at `rsp` of a chunk whose size is not a multiple of 16,
if its offset `off` from the bottom of the wiped stack is in `ks`. -/
def store8s (ks : List Nat) (off b : Nat) : List Instr :=
  if b % 16 = 8 && ks.contains off then [.store { base := .rsp } .r11] else []

/-- Zero the `b` bytes at `rsp` (offset `off` from the bottom of the wiped
stack) from the top down, in 16-byte granules (and one 8-byte one at the
bottom, if `b` is not a multiple of 16), those whose offset is in `ks`. -/
def chunkStores (w : Bool) (ks : List Nat) (off b : Nat) : List Instr :=
  stores16 w ks off (b % 16) (b / 16) ++ store8s ks off b

/-- Zero 16 bytes (32, if `w`) at `rsp + rcx + d`. -/
def zeroAt (w : Bool) (d : Int) : Instr :=
  if w then .vmovdquStore .l256 { base := .rsp, index := some .rcx, disp := d } .xmm0
  else .movdquStore { base := .rsp, index := some .rcx, disp := d } .xmm0

/-- The bytes a store of a loop zeroes. -/
def loopW (w : Bool) : Nat := if w then 32 else 16

/-- One iteration of `zeroLoop`: four stores, from the top down, and `rcx`
less the bytes they zero. -/
def loopBody (w : Bool) (base : Nat) : List Instr :=
  [zeroAt w ((base : Int) - 1 * loopW w), zeroAt w ((base : Int) - 2 * loopW w),
    zeroAt w ((base : Int) - 3 * loopW w), zeroAt w ((base : Int) - 4 * loopW w),
    if w then .alu32 .add .rcx (.imm 0xFFFFFF80) else .alu32 .sub .rcx (.imm 64)]

/-- Zero the `n * (4 * loopW w)` bytes at `rsp + base`, from the top down, in
`n` iterations, which `rcx` counts (0 after). -/
def zeroLoop (w : Bool) (base n : Nat) : Prog isa :=
  .seq (.block [.mov32 .rcx (.imm (BitVec.ofNat 32 (n * (4 * loopW w))))]) (.loop (.block (loopBody w base)) .ne)

/-- How many of the `k` granules at offset `o` from the bottom of the wiped
stack, from the top down, are in `ks`, up to the first that is not. -/
def runLen (ks : List Nat) (o : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if ks.contains (o + 16 * k) then runLen ks o k + 1 else 0

/-- The granules of one iteration of a loop. -/
def loopG (w : Bool) : Nat := if w then 8 else 4

/-- The fewest granules in a row (1024 bytes) that a loop zeroes: fewer take
little more code as stores, and no branch. -/
def loopMin : Nat := 64

/-- The fewest granules in a row (256 bytes) that the loop zeroes in the
cleanup of a function that runs once per key generation, signature,
verification or key derivation (its `Fn` definition passes it: `lm`), whose
own work costs so much more than the loop's branch that the shorter code
is what is left to gain. -/
def loopMinCold : Nat := 16

/-- `stores16`, but runs of at least `lm` granules (and at least one
iteration's) are zeroed by `zeroLoop`, all but the last few. `f` bounds the
pieces. -/
def zeroRuns (lm : Nat) (w : Bool) (ks : List Nat) (off base : Nat) : Nat → Nat → Prog isa
  | 0, k => .block (stores16 w ks off base k)
  | f + 1, k =>
    let r := runLen ks (off + base) k
    if k = 0 then .block []
    else if lm ≤ r ∧ loopG w ≤ r then
      let j := k - r / loopG w * loopG w
      .seq (zeroLoop w (base + 16 * j) (r / loopG w)) (zeroRuns lm w ks off base f j)
    else
      let j := k - max 1 r
      .seq (.block (stores16 w ks off (base + 16 * j) (k - j))) (zeroRuns lm w ks off base f j)

/-- `chunkStores`, with loops for the runs of at least `lm` granules if
`lp`, which leave `rcx` zero. -/
def chunk (lm : Nat) (lp w : Bool) (ks : List Nat) (off b : Nat) : Prog isa :=
  if lp && lm ≤ b / 16 then
    .seq (zeroRuns lm w ks off (b % 16) (b / 16) (b / 16)) (.block (store8s ks off b))
  else .block (chunkStores w ks off b)

/-- Zero the granules `ks` of the stack below `rsp`, in nested frames of the
sizes `cs`, with loops (`chunk`) if `lp`. -/
def wipe (lm : Nat) (lp w : Bool) (ks : List Nat) : List Nat → Prog isa
  | [] => .block []
  | b :: bs => .frame (.subRsp b) (.seq (chunk lm lp w ks bs.sum b) (wipe lm lp w ks bs)) (.addRsp b)

/-- `wipe lm lp w ks cs`, but for chunks `8 :: bs` (`chunksA`) the top 8
bytes are the return address of a call of the function `nm`, whose code is
the wipe of the chunks below them, `bs`: the function the wipe ends
moves the stack pointer only for its own frames, and the wipe's frames are
`nm`'s (one, for less than a page). Not for 8 bytes alone: a call of a
function that does nothing (`.call nm (.block [])`) is what code with a
stub for the functions it calls holds in their place (`Fill`). What the top 8 bytes held is gone as
surely as if zeroed: the return address is the next of the unknowns, the
same in two runs. `nm` must name this code alone (`wipeName`). With no
granules to zero (`ks = []`) there is nothing: a frame that stores nothing
only releases bytes two runs already agree on. -/
def wipeC (nm : String) (lm : Nat) (lp w : Bool) (ks : List Nat) (cs : List Nat) : Prog isa :=
  if ks = [] then .block [] else
  match cs with
  | b :: bs => if b = 8 ∧ bs ≠ [] then .call nm (wipe lm lp w ks bs) else wipe lm lp w ks (b :: bs)
  | [] => wipe lm lp w ks []

/-- Chunks of at most 4080 bytes (`fuel` of them at most) summing to `n`. -/
def chunksAux : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, n + 1 => if n + 1 ≤ 4080 then [n + 1] else 4080 :: chunksAux f (n + 1 - 4080)

def chunks (n : Nat) : List Nat := chunksAux (n / 4080 + 1) n

/-- The clearing: the SSE registers `xs`, at the level `evex` `zmm16`–`zmm31`
too, and the general-purpose registers
`ps` (`xmm0` and `r11`, which the wipe stores, if it stores any), at the
level `f` `evex` (by default `v`) MXCSR's status flags, the stack, with loops
if `lp` (by default if `gs` has `rcx`, in which they count),
then the result's upper bits and the general-purpose registers `gs`. The
loops zero the runs of at least `lm` granules. Code
that leaves the same MXCSR in two runs along the same path needs no `mxFix`
(`f` below `evex`), even if it writes `zmm16`–`zmm31`. -/
def scrubTail (nm : String) (v : VecLevel) (retBits : Nat) (xs : List XReg) (ps gs : List Reg) (ks cs : List Nat)
    (f : VecLevel := v) (lp : Bool := gs.contains .rcx) (lm : Nat := loopMin) : Prog isa :=
  .seq (.block (xs.map (zeroX v) ++ clearHigh v ++ ps.map zeroR))
    (.seq (mxFix f) (.seq (wipeC nm lm lp v.wide ks cs) (.block (retFix retBits ++ gs.map zeroR))))

/-- `c`, then the clearing, whose wipe below the top 8 bytes is the
function `nm`'s (`wipeC`). -/
def scrubWith (nm : String) (v : VecLevel) (retBits : Nat) (xs : List XReg) (ps gs : List Reg) (ks cs : List Nat) (c : Prog isa)
    (f : VecLevel := v) (lm : Nat := loopMin) : Prog isa :=
  .seq c (scrubTail nm v retBits xs ps gs ks cs f (lm := lm))

/-! ## What to clear

Only what `c` may have written: a register it never writes holds what it
held on entry (`Proof/Framework/X86_64/Scrub.lean`). -/

/-- Whether an instruction may write a vector register (as `KeepReg.writesVec`). -/
def writesVec : Instr → Bool
  | .movdquLoad .. | .movdquTbl .. | .xop _ | .vop _ | .vmovdquLoad .. | .vmovdquTbl .. | .vmovdqu32Tbl .. | .vbroadcasti128 .. | .vmovqLoad .. | .vpbroadcastqLoad .. | .vbinLoad ..
  | .zop _
  | .vmovdqu32Load .. | .vbroadcasti32x4 .. | .vbroadcasti32x4H .. | .zbcst .. | .vpbroadcastdZ .. | .vmovshdupLoad .. | .zbcstd .. | .vpmadd52Load ..
  | .eop _ | .evLoad .. | .evMadd52Load .. | .kLoad .. | .kLoad8 ..
  | .e5op _ | .evMaskAddQ .. | .evBroadcastLoad .. | .e5InsertLoad .. | .e5Load .. | .e5Broadcast .. | .vpcompressw ..
  | .vpblendmq .. | .kBroadcastLoad .. => true
  | _ => false

/-- `r11`, if the wipe stores it. -/
def psOf (ks : List Nat) : List Reg := if ks = [] then [] else [.r11]

/-! ## The opmask registers

The opmask registers `k0`–`k7` are caller-saved (System V x86-64 psABI) and
the caller cannot read them: code that writes one ends, after its clearing,
with `kxorw k, k, k` of each one it may write, which zeroes it (`kSeq`), and
code that writes none ends as before. -/

/-- The opmask registers an instruction may write, a bit for each
(`KReg.ctorIdx`): `k1` for the fused masked forms (the `kmovw`, `kmovq` or
`kmovd` that sets their mask, the comparison into `k1`, or their trailing
`kxorw k1, k1, k1`), and the destination of `kmovw k, r32` and `kxorw`. -/
def kWrites : Instr → Nat
  | .kLoad .. | .kStore .. | .kLoad8 .. | .kStore8 .. | .vpcmpltuw .. | .vpcompressw .. | .evCmpUq ..
  | .evMaskAddQ .. => 2
  | .kmovwK d _ | .kxorw d _ _ => Nat.pow 2 d.ctorIdx
  | _ => 0

/-- The opmask registers some instruction of `is` may write. -/
def kMaskL : List Instr → Nat
  | [] => 0
  | i :: is => Nat.lor (kWrites i) (kMaskL is)

/-- The opmask registers code may write, a bit for each: those of its
instructions, its frames' and those of the functions it calls. -/
def kMask : Prog isa → Nat
  | .block is => kMaskL is
  | .seq a b => Nat.lor (kMask a) (kMask b)
  | .ite _ t e => Nat.lor (kMask t) (kMask e)
  | .loop b _ => kMask b
  | .call _ b => kMask b
  | .frame i b j => Nat.lor (kWrites i) (Nat.lor (kMask b) (kWrites j))
  | .icall i _ b n => Nat.lor (kWrites i) (Nat.lor (kMask b) (kMask n))

/-- The opmask registers code may write, in order. Irreducible, so that the
elaborator, unifying two cleanups, compares the code rather than walk it. -/
@[irreducible] def kRegsOf (c : Prog isa) : List KReg :=
  [.k0, .k1, .k2, .k3, .k4, .k5, .k6, .k7].filter fun k => Nat.testBit (kMask c) k.ctorIdx

/-- `kxorw k, k, k` of each opmask register of `kc`, which zeroes it. -/
def kClear (kc : List KReg) : List Instr := kc.map fun k => .kxorw k k k

/-- `c`, then the zeroing of the opmask registers `kc` (`c` itself if there
are none). -/
def kSeq (c : Prog isa) : List KReg → Prog isa
  | [] => c
  | k :: kc => .seq c (.block (kClear (k :: kc)))

end VG.Impl.Scrub.X86_64
