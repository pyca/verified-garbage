module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes

/-!
# Go's frames in place of any other function's (AArch64)

`toGo k c` is `c` with the frames Go's assembler writes, in every function it
calls too: one frame a function, with the return address at `sp`, where Go's
unwinder reads it, the caller's frame pointer in the word below, and the
function's data above. One proof serves them all
(`Proof/Framework/AArch64/GoFrames.lean`): what is verified without Go's frames is
verified with them, if every frame in it is one that `toGo` knows (`goOk`).

Each function of Go's runs with its stack pointer 16 bytes below where the other
code's is, but the function's data is at the same addresses: from `sp + 16` up.
A function that keeps data on its stack zeroes it before it returns, so what is
left there is not a secret, and none has to clear the stack of those it called.
-/

@[expose] public section

namespace VG.Impl.Frame.AArch64

open VG.AArch64

/-- `c`, in the frame Go's assembler writes for a function whose `TEXT` declares
`n - 16` bytes: `str x30, [sp, #-n]!`, `stur x29, [sp, #-8]`, `sub x29, sp, #8`,
`c`, `ldur x29, [sp, #-8]`, `ldr x30, [sp], #n`. The code may keep data in the
`n - 16` bytes from `sp + 8`. -/
def goFrame (n : Nat) (c : Prog isa) : Prog isa :=
  .frame (.strLrPre n) (.frame .sturFp (.seq (.block [.subSp .x29 8]) c) .ldurFp) (.ldrLrPost n)

/-- A load or store at the stack pointer, or its address, `δ` bytes further from it. -/
def slot (δ : Nat) : Instr → Instr
  | .addSp d off => .addSp d (off + δ)
  | .ldrSp t off => .ldrSp t (off + δ)
  | .strSp t off => .strSp t (off + δ)
  | i => i

/-- Whether an instruction in a block names neither the frame pointer nor, but to
load, store or take the address at an offset from it, the stack pointer. -/
def slotI : Instr → Bool
  | .addSp d off => !d.isFp && decide (off < 2048)
  | .ldrSp t off | .strSp t off => !t.isFp && decide (off < 16384)
  | i => plainI i

/-- Zeroes the `n` words from `sp + o`, from the link register: before a
function's return, which loads its return address there. -/
def zeroAt (o n : Nat) : List Instr := .movz .x .x30 0 0 :: (List.range n).map fun i => .strSp .x30 (o + 8 * i)

/-- The bytes of data in the frames `c` opens, but for those of the functions it calls. -/
def dataOf : Prog isa → Nat
  | .seq a b | .ite _ a b => max (dataOf a) (dataOf b)
  | .loop b _ => dataOf b
  | .frame (.alloc n) b _ => n + dataOf b
  | _ => 0

/-- Whether code writes the link register, which holds its return address, but by a call. -/
def writesLr : Prog isa → Bool
  | .block is => is.any fun i => clobbers i .x30
  | .seq a b | .ite _ a b => writesLr a || writesLr b
  | .loop b _ | .frame _ b _ => writesLr b
  | .call .. | .icall .. => false

/-- `c`, whose frames hold `n` bytes of data, in the frame of a function of Go's. -/
def goData (n : Nat) (c : Prog isa) : Prog isa := goFrame (n + 32) (.seq c (.block (zeroAt 16 (n / 8))))

/-- A block with `n` bytes of data in a frame of its own, in one of Go's. -/
def goLeaf (n : Nat) (is : List Instr) : Prog isa :=
  .frame (.strLrPre (n + 16)) (.seq (.block (is.map (slot 8))) (.block (zeroAt 8 (n / 8)))) (.ldrLrPost (n + 16))

/-- `c` with Go's frames, where its stack pointer is `k` bytes above the data of the
function's frame that is in use. A function called that keeps data on its stack has
two frame records in place of one: the second stands for the bytes of Go's frame
that hold none. A function that calls none has a frame of its own if it
keeps something else in the link register, which Go's unwinder would take for its
return address. -/
def toGo : Nat → Prog isa → Prog isa
  | k, .block is => .block (is.map (slot (16 + k)))
  | k, .seq a b => .seq (toGo k a) (toGo k b)
  | k, .ite c a b => .ite c (toGo k a) (toGo k b)
  | k, .loop b c => .loop (toGo k b) c
  | k, .frame (.alloc n) b _ => toGo (k - n) b
  | _, .frame i b j => .frame i b j
  | _, .call n (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) (.frame (.pushPair .x29 .x30 16)
      (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16))) (.popPair .x29 .x30 16)) =>
    .call n (goData (dataOf b) (toGo (dataOf b) b))
  | _, .call n (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16)) =>
    .call n (goFrame 16 (toGo 0 b))
  | _, .call n (.frame (.alloc m) (.block is) (.free _)) =>
    .call n (goLeaf m is)
  | _, .call n b => .call n (if writesLr b then .frame (.strLrPre 16) (toGo 16 b) (.ldrLrPost 16) else toGo 0 b)
  | k, .icall i n (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) (.frame (.pushPair .x29 .x30 16)
      (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16))) (.popPair .x29 .x30 16)) nx =>
    .icall i n (goData (dataOf b) (toGo (dataOf b) b)) (toGo k nx)
  | k, .icall i n (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16)) nx =>
    .icall i n (goFrame 16 (toGo 0 b)) (toGo k nx)
  | k, .icall i n (.frame (.alloc m) (.block is) (.free _)) nx =>
    .icall i n (goLeaf m is) (toGo k nx)
  | k, .icall i n b nx =>
    .icall i n (if writesLr b then .frame (.strLrPre 16) (toGo 16 b) (.ldrLrPost 16) else toGo 0 b) (toGo k nx)

/-- Whether `toGo` knows the frames of `c`, where its stack pointer is `k` bytes above the data
of the function's frame in use, and it does not name the frame pointer. -/
def goOk : Nat → Prog isa → Bool
  | _, .block is => is.all slotI
  | k, .seq a b => goOk k a && goOk k b && (dataOf a == 0 || dataOf b == 0)
  | k, .ite c a b => plainC c && goOk k a && goOk k b
  | k, .loop b c => plainC c && goOk k b && dataOf b == 0
  | k, .frame (.alloc n) b (.free m) => n == m && n % 16 == 0 && decide (n ≤ k) && goOk (k - n) b
  | _, .frame .. => false
  | k, .call _ (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) (.frame (.pushPair .x29 .x30 16)
      (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16))) (.popPair .x29 .x30 16)) =>
    k == 0 && dataOf b % 16 == 0 && decide (dataOf b ≤ 208) && goOk (dataOf b) b
  | k, .call _ (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16)) =>
    k == 0 && dataOf b == 0 && goOk 0 b
  | k, .call _ (.frame (.alloc m) (.block is) (.free m')) =>
    k == 0 && leafOk (.frame (.alloc m) (.block is) (.free m')) && decide (m ≤ 224)
  | k, .call _ b => k == 0 && dataOf b == 0 && !calls b && goOk 0 b
  | k, .icall i _ (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) (.frame (.pushPair .x29 .x30 16)
      (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16))) (.popPair .x29 .x30 16)) nx =>
    (k == 0 && dataOf b % 16 == 0 && decide (dataOf b ≤ 208) && goOk (dataOf b) b) && plainT i && goOk k nx
  | k, .icall i _ (.frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b) (.popPair .x29 .x30 16)) nx =>
    (k == 0 && dataOf b == 0 && goOk 0 b) && plainT i && goOk k nx
  | k, .icall i _ (.frame (.alloc m) (.block is) (.free m')) nx =>
    (k == 0 && leafOk (.frame (.alloc m) (.block is) (.free m')) && decide (m ≤ 224)) && plainT i && goOk k nx
  | k, .icall i _ b nx => (k == 0 && dataOf b == 0 && !calls b && goOk 0 b) && plainT i && goOk k nx

open VG.Impl.Scrub.AArch64 (Clear withRet clearCode) in
/-- `c`, whose result has `rb` bits, as a function of Go's returns: with the registers `cl` cleared. -/
def goBody (rb : Nat) (cl : Clear) (c : Prog isa) : Prog isa := withRet rb (.seq c (clearCode false cl))

open VG.Impl.Scrub.AArch64 (Clear) in
/-- `c` with the frame of a function of Go's, those of the functions it calls, and its cleanup. The
stack needs none: each function leaves nothing there that is secret. -/
def goEntry (rb : Nat) (cl : Clear) (c : Prog isa) : Prog isa :=
  if dataOf c = 0 then goFrame 16 (toGo 0 (goBody rb cl c)) else goData (dataOf c) (toGo (dataOf c) (goBody rb cl c))

/-- `goEntry` of code whose functions have no frame records, which Go's frames stand for: with
those of the functions called that call others, nested at most `d` deep. -/
def goCalls (rb d : Nat) (c : Prog isa) : Prog isa :=
  goEntry rb (Impl.Scrub.AArch64.Clear.of (recordCalls d c)) (recordCalls d c)

/-- Whether `goEntry` knows the frames of `c`. -/
def goable (c : Prog isa) : Bool :=
  dataOf c % 16 == 0 && decide (dataOf c ≤ 208) && goOk (dataOf c) c

end VG.Impl.Frame.AArch64
