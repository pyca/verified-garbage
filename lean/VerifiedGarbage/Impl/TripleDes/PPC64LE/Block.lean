module

public import VerifiedGarbage.Impl.TripleDes.PPC64LE.Common
public import VerifiedGarbage.Impl.TripleDes.PPC64LE.Feistel
public import VerifiedGarbage.Spec.TripleDes

/-!
# Scalar Triple DES blocks on PPC64LE

`block` (schedule = r3, data = r4, scratch = r5, direction = r6): one
function for both directions, which takes the offset of the first round key
of decryption in the schedule in `r6`, 0 to encrypt and 376 to decrypt
(`dirOff`). The two 32-bit Feistel halves stay in `r14` (L) and `r15` (R).
Each round is `feistel` (`Feistel.lean`), which looks the eight S-boxes up
at once in the 64 lanes of a word, with words of constants that the block
first stores in slots 15–61 of the scratch buffer (`storeConsts`). The three
passes share IP and FP, and one loop runs them, with the pass's first key
and its step chosen by the passes left. Decryption's keys are encryption's
in reverse, so a pass whose first key is at `E` with step `±8` when
encrypting starts at `376 - E` with step `∓8` when decrypting: the block
first sets `r26` to `r3 + r6` and `r27` to the step of encryption's first
pass, 8 or −8 (`dirSetup`), and each pass's start is `r26` plus 0, 31 or 32
times `r27` (`passStart`), with no branch on the direction. `r16` counts
the rounds, `r17` points at the round key, `r18` holds the key step and
`r19` the passes left. Slots 0–14 of the scratch buffer save `r14`–`r28`.
`r29`–`r31` are never written, so that a caller can keep public values
(ECB's count of blocks, a mode's pointers and count) in them across a call:
the taint analysis cannot follow a value through memory. Round counters, key
addresses and the direction are public.
-/

@[expose] public section

namespace VG.Impl.TripleDes.PPC64LE

open VG.PPC64LE
open VG.Spec.TripleDes (Direction)

def savedRegs : List Reg := [.r14, .r15, .r16, .r17, .r18, .r19, .r20, .r21, .r22, .r23, .r24,
  .r25, .r26, .r27, .r28]

def blockSave : List Instr := savedRegs.zipIdx.map fun (r, i) => .store .d r .r5 (8 * i)
def blockRestore : List Instr := savedRegs.zipIdx.map fun (r, i) => .load .d r .r5 (8 * i)

/-- Load the block big-endian, apply IP, and split it into L and R. -/
def blockLoad : List Instr :=
  ([.li .r6 0, .loadRev .d .r7 .r4 .r6] : List Instr) ++
    permuteCode Spec.TripleDes.ip 64 .r8 .r7 .r9 .r10 ++
    ([.lsr .d .r14 .r8 32, .rotr .w .r15 .r8 0] : List Instr)

def swapHalves : List Instr := [rr .r6 .r14, rr .r14 .r15, rr .r15 .r6]

def roundBody : List Instr := feistel ++ swapHalves

/-- The next round key, `r18` bytes on, and the round counted. -/
def roundAdvance : List Instr := [.add .r17 .r17 .r18, .subi .r16 .r16 1]

/-- The offset of decryption's first round key in the schedule, 376 = 47 · 8: the
block's direction argument, 0 to encrypt and 376 to decrypt. -/
def dirOff (d : Direction) : Nat := if d = .encrypt then 0 else 376

/-- `r26 := r3 + r6`, the first key of the first pass, and `r27 := 8 - 16 (r6 >> 8)`, its
step (8 to encrypt, −8 to decrypt), through `r28`. -/
def dirSetup : List Instr :=
  [.add .r26 .r3 .r6, .lsr .d .r28 .r6 8, .lsl .r28 .r28 4, imm .r27 8, .sub .r27 .r27 .r28]

/-- The start of the pass with `left` passes left (3, 2, 1): its first key at `r26` plus 0,
31 or 32 times `r27` and its step `r27`, `-r27` or `r27`, through `r20`; sixteen rounds. -/
def passStart : Nat → List Instr
  | 3 => [rr .r17 .r26, rr .r18 .r27, imm .r16 16]
  | 2 => [.lsl .r20 .r27 5, .sub .r18 .r20 .r27, .add .r17 .r26 .r18, .sub .r18 .r18 .r20, imm .r16 16]
  | _ => [.lsl .r20 .r27 5, .add .r17 .r26 .r20, rr .r18 .r27, imm .r16 16]

/-- The component and direction of the pass with `left` passes left (3, 2, 1). -/
def passOf (d : Direction) (left : Nat) : Nat × Direction :=
  match d, left with
  | .encrypt, 3 => (0, .encrypt)
  | .encrypt, 2 => (1, .decrypt)
  | .encrypt, _ => (2, .encrypt)
  | .decrypt, 3 => (2, .decrypt)
  | .decrypt, 2 => (1, .encrypt)
  | .decrypt, _ => (0, .decrypt)

/-- Choose the pass's first key and step by the passes left. -/
def passSelect : Prog isa :=
  .seq (.block [.subi .r20 .r19 3])
    (.ite (.zero .d .r20) (.block (passStart 3))
      (.seq (.block [.subi .r20 .r19 2])
        (.ite (.zero .d .r20) (.block (passStart 2)) (.block (passStart 1)))))

def passCountAdvance : List Instr := [.subi .r19 .r19 1]

def pass : Prog isa :=
  .seq passSelect
    (.seq (.loop (.block (roundBody ++ roundAdvance)) (.nonzero .d .r16))
      (.block (swapHalves ++ passCountAdvance)))

def blockBody : Prog isa :=
  .seq (.block [imm .r19 3]) (.loop pass (.nonzero .d .r19))

/-- Join R and L, apply FP, and store the block big-endian. -/
def blockStore : List Instr :=
  ([.rotr .d .r6 .r14 32, .logic .xor .r6 .r6 .r15] : List Instr) ++
    permuteCode Spec.TripleDes.fp 64 .r8 .r6 .r9 .r10 ++
    ([.li .r7 0, .storeRev .d .r8 .r4 .r7] : List Instr)

def block : Prog isa :=
  .seq (.block (blockSave ++ dirSetup ++ storeConsts roundConsts constOff ++ blockLoad))
    (.seq blockBody (.block (blockStore ++ blockRestore)))

end VG.Impl.TripleDes.PPC64LE
