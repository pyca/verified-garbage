module

public import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.WitnessCut
public import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.WitnessRange
public import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.Load
public import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.Montgomery
public import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.Sieve
public import VerifiedGarbage.Impl.Ffdh.X86_64.ParameterCandidate.Residue

/-! # One FFDH parameter candidate on x86-64

The outer 32-word header keeps the arguments and random-tape position.
The shared Miller–Rabin workspace follows it. Its normal link at slot 16
points back to the outer header and survives every prepared round call.
The output buffer temporarily holds q and sampled witnesses; p is restored
from the original random prefix only when needed.

The candidate is `Spec.Ffdh.sievedParameterCandidate`: p's shape and
generator congruence, then RSA's trial division of p and of q by its table's
first 512 entries (1024 above 1024 bits, `Spec.RsaKeyGen.obviouslyComposite`
for the requested width), then the witnesses of
`Spec.Ffdh.screenedParameterWitnesses`: one for p, all of q's, then p's
other `primeChecks − 1`, each phase in a workspace of its modulus's width.
-/

@[expose] public section

namespace VG.Impl.Ffdh.X86_64.ParameterCandidate

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Rsa.X86_64
open Crt (ws stk sLink leave wsNew)
open VG.Impl.RsaKeyGen.X86_64.Candidate (kFlag)

def oOut : Nat := 6
def oLen : Nat := 7
def oUsedP : Nat := 8
def oBits : Nat := 9
def oGen : Nat := 10
def oRandStart : Nat := 11
def oRandPtr : Nat := 12
def oRandLeft : Nat := 13
def oUsed : Nat := 14
def oWitnessBits : Nat := 15
def oWitnessLen : Nat := 16
def oChecks : Nat := 17
def oIndex : Nat := 18
def oStatus : Nat := 19
def oInner : Nat := 20

/-- The requested width, from the outer header through the link, for the
sieve's count: p's, for q as well. -/
def sieveBits : List Instr := [.mov .rax (.mem (hdr sLink)), .mov .rdx (.mem (ws .rax oBits))]

/-- Oddness, then the sieve: ZF means acceptance. -/
def primeCheckInline : Prog isa := .seq (.block oddTest) (.ite .e (.seq (.block sieveBits) sieve) (.block []))

/-- Oddness, then the table's first words (`sieveFirst`): ZF means neither
rejects the candidate. -/
def earlyCheckInline : Prog isa := .seq (.block oddTest) (.ite .e sieveFirst (.block []))

/-- Share the whole checks, including their small-prime tables. -/
def primeCheck : Prog isa := .call "vg_ffdh_prime_check" primeCheckInline
def earlyCheck : Prog isa := .call "vg_ffdh_early_check" earlyCheckInline

/-- Save the ABI arguments and callee-saved registers in the outer header. -/
def entry : List Instr :=
  [.mov .rax (.mem (stk 2)), .mov .r10 (.mem (stk 1))] ++ Domain.save .rax ++
  [.mov32 .r8 (.reg .r8), .store (ws .rax oOut) .rdi, .store (ws .rax oLen) .rsi,
   .store (ws .rax oUsedP) .rdx, .store (ws .rax oBits) .rcx, .store (ws .rax oGen) .r8,
   .store (ws .rax oRandStart) .r9, .store (ws .rax oRandPtr) .r9,
   .store (ws .rax oRandLeft) .r10, .alu32 .xor .r10 (.reg .r10), .store (ws .rax oUsed) .r10,
   .store (ws .rax oStatus) .r10, .mov .rdi (.reg .rax)]

def status (n : Nat) : Prog isa :=
  .block [.mov32 .rax (.imm (BitVec.ofNat 32 n)), .store (hdr oStatus) .rax]

def innerStatus (n : Nat) : Prog isa := .seq (.block [leave]) (status n)

/-- Reconstruct p without consuming any additional randomness. -/
def shapeOriginal : Prog isa := seqs [
  .block [.mov .rbp (.reg .rdi), .mov .rax (.mem (hdr oOut)), .mov .rsi (.mem (hdr oRandStart)),
    .mov .rcx (.mem (hdr oLen)), .mov .rdx (.mem (hdr oBits)), .mov .rdi (.reg .rax)],
  shape, .block [.mov .rdi (.reg .rbp)]]

def halveOutput : Prog isa := seqs [
  .block [.mov .rbp (.reg .rdi), .mov .rax (.mem (hdr oOut)), .mov .rcx (.mem (hdr oLen)), .mov .rdi (.reg .rax)],
  halve, .block [.mov .rdi (.reg .rbp)]]

/-- Consume p's initial random prefix. -/
def consumeCandidate : List Instr :=
  [.mov .rcx (.mem (hdr oLen)), .mov .rax (.mem (hdr oRandPtr)), .alu .add .rax (.reg .rcx),
   .store (hdr oRandPtr) .rax, .mov .rax (.mem (hdr oRandLeft)), .alu .sub .rax (.reg .rcx),
   .store (hdr oRandLeft) .rax, .store (hdr oUsed) .rcx]

/-- Which of its modulus's witnesses a phase draws: all of them, p's first
alone, or p's others (`Spec.Ffdh.screenedParameterWitnesses`). -/
inductive Checks where
  | all
  | first
  | rest

/-- The phase's witness count from `primeChecks` in RAX. -/
def Checks.code : Checks → List Instr
  | .all => []
  | .first => [.mov32 .rax (.imm 1)]
  | .rest => [.alu .sub .rax (.imm 1)]

/-- Width and witness policy for the bit length already in RDX. -/
def phaseWidth (c : Checks) : List Instr :=
  [.store (hdr oWitnessBits) .rdx, .mov .rcx (.reg .rdx), .alu .add .rcx (.imm 7), .shift .shr .rcx 3,
   .store (hdr oWitnessLen) .rcx, .mov32 .rax (.imm 64), .mov32 .rcx (.imm 128),
   .alu .cmp .rdx (.imm 2049), .cmov .ae .rax (.reg .rcx)] ++ c.code ++ [.store (hdr oChecks) .rax,
   .mov .rax (.reg .rdi), .alu .add .rax (.imm 256)]

/-- Set the actual modulus width and independent uniform-witness count. -/
def phaseHead (q : Bool) (c : Checks) : List Instr :=
  [.mov .rdx (.mem (hdr oBits))] ++ (if q then [.alu .sub .rdx (.imm 1)] else []) ++ phaseWidth c

def phaseSetup (q : Bool) (c : Checks) : Prog isa := .seq (.block (phaseHead q c))
  (.seq (seqs (wsNew oInner oWitnessLen)) (.block [.mov .rdi (.mem (hdr oInner))]))

/-- Load the p-sized output buffer using this modulus's own word width. -/
def loadOutput : Prog isa := .seq
  (.block [.mov .rax (.mem (hdr sLink)), .mov .rsi (.mem (ws .rax oOut)), .mov .rcx (.mem (ws .rax oLen))])
  loadCandidate

/-- The available tape is tested before any sampled bytes are read. -/
def drawHead : List Instr :=
  [.mov .rax (.mem (hdr sLink)), .mov .rcx (.mem (ws .rax oRandLeft)),
   .alu .cmp .rcx (.mem (ws .rax oWitnessLen))]

/-- Terminate the rejection loop with status 0 and ZF clear. -/
def drawShort : List Instr :=
  [.mov .rax (.mem (hdr sLink)), .alu32 .xor .rdx (.reg .rdx), .store (ws .rax oStatus) .rdx, .alu .cmp .rdx (.imm 1)]

/-- Advance the tape and switch temporarily to the witness byte buffer. -/
def drawSetup : List Instr :=
  [.mov .rax (.mem (hdr sLink)), .mov .rsi (.mem (ws .rax oRandPtr)),
   .mov .rcx (.mem (ws .rax oWitnessLen)), .mov .rdx (.mem (ws .rax oWitnessBits)),
   .mov .r8 (.reg .rsi), .alu .add .r8 (.reg .rcx), .store (ws .rax oRandPtr) .r8,
   .mov .r8 (.mem (ws .rax oRandLeft)), .alu .sub .r8 (.reg .rcx), .store (ws .rax oRandLeft) .r8,
   .mov .r8 (.mem (ws .rax oUsed)), .alu .add .r8 (.reg .rcx), .store (ws .rax oUsed) .r8,
   .mov .rbp (.reg .rdi), .mov .rdi (.mem (ws .rax oOut))]

/-- Return to the modulus workspace and load the masked witness. -/
def drawLoad : List Instr :=
  [.mov .rdi (.reg .rbp), .mov .rax (.mem (hdr sLink)), .mov .rsi (.mem (ws .rax oOut)),
   .mov .rcx (.mem (ws .rax oWitnessLen))]

/-- MOV and STORE preserve the range check's ZF, which drives rejection. -/
def drawFinish : List Instr :=
  [.mov .rax (.mem (hdr sLink)), .mov32 .rdx (.imm 1), .store (ws .rax oStatus) .rdx]

def cutRestore : Prog isa := .seq witnessCut (.block drawLoad)

def cutLoad : Prog isa := .seq cutRestore (loadNumber aXm)

def drawPrefix : Prog isa := .seq (.block drawSetup) cutLoad

def drawSample : Prog isa := seqs [drawPrefix, witnessRange, .block drawFinish]

def drawBody : Prog isa := .seq (.block drawHead) (.ite .b (.block drawShort) drawSample)

/-- Retry out-of-range witnesses until acceptance or exhaustion of the tape. -/
def drawWitness : Prog isa := .loop drawBody .e

def roundFail : List Instr :=
  [.mov .rax (.mem (hdr sLink)), .mov32 .rdx (.imm 2), .store (ws .rax oStatus) .rdx]

/-- Count only accepted, passing rounds. Status 4 requests another witness. -/
def roundPass : List Instr :=
  [.mov .r9 (.mem (hdr sLink)), .mov .rcx (.mem (ws .r9 oIndex)), .alu .add .rcx (.imm 1),
   .store (ws .r9 oIndex) .rcx, .alu .cmp .rcx (.mem (ws .r9 oChecks)),
   .mov32 .rax (.imm 4), .mov32 .rdx (.imm 1), .cmov .ae .rax (.reg .rdx), .store (ws .r9 oStatus) .rax]

def roundResult : Prog isa := .seq
  (.block [.mov .rax (.mem (hdr kFlag)), .alu .test .rax (.reg .rax)])
  (.ite .e (.block roundFail) (.block roundPass))

variable (mul : Nat → Nat → Nat → Prog isa) (preparation round : Prog isa)

def statusTest : List Instr :=
  [.mov .rax (.mem (hdr sLink)), .mov .rcx (.mem (ws .rax oStatus)), .alu .test .rcx (.reg .rcx)]

def statusMore : List Instr :=
  [.mov .rax (.mem (hdr sLink)), .mov .rcx (.mem (ws .rax oStatus)), .alu .cmp .rcx (.imm 4)]

def roundRun : Prog isa := .seq (.block statusTest)
  (.ite .e (.block []) (.seq (witnessRound mul round) roundResult))

def roundBody : Prog isa := seqs [drawWitness, roundRun mul round, .block statusMore]

def roundInit : List Instr :=
  [.mov .rax (.mem (hdr sLink)), .alu32 .xor .rcx (.reg .rcx), .store (ws .rax oIndex) .rcx]

/-- The round count is per modulus, so a 2049-bit p uses 128 rounds while
its 2048-bit q uses 64. -/
def rounds : Prog isa := .seq (.block roundInit)
  (.loop (roundBody mul round) .e)

/-- Shared modulus preparation and uniform witness policy for both phases. -/
def modulusPolicy : Prog isa := .seq preparation (rounds mul round)

/-- Return to the outer frame and test whether a modulus passed. -/
def leaveStatus : Prog isa := .block [leave, .mov .rax (.mem (hdr oStatus)), .alu .cmp .rax (.imm 1)]

/-- One modulus's witnesses: `prep` puts the modulus in the output buffer,
then its phase's witnesses; `next` runs once they pass. -/
def phaseTest (prep : Prog isa) (q : Bool) (c : Checks) (next : Prog isa) : Prog isa :=
  seqs [prep, phaseSetup q c, loadOutput, modulusPolicy mul preparation round, leaveStatus, .ite .e next (.block [])]

/-- p's other witnesses, last; restore p again for output. -/
def testP : Prog isa := phaseTest mul preparation round shapeOriginal false .rest shapeOriginal

/-- All of q's witnesses, from q made again from p. -/
def testQ : Prog isa := phaseTest mul preparation round (.seq shapeOriginal halveOutput) true .all (testP mul preparation round)

/-- p's first witness, before q's. -/
def testFirst : Prog isa := phaseTest mul preparation round shapeOriginal false .first (testQ mul preparation round)

/-- p's whole trial division, once q has passed its own, then the witnesses. -/
def sieveP : Prog isa := seqs [shapeOriginal, phaseSetup false .all, loadOutput, primeCheck,
  .ite .e (.seq (.block [leave]) (testFirst mul preparation round)) (innerStatus 2)]

/-- q's trial division, at its own width, then p's (`sieveP`). -/
def sieveQ : Prog isa := seqs [halveOutput, phaseSetup true .all, loadOutput, primeCheck,
  .ite .e (.seq (.block [leave]) (sieveP mul preparation round)) (innerStatus 2)]

/-- Apply the requested generator's candidate congruence policy. -/
def generatorPolicy : Prog isa := .seq
  (.block [.mov .rax (.mem (hdr sLink)), .mov .rdx (.mem (ws .rax oGen))]) generatorCheck

/-- Trial checks of p and q before any witness: p's first words, q's whole
sieve, then p's (`sieveQ`), so that a q with a small factor is rejected
before p's whole sieve. -/
def candidateFilter : Prog isa := seqs [phaseSetup false .all, loadOutput, generatorPolicy,
  .ite .e (.seq earlyCheck (.ite .e (.seq (.block [leave]) (sieveQ mul preparation round)) (innerStatus 2))) (innerStatus 2)]

/-- One byte of p's octets (at R10) added into RSI. -/
def sumByte : List Instr :=
  [.movzx8 .rax (at0 .r10), .alu .add .rsi (.reg .rax), .alu .add .r10 (.imm 1), .alu .sub .rcx (.imm 1)]

/-- ZF iff RAX is 1 and the last octet before R10, masked by `mask`, is 3. -/
def lowByte (mask : Nat) : List Instr :=
  [.movzx8 .rdx { base := .r10, disp := -1 }, .alu .and .rdx (.imm (BitVec.ofNat 32 mask)),
    .alu32 .xor .rcx (.reg .rcx), .alu .cmp .rdx (.imm 3), .cmov .ne .rax (.reg .rcx), .alu .cmp .rax (.imm 1)]

/-- The generator's screen on p's octets in the output buffer, before any
workspace is set up: their sum is p modulo 255 (256 ≡ 1), and the last
octet gives p modulo 8. ZF means acceptance; it is `generatorCheck`'s. -/
def byteScreen (vals : List Nat) (k : Nat) : Prog isa := .seq
  (.block [.mov .r10 (.mem (hdr oOut)), .mov .rcx (.mem (hdr oLen)), .alu32 .xor .rsi (.reg .rsi)])
  (.seq (.loop (.block sumByte) .ne) (.block (reduce255 ++ memberFlag vals ++ lowByte (2 ^ k - 1))))

/-- The requested generator's screen (`byteScreen`). -/
def outerScreen : Prog isa := .seq (.block [.mov .rdx (.mem (hdr oGen)), .alu .cmp .rdx (.imm 2)])
  (.ite .e (byteScreen allowed2 3) (byteScreen allowed5 2))

/-- Shape p, consume it, and screen it before setting up its workspace: most
candidates are rejected here (status 2). -/
def testCandidate : Prog isa := seqs [shapeOriginal, .block consumeCandidate, outerScreen,
  .ite .e (candidateFilter mul preparation round) (status 2)]

/-- Clear rejected outputs, write the consumed count (zero on exhaustion),
and restore the ABI's callee-saved registers. -/
def finish : Prog isa := seqs [
  .block [.mov .rax (.mem (hdr oStatus)), .alu .cmp .rax (.imm 1)],
  .ite .e (.block []) (Keys.zeroOut oOut oLen),
  .block ([.mov .rax (.mem (hdr oStatus)), .mov .rdx (.mem (hdr oUsedP)), .mov .rcx (.mem (hdr oUsed)),
    .alu .test .rax (.reg .rax), .cmov .e .rcx (.reg .rax), .store (at0 .rdx) .rcx] ++ exit)]

def body : Prog isa := .seq
  (.block (entry ++ [.mov .rax (.mem (hdr oRandLeft)), .alu .cmp .rax (.mem (hdr oLen))]))
  (.ite .b (.block []) (testCandidate mul preparation round))

def code : Prog isa := .seq (body mul preparation round) finish

end VG.Impl.Ffdh.X86_64.ParameterCandidate
