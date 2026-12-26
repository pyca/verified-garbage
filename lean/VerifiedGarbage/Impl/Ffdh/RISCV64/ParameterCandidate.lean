module

public import VerifiedGarbage.Impl.MillerRabin.RISCV64.Search
public import VerifiedGarbage.Impl.RsaKeyGen.RISCV64.Trial

/-!
# One FFDH parameter candidate on RISC-V

`vg_ffdh_parameter_candidate_sieved(out = a0, out_len = a1, used = a2,
bits = a3, generator = a4, rand = a5, rand_len = a6, scratch = a7,
scratch_len)`, the last on the stack
(`Proof.Ffdh.sievedParameterCandidateContract`, with RSA's table of trial
division `VG_RSA_KEYGEN_TRIAL32`), as on PPC64LE
(`Impl/Ffdh/PPC64LE/ParameterCandidate.lean`), in RSA's Montgomery working
space at `scratch` (`Proof.Rsa.Mont.Layout`, as the shared Miller–Rabin
round takes it): a header of 32 words, then arrays of `w + 2` words, `w`
set for each modulus. The arguments and the candidate's state are in header
words that neither the working space nor the round changes; the
callee-saved registers and `ra`, which the round's call writes, are saved
in the last 112 bytes of `scratch` (and restored on exit, so that only the
save area says what the calling convention keeps), whose last word holds
the return address of `vg_ffdh_phase_run` while it runs, and `s6`
keeps `scratch` throughout (as `Env`, the working space of the Miller–Rabin
proofs, has it). In the steps of `Spec.Ffdh.sievedParameterCandidate`:

1. `out` is zeroed; if `rand` is shorter than `out_len`, the result is 0.
2. With `w = ⌈bits / 64⌉`: p from the first `out_len` octets of `rand`
   (`Precompute.loadN`), its top word cut to `bits` bits (the mask `2^k − 1`,
   `k = bits − 64 (w − 1)`, by a loop of `k` steps) with its top bit set,
   and its low bit set. Its residue modulo 24 (generator 2) or 10 (generator
   5) by a bit-serial remainder (`smallMod`), and the congruence. Then
   RSA's trial division by the first 512 entries of its table (1024 above
   1024 bits), whose first 53 are the odd primes below 256 that
   `Spec.Ffdh.primeShape` sieves by; and, with `q = (p − 1) / 2` in place,
   q's oddness and its trial division. The result is 2 if any of them fails.
3. In the order of `Spec.Ffdh.screenedParameterWitnesses`: one witness of
   p, all of q's, then p's other `primeChecks − 1`, each modulus with its own
   word count `w = ⌈mb / 64⌉` (`mb` its bit length: `bits − 1` or `bits`):
   the header (`w`, the arrays' addresses and size), the Montgomery
   constants and Miller–Rabin's exponent (`montPrep`); then witnesses
   (`millerRabin`): a witness that fails ends with 2, and the test's count
   of passing ones with 1; the result is 0 when `rand` runs out. p is loaded
   again from the start of `rand` for each of its tests, q halved again from
   it, and p written to `out` when it passes.

The three tests share their Montgomery constants, exponent and witnesses
as one internal function, `vg_ffdh_phase_run` (`phaseRun`), which keeps its
return address in the save area's last word around its own calls.

`used` is written at the end: the octets read, or 0 for the result 0.
Every value is public: the code branches on the tape's contents.
-/

@[expose] public section

namespace VG.Impl.Ffdh.RISCV64.ParameterCandidate

open VG VG.RISCV64 VG.Impl.Bignum VG.Impl.Bignum.RISCV64
open VG.Impl.Bignum.RISCV64.Precompute (loadN)
open VG.Impl.MillerRabin.RISCV64.Search

/-! ## Header words

The prime search's words are `Impl.MillerRabin.RISCV64.Search`'s; these
are the candidate's own (the words it
leaves to its caller). -/

def hOut : Nat := 2
def hLen : Nat := 3
def hUsedP : Nat := 4
def hBits : Nat := 5
def hGen : Nat := 16
/-- The count of trial division's entries, while it runs (a word the round
uses, free during the shape's checks). -/
def hTrialN : Nat := 26

/-- The bytes of the save area, at the end of `scratch`: the 12 registers
saved, a word unused, then `vg_ffdh_phase_run`'s return address. -/
def saveBytes : Nat := 112

/-- The registers saved: the callee-saved ones but `s0`, the frame pointer,
which the code never writes, then `ra`. -/
def saved (i : Nat) : Reg := [.s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11, .ra].getD i .s1

/-! ## Entry and exit -/

/-- `scratch_len` from the stack into `t3`; the save area (`saveBytes`
before the end of `scratch`) at `t4`; the registers saved there; then
`s6 := scratch` and the arguments in the header, `used := out_len`, the
generator zero-extended. -/
def entry : List Instr :=
  [.addSp .t3 0, .load .d .t3 .t3 0, .shift .sll .d .t4 .t3 3, .add .t4 .a7 .t4, .addi .t4 .t4 (-112)] ++
  (List.range 12).map (fun i => .store .d (saved i) .t4 (8 * i)) ++
  [.addi .s6 .a7 0, sth .t3 hWsLen, sth .a0 hOut, sth .a1 hLen, sth .a1 hUsed, sth .a2 hUsedP, sth .a3 hBits,
    .shift .sll .d .a4 .a4 32, .shift .srl .d .a4 .a4 32, sth .a4 hGen, sth .a5 hRand, sth .a6 hRandLen]

/-- The registers back from the save area, through `t3`. -/
def exit : List Instr :=
  [ldh .t3 hWsLen, .shift .sll .d .t3 .t3 3, .add .t3 .s6 .t3, .addi .t3 .t3 (-112)] ++
    (List.range 12).map (fun i => .load .d (saved i) .t3 (8 * i))

/-- `out`'s `out_len` octets := 0. -/
def zeroOut : Prog isa :=
  .seq (.block [ldh .t3 hOut, ldh .t4 hLen, .li .t5 0]) (countLoop .t4 [.store .b .t5 .t3 0, .addi .t3 .t3 1])

/-- The result `r` (0, 1 or 2) in `a0`; `used := ` the octets read, or 0 for
0. -/
def finish (r : Nat) : List Instr :=
  [ldh .t3 hUsedP] ++ (if r = 0 then [.li .t4 0] else [ldh .t4 hUsed]) ++ [.store .d .t4 .t3 0, .li .a0 r]

/-! ## A modulus's working space -/

/-- For the modulus of `mb` bits (`bits − 1` for q, `bits` for p): `hMb`,
`hK := ⌈mb / 8⌉`, `w = ⌈mb / 64⌉` in the header and `t0`, the arrays' size
in `s5` and the header, array 0's base in `a7`, the addresses of arrays 0–7
in the header, and the checks, 128 for `mb ≥ 2049`, else 64 (`mb − 2049`
by two `addi`s, whose immediates reach −2048). -/
def phaseHead (q : Bool) : List Instr :=
  [ldh .t3 hBits] ++ (if q then [.addi .t3 .t3 (-1)] else []) ++
  [sth .t3 hMb, .addi .t4 .t3 7, .shift .srl .d .t4 .t4 3, sth .t4 hK, .addi .t4 .t3 63,
    .shift .srl .d .t4 .t4 6, sth .t4 hW, .addi .t0 .t4 0, .shift .sll .d .s5 .t4 3, .addi .s5 .s5 16,
    sth .s5 hStride, .addi .a7 .s6 hdrBytes, .addi .t5 .a7 0] ++
  (List.range 8).flatMap (fun j => [sth .t5 (8 + j), .add .t5 .t5 .s5]) ++
  [.addi .t5 .t3 (-2048), .addi .t5 .t5 (-1), .shift .srl .d .t5 .t5 63, .shift .sll .d .t5 .t5 6, .li .t6 128,
    .sub .t5 .t6 .t5, sth .t5 hChecks]

/-- `hTop := 2^k − 1` for `k = mb − 64 (w − 1)`, in 1..=64: `k` steps of
`x := 2 x + 1`. -/
def topMask : Prog isa :=
  .seq (.block [ldh .t3 hMb, ldh .t4 hW, .shift .sll .d .t4 .t4 6, .sub .t3 .t3 .t4, .addi .t3 .t3 64, .li .t5 0])
    (.seq (countLoop .t3 [.add .t5 .t5 .t5, .addi .t5 .t5 1]) (.block [sth .t5 hTop]))

def phase (q : Bool) : Prog isa := .seq (.block (phaseHead q)) topMask

/-! ## The candidate -/

/-- p into array 0: the first `out_len` octets of `rand`, the top word
and'ed with `hTop` and its top bit set, the low bit set. -/
def shapeP : Prog isa :=
  .seq (.block [ldh .s7 hRand, ldh .s8 hLen]) (.seq loadN
    (.block [.shift .sll .d .t3 .t0 3, .add .t3 .a7 .t3, .addi .t3 .t3 (-8), ldh .t4 hTop, .load .d .t5 .t3 0,
      .logic .and .t5 .t5 .t4, .shift .srl .d .t4 .t4 1, .addi .t4 .t4 1, .logic .or .t5 .t5 .t4,
      .store .d .t5 .t3 0, .load .d .t5 .a7 0, .logicImm .or .t5 .t5 1, .store .d .t5 .a7 0]))

/-- The generator's congruence: `r = p mod e` (`e` 24 for generator 2, 10
for 5); `hBad := r ⊕ 11` for generator 2, `(r | 4) ⊕ 7` for 5, zero iff
`r = 11` or `r ∈ {3, 7}`. -/
def residue : Prog isa :=
  .seq (.block [ldh .t3 hGen, .addi .t3 .t3 (-2)])
    (.ite (.zero .t3)
      (.seq (.block [.li .s1 24]) (.seq smallMod (.block [.logicImm .xor .a3 .a3 11, sth .a3 hBad])))
      (.seq (.block [.li .s1 10]) (.seq smallMod (.block [.logicImm .or .a3 .a3 4, .logicImm .xor .a3 .a3 7,
        sth .a3 hBad]))))

/-- RSA's trial division (`Spec.RsaKeyGen.obviouslyComposite`): `hBad |=`
the flag of one of the first 512 entries of `VG_RSA_KEYGEN_TRIAL32` (1024
above 1024 bits) dividing array 0, the count `1024 − 512 [bits ≤ 1024]` in
`hTrialN` (`bits − 1025` by two `addi`s, whose immediates reach −2048). -/
def trialSieve : Prog isa :=
  .seq (.block [ldh .t3 hBits, .addi .t3 .t3 (-1025), .shift .srl .d .t3 .t3 63, .shift .sll .d .t3 .t3 9,
      .li .t4 1024, .sub .t3 .t4 .t3, sth .t3 hTrialN])
    (.seq (VG.Impl.RsaKeyGen.RISCV64.Trial.trial hTrialN)
      (.block [ldh .t3 hBad, .logic .or .t3 .t3 .a4, sth .t3 hBad]))

/-- `q := p / 2` in place over the `w` words of array 0, and `hBad |= ` its
evenness. -/
def halveQ : Prog isa :=
  .seq (.block [.addi .t3 .a7 0, .addi .t4 .t0 (-1)])
    (.seq (countLoop .t4 [.load .d .t5 .t3 0, .load .d .t6 .t3 8, .shift .srl .d .t5 .t5 1,
        .shift .sll .d .t6 .t6 63, .logic .or .t5 .t5 .t6, .store .d .t5 .t3 0, .addi .t3 .t3 8])
      (.block [.load .d .t5 .t3 0, .shift .srl .d .t5 .t5 1, .store .d .t5 .t3 0, ldh .t4 hBad,
        .load .d .t5 .a7 0, .logicImm .and .t5 .t5 1, .logicImm .xor .t5 .t5 1, .logic .or .t4 .t4 .t5,
        sth .t4 hBad]))

/-- The save area's last word's address in `t3`, 8 bytes before the end of
`scratch`. -/
def lrAddr : List Instr := [ldh .t3 hWsLen, .shift .sll .d .t3 .t3 3, .add .t3 .s6 .t3, .addi .t3 .t3 (-8)]

/-- `vg_ffdh_phase_run`'s code: `t0 := w` (which the call does not keep) and
its return address into the save area's last word; the Montgomery
constants and Miller–Rabin's exponent (`montPrep`) and the witnesses
(`millerRabin`), whose calls write `ra`; then `ra` back. -/
def phaseBody (name : String) (roundCode : Prog isa) : Prog isa :=
  .seq (.block [ldh .t0 hW]) (.seq (.block lrAddr) (.seq (.block [.store .d .ra .t3 0])
    (.seq (.seq montPrep (millerRabin name roundCode)) (.seq (.block lrAddr) (.block [.load .d .ra .t3 0])))))

/-- A test once its working space is set, as the function `pname`
(`vg_ffdh_phase_run`), which the three tests share. -/
def phaseRun (pname name : String) (roundCode : Prog isa) : Prog isa := .call pname (phaseBody name roundCode)

/-- The test of q (in array 0) or of p (loaded again), its witness count
`hChecks` changed by `adjust` once the working space is set. -/
def test (q : Bool) (adjust : Prog isa) (pname name : String) (roundCode : Prog isa) : Prog isa :=
  .seq (phase q) (.seq (if q then .block [] else shapeP) (.seq adjust (phaseRun pname name roundCode)))

/-- p's first witness alone: `hChecks := 1`. -/
def firstCheck : Prog isa := .block [.li .t3 1, sth .t3 hChecks]

/-- p's other witnesses: `hChecks := hChecks − 1`. -/
def restChecks : Prog isa := .block [ldh .t3 hChecks, .addi .t3 .t3 (-1), sth .t3 hChecks]

/-! ## `vg_ffdh_parameter_candidate_sieved` -/

/-- p (array 0, `w` words) to `out`'s `out_len` octets, most significant
first. -/
def writeP : Prog isa :=
  .seq (.block [ldh .t3 hOut, ldh .t4 hLen, .add .t5 .a7 .t4, .addi .t5 .t5 (-1)])
    (countLoop .t4 [.load .b .t6 .t5 0, .store .b .t6 .t3 0, .addi .t3 .t3 1, .addi .t5 .t5 (-1)])

/-- After p's test: 0, 1 (p to `out`) or 2. -/
def pResult : Prog isa :=
  .seq (.block [ldh .t3 hStat])
    (.ite (.zero .t3) (.block (finish 0))
      (.seq (.block [.addi .t3 .t3 (-1)]) (.ite (.zero .t3) (.seq writeP (.block (finish 1))) (.block (finish 2)))))

/-- After a failed test of p's first witness or of q: 0 or 2. -/
def qResult : Prog isa :=
  .seq (.block [ldh .t3 hStat]) (.ite (.zero .t3) (.block (finish 0)) (.block (finish 2)))

/-- After q passed: p's other witnesses. -/
def testRest (pname name : String) (roundCode : Prog isa) : Prog isa :=
  .seq (test false restChecks pname name roundCode) pResult

/-- After p's first witness passed: q from p in array 0, and its test. -/
def testQ (pname name : String) (roundCode : Prog isa) : Prog isa :=
  .seq halveQ (.seq (test true (.block []) pname name roundCode) (.seq (.block [ldh .t3 hStat, .addi .t3 .t3 (-1)])
    (.ite (.zero .t3) (testRest pname name roundCode) qResult)))

/-- The tests, once the shape passed: one witness of p, then all of q's,
then p's others (`Spec.Ffdh.screenedParameterWitnesses`). -/
def tests (pname name : String) (roundCode : Prog isa) : Prog isa :=
  .seq (test false firstCheck pname name roundCode) (.seq (.block [ldh .t3 hStat, .addi .t3 .t3 (-1)])
    (.ite (.zero .t3) (testQ pname name roundCode) qResult))

/-- After p's trial division passed: q from p, its oddness and its trial
division, and the tests. -/
def mainQ (pname name : String) (roundCode : Prog isa) : Prog isa :=
  .seq halveQ (.seq trialSieve (.seq (.block [ldh .t3 hBad])
    (.ite (.zero .t3) (tests pname name roundCode) (.block (finish 2)))))

/-- Once `rand` holds the candidate's octets: p, its congruence, rejected
before any other check (most candidates fail it), its trial division, and
`mainQ`. -/
def main (pname name : String) (roundCode : Prog isa) : Prog isa :=
  .seq (phase false) (.seq shapeP (.seq residue (.seq (.block [ldh .t3 hBad])
    (.ite (.zero .t3)
      (.seq trialSieve (.seq (.block [ldh .t3 hBad])
        (.ite (.zero .t3) (mainQ pname name roundCode) (.block (finish 2)))))
      (.block (finish 2))))))

/-- `vg_ffdh_parameter_candidate_sieved`. -/
def code (pname name : String) (roundCode : Prog isa) : Prog isa :=
  .seq (.block entry) (.seq zeroOut (.seq (.block ([ldh .t3 hRandLen, ldh .t4 hLen] ++ geFlag .t5 .t3 .t4))
    (.seq (.ite (.zero .t5) (.block (finish 0)) (main pname name roundCode)) (.block exit))))

end VG.Impl.Ffdh.RISCV64.ParameterCandidate
