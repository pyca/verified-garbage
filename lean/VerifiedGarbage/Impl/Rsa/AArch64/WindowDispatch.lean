module

public import VerifiedGarbage.Impl.Rsa.AArch64.WindowLoop
public import VerifiedGarbage.Impl.AArch64Sh

/-!
# RSA with the CRT on AArch64: `vg_rsa_private_crt`

The computation (`mainCall`) is `Crt.mainWith`'s, but for each prime's exponentiation
(`expCall`): its first block, then a call of `vg_rsa_crt_exp` (`expBody`), which runs the rest of
the 5-bit exponentiation (`WindowFive.expLoop`) where `expGuard` chooses it, and of the 4-bit one
(`Crt.expLoop`) otherwise.
-/

@[expose] public section
namespace VG.Impl.Rsa.AArch64.WindowFive
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64

/-- Per prime, in its workspace: 5-bit windows (`x9` not zero) when `n` has at least 16 words and the
exponent, whose length the prime's header holds, whole 64-byte blocks. The lengths are public. -/
def expGuard : List Instr :=
  [ldh .x5 Crt.sLink, Crt.ldw .x9 .x5 VG.Impl.Bignum.sW, .lsr .x .x9 .x9 4, ldh .x10 Crt.sExpLen, movi .x11 63,
    .tst .x .x10 .x11, movi .x11 0, .cselc .x .x9 .x9 .x11 .eq]

/-- The 4-bit exponentiation's loop over the exponent's bytes (`Crt.expLoop`'s last part). -/
def byteLoop (mul : Nat → Nat → Nat → Prog isa) : Prog isa :=
  .loop (seqs [
    .block [ldh .x3 Crt.sExp, ldh .x4 Crt.sI, .add .x .x3 .x3 .x4, .ldrb .x3 .x3 0, sth .x3 Crt.sV, movi .x3 2,
      sth .x3 Crt.sBit],
    .loop (seqs (Crt.expWin mul)) (.nonzero .x .x3),
    .block [ldh .x3 Crt.sI, .addImm .x .x3 .x3 1, sth .x3 Crt.sI, ldh .x4 Crt.sExpLen, .sub .x .x3 .x4 .x3]])
    (.nonzero .x .x3)

/-- The 5-bit exponentiation after its first block (`expLoop`'s). -/
def expRest (window : Prog isa) (select : Prog isa) (mul : Nat → Nat → Nat → Prog isa) : Prog isa :=
  .seq (.seq (seqs (tabBuild32 mul)) (.block resetWindow)) (expRun window mul select)

/-- `vg_rsa_crt_exp`: a prime's exponentiation, once its first block has put the exponent's pointer and
length in the prime's header: by 5-bit windows where `expGuard` chooses them, or by 4-bit ones. -/
def expBody (window : Prog isa) (select : Prog isa) (mul : Nat → Nat → Nat → Prog isa) : Prog isa :=
  .seq (.block expGuard) (.ite (.zero .x .x9) (seqs (Crt.tabBuild mul ++ [byteLoop mul])) (expRest window select mul))

/-- A prime's exponentiation, for the exponent whose pointer and length are in `n`'s header slots `sp` and
`sl`: its first block, then a call of `vg_rsa_crt_exp`, the link kept in the high half of `v26`. -/
def expCall (window : Prog isa) (select : Prog isa) (mul : Nat → Nat → Nat → Prog isa) (sp sl : Nat) :
    List (Prog isa) :=
  [expInit sp sl, linked .v26 (.call "vg_rsa_crt_exp" (expBody window select mul)) 1]

open VG.Impl.Rsa.AArch64.Crt VG.Impl.Bignum.Public VG.Impl.Bignum.Crt in
/-- `q`'s phase with the exponentiation `E` (`Crt.qPhase` with `Crt.expLoop`). -/
def qPhaseWith (mul : Nat → Nat → Nat → Prog isa) (E : Nat → Nat → List (Prog isa)) : List (Prog isa) :=
  (gPow mul sWsQ ++ [.block [ldh .x0 sWsQ]] ++ redc mul aY ++ copyArr aY aXc ++ [.block [leave]]) ++
    ([mul aY aXm aY] ++ (([.block [ldh .x0 sWsQ]] ++ redc mul aY ++ E sDq sQlen) ++ [mul aY aY aOne, .block [leave]]))

open VG.Impl.Rsa.AArch64.Crt VG.Impl.Bignum.Public VG.Impl.Bignum.Crt in
/-- `p`'s phase with the exponentiation `E` (`Crt.pPhase` with `Crt.expLoop`). -/
def pPhaseWith (mul : Nat → Nat → Nat → Prog isa) (E : Nat → Nat → List (Prog isa)) : List (Prog isa) :=
  (gPow mul sWsP ++ [.block [ldh .x0 sWsP]] ++ redc mul aY ++ copyArr aY aXc ++ [.block [leave]]) ++
    ([zeroArr aX, .block [ldh .x5 sWsQ, ldw .x16 .x5 (sArr aY), ldw .x12 .x5 sW, ldh .x17 (sArr aX)],
      copyWords, mul aX aX aR2, mul aX aX aY] ++
    ([mul aY aXm aY] ++ (([.block [ldh .x0 sWsP]] ++ redc mul aY ++ E sDp sPlen) ++ ([.block [leave]] ++
      ([.block [ldh .x0 sWsP]] ++ redc mul aX ++ subModArr aT aY aXc ++ loadArr aChunk sQinv sPlen ++ maskArr aChunk ++
        [mul aY aT aChunk, .block [leave]])))))

open VG.Impl.Rsa.AArch64.Crt in
/-- The computation, once `n` is known valid, with the key checks `chk`: each prime's exponentiation
by `expCall`. -/
def mainCall (chk : List (Prog isa)) (window : Prog isa) (select : Prog isa) (mul : Nat → Nat → Nat → Prog isa) :
    Prog isa :=
  seqs (nSetup mul ++ Crt.primesSetup ++ chk ++ qPhaseWith mul (expCall window select mul) ++
    pPhaseWith mul (expCall window select mul) ++ Crt.finish)

/-- `vg_rsa_private_crt`, with the key checks `chk`. -/
def codeWith (chk : List (Prog isa)) (window : Prog isa) (select : Prog isa) (mul : Nat → Nat → Nat → Prog isa) :
    Prog isa :=
  .seq (.block (Crt.entry ++ invalid))
    (.ite (.zero .x .x9) Precomputed.fail (mainCall chk window select mul))

/-- `vg_rsa_private_crt`. -/
abbrev code (window : Prog isa) (select : Prog isa) (mul : Nat → Nat → Nat → Prog isa) : Prog isa :=
  codeWith Crt.checks window select mul

/-- `vg_rsa_private_crt_precomputed`: `vg_rsa_private_crt` for a key whose
factors' product is the modulus, which it does not check. -/
abbrev codeGiven (window : Prog isa) (select : Prog isa) (mul : Nat → Nat → Nat → Prog isa) : Prog isa :=
  codeWith Crt.checksGiven window select mul

end VG.Impl.Rsa.AArch64.WindowFive
