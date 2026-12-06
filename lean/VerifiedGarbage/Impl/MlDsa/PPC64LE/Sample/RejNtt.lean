module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.Common

/-!
# ML-DSA on PPC64LE: `vg_mldsa_rej_ntt_poly`

`rejNTT(seed = r3, a = r4, scratch = r5) -> r3` (see `Common.lean` for the
layout) squeezes 840 bytes of SHAKE128 of the 34 bytes of the seed (5
blocks), which the first 280 iterations of `RejNTTPoly`'s loop take 3 bytes
at a time (`rnTry 280`); in the rare case that fewer than 256 coefficients
are kept, it starts again with 1008 bytes (`rnTry 336`, 6 blocks; the least
bound of FIPS 204 Appendix C is 894 bytes), which the 336 iterations of the
loop take, as on 32-bit ARM. Starting again squeezes the first 840 bytes
again, but needs no code to continue a squeeze, and is all but never taken:
of 280 values of 23 bits, more than 24 are at least `q` with probability
below 2⁻¹²⁸. The loop runs with `r3` at the 3 bytes of the iteration, `r4` at
`a[j]`, `r5` = `j`, the number of coefficients sampled, `r6` counting down
and `r7` = `q`, and has no branch but its own: the value of the 3 bytes
(`b₀ + 2⁸ b₁ + 2¹⁶ (b₂ mod 2⁷)`, the low 23 bits of the word at `r3`, whose
fourth byte is the next iteration's, or on the last iteration the byte after
the XOF output, still in `scratch`) is stored to `a[j]` whether or not it is
kept, and `r4` and `r5` advanced past it if it is less than `q` (the sign bit
of `d − q`); a value not kept is overwritten by the next one, or left past
the coefficients sampled. The loop stops once `j = 256`, or after the last
iteration (`r12`, the product of `r6` and the sign bit of `j − 256`). It
returns `j >> 8`: 1 if `j = 256`, and 0 otherwise.

The loop's exit and the addresses of its stores depend on the XOF output, a
function of the seed, which the contract lets it leak.
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.Sample

open VG.PPC64LE
open VG.Impl.Sha3.PPC64LE.Stream (mov)

/-- An iteration: the value of the 3 bytes at `r3` in `r10`, stored as
`a[j]`, `r4` and `r5` advanced past it if it is less than `q`, and `r12`
nonzero if the loop goes on: `j < 256` and an iteration left. -/
def rnBody : List Instr :=
  [.load .w .r10 .r3 0, .lsl .r10 .r10 41, .lsr .d .r10 .r10 41, .sub .r12 .r10 .r7, .lsr .d .r12 .r12 63,
    .store .w .r10 .r4 0, .lsl .r11 .r12 2, .add .r4 .r4 .r11, .add .r5 .r5 .r12, .addi .r3 .r3 3,
    .subi .r6 .r6 1, .subi .r11 .r5 256, .lsr .d .r11 .r11 63, .mul .r12 .r6 .r11]

/-- The loop of at most `n` iterations, from the XOF output at `scratch + 840`. -/
def rnLoop (n : Nat) : Prog isa :=
  .seq (.block ([.addi .r3 .r31 840, mov .r4 .r30, .li .r5 0, .li .r6 n] ++ loadQ))
    (.loop (.block rnBody) (.nonzero .d .r12))

/-- `3n` bytes squeezed, and the loop of at most `n` iterations over them. -/
def rnTry (n : Nat) : Prog isa := .seq (sponge 168 (3 * n)) (rnLoop n)

def rejNTT : Prog isa :=
  .seq (.block (pro .r5 .r4 .r3 [.li .r28 34] []))
    (.seq (rnTry 280)
      (.seq (.seq (.block [.subi .r12 .r5 256]) (.ite (.zero .d .r12) (.block []) (rnTry 336)))
        (.block (retJ ++ epi))))

/-- `vg_mldsa_rej_ntt_from(seed = r3, a = r4, scratch = r5) -> r3`: `rejNTT`
with the first 840 bytes of the seed's XOF output already at
`scratch + 840`, which the two-stream sampler
(`Impl/MlKem/PPC64LE/Pair.lean`) squeezes for two seeds at once. -/
def rejFrom : Prog isa :=
  .seq (.block (pro .r5 .r4 .r3 [.li .r28 34] []))
    (.seq (rnLoop 280)
      (.seq (.seq (.block [.subi .r12 .r5 256]) (.ite (.zero .d .r12) (.block []) (rnTry 336)))
        (.block (retJ ++ epi))))

end VG.Impl.MlDsa.PPC64LE.Sample
