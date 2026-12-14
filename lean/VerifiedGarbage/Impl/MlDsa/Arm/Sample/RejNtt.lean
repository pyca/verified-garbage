module

public import VerifiedGarbage.Impl.MlDsa.Arm.Sample.Common

/-!
# ML-DSA on 32-bit ARM: `vg_mldsa_rej_ntt_poly`

`rejNTT(seed = r0, a = r1, scratch = r2) -> r0` (see `Common.lean` for the
layout) runs a pass of `RejNTTPoly`'s loop over 840 bytes of SHAKE128 of the
34 bytes of the seed (5 blocks; 280 iterations of 3 bytes), which nearly
always samples 256 coefficients; only if it does not, it runs a second pass
over 1008 bytes (6 blocks, 336 iterations; the least bound of FIPS 204
Appendix C is 894 bytes, the contract's largest 1344), whose first 840 are
the same. A pass (`rnPass N`) squeezes `3 N` bytes and runs the loop `N`
times, with `r0` at the 3 bytes of the iteration, `r2` = `j`, the number of
coefficients sampled, `r3` counting down and `r1` = `q`: while `j < 256`,
the value of the 3 bytes (`b₀ + 2⁸ b₁ + 2¹⁶ (b₂ mod 2⁷)`, in `r10`, through
`r4` and `r12`) is stored to `a[j]` and `j` incremented if it is less than
`q` (the sign bit of `r10 - q`). The loop leaves `r7`–`r9`, the arguments of
the sponge, as they were, so that the second pass can hash the seed again.
It returns `j >> 8`: 1 if `j = 256`, and 0 otherwise; when it returns 0 it
has zeroed `a` (`bZero`), so that its callers need not mask the polynomial
by the result. The zeroing is on the path of the second pass only, which
signing (whose calls need no zeroing) nearly never takes.

The loop's branches and the addresses of its stores, and whether the second
pass runs, depend on the XOF output, a function of the seed, which the
contract lets it leak.
-/

@[expose] public section

namespace VG.Impl.MlDsa.Arm.Sample

open VG.Arm

/-- The value of the 3 bytes at `r0` in `r10`. -/
def rnLoad : List Instr :=
  [.ldrb .r4 .r0 0, .ldrb .r12 .r0 1, .ldrb .r10 .r0 2, .mov .r10 (.shifted .r10 .lsl 25),
    .dp .add .r10 .r4 (.shifted .r10 .lsr 9), .dp .add .r10 .r10 (.shifted .r12 .lsl 8)]

/-- Store `r10` to `a[j]` if it is less than `q` (in `r1`). -/
def rnTry : Prog isa :=
  .seq (.block [.dp .sub .r11 .r10 (.reg .r1), .mov .r11 (.shifted .r11 .lsr 31), .cmp .r11 (.imm 0)])
    (.ite .eq (.block []) (.block (storeJ .r10)))

def rnBody : Prog isa :=
  .seq (.block (rnLoad ++ jFull)) (.seq (.ite .eq (.block []) rnTry) (.block (step 3)))

/-- The loop's setup, for `N` iterations over the XOF output at `scratch + 840`. -/
def rnInit (N : Nat) : List Instr :=
  [.dp .add .r0 .r6 (.imm 840), .mov .r2 (.imm 0), .mov .r3 (.imm (BitVec.ofNat 32 N)), .movw .r1 0xE001,
    .movt .r1 0x7F]

/-- A pass: `3 N` bytes of SHAKE128 of the seed, and `N` iterations over them. -/
def rnPass (N : Nat) : Prog isa :=
  .seq (sponge 168 (3 * N)) (.seq (.block (rnInit N)) (.loop rnBody .ne))

/-- The second pass, and the output zeroed if it too samples fewer than 256
coefficients. -/
def rnRetry : Prog isa :=
  .seq (rnPass 336) (.seq (.block [.cmp .r2 (.imm 256)]) (.ite .eq (.block []) bZero))

def rejNTT : Prog isa :=
  .seq (.block (pro .r2 .r1 (.imm 0) (.imm 34) .r0))
    (.seq (rnPass 280)
      (.seq (.block [.cmp .r2 (.imm 256)]) (.seq (.ite .eq (.block []) rnRetry) (.block (retJ ++ epi)))))

end VG.Impl.MlDsa.Arm.Sample
