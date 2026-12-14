module

public import VerifiedGarbage.Impl.MlDsa.Arm.Sample.Common
public import VerifiedGarbage.Impl.MlDsa.Arm.Pack.Stream

/-!
# ML-DSA on 32-bit ARM: `vg_mldsa_rej_bounded_poly`

`rejBounded(seed = r0, eta = r1, a = r2, scratch = r3) -> r0` (see
`Common.lean` for the layout) runs a pass of `RejBoundedPoly`'s loop over 272
bytes of SHAKE256 of the 66 bytes of the seed (2 blocks), which nearly always
samples 256 coefficients; only if it does not, it runs a second pass over
544 bytes (4 blocks; the least bound of FIPS 204 Appendix C is 481 bytes,
the contract's largest 1088), whose first 272 are the same. A pass
(`rbPass N`) squeezes `N` bytes, and runs the loop for `η` (`rbLoop η N`,
one for each `η`, chosen by a branch on the public `η`) `N` times, a byte at
a time, as on x86-64, with `r0` at the byte of the iteration, `r2` = `j`,
the number of coefficients sampled, and `r3` counting down: while
`j < 256`, each half-byte `b` of the byte (in `r4`; low first, in `r12`)
that `CoeffFromHalfByte` accepts (`b < 15` for `η = 2`, `b < 9` for
`η = 4`: the sign bit of `b - 15` or `b - 9`) gives the coefficient
`η - (b mod 5)` or `η - b`, stored modulo `q` to `a[j]` (and `j`
incremented; the high half-byte only if `j < 256` still). The loop leaves
`r7`–`r9`, the arguments of the sponge, as they were, so that the second
pass can hash the seed again. It returns `j >> 8`: 1 if `j = 256`, and 0
otherwise; when it returns 0 it has zeroed `a` (`bZero`, on the path of the
second pass only), so that key generation need not mask the polynomial by
the result.

The coefficient is computed without a branch or a table (`rbVal`): `b mod 5`
by subtracting 10 and then 5, each added back if the result is negative
(from its sign bit), and `q` added to `η - (b mod 5)` if it is negative. So
the loop's branches and the addresses of its stores depend only on which
half-bytes are accepted (and `j`, which counts them), which the contract
lets it leak, not on the coefficients; and so does whether the second pass
runs.
-/

@[expose] public section

namespace VG.Impl.MlDsa.Arm.Sample

open VG.Arm
open VG.Impl.MlDsa.Arm.Pack (addQNeg)

/-- `r12 ← r12 - s` if `s ≤ r12` (`r12 < 2³¹`), with `r11` as the sign bit, for
`s` 10 or 5. -/
def csub (s : Nat) : List Instr :=
  ([.dp .sub .r12 .r12 (.imm (BitVec.ofNat 32 s)), .mov .r11 (.shifted .r12 .lsr 31)] : List Instr) ++
    (if s = 10 then [.dp .add .r12 .r12 (.shifted .r11 .lsl 3), .dp .add .r12 .r12 (.shifted .r11 .lsl 1)]
      else [.dp .add .r12 .r12 (.shifted .r11 .lsl 2), .dp .add .r12 .r12 (.reg .r11)])

/-- The coefficient of an accepted half-byte `r12`, modulo `q`, in `r10`:
`η - (b mod 5)` for `η = 2`, `η - b` for `η = 4`. -/
def rbVal : Nat → List Instr
  | 2 => csub 10 ++ csub 5 ++ ([.mov .r10 (.imm 2), .dp .sub .r10 .r10 (.reg .r12)] : List Instr) ++ addQNeg .r10 .r11
  | _ => ([.mov .r10 (.imm 4), .dp .sub .r10 .r10 (.reg .r12)] : List Instr) ++ addQNeg .r10 .r11

/-- The half-bytes `CoeffFromHalfByte` accepts: those less than this. -/
def rbBound : Nat → Nat
  | 2 => 15
  | _ => 9

/-- Store the coefficient of the half-byte `r12` to `a[j]` if it is accepted. -/
def rbTry (η : Nat) : Prog isa :=
  .seq (.block [.dp .sub .r11 .r12 (.imm (BitVec.ofNat 32 (rbBound η))), .mov .r11 (.shifted .r11 .lsr 31),
      .cmp .r11 (.imm 0)])
    (.ite .eq (.block []) (.block (rbVal η ++ storeJ .r10)))

/-- The byte at `r0` in `r4`, its low half-byte in `r12`, and `Z` set iff `j ≥ 256`. -/
def rbLoad : List Instr :=
  ([.ldrb .r4 .r0 0, .mov .r12 (.shifted .r4 .lsl 28), .mov .r12 (.shifted .r12 .lsr 28)] : List Instr) ++ jFull

/-- The high half-byte in `r12`, and `Z` set iff `j ≥ 256`. -/
def rbHi : List Instr := .mov .r12 (.shifted .r4 .lsr 4) :: jFull

def rbBody (η : Nat) : Prog isa :=
  .seq (.block rbLoad)
    (.seq (.ite .eq (.block []) (.seq (rbTry η) (.seq (.block rbHi) (.ite .eq (.block []) (rbTry η)))))
      (.block (step 1)))

/-- The loop for `η`, `N` iterations over the XOF output at `scratch + 840`. -/
def rbLoop (η N : Nat) : Prog isa :=
  .seq (.block [.dp .add .r0 .r6 (.imm 840), .mov .r2 (.imm 0), .mov .r3 (.imm (BitVec.ofNat 32 N))])
    (.loop (rbBody η) .ne)

/-- A pass: `N` bytes of SHAKE256 of the seed, and the loop for `η` over them. -/
def rbPass (N : Nat) : Prog isa :=
  .seq (sponge 136 N) (.seq (.block [.cmp .r7 (.imm 2)]) (.ite .eq (rbLoop 2 N) (rbLoop 4 N)))

/-- The second pass, and the output zeroed if it too samples fewer than 256
coefficients. -/
def rbRetry : Prog isa :=
  .seq (rbPass 544) (.seq (.block [.cmp .r2 (.imm 256)]) (.ite .eq (.block []) bZero))

def rejBounded : Prog isa :=
  .seq (.block (pro .r3 .r2 (.reg .r1) (.imm 66) .r0))
    (.seq (rbPass 272)
      (.seq (.block [.cmp .r2 (.imm 256)]) (.seq (.ite .eq (.block []) rbRetry) (.block (retJ ++ epi)))))

end VG.Impl.MlDsa.Arm.Sample
