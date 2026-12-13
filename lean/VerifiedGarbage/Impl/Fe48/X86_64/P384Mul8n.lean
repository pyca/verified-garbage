module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Code

/-!
# P-384 on x86-64 with AVX512_IFMA: the product of limbs that are not carried first

`mul8n` multiplies `zmm0`–`zmm7` by `zmm8`–`zmm15`, eight field elements in
each, whose limbs may be below zero and up to about `2^51` (`mulZ`'s carried
operands are below `2^48 + 2^16`). Instead of carrying its operands, it adds
`K = Σ K_i 2^(48 i)` to each, a multiple of `p` whose limbs (`kb`) are `bias i /
2^11`, so that each limb is in `[0, 2^52)` as `vpmadd52` needs; then `mulZ`'s
products and fold, and a carry of the result's limbs, which leaves limb 0 a
little below zero at most and the others below `2^48` or little above.

The rows of `K`'s limbs, four times each, are at `KR` from `r10` (the
constants at `r10`, `P384.lean`, then the masks of the two accumulators).
-/

@[expose] public section

-- The interpreter looks up each constant extracted from a literal at every evaluation of it.
set_option compiler.extract_closed false

namespace VG.Impl.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-- `K`'s limb `i`, for `i < 3`: the others are as limb 1. -/
def kb (i : Nat) : Nat := bias i / 2 ^ 11

/-- The offset from `r10` of the rows of `K`'s limbs 0, 1 and 2. -/
def KR : Nat := 304

/-- `K`'s rows, as words from `r10 + KR`. -/
def krows : List Nat := [0, 1, 2].flatMap fun i => List.replicate 4 (kb i)

/-- `zmm`, `n`. -/
abbrev z (n : Nat) : VReg := vreg n

/-- `K` added to each operand: its rows into `zmm29`–`zmm31`. -/
def biasZ : List Instr :=
  [.e5Broadcast (z 29) (at_ .r10 KR), .e5Broadcast (z 30) (at_ .r10 (KR + 32)), .e5Broadcast (z 31) (at_ .r10 (KR + 64))] ++
  (List.range 16).map fun r => .e5op (.bin .vpaddq (z r) (z r) (z (if r % 8 = 0 then 29 else if r % 8 = 2 then 31 else 30)))

/-- The carry of the product's limbs, each into the next, and the last's into limbs 0 and 2. -/
def carZ : List Instr :=
  [.e5op (.vpsraq (z 16) (z 7) 48)] ++ (List.range 7).map (fun i => .e5op (.vpsraq (z (17 + i)) (z i) 48)) ++
  [.e5Broadcast (z 25) (at_ .r10 96)] ++ (List.range 8).map (fun i => .e5op (.bin .vpandq (z i) (z i) (z 25))) ++
  (List.range 7).map (fun i => .e5op (.bin .vpaddq (z (i + 1)) (z (i + 1)) (z (17 + i)))) ++
  [.e5op (.shift .vpsllq (z 24) (z 16) 32), .e5op (.bin .vpaddq (z 0) (z 0) (z 16)), .e5op (.bin .vpsubq (z 0) (z 0) (z 24)),
    .e5op (.bin .vpaddq (z 2) (z 2) (z 16)), .e5op (.bin .vpaddq (z 2) (z 2) (z 24))]

/-- The product of `zmm0`–`zmm7` and `zmm8`–`zmm15`, into `zmm0`–`zmm7`. -/
def mul8nZ : List Instr := biasZ ++ mulZ ++ carZ

end VG.Impl.Fe48.X86_64.P384
