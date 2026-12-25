module

public import VerifiedGarbage.Impl.Aes.RISCV64.Sbox

/-!
# The bitsliced SM4 S-box on RISC-V

On the eight planes of the bitsliced state in `q 0 … q 7` (`q j` holding bit
`j` of 64 bytes), in place, with AES's registers (temporaries `t0`–`t6`,
`a6`, `a7` and `s8`–`s10`), spilling to the slots of the scratch buffer at
`a5` (it uses 0–5).

The circuit is `Circuit.sbox` (`Impl/Sm4/Circuit.lean`) with its linear
layers replaced: as `z⁻¹ = (c · (c · z^(2ᵏ))⁻¹)^(2⁻ᵏ)`, the inversion in its
middle may be conjugated by any of the 2040 maps `z ↦ c · z^(2ᵏ)` of SM4's
field. For the map whose layers are smallest (`c = d1`, `k = 1`), found with
Boyar and Peralta's heuristic, the circuit has 110 gates (124 with
`Circuit.sbox`), and six complements, placed where there are fewest (11).
Its order was searched for the fewest spills. The proofs check the code on
all 256 inputs.
-/

@[expose] public section

namespace VG.Impl.Sm4.RISCV64

open VG.RISCV64 VG.Impl.Aes.RISCV64

/-- The S-box on the state in `q 0 … q 7`, in place. -/
def sboxCode : List Instr := [
  notR .s2, notR .s6, xorR .a7 .s2 .s6, notR .s5, xorR .s3 .s3 .s5, xorR .s8 .s11 .s3, notR .s8,
  xorR .s7 .s7 .a7, xorR .t6 .s7 .s3, xorR .t4 .s6 .s3, xorR .s9 .s6 .t6, xorR .s11 .s11 .s4, xorR
  .s11 .s6 .s11, xorR .s5 .s5 .s11, xorR .t3 .s5 .s9, andR .s10 .t3 .s9, xorR .t1 .s1 .a7, xorR
  .t5 .s1 .s8, andR .a6 .t5 .t4, xorR .s10 .s10 .a6, xorR .t0 .a7 .t3, xorR .t2 .t1 .s11, xorR .s3
  .t2 .s3, andR .s4 .t1 .t2, stS 0 .s9, xorR .s9 .s7 .t2, stS 1 .t3, andR .t3 .a7 .s6, xorR .s4
  .s4 .t3, stS 2 .a7, xorR .a7 .s10 .s4, xorR .s10 .s6 .t2, stS 3 .s6, andR .s6 .s1 .s10, xorR .s6
  .s6 .t3, xorR .s5 .a7 .s5, xorR .t3 .s8 .t0, andR .a7 .t0 .t6, stS 4 .s1, andR .s1 .s8 .s3, xorR
  .a7 .a7 .s1, xorR .a7 .a7 .s4, xorR .s4 .t1 .t3, stS 5 .s10, xorR .s10 .a7 .s11, andR .s11 .s4
  .s7, xorR .a6 .s11 .a6, andR .s11 .t3 .s9, xorR .s11 .s11 .s1, xorR .s11 .s11 .s6, xorR .s6 .a6
  .s6, xorR .s2 .s11 .s2, xorR .s11 .t5 .t4, xorR .s6 .s6 .s11, andR .s11 .s2 .s6, xorR .s1 .s2
  .s10, xorR .s2 .s10 .s11, xorR .a6 .s6 .s5, andR .s2 .s2 .a6, xorR .s2 .s2 .s5, xorR .s6 .s6
  .s2, xorR .s11 .s5 .s11, xorR .a6 .s11 .s2, andR .t6 .s2 .t6, andR .a6 .s5 .a6, xorR .s6 .a6
  .s6, xorR .a6 .s11 .a6, andR .t0 .s2 .t0, andR .s11 .s1 .s11, xorR .s10 .s11 .s10, ldS .s11 1,
  andR .s11 .s10 .s11, andR .s5 .s10 .a6, xorR .s5 .s1 .s5, xorR .s1 .s10 .s5, xorR .a6 .s5 .s6,
  andR .s9 .s6 .s9, xorR .a7 .s2 .s6, andR .s7 .s5 .s7, andR .t1 .a6 .t1, andR .t2 .a6 .t2, andR
  .t4 .s1 .t4, andR .s8 .a7 .s8, andR .s6 .s6 .t3, andR .s3 .a7 .s3, andR .t5 .s1 .t5, ldS .s1 0,
  andR .s1 .s10 .s1, xorR .s2 .s10 .s2, xorR .t5 .t5 .s11, ldS .t3 3, andR .t3 .s2 .t3, xorR .s3
  .s3 .t6, xorR .t3 .t3 .t2, andR .s4 .s5 .s4, xorR .a6 .s2 .a6, ldS .s5 5, andR .s5 .a6 .s5, xorR
  .s9 .s9 .t6, xorR .t4 .t4 .s3, notR .s5, ldS .t6 4, andR .t6 .a6 .t6, xorR .s11 .s4 .s11, xorR
  .t2 .s5 .t2, xorR .s9 .s9 .t2, xorR .s7 .s7 .t4, xorR .t2 .s7 .t2, xorR .t3 .t3 .s3, xorR .s11
  .s11 .t2, xorR .t4 .s1 .t4, xorR .s8 .s8 .t5, xorR .t6 .t6 .s11, xorR .t6 .t6 .t1, ldS .s1 2,
  andR .s2 .s2 .s1, xorR .s6 .s6 .s11, xorR .s11 .t3 .s6, xorR .t5 .s2 .t5, xorR .s3 .t5 .t1, xorR
  .s4 .t0 .s6, xorR .s11 .s11 .s8, xorR .s1 .t2 .s3, xorR .s2 .t6 .s11, xorR .s5 .s9 .s4, xorR .t0
  .t0 .s8, .logicImm .xor .s7 .t0 (-1), xorR .s6 .t4 .t6]

end VG.Impl.Sm4.RISCV64
