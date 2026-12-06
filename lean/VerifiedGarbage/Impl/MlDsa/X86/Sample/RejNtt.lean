module

public import VerifiedGarbage.Impl.MlDsa.X86.Sample.Common

/-!
# ML-DSA on x86 (32-bit): `vg_mldsa_rej_ntt_poly`

`rejNTT(seed, a, scratch) -> eax` (see `Common.lean` for the layout) squeezes
840 bytes of SHAKE128 of the 34 bytes of the seed (5 blocks), which the 280
iterations of `RejNTTPoly`'s loop take 3 bytes at a time (`rnPass 280`); in
the rare case that fewer than 256 coefficients are kept, it starts again
with 1008 bytes (`rnPass 336`, 6 blocks; the least bound of FIPS 204
Appendix C is 894 bytes, the contract's largest 1344), which the 336
iterations of the loop take. Starting again squeezes the first 840 bytes
again, but needs no code to continue a squeeze, and is all but never taken:
of 280 values of 23 bits, more than 24 are at least `q` with probability
below 2⁻¹²⁸. The loop keeps `esi` at the 3 bytes of the iteration, `edi` at
the next coefficient of `a`, `ecx` = `j`, the number of coefficients
sampled, and `ebp` = the iterations left: while `j < 256`, the value of the
3 bytes (`b₀ + 2⁸ b₁ + 2¹⁶ (b₂ mod 2⁷)`, in `eax`) is stored to `a[j]` and
`j` incremented if it is less than `q`. It returns `j >> 8`: 1 if
`j = 256`, and 0 otherwise.

The loop's branches and the addresses of its stores depend on the XOF
output, a function of the seed, which the contract lets it leak.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86.Sample

open VG.X86
open VG.Impl.MlKem.X86 (at_ leaf)

/-- The value of the 3 bytes at `esi` in `eax`, and `j < 256` in CF. -/
def rnLoad : List Instr :=
  [.movzx8 .eax (at_ .esi 0), .movzx8 .edx (at_ .esi 1), .shift .ror .edx 24, .alu .add .eax (.reg .edx),
    .movzx8 .edx (at_ .esi 2), .alu .and .edx (.imm 127), .shift .ror .edx 16, .alu .add .eax (.reg .edx),
    .alu .cmp .ecx (.imm 256)]

/-- Store `eax` to `a[j]` if it is less than `q`. -/
def rnTry : Prog isa :=
  .seq (.block [.alu .cmp .eax (.imm qImm)])
    (.ite .b (.block [.store (at_ .edi 0) .eax, .alu .add .edi (.imm 4), .alu .add .ecx (.imm 1)]) (.block []))

def rnBody : Prog isa :=
  .seq (.block rnLoad) (.seq (.ite .b rnTry (.block [])) (.block [.alu .add .esi (.imm 3), .alu .sub .ebp (.imm 1)]))

/-- `esi` at the XOF output, `edi = a`, `ecx = 0`, `ebp = N`. -/
def rnInit (N : Nat) : List Instr :=
  [.alu .add .esi (.imm (BitVec.ofNat 32 outOff)), .mov .edi (.mem (argOp 1)), .mov .ecx (.imm 0),
    .mov .ebp (.imm (BitVec.ofNat 32 N))]

/-- `3N` bytes squeezed, and the loop of `N` iterations over them. -/
def rnPass (N : Nat) : Prog isa :=
  .seq (sponge 2 168 (.imm 34) (3 * N)) (.seq (.block (rnInit N)) (.loop rnBody .ne))

def rejNTT : Prog isa :=
  leaf <|
  .seq (rnPass 280) <|
  .seq (.block [.alu .cmp .ecx (.imm 256)]) <|
  .seq (.ite .b (rnPass 336) (.block [])) (.block (retJ .ecx))

end VG.Impl.MlDsa.X86.Sample
