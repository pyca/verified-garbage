module

public import VerifiedGarbage.Impl.Aes.PPC64LE.Sbox
public import VerifiedGarbage.Impl.VBlocks.PPC64LE
public import VerifiedGarbage.Impl.Sm4.PPC64LE.Layers

/-!
# SM4 ECB's groups on PPC64LE

The copies between ECB's data and the tail buffer of
`vg_sm4_crypt_prepared` (`Prepared.lean`), which `vg_sm4_ecb_encrypt` and
`vg_sm4_ecb_decrypt` call: a group of up to sixteen blocks is copied to the
tail buffer and back (`copyIn`, `copyOut`), the data pointer in `r31`,
through `r3`, `r6`, `r9`, `r10` and `r12`, with the working space at `r8`
(`sb`). They hold only public values but the data.
-/

@[expose] public section

namespace VG.Impl.Sm4.PPC64LE

open VG.PPC64LE VG.Impl.Aes.PPC64LE VG.Impl.VBlocks.PPC64LE

inductive Dir | encrypt | decrypt
  deriving DecidableEq, Repr

/-- `r := ` the address of slot `k`. -/
def slotAddr (r : Reg) (k : Nat) : List Instr := [.addi r sb (8 * k)]

/-! ## The groups -/

/-- The group's blocks (at `r31`) to the tail buffer. -/
def copyIn : Prog isa :=
  .seq groupCount (.seq (.block ([movR .r6 .r31] ++ slotAddr .r10 tailSlot ++ [movR .r3 .r12])) copyBlocks)

/-- The tail buffer back to the group's blocks (at `r31`). -/
def copyOut : Prog isa :=
  .seq groupCount (.seq (.block (slotAddr .r6 tailSlot ++ [movR .r10 .r31, movR .r3 .r12])) copyBlocks)

end VG.Impl.Sm4.PPC64LE
