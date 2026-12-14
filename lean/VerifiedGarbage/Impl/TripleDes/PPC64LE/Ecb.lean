module

public import VerifiedGarbage.Impl.TripleDes.PPC64LE.Block

/-!
# Triple DES's block function, called by the modes on PPC64LE

`blockCall d` calls the block function (`vg_triple_des_block`, which serves
both directions) with the direction `d` in `r6` (`dirOff`), on the block at
`r4` with the schedule at `r3` and its working space at `r5`, as the modes
(`Modes.lean`) and CMAC do. ECB itself is bitsliced (`Bitsliced.lean`).
-/

@[expose] public section

namespace VG.Impl.TripleDes.PPC64LE.Ecb

open VG.PPC64LE VG.Impl.TripleDes.PPC64LE
open VG.Spec.TripleDes (Direction)

def blockCall (d : Direction) : Prog isa :=
  .seq (.block [.li .r6 (dirOff d)]) (.call "vg_triple_des_block" block)

end VG.Impl.TripleDes.PPC64LE.Ecb
