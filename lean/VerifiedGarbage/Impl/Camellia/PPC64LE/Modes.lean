module

public import VerifiedGarbage.Impl.Modes.PPC64LE.Wide
public import VerifiedGarbage.Impl.Modes.CbcChained
public import VerifiedGarbage.Impl.Modes.Ctr
public import VerifiedGarbage.Impl.Camellia.PPC64LE.Layers

/-!
# Camellia's modes on PPC64LE

The modes' functions take two key arguments,
`f(schedule = r3, rounds = r4, iv = r5, data = r6, n = r7, scratch = r8)`,
where the generic modes (`Impl/Modes/PPC64LE/Seq.lean`) take one. So
`wrap` saves the caller's `r28` in the scratch buffer's slot after the
modes' (`extraSlot`), keeps the number of rounds in `r28`, which the modes
and the cores keep, moves the other arguments to the generic modes'
registers, and restores `r28` after them.

`core d` is Camellia's core for the modes on eight blocks, in the direction
`d`, and `oneCore d` the one on a single block, the first of the same buffer:
calls of `vg_camellia_crypt8` and `vg_camellia_crypt1` (`crypt8`, `crypt1`,
`Layers.lean`), which take the schedule in `r3` and the number of rounds in
`r28`, and write no register that the modes keep. CBC and CFB decryption and
CTR take eight blocks a step while eight are left, then one; the serial
modes, CBC and CFB encryption and OFB, one block a step.

The cores' slots are the buffer's 16; with the modes' six after them, `wrap`'s
one, and one more for alignment, the scratch buffer has 24 (`[u64; 24]`).
-/

@[expose] public section

namespace VG.Impl.Camellia.PPC64LE

open VG.PPC64LE
open VG.Impl.Modes.PPC64LE (mov sb)
open VG.Spec.Camellia (Direction)

/-- The cores' slots: eight blocks. -/
def slots : Nat := 16

/-- The slot of the caller's `r28`, after the modes'. -/
def extraSlot : Nat := slots + 6

/-- The scratch buffer's slots. -/
def modeSlots : Nat := slots + 8

/-- The eight blocks at `sb`, in the direction `d`. -/
def call8 (d : Direction) : Prog isa :=
  .seq (.block [.li .r4 (dirBit d)]) (.call "vg_camellia_crypt8" (crypt8 sb))

/-- The block at `sb`, in the direction `d`. -/
def call1 (d : Direction) : Prog isa :=
  .seq (.block [.li .r4 (dirBit d)]) (.call "vg_camellia_crypt1" (crypt1 sb))

/-- Camellia's core for the modes on eight blocks, in the direction `d`. -/
def core (d : Direction) : Modes.PPC64LE.Core where
  prepare := .block []
  crypt := call8 d
  slots := slots
  total := modeSlots
  buf := 0
  G := 8
  bw := 4

/-- The core on one block, in the direction `d`. -/
def oneCore (d : Direction) : Modes.PPC64LE.Core := (core d).withOne (call1 d)

/-- A mode with the two key arguments: the caller's `r28` saved in the
scratch buffer (at `r8`), the number of rounds to `r28`, the other arguments
to the generic modes' registers, and `r28` restored after (from the scratch
buffer, at `sb`). -/
def wrap (p : Prog isa) : Prog isa :=
  .seq (.block [.store .d .r28 .r8 (8 * extraSlot), mov .r28 .r4, mov .r4 .r5, mov .r5 .r6, mov .r6 .r7,
      mov .r7 .r8])
    (.seq p (.block [.load .d .r28 Modes.PPC64LE.sb (8 * extraSlot)]))

/-- `vg_camellia_cbc_encrypt_chained`, with its scratch buffer as the sixth
argument. -/
def cbcEncryptChained : Prog isa := wrap ((oneCore .encrypt).seq (Modes.Mode.cbcEncChained 4))

/-- `vg_camellia_cbc_decrypt_chained`, with its scratch buffer as the sixth
argument. -/
def cbcDecryptChained : Prog isa :=
  wrap ((core .decrypt).seq2With (call1 .decrypt) (Modes.Mode.cbcDecWide 4 8) (Modes.Mode.cbcDecChained 4) 3)

/-- `vg_camellia_ofb`, with its scratch buffer as the sixth argument. -/
def ofb : Prog isa := wrap ((oneCore .encrypt).seq (Modes.Mode.ofb 4))

/-- `vg_camellia_cfb128_encrypt`, with its scratch buffer as the sixth
argument. -/
def cfbEncrypt : Prog isa := wrap ((oneCore .encrypt).seq (Modes.Mode.cfbEnc 4))

/-- `vg_camellia_cfb128_decrypt`, with its scratch buffer as the sixth
argument. -/
def cfbDecrypt : Prog isa :=
  wrap ((core .encrypt).seq2With (call1 .encrypt) (Modes.Mode.cfbDecWide 4 8) (Modes.Mode.cfbDecEarly 4) 3)

/-- `vg_camellia_ctr`, with its scratch buffer as the sixth argument. -/
def ctr : Prog isa :=
  wrap ((core .encrypt).seq2With (call1 .encrypt) (Modes.Mode.ctrWide 8) Modes.Mode.ctrEarly 3)

end VG.Impl.Camellia.PPC64LE
