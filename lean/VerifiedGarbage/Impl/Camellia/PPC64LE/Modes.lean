module

public import VerifiedGarbage.Impl.Modes.PPC64LE.Wide
public import VerifiedGarbage.Impl.Modes.CbcChained
public import VerifiedGarbage.Impl.Modes.Ctr
public import VerifiedGarbage.Impl.Camellia.PPC64LE.Prepared
public import VerifiedGarbage.Impl.Camellia.PPC64LE.Serial

/-!
# Camellia's modes on PPC64LE

The modes' functions take two key arguments,
`f(schedule = r3, rounds = r4, iv = r5, data = r6, n = r7, scratch = r8)`,
where the generic modes (`Impl/Modes/PPC64LE/Seq.lean`) take one. So
`wrap` saves the caller's `r28` in the scratch buffer's slot after the
modes' (`extraSlot`), keeps the number of rounds in `r28`, which the modes
and the core keep, moves the other arguments to the generic modes'
registers, and restores `r28` after them.

`dirCore d`: Camellia's core for the modes, its subkeys in the order of the
direction `d`: encryption's for CBC encryption, OFB and CFB, decryption's
for CBC decryption. `prepare` calls `vg_camellia_modes_prepare`, which runs
the body of `vg_camellia_prepare_keys` (`Prepared.lean`), setting the masks
and building the table of bitsliced subkeys, once; `crypt` calls `vg_camellia_crypt_prepared`, which transforms
the eight blocks of the tail buffer in place: CBC and CFB decryption and
CTR take eight blocks a step while eight are left, then one
(`Impl/Modes/PPC64LE/Wide.lean`). Preparing the key costs about as much as
a batch, so CBC and CFB decryption and CTR of fewer than eight blocks take
them one a step by the single-block core instead (`Modes.PPC64LE.pick`;
`Serial.decCore` for CBC decryption). The serial
modes, CBC and CFB encryption and OFB, take one block a step, by the
single-block core (`Serial.lean`),
which takes the same scratch buffer.

Both functions use every callee-saved register, which they save in their
working space and restore. The body of `vg_camellia_prepare_keys` stores
through a pointer that the analysis of constant time cannot place, after
which it knows nothing of the working space: so while it runs, the values
the core must keep public (the modes' state in `r29`–`r31`, the schedule's
address in `r3`, the number of rounds and the scratch buffer's address)
wait in registers the body does not write (`r0`, `r5`, `r6`, `r9`–`r12`),
so that none of them passes through memory. Around the call,
`vg_camellia_crypt_prepared` keeps `r28`–`r31` in its working space, whose
slots the analysis follows, and writes neither `r6` nor `r10`, which keep
the scratch buffer's address and `r3`.

The core's slots are the functions' 414 (`slots`), the modes' six after
them, `wrap`'s one, and one more for alignment: 422 in all
(`[u64; 422]`).

`cbcEncryptChained`, `cbcDecryptChained`, `ofb`, `cfbEncrypt`,
`cfbDecrypt` and `ctr` are the modes over it.
-/

@[expose] public section

namespace VG.Impl.Camellia.PPC64LE

open VG.PPC64LE
open VG.Impl.Modes.PPC64LE (mov)

/-- The slot of the caller's `r28`, after the modes'. -/
def extraSlot : Nat := slots + 6

/-- The scratch buffer's slots. -/
def modeSlots : Nat := slots + 8

/-- The bit `vg_camellia_prepare_keys` takes for the direction. -/
def dirBit : Dir → Nat
  | .encrypt => 0
  | .decrypt => 1

/-- The code of `vg_camellia_modes_prepare(decrypt = r5, sb = r6)`:
`vg_camellia_prepare_keys`'s body (schedule = r3, rounds = r4, decrypt = r5,
ws = r6), the modes' state, `r3` and the number of rounds kept meanwhile in
`r9`–`r12` and `r0` (which the call leaves unknown, so they are set after
it), and `sb` in `r6`. -/
def prepareBody : Prog isa :=
  .seq (.block [mov .r4 .r28, mov .r9 .r29, mov .r10 .r30, mov .r11 .r31, mov .r12 .r3, mov .r0 .r28])
    (.seq prepareKeys
      (.block [mov .r5 .r6, mov .r3 .r12, mov .r28 .r0, mov .r29 .r9, mov .r30 .r10, mov .r31 .r11]))

/-- The preparation for the direction `d`: `sb` in `r6`, `d`'s bit in `r5`,
and a call of `vg_camellia_modes_prepare`, one internal function that every
mode calls. -/
def prepareCore (d : Dir) : Prog isa :=
  .seq (.block [mov .r6 .r5, .li .r5 (dirBit d)]) (.call "vg_camellia_modes_prepare" prepareBody)

/-- A call of `vg_camellia_crypt_prepared(r28, sb, slots)`, `r3` kept in `r10`
and `sb` in `r6`, which the function does not write. -/
def cryptCall : Prog isa :=
  .seq (.block [mov .r10 .r3, mov .r6 .r5, mov .r3 .r28, mov .r4 .r5, .li .r5 slots])
    (.seq (.call "vg_camellia_crypt_prepared" cryptPrepared) (.block [mov .r5 .r6, mov .r3 .r10]))

/-- Camellia's core for the modes, in the direction `d`. -/
def dirCore (d : Dir) : Modes.PPC64LE.Core where
  prepare := prepareCore d
  crypt := cryptCall
  slots := slots
  total := modeSlots
  buf := tailSlot
  G := 8
  bw := 4

/-- A mode with the two key arguments: the caller's `r28` saved in the
scratch buffer (at `r8`), the number of rounds to `r28`, the other arguments
to the generic modes' registers, and `r28` restored after (from the scratch
buffer, at `sb`). -/
def wrap (p : Prog isa) : Prog isa :=
  .seq (.block [.store .d .r28 .r8 (8 * extraSlot), mov .r28 .r4, mov .r4 .r5, mov .r5 .r6, mov .r6 .r7,
      mov .r7 .r8])
    (.seq p (.block [.load .d .r28 Modes.PPC64LE.sb (8 * extraSlot)]))

/-- `vg_camellia_cbc_encrypt_chained`, with its scratch buffer as the sixth
argument: one block a step, by the single-block core. -/
def cbcEncryptChained : Prog isa := wrap (Serial.core.seq (Modes.Mode.cbcEncChained 4))

/-- `vg_camellia_cbc_decrypt_chained`, with its scratch buffer as the sixth
argument: eight blocks a step, then one; fewer than eight blocks one a step
by the single-block decryption core, without the bitsliced key. -/
def cbcDecryptChained : Prog isa :=
  wrap (Modes.PPC64LE.pick 3 (Serial.decCore.seq (Modes.Mode.cbcDecChained 4))
    ((dirCore .decrypt).seq2 (Modes.Mode.cbcDecWide 4 8) (Modes.Mode.cbcDecChained 4) 3))

/-- `vg_camellia_ofb`, with its scratch buffer as the sixth argument: one
block a step, by the single-block core. -/
def ofb : Prog isa := wrap (Serial.core.seq (Modes.Mode.ofb 4))

/-- `vg_camellia_cfb128_encrypt`, with its scratch buffer as the sixth
argument: one block a step, by the single-block core. -/
def cfbEncrypt : Prog isa := wrap (Serial.core.seq (Modes.Mode.cfbEnc 4))

/-- `vg_camellia_cfb128_decrypt`, with its scratch buffer as the sixth
argument: eight blocks a step, then one; fewer than eight blocks one a step
by the single-block core, without the bitsliced key. -/
def cfbDecrypt : Prog isa :=
  wrap (Modes.PPC64LE.pick 3 (Serial.core.seq (Modes.Mode.cfbDec 4))
    ((dirCore .encrypt).seq2 (Modes.Mode.cfbDecWide 4 8) (Modes.Mode.cfbDecEarly 4) 3))

/-- `vg_camellia_ctr`, with its scratch buffer as the sixth argument: eight
blocks a step, then one; fewer than eight blocks one a step by the
single-block core, without the bitsliced key. -/
def ctr : Prog isa :=
  wrap (Modes.PPC64LE.pick 3 (Serial.core.seq Modes.Mode.ctrEarly)
    ((dirCore .encrypt).seq2 (Modes.Mode.ctrWide 8) Modes.Mode.ctrEarly 3))

/-! ## ECB through the prepared functions -/

/-- ECB's slots for the return address and the caller's `r28`–`r31`, after
the functions' 414. -/
def ecbLrSlot : Nat := slots
def ecbSaveSlot (i : Nat) : Nat := slots + 1 + i

/-- The return address and the caller's `r28`–`r31` to their slots (of the
scratch buffer, at `r7`); the number of rounds to `r28`, `n` to `r30`, the
data pointer to `r31` and the scratch buffer's address to `r5`. -/
def ecbEntry : List Instr :=
  [.mflr .r0, .store .d .r0 .r7 (8 * ecbLrSlot), .store .d .r28 .r7 (8 * ecbSaveSlot 0),
   .store .d .r29 .r7 (8 * ecbSaveSlot 1), .store .d .r30 .r7 (8 * ecbSaveSlot 2),
   .store .d .r31 .r7 (8 * ecbSaveSlot 3), mov .r28 .r4, mov .r30 .r6, mov .r31 .r5, mov .r5 .r7]

/-- Eight blocks, or the last one to seven, through the tail buffer and
`vg_camellia_crypt_prepared`, and on to the next. -/
def ecbGroup : Prog isa :=
  .seq groupCount (.seq (.block [mov .r9 .r31, .addi .r10 .r5 (8 * tailSlot), mov .r11 .r12]) (.seq copyBlocks
    (.seq cryptCall (.seq groupCount (.seq (.block [.addi .r9 .r5 (8 * tailSlot), mov .r10 .r31, mov .r11 .r12])
      (.seq copyBlocks (.block [.sub .r30 .r30 .r12, .addi .r31 .r31 128])))))))

/-- The return address and the caller's `r28`–`r31` restored. -/
def ecbExit : List Instr :=
  [.load .d .r28 .r5 (8 * ecbSaveSlot 0), .load .d .r29 .r5 (8 * ecbSaveSlot 1),
   .load .d .r30 .r5 (8 * ecbSaveSlot 2), .load .d .r31 .r5 (8 * ecbSaveSlot 3),
   .load .d .r0 .r5 (8 * ecbLrSlot), .mtlr .r0]

/-- ECB in the direction `d`: the table by `vg_camellia_modes_prepare`, then
the groups. -/
def ecb (d : Dir) : Prog isa :=
  .seq (.block ecbEntry) (.seq (prepareCore d)
    (.seq (.ite (.zero .d .r30) (.block []) (.loop ecbGroup (.nonzero .d .r30))) (.block ecbExit)))

end VG.Impl.Camellia.PPC64LE
