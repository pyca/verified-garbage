module

public import VerifiedGarbage.Impl.Sm4.PPC64LE.Ecb
public import VerifiedGarbage.Spec.Sm4.Contract

/-!
# SM4's round keys in order, and batches under them, on PPC64LE

`vg_sm4_prepare_keys` and `vg_sm4_crypt_prepared`
(`Proof/Sm4/Prepared.lean`), for ECB and the modes:

* `prepareKeys(schedule = r3, decrypt = r4, ws = r5, ws_len = r6)` copies
  the round keys to the table at slot `tableSlot`, in the order the rounds
  use them, which `decrypt` selects (public): `rk₀ … rk₃₁` for encryption,
  `rk₃₁ … rk₀` for decryption (§7.2), which then runs the same rounds. The
  copies are unrolled, so that every store is at a known offset of the
  working space, for the callers' analysis of constant time
  (`VG.PPC64LE.slotTaint`).
* `cryptPrepared(ws = r3, ws_len = r4)` transforms the sixteen blocks of the
  tail buffer, in four groups (`Layers.lean`), eight times four rounds, with
  the round keys at `r3 + r10` and `r11` counting down.

The working space is `slots` slots, of which the table is what
`vg_sm4_crypt_prepared` reads of the preparation (`layout`). Neither
function writes `r3`, `r5` or a callee-saved register.
-/

@[expose] public section

namespace VG.Impl.Sm4.PPC64LE

open VG.PPC64LE VG.Impl.Aes.PPC64LE VG.Impl.VBlocks.PPC64LE

/-- Round keys `2 m` and `2 m + 1` of the order `d` to the table. -/
def keyPair : Dir → Nat → List Instr
  | .encrypt, m => [.load .d .r9 .r3 (8 * m), .store .d .r9 .r5 (8 * (tableSlot + m))]
  | .decrypt, m => [.load .d .r9 .r3 (8 * (15 - m)), .rotr .d .r9 .r9 32, .store .d .r9 .r5 (8 * (tableSlot + m))]

/-- `vg_sm4_prepare_keys`: the table of the direction `r4` selects. -/
def prepareKeys : Prog isa :=
  .ite (.zero .d .r4) (.block ((List.range 16).flatMap (keyPair .encrypt)))
    (.block ((List.range 16).flatMap (keyPair .decrypt)))

/-- Block `4 j + k`'s offset in the working space. -/
def blockOff (j k : Nat) : Nat := 8 * tailSlot + 16 * (4 * j + k)

/-- The sixteen blocks' words, and the loop's offset and count. -/
def cryptHead : List Instr :=
  loadTables ++ setRots .enc ++ (List.range 4).flatMap (fun j => loadGroup .r3 (blockOff j) j) ++
  [.li .r10 (8 * tableSlot), .li .r11 8]

/-- Four rounds. `lxvd2x` puts the round keys of the pairs in each
doubleword in reverse. -/
def cryptBody : List Instr :=
  [.lxvd2x .v16 .r3 .r10] ++ rounds4 4 .enc (· ^^^ 1) ++ [.addi .r10 .r10 16, .subi .r11 .r11 1]

/-- The words back to the sixteen blocks. -/
def cryptTail : List Instr :=
  (List.range 4).flatMap fun j => turnGroup (3 - ·) j ++ (List.range 4).flatMap fun k => storeBlock .r3 (blockOff j k) k

/-- `vg_sm4_crypt_prepared`: the sixteen blocks of the tail buffer. -/
def cryptPrepared : Prog isa :=
  .seq (.block tableAddr) (.seq (.block cryptHead)
    (.seq (.loop (.block cryptBody) (.nonzero .d .r11)) (.block cryptTail)))

/-! ## ECB

`ecb d(schedule = r3, data = r4, n = r5, scratch = r6)`: `vg_sm4_ecb_encrypt`
and `vg_sm4_ecb_decrypt` with their working space in the scratch buffer,
`ecbSlots` slots: the functions' 48 (`slots`), then the caller's `r30` and
`r31` and the return address, which the function saves there (`ecbEntry`)
and restores (`ecbExit`).

* `vg_sm4_prepare_keys` builds the table of the direction `d` (`ecbPrepare`).
* Each group of up to sixteen blocks is copied to the tail buffer
  (`copyIn`), transformed by `vg_sm4_crypt_prepared` (`ecbCrypt`), and
  copied back (`copyOut`).

Neither function writes `r5` or `r7`, and both keep the callee-saved
registers: `r7` keeps the scratch buffer's address throughout (in `r8` too
between the calls), `r5` the blocks left, `r31` the data pointer, and `r30`
`n` across `vg_sm4_prepare_keys`, which takes the scratch buffer in `r5`.
Only these and the copies' pointers and counts (`r3`, `r6`, `r10`, `r12`,
and the test in `r9`) are addressed or counted, all public. The scratch
buffer's address stays in a register that no call writes, so the analysis of
constant time (`VG.PPC64LE.slotTaint`) knows it, and the slots the functions
save the registers in, on every call.
-/

/-- The bit `vg_sm4_prepare_keys` takes for the direction. -/
def dirBit : Dir → Nat
  | .encrypt => 0
  | .decrypt => 1

/-- ECB's slots for the caller's `r30` and `r31` and the return address. -/
def ecbR30 : Nat := slots
def ecbR31 : Nat := slots + 1
def ecbLr : Nat := slots + 2

/-- ECB's working space, in 8-byte slots: a 16-byte multiple. -/
def ecbSlots : Nat := slots + 4

/-- The return address and the caller's `r30` and `r31` to their slots (of
the scratch buffer, at `r6`); the scratch buffer's address to `r7`, the data
pointer to `r31` and `n` to `r30`. -/
def ecbEntry : List Instr :=
  [.mflr .r0, .store .d .r0 .r6 (8 * ecbLr), .store .d .r30 .r6 (8 * ecbR30),
   .store .d .r31 .r6 (8 * ecbR31), movR .r7 .r6, movR .r31 .r4, movR .r30 .r5]

/-- `vg_sm4_prepare_keys(r3, d, r7, slots)`, then `n` back to `r5` and the
scratch buffer's address to `r8`. -/
def ecbPrepare (d : Dir) : Prog isa :=
  .seq (.block [.li .r4 (dirBit d), movR .r5 .r7, .li .r6 slots])
    (.seq (.call "vg_sm4_prepare_keys" prepareKeys) (.block [movR .r5 .r30, movR sb .r7]))

/-- `vg_sm4_crypt_prepared(r7, slots)`, then the scratch buffer's address
back to `r8`. -/
def ecbCrypt : Prog isa :=
  .seq (.block [movR .r3 .r7, .li .r4 slots])
    (.seq (.call "vg_sm4_crypt_prepared" cryptPrepared) (.block [movR sb .r7]))

/-- Sixteen blocks, or the last one to fifteen, and on to the next. -/
def ecbGroup : Prog isa :=
  .seq copyIn (.seq ecbCrypt (.seq copyOut (.block [.sub .r5 .r5 .r12, .addi .r31 .r31 256])))

/-- The caller's `r30`, the return address and the caller's `r31` restored. -/
def ecbExit : List Instr :=
  [.load .d .r30 .r7 (8 * ecbR30), .load .d .r0 .r7 (8 * ecbLr), .mtlr .r0,
   .load .d .r31 .r7 (8 * ecbR31)]

/-- ECB in the direction `d`. -/
def ecb (d : Dir) : Prog isa :=
  .seq (.block ecbEntry) (.seq (ecbPrepare d)
    (.seq (.ite (.zero .d .r5) (.block []) (.loop ecbGroup (.nonzero .d .r5))) (.block ecbExit)))

/-! ## The layout -/

/-- The direction of the specification. -/
def ofSpecDir : Spec.Sm4.Direction → Dir
  | .encrypt => .encrypt
  | .decrypt => .decrypt

/-- The round key of the table's entry `e`, for the round keys `k` in the
order of the direction. -/
def keyEntry (k : Spec.Sm4.Schedule) : Dir → Nat → Spec.Sm4.Word
  | .encrypt, e => k.getD e 0
  | .decrypt, e => k.getD (31 - e) 0

end VG.Impl.Sm4.PPC64LE
