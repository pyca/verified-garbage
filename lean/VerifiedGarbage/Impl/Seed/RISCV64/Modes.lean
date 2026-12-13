module

public import VerifiedGarbage.Impl.Modes.RISCV64.Shared
public import VerifiedGarbage.Impl.Modes.RISCV64.Wide
public import VerifiedGarbage.Impl.Modes.CbcChained
public import VerifiedGarbage.Impl.Seed.RISCV64.Ecb

/-!
# SEED's modes on RISC-V

`inlineCore d g`: ECB's batch (`Ecb.lean`), inlined, as a core for the modes
(`Impl/Modes/RISCV64/Seq.lean`), on `g` blocks: ECB's
scratch buffer is the core's slots from `coreSlot` (`ecbOff` bytes into the
frame), and ECB's prologue (`prologue`) moves its base to `a5`, saves the
caller's `s0`–`s11` and builds `g16`'s masks; the `g` blocks of the core's
buffer (from slot `bufSlot`, after ECB's slots) are copied into lanes
`0`–`g - 1` of the arrays (ECB's copy loop), sixteen rounds run on every lane
(`rounds d`, the other lanes holding whatever they hold), and those lanes are
copied back,
under the schedule at `a0`, read in place, the round keys in the order of the
direction `d`: encryption's for CBC encryption, OFB and CFB, decryption's
for CBC decryption.

The rounds function (`rounds`, a call) keeps only `a0`–`a3`, `a5` and `a6`
(which it holds in `ra`), and memory is secret to the analysis of constant
time, so the modes' state (`s1`–`s3`, which address and count) waits in
`a1`, `a2` and `a6` (`park`), `ra` itself in the slot after ECB's
(`raOff`), before the buffer; the frame's base (`s4`) is ECB's base less
`ecbOff`. After the block, ECB's epilogue restores `s0`–`s11`, then the
modes' state and `ra` are put back (`coreOut`). `140 + 2 g` slots in all,
with the modes' and one that keeps the frame aligned.

`cbcEncryptChained`, `ofb` and `cfbEncrypt` (schedule = a0, iv = a1,
data = a2, n = a3), whose blocks each need the one before, are the modes over
the core on one block. `cbcDecryptChained` and `cfbDecrypt` take sixteen
blocks a step on the core on sixteen while sixteen are left, then eight,
four, two and one a step on the same core (`levels`, `Core.seqLevels`,
`Impl/Modes/RISCV64/Wide.lean`): the rounds cost the same for any number of
lanes, so the fewer than sixteen blocks a message ends with take at most
four batches, not one each.

`dirCore` wraps this body with named internal calls (`Core.shared`), so the
key preparation and batch code are emitted once across modes, alignment
branches, and wide and tail paths. Two additional slots preserve the
caller's return address and keep the frame aligned; the mode wipes them
with the original frame. The callee computes its own pointers after the
call, which may clobber all temporary registers.
-/

@[expose] public section

namespace VG.Impl.Seed.RISCV64

open VG.RISCV64 VG.Impl.Aes.RISCV64
open VG.Spec.Seed (Direction)

/-- ECB's scratch buffer: the core's slots, from `coreSlot`. -/
def ecbOff : Nat := 8 * Modes.RISCV64.coreSlot

/-- Where `ra` waits during the block, after ECB's slots, as an offset from
ECB's base. -/
def raOff : Nat := 8 * scratchSlots

/-- The core's buffer, after ECB's slots and `ra`'s. -/
def bufSlot : Nat := Modes.RISCV64.coreSlot + scratchSlots + 1

/-- The buffer's offset from ECB's base. -/
def bufOff : Nat := 8 * (scratchSlots + 1)

/-- The modes' state to `a1`, `a2` and `a6`, `ra` to its slot. -/
def park : List Instr := [.store .d .ra sb raOff, movR .a1 .s1, movR .a2 .s2, movR .a6 .s3]

/-- The key pointer at the first round's key; `g` blocks to copy, from the
buffer, into lanes `0`–`g - 1`. -/
def copyFrom (d : Direction) (g : Nat) : List Instr :=
  [.addi .a0 .a0 (keyStart d), .li t2 (g : Int), .addi .t3 sb (bufOff : Int), movR .t4 sb]

/-- ECB's base and prologue, and the modes' state parked. -/
def coreIn (d : Direction) (g : Nat) : List Instr :=
  [.addi t0 Modes.RISCV64.sb ecbOff] ++ prologue t0 ++ park ++ copyFrom d g

/-- `g` blocks to copy out, from lanes `0`–`g - 1` to the buffer. -/
def copyTo (g : Nat) : List Instr := [.li t2 (g : Int), .addi .t3 sb (bufOff : Int), movR .t4 sb]

/-- The key pointer back, the caller's registers restored, the modes' state
and `ra` back, and the frame's base. -/
def coreOut (d : Direction) : List Instr :=
  [.addi .a0 .a0 (-(keyStart d : Int))] ++ seedRestore ++
    [movR .s1 .a1, movR .s2 .a2, movR .s3 .a6, .load .d .ra sb raOff,
      .addi Modes.RISCV64.sb sb (-(ecbOff : Int))]

/-- The blocks: copied into the first `g` lanes, enciphered, and copied back. -/
def coreCrypt (d : Direction) (g : Nat) : Prog isa :=
  .seq (.block (coreIn d g)) (.seq (.loop (.block copyInBody) (.nonzero t2)) (.seq (rounds d)
    (.seq (.block (copyTo g)) (.seq (.loop (.block copyOutBody) (.nonzero t2)) (.block (coreOut d))))))

/-- SEED's core for the modes, in the direction `d`, on `g` blocks (1 or 16). -/
def inlineCore (d : Direction) (g : Nat) : Modes.RISCV64.Core where
  prepare := .block []
  crypt := coreCrypt d g
  total := bufSlot + 2 * g + 1
  buf := bufSlot
  G := g
  bw := 4

/-- Shared key preparation and batch encryption, with a saved return address. -/
def dirCore (d : Direction) (g : Nat) : Modes.RISCV64.Core :=
  (inlineCore d g).shared "vg_legacy_modes_prepare_empty"
    ("vg_seed_modes_crypt_" ++ (if d = .encrypt then "encrypt" else "decrypt") ++ "_" ++ (if g = 1 then "1" else "16"))

/-- The groups of CBC and CFB decryption, `2 ^ lg` blocks for each `lg` in
turn: the batch costs the same for any number of its sixteen blocks. -/
def levels : List Nat := [4, 3, 2, 1]

/-- `vg_seed_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa := (dirCore .encrypt 1).seq (Modes.Mode.cbcEncChained 4)

/-- `vg_seed_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa :=
  (dirCore .decrypt 16).seqLevels levels (Modes.Mode.cbcDecChained 4)

/-- `vg_seed_ofb`. -/
def ofb : Prog isa := (dirCore .encrypt 1).seq (Modes.Mode.ofb 4)

/-- `vg_seed_cfb128_encrypt`. -/
def cfbEncrypt : Prog isa := (dirCore .encrypt 1).seq (Modes.Mode.cfbEnc 4)

/-- `vg_seed_cfb128_decrypt`. -/
def cfbDecrypt : Prog isa :=
  (dirCore .encrypt 16).seqLevels levels (Modes.Mode.cfbDecEarly 4)

end VG.Impl.Seed.RISCV64
