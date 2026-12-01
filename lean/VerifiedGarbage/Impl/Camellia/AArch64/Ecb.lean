module

public import VerifiedGarbage.Impl.Camellia.AArch64.Layers

/-!
# Camellia, bitsliced, on AArch64: the subkeys and eight blocks

What `vg_camellia_prepare_keys` and `vg_camellia_crypt_prepared`
(`Prepared.lean`) run, which ECB (`Ctr.lean`), CTR, CBC decryption and CFB
decryption call:

* The subkeys are bitsliced into the table at slot 96, in the order the
  rounds use them (`keys`): the stored order for encryption; for decryption
  the order RFC 3713 §2.3.3 swaps them into, `kw3, kw4`, then the subkeys
  between `kw2` and `kw3` from the last back to the first, then `kw1,
  kw2`. Decryption then runs the same rounds as encryption.
* The eight blocks in the tail buffer (`crypt8`): both halves bitsliced,
  the prewhitening, groups of six rounds with FL and FLINV between them,
  the postwhitening, and the halves stored back swapped.

`x0` (the schedule, then the end of six rounds), `x1` (the table, then the
round key's entry), `x4` (the postwhitening's entry), `x5` and the loop
tests (`t0`, `t1`) hold public values; no address and no branch depends on
anything else. The rounds use only the state, the temporaries and the
scratch buffer, so the public values stay in `x0`–`x4` throughout.
-/

@[expose] public section

namespace VG.Impl.Camellia.AArch64

open VG.AArch64 VG.Impl.Aes.AArch64

inductive Dir | encrypt | decrypt
  deriving DecidableEq, Repr

/-! ## The subkeys -/

/-- The planes of the subkey in `q 0`, the same for every block, to `q 0 … q 7`:
its bytes interleaved to their places in a plane (as `zip1` and `zip2` move
them), and plane `j` the bits `j` of those bytes, each copied to the eight
bits of its byte. -/
def keyPlanes : List Instr :=
  imm .x15 0x00000000FFFF0000 ++ swapIn (q 0) t0 .x15 16 ++
  imm .x15 0x0000FF000000FF00 ++ swapIn (q 0) t0 .x15 8 ++
  imm .x15 0x0101010101010101 ++ [movR (q 7) (q 0)] ++
  (List.range 8).flatMap fun j =>
    [.logicRor .and .x (q j) .x15 (q 7) j, .logicRor .eor .x (q j) (q j) (q j) 63,
     .logicRor .eor .x (q j) (q j) (q j) 62, .logicRor .eor .x (q j) (q j) (q j) 60]

/-- Bitslice the subkey at `x0` into the entry at `kp`, and step `kp` to the
next entry. -/
def keyOne : List Instr :=
  ([.ldr .x (q 0) .x0 0] : List Instr) ++ keyPlanes ++
  (List.range 8).map (fun j => .str .x (q j) kp (8 * j)) ++
  ([.addImm .x kp kp 64] : List Instr)

/-- A call of `keyOne`, the one copy of it, which loses `x30`. -/
def keyCall : Prog isa := .call "vg_camellia_prepare_key" (.block keyOne)

/-- `kp := ` the table. -/
def tableSetup : List Instr := [movR kp sb, .addImm .x kp kp (8 * keySlot)]

/-- `x4 := ` the address of the postwhitening's entry, `8 g` entries into
the table (`g` the number of groups of six rounds). -/
def endAddr (g : Nat) : List Instr := [movR .x4 sb, .addImm .x .x4 .x4 (8 * keySlot + 512 * g)]

/-- What depends on the number of groups `g`: `x4` (`endAddr`), the
subkeys the loop bitslices in `t1`, and for decryption `x0` at `kw3`. -/
def groupConsts : Dir → Nat → List Instr
  | .encrypt, g => endAddr g ++ [.movz .x t1 (BitVec.ofNat 16 (8 * g + 2)) 0]
  | .decrypt, g => endAddr g ++ [.addImm .x .x0 .x0 (64 * g), .movz .x t1 (BitVec.ofNat 16 (8 * g - 2)) 0]

/-- Encryption's table: the `t1` subkeys from `x0`, in order. -/
def encKeys : Prog isa :=
  .seq (.block tableSetup)
    (.loop (.seq keyCall (.block [.addImm .x .x0 .x0 8, .subImm .x t1 t1 1])) (.nonzero .x t1))

/-- Decryption's table, for `g` groups, `x0` at word `8 g` and `t1 = 8 g - 2`:
`kw3, kw4` (words `8 g`, `8 g + 1`), words `8 g - 1` down to 2, then
`kw1, kw2`. -/
def decKeys : Prog isa :=
  .seq (.block tableSetup) (.seq keyCall (.seq (.block [.addImm .x .x0 .x0 8]) (.seq keyCall
    (.seq (.block [.subImm .x .x0 .x0 16])
      (.seq (.loop (.seq keyCall (.block [.subImm .x .x0 .x0 8, .subImm .x t1 t1 1])) (.nonzero .x t1))
        (.seq (.block [.subImm .x .x0 .x0 8]) (.seq keyCall (.seq (.block [.addImm .x .x0 .x0 8]) keyCall))))))))

/-- The table for 18 rounds (`t0 = 0`) or 24, and `x4` at its
postwhitening entry: the branches set only `groupConsts`, and one copy of
the loops builds either table. -/
def keys (dir : Dir) : Prog isa :=
  .seq (.ite (.zero .x t0) (.block (groupConsts dir 3)) (.block (groupConsts dir 4)))
    (match dir with | .encrypt => encKeys | .decrypt => decKeys)

/-! ## Eight blocks, in the tail buffer -/

/-- Load half `h` (0 for `D1`, 1 for `D2`) of the eight blocks in the tail buffer. -/
def loadWords (h : Nat) : List Instr := (List.range 8).map fun b => ldS (q b) (tailSlot + 2 * b + h)

/-- Store the eight words to half `h` of the blocks in the tail buffer. -/
def storeWords (h : Nat) : List Instr := (List.range 8).map fun b => stS (tailSlot + 2 * b + h) (q b)

/-- The prewhitening, after `D1` is bitsliced into the state: `D1 ^= kw1`
into the state and its slots, `D2 ^= kw2` in its slots. -/
def whiten : List Instr :=
  keyXor 0 ++ storeHalf d1Slot ++
  ((List.range 8).flatMap fun j =>
    [ldS t0 (d2Slot + j), .ldr .x u7 kp (8 * (8 + j)), eorR t0 t0 u7, stS (d2Slot + j) t0])

/-- Calls of the one copy of `toBs` and of `fromBs`, which lose `x30`. -/
def toBsCall : Prog isa := .call "vg_camellia_to_bs" (.block toBs)
def fromBsCall : Prog isa := .call "vg_camellia_from_bs" (.block fromBs)

/-- Bitslice both halves, `D2` to its slots and `D1` into the state, and
whiten them with the first two entries; `kp` is left at the first round's. -/
def head : Prog isa :=
  .seq (.block (tableSetup ++ loadWords 1)) (.seq toBsCall (.seq (.block (storeHalf d2Slot ++ loadWords 0))
    (.seq toBsCall (.block (whiten ++ ([.addImm .x kp kp 128] : List Instr))))))

/-- Two rounds: `D2 ^= F(D1, k)`, `D1 ^= F(D2, k')`, with the state holding
`D1` before and after; `t0` is zero when `kp` reaches `x0`. -/
def pairBody : Prog isa :=
  .seq (round 0 d2Slot) (.seq (round 8 d1Slot) (.block [.addImm .x kp kp 128, .sub .x t0 kp .x0]))

/-- Six rounds, then FL and FLINV unless they were the last; `t0` is zero
when `kp` is at the postwhitening's entry. -/
def groupBody : Prog isa :=
  .seq (.block [.addImm .x .x0 kp 384])
    (.seq (.loop pairBody (.nonzero .x t0))
      (.seq (.block [.sub .x t0 kp .x4])
        (.seq (.ite (.nonzero .x t0) (.block flLayer) (.block []))
          (.block [.sub .x t0 kp .x4]))))

/-- The postwhitening, and the halves back to the blocks, swapped: `D2`
to the left halves, `D1` to the right. -/
def tail : Prog isa :=
  .seq (.block (keyXor 8)) (.seq fromBsCall (.seq (.block (storeWords 1 ++ loadHalf d2Slot ++ keyXor 0))
    (.seq fromBsCall (.block (storeWords 0)))))

/-- The eight blocks in the tail buffer, in place. -/
def crypt8 : Prog isa := .seq head (.seq (.loop groupBody (.nonzero .x t0)) tail)

/-! ## Copying blocks -/

/-- Copy `x17` blocks from `x14` to `x15` (through `t0`). -/
def copyBlocks : Prog isa :=
  .loop (.block [.ldr .x t0 .x14 0, .str .x t0 .x15 0, .ldr .x t0 .x14 8, .str .x t0 .x15 8,
      .addImm .x .x14 .x14 16, .addImm .x .x15 .x15 16, .subImm .x .x17 .x17 1]) (.nonzero .x .x17)

end VG.Impl.Camellia.AArch64
