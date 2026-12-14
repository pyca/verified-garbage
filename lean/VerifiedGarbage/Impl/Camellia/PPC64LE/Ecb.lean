module

public import VerifiedGarbage.Impl.Camellia.PPC64LE.Layers

/-!
# Camellia on PPC64LE: the direction, the subkeys' table and ECB's copies

`Dir`, the direction; the bitsliced table of the subkeys, in the order the
rounds use them (the stored order for encryption, RFC 3713 §2.3.3's for
decryption), which `vg_camellia_modes_prepare` builds; and the two pieces of ECB's groups (`ecb` in
`Modes.lean`, which runs each group through `vg_camellia_crypt_prepared`):
`groupCount`, the blocks of the group (at most eight of the `r30` left,
into `r12`), and `copyBlocks`, which copies `r11` blocks of 16 bytes from
`r9` to `r10` through `r4`. The counts and pointers are public.
-/

@[expose] public section

namespace VG.Impl.Camellia.PPC64LE

open VG.PPC64LE VG.Impl.Aes.PPC64LE

inductive Dir | encrypt | decrypt
  deriving DecidableEq, Repr

/-! ## The subkeys -/

/-- Bitslice the subkey at `[r3 + d]` into the entry at `kp`, and step
`kp` to the next entry. -/
def keyOne (d : Nat) : List Instr :=
  ([.load .d (q 0) .r3 d] : List Instr) ++ ((List.range 7).map fun i => movR (q (i + 1)) (q 0)) ++
  toBs ++ (List.range 8).map (fun j => .store .d (q j) kp (8 * j)) ++
  ([.addi kp kp 64] : List Instr)

/-- `kp := ` the table. -/
def tableSetup : List Instr := [.addi kp sb (8 * keySlot)]

/-- `r7 := ` the address of the postwhitening's entry, `8 g` entries into
the table (`g` the number of groups of six rounds). -/
def endAddr (g : Nat) : List Instr := [.addi .r7 sb (8 * keySlot + 512 * g)]

/-- What depends on the number of groups `g`: `r7` (`endAddr`), the
subkeys the loop bitslices in `t1`, and for decryption `r3` at `kw3`. -/
def groupConsts : Dir → Nat → List Instr
  | .encrypt, g => endAddr g ++ [.li t1 (8 * g + 2)]
  | .decrypt, g => endAddr g ++ [.addi .r3 .r3 (64 * g), .li t1 (8 * g - 2)]

/-- Encryption's table: the `t1` subkeys from `r3`, in order. -/
def encKeys : Prog isa :=
  .seq (.block tableSetup)
    (.loop (.block (keyOne 0 ++ ([.addi .r3 .r3 8, .subi t1 t1 1] : List Instr))) (.nonzero .d t1))

/-- Decryption's table, for `g` groups, `r3` at word `8 g` and `t1 = 8 g - 2`:
`kw3, kw4` (words `8 g`, `8 g + 1`), words `8 g - 1` down to 2, then
`kw1, kw2`. -/
def decKeys : Prog isa :=
  .seq (.block (tableSetup ++ keyOne 0 ++ keyOne 8 ++ ([.subi .r3 .r3 8] : List Instr)))
    (.seq (.loop (.block (keyOne 0 ++ ([.subi .r3 .r3 8, .subi t1 t1 1] : List Instr))) (.nonzero .d t1))
      (.block (([.subi .r3 .r3 8] : List Instr) ++ keyOne 0 ++ keyOne 8)))

/-- The table for 18 rounds (`t0 = 0`) or 24, and `r7` at its
postwhitening entry: the branches set only `groupConsts`, and one copy of
the loops builds either table. -/
def keys (dir : Dir) : Prog isa :=
  .seq (.ite (.zero .d t0) (.block (groupConsts dir 3)) (.block (groupConsts dir 4)))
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
    [ldS t0 (d2Slot + j), .load .d u7 kp (8 * (8 + j)), xorR t0 t0 u7, stS (d2Slot + j) t0])

/-- The slot of the return address, after the tail buffer: the functions
that call the transposes save `LR` there first (`saveLr`) and restore it
last (`loadLr`). -/
def lrSlot : Nat := tailSlot + 16

def saveLr : List Instr := [.mflr .r0, stS lrSlot .r0]
def loadLr : List Instr := [ldS .r0 lrSlot, .mtlr .r0]

/-- Calls of the one copy of `toBs` and of `fromBs`, which lose `LR`, `r0`,
`r11` and `r12`. -/
def toBsCall : Prog isa := .call "vg_camellia_to_bs" (.block toBs)
def fromBsCall : Prog isa := .call "vg_camellia_from_bs" (.block fromBs)

/-- Bitslice both halves, `D2` to its slots and `D1` into the state, and
whiten them with the first two entries; `kp` is left at the first round's. -/
def head : Prog isa :=
  .seq (.block (tableSetup ++ loadWords 1)) (.seq toBsCall (.seq (.block (storeHalf d2Slot ++ loadWords 0))
    (.seq toBsCall (.block (whiten ++ ([.addi kp kp 128] : List Instr))))))

/-- Two rounds: `D2 ^= F(D1, k)`, `D1 ^= F(D2, k')`, with the state holding
`D1` before and after; `t0` is zero when `kp` reaches `r3`. -/
def pairBody : List Instr :=
  round 0 d2Slot ++ round 8 d1Slot ++ ([.addi kp kp 128, .sub t0 kp .r3] : List Instr)

/-- Six rounds, then FL and FLINV unless they were the last; `t0` is zero
when `kp` is at the postwhitening's entry. -/
def groupBody : Prog isa :=
  .seq (.block [.addi .r3 kp 384])
    (.seq (.loop (.block pairBody) (.nonzero .d t0))
      (.seq (.block [.sub t0 kp .r7])
        (.seq (.ite (.nonzero .d t0) (.block flLayer) (.block []))
          (.block [.sub t0 kp .r7]))))

/-- The postwhitening, and the halves back to the blocks, swapped: `D2`
to the left halves, `D1` to the right. -/
def tail : Prog isa :=
  .seq (.block (keyXor 8)) (.seq fromBsCall (.seq (.block (storeWords 1 ++ loadHalf d2Slot ++ keyXor 0))
    (.seq fromBsCall (.block (storeWords 0)))))

/-- The eight blocks in the tail buffer, in place. -/
def crypt8 : Prog isa := .seq head (.seq (.loop groupBody (.nonzero .d t0)) tail)

/-! ## Copying the groups -/

/-- Copy `r11` blocks from `r9` to `r10` (through `r4`). -/
def copyBlocks : Prog isa :=
  .loop (.block [.load .d .r4 .r9 0, .store .d .r4 .r10 0, .load .d .r4 .r9 8, .store .d .r4 .r10 8,
      .addi .r9 .r9 16, .addi .r10 .r10 16, .subi .r11 .r11 1]) (.nonzero .d .r11)

/-- `r12 := min(r30, 8)`, the blocks of a group (through `r4`). -/
def groupCount : Prog isa :=
  .seq (.block [shrI .r4 .r30 3])
    (.ite (.nonzero .d .r4) (.block [.li .r12 8]) (.block [movR .r12 .r30]))

end VG.Impl.Camellia.PPC64LE
