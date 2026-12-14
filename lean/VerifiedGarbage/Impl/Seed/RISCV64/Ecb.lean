module

public import VerifiedGarbage.Impl.Seed.RISCV64.G16
public import VerifiedGarbage.Impl.Words.RISCV64
public import VerifiedGarbage.Impl.Words64.RISCV64
public import VerifiedGarbage.Spec.Seed

/-!
# SEED ECB on RISC-V

`vg_seed_ecb_{en,de}crypt(schedule = a0, data = a1, n = a2, scratch = a3)`.
As on PPC64LE (`Impl/Seed/PPC64LE/Ecb.lean`): sixteen blocks at a time
(fewer in the last batch), each round's three `G`s computed for all of them
at once by `g16`. The scratch buffer (moved to `a5`, the base `g16` uses)
holds `g16`'s slots, the blocks' state as four arrays of sixteen 32-bit
words, one per word of the block (`L0`, `L1`, `R0`, `R1`:
`arrSlot 0 … arrSlot 3`), the intermediate arrays `a`, `c` and `d` of the
round function, the masks of `g16`'s linear layers (from slot `kSlot`,
built once by `buildMasks`, and pointed to by `a3`), and the callee-saved
registers `s0`–`s11`, which `g16` uses.

* A batch copies its blocks' big-endian words, a byte at a time (the
  contract states no alignment for the data), into the arrays, and back the
  same way; lanes past the batch hold whatever they held, and their results
  are not stored.
* A round loads its two round keys, little-endian a byte at a time, and
  computes, lane by lane, `a = R0 ⊕ K0` and `a ⊕ R1 ⊕ K1`; `c = G` of that;
  `c + a`; `d = G` of that; `d + c`; `e = G` of that; and `L0 ⊕ (e + d)`
  and `L1 ⊕ e`, which become the new `R0` and `R1` as the halves are
  exchanged (`swapHalves`). After sixteen rounds, the halves are exchanged
  once too often, so the copy out takes `R` first. The sums are 64-bit
  `add`s of the zero-extended words, of which `sw` keeps the low 32 bits.
* Encryption steps through the round keys from the first, decryption from
  the last (`keyStart`); the key pointer is moved back after the sixteen
  rounds. Both functions call one body (`ecbShared`), which takes the first
  key's offset in `a4` and keeps the step between keys in `ra`.
* The key pointer (`a0`), the data pointer (`a1`), the blocks left (`a2`),
  the masks' pointer (`a3`), the rounds left (`a4`) and the step (`ra`) stay
  in registers that `g16` does not write. Every address and branch depends
  only on them, the scratch base and the copy loops' cursors and counter
  (`t2`, `t3`, `t4`).
-/

@[expose] public section

namespace VG.Impl.Seed.RISCV64

open VG.RISCV64 VG.Impl.Aes.RISCV64 VG.Impl.Words.RISCV64
open VG.Spec.Seed (Direction)

/-! ## Scratch slots -/

/-- The arrays of `a`, `c` and `d`. -/
def aSlot : Nat := 48
def cSlot : Nat := 56
def dSlot : Nat := 64
/-- The array of word `w` of the blocks: `L0`, `L1`, `R0`, `R1`. -/
def arrSlot (w : Nat) : Nat := 72 + 8 * w
/-- The callee-saved registers and their slots. -/
def seedSaved : List (Reg × Nat) :=
  [(.s0, 117), (.s1, 118), (.s2, 119), (.s3, 120), (.s4, 121), (.s5, 122), (.s6, 123),
   (.s7, 124), (.s8, 125), (.s9, 126), (.s10, 127), (.s11, 128)]

/-- The scratch buffer's size, in slots. -/
def scratchSlots : Nat := 129

/-! ## 32-bit lanes -/

/-- Lane `b` of the array starting at slot `k`, as a byte offset. -/
def laneOff (k b : Nat) : Nat := 8 * k + 4 * b

def ldW (d : Reg) (k b : Nat) : Instr := .load .w d sb (laneOff k b)
def stW (k b : Nat) (r : Reg) : Instr := .store .w r sb (laneOff k b)
def addW (d n m : Reg) : Instr := .add d n m

/-- The round keys `K0` and `K1`, during a round's first step. -/
def k0R : Reg := .t5
def k1R : Reg := .t6

/-! ## A round -/

def step1 (b : Nat) : List Instr :=
  [ldW t0 (arrSlot 2) b, xorR t0 t0 k0R, stW aSlot b t0, ldW t1 (arrSlot 3) b,
   xorR t0 t0 t1, xorR t0 t0 k1R, stW (tSlot 0) b t0]

/-- `c := G(…)`, `T := c + a`. -/
def step2 (b : Nat) : List Instr :=
  [ldW t0 (tSlot 0) b, stW cSlot b t0, ldW t1 aSlot b, addW t0 t0 t1, stW (tSlot 0) b t0]

/-- `d := G(…)`, `T := d + c`. -/
def step3 (b : Nat) : List Instr :=
  [ldW t0 (tSlot 0) b, stW dSlot b t0, ldW t1 cSlot b, addW t0 t0 t1, stW (tSlot 0) b t0]

/-- `e := G(…)`, `L1 := L1 ⊕ e`, `L0 := L0 ⊕ (e + d)`. -/
def step4 (b : Nat) : List Instr :=
  [ldW t0 (tSlot 0) b, ldW t1 (arrSlot 1) b, xorR t1 t1 t0, stW (arrSlot 1) b t1,
   ldW t1 dSlot b, addW t0 t0 t1, ldW t1 (arrSlot 0) b, xorR t0 t0 t1,
   stW (arrSlot 0) b t0]

def lanes16 (f : Nat → List Instr) : List Instr := (List.range 16).flatMap f

/-- Exchange the halves `L` and `R`, a slot at a time. -/
def swapHalves : List Instr :=
  (List.range 16).flatMap fun k =>
    [ldS t0 (arrSlot 0 + k), ldS t1 (arrSlot 2 + k), stS (arrSlot 0 + k) t1,
     stS (arrSlot 2 + k) t0]

/-- Where the first round's key is, from the schedule. -/
def keyStart : Direction → Nat
  | .encrypt => 0
  | .decrypt => 120

/-- Moves the key pointer to the next round's key. -/
def keyNext : Direction → Instr
  | .encrypt => .addi .a0 .a0 8
  | .decrypt => .addi .a0 .a0 (-8)

/-- Moves the key pointer back by sixteen rounds' keys. -/
def keyBack : Direction → Instr
  | .encrypt => .addi .a0 .a0 (-128)
  | .decrypt => .addi .a0 .a0 128

/-- One round, with its key at `a0`; `kn` moves `a0` to the next round's
key; counts down `a4`. -/
def roundG (kn : Instr) : List Instr :=
  loadLE32 k0R t0 .a0 0 ++ loadLE32 k1R t0 .a0 4 ++
  lanes16 step1 ++ g16 ++ lanes16 step2 ++ g16 ++ lanes16 step3 ++ g16 ++ lanes16 step4 ++
  swapHalves ++ [kn, .addi .a4 .a4 (-1)]

/-- One round in the direction `d`. -/
def round (d : Direction) : List Instr := roundG (keyNext d)

/-- Sixteen rounds, then `kb` moves the key pointer back to the first round's key. -/
def roundsG (kn : Instr) (kb : List Instr) : Prog isa :=
  .seq (.block [.li .a4 16])
    (.seq (.loop (.block (roundG kn)) (.nonzero .a4)) (.block kb))

/-- Sixteen rounds in the direction `d`, which the modes inline. -/
def rounds (d : Direction) : Prog isa := roundsG (keyNext d) [keyBack d]

/-! ## Batches -/

/-- `t2 := min(a2, 16)`, the blocks of this batch. -/
def batchSize : Prog isa :=
  .seq (.block [shrI t2 .a2 4])
    (.ite (.nonzero t2) (.block [.li t2 16]) (.block [movR t2 .a2]))

/-- Copy one block (at `t3`) into the arrays' lane at `t4`, its words
big-endian; move on to the next. -/
def copyInBody : List Instr :=
  ((List.range 4).flatMap fun w =>
    loadBE32 t0 t1 .t3 (4 * w) ++ [.store .w t0 .t4 (8 * arrSlot w)]) ++
  ([.addi .t3 .t3 16, .addi .t4 .t4 4, .addi t2 t2 (-1)] : List Instr)

/-- Copy a lane out to one block, `R` first (see the rounds). -/
def copyOutBody : List Instr :=
  ((List.range 4).flatMap fun w =>
    .load .w t0 .t4 (8 * arrSlot ((w + 2) % 4)) :: storeBE 4 t0 t1 .t3 (4 * w)) ++
  ([.addi .t3 .t3 16, .addi .t4 .t4 4, .addi t2 t2 (-1)] : List Instr)

def copyStart : List Instr := [movR .t3 .a1, movR .t4 sb]

def copyIn : Prog isa :=
  .seq batchSize (.seq (.block copyStart) (.loop (.block copyInBody) (.nonzero t2)))

/-- Copy out, then move the data pointer past the batch and count it, and
finish moving the key pointer back (`keyBackR`). -/
def copyOut : Prog isa :=
  .seq batchSize (.seq (.block copyStart)
    (.seq (.loop (.block copyOutBody) (.nonzero t2))
      (.seq batchSize (.block [movR .a1 .t3, .sub .a2 .a2 t2, .sub .a0 .a0 .s1]))))

def batchG (kn : Instr) (kb : List Instr) : Prog isa := .seq copyIn (.seq (roundsG kn kb) copyOut)

/-! ## The function -/

def seedSave : List Instr := seedSaved.map fun (r, k) => stS k r
def seedRestore : List Instr := seedSaved.map fun (r, k) => ldS r k

/-- Build `g16`'s masks in their slots, through `t0` and `t1`. -/
def buildMasks : List Instr :=
  gKs.flatMap fun (j, v) => Words64.RISCV64.movImm64 t0 t1 v ++ [stS (kSlot + j) t0]

/-- The scratch buffer (passed in `r`) to `a5`, the callee-saved registers
saved, and the masks built and pointed to by `a3`. -/
def prologue (r : Reg) : List Instr :=
  [movR sb r] ++ seedSave ++ buildMasks ++ [.addi kb sb ((8 * kSlot : Nat) : Int)]

/-! ## One body for both directions

`vg_seed_ecb`, which both ECB functions call, takes the first round key's
offset in the schedule in `a4` (`keyStart`: 0 or 120) and steps through the
keys by `8 - 16 * (a4 >> 6)` (8 or -8), kept in `ra`, the one register
besides those the rounds use that `g16` leaves alone. The body's own return
address waits in the scratch buffer's slot `scratchSlots` (`raIn`), and the
caller's in the slot after it (`raOut`): the buffer is `ecbSlots`
doublewords. -/

/-- Where the body keeps its return address, and where the caller keeps its own. -/
def raIn : Nat := 8 * scratchSlots
def raOut : Nat := 8 * scratchSlots + 8

/-- The ECB functions' scratch buffer, in doublewords: the body's slots, the
two return addresses, and one more for a frame of a multiple of 16 bytes. -/
def ecbSlots : Nat := scratchSlots + 3

/-- The key pointer at the first round's key, and the step between keys,
`8 - 16 * (a4 >> 6)`, in `ra`. The alignment, which runs once a call,
leaves the batches' loop 16 bytes into a 64-byte line, and so each loop
in it at the same place in its line as in the code of one direction
before the body was shared (`.p2align 6`, then 16 bytes to the loop). -/
def stepRegs : List Instr :=
  [shrI .ra .a4 6, .align 6, shlI .ra .ra 4, .add .a0 .a0 .a4, .li .t0 8, .sub .ra .t0 .ra]

/-- The return address to its slot, then `stepRegs`. -/
def stepSetup : List Instr := .store .d .ra sb raIn :: stepRegs

/-- Moves the key pointer by the step in `ra`. -/
def keyNextR : Instr := .add .a0 .a0 .ra

/-- Sixteen steps of `ra`, in `s1`, which `copyOut` then takes from the key
pointer, moving it back: `s1` outlasts the copy out, and this way the copy
out's loop is as far from the rounds' as before. -/
def keyBackR : List Instr := [shlI .s1 .ra 4]

/-- The body of both directions, with the first round key's offset in `a4`. -/
def ecbShared : Prog isa :=
  .seq (.block (prologue .a3 ++ stepSetup))
    (.seq (.ite (.zero .a2) (.block []) (.loop (batchG keyNextR keyBackR) (.nonzero .a2)))
      (.block (seedRestore ++ ([.load .d .ra sb raIn] : List Instr))))

/-- ECB in the direction `d`: the shared body, called with the first round
key's offset in `a4`, the caller's return address in the buffer meanwhile. -/
def ecbCall (d : Direction) : Prog isa :=
  .seq (.block [.li .a4 (keyStart d), .store .d .ra .a3 raOut])
    (.seq (.call "vg_seed_ecb" ecbShared) (.block [.load .d .ra sb raOut]))

def encrypt : Prog isa := ecbCall .encrypt
def decrypt : Prog isa := ecbCall .decrypt

end VG.Impl.Seed.RISCV64
