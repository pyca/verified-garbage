module

public import VerifiedGarbage.Impl.Aes.RISCV64.Ctr32

/-!
# AES encryption and decryption of whole blocks, bitsliced, on RISC-V

`vg_aes_encrypt_blocks(schedule = a0, rounds = a1, data = a2, n = a3, scratch = a4)`
and `vg_aes_decrypt_blocks` with the same arguments (`Spec/Aes/Contract.lean`).

As `vg_aes_ctr32` (`Ctr32.lean`), four blocks at a time, with its round
keys bitsliced in the scratch buffer the same way: after moving the scratch
buffer to `a5` (rounded up to a multiple of 8), `n` to `a4` and the data to
`a3`, the callee-saved registers are saved, the masks built, the round keys
bitsliced (the last at byte `lastKey`), then each group of four blocks (or
the last one to three) is loaded from the data into the state registers, a
byte at a time, encrypted (`encrypt4`) or decrypted (`decrypt4`), and stored
back in place.

Decryption runs the inverse cipher (FIPS 197 §5.3) on the round keys of the
forward cipher, from the last down: `kp` starts at the last round key and
steps back 64 bytes each round, and the loop of pairs of rounds ends when it
reaches round key 2, at `a0 + 128`.

Only `a0` (the first round key), `a1`, `a2`, `a3` (the data), `a4` (the
blocks left), `a5` and what is computed from them in `t0` for the branches
hold public values; no address and no branch depends on anything else.
-/

@[expose] public section

namespace VG.Impl.Aes.RISCV64

open VG.RISCV64 VG.Impl.Words.RISCV64

/-- The scratch buffer to `a5`, the number of blocks to `a4`, the data to `a3`. -/
def blocksSetup : List Instr := [movR sb .a4, movR .a4 .a3, movR .a3 .a2]

/-- Load data block `b`: bytes 0–7 into `q b`, bytes 8–15 into `q (b + 4)`, by
doublewords if `w` (the data aligned), else a byte at a time. -/
def loadBlock (w : Bool) (b : Nat) : List Instr :=
  loadLE64W w (q b) t0 t1 .a3 (16 * b) ++ loadLE64W w (q (b + 4)) t0 t1 .a3 (16 * b + 8)

/-- Store `q b` and `q (b + 4)` to data block `b`. -/
def storeBlock (w : Bool) (b : Nat) : List Instr :=
  storeLE64W w (q b) t0 t1 .a3 (16 * b) ++ storeLE64W w (q (b + 4)) t0 t1 .a3 (16 * b + 8)

/-- Four blocks. -/
def loadFull (w : Bool) : List Instr := (List.range 4).flatMap (loadBlock w)

/-- The last one to three blocks. -/
def loadTail (w : Bool) : Prog isa :=
  .seq (.block (loadBlock w 0 ++ ([.addi t0 .a4 (-1)] : List Instr)))
    (.ite (.nonzero t0) (.seq (.block (loadBlock w 1 ++ ([.addi t0 .a4 (-3)] : List Instr)))
        (.ite (.zero t0) (.block (loadBlock w 2)) (.block [])))
      (.block []))

/-- Four blocks, and on to the next four. -/
def storeFull (w : Bool) : List Instr :=
  (List.range 4).flatMap (storeBlock w) ++ ([.addi .a3 .a3 64, .addi .a4 .a4 (-4)] : List Instr)

/-- The last one to three blocks (and none left). -/
def storeTail (w : Bool) : Prog isa :=
  .seq (.block (storeBlock w 0 ++ ([.addi t0 .a4 (-1)] : List Instr)))
    (.seq (.ite (.nonzero t0) (.seq (.block (storeBlock w 1 ++ ([.addi t0 .a4 (-3)] : List Instr)))
        (.ite (.zero t0) (.block (storeBlock w 2)) (.block [])))
      (.block []))
    (.block [.li .a4 0]))

/-- Select doubleword or byte I/O. With a fixed mode the enclosing loop
already checked alignment. -/
def blockIo (mode : Option Bool) (io : Bool → Prog isa) : Prog isa :=
  match mode with
  | some aligned => io aligned
  | none => .seq (.block [.logicImm .and t1 .a3 7]) (.ite (.nonzero t1) (io false) (io true))

/-- Load, transform and store one group of up to four blocks. -/
def blockGroup (mode : Option Bool) (crypt4 : Prog isa) : Prog isa :=
  .seq (.block [shrI t0 .a4 2])
    (.seq (blockIo mode (fun w => .ite (.nonzero t0) (.block (loadFull w)) (loadTail w)))
      (.seq crypt4 (.seq (.block [shrI t0 .a4 2])
        (blockIo mode (fun w => .ite (.nonzero t0) (.block (storeFull w)) (storeTail w))))))

/-- Share the cipher between both I/O paths when using a single loop. -/
def groups (unified : Bool) (crypt4 : Prog isa) : Prog isa :=
  if unified then .loop (blockGroup none crypt4) (.nonzero .a4) else
    .seq (.block [.logicImm .and t0 .a3 7])
      (.ite (.zero t0) (.loop (blockGroup (some true) crypt4) (.nonzero .a4))
        (.loop (blockGroup (some false) crypt4) (.nonzero .a4)))

/-- The return address into `a2` across the groups, where `crypt4` is a call
(`call`), which writes `ra`; `a2` is free once the round keys are made. -/
def raKeep (call : Bool) : List Instr := if call then [movR .a2 .ra] else []
def raBack (call : Bool) : List Instr := if call then [movR .ra .a2] else []

/-- The whole function, around `crypt4`. -/
def blocks (unified : Bool) (crypt4 : Prog isa) (call : Bool := false) : Prog isa :=
  .seq (.block (blocksSetup ++ roundSb ++ saveRegs ++ maskInit ++ keySetup))
    (.seq (.loop (fkBodyWith unified) (.nonzero .a1))
      (.seq (.block (keyDone ++ raKeep call))
        (.seq (.ite (.zero .a4) (.block []) (groups unified crypt4))
          (.block (raBack call ++ restoreRegs)))))

/-- An odd round of the inverse cipher, from form 0 to form 1, and an even
one, back, with `kp` at the previous round key. -/
def invRoundA : List Instr :=
  ([.addi kp kp (-64)] : List Instr) ++ sr2 ++ invSbox0Code ++ addRoundKey ++ invMixColumns1
def invRoundB : List Instr :=
  ([.addi kp kp (-64)] : List Instr) ++ invSbox0Code ++ addRoundKey ++ invMixColumns

/-- The last round of the inverse cipher, with round key 0. -/
def invLastFx : List Instr := ([.addi kp kp (-64)] : List Instr) ++ invSbox0Code ++ addRoundKey

/-- Decrypt the four blocks in `q 0 … q 7` (as `toBs` takes them): pairs of
rounds down to round key 2, and the last two. -/
def decrypt4 : Prog isa :=
  .seq (.block (toBs ++ [.addi kp sb lastKey] ++ addRoundKey))
    (.seq (.loop (.block (invRoundA ++ invRoundB ++ [.sub t0 kp .a0, .addi t0 t0 (-128)])) (.nonzero t0))
      (.block (invRoundA ++ invLastFx ++ fromBs)))

/-- The four-block inverse cipher as an internal function, which the modes
that decrypt call. -/
def decrypt4Call : Prog isa := .call "vg_aes_decrypt4" decrypt4

def encryptBlocks : Prog isa := blocks true encrypt4
def decryptBlocks : Prog isa := blocks false decrypt4Call true

end VG.Impl.Aes.RISCV64
