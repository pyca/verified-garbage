module

public import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.Half

/-!
# SLH-DSA on AArch64: four SHAKE256 hashes of one block each, in registers

`thash4` (`Thash4.lean`) for the messages that nearly every call has: `PK.seed ‖ ADRS ‖ M`
with `M` of `n` bytes (`F`, `PRF`) or `2n` (`H`), for `n` 16 or 32. They fit a block, so the
states are the messages and constants, which go to registers and never to memory:
the first two lanes' states to `v0`–`v24`, and the third's and then the
fourth's to the general registers, as `vg_keccak_f1600_x2half_x1_sha3` has them (`Hybrid/Half.lean`), which
does half of the pair's rounds in each of the loop's two iterations.

Only the lanes from word `short n` on depend on the length, with one branch for the pair and one
for the other two states.

`work[0..336)` is the permutation's window; the slots after it hold the first
lane's address, the stride, the address of the lane whose hash is next, which half of the
pair's rounds is next, and what `len` is above the shorter length. The callee-saved registers
are in `work[400..608)`.
-/

@[expose] public section

namespace VG.Impl.SlhDsa.AArch64.Thash4Block

open VG.AArch64
open VG.Impl.Sha3.AArch64.Scalar (lreg pend loadLane storeLane)
open VG.Impl.Sha3.AArch64.Sha3.Vector (vreg)

/-- The words of a message whose `M` is `n` bytes, and of one whose `M` is `2n`. -/
def short (n : Nat) : Nat := (2 * n + 32) / 8
def long (n : Nat) : Nat := (3 * n + 32) / 8

/-- `x13` = `len` less the shorter length, and `x14` = 0 if that is 0 or `n`. -/
def pick (n : Nat) : List Instr :=
  [.subImm .x .x13 .x2 (2 * n + 32), .movz .x .x14 (BitVec.ofNat 16 n) 0, .bicRor .x .x14 .x13 .x14 0]

/-- Word `i` of the block after a message of `w` words: SHAKE's suffix and the padding's last bit. -/
def padWord (w i : Nat) : BitVec 64 := (if i = w then 0x1f else 0) ^^^ (if i = 16 then 0x8000000000000000 else 0)

/-- `d` = `padWord w i`. -/
def padTo (d : Reg) (w i : Nat) : List Instr :=
  if i = 16 then .movz .x d 0x8000 3 :: (if i = w then [.addImm .x d d 0x1f] else [])
  else [.movz .x d (if i = w then 0x1f else 0) 0]

/-- Lanes `2p` and `2p + 1` of the pair from the messages at `x0` and `x9`. -/
def pairMsg (p : Nat) : List Instr :=
  [.ldrq .v25 .x0 (16 * p), .ldrq .v26 .x9 (16 * p), .vop (.perm .trn1 .d2 (vreg (2 * p)) .v25 .v26),
    .vop (.perm .trn2 .d2 (vreg (2 * p + 1)) .v25 .v26)]

/-- Lane `i` of the pair, after messages of `w` words. -/
def pairPad (w i : Nat) : List Instr := padTo .x11 w i ++ ([.vop (.dup .d2 (vreg i) .x11)] : List Instr)

/-- Lane `i` of the third state, after a message of `w` words at `x16`. -/
def lane (w i : Nat) : List Instr :=
  if i < w then loadLane .x16 i (8 * i)
  else padTo (lreg i) w i ++ if pend i = 0 then [] else [.ror .x (lreg i) (lreg i) (pend i)]

/-- The lanes that depend on the length, and those after them. -/
def varying (n : Nat) : List Nat := (List.range 25).filter fun i => short n ≤ i && (i ≤ long n || i == 16)
def fixed (n : Nat) : List Nat := (List.range 25).filter fun i => long n < i && i != 16

def pairVarying (n w : Nat) : List Instr :=
  ((List.range ((w - short n) / 2)).flatMap fun p => pairMsg (short n / 2 + p)) ++
    ((varying n).filter (w ≤ ·)).flatMap (pairPad w)

/-- Save the callee-saved registers, fill the slots and load the first lanes' words. -/
def enter (n : Nat) : List Instr :=
  ([.addImm .x .x16 .x4 400] : List Instr) ++ Sha3.AArch64.Hybrid.Half.saveG ++ Sha3.AArch64.Sha3.Vector.save .x4 480 ++
    ([.add .x .x9 .x0 .x1, .add .x .x10 .x9 .x1, .movz .x .x11 0 0, .str .x .x0 .x4 336, .str .x .x1 .x4 344,
      .str .x .x10 .x4 352, .str .x .x11 .x4 360, .str .x .x13 .x4 368] : List Instr) ++
    (List.range (short n / 2)).flatMap pairMsg ++ (fixed n).flatMap (pairPad (long n))

/-- Which half of the rounds, for the permutation, and the address of the third state's message. -/
def half : List Instr := [.ldr .x .x16 .x17 360, .str .x .x16 .x17 32, .ldr .x .x16 .x17 352]

/-- The third state's words of any length, and, in the register of one that depends on it, the length. -/
def third (n : Nat) : List Instr :=
  (List.range (short n)).flatMap (lane (short n)) ++ (fixed n).flatMap (lane (long n)) ++
    ([.ldr .x (lreg 16) .x17 368] : List Instr)

/-- The address again. -/
def back : List Instr := [.ldr .x .x16 .x17 352]

/-- The third state's hash, the next lane's address, and the pair's second half. `x16` = 0 after the first. -/
def out (n : Nat) : List Instr :=
  (List.range (n / 8)).flatMap (fun i => storeLane .x16 i (n + 32 + 8 * i)) ++
    ([.ldr .x .x5 .x17 344, .add .x .x16 .x16 .x5, .str .x .x16 .x17 352, .ldr .x .x16 .x17 360, .addImm .x .x5 .x16 1,
      .str .x .x5 .x17 360] : List Instr)

def step (n : Nat) : Prog isa :=
  .seq (.block half) (.seq (.block (third n))
    (.seq (.ite (.zero .x (lreg 16)) (.block ((varying n).flatMap (lane (short n)))) (.block ((varying n).flatMap (lane (long n)))))
      (.seq Sha3.AArch64.Hybrid.Half.call (.seq (.block back) (.block (out n))))))

/-- The first two lanes' addresses. -/
def lanes : List Instr := [.ldr .x .x0 .x17 336, .ldr .x .x9 .x17 344, .add .x .x9 .x0 .x9]

/-- Words `2p` and `2p + 1` of their hashes. -/
def pairOut (n p : Nat) : List Instr :=
  [.vop (.perm .trn1 .d2 .v25 (vreg (2 * p)) (vreg (2 * p + 1))), .vop (.perm .trn2 .d2 .v26 (vreg (2 * p)) (vreg (2 * p + 1))),
    .strq .v25 .x0 (n + 32 + 16 * p), .strq .v26 .x9 (n + 32 + 16 * p)]

/-- Their hashes, and the callee-saved registers. -/
def leave (n : Nat) : List Instr :=
  (List.range (n / 16)).flatMap (pairOut n) ++ ([.addImm .x .x16 .x17 400] : List Instr) ++
    Sha3.AArch64.Hybrid.Half.restoreG ++ Sha3.AArch64.Sha3.Vector.restore .x17 480

def code (n : Nat) : Prog isa :=
  .seq (.block (enter n))
    (.seq (.ite (.zero .x .x13) (.block (pairVarying n (short n))) (.block (pairVarying n (long n))))
      (.seq (.block [.addImm .x .x17 .x4 0])
        (.seq (.loop (step n) (.zero .x .x16)) (.seq (.block lanes) (.block (leave n))))))

end VG.Impl.SlhDsa.AArch64.Thash4Block
