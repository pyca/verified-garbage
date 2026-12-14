module

public import VerifiedGarbage.Impl.Words.RISCV64.Bytes
public import VerifiedGarbage.Impl.Words.RISCV64.Loops
public import VerifiedGarbage.Impl.StackScratch.RISCV64

/-!
# ECDSA verification of the hash function's output on RISC-V

`vg_ecdsa_<curve>_verify(public, digest, digest_len, sig, scratch) -> a0`
(`Instance.verifyHashContract`, `Spec/Ecdsa/Verify/Generic.lean`): in a
frame of `bufBytes` bytes on the stack (`withStackScratch`, its address in
`a5`), the `len` bytes of the hash that the verification of a curve takes
(`Proof.Ecdsa.Verify.fixedDigest`), then that verification, `core`, run
with them in place of the hash (`hashed`):

1. if `digest_len ≥ len`, the hash's leftmost `len` bytes copied to the
   buffer (`long`: a byte at a time, by a loop);
2. otherwise 72 zero bytes stored (as nine doublewords: the buffer, at the
   stack pointer, is aligned), and the hash copied to the `len -
   digest_len` bytes after the buffer's start (`copyLoop`, if `digest_len`
   is not zero); for a curve whose `n` has 7 bits fewer than `8 len` (`wide`,
   P-521), the `len + 1` bytes then shifted right by one bit, byte `i`
   becoming the low bit of byte `i` and the seven high bits of byte `i + 1`
   (`shiftLoop`), so that the `len` bytes are the hash's integer shifted left
   by 7 bits;
3. `core`'s arguments: `public` stays in `a0`, the buffer goes to `a1`, `sig`
   to `a2` and `scratch` to `a3`.

The hash, its length and the pointers are public, so the branches and the
loops may depend on them. With `bytes` (P-256's), the copy and the zeros are
unrolled byte stores instead.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.RISCV64.VerifyHash

open VG.RISCV64 VG.Impl.Words.RISCV64

/-- The buffer's bytes: at least `len + 1` (67 for P-521) and 72 (the zeros),
a multiple of 16. -/
def bufBytes : Nat := 80

/-- Byte `i` of the `len` bytes becomes the low bit of byte `i` and the seven
high bits of byte `i + 1`, through `t1` and `t2`. -/
def shiftBytes (len : Nat) : List Instr :=
  (List.range len).flatMap fun i =>
    [.load .b .t1 .a5 i, .load .b .t2 .a5 (i + 1), .shift .sll .d .t1 .t1 7,
      .shift .srl .d .t2 .t2 1, .add .t1 .t1 .t2, .store .b .t1 .a5 i]

/-- `shiftBytes` as a loop: byte `i` from `a1 = a5 + i`, counting `a2` down
from `len`. -/
def shiftLoop (len : Nat) : Prog isa :=
  .seq (.block [.addi .a1 .a5 0, .li .a2 len]) <|
  .loop (.block [.load .b .t1 .a1 0, .load .b .t2 .a1 1, .shift .sll .d .t1 .t1 7,
      .shift .srl .d .t2 .t2 1, .add .t1 .t1 .t2, .store .b .t1 .a1 0, .addi .a1 .a1 1, .addi .a2 .a2 (-1)])
    (.nonzero .a2)

/-- The shift, if `wide`: unrolled (`bytes`) or by `shiftLoop`. -/
def shiftTail (len : Nat) (wide bytes : Bool) : Prog isa :=
  if bytes then .block (if wide then shiftBytes len else []) else if wide then shiftLoop len else .block []

/-- The 72 zero bytes as nine doublewords, by a loop through `t1` (zero),
`t2` (their address) and `t0` (the count). -/
def zeroWords : Prog isa :=
  .seq (.block [.li .t1 0, .addi .t2 .a5 0, .li .t0 9]) (fillLoop .t1 .t2 .t0)

/-- The zeros (`bytes`: 72 byte stores; else `zeroWords`), then `t2` at the
buffer's byte `len - digest_len`. -/
def zfill (len : Nat) (bytes : Bool) : Prog isa :=
  if bytes then .block (storeBytes .t1 .a5 0 (List.replicate 72 0) ++ [.addi .t2 .a5 len, .sub .t2 .t2 .a2])
  else .seq zeroWords (.block [.addi .t2 .a5 len, .sub .t2 .t2 .a2])

/-- A hash shorter than `len` bytes: zeros (`zfill`), the hash after
`len - digest_len` of them, and, if `wide`, the shift (`shiftTail`). -/
def short (len : Nat) (wide : Bool) (bytes : Bool := false) : Prog isa :=
  .seq (zfill len bytes) <|
  .seq (.ite (.zero .a2) (.block []) (copyLoop .t1 .a1 .t2 .a2)) <|
  shiftTail len wide bytes

/-- A hash of at least `len` bytes: its leftmost `len` (`bytes`: unrolled;
else by `copyLoop`, counting `t0` down from `len`). -/
def long (len : Nat) (bytes : Bool := false) : Prog isa :=
  if bytes then .block (copyBytes .t1 .a1 .a5 0 0 len) else .seq (.block [.addi .t2 .a5 0]) (copyLoop .t1 .a1 .t2 .t0)

/-- The `len` bytes of the hash at `a1` (`a2` bytes) in the buffer at `a5`. -/
def convert (len : Nat) (wide : Bool) (bytes : Bool := false) : Prog isa :=
  .seq (.block [.li .t0 len]) <|
  .ite (.ltu .a2 .t0) (short len wide bytes) (long len bytes)

/-- The arguments of `core`: the buffer in `a1`, `sig` in `a2`, `scratch` in `a3`. -/
def args : List Instr := [.addi .a1 .a5 0, .addi .a2 .a3 0, .addi .a3 .a4 0]

/-- The conversion, then `core` with the buffer for the hash. -/
def hashed (len : Nat) (wide : Bool) (core : Prog isa) (bytes : Bool := false) : Prog isa :=
  .seq (convert len wide bytes) (.seq (.block args) core)

/-- `vg_ecdsa_<curve>_verify`, with the buffer in a frame on the stack. -/
def verifyHash (len : Nat) (wide : Bool) (core : Prog isa) (bytes : Bool := false) : Prog isa :=
  Impl.StackScratch.RISCV64.withStackScratch bufBytes .a5 (hashed len wide core bytes)

end VG.Impl.Ecdsa.RISCV64.VerifyHash
