module

public import VerifiedGarbage.Impl.Sha3.PPC64LE.Stream

/-!
# ML-KEM on PPC64LE: `SampleNTT`

As on 32-bit ARM (`Impl/MlKem/Arm/Sample.lean`), with the sponge's
arguments all in registers.

`vg_mlkem_sample_ntt(seed = r3, a = r4, scratch = r5) -> r3`: the 2048
bytes of `scratch` hold the Keccak state (`[0, 200)`), the working space of
the sponge functions (`[200, 840)`), up to 840 bytes of XOF output
(`[840, 1680)`), and our caller's `r29`–`r31` and our return address
(`[1680, 1712)`). `r29`, `r30` and `r31` keep `seed`, `a` and `scratch`
across the calls (the callees preserve them).

A try with `N` chunks (`sampleTry N`): the state zeroed (the empty
message), the 34 bytes of the seed absorbed with rate 168, the SHAKE
padding (`0x1f`) absorbed, and `3 N` bytes squeezed: `N` chunks of three
bytes, which the loop of Algorithm 7 then goes through, with `r3` the next
chunk, `r4` the next coefficient of `a`, `r5` the number `j` of
coefficients accepted and `r6` the chunks left. While `j ≤ 252` and at
least three chunks are left, the fast loop (`fastBody`) takes two chunks
from a doubleword without a branch: it stores each of their four
candidates at the next coefficient, and advances past it only if it is
less than `q` (the sign bit of `d - q`). It counts by `r4` alone, and `j`
follows from it after the loop. The rest of the chunks go through
`rejBody`, where a candidate `d` is accepted if `d < q` and `j < 256`:
the AND of the sign bits of `d - q` and `j - 256` is not zero.

Three blocks (504 bytes, 168 chunks) almost always give 256 coefficients,
so the function tries `N = 168` first, and only if that leaves `j < 256`
tries again from the start with `N = 280` (840 bytes), as on RISC-V
(`Impl/MlKem/RISCV64/Sample.lean`). It returns `j >> 8`: 1 if `j = 256`.

The function has no stack frame of its own; the sponge functions' frames
use the 48 bytes below the stack pointer.

The loop's branches, and whether the second try runs, depend on the XOF
output, a function of the seed, which the contract lets the function leak; every address depends only on the
pointers and on `j`, likewise.
-/

@[expose] public section

namespace VG.Impl.MlKem.PPC64LE

open VG.PPC64LE
open VG.Impl.Sha3.PPC64LE.Stream (mov)

/-- The Keccak state at `[b]` zeroed, through `r0`. -/
def zeroState (b : Reg) : List Instr :=
  [.li .r0 0] ++ (List.range 25).flatMap fun k => [.store .d .r0 b (8 * k)]

/-- Our caller's registers and our return address saved, the arguments
moved to `r29`–`r31`. -/
def sampleSave : List Instr :=
  [.mflr .r0, .store .d .r29 .r5 1680, .store .d .r30 .r5 1688, .store .d .r31 .r5 1696,
    .store .d .r0 .r5 1704, mov .r29 .r3, mov .r30 .r4, mov .r31 .r5]

/-- `absorb(state, 168, 0, seed, 34, scratch + 200)`. -/
def absorbSeedArgs : List Instr :=
  [mov .r3 .r31, .li .r4 168, .li .r5 0, mov .r6 .r29, .li .r7 34, .addi .r8 .r31 200]

/-- `pad(state, 168, pos, 0x1f, scratch + 200)`, with `pos` from `absorb`. -/
def padArgs : List Instr :=
  [mov .r5 .r3, mov .r3 .r31, .li .r4 168, .li .r6 0x1f, .addi .r7 .r31 200]

/-- `squeeze(state, 168, 0, scratch + 840, len, scratch + 200)`. -/
def squeezeArgs (len : Nat) : List Instr :=
  [mov .r3 .r31, .li .r4 168, .li .r5 0, .addi .r6 .r31 840, .li .r7 len, .addi .r8 .r31 200]

/-- `r12 = 0` unless the candidate `d` is accepted: `d < q` and `j = r5 < 256`. -/
def acceptTest (d : Reg) : List Instr :=
  [.subi .r12 d 3329, .lsr .d .r12 .r12 63, .subi .r7 .r5 256, .lsr .d .r7 .r7 63,
    .logic .and .r12 .r12 .r7]

/-- The candidate `d` stored as the next coefficient, if accepted. -/
def accept (d : Reg) : Prog isa :=
  .ite (.zero .d .r12) (.block []) (.block [.store .w d .r4 0, .addi .r4 .r4 4, .addi .r5 .r5 1])

/-- The two candidates of the chunk at `r3`: `d₁` in `r10`, `d₂` in `r11`. -/
def candidates : List Instr :=
  [.lbz .r7 .r3 0, .lbz .r8 .r3 1, .lbz .r9 .r3 2, .lsl .r10 .r8 60, .lsr .d .r10 .r10 52,
    .add .r10 .r7 .r10, .lsr .d .r11 .r8 4, .lsl .r12 .r9 4, .add .r11 .r11 .r12]

/-- An iteration of Algorithm 7, lines 5–15. -/
def rejBody : Prog isa :=
  .seq (.block (candidates ++ acceptTest .r10))
  (.seq (accept .r10)
  (.seq (.block (acceptTest .r11))
  (.seq (accept .r11)
    (.block [.addi .r3 .r3 3, .subi .r6 .r6 1]))))

/-- The four candidates of the two chunks at `r3`, from the doubleword there
(whose last two bytes are the next chunk's), each the twelve bits `r8 =
4095` masks: the first chunk's in `r10` and `r11`. -/
def candsLo : List Instr :=
  [.load .d .r7 .r3 0, .logic .and .r10 .r7 .r8, .lsr .d .r11 .r7 12, .logic .and .r11 .r11 .r8]

/-- The second chunk's candidates, from the doubleword in `r7`, in `r10`
and `r11`. -/
def candsHi : List Instr :=
  [.lsr .d .r10 .r7 24, .logic .and .r10 .r10 .r8, .lsr .d .r11 .r7 36, .logic .and .r11 .r11 .r8]

/-- The candidate `d` stored as the next coefficient whether or not it is
accepted, and `r4` advanced past it only if `d < q` (the sign bit of
`d - q`). -/
def acceptB (d : Reg) : List Instr :=
  [.subi .r12 d 3329, .lsr .d .r12 .r12 63, .store .w d .r4 0, .lsl .r12 .r12 2, .add .r4 .r4 .r12]

/-- The next two chunks, and `r12` nonzero if the fast loop goes on: `r4`
below `r0 = a + 1012`, so that `j ≤ 252` leaves room for four coefficients,
and at least three chunks left, so that the next doubleword is within the
XOF output. -/
def fastStep : List Instr :=
  [.addi .r3 .r3 6, .subi .r6 .r6 2, .sub .r12 .r4 .r0, .subi .r7 .r6 3, .logic .andc .r12 .r12 .r7,
    .lsr .d .r12 .r12 63]

/-- An iteration of the fast loop: Algorithm 7, lines 5–15, for two chunks
without a branch, while there is room for their four candidates. It
counts the coefficients by `r4` alone. -/
def fastBody : Prog isa :=
  .seq (.block candsLo) (.seq (.block (acceptB .r10)) (.seq (.block (acceptB .r11))
  (.seq (.block candsHi) (.seq (.block (acceptB .r10)) (.seq (.block (acceptB .r11)) (.block fastStep))))))

/-- After the fast loop: `j = r5`, from `r4`. -/
def fastEnd : List Instr := [.sub .r5 .r4 .r30, .lsr .d .r5 .r5 2]

/-- The return value, and our caller's registers and the return address
restored (`r31`, the base, last). -/
def sampleEnd : List Instr :=
  [.lsr .d .r3 .r5 8, .load .d .r0 .r31 1704, .mtlr .r0, .load .d .r29 .r31 1680,
    .load .d .r30 .r31 1688, .load .d .r31 .r31 1696]

/-- The loops' registers, for `N` chunks, and the fast loop's limit and
mask. -/
def loopInit (N : Nat) : List Instr :=
  [.addi .r3 .r31 840, mov .r4 .r30, .li .r6 N, .addi .r0 .r30 1012, .li .r8 4095]

/-- The `N` iterations on the `3 N` bytes at `scratch + 840`. -/
def sampleLoops (N : Nat) : Prog isa :=
  .seq (.block (loopInit N))
  (.seq (.loop fastBody (.nonzero .d .r12)) (.seq (.block fastEnd) (.loop rejBody (.nonzero .d .r6))))

/-- A try: SHAKE128 of the seed from the zero state, `3 N` bytes of it, and
`N` iterations on them. -/
def sampleTry (N : Nat) : Prog isa :=
  .seq (.block (zeroState .r31))
  (.seq (.seq (.block absorbSeedArgs) (.call "vg_keccak_absorb_scratch" Impl.Sha3.PPC64LE.Stream.absorb))
  (.seq (.seq (.block padArgs) (.call "vg_keccak_pad_scratch" Impl.Sha3.PPC64LE.Stream.pad))
  (.seq (.seq (.block (squeezeArgs (3 * N))) (.call "vg_keccak_squeeze_scratch" Impl.Sha3.PPC64LE.Stream.squeeze))
    (sampleLoops N))))

/-- After the first try: the second if the first left `j < 256`, and the
return value. -/
def sampleRest : Prog isa :=
  .seq (.block [.lsr .d .r0 .r5 8])
  (.seq (.ite (.zero .d .r0) (sampleTry 280) (.block [])) (.block sampleEnd))

def sampleNTT : Prog isa :=
  .seq (.block sampleSave) (.seq (sampleTry 168) sampleRest)

/-- `vg_mlkem_sample_ntt_from(seed = r3, a = r4, scratch = r5) -> r3`:
`vg_mlkem_sample_ntt` with the first try's 504 bytes of XOF output already
at `scratch + 840`, which a caller that runs two streams side by side
(`Impl/MlKem/PPC64LE/Pair.lean`) computes. -/
def sampleFrom : Prog isa :=
  .seq (.block sampleSave) (.seq (sampleLoops 168) sampleRest)

end VG.Impl.MlKem.PPC64LE
