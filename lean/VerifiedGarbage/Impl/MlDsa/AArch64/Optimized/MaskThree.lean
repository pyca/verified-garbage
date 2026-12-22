module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentMask
public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Impl.Sha3.AArch64.Hybrid.X3Call
public import VerifiedGarbage.Impl.Sha3.AArch64.Neon.X2

/-!
# ML-DSA on AArch64: up to five blocks of three SHAKE256 states at a time

`maskThree (seeds = x0, msg = x1, out = x2, scratch = x3, n = x4)`, of `n` blocks,
1 to 5: the first two states absorb a seed of `ExpandMask` or `ExpandS` each (66
bytes), and `n` blocks of each are squeezed to `out` and `out + 680`. The third
absorbs `n` blocks of `msg`, and its rate words after each permutation go to
`out + 1360`: what a third seed squeezes, if `msg` is the padded seed and then
zeros. Of a longer message, the state to go on from is left at `scratch + 400`.

`scratch` has the first two states, interleaved, the third (at 400), the
permutation's working space (at 600) and the caller's registers (at 736).
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Optimized.MaskThree
open VG VG.AArch64
open VG.Impl.MlKem.AArch64 (mov)
open VG.Impl.Sha3.AArch64 (link)

def saved : List Reg := [.x19,.x20,.x21,.x22,.x23]

def pro : List Instr :=
  (List.range 5).map (fun i => .str .x (saved[i]!) .x3 (736+8*i)) ++
  ([mov .x19 .x3, mov .x20 .x0, mov .x21 .x1, mov .x22 .x2, mov .x23 .x4] : List Instr)

/-- All three states. -/
def zero : List Instr := ([.movz .x .x6 0 0] : List Instr) ++
  (List.range 75).map (fun i => .str .x .x6 .x19 (8*i))

def start : List Instr := pro ++ zero ++ ResidentMask.absorb 0

/-- The next block of the message to the third state, at `x5`. -/
def absorbThird : List Instr :=
  ([.addImm .x .x5 .x19 400] : List Instr) ++
  (List.range 8).flatMap (fun j => [.ldp .x6 .x7 .x21 (16*j), .ldp .x8 .x9 .x5 (16*j),
    .logic .eor .x .x6 .x6 .x8, .logic .eor .x .x7 .x7 .x9, .stp .x6 .x7 .x5 (16*j)]) ++
  ([.ldr .x .x6 .x21 128, .ldr .x .x8 .x5 128, .logic .eor .x .x6 .x6 .x8, .str .x .x6 .x5 128] : List Instr)

/-- The rate words of the first two states. -/
def squeezePair : List Instr :=
  (List.range 8).flatMap (fun i => [.ldp .x6 .x7 .x19 (32*i), .ldp .x8 .x9 .x19 (32*i+16),
    .stp .x6 .x8 .x22 (16*i), .stp .x7 .x9 .x3 (16*i)]) ++
  ([.ldp .x6 .x7 .x19 256, .str .x .x6 .x22 128, .str .x .x7 .x3 128] : List Instr)

/-- The third state's, at `x5`, to `x4`. -/
def copyThird : List Instr :=
  (List.range 8).flatMap (fun i => [.ldp .x6 .x7 .x5 (16*i), .stp .x6 .x7 .x4 (16*i)]) ++
  ([.ldr .x .x6 .x5 128, .str .x .x6 .x4 128] : List Instr)

/-- A block of each state, to `x22` and the same place in the other two outputs. -/
def serialize : List Instr :=
  ([.addImm .x .x3 .x22 680, .addImm .x .x4 .x22 1360, .addImm .x .x5 .x19 400] : List Instr) ++
  squeezePair ++ copyThird ++
  ([.addImm .x .x21 .x21 136, .addImm .x .x22 .x22 136, .subImm .x .x23 .x23 1] : List Instr)

def step (sha3 : Sha3.AArch64.PairKernel) : Prog isa :=
  .seq (.block absorbThird) (.seq (Impl.Sha3.AArch64.Hybrid.X3.call sha3 .x19 400 600) (.block serialize))

def epi : List Instr :=
  (List.range 4).map (fun i => .ldr .x (saved[i+1]!) .x19 (744+8*i)) ++ ([.ldr .x .x19 .x19 736] : List Instr)

/-- The function's name. -/
def name (sha3 : Bool) : String := if sha3 then "vg_mldsa_mask3_sha3" else "vg_mldsa_mask3"

/-- The function's code, but for its frame record. -/
def main (sha3 : Sha3.AArch64.PairKernel) : Prog isa := .seq (.block start) (.seq (.loop (step sha3) (.nonzero .x .x23)) (.block epi))

def code (sha3 : Bool) (fr : Impl.Frame.AArch64.Frames) : Prog isa := link fr (main (.of sha3 fr))

/-! ## The message of the third state, from a seed -/

/-- 680 zero bytes at `x26 + o`. -/
def zeroMessage (o : Nat) : List Instr :=
  .vop (.movi0 .v0) :: (List.range 42).map (fun i => .strq .v0 .x26 (o+16*i)) ++
    ([.movz .x .x9 0 0, .str .x .x9 .x26 (o+672)] : List Instr)

/-- The padding of the 66-byte seed at `x26 + o`. -/
def padSeed (o : Nat) : List Instr :=
  [.movz .x .x9 0x1f 0,.strb .x9 .x26 (o+66),.movz .x .x9 0x80 0,.strb .x9 .x26 (o+135)]

end VG.Impl.MlDsa.AArch64.Optimized.MaskThree
