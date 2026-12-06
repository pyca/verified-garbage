module

public import VerifiedGarbage.Impl.MlKem.PPC64LE.Sample
public import VerifiedGarbage.Impl.Sha3.PPC64LE.X2

/-!
# ML-KEM on PPC64LE: two `SampleNTT`s side by side

`vg_mlkem_sample_ntt_x2(rho = r3, a0 = r4, a1 = r5, scratch = r6, idx0 = r7,
idx1 = r8) -> (r3, r4)`: `SampleNTT` of the seeds `ρ ‖ idx0` and `ρ ‖ idx1`
(each index two bytes, little-endian) into `a0` and `a1`, returning in `r3`
and `r4` whether each finished, as `vg_mlkem_sample_ntt` does for one.

The two SHAKE128 states run side by side in `vg_keccak_f1600_x2`: both are
the padded seed (ρ in lanes 0–3, the index and the suffix `0x1f` in lane 4,
the padding's last bit in lane 20), interleaved at `scratch + 4096`, and
after each of three permutations the first 21 lanes of each, a block of 168
bytes, are copied to its stream's output, at `scratch + 840` and
`scratch + 2048 + 840`. Then `vg_mlkem_sample_ntt_from` runs the loop of
Algorithm 7 on each stream's 504 bytes, with `scratch` and
`scratch + 2048` as its working space, and samples again from the start in
the rare case that they do not give 256 coefficients.

`scratch` holds, at these offsets: `0` and `2048`: the working space of the
two streams' `vg_mlkem_sample_ntt_from` (2048 bytes each); `4096`: the two
states (400 bytes); `4496`: the working space of `vg_keccak_f1600_x2` (128
bytes); `4624` and `4664`: the two seeds, the first 34 of 40 bytes, which
`vg_mlkem_sample_ntt_from` reads; `4704`: our caller's `r27`–`r31` and our
return address. `r27` and `r28` keep `a0` and `a1`, `r29` each block's
place in the first stream's output (later the first result), `r30` the
blocks left and `r31` `scratch`.

The function is written for any number `nb` of blocks of each stream (at
most 7, which `scratch + 840` holds before `scratch + 2048`) and any sampler
`cf` from them that takes its arguments as `vg_mlkem_sample_ntt_from` does
(`samplePairOf`), so that ML-DSA's `RejNTTPoly` uses it too, with 5 blocks.

As for `vg_mlkem_sample_ntt`, the branches depend only on the XOF output,
a function of the seeds, which the contract lets the function leak, and
every address only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlKem.PPC64LE.Pair

open VG.PPC64LE
open VG.Impl.Sha3.PPC64LE.Stream (mov)

/-! ## The layout of `scratch` -/

abbrev oScr1 : Nat := 2048
abbrev oSt : Nat := 4096
abbrev oX2 : Nat := 4496
abbrev oSeed0 : Nat := 4624
abbrev oSeed1 : Nat := 4664
abbrev oSave : Nat := 4704
/-- The bytes of `scratch` the function uses. -/
abbrev size : Nat := 4752

/-- The nonvolatile registers we use, and where they are saved. -/
def saved : List (Reg × Nat) :=
  [(.r27, oSave), (.r28, oSave + 8), (.r29, oSave + 16), (.r30, oSave + 24), (.r31, oSave + 32)]

/-- The register holding word `i` of `ρ`. -/
def w (i : Nat) : Reg := [Reg.r9, .r10, .r11, .r12].getD i .r9

/-- The register holding lane `l` of state `k`'s first value: a word of
`ρ`, the index with the suffix (`r7`, `r8`), the padding's last bit (`r6`)
or zero (`r5`). -/
def laneReg (k l : Nat) : Reg :=
  if l < 4 then w l else if l = 4 then (if k = 0 then .r7 else .r8) else if l = 20 then .r6 else .r5

/-- Our caller's registers and our return address saved, the pointers moved. -/
def save : List Instr :=
  .mflr .r0 :: saved.map (fun (r, d) => .store .d r .r6 d) ++
    ([.store .d .r0 .r6 (oSave + 40), mov .r27 .r4, mov .r28 .r5, mov .r31 .r6] : List Instr)

/-- The lanes' values into their registers: `ρ`'s words, each index with
the suffix `0x1f` above it, the padding's last bit and zero. -/
def setup : List Instr :=
  (List.range 4).map (fun i => .load .d (w i) .r3 (8 * i)) ++
  ([.oris .r7 .r7 0x1f, .oris .r8 .r8 0x1f, .li .r5 0, .li .r6 1, .lsl .r6 .r6 63] : List Instr)

/-- The two seeds `ρ ‖ idx`, the first 34 bytes of their first five lanes,
into `scratch`. -/
def seeds : List Instr :=
  (List.range 5).flatMap fun l =>
    [.store .d (laneReg 0 l) .r31 (oSeed0 + 8 * l), .store .d (laneReg 1 l) .r31 (oSeed1 + 8 * l)]

/-- The two states, lane by lane. -/
def states : List Instr :=
  (List.range 25).flatMap fun l =>
    [.store .d (laneReg 0 l) .r31 (oSt + 16 * l), .store .d (laneReg 1 l) .r31 (oSt + 16 * l + 8)]

/-! ## The XOF output -/

/-- Lane `l` of each state to its stream's output, at `r29` and `r29 + 2048`. -/
def copyLane (l : Nat) : List Instr :=
  [.load .d .r9 .r31 (oSt + 16 * l), .load .d .r10 .r31 (oSt + 16 * l + 8), .store .d .r9 .r29 (8 * l),
    .store .d .r10 .r29 (oScr1 + 8 * l)]

/-- A permutation of both states, and a block of each stream's output. -/
def xofBody : Prog isa :=
  .seq (.block [.addi .r3 .r31 oSt, .addi .r4 .r31 oX2])
  (.seq (.call Impl.Sha3.PPC64LE.X2.name Impl.Sha3.PPC64LE.X2.code)
    (.block ((List.range 21).flatMap copyLane ++ ([.addi .r29 .r29 168, .subi .r30 .r30 1] : List Instr))))

/-- `nb` blocks of each stream. -/
def xofN (nb : Nat) : Prog isa := .seq (.block [.addi .r29 .r31 840, .li .r30 nb]) (.loop xofBody (.nonzero .d .r30))

/-- Three blocks of each stream. -/
def xof : Prog isa := xofN 3

/-! ## The function -/

def callFrom : Prog isa := .call "vg_mlkem_sample_ntt_from" sampleFrom

/-- The call `cf` of a sampler on each stream, the first's result waiting in `r29`. -/
def streamsOf (cf : Prog isa) : Prog isa :=
  .seq (.block [.addi .r3 .r31 oSeed0, mov .r4 .r27, mov .r5 .r31])
  (.seq cf
  (.seq (.block [mov .r29 .r3, .addi .r3 .r31 oSeed1, mov .r4 .r28, .addi .r5 .r31 oScr1]) cf))

/-- `SampleNTT` of each stream. -/
def streams : Prog isa := streamsOf callFrom

/-- The results, and our caller's registers and our return address restored
(`r31`, the base, last). -/
def finish : List Instr :=
  [mov .r4 .r3, mov .r3 .r29, .load .d .r0 .r31 (oSave + 40), .mtlr .r0, .load .d .r27 .r31 oSave,
    .load .d .r28 .r31 (oSave + 8), .load .d .r29 .r31 (oSave + 16), .load .d .r30 .r31 (oSave + 24),
    .load .d .r31 .r31 (oSave + 32)]

/-- The function, with `nb` blocks of each stream and the sampler `cf`. -/
def samplePairOf (nb : Nat) (cf : Prog isa) : Prog isa :=
  .seq (.block (save ++ (setup ++ (seeds ++ states)))) (.seq (xofN nb) (.seq (streamsOf cf) (.block finish)))

def samplePair : Prog isa := samplePairOf 3 callFrom

def name : String := "vg_mlkem_sample_ntt_x2"

end VG.Impl.MlKem.PPC64LE.Pair
