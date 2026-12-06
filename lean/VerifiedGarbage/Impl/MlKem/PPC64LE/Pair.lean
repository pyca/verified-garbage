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

`scratch` holds, at these offsets (for SHAKE128): `0` and `2048`: the working space of the
two streams' `vg_mlkem_sample_ntt_from` (2048 bytes each); `4096`: the two
states (400 bytes); `4496`: the working space of `vg_keccak_f1600_x2` (128
bytes); `4624` and `4664`: the two seeds, the first 34 of 40 bytes, which
`vg_mlkem_sample_ntt_from` reads; `4704`: our caller's `r27`–`r31` and our
return address. `r27` and `r28` keep `a0` and `a1`, `r29` each block's
place in the first stream's output (later the first result), `r30` the
blocks left and `r31` `scratch`.

The function is written for any number `nb` of blocks of each stream (as
many as `scratch + 840` holds before `scratch + 2048`), any sampler `cf`
from them that takes its arguments as `vg_mlkem_sample_ntt_from` does, and
either XOF (`wd`: SHAKE128, or SHAKE256 with a seed of 66 bytes, whose
seeds, saved registers and size move with the seed's length)
(`samplePairOf`), so that ML-DSA's `RejNTTPoly` uses it too, with 5 blocks.

As for `vg_mlkem_sample_ntt`, the branches depend only on the XOF output,
a function of the seeds, which the contract lets the function leak, and
every address only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlKem.PPC64LE.Pair

open VG.PPC64LE
open VG.Impl.Sha3.PPC64LE.Stream (mov)

/-! ## The shape of the streams

`wd` chooses SHAKE256 (`true`: a seed of 66 bytes, 64 then the index, and a
rate of 136 bytes) or SHAKE128 (`false`: 34 bytes, 32 then the index, and a
rate of 168 bytes). -/

/-- The doublewords of the seed before the index. -/
def sw (wd : Bool) : Nat := if wd then 8 else 4
/-- The lanes of the rate. -/
def rl (wd : Bool) : Nat := if wd then 17 else 21
/-- The rate, in bytes. -/
abbrev rate (wd : Bool) : Nat := 8 * rl wd
/-- The length of the seed. -/
abbrev seedLen (wd : Bool) : Nat := 8 * sw wd + 2

/-! ## The layout of `scratch` -/

abbrev oScr1 : Nat := 2048
abbrev oSt : Nat := 4096
abbrev oX2 : Nat := 4496
abbrev oSeed0 : Nat := 4624
abbrev oSeed1 (wd : Bool) : Nat := 4632 + 8 * sw wd
abbrev oSave (wd : Bool) : Nat := 4640 + 16 * sw wd
/-- The bytes of `scratch` the function uses. -/
abbrev size (wd : Bool) : Nat := 4688 + 16 * sw wd

/-- The nonvolatile registers we use, and where they are saved. -/
def saved (wd : Bool) : List (Reg × Nat) :=
  [(.r27, oSave wd), (.r28, oSave wd + 8), (.r29, oSave wd + 16), (.r30, oSave wd + 24), (.r31, oSave wd + 32)]

/-- The register holding doubleword `i` of the seed: `r29` and `r30` are
free until the XOF's loop, `r0` and `r4` once the pointers are moved. -/
def w (i : Nat) : Reg := [Reg.r9, .r10, .r11, .r12, .r0, .r4, .r29, .r30].getD i .r9

/-- The register holding lane `l` of state `k`'s first value: a doubleword
of the seed, the index with the suffix (`r7`, `r8`), the padding's last bit
(`r6`) or zero (`r5`). -/
def laneReg (wd : Bool) (k l : Nat) : Reg :=
  if l < sw wd then w l else if l = sw wd then (if k = 0 then .r7 else .r8)
  else if l = rl wd - 1 then .r6 else .r5

/-- Our caller's registers and our return address saved, the pointers moved. -/
def save (wd : Bool) : List Instr :=
  .mflr .r0 :: (saved wd).map (fun (r, d) => .store .d r .r6 d) ++
    ([.store .d .r0 .r6 (oSave wd + 40), mov .r27 .r4, mov .r28 .r5, mov .r31 .r6] : List Instr)

/-- The lanes' values into their registers: the seed's doublewords, each
index with the suffix `0x1f` above it, the padding's last bit and zero. -/
def setup (wd : Bool) : List Instr :=
  (List.range (sw wd)).map (fun i => .load .d (w i) .r3 (8 * i)) ++
  ([.oris .r7 .r7 0x1f, .oris .r8 .r8 0x1f, .li .r5 0, .li .r6 1, .lsl .r6 .r6 63] : List Instr)

/-- The two seeds, the seed's doublewords and the index, into `scratch`. -/
def seeds (wd : Bool) : List Instr :=
  (List.range (sw wd + 1)).flatMap fun l =>
    [.store .d (laneReg wd 0 l) .r31 (oSeed0 + 8 * l), .store .d (laneReg wd 1 l) .r31 (oSeed1 wd + 8 * l)]

/-- The two states, lane by lane. -/
def states (wd : Bool) : List Instr :=
  (List.range 25).flatMap fun l =>
    [.store .d (laneReg wd 0 l) .r31 (oSt + 16 * l), .store .d (laneReg wd 1 l) .r31 (oSt + 16 * l + 8)]

/-! ## The XOF output -/

/-- Lane `l` of each state to its stream's output, at `r29` and `r29 + 2048`. -/
def copyLane (l : Nat) : List Instr :=
  [.load .d .r9 .r31 (oSt + 16 * l), .load .d .r10 .r31 (oSt + 16 * l + 8), .store .d .r9 .r29 (8 * l),
    .store .d .r10 .r29 (oScr1 + 8 * l)]

/-- A permutation of both states, and a block of each stream's output. -/
def xofBody (wd : Bool) : Prog isa :=
  .seq (.block [.addi .r3 .r31 oSt, .addi .r4 .r31 oX2])
  (.seq (.call Impl.Sha3.PPC64LE.X2.name Impl.Sha3.PPC64LE.X2.code)
    (.block ((List.range (rl wd)).flatMap copyLane ++ ([.addi .r29 .r29 (rate wd), .subi .r30 .r30 1] : List Instr))))

/-- `nb` blocks of each stream. -/
def xofN (wd : Bool) (nb : Nat) : Prog isa :=
  .seq (.block [.addi .r29 .r31 840, .li .r30 nb]) (.loop (xofBody wd) (.nonzero .d .r30))

/-! ## The function -/

def callFrom : Prog isa := .call "vg_mlkem_sample_ntt_from" sampleFrom

/-- The call `cf` of a sampler on each stream, the first's result waiting in `r29`. -/
def streamsOf (wd : Bool) (cf : Prog isa) : Prog isa :=
  .seq (.block [.addi .r3 .r31 oSeed0, mov .r4 .r27, mov .r5 .r31])
  (.seq cf
  (.seq (.block [mov .r29 .r3, .addi .r3 .r31 (oSeed1 wd), mov .r4 .r28, .addi .r5 .r31 oScr1]) cf))

/-- The results, and our caller's registers and our return address restored
(`r31`, the base, last). -/
def finish (wd : Bool) : List Instr :=
  [mov .r4 .r3, mov .r3 .r29, .load .d .r0 .r31 (oSave wd + 40), .mtlr .r0, .load .d .r27 .r31 (oSave wd),
    .load .d .r28 .r31 (oSave wd + 8), .load .d .r29 .r31 (oSave wd + 16), .load .d .r30 .r31 (oSave wd + 24),
    .load .d .r31 .r31 (oSave wd + 32)]

/-- The function, on streams of the shape `wd`, with `nb` blocks of each
stream and the sampler `cf`. -/
def samplePairOf (wd : Bool) (nb : Nat) (cf : Prog isa) : Prog isa :=
  .seq (.block (save wd ++ (setup wd ++ (seeds wd ++ states wd)))) (.seq (xofN wd nb) (.seq (streamsOf wd cf) (.block (finish wd))))

def samplePair : Prog isa := samplePairOf false 3 callFrom

def name : String := "vg_mlkem_sample_ntt_x2"

end VG.Impl.MlKem.PPC64LE.Pair
