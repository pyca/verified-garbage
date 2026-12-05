module

public import VerifiedGarbage.Impl.Fe48.X86_64.Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Joint

/-!
# P-521 on x86-64 with AVX512_IFMA: multiples of the generator

`[k]G` for a secret `k`, in vectors (`P521.lean`), from the comb's table
(`VG_P521_COMB`), by 75 digits (`Comb.lean`, with `D = 37`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.Comb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.Comb

/-! ## The working space

The constants; the entry selected; the odd scalar and two after a word of zeros, so that Booth's
digit `j` is the byte at bit `7 j + 63`; the four entries from which it is selected; and `1`, for the accumulators. -/

def KC : Nat := 2560
def EN : Nat := 2880
def KD : Nat := 3024
def RI : Nat := 3104
def E4 : Nat := 7232

/-! ## The entries -/

/-- `rdx` at the digit's table. -/
def table : List Instr :=
  [.mov .rax (.reg .rbx), .mov32 .rcx (.imm 9216), .mul .rcx, .leaSym .rdx "VG_P521_COMB", .alu .add .rdx (.reg .rax)]

/-- The four entries that the high bits choose to `E4`, then the one that the low bits do to `EN`. -/
def select : Prog isa :=
  .seq (rows 2 9 E4) <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E4))] : List Instr) ++
    ([0, 64, 80].flatMap fun c => tree 144 10 2 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr)) ++ ([.vop .vzeroupper] : List Instr))

/-- The point of digit `rbx`, as `(x, y, 0, 0)`. -/
def point : Prog isa := .call "vg_p521_comb_point_ifma" <|
  .seq (.block (booth KD ++ index ++ table)) <| .seq select <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ gEnt ++ signE)

/-! ## The loop -/

/-- Products of two vectors in each half. -/
def mul8 : Prog isa := .call "vg_p521_mul8_ifma" (.block (car2Z ++ mulZ))

/-- The first points: the first digit's, and `-2 G`. -/
def first : Prog isa :=
  .seq point <|
  .block (saveH 11 SLOTS ST 0 ++ ([.leaSym .rdx "VG_P521_COMB", .alu .add .rdx (.imm 144), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.imm 1)] : List Instr) ++
    gEnt ++ signE ++ saveH 11 SLOTS ST 1 ++ ([.alu .add .rbx (.imm 1)] : List Instr))

/-- The accumulators, and the points after the first. -/
def set : Prog isa := .seq (pair 11 SLOTS 37 point) (.block (start1 11 SLOTS ++ rhoZ 11 RI ++ start2 11 SLOTS))

/-- The odd scalar and two, and the constants. -/
def init : List Instr :=
  ([.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax] : List Instr) ++ copy 9 (KD + 8) KS ++ oddScalar 9 Spec.P521.curve.n (KD + 8) S1 ++
    setConst 9 S1 2 ++ chainW .add .adc 9 (KD + 8) (KD + 8) S1 ++ setConst 11 RI 1 ++
    setConst 34 KC knum ++ ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero. -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <|
  .seq first <| .seq set <| .seq (.loop (stepD 11 SLOTS 37 point mul8) .ne) <| .seq (sum 11 SLOTS mul4 SLOTS RI) <| .seq (toW M) <|
  .block (Mont.X86_64.sub M S1 280 RY ++ parity KS ++ sel 9 RY RY S1)

end VG.Impl.Fe48.X86_64.P521.Comb
