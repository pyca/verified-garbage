module

public import VerifiedGarbage.Impl.Fe48.X86_64.Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Joint

/-!
# P-521 on x86-64 with AVX512_IFMA: multiples of the generator

`[k]G` for a secret `k`, in vectors (`P521.lean`), from the comb's table
(`VG_P521_COMB`), by `75` digits (`Comb.lean`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.Comb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.Comb

/-! ## The working space

The constants; the entry selected; the odd scalar after a word of zeros, so that Booth's
digit `j` is the byte at bit `7 j + 63`; and the four entries from which it is selected. -/

def KC : Nat := 5312
def EN : Nat := 5632
def KD : Nat := 5824
def E4 : Nat := 5952

def ldc (d f i : Nat) : Instr := lds 11 SLOTS d f i
def stc (f i r : Nat) : Instr := sts 11 SLOTS f i r

/-! ## The entries -/

/-- `rdx` at the digit's table. -/
def table : List Instr :=
  [.mov .rax (.reg .rbx), .mov32 .rcx (.imm 9216), .mul .rcx, .leaSym .rdx "VG_P521_COMB", .alu .add .rdx (.reg .rax)]

/-- The four entries that the high bits choose to `E4`, then the one that the low bits do to `EN`. -/
def select : Prog isa :=
  .seq (rows 2 9 E4) <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E4))] : List Instr) ++
    ([0, 64, 80].flatMap fun c => tree 144 10 2 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr)) ++ ([.vop .vzeroupper] : List Instr))

/-- The point of digit `rbx` into slot `SE`, as `(x, y, 0, 0)`. -/
def point : Prog isa :=
  .seq (.block (booth KD ++ index ++ table)) <| .seq select <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ gEnt ++ saveE)

/-! ## The loop -/

/-- The accumulator `(x, y)`, with `ZZ = ZZZ = 1`, from slot `SE`, and the mask that keeps it. -/
def set : List Instr :=
  ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ ((List.range 10).map fun i => .store (sc (SLOTS + 32 * (i + 1) + 24)) .rax) ++
    ([.mov32 .rax (.imm 1), .store (sc (SLOTS + 24)) .rax] : List Instr) ++ (limbs 11 [] fun i => [ldc i SE i, prm i i 3 3 1 0, stc SA i i, stc SB i i]) ++
    ([.alu32 .xor .r12 (.reg .r12), .alu .sub .r12 (.imm 1)] : List Instr)

/-- The point of digit `rbx` added, and the next one selected, if there is one. -/
def step : Prog isa :=
  .seq (.block (putKeep ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 75)] : List Instr))) <|
  .seq (.ite .e (.block []) point) <| .seq (madd 11 SLOTS mul4) (.block [.alu .cmp .rbx (.imm 75)])

/-- The odd scalar, the constants and the first digit. -/
def init : List Instr :=
  ([.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax] : List Instr) ++ copy 9 (KD + 8) KS ++ oddScalar 9 Spec.P521.curve.n (KD + 8) S1 ++
    setConst 34 KC knum ++ ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero. -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <|
  .seq point <| .seq (.block set) <| .seq (.loop step .ne) <| .seq (.block (out 11 SLOTS)) <| .seq mul4 <| .seq (toW M) <|
  .block (Mont.X86_64.sub M S1 280 RY ++ parity KS ++ sel 9 RY RY S1)

end VG.Impl.Fe48.X86_64.P521.Comb
