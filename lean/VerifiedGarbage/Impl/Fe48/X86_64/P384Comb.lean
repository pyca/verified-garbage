module

public import VerifiedGarbage.Impl.Fe48.X86_64.Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Spec.P384

/-!
# P-384 on x86-64 with AVX512_IFMA: multiples of the generator

`[k]G` for a secret `k`, in vectors (`P384.lean`), from the comb's table
(`VG_P384_COMB`), by `55` digits (`Comb.lean`).

The table is in Montgomery's form, whose elements are `x R` for `R = 2^384`.
The accumulator has `ZZ / R` and `ZZZ / R` for its `ZZ` and `ZZZ`, so that an
entry needs no product of its own.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.Comb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.Comb

/-! ## The working space

The odd scalar between two words of zeros, so that Booth's digit `j` is the byte at bit
`7 j + 63`; the entry selected; and the two entries from which it is selected. -/

def KD : Nat := 3584
def EN : Nat := 3648
def E2 : Nat := 3776

/-- The point's coordinates, the scalar, and two elements' space. -/
def RX : Nat := 736
def RY : Nat := 784
def RZ : Nat := 832
def DX : Nat := 880
def S1 : Nat := 1024
def KS : Nat := 1552

def ldc (d f i : Nat) : Instr := lds 8 SLOTS d f i
def stc (f i r : Nat) : Instr := sts 8 SLOTS f i r

/-! ## The entries -/

/-- `rdx` at the digit's table. -/
def table : List Instr :=
  [.mov .rax (.reg .rbx), .mov32 .rcx (.imm 6144), .mul .rcx, .leaSym .rdx "VG_P384_COMB", .alu .add .rdx (.reg .rax)]

/-- The two entries that the high bits choose to `E2`, then the one that the low bit does to `EN`. -/
def select : Prog isa :=
  .seq (rows 1 3 E2) <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E2))] : List Instr) ++
    ([32, 0].flatMap fun c => tree 96 10 1 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr)) ++ ([.vop .vzeroupper] : List Instr))

/-- The point of digit `rbx` into slot `SE`, as `(x, y, 0, 0)`. -/
def point : Prog isa :=
  .seq (.block (booth KD ++ index ++ table)) <| .seq select <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ limbsV ++ saveE)

/-! ## The loop -/

/-- `[1, 1, y, x]` from slot `SE`. -/
def set1 : List Instr :=
  ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ ((List.range 7).map fun i => .store (sc (la SE 3 (i + 1))) .rax) ++
    ([.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] : List Instr) ++ limbs 8 [] fun i => [ldc i SE i, prm i i 3 3 1 0]

/-- The accumulator `(x, y)`, with `ZZ = ZZZ = 1`, from slot `SE`, and the mask that keeps it. -/
def set : Prog isa :=
  .seq (.block (set1 ++ (List.range 8).map fun i => .evBroadcastLoad (v (8 + i)) (sc (RI + 8 * i)))) <| .seq mul4 <|
  .block ((limbs 8 [] fun i => [stc SA i i, stc SB i i]) ++ ([.alu32 .xor .r12 (.reg .r12), .alu .sub .r12 (.imm 1)] : List Instr))

/-- The point of digit `rbx` added, and the next one selected, if there is one. -/
def step : Prog isa :=
  .seq (.block (putKeep ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 55)] : List Instr))) <|
  .seq (.ite .e (.block []) point) <| .seq (madd 8 SLOTS mul4) (.block [.alu .cmp .rbx (.imm 55)])

/-- The odd scalar, the constants and the first digit. -/
def init : List Instr :=
  ([.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax, .store (sc (KD + 56)) .rax] : List Instr) ++ copy 6 (KD + 8) KS ++
    oddScalar 6 Spec.P384.curve.n (KD + 8) S1 ++ setConst 8 RI (limbWords rInv) ++ setConst 30 KB knum ++ ptr ++
    ([.alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- `R` from the sum, which has `Z⁵`, `1 / R` of it, as its last coordinate. -/
def toR (M : Mod) : Prog isa :=
  .seq (.block (carI ++ save ST ++ ([.vop .vzeroupper] : List Instr) ++ pack M 0 RX ++ pack M 1 RY ++ pack M 2 RZ ++ setConst 6 DX (2 ^ 768 % Spec.P384.p)))
    (fprogB M [.mul RZ RZ DX])

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero. -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <|
  .seq point <| .seq set <| .seq (.loop step .ne) <| .seq (.block (out 8 SLOTS)) <| .seq mul4 <| .seq (toR M) <|
  .block (Mont.X86_64.sub M S1 208 RY ++ parity KS ++ sel 6 RY RY S1)

end VG.Impl.Fe48.X86_64.P384.Comb
