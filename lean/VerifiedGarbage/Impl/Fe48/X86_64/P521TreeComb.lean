module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521TreeCode
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HComb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK

/-!
# P-521 on x86-64 with AVX512_IFMA: `[k]G` by a comb of four lanes

A comb of four lanes over Hamburg's signed comb's tables (`VG_P521_HCOMB6`, as `P521HComb.lean` reads
them): each lane `l` adds the entries of combs `l + 4 t` (`t < 11`) of each round by trees, which `P521Tree.lean`
writes as statements and `P521TreeCode.lean` as steps. Its leaves are the entries: leaf `11 r + t` of lane `l` is digit
`44 r + 4 t + l`, which the signed comb's lookup (`HComb.point`) leaves in lanes 0 (`x`) and 1 (`y`) of `ymm0`–`ymm10`;
`storeL l` stores them to lane `l` of the leaf at `r15`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Tree

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Impl.Mont (Mod)
open VG.Impl.Weierstrass.X86_64 (setConst)
open VG.Impl.Fe48.X86_64.Comb (xr)
open VG.Impl.Fe48.X86_64.P521.Comb (KC)

/-- Limb `i` of the entry in the registers to lane `l` of the leaf at `r15`: `x` from lane 0, then `y` from lane 1. -/
def storeI (l i : Nat) : List Instr :=
  [.vmovqStore (at_ .r15 (32 * i + 8 * l)) (xr i), .vop (.vshift .psrldq .l128 (xr i) (xr i) 8),
    .vmovqStore (at_ .r15 (352 + 32 * i + 8 * l)) (xr i)]

/-- The entry in the registers to lane `l` of the leaf at `r15`, and the next digit. -/
def storeL (l : Nat) : List Instr := (List.range 11).flatMap (storeI l) ++ [.alu .add .rbx (.imm 1)]

/-- A leaf's four lanes: the digits `rbx` to `rbx + 3`. -/
def leafCode : Prog isa := .call "vg_p521_tree_leaf_ifma" <|
  .seq P521.HComb.point (.seq (.block (storeL 0)) (.seq P521.HComb.point (.seq (.block (storeL 1))
    (.seq P521.HComb.point (.seq (.block (storeL 2)) (.seq P521.HComb.point (.block (storeL 3))))))))

/-- Leaves from the one at `r15` and the digit `rbx`, `r13` of them, `704` bytes apart. -/
def leaves : Prog isa := .loop (.seq leafCode (.block [.alu .add .r15 (.imm 704), .alu .sub .r13 (.imm 1)])) .ne

/-- Where the trees' products read their constants (`P521K.kwordsK`), past their slots. -/
def KT : Nat := 24096

/-- `r10` at the constants at `d`. -/
def setR10 (d : Nat) : List Instr := [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 d))]

/-- The constants: the signed comb's (`B`, the lookups' at `KC`, `r10` there, `rbx` zero), the trees' biases and `1`
(`P521C6.constW1`) at `CS` and their products' at `KT`; the first leaf at `r15`, ten of them in `r13`. -/
def init : List Instr :=
  P521.HComb.init ++ setConst 44 CS (P521C6.wordsNum P521C6.constW1 44) ++
    setConst 60 KT (P521C6.wordsNum (fun i => P521K.kwordsK.getD i 0) 60) ++
    [.mov .r15 (.reg .rdi), .alu .add .r15 (.imm (BitVec.ofNat 32 LX)), .mov32 .r13 (.imm 10)]

/-- The late leaves of round `r`: digits `44 r + 40` to `44 r + 43`, to `LY0` or `LY1`. -/
def late (r : Nat) : Prog isa :=
  .seq (.block ((if r = 0 then setR10 KC else []) ++ [.mov32 .rbx (.imm (BitVec.ofNat 32 (44 * r + 40))), .mov .r15 (.reg .rdi),
    .alu .add .r15 (.imm (BitVec.ofNat 32 (if r = 0 then LY0 else LY1)))])) leafCode

/-- `[k]G` into `R`, twice its coordinates in Montgomery's form, for the `k` at `KS`, below the order: the early leaves
of both rounds, the trees' first part, the late leaves, the rest. -/
def combCode (M : Mod) : Prog isa :=
  .seq (.block init) <| .seq leaves <|
  .seq (.block [.alu .add .rbx (.imm 4), .mov32 .r13 (.imm 10)]) <| .seq leaves <|
  .seq (.block (setR10 KT ++ LanesK.kInit)) <| .seq (P521C6.steps stepsA) <| .seq (late 0) <| .seq (late 1) <|
  .seq (.block (setR10 KT ++ LanesK.kInit)) <| .seq (P521C6.steps stepsB) <| .seq (.block (setR10 KC)) (P521.toW M)

end VG.Impl.Fe48.X86_64.P521Tree
