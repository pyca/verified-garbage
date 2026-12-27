module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521TreeCode
public import VerifiedGarbage.Impl.Fe48.X86_64.P521HComb

/-!
# P-521 on x86-64 with AVX512_IFMA: `[k]G` by a comb of four lanes

The comb of crypto-notes' note 5 over Hamburg's signed comb's tables (`VG_P521_HCOMB6`, as `P521HComb.lean` reads
them): each lane `l` adds the entries of combs `l + 4 t` (`t < 11`) of each round by trees, which `P521Tree.lean`
writes as statements and `P521TreeCode.lean` as steps. Its leaves are the entries: leaf `11 r + t` of lane `l` is digit
`44 r + 4 t + l`, which the signed comb's lookup (`HComb.point`) leaves in lanes 0 (`x`) and 1 (`y`) of `ymm0`–`ymm10`;
`storeL l` stores them to lane `l` of the leaf at `r15`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Tree

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Impl.Fe48.X86_64.Comb (xr)

/-- Limb `i` of the entry in the registers to lane `l` of the leaf at `r15`: `x` from lane 0, then `y` from lane 1. -/
def storeI (l i : Nat) : List Instr :=
  [.vmovqStore (at_ .r15 (32 * i + 8 * l)) (xr i), .vop (.vshift .psrldq .l128 (xr i) (xr i) 8),
    .vmovqStore (at_ .r15 (352 + 32 * i + 8 * l)) (xr i)]

/-- The entry in the registers to lane `l` of the leaf at `r15`, and the next digit. -/
def storeL (l : Nat) : List Instr := (List.range 11).flatMap (storeI l) ++ [.alu .add .rbx (.imm 1)]

/-- A leaf's four lanes: the digits `rbx` to `rbx + 3`. -/
def leaf : Prog isa := .call "vg_p521_tree_leaf_ifma" <|
  .seq P521.HComb.point (.seq (.block (storeL 0)) (.seq P521.HComb.point (.seq (.block (storeL 1))
    (.seq P521.HComb.point (.seq (.block (storeL 2)) (.seq P521.HComb.point (.block (storeL 3))))))))

end VG.Impl.Fe48.X86_64.P521Tree
