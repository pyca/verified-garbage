module

public import VerifiedGarbage.Impl.Ecdsa.AArch64
public import VerifiedGarbage.Impl.P384.CombTable7
public import VerifiedGarbage.Impl.P384.HTreeTable

/-! # P-384 on AArch64: six-word field elements and scalars, as the code has it -/

@[expose] public section

namespace VG.Impl.Ecdsa.AArch64

open VG.AArch64

/-- Half of `x` modulo P-384's `p`. -/
def p384Half (x : Nat) : Nat := x * ((Spec.P384.curve.p + 1) / 2) % Spec.P384.curve.p

/-- The tree comb's entry `x` of comb `c` (`Impl/P384/HTreeTable.lean`), its coordinates halved, which the tree
comb (`Impl/P384/AArch64/Tree.lean`) reads. -/
def treeHalf (c x : Nat) : Nat × Nat :=
  let e := (Impl.P384.htree.getD c []).getD x (0, 0)
  (p384Half e.1, p384Half e.2)

/-- Word `w < 12` of the halves `(x / 2, y / 2)`, `x / 2` first. -/
def treeEntW (e : Nat × Nat) (w : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (if w < 6 then e.1 / 2 ^ (64 * w) else e.2 / 2 ^ (64 * (w - 6)))

/-- Byte `o` of the tree comb's table: byte `128 (96 c + k) + x` is byte `k` of comb `c`'s entry `x`, so that
one table lookup (`tbl`) reads byte `k` of eight entries. -/
def treeByte (o : Nat) : BitVec 8 :=
  (treeEntW (treeHalf (o / 12288) (o % 128)) (o / 128 % 96 / 8)).extractLsb' (8 * (o / 128 % 96 % 8)) 8

/-- The tree comb's table as words: the bytes `treeByte`. -/
def p384TreeWords : List (BitVec 64) :=
  (List.range 6144).map fun i => Mem.readW (fun a => treeByte a.toNat) (BitVec.ofNat 64 (8 * i)) 64

/-- P-384 as the code has it, in 5,984 bytes of working space. -/
def p384 : Cfg := ⟨6, Spec.P384.curve, Impl.P384.htree, Impl.P384.p384Comb7Start, "VG_P384_TREE", true,
  some Impl.Weierstrass.Inverse.p384, none, some p384TreeWords, .compact⟩

/-- P-384 for compressing and decompressing public keys, whose contracts give 8 KiB. -/
def p384Whole : Cfg := { p384 with room := .whole }

end VG.Impl.Ecdsa.AArch64
