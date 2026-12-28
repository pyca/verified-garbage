module

public import VerifiedGarbage.Impl.Fe48.X86_64.Pts

/-!
# Vectors of field elements with their lanes permuted or chosen

The operands (`VE`) of the statements of `P384Tree.lean`: vectors of four field elements whose lanes may be permuted or
chosen from two. Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.Lanes

/-- A vector: a variable's, its lanes permuted (lane `k` from lane `i_k`), or the lanes of the mask `m` from `b` and
the others from `a`. -/
inductive VE where
  | var (v : Nat)
  | perm (e : VE) (i0 i1 i2 i3 : Nat)
  | sel (a b : VE) (m : Nat)
  | zero
  deriving Repr, Inhabited

/-- Lane `k` of `e`: a variable and its lane. -/
def VE.lane : VE → Nat → Option (Nat × Nat)
  | .var v, k => some (v, k)
  | .perm e i0 i1 i2 i3, k => e.lane ([i0, i1, i2, i3].getD k 0)
  | .sel a b m, k => if m.testBit k then b.lane k else a.lane k
  | .zero, _ => none

end VG.Impl.Fe48.X86_64.Lanes
