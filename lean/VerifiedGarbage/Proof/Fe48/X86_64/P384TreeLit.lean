module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Tree
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.Fe48.X86_64.P384Tree
meta import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public meta import Lean.ToExpr

/-!
# The comb step's program of items, as a literal

The kernel takes longer to make the items (`slotItems`: their order, and the slots of their values) than to make all of
the code around them, so it makes them once, here, for the literals of the code and for the proofs about the items.
-/

namespace VG

public meta section

open Impl.Fe48.X86_64

deriving instance Lean.ToExpr for SlotProg.Tm
deriving instance Lean.ToExpr for SlotProg.Sum
deriving instance Lean.ToExpr for SlotProg.Step
deriving instance Lean.ToExpr for P384Tree.CSt
deriving instance Lean.ToExpr for P384Tree.Item

end

@[expose] public section

materialize_value Impl.Fe48.X86_64.P384Tree.prog
materialize_value Impl.Fe48.X86_64.P384Tree.combUnits
materialize_value Impl.Fe48.X86_64.P384Tree.order
materialize_value Impl.Fe48.X86_64.P384Tree.slotItems

end

end VG
