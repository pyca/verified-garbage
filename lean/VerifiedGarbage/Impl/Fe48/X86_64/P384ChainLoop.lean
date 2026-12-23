module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384ChainInit
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Group

/-!
# P-384 on x86-64 with AVX512_IFMA: the chain

The chain runs over the six column groups, the last first: each group's masks copied to `MKF`, the group
(`P384Group.lean`), then its four columns, the last first, each a window (`P384Chain.lean`; the very first column the
chain's start, `P384ChainInit.lean`) on the column in lane 3 of the group's results, where column `l` is copied first
(`cpCol`).

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384ChainLoop

open VG VG.X86_64

/-- The group's results (`x` at 1152, `n` at 1664, `z` at 1920), with lane `l` copied to lane 3. -/
def cpOut (l : Nat) : List Lanes.OutV :=
  [⟨68, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, l, 1, false⟩]]⟩,
   ⟨84, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, l, 1, false⟩]]⟩,
   ⟨92, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, l, 1, false⟩]]⟩]

/-- Column `l` copied to lane 3. -/
def cpCol (l : Nat) : List Instr := Lanes.genLin P384Plane.mb [68, 84, 92] (cpOut l)

end VG.Impl.Fe48.X86_64.P384ChainLoop
