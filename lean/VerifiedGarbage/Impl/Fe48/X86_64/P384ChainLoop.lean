module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Impl.Fe48.X86_64.P384ChainInit
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Group
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Chain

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
def cpCol (l : Nat) : List Instr := LanesK.genLinK P384Plane.mb [68, 84, 92] (cpOut l)

/-- Where the digits' masks are: group `v`'s part `j` at `DM + 32 v + 8 j` (`P384Sel.digits`). -/
def DM : Nat := 1408

/-- Group `v`'s masks to `MKF`, through `rax`. -/
def masks (v : Nat) : List Instr :=
  (List.range 4).flatMap fun j =>
    [.mov .rax (.mem (Impl.Rsa.X86_64.CrtIfma.at_ .rdi (DM + 32 * v + 8 * j))),
     .store (Impl.Rsa.X86_64.CrtIfma.at_ .rdi (P384Group.MKF + 8 * j)) .rax]

/-- A column group, as a call. -/
def grpP : Prog isa := .call "vg_p384_group_ifma" P384Group.grpCode

/-- A window, as a call. -/
def winP : Prog isa := .call "vg_p384_chain_win_ifma" P384Chain.winCode

/-- Column `l < 3` of the group copied to lane 3, and its window, as a call. -/
def winL (l : Nat) : Prog isa := .call ("vg_p384_chain_win" ++ toString l ++ "_ifma") (.seq (.block (cpCol l)) winP)

/-- Group `v`'s masks and the group. -/
def grpRun (v : Nat) : Prog isa := .seq (.block (masks v)) grpP

/-- The top group: its columns, the first the chain's start. -/
def chainTop : Prog isa :=
  .seq (grpRun 5) <| .seq P384ChainInit.iniCode <| .seq (winL 2) <| .seq (winL 1) (winL 0)

/-- Group `v`, `0 < v < 5`: four windows. -/
def chainMid (v : Nat) : Prog isa :=
  .seq (grpRun v) <| .seq winP <| .seq (winL 2) <| .seq (winL 1) (winL 0)

/-- The last group: three windows, then its first column in lane 3 for the last addition. -/
def chainLast : Prog isa :=
  .seq (grpRun 0) <| .seq winP <| .seq (winL 2) <| .seq (winL 1) (.block (cpCol 0))

/-- The chain, from the tables and the masks: every column but the last added. -/
def chain : Prog isa :=
  .seq chainTop <| .seq (chainMid 4) <| .seq (chainMid 3) <| .seq (chainMid 2) <| .seq (chainMid 1) chainLast

end VG.Impl.Fe48.X86_64.P384ChainLoop
