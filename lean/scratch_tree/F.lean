import VerifiedGarbage.Impl.P384.AArch64.Tree
import VerifiedGarbage.TCB.AArch64.Print
import VerifiedGarbage.TCB.Rust
open VG VG.AArch64 VG.Impl.P384.AArch64
def pr (name : String) (c : Prog isa) : IO Unit := do
  IO.println s!"//== {name}"
  for l in VG.Rust.assembly "bl" (printer.function c) do IO.println l
def body : Prog isa → Prog isa | .call _ b => b | b => b
def main : IO Unit := do
  pr "mult" Tree.mult
  pr "vg_p384_tree_look" (body Tree.look)
  pr "vg_p384_tree_first" (body Tree.first)
  pr "vg_p384_tree_col" (body Tree.col)
