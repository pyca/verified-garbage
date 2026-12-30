module

public import VerifiedGarbage.Impl.Argon2.AArch64.Instructions
public import VerifiedGarbage.Impl.Argon2.AArch64.Compress

/-! Compress the selected previous/reference blocks into the current matrix
cell. Pointer setup supplied `x6` (current), `x0` (previous), and `x1`
(reference). The derivation frame holds the pass at offset zero and the scratch
pointer at offset 248. The pass is G's flag: it overwrites the cell in pass
zero, and XORs into it in later passes.
-/

@[expose] public section

namespace VG.Impl.Argon2.AArch64.FillCompress

open VG.AArch64
open VG.Impl.Argon2.AArch64.Instructions

def args : List Instr := [mov .x2 .x6, load .x3 .x19 248, load .x4 .x19 0].flatten

def code : Prog isa :=
  .seq (.block args) (.call "vg_argon2_compress" VG.Impl.Argon2.AArch64.compress)

end VG.Impl.Argon2.AArch64.FillCompress
