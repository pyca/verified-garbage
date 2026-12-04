module

public import VerifiedGarbage.Impl.Ecdh.AArch64.WithMul
public import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
public import VerifiedGarbage.Impl.Fe58.AArch64.P521

/-! # P-521 ECDH in nine 58-bit limbs

`[k]P` by `Impl/Fe58/AArch64/P521.lean`, whose area is the second half of the
working space: the table's sums, one inversion for their affine coordinates,
and the main loop, which takes the scalar's 131 odd digits. An invalid scalar
executes as any other, and the final range check rejects it.
-/

@[expose] public section

namespace VG.Impl.Ecdh.AArch64.P521Window

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Ecdh.AArch64
open VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass.AArch64

/-- Slot `n` of the area. -/
def at_ (n : Nat) : Nat := 4096 + 72 * n

/-- `x0` at the area, and the registers it writes that its callers need in the
area's last slot, or in `v30`, where the output's address stays public. -/
def enter : List Instr :=
  [.addImm .x .x0 .x0 2048, .addImm .x .x0 .x0 2048, .str .x .x26 .x0 3960, .str .x .x27 .x0 3968, .str .x .x28 .x0 3976, .vop (.ins .d2 .v30 1 .x20)]
def leave : List Instr :=
  [.umov .x .x20 .v30 1, .ldr .x .x26 .x0 3960, .ldr .x .x27 .x0 3968, .ldr .x .x28 .x0 3976, .subImm .x .x0 .x0 2048, .subImm .x .x0 .x0 2048]

/-- `q` on the area. -/
def near (q : Prog isa) : Prog isa := .seq (.block enter) (.seq q (.block leave))

/-- The table's sums, whose last one's inverse is left in slot 16. -/
def table (c : Cfg) : Prog isa :=
  .seq (.block (copy 9 (at_ 16) (c.sl PX) ++ copy 9 (at_ 17) (c.sl PY))) <|
  .seq (near Fe58.AArch64.tfwd) <|
  .seq (.block (Mont.AArch64.P521.add (c.sl RZ) (at_ 16) (at_ 17))) <|
  .seq c.pPow (.block (copy 9 (at_ 16) (c.sl ACC)))

/-- `[k]P` up to its sign: its affine `x` is `RX / RZ`. -/
def multiply (c : Cfg) : Prog isa :=
  .seq (table c) <|
  .seq (.block (copy 9 (at_ 18) (c.sl K) ++ copy 9 (at_ 19) (c.sl MN))) <|
  .seq (near (.seq Fe58.AArch64.tback Fe58.AArch64.mult)) <|
  .block (Mont.AArch64.P521.add (c.sl RX) (at_ 16) (at_ 17) ++ Mont.AArch64.P521.add (c.sl RZ) (at_ 18) (at_ 19))

def code : Prog isa := Cfg.exchangeWith p521 (multiply p521)

end VG.Impl.Ecdh.AArch64.P521Window
