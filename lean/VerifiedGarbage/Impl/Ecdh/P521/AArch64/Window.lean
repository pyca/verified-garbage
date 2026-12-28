module

public import VerifiedGarbage.Impl.Ecdh.AArch64.WithMul
public import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
public import VerifiedGarbage.Impl.Fe58.AArch64.P521

/-! # P-521 ECDH in nine 58-bit limbs

`[k]P` by `Impl/Fe58/AArch64/P521.lean`, whose area is the working space from byte 3304, where the
numbered slots end: the table's sums, one inversion for their affine coordinates,
and the main loop, which takes the scalar's 105 odd digits. An invalid scalar
executes as any other, and the final range check rejects it.
-/

@[expose] public section

namespace VG.Impl.Ecdh.AArch64.P521Window

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Ecdh.AArch64
open VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass.AArch64 VG.Impl.Fe58.AArch64.Area

/-- The table's `L` sums, whose last one's inverse is left in slot 16, with the area's registers kept in its words from `w`. -/
def table (c : Cfg) (L : Nat := 8) (w : Nat := 495) (o : Nat := 4096) : Prog isa :=
  .seq (.block (copy 9 (at_ 16 o) (c.sl PX) ++ copy 9 (at_ 17 o) (c.sl PY))) <|
  .seq (near (Fe58.AArch64.tfwdL L) w o) <|
  .seq (.block (Mont.AArch64.P521.add (c.sl RZ) (at_ 16 o) (at_ 17 o))) <|
  .seq c.pPow (.block (copy 9 (at_ 16 o) (c.sl ACC)))

/-- `table` of sixteen sums as a function, `vg_p521_ecdh_table58`, which keeps its return address in lane 0 of `v25`:
neither it nor what it calls writes `v25`. -/
def tableF (c : Cfg) : Prog isa :=
  .call "vg_p521_ecdh_table58" <|
    .seq (.block [.vop (.dup .d2 .v25 .x30)]) <| .seq (table c 16 603 3304) (.block [.umov .x .x30 .v25 0])

/-- `[k]P` up to its sign, by the doubling `D` and the mixed addition `A`: its affine `x` is `RX / RZ`. -/
def multiply (c : Cfg) (D : Prog isa := Fe58.AArch64.dbl1) (A : Prog isa := Fe58.AArch64.maddF) : Prog isa :=
  .seq (tableF c) <|
  .seq (.block (copy 9 (at_ 18 3304) (c.sl K) ++ copy 9 (at_ 19 3304) (c.sl MN))) <|
  .seq (near (.seq (Fe58.AArch64.tbackL 16) (Fe58.AArch64.mult D A)) 603 3304) <|
  .block (Mont.AArch64.P521.add (c.sl RX) (at_ 16 3304) (at_ 17 3304) ++ Mont.AArch64.P521.add (c.sl RZ) (at_ 18 3304) (at_ 19 3304))

/-- `c` as a function that the variants of its caller share, for code that saves or restores `x30` with the registers that
the caller keeps: it runs with the caller's `x30` (passed there and back in `v25`) and leaves its own link, in `v21`, alone. -/
def part (name : String) (c : Prog isa) : Prog isa :=
  .seq (.block [.vop (.dup .d2 .v25 .x30)]) <|
  .seq (.call name <|
    .seq (.block [.vop (.dup .d2 .v21 .x30), .umov .x .x30 .v25 0]) <|
    .seq c (.block [.vop (.dup .d2 .v25 .x30), .umov .x .x30 .v21 0])) <|
  .block [.umov .x .x30 .v25 0]

/-- ECDH, its doublings `D` and its mixed additions `A`; what comes before and after the multiplication are functions that
both variants call. -/
def exchange (D : Prog isa := Fe58.AArch64.dbl1) (A : Prog isa := Fe58.AArch64.maddF) : Prog isa :=
  .seq (part "vg_p521_ecdh_start" (Cfg.exchangeFront p521)) <| .seq (multiply p521 D A)
    (part "vg_p521_ecdh_finish" (.seq p521.pPow (Cfg.middle p521)))

def code : Prog isa := exchange

end VG.Impl.Ecdh.AArch64.P521Window
