module

public import VerifiedGarbage.Impl.Ecdh.AArch64.WithMul
public import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Hybrid

/-! # P-521 ECDH in nine 58-bit limbs

`[k]P` by `Impl/Fe58/AArch64/P521Hybrid.lean` on the table of `Impl/Fe58/AArch64/P521.lean`: the table's sums, one
inversion for their affine coordinates, and the main loop, which takes the scalar's 105 odd digits. An invalid scalar
executes as any other, and the final range check rejects it.

The area that they work in lies over the numbered slots from the 15th on, so what is still needed of those waits in slots
below it (`multiply`), and what the area holds where the inversion works waits in the area's own free slots (`invert`).
-/

@[expose] public section

namespace VG.Impl.Ecdh.AArch64.P521Window

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Ecdh.AArch64
open VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass.AArch64 VG.Impl.Fe58.AArch64.Area

/-- The table's `L` sums, whose last one's inverse, by `inv`, is left in slot 16, with the area's registers kept in its words
from `w`. -/
def table (c : Cfg) (L : Nat := 8) (w : Nat := 495) (o : Nat := 4096) (inv : Prog isa := c.pPow)
    (z : Nat := c.sl RZ) : Prog isa :=
  .seq (.block (copy 9 (at_ 16 o) (c.sl PX) ++ copy 9 (at_ 17 o) (c.sl PY))) <|
  .seq (near (Fe58.AArch64.tfwdL L) w o) <|
  .seq (.block (Mont.AArch64.P521.add z (at_ 16 o) (at_ 17 o))) <|
  .seq inv (.block (copy 9 (at_ 16 o) (c.sl ACC)))

/-- Where the area of key agreement is: past the slots that it needs meanwhile. -/
def AT : Nat := 1088

/-- `r` at byte `a < 6144`: below 4,096, by one instruction. -/
def ptr (r : Reg) (a : Nat) : List Instr :=
  if a < 4096 then [.addImm .x r .x0 a] else [.addImm .x r .x0 2048, .addImm .x r r (a - 2048)]

/-- `k` times 32 bytes from byte `a` to byte `d`. -/
def move (d a k : Nat) : List Instr :=
  ptr .x1 a ++ ptr .x2 d ++
  (List.range k).flatMap fun i => [.ldpq .v0 .v1 .x1 (32 * i), .stpq .v0 .v1 .x2 (32 * i)]

/-- The parts of the area that the inversion's function works in (byte and length in 32 bytes), and where they wait
meanwhile: in the area's first slots, which hold nothing then, beside the inversion's input and result. -/
def lent : List (Nat × Nat × Nat) := [(4024, 1288, 23), (3304, 2224, 9)]

/-- `Z^(p-2)` with what the area holds kept. -/
def invert (c : Cfg) : Prog isa :=
  .seq (.block (lent.flatMap fun (a, d, k) => move d a k)) <| .seq c.pPow (.block (lent.flatMap fun (a, d, k) => move a d k))

/-- `table` of sixteen sums as a function, `vg_p521_ecdh_table58`, which keeps its return address in lane 0 of `v25`:
neither it nor what it calls writes `v25`. -/
def tableF (c : Cfg) : Prog isa :=
  .call "vg_p521_ecdh_table58" <|
    .seq (.block [.vop (.dup .d2 .v25 .x30)]) <| .seq (table c 16 603 AT (invert c)) (.block [.umov .x .x30 .v25 0])

/-- The flag, while the area is where its slot is. -/
def FLAG' : Nat := 1072

/-- `[k]P` up to its sign: its affine `x` is `RX / RZ`. -/
def multiply (c : Cfg) : Prog isa :=
  .seq (.block (copy 9 (c.sl EXPP) (c.sl K) ++ copy 9 (c.sl EXPN) (c.sl D) ++ copy 1 FLAG' (c.sl FLAG))) <|
  .seq (tableF c) <|
  .seq (.block (copy 9 (at_ 18 AT) (c.sl EXPP) ++ copy 9 (at_ 19 AT) (c.sl MN))) <|
  .seq (near (.seq (Fe58.AArch64.tbackL 16) Fe58.AArch64.Hyb.multH) 603 AT) <|
  .block (copy 1 (c.sl FLAG) FLAG' ++ Mont.AArch64.P521.add (c.sl RX) (at_ 16 AT) (at_ 17 AT) ++
    Mont.AArch64.P521.add (c.sl RZ) (at_ 18 AT) (at_ 19 AT) ++ copy 9 (c.sl D) (c.sl EXPN))

/-- `c` as a function that the variants of its caller share, for code that saves or restores `x30` with the registers that
the caller keeps: it runs with the caller's `x30` (passed there and back in `v25`) and leaves its own link, in `v21`, alone. -/
def part (name : String) (c : Prog isa) : Prog isa :=
  .seq (.block [.vop (.dup .d2 .v25 .x30)]) <|
  .seq (.call name <|
    .seq (.block [.vop (.dup .d2 .v21 .x30), .umov .x .x30 .v25 0]) <|
    .seq c (.block [.vop (.dup .d2 .v25 .x30), .umov .x .x30 .v21 0])) <|
  .block [.umov .x .x30 .v25 0]

/-- ECDH; what comes before and after the multiplication are functions. -/
def code : Prog isa :=
  .seq (part "vg_p521_ecdh_start" (Cfg.exchangeFront p521Compact)) <| .seq (multiply p521Compact)
    (part "vg_p521_ecdh_finish" (.seq p521Compact.pPow (Cfg.middle p521Compact)))

end VG.Impl.Ecdh.AArch64.P521Window
