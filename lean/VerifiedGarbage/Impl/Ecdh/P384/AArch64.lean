module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Frame.AArch64.Go
public import VerifiedGarbage.Impl.Ecdh.AArch64.WithMul
public import VerifiedGarbage.Impl.Ecdsa.P384.AArch64.Cfg
public import VerifiedGarbage.Impl.P384.AArch64.Window
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.Frame.AArch64

/-! # ECDH over P-384 on AArch64

`[k]P` by `Impl/P384/AArch64/Window.lean`, whose area is right after the
caller's slots: the table's sixteen sums, brought to one `Z` with no inversion,
and the main loop, which takes the scalar's odd digits. An invalid scalar
executes as any other, and the final range check rejects it.
-/

@[expose] public section

namespace VG.Impl.Ecdh.AArch64.P384Window

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdh.AArch64
open VG.Impl.Fe58.AArch64.Area (near)

/-- Slot `n` of the area at byte `o`. -/
def at_ (o n : Nat) : Nat := o + 48 * n

/-- The point, in slots 13 to 15 of the area at `o`. -/
def point (o : Nat) (c : Cfg) : List Instr := copy 6 (at_ o 13) (c.sl ONEP) ++ copy 6 (at_ o 14) (c.sl PX) ++ copy 6 (at_ o 15) (c.sl PY)

/-- The table's sums, of entries 0 to `w`, and the inverse of the last one's `Z` in slot 12. The area at `o` has
`6 (34 + 2 w)` words of slots, and two for saved registers. -/
def tableW (o w : Nat) (c : Cfg) : Prog isa :=
  .seq (.block (point o c)) <|
  .seq (near (P384.AArch64.tfwdW w) (6 * (34 + 2 * w)) o) <|
  .seq (.block (copy 6 (c.sl RZ) (at_ o 12))) <|
  .seq c.pPow (.block (copy 6 (at_ o 12) (c.sl ACC)))

/-- The table of eight entries. -/
def table (o : Nat) (c : Cfg) : Prog isa := tableW o 7 c

/-- Where `[k]P`'s area is: on the first cache line after the caller's slots. -/
def areaK : Nat := 2240

/-- `[k]P` up to its sign: its affine `x` is `RX / RZ`. -/
def multiply (c : Cfg) : Prog isa :=
  .seq (.block (point areaK c)) <|
  .seq (.block (copy 6 (at_ areaK 64) (c.sl K) ++ copy 6 (at_ areaK 65) (c.sl MN))) <|
  .seq (near (.seq P384.AArch64.tableF P384.AArch64.mult) (6 * 66) areaK) <|
  .block (copy 6 (c.sl RX) (at_ areaK 0) ++ copy 6 (c.sl RZ) (at_ areaK 1))

end VG.Impl.Ecdh.AArch64.P384Window

namespace VG.Impl.Ecdh.AArch64

open VG.AArch64

/-- `vg_ecdh_p384`. -/
def exchangeP384 : Prog isa := Cfg.exchangeWith Impl.Ecdsa.AArch64.p384 (P384Window.multiply Impl.Ecdsa.AArch64.p384)

end VG.Impl.Ecdh.AArch64

namespace VG.Impl.Ecdh.AArch64.Fn

/-- The code of `exchangeP384`, cleanup included, before its frame. -/
def exchangeP384.body : Prog VG.AArch64.isa :=
  VG.Impl.Scrub.AArch64.scrubAllC 0 32
    ⟨[.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17],
     [.v0, .v1, .v2, .v3, .v4, .v5, .v16, .v17, .v18, .v19, .v20, .v22, .v24, .v28, .v29, .v30, .v31],
     []⟩
    VG.Impl.Ecdh.AArch64.exchangeP384

/-- ECDH over P-384 as emitted: its code, then the registers it writes
that the calling convention does not preserve cleared, but the 32 bits of its
result (`Impl.Scrub.AArch64.scrubAll`), so that it returns
without secret residue. -/
def exchangeP384 : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 exchangeP384.body)

/-- `exchangeP384` as Go's: with Go's frames, its own and those of the functions it calls that call others,
and the registers it writes cleared. -/
def exchangeP384.go : Prog VG.AArch64.isa :=
  VG.Impl.Frame.AArch64.goCalls 32 1 VG.Impl.Ecdh.AArch64.exchangeP384

end VG.Impl.Ecdh.AArch64.Fn
