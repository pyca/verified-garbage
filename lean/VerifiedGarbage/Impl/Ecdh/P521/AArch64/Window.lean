module

public import VerifiedGarbage.Impl.Ecdh.AArch64.WindowJ
public import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
public import VerifiedGarbage.Impl.Weierstrass.AArch64.P521Point

/-! # P-521 ECDH with a bounded scalar and Jacobian accumulator

The original scalar remains in D for the final range check. Mask only its
working copy in K to 521 bits, so invalid scalars still execute safely and
are rejected. The signed recoding needs 131 windows, rather than the 145
needed for arbitrary nine-word integers. Normalize the eight peer multiples
with one inversion; keep the accumulator Jacobian and use mixed additions,
with the existing complete formula on the last window.
-/

@[expose] public section

namespace VG.Impl.Ecdh.AArch64.P521Window

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont
open VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass.AArch64

abbrev c := p521

def config (C : VG.Impl.Ecdsa.AArch64.Cfg) : VG.Impl.Weierstrass.WinCfg :=
  { C.winCfg PX PY with J := 131, bits := 3304 }

abbrev cfg := config c

def maskK : List Instr :=
  [ld .x3 (c.sl K+64), .movz .x .x4 511 0,
    .logic .and .x .x3 .x3 .x4, st .x3 (c.sl K+64)]

def prepFor (C : VG.Impl.Ecdsa.AArch64.Cfg) : Prog isa :=
  .seq (.block (WinCfg.addConst C.n (C.sl K) 3944 (WinCfg.offset 131)))
    (bits 3944 3304 (8*(C.n+1)))

/-- The window's doubling in place, with its products inline. -/
def doubleBodyFor (C : VG.Impl.Ecdsa.AArch64.Cfg) : Prog isa :=
  let k := config C
  P521.double k.M k.S k.R k.R

/-- Both window steps call the same doubling. -/
def doubleFor (C : VG.Impl.Ecdsa.AArch64.Cfg) : Prog isa :=
  P521.callDouble "vg_p521_window_double" (doubleBodyFor C)

/-- The window's mixed addition, with its products inline. -/
def maddFor (C : VG.Impl.Ecdsa.AArch64.Cfg) : Prog isa :=
  let k := config C
  P521.madd k.M k.S k.R k.E k.D

/-- What the window has twice. -/
def calls : WinCfg.Calls := ⟨some "vg_p521_window_add", some ⟨"vg_p521_add_mod_p", "vg_p521_sub_mod_p"⟩, some "vg_p521_window_entry",
  some ⟨"vg_p521_window_load", "vg_p521_window_store"⟩⟩

def coreFor (C : VG.Impl.Ecdsa.AArch64.Cfg) : Prog isa :=
  .seq (prepFor C) (WinCfg.windowJ (config C) (Cfg.invJ C) (some (doubleFor C)) (some (maddFor C)) none calls)

abbrev core := coreFor c

def multiply : Prog isa := .seq (.block maskK) core

def code : Prog isa := Cfg.exchangeWith c multiply

end VG.Impl.Ecdh.AArch64.P521Window
