module

public import VerifiedGarbage.Impl.Frame.X86_64.Named
public import VerifiedGarbage.Impl.Xdh.X86_64

/-!
# X25519's internal functions with frame records, on x86-64

The functions that X25519's exported functions call, at any depth, each of
which saves a frame record as emitted (`record`), so that a profiler that
follows the frame pointer from one of them finds every function that led to
it. Ed25519 calls some of them too, and so its functions are emitted with
these records as well: a function has one body, whoever calls it.
-/

@[expose] public section

namespace VG.Impl.X25519.X86_64

open VG.X86_64

/-- The functions that X25519's functions call, at any depth. -/
def recordNames : List String :=
  ["vg_x25519", "vg_x25519_adx", "vg_x25519_ifma", "vg_gf25519_r64_invert", "vg_gf25519_divsteps14",
    "vg_ed25519_comb_ifma", "vg_ed25519_r64_double_ext", "vg_ed25519_r64_double_ext_adx",
    "vg_ed25519_r64_add_affine_ext", "vg_ed25519_r64_add_affine_ext_adx"]

/-- `c`, in which each of `recordNames` that it calls saves a frame record,
up to `d` nested in one another. -/
def record (d : Nat) (c : Prog isa) : Prog isa := Impl.Frame.X86_64.recordNamed recordNames d c

end VG.Impl.X25519.X86_64

namespace VG.Impl.X25519.X86_64.Fn

open VG.X86_64

/-- `vg_x25519_exchange` calling the scalar multiplication `callee`, by `name`,
as emitted: its code, then its cleanup, in a frame with a record, the
functions it calls saving theirs. -/
def exchange (name : String) (callee : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.framed (record 3 (Impl.Xdh.X86_64.Fn.exchange.body name callee 32))

/-- `Fn.exchange` for a `callee` with EVEX instructions, clearing `zmm16`–`zmm31` too. -/
def exchangeEvex (name : String) (callee : Prog isa) : Prog isa :=
  Impl.Frame.X86_64.framed (record 3 (Impl.Xdh.X86_64.Fn.exchangeEvex.body name callee 32))

end VG.Impl.X25519.X86_64.Fn
