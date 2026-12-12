module

public import VerifiedGarbage.Impl.Scrub.Arm
public import VerifiedGarbage.Impl.Ffdh.Arm.Init
public import VerifiedGarbage.Impl.ICall.ArmSlots

/-!
# FFDH's functions on ARMv7, as emitted

Each is its body, then its cleanup (`Impl.Scrub.Arm`): the registers a
callee may change set to constants, but the 32-bit result, and, for code
with frames, the bytes of stack its contract reserves zeroed first. The
initializations have no frames (`scrub`). A function generic over an
implementation takes its body, the code its proof is about, as an argument.
One generic over the RSA Montgomery product is a wrapper (`shared`) around
a body that is the same code for every product: it calls the product and its
doubling by the addresses the wrapper leaves it in stack slots.
`Proof/Ffdh/Arm/Scrub.lean` states that each returns without secret residue.
-/

@[expose] public section

namespace VG.Impl.Ffdh.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm

/-- `vg_ffdh_key_generation_init`. -/
def keyInit : Prog isa := scrub 32 KeyGeneration.init

/-- `vg_ffdh_parameter_generation_init`. -/
def parameterInit : Prog isa := scrub 32 Generation.init

/-- `vg_ffdh_check_domain`, of the code `c` of a function generic over the
RSA Montgomery product, whose frames use at most the 176 bytes of stack its
contract reserves. -/
def checkDomain (c : Prog isa) : Prog isa := scrubAll 32 176 c

/-- The code `c`, which calls the functions `fns`, as a body named `bodyN`
that calls them by the addresses a wrapper leaves it in stack slots, above
the `k` words of stack arguments it copies (`Impl.Arm.slotWrap`): the body
is the same code for every implementation of `fns`. -/
def shared (k : Nat) (fns : List String) (bodyN : String) (c : Prog isa) : Prog isa :=
  Impl.Arm.slotWrap k fns bodyN (Impl.Arm.Code.viaSlotsAt (Impl.Arm.wrapSlots k fns) c)

/-- `vg_ffdh_check_private`, of the code `c` of a function generic over the
RSA Montgomery product, which calls the functions `fns` (the product and its
doubling): a body shared by every product, whose frames use at most 176
bytes, in a wrapper whose frames take 40 more, which its contract reserves. -/
def checkPrivate (fns : List String) (c : Prog isa) : Prog isa :=
  scrubAll 32 216 (shared 5 fns "vg_ffdh_check_private_body" c)

/-- `vg_ffdh_check_public`, of its code `c`, as `checkPrivate`, with a
wrapper whose frames take 32 bytes more than its body's 176. -/
def checkPublic (fns : List String) (c : Prog isa) : Prog isa :=
  scrubAll 32 208 (shared 3 fns "vg_ffdh_check_public_body" c)

/-- `vg_ffdh_derive_public`, of its code `c`, as `checkPrivate`. -/
def derivePublic (fns : List String) (c : Prog isa) : Prog isa :=
  scrubAll 32 216 (shared 5 fns "vg_ffdh_derive_public_body" c)

/-- `vg_ffdh_exchange`, of its code `c`, as `checkPrivate`, with a wrapper
whose frames take 48 bytes more than its body's 176. -/
def exchange (fns : List String) (c : Prog isa) : Prog isa :=
  scrubAll 32 224 (shared 7 fns "vg_ffdh_exchange_body" c)

/-- `vg_ffdh_generate_key_precompute`, of its code `c`, as `checkDomain`. -/
def generationPrecompute (c : Prog isa) : Prog isa := scrubAll 32 176 c

/-- `vg_ffdh_generate_key_search_cached`, of its code `c`, whose frames, and
those of the key-generation attempt it calls, use at most the 240 bytes of
stack its contract reserves. -/
def cachedKeySearch (c : Prog isa) : Prog isa := scrubAll 32 240 c

/-- `vg_ffdh_generate_parameters`, of its code `c`, whose frames, and those of
the candidate it calls, use at most the 280 bytes of stack its contract
reserves. -/
def sievedParameterSearch (c : Prog isa) : Prog isa := scrubAll 32 280 c

end VG.Impl.Ffdh.Arm.Fn
