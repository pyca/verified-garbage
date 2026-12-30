module

public import VerifiedGarbage.Impl.Ecdsa.Arm
public import VerifiedGarbage.Impl.ICall.ArmFrame
public import VerifiedGarbage.Impl.Weierstrass.Arm.Mont

/-!
# One body for a curve's variants on 32-bit ARM

The functions of a curve with and without `umaal` differ only in the field operations they call. `Cfg.shared` calls one
body for both, `name`, which calls those by their addresses, from a frame that holds them (`Impl.Arm.slotFrame`). The
other functions that the body calls (point arithmetic, scalar multiplication) call the field operations by the
same slots, so they are the same code for both variants too, and lose the variant's suffix (`Cfg.sharedName`).
So every function of a curve has each operation's address in the same slot.
-/

@[expose] public section

namespace VG.Impl.Ecdsa.Arm.Cfg

open VG.Arm VG.Impl.Arm
open VG.Impl.Weierstrass.Arm.Mont (mulName addName subName)

/-- The operations modulo `S`, by the names they have for `c`. -/
def modFns (c : Cfg) (S : Impl.Weierstrass.Mont.Modulus) : List String :=
  [mulName c.umaal S, addName c.umaal S, subName c.umaal S]

/-- The operations modulo `p`. -/
def fieldFns (c : Cfg) : List String := c.modFns c.SP

/-- The operations that a fixed base comb calls which recodes its scalar modulo `n`: modulo `p`, and the product
modulo `n`. -/
def combFns (c : Cfg) : List String := c.fieldFns ++ [mulName c.umaal c.SN]

/-- The operations that a verification calls: modulo `p`, and the product and the difference modulo `n`. -/
def verifyFns (c : Cfg) : List String := c.fieldFns ++ [mulName c.umaal c.SN, subName c.umaal c.SN]

/-- The operations that a signature calls: modulo `p`, and the product and the sum modulo `n`. -/
def signFns (c : Cfg) : List String := c.fieldFns ++ [mulName c.umaal c.SN, addName c.umaal c.SN]

/-- The operations modulo `p`, and modulo `n`. -/
def allFns (c : Cfg) : List String := c.modFns c.SP ++ c.modFns c.SN

/-- The name in a shared body of the function `n`: without the variant's suffix, but for the field operations. -/
def sharedName (c : Cfg) (n : String) : String :=
  if n ∈ c.allFns then n else if n.endsWith "_umaal" then (n.dropEnd "_umaal".length).toString else n

/-- The call of the shared body `name` of the variants of `body`, which has `m` stack argument slots, from a frame of
`F` bytes that holds the addresses of the field operations `fns` from `sp + 8`. -/
def shared (c : Cfg) (F m : Nat) (fns : List String) (name : String) (body : Prog isa) : Prog isa :=
  slotFrame F m (slotsFrom 8 fns) name (Code.renameCalls c.sharedName body)

end VG.Impl.Ecdsa.Arm.Cfg
