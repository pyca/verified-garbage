module

public import VerifiedGarbage.Impl.Dsa.Arm.Context

/-! # DSA's exponentiation as a function on 32-bit ARM

`vg_dsa_pow_{n}_{e}` (`Proof/Dsa/ModPowContract.lean`) sets up the context of the
modulus in slot 0 of the working space and raises the base in slot 8 to the
exponent of `e` words in slot 11, into slot 9 (`Context.call`,
`exponentiateP`): the table of the base's powers and `R mod m`, which do not
depend on the exponent, are `vg_dsa_pow_table_{n}`'s (`callP`), and the
windows over the exponent its own. The working space is in `r0`, which it keeps in `r12`; it
saves `r4`–`r11` and `lr` in the header, from its byte 8 on, past `m'`, and
restores them on return.

A caller (`call`) keeps its working space's base, in `r12`, in `r11` across
the call, which leaves unknown values in `r12` and `lr` (`Arm.call`).
-/

@[expose] public section
namespace VG.Impl.Dsa.Arm.Pow
open VG VG.Arm VG.Impl.Mont.Arm VG.Impl.Mont.Arm.Dynamic

variable (umaal : Bool)

/-- The registers the function saves. -/
def savedRegs : List Reg := [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .lr]

/-- Each saved register and its offset in the header, from its byte 8 on, past `m'`. -/
def slots : List (Reg × Nat) := savedRegs.zipIdx.map fun (r, i) => (r, 8 + 4 * i)

def save : List Instr := .mov .r12 (.reg .r0) :: slots.map fun (r, o) => .str r .r12 o

def restore : List Instr := slots.map fun (r, o) => .ldr r .r12 o

/-! ### `vg_dsa_pow_table_{n}`: what every exponent's power shares

The table of the base's powers (`table`) and `R mod m` in slot 9, from the context its caller set
up. Its working space is in `r0`, kept in `r12`. The header's saves are its caller's, so it saves
`r11` in the header past them, at byte 44, and `r4`–`r10` and `lr` in slot 28, which a single power
does not use, through `r0`. -/

/-- Each register saved in slot 28 and its offset there. -/
def slotsP : List (Reg × Nat) := Context.regs.zipIdx.map fun (r, i) => (r, 4 * i)

def saveP (n : Nat) : Prog isa :=
  .seq (.block [.mov .r12 (.reg .r0), .str .r11 .r12 44])
    (.block (ptr .r0 (base2S n) ++ slotsP.map fun (r, o) => .str r .r0 o))

def restoreP (n : Nat) : Prog isa :=
  .seq (.block (ptr .r0 (base2S n) ++ slotsP.map fun (r, o) => .ldr r .r0 o)) (.block [.ldr .r11 .r12 44])

def bodyP (n : Nat) : Prog isa :=
  .seq (saveP n) <| .seq (table umaal n) <|
  .seq (mul umaal (contextMod n) invO (accS n) (resS n) (rrS n) (oneS n)) (restoreP n)

def nameP (n : Nat) : String := s!"vg_dsa_pow_table_{n}" ++ suffix umaal

/-- A call: the working space `r12`, then `r12` back from `r11`. -/
def callP (n : Nat) : Prog isa :=
  .seq (.block [.mov .r11 (.reg .r12), .mov .r0 (.reg .r12)])
    (.seq (.call (nameP umaal n) (bodyP umaal n)) (.block [.mov .r12 (.reg .r11)]))

/-- `[resS] = [baseS]^[expS] mod m`, the exponent `e` words, with a public number of
iterations: the table and `R mod m` from `vg_dsa_pow_table_{n}`, then `8 e` windows. -/
def exponentiateP (n e : Nat) : Prog isa :=
  .seq (callP umaal n) <|
  .seq (.block [.movw .lr (BitVec.ofNat 16 (8 * e))]) <|
  .seq (.loop (windowStep umaal n e) .ne)
    (mul umaal (contextMod n) invO (accS n) (resS n) (resS n) (oneS n))

def body (n e : Nat) : Prog isa :=
  .seq (.block save) (.seq (Context.call umaal n) (.seq (exponentiateP umaal n e) (.block restore)))

/-- The function's own bytes: the header's first 64, and every slot but the
modulus's. -/
def scratch (n : Nat) : List (Nat × Nat) := [(0, 64), (slot n 1, contextBytes n - slot n 1)]

def layout (n e : Nat) : Impl.Dsa.ModPow.Layout where
  n := n
  e := e
  modulus := modS n
  base := baseS n
  exponent := expS n
  result := resS n
  scratch := scratch n
  size := contextBytes n

def name (n e : Nat) : String := s!"vg_dsa_pow_{(layout n e).n}_{(layout n e).e}" ++ suffix umaal

/-- A call: the working space `r12` and its length, then `r12` back from `r11`. -/
def call (n e : Nat) : Prog isa :=
  .seq (.block [.mov .r11 (.reg .r12), .mov .r0 (.reg .r12), .movw .r1 (BitVec.ofNat 16 (contextBytes n / 8))])
    (.seq (.call (name umaal n e) (body umaal n e)) (.block [.mov .r12 (.reg .r11)]))

/-! ## `vg_dsa_pow2_{n}_{e}`: the windows of a product of two powers

The windows of a product of two powers (`windows2`) over exponents of `e` words in slots 11 and 29, as many
as `r1` says, from the table and `R mod m` in slot 9: the part of the product of two powers that
does not depend on the exponents' length, which a caller with shorter exponents shifts to the top
of their words first (`preShift2`). Its working space is in `r0`, kept in `r12`; it saves `r4`–`r11`
and `lr` in the header as `vg_dsa_pow_{n}_{e}` does, and counts the windows in `lr`. -/

def body2 (n e : Nat) : Prog isa :=
  .seq (.block save) (.seq (.block [.mov .lr (.reg .r1)]) (.seq (windows2 umaal n e) (.block restore)))

def name2 (n e : Nat) : String := s!"vg_dsa_pow2_{n}_{e}" ++ suffix umaal

/-- A call of `k` windows: the working space `r12`, the count, then `r12` back from `r11`. -/
def call2 (n e k : Nat) : Prog isa :=
  .seq (.block [.mov .r11 (.reg .r12), .mov .r0 (.reg .r12), .movw .r1 (BitVec.ofNat 16 k)])
    (.seq (.call (name2 umaal n e) (body2 umaal n e)) (.block [.mov .r12 (.reg .r11)]))

/-! ## `vg_dsa_table2_{n}`: the table of a product of two powers

The table of the bases in slots 8 and 28 (`table2`) and `R mod m` in slot 9, from the context its
caller set up (`R² mod m` in slot 7, one in slot 6): what `vg_dsa_pow2_{n}_{e}` needs before its
windows. Its working space is in `r0`, kept in `r12`; it saves `r4`–`r11` and `lr` in the header as
`vg_dsa_pow_{n}_{e}` does. -/

def bodyT (n : Nat) : Prog isa :=
  .seq (.block save) <| .seq (table2 umaal n) <|
  .seq (mul umaal (contextMod n) invO (accS n) (resS n) (rrS n) (oneS n)) (.block restore)

def nameT (n : Nat) : String := s!"vg_dsa_table2_{n}" ++ suffix umaal

/-- A call: the working space `r12`, then `r12` back from `r11`. -/
def callT (n : Nat) : Prog isa :=
  .seq (.block [.mov .r11 (.reg .r12), .mov .r0 (.reg .r12)])
    (.seq (.call (nameT umaal n) (bodyT umaal n)) (.block [.mov .r12 (.reg .r11)]))

end VG.Impl.Dsa.Arm.Pow
