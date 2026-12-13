module

public import VerifiedGarbage.Impl.Ed25519.Arm.Packed
public import VerifiedGarbage.Impl.Ed25519.Arm.Word

/-! Fixed workspace addresses for the packed verification points. -/

@[expose] public section

namespace VG.Impl.Ed25519.Arm
open VG.Arm

def scratchAddr (o : Nat) : List Instr :=
  [.movw .r12 (BitVec.ofNat 16 o), .dp .add .r12 .r0 (.reg .r12)]
def pointTableWrite (o : Nat) : List Instr := scratchAddr o ++ pointToTable
def pointTableRead (o : Nat) : List Instr := scratchAddr o ++ pointFromTable

/-- `vg_ed25519_r16_point_from_table`: the packed entry at `r1` unpacked into slots 0–3
(`pointFromTable`, from `r12`). A call changes `r12`, so the address comes in `r1`. -/
def fromTableFn : Prog isa := .block (.mov .r12 (.reg .r1) :: pointFromTable)

/-- `vg_ed25519_r16_point_to_table`: slots 0–3 packed into the entry at `r1` (`pointToTable`,
from `r12`). -/
def toTableFn : Prog isa := .block (.mov .r12 (.reg .r1) :: pointToTable)

/-- A call of `vg_ed25519_r16_point_from_table` for the entry at `r12`. -/
def fromTableCall : Prog isa :=
  .seq (.block [.mov .r1 (.reg .r12)]) (.call "vg_ed25519_r16_point_from_table" fromTableFn)

/-- A call of `vg_ed25519_r16_point_to_table` for the entry at `r12`. -/
def toTableCall : Prog isa :=
  .seq (.block [.mov .r1 (.reg .r12)]) (.call "vg_ed25519_r16_point_to_table" toTableFn)

/-- `pointTableWrite` by a call. -/
def pointTableWriteC (o : Nat) : Prog isa := .seq (.block (scratchAddr o)) toTableCall

/-- `pointTableRead` by a call. -/
def pointTableReadC (o : Nat) : Prog isa := .seq (.block (scratchAddr o)) fromTableCall

end VG.Impl.Ed25519.Arm
