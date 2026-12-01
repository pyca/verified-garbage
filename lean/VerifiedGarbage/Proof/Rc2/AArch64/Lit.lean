module

public import VerifiedGarbage.Proof.Rc2.PiLit
public import VerifiedGarbage.Impl.Rc2.AArch64.Block
public import VerifiedGarbage.Impl.Rc2.AArch64.ExpandKey
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Rc2.PiLit
meta import VerifiedGarbage.Impl.Rc2.AArch64.Block
meta import VerifiedGarbage.Impl.Rc2.AArch64.ExpandKey
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-! # Literal RC2 programs for kernel-evaluated checks -/

@[expose] public section

namespace VG.Impl.Rc2.AArch64

open VG.AArch64 VG.Impl.Tbl.AArch64

/-- `loadPi`, reading PITABLE from its packed table (`Rc2.piTable_getD`). -/
def loadPiLit : List Instr := loadTable (fun k => BitVec.ofNat 8 (VG.Rc2.piNat k))

materialize_value loadPiLit

/-- `loadPi`'s literal: the one of `loadPiLit`, rather than look PITABLE up in
the specification's vector. -/
noncomputable abbrev loadPi.lit : List Instr := loadPiLit.lit

theorem loadPi.lit_eq : loadPi = loadPi.lit :=
  Eq.trans (b := loadPiLit) (congrArg loadTable (funext VG.Rc2.piTable_getD)) loadPiLit.lit_eq

end VG.Impl.Rc2.AArch64

namespace VG

materialize_code Impl.Rc2.AArch64.encryptBlock
materialize_code Impl.Rc2.AArch64.decryptBlock
materialize_code Impl.Rc2.AArch64.expandKey

end VG
