module

public import VerifiedGarbage.Impl.AesGcm.PPC64LE.SealSplit
public import VerifiedGarbage.Proof.Framework.PPC64LE.Spill
public import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset

-- separate module: entry argument conversion and the source cache are shared by seal proofs.
/-! # The source-prefix seal entry -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.SealSplit.Prelude
open VG VG.PPC64LE
open VG.Impl.AesGcm.PPC64LE.SealSplit (sourceSaved)


def savedState (s : State) : State :=
  {s with mem := Spill.saveMem s.mem (s.gpr .r11) s.gpr sourceSaved}


theorem save_ok (s : State)
    (hw : ∀ p ∈ sourceSaved, InRegions s.wr (s.gpr .r11+BitVec.ofNat 64 p.2) 8) :
    WP isa (.block (sourceSaved.map (fun (r,o) => Instr.store .d r .r11 o))) s (· = savedState s) := by
  change WP isa (.block (Spill.saveCode .r11 sourceSaved)) s _
  rw [← List.append_nil (Spill.saveCode .r11 sourceSaved)]
  exact Spill.save_ok (by decide) (by decide) hw (WP.block_nil rfl)


end VG.Proof.AesGcm.PPC64LE.SealSplit.Prelude
