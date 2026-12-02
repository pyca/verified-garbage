module

public import VerifiedGarbage.Impl.P256.Booth
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.CombMixed
public import VerifiedGarbage.Proof.Weierstrass.AArch64.P256Literals
import VerifiedGarbage.Proof.EcKey.AArch64.Lit
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lit
import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Impl.P256.Booth
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.CombMixed
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P256Literals
meta import VerifiedGarbage.Proof.EcKey.AArch64.Lit
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Lit
meta import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot

/-! The comb that signing and public keys share is checked once, and their
literals read it.

The comb's forwarded mixed addition (`CombArithmetic.program`) is the
optimizer's output, which `Forward.CombMixed` already has as a literal: the
comb's literal is its code with that, by rewriting, rather than the kernel
running the optimizer again. `materialize_code` reads a literal only of what
has one under its own name (`mixed.lit`), so that is stated here, from the
optimizer's. -/

@[expose] public section

namespace VG.Impl.P256.Booth
open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

private theorem program_eq (k : CombArithmetic.Kind) :
    CombArithmetic.program CombArithmetic.K.M (CombArithmetic.operations k) =
      .block (VG.Proof.Weierstrass.AArch64.Forward.CombArithmetic.optimized k) := by
  rw [CombArithmetic.program,
    ite_eq_left ⟨rfl, List.mem_map.mpr ⟨k, by cases k <;> decide, rfl⟩⟩]
  rfl

/-- The comb's mixed addition is its field program's code. -/
theorem program_mixed : CombArithmetic.program CombArithmetic.K.M
    (maddJ CombArithmetic.K.S CombArithmetic.K.A CombArithmetic.K.E CombArithmetic.K.D) = .block mixed :=
  program_eq .mixed

theorem mixed_lit : mixed = VG.Proof.Weierstrass.AArch64.Forward.CombMixed.rightCode.lit :=
  VG.Proof.Weierstrass.AArch64.Forward.CombMixed.optimized_lit

/-- The comb's mixed addition's literal, the optimizer's (`Forward.CombMixed`):
the literals of the code with it read it, rather than run the optimizer. -/
noncomputable abbrev mixed.lit : List Instr :=
  VG.Proof.Weierstrass.AArch64.Forward.CombMixed.rightCode.lit
theorem mixed.lit_eq : mixed = mixed.lit := mixed_lit

-- The comb, which signing and public keys both call, is evaluated once.
materialize_code combBody
materialize_code comb
materialize_code sign
materialize_code publicKey

end VG.Impl.P256.Booth
