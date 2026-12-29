module

public import VerifiedGarbage.Impl.P256.HCombW
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWMadd
public import VerifiedGarbage.Proof.Weierstrass.AArch64.P256Literals
import VerifiedGarbage.Proof.EcKey.AArch64.Lit
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lit
import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Impl.P256.HCombW
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWMadd
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P256Literals
meta import VerifiedGarbage.Proof.EcKey.AArch64.Lit
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Lit
meta import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot

/-! The comb that signing and public keys share is checked once, and their
literals read it.

The comb's forwarded mixed addition is the optimizer's output, which `Forward.HCombWMadd` already
has as a literal: the comb's literal is its code with that, by rewriting, rather than the kernel
running the optimizer again. `materialize_code` reads a literal only of what has one under its own
name (`mixed.lit`), so that is stated here, from the optimizer's. -/

@[expose] public section

namespace VG.Impl.P256.HCombW
open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- The comb's mixed addition is its field program's code. -/
theorem program_mixed : program K.M (maddZIP K.S K.A K.E K.zzz) = .block mixed := by
  rw [program, ite_eq_left ⟨rfl, rfl⟩]
  rfl

theorem mixed_lit : mixed = VG.Proof.Weierstrass.AArch64.Forward.HCombWMadd.rightCode.lit := VG.Proof.Weierstrass.AArch64.Forward.HCombWMadd.optimized_lit

/-- The comb's mixed addition's literal, the optimizer's (`Forward.HCombWMadd`):
the literals of the code with it read it, rather than run the optimizer. -/
noncomputable abbrev mixed.lit : List Instr := VG.Proof.Weierstrass.AArch64.Forward.HCombWMadd.rightCode.lit
theorem mixed.lit_eq : mixed = mixed.lit := mixed_lit

-- The comb, which signing and public keys both call, is evaluated once.
materialize_code combBody
materialize_code comb
materialize_code sign
materialize_code publicKey

end VG.Impl.P256.HCombW
