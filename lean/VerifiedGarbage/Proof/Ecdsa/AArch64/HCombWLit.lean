module

public import VerifiedGarbage.Impl.P256.HCombW
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWMadd
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWDbl
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWZtoh
public import VerifiedGarbage.Proof.Weierstrass.AArch64.P256Literals
import VerifiedGarbage.Proof.EcKey.AArch64.Lit
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lit
import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Impl.P256.HCombW
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWMadd
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWDbl
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWZtoh
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P256Literals
meta import VerifiedGarbage.Proof.EcKey.AArch64.Lit
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Lit
meta import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot

/-! The comb that signing and public keys share is checked once, and their
literals read it.

The comb's forwarded field programs (`HCombW.program`) are the optimizer's
output, which `Forward.HCombWMadd`, `Forward.HCombWDbl` and `Forward.HCombWZtoh`
already have as literals: the comb's literal is its code with those, by
rewriting, rather than the kernel running the optimizer again.
`materialize_code` reads a literal only of what has one under its own name
(`mixed.lit`, and `HCombW.program.lit` for the function `CombLW.comb` is
given), so those are stated here, from the optimizer's. -/

@[expose] public section

namespace VG.Impl.P256.HCombW
open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

private theorem program_eq (k : Kind) :
    program K.M (operations k) = .block (VG.Proof.Weierstrass.AArch64.Forward.HCombW.optimized k) := by
  rw [program, ite_eq_left ⟨rfl, List.mem_map.mpr ⟨k, by cases k <;> decide, rfl⟩⟩]
  rfl

/-- The comb's mixed addition is its field program's code. -/
theorem program_mixed : program K.M (maddZIP K.S K.A K.E K.zzz) = .block mixed :=
  program_eq .madd

theorem mixed_lit : mixed = VG.Proof.Weierstrass.AArch64.Forward.HCombWMadd.rightCode.lit := VG.Proof.Weierstrass.AArch64.Forward.HCombWMadd.optimized_lit

/-- The comb's mixed addition's literal, the optimizer's (`Forward.HCombWMadd`):
the literals of the code with it read it, rather than run the optimizer. -/
noncomputable abbrev mixed.lit : List Instr := VG.Proof.Weierstrass.AArch64.Forward.HCombWMadd.rightCode.lit
theorem mixed.lit_eq : mixed = mixed.lit := mixed_lit

/-- The comb's field programs with the optimizer's literals, which a literal
of the comb reads, rather than run the optimizer. -/
noncomputable def program.lit (M : VG.Impl.Mont.Mod) (ops : List FOp) : Prog isa :=
  if M = K.M ∧ ops = operations .madd then .block VG.Proof.Weierstrass.AArch64.Forward.HCombWMadd.rightCode.lit
  else if M = K.M ∧ ops = operations .dbl then .block VG.Proof.Weierstrass.AArch64.Forward.HCombWDbl.rightCode.lit
  else if M = K.M ∧ ops = operations .ztoh then .block VG.Proof.Weierstrass.AArch64.Forward.HCombWZtoh.rightCode.lit
  else fprogB M ops

theorem program.lit_eq : program = program.lit := by
  funext M ops
  unfold program.lit
  split
  · next h =>
    obtain ⟨rfl, rfl⟩ := h
    exact (program_eq .madd).trans (congrArg _ VG.Proof.Weierstrass.AArch64.Forward.HCombWMadd.optimized_lit)
  · next h1 =>
    split
    · next h =>
      obtain ⟨rfl, rfl⟩ := h
      exact (program_eq .dbl).trans (congrArg _ VG.Proof.Weierstrass.AArch64.Forward.HCombWDbl.optimized_lit)
    · next h2 =>
      split
      · next h =>
        obtain ⟨rfl, rfl⟩ := h
        exact (program_eq .ztoh).trans (congrArg _ VG.Proof.Weierstrass.AArch64.Forward.HCombWZtoh.optimized_lit)
      · next h3 =>
        rw [program, ite_eq_right]
        rintro ⟨rfl, hm⟩
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
        cases k
        · exact absurd ⟨rfl, rfl⟩ h1
        · exact absurd ⟨rfl, rfl⟩ h2
        · exact absurd ⟨rfl, rfl⟩ h3

-- The comb, which signing and public keys both call, is evaluated once.
materialize_code combBody
materialize_code comb
materialize_code sign
materialize_code publicKey

end VG.Impl.P256.HCombW
