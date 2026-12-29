module

public import VerifiedGarbage.Impl.P256.HCombW
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWMadd
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWDbl
public import VerifiedGarbage.Proof.Weierstrass.AArch64.P256Literals
import VerifiedGarbage.Proof.EcKey.AArch64.Lit
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.P256.HCombW
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWMadd
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.HCombWDbl
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P256Literals
meta import VerifiedGarbage.Proof.EcKey.AArch64.Lit
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint

/-! The comb that signing and public keys share is checked once, and their
literals read it. -/

@[expose] public section

namespace VG.Impl.P256.HCombW
open VG VG.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

private theorem arP256_eq (k : Kind) :
    arP256 K.M (operations k) = .block (VG.Proof.Weierstrass.AArch64.Forward.HCombW.optimized k) := by
  rw [arP256, ite_eq_left ⟨rfl, List.mem_map.mpr ⟨k, by cases k <;> decide, rfl⟩⟩]
  rfl

/-- The comb's field programs with the optimizer's literals, which a literal
of the comb reads, rather than run the optimizer. -/
noncomputable def arP256.lit (M : VG.Impl.Mont.Mod) (ops : List FOp) : Prog isa :=
  if M = K.M ∧ ops = operations .madd then .block VG.Proof.Weierstrass.AArch64.Forward.HCombWMadd.rightCode.lit
  else if M = K.M ∧ ops = operations .dbl then .block VG.Proof.Weierstrass.AArch64.Forward.HCombWDbl.rightCode.lit
  else fprogL (VG.Impl.Weierstrass.AArch64.Mont.regsName combCfg.n combCfg.C.p) M ops .v29 0

theorem arP256.lit_eq : arP256 = arP256.lit := by
  funext M ops
  unfold arP256.lit
  split
  · next h =>
    obtain ⟨rfl, rfl⟩ := h
    exact (arP256_eq .madd).trans (congrArg _ VG.Proof.Weierstrass.AArch64.Forward.HCombWMadd.optimized_lit)
  · next h1 =>
    split
    · next h =>
      obtain ⟨rfl, rfl⟩ := h
      exact (arP256_eq .dbl).trans (congrArg _ VG.Proof.Weierstrass.AArch64.Forward.HCombWDbl.optimized_lit)
    · next h2 =>
      rw [arP256, ite_eq_right]
      rintro ⟨rfl, hm⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
      cases k
      · exact absurd ⟨rfl, rfl⟩ h1
      · exact absurd ⟨rfl, rfl⟩ h2

-- The comb, which signing and public keys both call, is evaluated once.
materialize_code combBody
materialize_code comb
materialize_code sign
materialize_code publicKey

end VG.Impl.P256.HCombW
