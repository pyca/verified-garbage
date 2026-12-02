module

public import VerifiedGarbage.Impl.Ecdh.P384.AArch64
public import VerifiedGarbage.Proof.Weierstrass.AArch64.P384Literals
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Ecdh.P384.AArch64
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P384Literals
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# ECDH over P-384 on AArch64: the code as a literal

The field arithmetic is unrolled, so the kernel would build the instructions
again in every check that evaluates the code (constant time, properties of
every instruction): the literal of the code (`materialize_code`,
`Proof/Framework/Lit.lean`) is checked once here instead.
-/

@[expose] public section

namespace VG

materialize_code p384WindowAddLin := Impl.Weierstrass.AArch64.WinCfg.addLin Impl.P384.EcdhDouble.K ⟨"vg_p384_add_mod_p", "vg_p384_sub_mod_p"⟩
materialize_code p384WindowAdd := Impl.Weierstrass.AArch64.WinCfg.addBody Impl.P384.EcdhDouble.K (some ⟨"vg_p384_add_mod_p", "vg_p384_sub_mod_p"⟩)
materialize_code p384WindowEntry := Impl.Weierstrass.AArch64.WinCfg.entryBody Impl.P384.EcdhDouble.K (some Impl.P384.EcdhSelect.sel)
materialize_code Impl.Ecdh.AArch64.exchangeP384

end VG
