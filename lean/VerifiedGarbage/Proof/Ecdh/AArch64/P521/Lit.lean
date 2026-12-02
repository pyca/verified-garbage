module

public import VerifiedGarbage.Impl.Ecdh.P521.AArch64
public import VerifiedGarbage.Proof.Weierstrass.AArch64.P521Literals
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.Ecdh.P521.AArch64
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.P521Literals
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# ECDH over P-521 on AArch64: the code as a literal

The field arithmetic is unrolled, so the kernel would build the instructions
again in every check that evaluates the code (constant time, properties of
every instruction): the literal of the code (`materialize_code`,
`Proof/Framework/Lit.lean`) is checked once here instead.
-/

@[expose] public section

namespace VG

materialize_code windowDouble := Impl.Ecdh.AArch64.P521Window.doubleBodyFor Impl.Ecdsa.AArch64.p521
materialize_code p521WindowAddLin := Impl.Weierstrass.AArch64.WinCfg.addLin Impl.Ecdh.AArch64.P521Window.cfg ⟨"vg_p521_add_mod_p", "vg_p521_sub_mod_p"⟩
materialize_code p521WindowAdd := Impl.Weierstrass.AArch64.WinCfg.addBody Impl.Ecdh.AArch64.P521Window.cfg (some ⟨"vg_p521_add_mod_p", "vg_p521_sub_mod_p"⟩)
materialize_code p521WindowEntry := Impl.Weierstrass.AArch64.WinCfg.entryBody Impl.Ecdh.AArch64.P521Window.cfg none
materialize_code Impl.Ecdh.AArch64.exchangeP521

end VG
