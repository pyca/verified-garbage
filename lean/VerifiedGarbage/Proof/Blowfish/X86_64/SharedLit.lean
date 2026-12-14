module

public import VerifiedGarbage.Impl.Blowfish.X86_64.Shared
import VerifiedGarbage.Proof.Blowfish.X86_64.FbFinalLit
import VerifiedGarbage.Proof.Blowfish.X86_64.Lit
import VerifiedGarbage.Proof.Blowfish.X86_64.ModesLit
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.Blowfish.X86_64.Shared
meta import VerifiedGarbage.Proof.Blowfish.X86_64.FbFinalLit
meta import VerifiedGarbage.Proof.Blowfish.X86_64.Lit
meta import VerifiedGarbage.Proof.Blowfish.X86_64.ModesLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-! # Blowfish's ECB functions and modes calling the code they share, as literals, and their inlined forms, and key expansion's -/

@[expose] public section

namespace VG

materialize_code Impl.Blowfish.X86_64.Shared.ecbEncrypt
materialize_code Impl.Blowfish.X86_64.Shared.ecbDecrypt
materialize_code Impl.Blowfish.X86_64.Shared.cbcEncryptChained
materialize_code Impl.Blowfish.X86_64.Shared.cbcDecryptChained
materialize_code Impl.Blowfish.X86_64.Shared.ofb
materialize_code Impl.Blowfish.X86_64.Shared.cfbEncrypt
materialize_code Impl.Blowfish.X86_64.Shared.cfbDecrypt
materialize_code Impl.Blowfish.X86_64.Shared.cfbEncryptFinal
materialize_code Impl.Blowfish.X86_64.Shared.cfbDecryptFinal
materialize_code Impl.Blowfish.X86_64.Shared.ofbFinal
materialize_code Impl.Blowfish.X86_64.Shared.keyCrypt
materialize_code Impl.Blowfish.X86_64.Shared.encryptP
materialize_code Impl.Blowfish.X86_64.Shared.encryptS
materialize_code Impl.Blowfish.X86_64.encryptP
materialize_code Impl.Blowfish.X86_64.encryptS
materialize_code Impl.Blowfish.X86_64.keyP

end VG

namespace VG.Proof.Blowfish.X86_64.Shared

open VG VG.X86_64 VG.Impl.Blowfish.X86_64

theorem ecbEncrypt_inlineAll : Shared.ecbEncrypt.inlineAll = encrypt.inlineAll := by kernel_rfl

theorem ecbDecrypt_inlineAll : Shared.ecbDecrypt.inlineAll = decrypt.inlineAll := by kernel_rfl

theorem cbcEncryptChained_inlineAll : Shared.cbcEncryptChained.inlineAll = cbcEncryptChained.inlineAll := by kernel_rfl

theorem cbcDecryptChained_inlineAll : Shared.cbcDecryptChained.inlineAll = cbcDecryptChained.inlineAll := by kernel_rfl

theorem ofb_inlineAll : Shared.ofb.inlineAll = ofb.inlineAll := by kernel_rfl

theorem cfbEncrypt_inlineAll : Shared.cfbEncrypt.inlineAll = cfbEncrypt.inlineAll := by kernel_rfl

theorem cfbDecrypt_inlineAll : Shared.cfbDecrypt.inlineAll = cfbDecrypt.inlineAll := by kernel_rfl

theorem cfbEncryptFinal_inlineAll : Shared.cfbEncryptFinal.inlineAll = cfbEncryptFinal.inlineAll := by kernel_rfl

theorem cfbDecryptFinal_inlineAll : Shared.cfbDecryptFinal.inlineAll = cfbDecryptFinal.inlineAll := by kernel_rfl

theorem ofbFinal_inlineAll : Shared.ofbFinal.inlineAll = ofbFinal.inlineAll := by kernel_rfl

theorem expandKey_inlineAll : Shared.expandKey.inlineAll = expandKey.inlineAll := by kernel_rfl

end VG.Proof.Blowfish.X86_64.Shared
