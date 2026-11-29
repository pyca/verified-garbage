module

public import VerifiedGarbage.Impl.Camellia.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Camellia.X86_64.FbFinalLit
public import VerifiedGarbage.Proof.Camellia.X86_64.Lit
import VerifiedGarbage.Proof.Camellia.X86_64.ModesLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.Camellia.X86_64.Shared
meta import VerifiedGarbage.Proof.Camellia.X86_64.FbFinalLit
meta import VerifiedGarbage.Proof.Camellia.X86_64.Lit
meta import VerifiedGarbage.Proof.Camellia.X86_64.ModesLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-! # Camellia calling its shared parts, as literals, and its inlined forms -/

@[expose] public section

namespace VG

materialize_code Impl.Camellia.X86_64.Shared.cbcEncryptChained
materialize_code Impl.Camellia.X86_64.Shared.cbcDecryptChained
materialize_code Impl.Camellia.X86_64.Shared.ctr
materialize_code Impl.Camellia.X86_64.Shared.ofb
materialize_code Impl.Camellia.X86_64.Shared.cfbEncrypt
materialize_code Impl.Camellia.X86_64.Shared.cfbDecrypt
materialize_code Impl.Camellia.X86_64.Shared.cfbEncryptFinal
materialize_code Impl.Camellia.X86_64.Shared.cfbDecryptFinal
materialize_code Impl.Camellia.X86_64.Shared.ofbFinal

end VG

namespace VG.Proof.Camellia.X86_64.Shared

open VG VG.X86_64 VG.Impl.Camellia.X86_64

materialize_code ecbEncryptCode := Impl.Camellia.X86_64.Shared.ecb .encrypt
materialize_code ecbDecryptCode := Impl.Camellia.X86_64.Shared.ecb .decrypt

theorem ecb_inlineAll (d : Dir) : (Shared.ecb d).inlineAll = (ecb d).inlineAll := by cases d <;> kernel_rfl

theorem cbcEncryptChained_inlineAll : Shared.cbcEncryptChained.inlineAll = cbcEncryptChained.inlineAll := by kernel_rfl

theorem cbcDecryptChained_inlineAll : Shared.cbcDecryptChained.inlineAll = cbcDecryptChained.inlineAll := by kernel_rfl

theorem ctr_inlineAll : Shared.ctr.inlineAll = ctr.inlineAll := by kernel_rfl

theorem ofb_inlineAll : Shared.ofb.inlineAll = ofb.inlineAll := by kernel_rfl

theorem cfbEncrypt_inlineAll : Shared.cfbEncrypt.inlineAll = cfbEncrypt.inlineAll := by kernel_rfl

theorem cfbDecrypt_inlineAll : Shared.cfbDecrypt.inlineAll = cfbDecrypt.inlineAll := by kernel_rfl

theorem cfbEncryptFinal_inlineAll : Shared.cfbEncryptFinal.inlineAll = cfbEncryptFinal.inlineAll := by kernel_rfl

theorem cfbDecryptFinal_inlineAll : Shared.cfbDecryptFinal.inlineAll = cfbDecryptFinal.inlineAll := by kernel_rfl

theorem ofbFinal_inlineAll : Shared.ofbFinal.inlineAll = ofbFinal.inlineAll := by kernel_rfl

end VG.Proof.Camellia.X86_64.Shared
