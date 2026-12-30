module

public import VerifiedGarbage.Impl.Camellia.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Framework.Merge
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

materialize_code Impl.Camellia.X86_64.Shared.cbcEncryptChainedCallCode := Impl.Camellia.X86_64.Shared.cbcEncryptChained Impl.Camellia.X86_64.Shared.callAs
materialize_code Impl.Camellia.X86_64.Shared.cbcEncryptChainedInlineCode := Impl.Camellia.X86_64.Shared.cbcEncryptChained Impl.Camellia.X86_64.Shared.inline
materialize_code Impl.Camellia.X86_64.Shared.cbcDecryptChainedCallCode := Impl.Camellia.X86_64.Shared.cbcDecryptChained Impl.Camellia.X86_64.Shared.callAs
materialize_code Impl.Camellia.X86_64.Shared.cbcDecryptChainedInlineCode := Impl.Camellia.X86_64.Shared.cbcDecryptChained Impl.Camellia.X86_64.Shared.inline
materialize_code Impl.Camellia.X86_64.Shared.ctrCallCode := Impl.Camellia.X86_64.Shared.ctr Impl.Camellia.X86_64.Shared.callAs
materialize_code Impl.Camellia.X86_64.Shared.ctrInlineCode := Impl.Camellia.X86_64.Shared.ctr Impl.Camellia.X86_64.Shared.inline
materialize_code Impl.Camellia.X86_64.Shared.ofbCallCode := Impl.Camellia.X86_64.Shared.ofb Impl.Camellia.X86_64.Shared.callAs
materialize_code Impl.Camellia.X86_64.Shared.ofbInlineCode := Impl.Camellia.X86_64.Shared.ofb Impl.Camellia.X86_64.Shared.inline
materialize_code Impl.Camellia.X86_64.Shared.cfbEncryptCallCode := Impl.Camellia.X86_64.Shared.cfbEncrypt Impl.Camellia.X86_64.Shared.callAs
materialize_code Impl.Camellia.X86_64.Shared.cfbEncryptInlineCode := Impl.Camellia.X86_64.Shared.cfbEncrypt Impl.Camellia.X86_64.Shared.inline
materialize_code Impl.Camellia.X86_64.Shared.cfbDecryptCallCode := Impl.Camellia.X86_64.Shared.cfbDecrypt Impl.Camellia.X86_64.Shared.callAs
materialize_code Impl.Camellia.X86_64.Shared.cfbDecryptInlineCode := Impl.Camellia.X86_64.Shared.cfbDecrypt Impl.Camellia.X86_64.Shared.inline
materialize_code Impl.Camellia.X86_64.Shared.cfbEncryptFinalCallCode := Impl.Camellia.X86_64.Shared.cfbEncryptFinal Impl.Camellia.X86_64.Shared.callAs
materialize_code Impl.Camellia.X86_64.Shared.cfbEncryptFinalInlineCode := Impl.Camellia.X86_64.Shared.cfbEncryptFinal Impl.Camellia.X86_64.Shared.inline
materialize_code Impl.Camellia.X86_64.Shared.cfbDecryptFinalCallCode := Impl.Camellia.X86_64.Shared.cfbDecryptFinal Impl.Camellia.X86_64.Shared.callAs
materialize_code Impl.Camellia.X86_64.Shared.cfbDecryptFinalInlineCode := Impl.Camellia.X86_64.Shared.cfbDecryptFinal Impl.Camellia.X86_64.Shared.inline
materialize_code Impl.Camellia.X86_64.Shared.ofbFinalCallCode := Impl.Camellia.X86_64.Shared.ofbFinal Impl.Camellia.X86_64.Shared.callAs
materialize_code Impl.Camellia.X86_64.Shared.ofbFinalInlineCode := Impl.Camellia.X86_64.Shared.ofbFinal Impl.Camellia.X86_64.Shared.inline

materialize_code Impl.Camellia.X86_64.Shared.expandKeyCallCode := Impl.Camellia.X86_64.Shared.expandKey Impl.Camellia.X86_64.Shared.callAs
materialize_code Impl.Camellia.X86_64.Shared.expandKeyInlineCode := Impl.Camellia.X86_64.Shared.expandKey Impl.Camellia.X86_64.Shared.inline

end VG

namespace VG.Proof.Camellia.X86_64.Shared

open VG VG.X86_64 VG.Impl.Camellia.X86_64

materialize_code ecbEncryptCode := Shared.ecb Shared.callAs .encrypt
materialize_code ecbEncryptInline := Shared.ecb Shared.inline .encrypt
materialize_code ecbDecryptCode := Shared.ecb Shared.callAs .decrypt
materialize_code ecbDecryptInline := Shared.ecb Shared.inline .decrypt

theorem ecb_merge (d : Dir) : (Shared.ecb Shared.inline d).merge = (ecb d).merge := by cases d <;> kernel_rfl

theorem ecb_inlineAll (d : Dir) :
    (Shared.ecb Shared.callAs d).inlineAll = (Shared.ecb Shared.inline d).inlineAll := by cases d <;> kernel_rfl

theorem cbcEncryptChained_merge : (Shared.cbcEncryptChained Shared.inline).merge = cbcEncryptChained.merge := by kernel_rfl

theorem cbcEncryptChained_inlineAll :
    (Shared.cbcEncryptChained Shared.callAs).inlineAll = (Shared.cbcEncryptChained Shared.inline).inlineAll := by kernel_rfl

theorem cbcDecryptChained_merge : (Shared.cbcDecryptChained Shared.inline).merge = cbcDecryptChained.merge := by kernel_rfl

theorem cbcDecryptChained_inlineAll :
    (Shared.cbcDecryptChained Shared.callAs).inlineAll = (Shared.cbcDecryptChained Shared.inline).inlineAll := by kernel_rfl

theorem ctr_merge : (Shared.ctr Shared.inline).merge = ctr.merge := by kernel_rfl

theorem ctr_inlineAll :
    (Shared.ctr Shared.callAs).inlineAll = (Shared.ctr Shared.inline).inlineAll := by kernel_rfl

theorem ofb_merge : (Shared.ofb Shared.inline).merge = ofb.merge := by kernel_rfl

theorem ofb_inlineAll :
    (Shared.ofb Shared.callAs).inlineAll = (Shared.ofb Shared.inline).inlineAll := by kernel_rfl

theorem cfbEncrypt_merge : (Shared.cfbEncrypt Shared.inline).merge = cfbEncrypt.merge := by kernel_rfl

theorem cfbEncrypt_inlineAll :
    (Shared.cfbEncrypt Shared.callAs).inlineAll = (Shared.cfbEncrypt Shared.inline).inlineAll := by kernel_rfl

theorem cfbDecrypt_merge : (Shared.cfbDecrypt Shared.inline).merge = cfbDecrypt.merge := by kernel_rfl

theorem cfbDecrypt_inlineAll :
    (Shared.cfbDecrypt Shared.callAs).inlineAll = (Shared.cfbDecrypt Shared.inline).inlineAll := by kernel_rfl

theorem cfbEncryptFinal_merge : (Shared.cfbEncryptFinal Shared.inline).merge = cfbEncryptFinal.merge := by kernel_rfl

theorem cfbEncryptFinal_inlineAll :
    (Shared.cfbEncryptFinal Shared.callAs).inlineAll = (Shared.cfbEncryptFinal Shared.inline).inlineAll := by kernel_rfl

theorem cfbDecryptFinal_merge : (Shared.cfbDecryptFinal Shared.inline).merge = cfbDecryptFinal.merge := by kernel_rfl

theorem cfbDecryptFinal_inlineAll :
    (Shared.cfbDecryptFinal Shared.callAs).inlineAll = (Shared.cfbDecryptFinal Shared.inline).inlineAll := by kernel_rfl

theorem ofbFinal_merge : (Shared.ofbFinal Shared.inline).merge = ofbFinal.merge := by kernel_rfl

theorem ofbFinal_inlineAll :
    (Shared.ofbFinal Shared.callAs).inlineAll = (Shared.ofbFinal Shared.inline).inlineAll := by kernel_rfl

/-- The key schedule with its parts inline is the code proven, but for how it is cut into blocks. -/
theorem expandKey_merge : (Shared.expandKey Shared.inline).merge = expandKey.merge := by kernel_rfl

theorem expandKey_inlineAll :
    (Shared.expandKey Shared.callAs).inlineAll = (Shared.expandKey Shared.inline).inlineAll := by kernel_rfl

end VG.Proof.Camellia.X86_64.Shared
