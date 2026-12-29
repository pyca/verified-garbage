module

public import VerifiedGarbage.Impl.Seed.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.Merge
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Seed.X86_64.FbFinalLit
import VerifiedGarbage.Proof.Seed.X86_64.Lit
import VerifiedGarbage.Proof.Seed.X86_64.ModesLit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Impl.Seed.X86_64.Shared
meta import VerifiedGarbage.Proof.Seed.X86_64.FbFinalLit
meta import VerifiedGarbage.Proof.Seed.X86_64.Lit
meta import VerifiedGarbage.Proof.Seed.X86_64.ModesLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-! # SEED calling its shared round, as literals, its inlined forms, and how they are cut into blocks -/

@[expose] public section

namespace VG.Proof.Seed.X86_64.Shared

open VG VG.X86_64 VG.Impl.Seed.X86_64
open VG.Impl.Seed.X86_64.Shared (roundCall blockCall)

materialize_code ecbEncryptCode := blockCall roundCall .encrypt
materialize_code ecbDecryptCode := blockCall roundCall .decrypt
materialize_code ecbEncryptCut := blockCall id .encrypt
materialize_code ecbDecryptCut := blockCall id .decrypt
materialize_code cbcEncryptChainedCode := Shared.cbcEncryptChained roundCall
materialize_code cbcEncryptChainedCut := Shared.cbcEncryptChained id
materialize_code cbcDecryptChainedCode := Shared.cbcDecryptChained roundCall
materialize_code cbcDecryptChainedCut := Shared.cbcDecryptChained id
materialize_code ofbCode := Shared.ofb roundCall
materialize_code ofbCut := Shared.ofb id
materialize_code cfbEncryptCode := Shared.cfbEncrypt roundCall
materialize_code cfbEncryptCut := Shared.cfbEncrypt id
materialize_code cfbDecryptCode := Shared.cfbDecrypt roundCall
materialize_code cfbDecryptCut := Shared.cfbDecrypt id
materialize_code cfbEncryptFinalCode := Shared.cfbEncryptFinal roundCall
materialize_code cfbEncryptFinalCut := Shared.cfbEncryptFinal id
materialize_code cfbDecryptFinalCode := Shared.cfbDecryptFinal roundCall
materialize_code cfbDecryptFinalCut := Shared.cfbDecryptFinal id
materialize_code ofbFinalCode := Shared.ofbFinal roundCall
materialize_code ofbFinalCut := Shared.ofbFinal id

theorem ecb_merge (d : Spec.Seed.Direction) : (blockCall id d).merge = (ecbCall d).merge := by cases d <;> (rw_lit; kernel_rfl)

theorem ecb_inlineAll (d : Spec.Seed.Direction) : (blockCall roundCall d).inlineAll = (blockCall id d).inlineAll := by
  cases d <;> (rw_lit; kernel_rfl)

theorem cbcEncryptChained_merge : (Shared.cbcEncryptChained id).merge = cbcEncryptChained.merge := by rw_lit; kernel_rfl

theorem cbcEncryptChained_inlineAll : (Shared.cbcEncryptChained roundCall).inlineAll = (Shared.cbcEncryptChained id).inlineAll := by rw_lit; kernel_rfl

theorem cbcDecryptChained_merge : (Shared.cbcDecryptChained id).merge = cbcDecryptChained.merge := by rw_lit; kernel_rfl

theorem cbcDecryptChained_inlineAll : (Shared.cbcDecryptChained roundCall).inlineAll = (Shared.cbcDecryptChained id).inlineAll := by rw_lit; kernel_rfl

theorem ofb_merge : (Shared.ofb id).merge = ofb.merge := by rw_lit; kernel_rfl

theorem ofb_inlineAll : (Shared.ofb roundCall).inlineAll = (Shared.ofb id).inlineAll := by rw_lit; kernel_rfl

theorem cfbEncrypt_merge : (Shared.cfbEncrypt id).merge = cfbEncrypt.merge := by rw_lit; kernel_rfl

theorem cfbEncrypt_inlineAll : (Shared.cfbEncrypt roundCall).inlineAll = (Shared.cfbEncrypt id).inlineAll := by rw_lit; kernel_rfl

theorem cfbDecrypt_merge : (Shared.cfbDecrypt id).merge = cfbDecrypt.merge := by rw_lit; kernel_rfl

theorem cfbDecrypt_inlineAll : (Shared.cfbDecrypt roundCall).inlineAll = (Shared.cfbDecrypt id).inlineAll := by rw_lit; kernel_rfl

theorem cfbEncryptFinal_merge : (Shared.cfbEncryptFinal id).merge = cfbEncryptFinal.merge := by rw_lit; kernel_rfl

theorem cfbEncryptFinal_inlineAll : (Shared.cfbEncryptFinal roundCall).inlineAll = (Shared.cfbEncryptFinal id).inlineAll := by rw_lit; kernel_rfl

theorem cfbDecryptFinal_merge : (Shared.cfbDecryptFinal id).merge = cfbDecryptFinal.merge := by rw_lit; kernel_rfl

theorem cfbDecryptFinal_inlineAll : (Shared.cfbDecryptFinal roundCall).inlineAll = (Shared.cfbDecryptFinal id).inlineAll := by rw_lit; kernel_rfl

theorem ofbFinal_merge : (Shared.ofbFinal id).merge = ofbFinal.merge := by rw_lit; kernel_rfl

theorem ofbFinal_inlineAll : (Shared.ofbFinal roundCall).inlineAll = (Shared.ofbFinal id).inlineAll := by rw_lit; kernel_rfl

end VG.Proof.Seed.X86_64.Shared
