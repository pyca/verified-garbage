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

/-! # SEED calling its shared functions, as literals, its inlined forms, and how they are cut into blocks -/

@[expose] public section

namespace VG.Proof.Seed.X86_64.Shared

open VG VG.X86_64 VG.Impl.Seed.X86_64
open VG.Impl.Seed.X86_64.Shared (shared inlined blockCall)

materialize_code expandKeyCode := Shared.expandKey shared
materialize_code expandKeyCut := Shared.expandKey inlined
materialize_code ecbEncryptCode := blockCall shared .encrypt
materialize_code ecbDecryptCode := blockCall shared .decrypt
materialize_code ecbEncryptCut := blockCall inlined .encrypt
materialize_code ecbDecryptCut := blockCall inlined .decrypt
materialize_code cbcEncryptChainedCode := Shared.cbcEncryptChained shared
materialize_code cbcEncryptChainedCut := Shared.cbcEncryptChained inlined
materialize_code cbcDecryptChainedCode := Shared.cbcDecryptChained shared
materialize_code cbcDecryptChainedCut := Shared.cbcDecryptChained inlined
materialize_code ofbCode := Shared.ofb shared
materialize_code ofbCut := Shared.ofb inlined
materialize_code cfbEncryptCode := Shared.cfbEncrypt shared
materialize_code cfbEncryptCut := Shared.cfbEncrypt inlined
materialize_code cfbDecryptCode := Shared.cfbDecrypt shared
materialize_code cfbDecryptCut := Shared.cfbDecrypt inlined
materialize_code cfbEncryptFinalCode := Shared.cfbEncryptFinal shared
materialize_code cfbEncryptFinalCut := Shared.cfbEncryptFinal inlined
materialize_code cfbDecryptFinalCode := Shared.cfbDecryptFinal shared
materialize_code cfbDecryptFinalCut := Shared.cfbDecryptFinal inlined
materialize_code ofbFinalCode := Shared.ofbFinal shared
materialize_code ofbFinalCut := Shared.ofbFinal inlined

theorem expandKey_merge : (Shared.expandKey inlined).merge = expandKey.merge := by rw_lit; kernel_rfl

theorem expandKey_inlineAll : (Shared.expandKey shared).inlineAll = (Shared.expandKey inlined).inlineAll := by rw_lit; kernel_rfl

theorem ecb_merge (d : Spec.Seed.Direction) : (blockCall inlined d).merge = (ecbCall d).merge := by cases d <;> (rw_lit; kernel_rfl)

theorem ecb_inlineAll (d : Spec.Seed.Direction) : (blockCall shared d).inlineAll = (blockCall inlined d).inlineAll := by
  cases d <;> (rw_lit; kernel_rfl)

theorem cbcEncryptChained_merge : (Shared.cbcEncryptChained inlined).merge = cbcEncryptChained.merge := by rw_lit; kernel_rfl

theorem cbcEncryptChained_inlineAll : (Shared.cbcEncryptChained shared).inlineAll = (Shared.cbcEncryptChained inlined).inlineAll := by rw_lit; kernel_rfl

theorem cbcDecryptChained_merge : (Shared.cbcDecryptChained inlined).merge = cbcDecryptChained.merge := by rw_lit; kernel_rfl

theorem cbcDecryptChained_inlineAll : (Shared.cbcDecryptChained shared).inlineAll = (Shared.cbcDecryptChained inlined).inlineAll := by rw_lit; kernel_rfl

theorem ofb_merge : (Shared.ofb inlined).merge = ofb.merge := by rw_lit; kernel_rfl

theorem ofb_inlineAll : (Shared.ofb shared).inlineAll = (Shared.ofb inlined).inlineAll := by rw_lit; kernel_rfl

theorem cfbEncrypt_merge : (Shared.cfbEncrypt inlined).merge = cfbEncrypt.merge := by rw_lit; kernel_rfl

theorem cfbEncrypt_inlineAll : (Shared.cfbEncrypt shared).inlineAll = (Shared.cfbEncrypt inlined).inlineAll := by rw_lit; kernel_rfl

theorem cfbDecrypt_merge : (Shared.cfbDecrypt inlined).merge = cfbDecrypt.merge := by rw_lit; kernel_rfl

theorem cfbDecrypt_inlineAll : (Shared.cfbDecrypt shared).inlineAll = (Shared.cfbDecrypt inlined).inlineAll := by rw_lit; kernel_rfl

theorem cfbEncryptFinal_merge : (Shared.cfbEncryptFinal inlined).merge = cfbEncryptFinal.merge := by rw_lit; kernel_rfl

theorem cfbEncryptFinal_inlineAll : (Shared.cfbEncryptFinal shared).inlineAll = (Shared.cfbEncryptFinal inlined).inlineAll := by rw_lit; kernel_rfl

theorem cfbDecryptFinal_merge : (Shared.cfbDecryptFinal inlined).merge = cfbDecryptFinal.merge := by rw_lit; kernel_rfl

theorem cfbDecryptFinal_inlineAll : (Shared.cfbDecryptFinal shared).inlineAll = (Shared.cfbDecryptFinal inlined).inlineAll := by rw_lit; kernel_rfl

theorem ofbFinal_merge : (Shared.ofbFinal inlined).merge = ofbFinal.merge := by rw_lit; kernel_rfl

theorem ofbFinal_inlineAll : (Shared.ofbFinal shared).inlineAll = (Shared.ofbFinal inlined).inlineAll := by rw_lit; kernel_rfl

end VG.Proof.Seed.X86_64.Shared
