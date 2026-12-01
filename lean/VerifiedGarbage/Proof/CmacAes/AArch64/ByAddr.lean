module

public import VerifiedGarbage.Impl.CmacAes.AArch64.ByAddr
public import VerifiedGarbage.Proof.CmacAes.AArch64.Variant

/-!
# `vg_cmac_aes_update` on AArch64, calling counter mode by its address

Untrusted: everything here is checked by Lean. `updateD` is `update` with its
call made one by an address (`Code.viaDAt`), for an implementation of
`vg_aes_ctr32` that does not call itself (`CtrByAddr`).
-/

@[expose] public section

namespace VG.Proof.CmacAes.AArch64

open VG VG.AArch64 VG.Impl.CmacAes.AArch64
open VG.Impl.Sha3.AArch64 (Code.viaDAt)

/-- An implementation of `vg_aes_ctr32` whose calls can be made by its
address. -/
structure CtrByAddr where
  ctr : Proof.Aes.AArch64.Ctr32Impl
  scratch : ctr.scratch = 2048
  ne : (updateCore == ctr.callee.name) = false
  self : Code.viaDAt (fnsD ctr.callee) ctr.callee.code = ctr.callee.code

/-- `UpdateImpl.ctr32`, named for every implementation. -/
def CtrByAddr.upd (v : CtrByAddr) : UpdateImpl :=
  { UpdateImpl.ctr32 v.ctr with
    callee := { (UpdateImpl.ctr32 v.ctr).callee with name := updateCore } }

theorem CtrByAddr.ctr_viaD (v : CtrByAddr) :
    Code.viaDAt (fnsD v.ctr.callee) (.call v.ctr.callee.name v.ctr.callee.code) = ctrD v.ctr.callee := by
  simp only [Code.viaDAt, v.self]
  simp only [fnsD, List.lookup, BEq.rfl, ctrD]

theorem CtrByAddr.update_viaD (v : CtrByAddr) :
    Code.viaDAt (fnsD v.ctr.callee) (.call v.upd.callee.name v.upd.callee.code) = callUpdateD v.ctr.callee := by
  have h : Code.viaDAt (fnsD v.ctr.callee) (update v.ctr.callee) = updateD v.ctr.callee := by
    simp only [update, body, Code.viaDAt, v.self, updateD, bodyD]
    simp only [fnsD, List.lookup, BEq.rfl, ctrD]
  show Code.viaDAt (fnsD v.ctr.callee) (.call updateCore (update v.ctr.callee)) = _
  simp only [Code.viaDAt, h]
  simp only [fnsD, List.lookup, v.ne, callUpdateD]

end VG.Proof.CmacAes.AArch64
