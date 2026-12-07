module

public import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Facts
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# AES-GCM on x86-64: the frame of the rest's encryption

Untrusted: everything here is checked by Lean. The first 48 bytes of the
state (`st_crFrame`) and a prefix of the data (`pre_crFrame`) are outside
the frame of `crypt` over the rest of the data (`crFrame`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt aesWith ctr32 ghashFrom ghash blocks inc32 zeros padLen toBytes ofBytes)
open VG.Proof.Gcm (Absorbed Ctr xorKs lensBlock padded)

section
variable {Ctx W SP : Addr} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP)
include L

/-- The first 48 bytes of the state are outside `crypt`'s frame. -/
theorem st_crFrame {s : State} {D : Addr} {n : Nat} (hd : DataOk (W + BitVec.ofNat 64 16) W SP s D n) {d k : Nat}
    (hk : d + k ≤ 48) : ∀ r ∈ crFrame (W + BitVec.ofNat 64 16) W SP D n,
      (⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 d, k⟩ : Region).Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (hd.st.sub_right (Lay.stSub (by omega_arith))).symm
  · exact L.st_st (.inl (by omega_arith)) (by omega_arith) (by decide)
  · exact L.st_w (by omega_arith) (.inr ⟨by decide, by decide⟩)
  · exact (L.stk_st (by omega_arith)).symm

omit L in
/-- A prefix of the data is outside `crypt`'s frame over the rest. -/
theorem pre_crFrame {s : State} {D : Addr} {n k : Nat} (hd : DataOk (W + BitVec.ofNat 64 16) W SP s D n)
    (hk : k ≤ n) : ∀ r ∈ crFrame (W + BitVec.ofNat 64 16) W SP (D + BitVec.ofNat 64 k) (n - k),
      (⟨D, k⟩ : Region).Disjoint r := by
  have hs : Region.Sub ⟨D, k⟩ ⟨D, n⟩ := Region.sub_prefix hk
  have hlt := hd.lt
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simpa using Offset.disjoint D (d := 0) (n := k) (e := k) (k := n - k) (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  · exact (hd.st.sub_left hs).sub_right (Lay.stSub (by decide))
  · exact (hd.w.sub_left hs).sub_right (Lay.wSub (by decide))
  · exact (hd.stk.sub_right hs).symm

end

end VG.Proof.AesGcm.X86_64
