module

public import VerifiedGarbage.Impl.AesGcm.X86_64.SealSplit
public import VerifiedGarbage.Proof.AesGcm.X86_64.OneShot
public import VerifiedGarbage.Proof.AesGcm.X86_64.Seal
public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Body
public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Contract
public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.PrefixOk
import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamFinish
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Gcm.StreamTo


/-!
# AES-GCM `seal_split` on x86-64: what a prefix leaves

Untrusted: everything here is checked by Lean. What the code before `body`
may write (`ppListG`), and the regions apart from it: one apart from `W`,
the data and the 56 bytes below `SP` (`pp_outG`), and the slots of `W` it
leaves (`pp_wG`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Split

open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.StreamTo (BlkToFn)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)
open VG.Proof.Gcm (Ctr xorKs)

/-- What the code before `body` may write: the counter block, `Y`, the data,
the working space of the calls, `dataO`–`auxO` and the 56 bytes below `SP`. -/
abbrev ppListG (W D SP : Addr) (n : Nat) : List Region :=
  [cbR W, yR W, ⟨D, n⟩, scR W, ⟨W + BitVec.ofNat 64 200, 24⟩, below SP 56]

/-- A region apart from `W`, the data and the 56 bytes below `SP` is apart
from what the code before `body` writes. -/
theorem pp_outG {W D SP : Addr} {n : Nat} {X : Region} (xw : X.Disjoint ⟨W, 2560⟩)
    (xd : X.Disjoint ⟨D, n⟩) (xs : X.Disjoint (below SP 56)) : ∀ r ∈ ppListG W D SP n, X.Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact xw.sub_right (fun a hc => st_w a (cb_sub a hc))
  · exact xw.sub_right (fun a hc => st_w a (y_sub a hc))
  · exact xd
  · exact xw.sub_right sc_w
  · exact xw.sub_right (Lay.wSub (by decide))
  · exact xs

/-- A slot of `W` before the counter blocks, between the saved registers and
`dataO`, or between `auxO` and the call's working space, is apart from what
the code before `body` writes. -/
theorem pp_wG {Ctx W SP : Addr} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP) {D : Addr} {n d k : Nat}
    (hD : (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩) (kw : (below SP 56).Disjoint ⟨W, 2560⟩)
    (h : d + k ≤ 32 ∨ (128 ≤ d ∧ d + k ≤ 200) ∨ (224 ≤ d ∧ d + k ≤ 448)) :
    ∀ r ∈ ppListG W D SP n, (⟨W + BitVec.ofNat 64 d, k⟩ : Region).Disjoint r := by
  have hs : Region.Sub ⟨W + BitVec.ofNat 64 d, k⟩ ⟨W, 2560⟩ := Lay.wSub (by omega_using [h])
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · show Region.Disjoint _ ⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48, 16⟩
    rw [add_ofNat_assoc]; exact L.w_w (by omega_using [h]) (by omega_using [h]) (by decide)
  · show Region.Disjoint _ ⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16, 16⟩
    rw [add_ofNat_assoc]; exact L.w_w (by omega_using [h]) (by omega_using [h]) (by decide)
  · exact (hD.sub_right hs).symm
  · exact L.w_w (.inl (by omega_using [h])) (by omega_using [h]) (by decide)
  · exact L.w_w (by omega_using [h]) (by omega_using [h]) (by decide)
  · exact (kw.sub_right hs).symm

end VG.Proof.AesGcm.X86_64.Split

end

/-!
# AES-GCM on x86-64: the pieces of a text whose prefix is elsewhere, together

Untrusted: everything here is checked by Lean. Nothing of its own: `J₀` and
the additional data (`oneMid_ok`), the call on the whole blocks at `src`
(`callIn`) and the end (`body_ok`), for the modules that use them all.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
