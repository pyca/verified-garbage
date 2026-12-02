module

public import VerifiedGarbage.Proof.Gcm.PPC64LE.Ghash
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Fn
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.OneShot
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.OneEntry
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.SealFused
import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamCrypt
import VerifiedGarbage.Proof.AesGcm.PPC64LE.StreamFinish
import VerifiedGarbage.Proof.AesGcm.PPC64LE.TextAbsorb
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Impl.AesGcm.PPC64LE

/-!
# AES-GCM on PPC64LE: the one-shot functions' entry

Untrusted: everything here is checked by Lean. The state inside the working
space (`oneLay`), the stack arguments (`args_in`), the environment after the
entry (`one_env`), and what the entry and `oneAad` leave of memory outside
the working space (`SO1.aadFrame`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.PPC64LE

open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt ctxH ctxCiph ghashInput fullTag zeros padLen j0 inc32 gctr encryptWith toBytes)
open VG.Proof.Gcm (Absorbed)

/-- The state at `W + 16`, inside the working space `W`. -/
theorem oneLay {c W : Addr} {n : Nat} (fc : c.toNat + 256 ≤ 2 ^ 64) (fW : W.toNat + n ≤ 2 ^ 64)
    (dcW : (⟨c, 256⟩ : Region).Disjoint ⟨W, n⟩) (hn : 288 ≤ n := by decide) :
    Lay c (W + BitVec.ofNat 64 16) W := by
  obtain sw : (W + BitVec.ofNat 64 16).toNat + 80 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 16) (by decide),
      Nat.mod_eq_of_lt (by omega_using [fW, hn])]
    omega_using [fW, hn]
  obtain sa : (⟨W + BitVec.ofNat 64 16, 80⟩ : Region).Disjoint ⟨W, 16⟩ := by
    simpa using Lay.w_w (w := W) (a := 16) (n := 80) (d := 0) (k := 16) (.inr (by decide)) (by decide)
      (by decide)
  obtain sb : (⟨W + BitVec.ofNat 64 16, 80⟩ : Region).Disjoint ⟨W + BitVec.ofNat 64 96, 192⟩ :=
    Lay.w_w (a := 16) (n := 80) (d := 96) (k := 192) (.inl (by decide)) (by decide) (by decide)
  exact ⟨fc, sw, by omega_using [fW, hn], dcW.sub_right (Offset.sub_base _ (by omega_using [hn])),
    dcW.sub_right (Region.sub_prefix hn), sa, sb⟩

theorem stackArgAddr_0 (s : State) : stackArgAddr s 0 = s.sp + BitVec.ofNat 64 96 := rfl

/-- The stack arguments, in a state that may read them. -/
theorem args_in {s : State} {n : Nat} (h : Covers [args s n] (s.rd ++ s.wr)) (hn : n ≤ 3) {i : Nat}
    (hi : i < n) : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 (96 + 8 * i)) 8 := by
  have := in_off h (d := 8 * i) (n := 8) (by omega_using [hi]) (by omega_using [hn])
  rwa [stackArgAddr_0, add_ofNat_assoc] at this

/-- After the entry, the environment. -/
theorem one_env {s₀ s₁ : State} {W T : Addr} (h1 : SO1 W T s₀ s₁)
    (hC : Covers [⟨s₀.gpr .r3, 256⟩] (s₀.rd ++ s₀.wr)) (hW : Covers [⟨W, 1152⟩] s₀.wr) :
    Env s₁.gpr s₀.sp s₁ := by
  obtain perm : Perm (s₀.gpr .r3) (W + BitVec.ofNat 64 16) W s₁ :=
    (⟨hC, covers_off hW (show 16 + 80 ≤ 1152 by decide) (by decide), covers_prefix hW (by decide)⟩ :
      Perm (s₀.gpr .r3) (W + BitVec.ofNat 64 16) W s₀).of_eq h1.en.keeps.rd h1.en.keeps.wr
  exact ⟨fun _ _ => rfl, h1.en.keeps.sp, by rw [h1.r29, h1.r30, h1.r31]; exact perm⟩

section
variable {c st w : Addr} (L : Lay c st w)
include L

theorem saved_otFrame {o : Nat} (ho : o = 0 ∨ o = 112) : ∀ r ∈ otFrame st w o, (savedR w).Disjoint r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · simpa using L.saved_st (d := 0) (k := 48) (by decide)
  · exact saved_w (by decide) (.inl (by decide))
  · exact saved_w (by omega_using [ho]) (.inl (by omega_using [ho]))

end


theorem SO1.aadFrame {s₀ s₁ s₂ : State} {W T : Addr} {H : Block} {iv a : List Byte}
    (h1 : SO1 W T s₀ s₁) (oa : OA s₁.gpr s₀.sp H iv a s₁.mem s₂) :
    Frame [⟨W,1152⟩] s₀.mem s₂.mem := by
  obtain f₁ : Frame [⟨W,1152⟩] s₀.mem s₁.mem := h1.en.frame.sub (by
    intro r hr
    rw [List.mem_singleton] at hr
    subst r
    exact ⟨_,List.mem_singleton_self _,Offset.sub_base _ (by decide)⟩)
  exact f₁.trans (oa.frame.sub (by
    intro r hr
    rw [h1.r30,h1.r31] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_,List.mem_singleton_self _,Offset.sub_base _ (by decide)⟩
    · exact ⟨_,List.mem_singleton_self _,Offset.sub_base _ (by decide)⟩))


end VG.Proof.AesGcm.PPC64LE
