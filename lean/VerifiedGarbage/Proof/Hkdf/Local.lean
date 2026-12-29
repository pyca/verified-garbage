module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Hkdf.Common
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the same facts serve every architecture

/-!
# HKDF: the contracts read the memory only within the buffers
-/

@[expose] public section

namespace VG.Proof.Hkdf

theorem extract_local {M : ISA} (A : Abi M) : LocalContract A Spec.Hkdf.extractSig fun n => Spec.Hkdf.extractContract A n := by
  entry_local [Spec.Hkdf.extractSig]
  simp only [Spec.Hkdf.extractPre] at *
  grind

/-- `key`'s postcondition reads the memory on return only within `key`. -/
theorem keyLocal {pb : Nat} :
    ∀ vs m m₁ m₂ r, vs.length = (Spec.Hkdf.keySig.words pb).length →
      (∀ b ∈ Sig.bufs Spec.Hkdf.keySig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (Spec.Hkdf.keySig.words pb) (Spec.Hkdf.keyPost pb) vs m m₁ r →
      Curry.apply (Spec.Hkdf.keySig.words pb) (Spec.Hkdf.keyPost pb) vs m m₂ r := by
  intro vs m m₁ m₂ r hlen hb h
  match_len vs, hlen with
  | [prk, pl, key, hm], _ =>
    simp only [Spec.Hkdf.keySig, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size, Nat.mul_one] at hb
    intro H S hH hSt
    have hl : Proof.Hmac.ReprLocal S := Proof.Hkdf.streamingOf_local hSt
    have hS := Spec.Hkdf.streamingOf_stateBytes H S hSt
    obtain ⟨hi, ho⟩ := h H S hH hSt
    have keep : ∀ o, o + S.stateBytes ≤ 384 → ∀ i < S.stateBytes,
        m₂ (key + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = m₁ (key + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun o ho i hi => (hb.2.1 _ (by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact Offset.contains_base _ (by omega_using [ho, hi]) (by omega_using [ho, hi]))).symm
    have k0 := keep 0 (by omega_using [hS])
    rw [BitVec.add_zero] at k0
    exact ⟨hl k0 hi, hl (keep 192 (by omega_using [hS])) ho⟩

theorem key_local {M : ISA} (A : Abi M) : LocalContract A Spec.Hkdf.keySig fun n => Spec.Hkdf.keyContract A n := by
  refine ⟨_, _, _, none, fun _ => rfl, fun vs m m' hl hb => ?_, fun vs m m' m₁ r hl hb hp hp' h => ?_,
    fun vs m m₁ m₂ r hl hb _ h => keyLocal vs m m₁ m₂ r hl hb h, fun _ h => nomatch h⟩
  · split_args vs hl
    mem_local [Spec.Hkdf.keySig] m m' hb
  · split_args vs hl
    rename_i prk n key hm
    have e₁ : Spec.HmacTable.hashAt A.ptrBits m hm = Spec.HmacTable.hashAt A.ptrBits m' hm := by
      mem_local [Spec.Hkdf.keySig] m m' hb
    have e₂ : Spec.Sha256.bytesAt m prk (n.setWidth A.ptrBits).toNat = Spec.Sha256.bytesAt m' prk (n.setWidth A.ptrBits).toNat := by
      mem_local [Spec.Hkdf.keySig] m m' hb
      have : (n.setWidth A.ptrBits).toNat ≤ n.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _
      omega_using [hi, this]
    intro H S hH hS
    have := h H S (e₁.trans hH) hS
    exact e₂ ▸ this

theorem expand_local {M : ISA} (A : Abi M) : LocalContract A Spec.Hkdf.expandSig fun n => Spec.Hkdf.expandContract A n := by
  refine ⟨_, _, _, none, fun _ => rfl, fun vs m m' hl hb => ?_, fun vs m m' m₁ r hl hb hp hp' h => ?_,
    fun vs m m₁ m₂ r hl hb _ => ?_, fun _ h => nomatch h⟩
  · split_args vs hl
    mem_local [Spec.Hkdf.expandSig] m m' hb
  · split_args vs hl
    rename_i key info n out on hm
    have e₁ : Spec.HmacTable.hashAt A.ptrBits m hm = Spec.HmacTable.hashAt A.ptrBits m' hm := by
      mem_local [Spec.Hkdf.expandSig] m m' hb
    have e₂ : Spec.Sha256.bytesAt m info (n.setWidth A.ptrBits).toNat = Spec.Sha256.bytesAt m' info (n.setWidth A.ptrBits).toNat := by
      mem_local [Spec.Hkdf.expandSig] m m' hb
      have : (n.setWidth A.ptrBits).toNat ≤ n.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _
      omega_using [hi, this]
    obtain ⟨H, S, hH, hS, h⟩ := h
    refine ⟨H, S, e₁.symm.trans hH, hS, fun prk hK => ?_⟩
    have hl : Proof.Hmac.ReprLocal S := streamingOf_local hS
    have hS := Spec.Hkdf.streamingOf_stateBytes H S hS
    have keep : ∀ o, o + S.stateBytes ≤ 384 → ∀ i < S.stateBytes,
        m (key + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = m' (key + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun o ho i hi => hb.1 (⟨key, 384⟩, false) (.head _) _ (by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact Offset.contains_base _ (by omega_using [ho, hi]) (by omega_using [ho, hi]))
    have k0 := keep 0 (by omega_using [hS])
    rw [BitVec.add_zero] at k0
    have := h prk ⟨hl k0 hK.1, hl (keep 192 (by omega_using [hS])) hK.2⟩
    exact e₂ ▸ this
  · split_args vs hl
    mem_local [Spec.Hkdf.expandSig] m₁ m₂ hb

end VG.Proof.Hkdf
