module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.MlDsa.Prepare
public import VerifiedGarbage.Proof.MlDsa.MatrixKey
public import VerifiedGarbage.Proof.MlDsa.Sign.Wiped
public import VerifiedGarbage.Spec.MlDsa.PkTr
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AddrArith

-- separate module: the same facts serve every architecture

/-!
# ML-DSA's functions: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.MlDsa.FnLocal

open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyKind)

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [hn, hi]

variable {p : Params}

theorem key_lt (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (k : KeyKind) : Prepare.keyB p k < 2 ^ 64 := by
  rcases h3 with rfl | rfl | rfl <;> cases k <;> decide

/-- A prepared key, in memories that agree on its bytes. -/
theorem prepared_agree {k : KeyKind} {key : List Byte} {m₁ m₂ : Mem} {q : Addr} (hN : Prepare.keyB p k < 2 ^ 64)
    (h : ∀ a, Region.Contains ⟨q, Prepare.keyB p k⟩ a 1 → m₁ a = m₂ a) (hp : Prepare.Prepared p k key m₁ q) :
    Prepare.Prepared p k key m₂ q :=
  hp.congr fun i hi => (h _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hN, hi]))).symm

/-- A contract that reads only the buffers (`Reads`), as `LocalContract`. -/
theorem reads_local {sg : Sig} {M : ISA} {A : Abi M} {pre : Curry (sg.words A.ptrBits) (Mem → Prop)}
    {post : sg.Post A.ptrBits} {leak : Option (Curry (sg.words A.ptrBits) (Mem → List Nat))}
    (h : Proof.MlDsa.Sign.Wiped.Reads A.ptrBits sg pre post leak) {K : Nat → Contract M}
    (hK : ∃ wa, ∀ n, K n = sg.contract A pre post wa n leak := by exact ⟨_, fun _ => rfl⟩) :
    LocalContract A sg K := by
  obtain ⟨wa, hK⟩ := hK
  refine ⟨pre, post, wa, leak, hK, fun vs m m' hl hb => h.onPre vs m m' hl hb.1,
    fun vs m m' m₁ r hl hb _ _ => h.onPost vs m m' m₁ r hl hb.1,
    fun vs m m₁ m₂ r hl hb _ => h.onExit vs m m₁ m₂ r hl hb, fun g hg vs m m' hl hb _ => ?_⟩
  subst hg
  exact h.onLeak vs m m' hl hb.1

section
variable {M : ISA} (A : Abi M) (p : Params)

theorem keyGen_local : LocalContract A (keyGenSig p) fun n => keyGenContract p A n := by
  entry_local [keyGenSig]

theorem pkTr_local : LocalContract A (pkTrSig p) fun n => pkTrContract p A n := by
  entry_local [pkTrSig]

theorem verify_local : LocalContract A (verifySig p) fun n => verifyContract p A n := by
  entry_local [verifySig]

theorem matrixVerify_local : LocalContract A (matrixVerifySig p) fun n => matrixVerifyContract p A n := by
  entry_local [matrixVerifySig]
  all_goals
    have := VG.Proof.MlDsa.MatrixKey.len_le p p.pkLen
    have he : matrixPublicKeyWords p * 8 = matrixKeyBytes p p.pkLen := rfl
    have hn : Spec.MlDsa.n = 256 := rfl
    first
    | omega
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.pkLen (i := 0) ‹_ < p.k› (Nat.succ_pos _); omega)
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.pkLen ‹_ < p.k› (Nat.succ_lt_succ ‹_ < p.ℓ›); omega)

theorem verifyMessageCached_local : LocalContract A (verifyMessageCachedSig p) fun n => verifyMessageCachedContract p A n := by
  entry_local [verifyMessageCachedSig]

theorem matrixVerifyMessage_local : LocalContract A (matrixVerifyMessageSig p) fun n => matrixVerifyMessageContract p A n := by
  entry_local [matrixVerifyMessageSig]
  all_goals
    have := VG.Proof.MlDsa.MatrixKey.len_le p p.pkLen
    have he : matrixPublicKeyWords p * 8 = matrixKeyBytes p p.pkLen := rfl
    simp only [BitVec.toNat_setWidth] at *
    have hn : Spec.MlDsa.n = 256 := rfl
    first
    | omega
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.pkLen (i := 0) ‹_ < p.k› (Nat.succ_pos _); omega)
    | (have := VG.Proof.MlDsa.MatrixKey.poly_le p p.pkLen ‹_ < p.k› (Nat.succ_lt_succ ‹_ < p.ℓ›); omega)

theorem public_local (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    LocalContract A (preparePublicKeyMatrixSig p) fun n => Prepare.publicContract p A n := by
  refine ⟨_, _, _, _, fun _ => rfl, fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h,
    fun vs m m' m₁ r hl hb _ _ h => ?_, fun vs m m₁ m₂ r hl hb _ h => ?_, fun g hg vs m m' hl hb _ => ?_⟩
  all_goals
    match vs, hl with
    | [k, prep, sc], _ => ?_
  · have hb := hb.1
    simp only [EntryLocal.Agree, preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    have h : Prepare.Prepared p .verifying (Spec.Sha3.bytesAt m k p.pkLen) m₁ prep := h
    rw [← bytesAt_of (Nat.le_refl _) hb.1] at h
    exact h
  · simp only [EntryLocal.Agree, preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    exact prepared_agree (key_lt h3 .verifying) hb.2.1 h
  · cases hg
    have hb := hb.1
    simp only [EntryLocal.Agree, preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    exact congrArg (leakBytes) (bytesAt_of (n := p.pkLen) (Nat.le_refl _) hb.1).symm

theorem secret_local (h3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    LocalContract A (prepareSecretKeyMatrixSig p) fun n => Prepare.secretContract p A n := by
  refine ⟨_, _, _, _, fun _ => rfl, fun _ _ _ _ _ h => by erw [Curry.apply_const] at h ⊢; exact h,
    fun vs m m' m₁ r hl hb _ _ h => ?_, fun vs m m₁ m₂ r hl hb _ h => ?_, fun g hg vs m m' hl hb _ => ?_⟩
  all_goals
    match vs, hl with
    | [k, prep, sc], _ => ?_
  · have hb := hb.1
    simp only [EntryLocal.Agree, prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    have h : Prepare.Prepared p .signing (Spec.Sha3.bytesAt m k p.skLen) m₁ prep := h
    rw [← bytesAt_of (Nat.le_refl _) hb.1] at h
    exact h
  · simp only [EntryLocal.Agree, prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    exact prepared_agree (key_lt h3 .signing) hb.2.1 h
  · cases hg
    have hb := hb.1
    simp only [EntryLocal.Agree, prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Elem.size, Nat.mul_one] at hb
    exact congrArg (fun b => leakBytes (skDecode p b).1) (bytesAt_of (n := p.skLen) (Nat.le_refl _) hb.1).symm

end

end VG.Proof.MlDsa.FnLocal
