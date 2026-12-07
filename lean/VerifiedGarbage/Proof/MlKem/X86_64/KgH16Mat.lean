module

public import VerifiedGarbage.Proof.MlKem.X86_64.KgH16CT
public import VerifiedGarbage.Proof.MlKem.X86_64.KgMat
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-KEM on x86-64: key generation hashing `ek` in the rows, keeping `Â` after the key

`kemKeyGenH16M` (`Impl/MlKem/X86_64/Matrix.lean`) is `kemKeyGenH16` with
`keepMat` (`KgMat.lean`) after the tail, where every `SampleNTT` succeeded:
the rows leave `Â` in `scratch` as 16-bit polynomials (`MatB16`), which the
tail does not write (`tail_okP`, its writes `tailWs`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open KeyGen (rhoK kgDkX)

namespace KeyGenH

open KeyGen KeyGenM KeyGenH16

variable {K : Kem16}

section
variable {V : KgRep} {M : KMul} (W : KgH16Wf K) (WM : KgMWf K (tailWs K.L)) {σ : State} (hp : (keyGenK K.L).pre σ)
include W WM hp

/-- The last row, the tail and `keepMat`, if every `SampleNTT` succeeded. -/
theorem lastM_ok (hK : KgRowsOk V K.L M) {kc : Impl.Sha3.X86_64.Stream.Callee} (P : Proof.Sha3.X86_64.Permutation)
    (hKc : P.callee = kc) {s : State} (h₅ : KH K V σ 2 9 s) :
    WP isa (ifOk (.seq (rowAt K M 2) (.seq (tail K kc) (keepMat K)))) s (KEndM K.L σ) := by
  have k3 := W.k3
  obtain hf := W.flg 2 (by decide)
  simp only [Bool.and_eq_true] at hf
  obtain ⟨hkc, hr⟩ := keepAll_spec hf.1
  obtain e9 : K.L.k * K.L.k = 9 := by rw [k3]
  refine ifOk_ok (fun s₆ hP hne => ?_) fun s₆ hP he => ?_
  · have ho := r15_ok h₅.mat.r15 hne
    obtain h₆ := h₅.keep W hp hP.b (hP.cs .r15 (by decide)) hkc hr fun _ => hf.2
    refine WP.seq (WP.mono (row_ok W hp hK (i := 2) (by decide) h₆ ho) fun s₇ h₇ => ?_)
    refine WP.seq (WP.mono (tail_okP W hp P hKc h₇ ho) fun s₈ ⟨hf₈, hP₈⟩ => ?_)
    obtain L₇ := h₇.kc.lay W.toKgWfB hp
    obtain ho' : allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k) := by rw [e9]; exact ho
    exact keepMat_ok W.toKgWfB WM hp hf₈ ho' fun e he =>
      L₇.keepPoly16 hP₈.b (WM.tm e he)
        (h₇.mat.mat e (by rw [e9] at he; exact he) _ (aHat_eq ho' (div_lt_k he) (mod_lt_k he)))
  · have h₆ := h₅.keep W hp hP.b (hP.cs .r15 (by decide)) hkc hr fun _ => hf.2
    obtain ho := r15_no h₅.mat.r15 he
    obtain ho' : ¬ allOk K.L.k (rhoK K.L σ) (K.L.k * K.L.k) := by rw [e9]; exact ho
    exact KEndM.of_fail h₆.kc (by rw [e9]; exact h₆.mat.r15) ho'

/-- The rows, and the tail and `keepMat` if every `SampleNTT` succeeded. -/
theorem rowsM_ok (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) {b : Nat → Prog isa}
    (hb : v.callee.batchHM16 = some b) {p : Prog isa} (hpb : v.callee.batchP16 = some p) {s : State}
    (h : KN K 6 σ s) :
    WP isa (rowsThen K v.callee b p (.seq (tail K v.callee.keccak) (keepMat K))) s (KEndM K.L σ) :=
  rowsThen_ok W hp v hK hb hpb (fun _ h₉ => lastM_ok W WM hp hK v.keccak v.hkeccak h₉) h

end

end KeyGenH

open KeyGen KeyGenM KeyGenH KeyGenH16 in
theorem kemKeyGenH16M_correct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul)
    (W : KgH16Wf K) (WM : KgMWf K (tailWs K.L)) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) {p : Prog isa}
    (hpb : v.callee.batchP16 = some p) (hctl : ctlOk (kemKeyGenH16M K v.callee b p) = true) (σ : State)
    (hp : (keyGenKM K.L).pre σ) :
    ∃ t s', Exec isa (kemKeyGenH16M K v.callee b p) σ t s' ∧ abiPreserved σ s' ∧ (keyGenKM K.L).post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok W.toKgWfB hp) fun s₁ ⟨h₁, h15⟩ =>
    WP.seq (WP.mono (gRho_ok v.keccak v.hkeccak W.toKgWfB hp h₁ h15) fun s₂ ⟨h₂, h15'⟩ =>
      WP.seq (WP.mono (prfs_ok W hp v h₂ h15') fun s₃ h₃ =>
        WP.seq (WP.mono (seqR_ok (I := fun k => KN K k σ) 4 2 (fun k hk hk' s hs => se_ok W hp v.arith (by omega_using [hk']) hk hs)
            s₃ h₃) fun s₄ h₄ =>
          WP.seq (WP.mono (rowsM_ok W WM hp v hK hb hpb h₄) fun s₆ h₆ =>
            WP.mono (topEpi_ok h₆.top (h₆.hin W.toKgWfB hp)) fun s₇ ⟨hr, hg, hm⟩ =>
              (⟨hg, post_ofM W.toKgWfB h₆ hr hm⟩ : gprPreserved σ s₇ ∧ (keyGenKM K.L).post σ s₇))))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

/-! ## Constant time -/

namespace KeyGenH

open KeyGen KeyGenM KeyGenH16

section
variable {K : Kem16} {V : KgRep} {M : KMul} (W : KgH16Wf K) (WM : KgMWf K (tailWs K.L))
include W WM

theorem lastIfM_tr (hK : KgRowsOk V K.L M) (T : KgH16T K) {kc : Impl.Sha3.X86_64.Stream.Callee}
    (P : Proof.Sha3.X86_64.Permutation) (hP : P.callee = kc) :
    RelCT isa (R K.L fun σ s => KH K V σ 2 9 s) (ifOk (.seq (rowAt K M 2) (.seq (tail K kc) (keepMat K))))
      fun _ _ => True := by
  obtain ⟨_, tM⟩ := WM.mT
  exact ifOk_tr (fun _ _ h => r15_eq (i := 2) h)
    (RelCT.seq (rowL_tr W hK (i := 2) (by decide)) (RelCT.seq (tail_trLR W T P hP) (trK W tM)))
    fun _ _ _ => trivial

theorem rowsM_tr (T : KgH16T K) (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) {b : Nat → Prog isa}
    (hb : v.callee.batchHM16 = some b) {p : Prog isa} (hpb : v.callee.batchP16 = some p) :
    RelCT isa (R K.L (KN K 6)) (rowsThen K v.callee b p (.seq (tail K v.callee.keccak) (keepMat K)))
      (R K.L (KEndM K.L)) :=
  rowsThen_tr W T v hK hb hpb (fun _ _ hp hs => lastM_ok W WM hp hK v.keccak v.hkeccak hs)
    (lastIfM_tr W WM hK T v.keccak v.hkeccak)

end

end KeyGenH

open KeyGen KeyGenM KeyGenH KeyGenH16 in
theorem kemKeyGenH16M_ct {K : Kem16} {V : KgRep} (v : Sample4Impl) (hK : KgRowsOk V K.L v.callee.mul) (W : KgH16Wf K)
    (WM : KgMWf K (tailWs K.L)) (T : KgH16T K) {b : Nat → Prog isa} (hb : v.callee.batchHM16 = some b) {p : Prog isa}
    (hpb : v.callee.batchP16 = some p) :
    ConstantTime isa (keyGenKM K.L).pre (keyGenKM K.L).pub (kemKeyGenH16M K v.callee b p) := by
  have Wb := W.toKgWfB
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemKeyGenH16M kemKeyGenH16With
  refine RelCT.seq (relInv (I' := fun σ s => KC K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => by subst hs; exact pro_ok Wb hp) pro_tr) ?_
  refine RelCT.seq (relInv (I' := fun σ s => KA K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => gRho_ok v.keccak v.hkeccak Wb hp hs.1 hs.2) (gRho_tr Wb v.keccak v.hkeccak)) ?_
  refine RelCT.seq (prfs_tr W v) ?_
  refine RelCT.seq (se_tr W v) ?_
  refine RelCT.seq (rowsM_tr W WM T v hK hb hpb) ?_
  exact RelCT.mono epi_trM (fun _ _ h => h) fun _ _ _ => trivial

end VG.Proof.MlKem.X86_64
