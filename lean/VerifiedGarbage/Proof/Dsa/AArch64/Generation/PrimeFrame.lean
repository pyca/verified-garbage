module

public import VerifiedGarbage.Proof.Bignum.WorkFrame
public import VerifiedGarbage.Proof.Dsa.AArch64.Generation.PrimeSetup
public import VerifiedGarbage.Proof.Dsa.AArch64.Generation.PrimeState
import VerifiedGarbage.Proof.Dsa.AArch64.Generation.SourceFrame
import VerifiedGarbage.Proof.Framework.Omega


/-! External tape and witness writes preserve all prepared workspace words. -/
@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public
open VG.Impl.Rsa.AArch64 VG.Impl.Rsa.AArch64.Keys VG.Impl.RsaKeyGen.AArch64.Candidate
open VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.Rsa.AArch64 VG.Proof.RsaKeyGen.AArch64

theorem ModulusReady.of_words {s t : State} {B : Addr} {Z w N : Nat}
    (h : ModulusReady s B Z w N) (hEZ : slot w aE + 8 * (w + 2) ≤ Z)
    (hm : ∀ d, d + 8 ≤ Z → word t.mem B d = word s.mem B d)
    (hwr : t.wr = s.wr) (h0 : t.gpr .x0 = B) : ModulusReady t B Z w N := by
  have h256 := h.ws.h256
  have hw := h.ws.w1
  have fixed (a : Nat) (ha : a < 16) : wv t.mem B (slot w a) w = wv s.mem B (slot w a) w := by
    have hb := h.ws.sl ha
    exact wv_congr fun i hi => hm _ (by omega_using [hb, hi])
  refine ⟨⟨h.ws.scr.congr hwr, h0,
    (hm _ (by simp only [sW]; omega_using [h256])).trans h.ws.hw,
    (hm _ (by simp only [sStride, sFn]; omega_using [h256])).trans h.ws.hS,
    fun j hj => (hm _ (by simp only [sArr]; omega_using [h256, hj])).trans (h.ws.harr j hj),
    h.ws.hZ, h.ws.w1, h.ws.w2⟩, ?_, (fixed aN (by decide)).trans h.modulus,
    (fixed aOne (by decide)).trans h.one, (fixed aR2 (by decide)).trans h.r2,
    (fixed aR1 (by decide)).trans h.r1, (fixed aRm1 (by decide)).trans h.rm1, ⟨?_, ?_⟩⟩
  · rw [hm _ (by have := h.ws.sl (show aN < 16 by decide); omega_using [this]),
      hm _ (by simp only [sMinv]; omega_using [h256])]
    exact h.inverse
  · have he : wv t.mem B (slot w aE) w = wv s.mem B (slot w aE) w :=
      wv_congr fun i hi => hm _ (by omega_using [hEZ, hi])
    exact he.trans h.exponent.e
  · exact (hm (slot w aE + 8 * w) (by omega_using [hEZ])).trans h.exponent.l

end VG.Proof.Dsa.AArch64.Generation

end

/-! # The loop's immutable arguments survive one draw and round -/

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public
open VG.Impl.RsaKeyGen.AArch64.Candidate
open VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Proof.RsaKeyGen.AArch64

def primeExtras (P : PrimeParams) : List Region := [⟨P.p, P.len⟩]

theorem PrimeParams.z256 (P : PrimeParams) : 256 ≤ P.Z := by
  exact Nat.le_trans (Nat.le_add_right 256 (28 * (8 * (P.w + 2)))) P.room

theorem PrimeParams.exponentRoom (P : PrimeParams) : slot P.w aE + 8 * (P.w + 2) ≤ P.Z := by
  have he : slot P.w aE + 8 * (P.w + 2) = slot P.w 28 := by
    simp only [slot, hdrBytes, aE]; omega_arith
  rw [he]; exact P.room

theorem PrimeParams.extras_disjoint (P : PrimeParams) :
    ∀ r ∈ primeExtras P, Region.Disjoint ⟨P.B, P.Z⟩ r := by
  intro r hr
  change r ∈ [⟨P.p, P.len⟩] at hr
  rw [List.mem_singleton.mp hr]
  exact P.bufferSeparate

theorem PrimeParams.tape_extras (P : PrimeParams) :
    ∀ r ∈ primeExtras P, Region.Disjoint ⟨P.rp, P.rand.length⟩ r := by
  intro r hr
  change r ∈ [⟨P.p, P.len⟩] at hr
  rw [List.mem_singleton.mp hr]
  exact P.tapeBuffer

theorem prime_frame_word {P : PrimeParams} {m m' : Mem} {rs : List (Nat × Nat)} {k : Nat}
    (hn : P.B.toNat + P.Z ≤ 2 ^ 64) (hf : WorkFrame P.B rs (primeExtras P) m m')
    (hk : k < 32) (hh : ∀ r ∈ rs, 8 * k + 8 ≤ r.1 ∨ r.1 + r.2 ≤ 8 * k) :
    word m' P.B (8 * k) = word m P.B (8 * k) :=
  hf.word_eq hh (by have := P.z256; omega_using [hk, this]) hn P.extras_disjoint

theorem PrimeState.advance {P : PrimeParams} {used used' : Nat} {s t : State}
    {rs : List (Nat × Nat)} (h : PrimeState P used s)
    (ht : ModulusReady t P.B P.Z P.w P.N)
    (hu : word t.mem P.B (8 * kUsed) = BitVec.ofNat 64 used')
    (hf : WorkFrame P.B rs (primeExtras P) s.mem t.mem) (hk : Keep mmRegs s t)
    (hr : ∀ r ∈ rs, r.1 + r.2 ≤ P.Z)
    (hh : ∀ k ∈ [kOut, kUsedP, kLen, kRand, kRandLen, kChecks], ∀ r ∈ rs,
      8 * k + 8 ≤ r.1 ∨ r.1 + r.2 ≤ 8 * k) : PrimeState P used' t := by
  have hword : ∀ k ∈ [kOut, kUsedP, kLen, kRand, kRandLen, kChecks],
      word t.mem P.B (8 * k) = word s.mem P.B (8 * k) := by
    intro k hmem
    have hk32 : k < 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact prime_frame_word h.ready.ws.scr.nowrap hf hk32 (hh k hmem)
  refine ⟨ht, ?_, ?_, ?_, ?_, ?_, hu, ?_, ?_, ?_⟩
  · exact (hword kOut (by simp)).trans h.ptr
  · exact (hword kUsedP (by simp)).trans h.len
  · exact (hword kLen (by simp)).trans h.draw
  · exact (hword kRand (by simp)).trans h.rand
  · exact (hword kRandLen (by simp)).trans h.randLen
  · exact (hword kChecks (by simp)).trans h.checks
  · exact source_of_work h.source hf hr P.tape_extras P.randMax hk
  · intro i hi
    rw [hk.wr]
    exact h.writable i hi

theorem PrimeState.of_mem {P : PrimeParams} {used : Nat} {s t : State}
    (h : PrimeState P used s) (hm : t.mem = s.mem) (hk : Keep mmRegs s t) : PrimeState P used t := by
  have ht := h.ready.of_words P.exponentRoom (fun d _ => by rw [hm]) hk.wr
    ((hk.gpr .x0 (by decide)).trans h.ready.ws.x0)
  exact h.advance (rs := []) ht (by rw [hm]; exact h.used)
    (by rw [hm]; exact WorkFrame.refl _ _ _ _) hk (by simp) (by simp)

end VG.Proof.Dsa.AArch64.Generation
