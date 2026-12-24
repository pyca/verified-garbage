module

public import VerifiedGarbage.Proof.MlKem.AArch64.KgA
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
public import VerifiedGarbage.Proof.MlKem.AArch64.KgH.Pair
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Pair
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairNew
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.KgLast
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Output
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.Output
import VerifiedGarbage.Proof.MlKem.CoeffW
import VerifiedGarbage.Proof.MlKem.Mem

-- separate module: its proofs cost more than their imports, and `Correct` changes with every top-level layout
/-! # Key generation's pairs whose third state computes something else than `ek`'s hash

The first two pairs of key generation's matrix absorb no block of `ek`
(`Kem16.hashedBy`): `Kem16P.kgPairP` computes `PRF₂(σ, 3p)`, …,
`PRF₂(σ, 3p + 2)` in the third state of their `x3` calls instead, into the
buffers from `KG.TP`. `FInv n c`: after `G`, `n` entries of `Â` and the
first `c` PRF outputs in their buffers. `first_step`: a pair keeps it.

Where the matrix has an odd number of entries, the second pair computes the first
three blocks of the final entry's stream instead (`xof_step`), and the third, one
PRF output and the first two blocks of `ek` (`mix_step`); `lastX_step` samples the
final entry from those three blocks. -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.KeyGen
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KG VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt stateAt)
open VG.Proof.MlKem.AArch64.Optimized
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Hybrid (TStk frame)
open VG.Proof.MlKem.AArch64.Kem16P (PrfInput bufR bufAt PairPOutcomeW pairWritesP)

variable {P : KemLay}

/-- Buffer `N` holds `PRF₂(σ, N)`. -/
def PrfK (P : KemLay) (s₀ : State) (m : Mem) (N : Nat) : Prop :=
  bytesAt m (kA s₀ 3 + BitVec.ofNat 64 (TP P + 168 * N)) 128 =
    prf 2 (KPke.kgSigma P.params (dB s₀)) (BitVec.ofNat 8 N)

/-- After `G`: `n` entries of `Â` and the first `c` PRF outputs. -/
structure FInv (P : KemLay) (s₀ : State) (n c : Nat) (s : State) : Prop where
  b : BInvW P s₀ n s
  prf : ∀ N < c, PrfK P s₀ s.mem N
  tables : Tables s
  tstk : TStk s

theorem FInv.zero {s₀ s : State} (h : AfterA P s₀ s) (ta : Tables s) (tk : TStk s) : FInv P s₀ 0 0 s :=
  ⟨⟨h.kb, h.rho, h.sig,
    by rw [h.x24, ite_eq_left (show allOk P s₀ 0 from fun e he => absurd he (Nat.not_lt_zero e))],
    fun e he => absurd he (Nat.not_lt_zero e), fun e he => absurd he (Nat.not_lt_zero e)⟩,
    fun N hN => absurd hN (Nat.not_lt_zero N), ta, tk⟩

/-- Two regions of `scratch`. -/
theorem sdisjK {s₀ : State} (hp : Pre P s₀) {o₁ l₁ o₂ l₂ : Nat} (f₁ : o₁ + l₁ ≤ kL P 3) (f₂ : o₂ + l₂ ≤ kL P 3)
    (h : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) : (R (kA s₀) 3 o₁ l₁).Disjoint (R (kA s₀) 3 o₂ l₂) :=
  hp.args.rdisj (by decide) (by decide) f₁ f₂ (.inr h)

/-- What a pair of key generation computing PRF outputs needs beyond `Paired.BeginInput`. -/
theorem prf_inputK {s₀ s : State} (hp : Pre P s₀) (hk : Stk128K P s₀) {e N₀ : Nat}
    (he : e + 1 < P.k * P.k) (hN : N₀ + 3 ≤ 6) (h : KB P s₀ s) (tk : TStk s) (mt : MatrixTable P s₀ s) :
    PrfInput (kA s₀ 3 + BitVec.ofNat 64 SS) (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * e))
      (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * (e + 1))) (s.syms "VG_MLKEM_REJ_SHUFFLE") (kA s₀ 3)
      (kA s₀ 3 + BitVec.ofNat 64 SG) (kA s₀ 3 + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N₀)) s := by
  have hw := hp.wf
  have tp : TP P = AH + 544 * (P.k * P.k) + 544 * P.k + 544 := rfl
  have sv : SV P = TP P + 1088 := rfl
  have hsv := hp.sv
  have cst : 200 ≤ SG ∧ SG + 32 ≤ SS ∧ SS + 2048 ≤ AH := by decide
  have fS : 0 + 200 ≤ kL P 3 := by omega_using [hsv, sv, tp, cst]
  have fP : SS + 2048 ≤ kL P 3 := by omega_using [hsv, sv, tp, cst]
  have fR : SG + 32 ≤ kL P 3 := by omega_using [hsv, sv, tp, cst]
  have fB : TP P + 168 * N₀ + 504 ≤ kL P 3 := by omega_using [hsv, sv, tp, cst, hN]
  have f1 : AH + 544 * e + 544 ≤ kL P 3 := by omega_using [hsv, sv, tp, cst, he]
  have f2 : AH + 544 * (e + 1) + 544 ≤ kL P 3 := by omega_using [hsv, sv, tp, cst, he]
  have x0 : SS + 2048 ≤ TP P + 168 * N₀ := by omega_using [tp, cst]
  have x1 : SG + 32 ≤ TP P + 168 * N₀ := by omega_using [tp, cst]
  have x2 : AH + 544 * (e + 1) + 544 ≤ TP P + 168 * N₀ := by omega_using [tp, cst, he]
  simp only [Impl.MlKem.AArch64.Kem16P.bufOff]
  refine ⟨⟨cov_w hp h (b := 3) (by decide) fP, by rw [stR_scratch]; exact cov_w hp h (b := 3) (by decide) fS,
    by rw [h.sp]; exact hk.sp, by rw [stR_scratch]; exact sdisjK hp fS fP (.inl (by omega_using [cst])),
    by rw [h.sp]; exact hk.R (by decide) fP, by rw [h.sp, stR_scratch]; exact hk.R (by decide) fS,
    cov_r hp h (b := 3) (by decide) fR, by rw [stR_scratch]; exact sdisjK hp fS fR (.inl (by omega_using [cst])),
    sdisjK hp fP fR (.inr (by omega_using [cst])), by rw [h.sp]; exact hk.R (by decide) fR,
    cov_w hp h (b := 3) (by decide) fB, by rw [stR_scratch]; exact sdisjK hp fS fB (.inl (by omega_using [cst, x1])),
    sdisjK hp fP fB (.inl x0), by rw [h.sp]; exact hk.R (by decide) fB,
    sdisjK hp fR fB (.inl x1)⟩,
    h.x27, by rw [stR_scratch]; exact mt.apart.sub_right (R.sub fS), tk.shuffle,
    by rw [stR_scratch]; exact sdisjK hp f1 fS (.inr (by omega_using [cst])),
    by rw [stR_scratch]; exact sdisjK hp f2 fS (.inr (by omega_using [cst])),
    sdisjK hp f1 fB (.inl (by omega_using [x2])), sdisjK hp f2 fB (.inl x2),
    mt.apart.sub_right (R.sub fB)⟩

/-- What a pair of key generation computing PRF outputs from `N₀` writes. -/
abbrev pairWritesK (P : KemLay) (s₀ : State) (e N₀ : Nat) : List Region :=
  pairWritesP (kA s₀ 3 + BitVec.ofNat 64 SS) (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * e))
    (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * (e + 1))) (kA s₀ 3) s₀.sp
    (kA s₀ 3 + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N₀))

theorem pairK_far {s₀ : State} (hp : Pre P s₀) (hk : Stk128K P s₀) {e N₀ : Nat} (he : e + 1 < P.k * P.k)
    (hN : N₀ + 3 ≤ 6) {b o l : Nat} (hb : b < 4) (hf : o + l ≤ kL P b)
    (hs : b ≠ 3 ∨ ((o + l ≤ SS ∨ SS + 2048 ≤ o) ∧ (o + l ≤ AH + 544 * e ∨ AH + 544 * (e + 2) ≤ o) ∧ 200 ≤ o ∧
      (o + l ≤ TP P + 168 * N₀ ∨ TP P + 168 * N₀ + 504 ≤ o))) :
    ∀ r ∈ pairWritesK P s₀ e N₀, (R (kA s₀) b o l).Disjoint r := by
  have hw := hp.wf
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact pairH_far hp hk he hb hf (by rcases hs with hs | hs; exacts [.inl hs, .inr ⟨hs.1, hs.2.1, hs.2.2.1⟩]) r hr
  · rw [List.mem_singleton.mp hr]
    show (R (kA s₀) b o l).Disjoint (R (kA s₀) 3 (TP P + 168 * N₀) 504)
    exact hp.args.rdisj hb (by decide) hf (by kl) (by rcases hs with hs | hs; exacts [.inl hs, .inr hs.2.2.2])

/-- The writes of a pair computing PRF outputs lie in `scratch` and the frame. -/
theorem pairK_wr {s₀ s : State} (hp : Pre P s₀) (hk : KB P s₀ s) {e N₀ : Nat} (he : e + 1 < P.k * P.k)
    (hN : N₀ + 3 ≤ 6) : ∀ q ∈ pairWritesK P s₀ e N₀, ∃ q' ∈ s.wr ++ [frame s.sp], Region.Sub q q' := by
  have hw := hp.wf
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact pairH_wr hp hk he q hq
  · rw [List.mem_singleton.mp hq]
    have sc : (⟨kA s₀ 3, kL P 3⟩ : Region) ∈ s.wr ++ [frame s.sp] := by rw [hk.wr, hp.wr]; simp
    exact ⟨_, sc, R.sub (A := kA s₀) (b := 3) (o := TP P + 168 * N₀) (l := 504) (by kl)⟩

/-- The matrix's invariant after a pair computing PRF outputs (as `BInvW.pairedH`). -/
theorem BInvW.pairedK {s₀ s t : State} (hp : Pre P s₀) (hk : Stk128K P s₀) {e N₀ m : Nat}
    (he : e + 1 < P.k * P.k) (hN : N₀ + 3 ≤ 6) (h : BInvW P s₀ e s) {Rr : Addr}
    (ht : PairPOutcomeW (matSeed (rhoK P s₀) (e / P.k) (e % P.k))
      (matSeed (rhoK P s₀) ((e + 1) / P.k) ((e + 1) % P.k))
      (kA s₀ 3 + BitVec.ofNat 64 SS) (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * e))
      (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * (e + 1))) (kA s₀ 3) Rr
      (kA s₀ 3 + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N₀)) N₀ m s t) :
    BInvW P s₀ (e + 2) t := by
  have hw := hp.wf
  have fr : Frame (pairWritesK P s₀ e N₀) s.mem t.mem := by
    have f := ht.frame; rw [h.kb.sp] at f; exact f
  have far {b o l : Nat} (hb : b < 4) (hf : o + l ≤ kL P b) hs := pairK_far hp hk he hN hb hf hs
  have old {i : Nat} (hi : i < e) := far (b := 3) (o := AH + 544 * i) (l := 544)
    (by decide) (by simp only [kL]; lom) (.inr ⟨.inr (by lom), .inl (by lom), by lom, .inl (by lom)⟩)
  have kbt : KB P s₀ t := h.kb.frame ht.keep fr (by decide) fun r hr =>
    ⟨far (b := 3) (o := SV P) (l := 48) (by decide) hp.sv
      (.inr ⟨.inr (by lom), .inr (by lom), by lom, .inr (by lom)⟩) r hr,
     far (b := 0) (o := 0) (l := 64) (by decide) (by kl) (.inl (by decide)) r hr⟩
  refine ⟨kbt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bytesAt_frame fr (far (by decide) (by kl) (.inr ⟨.inl (by lom), .inl (by lom), by lom, .inl (by lom)⟩))
      (by decide)]
    exact h.rho
  · rw [bytesAt_frame fr (far (by decide) (by kl) (.inr ⟨.inl (by lom), .inl (by lom), by lom, .inl (by lom)⟩))
      (by decide)]
    exact h.sig
  · have hall : allOk P s₀ (e + 2) ↔ (allOk P s₀ e ∧
        (sampleNTT 280 (matSeed (rhoK P s₀) (e / P.k) (e % P.k))).isSome) ∧
        (sampleNTT 280 (matSeed (rhoK P s₀) ((e + 1) / P.k) ((e + 1) % P.k))).isSome := by
      rw [show e + 2 = (e + 1) + 1 by omega_arith, allOk_succ, allOk_succ]
    rw [ht.status, h.acc]
    by_cases ha : allOk P s₀ e <;>
      by_cases hb : (sampleNTT 280 (matSeed (rhoK P s₀) (e / P.k) (e % P.k))).isSome <;>
      by_cases hc : (sampleNTT 280 (matSeed (rhoK P s₀) ((e + 1) / P.k) ((e + 1) % P.k))).isSome <;>
      simp [hall, ha, hb, hc]
  · intro i hi
    rcases (by omega_arith : i < e ∨ i = e ∨ i = e + 1) with hi | rfl | rfl
    · exact reducedW_frame fr (old hi) (h.red i hi)
    · exact ht.reducedLeft
    · exact ht.reducedRight
  · intro i hi
    rcases (by omega_arith : i < e ∨ i = e ∨ i = e + 1) with hi | rfl | rfl
    · rw [aAtW, polyAtW_frame fr (old hi)]; exact h.res i hi
    · exact ht.left
    · exact ht.right

/-- **Pair `p < 2`** of key generation's matrix, computing `PRF₂(σ, 3p)`, …, `PRF₂(σ, 3p + 2)`. -/
theorem first_step {s₀ s : State} (hp : Pre P s₀) (hk : Stk128K P s₀) {p : Nat} (hp2 : p < 2)
    (hk3 : 3 ≤ P.k) (H : FInv P s₀ (2 * p) (3 * p) s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.kgPairP sha3 P p) s (FInv P s₀ (2 * p + 2) (3 * p + 3)) := by
  have hw := hp.wf
  have kb := H.b.kb
  have hf := hw.facts
  have hkk : P.k * P.k ≤ 16 := hf.2.2.1
  have he : 2 * p + 1 < P.k * P.k := by
    have := Nat.mul_le_mul hk3 hk3; omega_arith
  have hN : 3 * p + 3 ≤ 6 := by omega_arith
  have hoa : AH + 544 * (2 * p) < 65536 := by simp only [KG.AH]; omega_arith
  have hob : AH + 544 * (2 * p + 1) < 65536 := by simp only [KG.AH]; omega_arith
  have hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (3 * p + 2) < 65536 := by
    have h3 := kL_le hw 3
    have hsv := hp.sv
    have sv : SV P = TP P + 1088 := rfl
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff]; omega_using [h3, hsv, sv, hp2]
  have hk1 : 0 < P.k := by omega_arith
  have hk2 : P.k ≤ 256 := by omega_arith
  have mt := matrixTable_of hp kb H.tables
  have pin := pair_input hp he kb mt
  have hin := prf_inputK hp hk he hN kb H.tstk mt
  unfold Impl.MlKem.AArch64.Kem16P.kgPairP
  rw [Kem16P.pairP_iff]
  refine WP.mono_syms (Kem16P.pairPCode_ok (sha3 := sha3) P SG (TP P) (a := 2 * p) (N₀ := 3 * p) (m := 3) (by omega_arith) hbo
    (by decide) (by decide) hoa hob pin hin rfl (by decide) rfl
    (by rw [H.b.acc]; split; exacts [Or.inr rfl, Or.inl rfl])) fun t ht sy => ?_
  have post := ht.outcome hk1 hk2
  simp only [Paired.seedBytes, H.b.rho] at post
  have fr : Frame (pairWritesK P s₀ (2 * p) (3 * p)) s.mem t.mem := by
    have f := post.frame; rw [kb.sp] at f; exact f
  have bt := BInvW.pairedK hp hk he hN H.b post
  refine ⟨bt, fun N hN' => ?_, ?_, H.tstk.of sy (by rw [bt.kb.sp, kb.sp])⟩
  · by_cases hlt : N < 3 * p
    · unfold PrfK
      rw [bytesAt_frame fr (pairK_far hp hk he hN (b := 3) (o := TP P + 168 * N) (l := 128) (by decide) (by kl)
        (.inr ⟨.inr (by lom), .inr (by lom), by lom, .inl (by omega_arith)⟩)) (by decide)]
      exact H.prf N hlt
    · have hk' : N - 3 * p < min 3 3 := by omega_arith
      have pr := post.prf (N - 3 * p) hk'
      rw [show 3 * p + (N - 3 * p) = N by omega_arith] at pr
      have ob := Noise.output_prf (by omega_arith) pr
      rw [H.b.sig] at ob
      unfold PrfK
      refine Eq.trans (congrArg (fun a => bytesAt t.mem a 128) ?_) ob
      simp only [bufAt, Impl.MlKem.AArch64.Kem16P.bufOff]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show TP P + 168 * (3 * p) + 168 * (N - 3 * p) = TP P + 168 * N by omega_arith]
  · exact Hybrid.tables_frame128 H.tables H.tstk sy post.keep.rd post.keep.wr post.keep.sp
      (fr.sub (pairK_wr hp kb he hN))

/-! ## An odd matrix: the final entry's stream beside the second pair

`xof_step`: `Kem16P.kgPairXof` samples entries 2 and 3 and leaves the final entry's three
blocks in its place (`XofK`). `mix_step`: `Kem16P.kgPairMix`, after the first row of `t̂`,
samples entries 4 and 5, computes `PRF₂(σ, 5)` and absorbs the first two blocks of `ek`.
`lastX_step`: `Kem16P.kgLast` samples the final entry from its blocks. -/

/-- The writes of a pair whose main squeezes also write `l` bytes of `scratch` from `x`. -/
abbrev pairWritesKX (s₀ : State) (e x l : Nat) : List Region := pairWritesH s₀ e ++ [R (kA s₀) 3 x l]

theorem pairX_far {s₀ : State} (hp : Pre P s₀) (hk : Stk128K P s₀) {e x lx : Nat} (he : e + 1 < P.k * P.k)
    (fx : x + lx ≤ kL P 3) {b o l : Nat} (hb : b < 4) (hf : o + l ≤ kL P b)
    (hs : b ≠ 3 ∨ (((o + l ≤ SS ∨ SS + 2048 ≤ o) ∧ (o + l ≤ AH + 544 * e ∨ AH + 544 * (e + 2) ≤ o) ∧ 200 ≤ o) ∧
      (o + l ≤ x ∨ x + lx ≤ o))) :
    ∀ r ∈ pairWritesKX s₀ e x lx, (R (kA s₀) b o l).Disjoint r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact pairH_far hp hk he hb hf (hs.imp id And.left) r hr
  · rw [List.mem_singleton.mp hr]
    exact hp.args.rdisj hb (by decide) hf fx (hs.imp id And.right)

theorem pairX_wr {s₀ s : State} (hp : Pre P s₀) (hk : KB P s₀ s) {e x l : Nat} (he : e + 1 < P.k * P.k)
    (fx : x + l ≤ kL P 3) : ∀ q ∈ pairWritesKX s₀ e x l, ∃ q' ∈ s.wr ++ [frame s.sp], Region.Sub q q' := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact pairH_wr hp hk he q hq
  · rw [List.mem_singleton.mp hq]
    have sc : (⟨kA s₀ 3, kL P 3⟩ : Region) ∈ s.wr ++ [frame s.sp] := by rw [hk.wr, hp.wr]; simp
    exact ⟨_, sc, R.sub (A := kA s₀) (b := 3) fx⟩

/-- The matrix's invariant after such a pair (as `BInvW.pairedH`). -/
theorem BInvW.pairedX {s₀ s t : State} (hp : Pre P s₀) (hk : Stk128K P s₀) {e x l : Nat} {J : Mem → Prop}
    (he : e + 1 < P.k * P.k) (hx : AH + 544 * (e + 2) ≤ x) (fx : x + l ≤ SV P) (h : BInvW P s₀ e s)
    (ht : Kem16P.PairXPost (matSeed (rhoK P s₀) (e / P.k) (e % P.k))
      (matSeed (rhoK P s₀) ((e + 1) / P.k) ((e + 1) % P.k))
      (kA s₀ 3 + BitVec.ofNat 64 SS) (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * e))
      (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * (e + 1))) (kA s₀ 3) [R (kA s₀) 3 x l] J s t) :
    BInvW P s₀ (e + 2) t ∧ Frame (pairWritesKX s₀ e x l) s.mem t.mem := by
  have hw := hp.wf
  have hsv := hp.sv
  obtain fx3 : x + l ≤ kL P 3 := by omega_using [fx, hsv]
  obtain fr : Frame (pairWritesKX s₀ e x l) s.mem t.mem := by
    have f := ht.frame; rw [h.kb.sp] at f; exact f
  have far {b o l' : Nat} (hb : b < 4) (hf : o + l' ≤ kL P b) hs := pairX_far hp hk he fx3 hb hf hs
  have old {i : Nat} (hi : i < e) := far (b := 3) (o := AH + 544 * i) (l' := 544)
    (by decide) (by simp only [kL]; lom) (.inr ⟨⟨.inr (by lom), .inl (by lom), by lom⟩, .inl (by lom)⟩)
  have kbt : KB P s₀ t := h.kb.frame ht.keep fr (by decide) fun r hr =>
    ⟨far (b := 3) (o := SV P) (l' := 48) (by decide) hp.sv
      (.inr ⟨⟨.inr (by lom), .inr (by lom), by lom⟩, .inr fx⟩) r hr,
     far (b := 0) (o := 0) (l' := 64) (by decide) (by kl) (.inl (by decide)) r hr⟩
  refine ⟨⟨kbt, ?_, ?_, ?_, ?_, ?_⟩, fr⟩
  · rw [bytesAt_frame fr (far (by decide) (by kl) (.inr ⟨⟨.inl (by lom), .inl (by lom), by lom⟩, .inl (by lom)⟩))
      (by decide)]
    exact h.rho
  · rw [bytesAt_frame fr (far (by decide) (by kl) (.inr ⟨⟨.inl (by lom), .inl (by lom), by lom⟩, .inl (by lom)⟩))
      (by decide)]
    exact h.sig
  · obtain hall : allOk P s₀ (e + 2) ↔ (allOk P s₀ e ∧
        (sampleNTT 280 (matSeed (rhoK P s₀) (e / P.k) (e % P.k))).isSome) ∧
        (sampleNTT 280 (matSeed (rhoK P s₀) ((e + 1) / P.k) ((e + 1) % P.k))).isSome := by
      rw [show e + 2 = (e + 1) + 1 by omega_arith, allOk_succ, allOk_succ]
    rw [ht.status, h.acc]
    by_cases ha : allOk P s₀ e <;>
      by_cases hb : (sampleNTT 280 (matSeed (rhoK P s₀) (e / P.k) (e % P.k))).isSome <;>
      by_cases hc : (sampleNTT 280 (matSeed (rhoK P s₀) ((e + 1) / P.k) ((e + 1) % P.k))).isSome <;>
      simp [hall, ha, hb, hc]
  · intro i hi
    rcases (by omega_arith : i < e ∨ i = e ∨ i = e + 1) with hi | rfl | rfl
    · exact reducedW_frame fr (old hi) (h.red i hi)
    · exact ht.reducedLeft
    · exact ht.reducedRight
  · intro i hi
    rcases (by omega_arith : i < e ∨ i = e ∨ i = e + 1) with hi | rfl | rfl
    · rw [aAtW, polyAtW_frame fr (old hi)]; exact h.res i hi
    · exact ht.left
    · exact ht.right

/-- What such a pair needs beyond `Paired.BeginInput`. -/
theorem inputX_K {s₀ s : State} (hp : Pre P s₀) (hk : Stk128K P s₀) {e x l : Nat} (he : e + 1 < P.k * P.k)
    (hx : AH + 544 * (e + 2) ≤ x) (fx : x + l ≤ kL P 3) (h : KB P s₀ s) (tk : TStk s) (mt : MatrixTable P s₀ s) :
    Kem16P.InputX (kA s₀ 3 + BitVec.ofNat 64 SS) (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * e))
      (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * (e + 1))) (s.syms "VG_MLKEM_REJ_SHUFFLE") (kA s₀ 3)
      [R (kA s₀) 3 x l] s := by
  have hw := hp.wf
  obtain i := hash_inputK hp hk he h tk mt
  obtain a := i.lay
  refine ⟨⟨a.scratch, a.state, a.sp, a.dSP, a.fP, a.fS, fun r hr => ?_⟩, i.h28, i.tS, i.tF, fun r hr => ?_⟩
  · rw [List.mem_singleton.mp hr]; exact sdisjK hp (by kl) fx (.inl (by lom))
  · rw [List.mem_singleton.mp hr]; exact mt.apart.sub_right (R.sub fx)

/-- The final entry of an odd matrix comes after the third pair. -/
theorem lastIdx_facts (h3 : P.k = 3) : Impl.MlKem.AArch64.Kem16P.lastIdx P = 8 ∧ P.k * P.k = 9 := by
  simp only [Impl.MlKem.AArch64.Kem16P.lastIdx, h3]; decide

theorem xof_layK {s₀ s : State} (hp : Pre P s₀) (hk : Stk128K P s₀) (h3 : P.k = 3) (h : KB P s₀ s) (tk : TStk s)
    (mt : MatrixTable P s₀ s) :
    Kem16P.XofLay (Impl.MlKem.AArch64.Kem16.kgSrc P) (kA s₀ 3 + BitVec.ofNat 64 SS) (kA s₀ 1) (kA s₀ 3)
      (kA s₀ 3 + BitVec.ofNat 64 SB)
      (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P)) s := by
  have hw := hp.wf
  obtain ⟨hl, h9⟩ := lastIdx_facts h3
  rw [hl]
  obtain fA : AH + 544 * 8 + 544 ≤ kL P 3 := matrixEntry_fit (e := 8) hw (by omega_using [h9])
  obtain fX : AH + 544 * 8 + 504 ≤ kL P 3 := by omega_using [fA]
  obtain fS : 0 + 200 ≤ kL P 3 := by kl
  obtain fR : SB + 32 ≤ kL P 3 := by kl
  obtain cst : 200 ≤ SB ∧ SB + 32 ≤ SS ∧ SS ≤ AH + 544 * 8 := by decide
  obtain sq := (hash_inputK hp hk (e := 2) (by omega_using [h9]) h tk mt).lay
  refine ⟨(inputX_K hp hk (e := 2) (by omega_using [h9]) (by decide) fX h tk mt).lay, sq, h.x27, rfl,
    cov_r hp h (b := 3) (by decide) fR, ?_, sdisjK hp (by kl) fR (.inr (by omega_using [cst])),
    by rw [h.sp]; exact hk.R (by decide) fR, sdisjK hp fR fX (.inl (by omega_using [cst])),
    cov_w hp h (b := 3) (by decide) fX, ?_, by rw [h.sp]; exact hk.R (by decide) fX⟩
  · rw [stR_scratch]; exact sdisjK hp fS fR (.inl (by omega_using [cst]))
  · rw [stR_scratch]; exact sdisjK hp fS fX (.inl (by decide))

theorem mix_layK {s₀ s : State} (hp : Pre P s₀) (hk : Stk128K P s₀) (h3 : P.k = 3) (h : KB P s₀ s) (tk : TStk s)
    (mt : MatrixTable P s₀ s) :
    Kem16P.MixLay (Impl.MlKem.AArch64.Kem16.kgSrc P) (kA s₀ 3 + BitVec.ofNat 64 SS) (kA s₀ 1) (kA s₀ 3)
      (kA s₀ 3 + BitVec.ofNat 64 SG)
      (kA s₀ 3 + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 5)) s := by
  have hw := hp.wf
  obtain ⟨-, h9⟩ := lastIdx_facts h3
  have hsv := hp.sv
  obtain tp : TP P = AH + 544 * 9 + 544 * 3 + 544 := by
    rw [show TP P = AH + 544 * (P.k * P.k) + 544 * P.k + 544 from rfl, h9, h3]
  have sv : SV P = TP P + 1088 := rfl
  simp only [Impl.MlKem.AArch64.Kem16P.bufOff]
  obtain fX : TP P + 168 * 5 + 128 ≤ kL P 3 := by omega_using [hsv, sv]
  obtain fS : 0 + 200 ≤ kL P 3 := by kl
  obtain fR : SG + 32 ≤ kL P 3 := by kl
  obtain fE : 0 + kL P 1 ≤ kL P 1 := by omega_using []
  obtain cst : 200 ≤ SG ∧ SG + 32 ≤ SS ∧ SS ≤ AH ∧ 200 ≤ AH := by decide
  obtain i := hash_inputK hp hk (e := 4) (by omega_using [h9]) h tk mt
  refine ⟨(inputX_K hp hk (e := 4) (by omega_using [h9]) (by omega_using [tp]) fX h tk mt).lay, i.lay, i.h25, h.x27, rfl,
    cov_r hp h (b := 3) (by decide) fR, ?_, sdisjK hp (by kl) fR (.inr (by omega_using [cst])),
    by rw [h.sp]; exact hk.R (by decide) fR,
    cov_w hp h (b := 3) (by decide) fX, ?_, by rw [h.sp]; exact hk.R (by decide) fX,
    sdisjK hp fR fX (.inl (by omega_using [cst, tp])), ?_⟩
  · rw [stR_scratch]; exact sdisjK hp fS fR (.inl (by omega_using [cst]))
  · rw [stR_scratch]; exact sdisjK hp fS fX (.inl (by omega_using [cst, tp]))
  · obtain ek : (⟨kA s₀ 1, (Impl.MlKem.AArch64.Kem16.kgSrc P).len⟩ : Region) = R (kA s₀) 1 0 (kL P 1) := ekR s₀
    rw [ek]
    exact hp.args.rdisj (by decide) (by decide) fE fX (.inl (by decide))

/-- Blocks of a stream through writes apart from them. -/
theorem blocks_frame {m m' : Mem} {p : Addr} {k : Nat} (hk : k ≤ 3) {A : Spec.Sha3.State} {rs : List Region}
    (h : Paired.Blocks m p k A) (hf : Frame rs m m') (hd : ∀ r ∈ rs, (Paired.streamR p).Disjoint r) :
    Paired.Blocks m' p k A := by
  intro j hj i hi
  show m'.readW (Paired.blockAt p j + BitVec.ofNat 64 (8 * i)) 64 = _
  rw [hf.readW (r := Paired.rateR21 (Paired.blockAt p j)) (Offset.contains_base _ (by omega_arith) (by omega_arith))
    (fun r hr => (hd r hr).sub_left (Paired.block_sub p (by omega_arith))) (by decide)]
  exact h j hj i hi

/-- The first parse keeps what the pair's main squeezes squeezed beside it. -/
theorem xofJ_frame {s₀ : State} (hp : Pre P s₀) (h3 : P.k = 3) {S : Spec.Sha3.State} (m m' : Mem)
    (hf : Frame (pairWrites s₀ 2) m m')
    (h : Kem16P.XofJ (kA s₀ 3) (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P)) S 3 m) :
    Kem16P.XofJ (kA s₀ 3) (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P)) S 3 m' := by
  have hw := hp.wf
  obtain ⟨hl, h9⟩ := lastIdx_facts h3
  rw [hl] at h ⊢
  obtain fA : AH + 544 * 8 + 544 ≤ kL P 3 := matrixEntry_fit (e := 8) hw (by omega_using [h9])
  refine ⟨blocks_frame (by decide) h.1 hf (pair_far hp (by omega_using [h9]) (b := 3) (o := AH + 544 * 8) (l := 504)
    (by decide) (by omega_using [fA]) (.inr ⟨.inr (by decide), .inr (by decide)⟩)), fun hk => ?_⟩
  rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame hf (by
    rw [stR_scratch]
    exact pair_far hp (by omega_using [h9]) (by decide) (by kl) (.inr ⟨.inl (by decide), .inl (by decide)⟩))]
  exact h.2 hk

/-- **The second pair of an odd matrix**, squeezing the final entry's stream. -/
theorem xof_step {s₀ s : State} (hp : Pre P s₀) (hk : Stk128K P s₀) (h3 : P.k = 3) (H : FInv P s₀ 2 3 s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.kgPairXof sha3 P) s fun t => FInv P s₀ 4 3 t ∧ XofK P s₀ t.mem := by
  have hw := hp.wf
  have kb := H.b.kb
  obtain ⟨hl, h9⟩ := lastIdx_facts h3
  obtain he : 2 + 1 < P.k * P.k := by omega_using [h9]
  obtain hk1 : 0 < P.k := by omega_using [h3]
  obtain hk2 : P.k ≤ 256 := by omega_using [h3]
  obtain mt := matrixTable_of hp kb H.tables
  obtain pin := pair_input hp he kb mt
  obtain lay := xof_layK hp hk h3 kb H.tstk mt
  obtain fA : AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P + 544 ≤ TP P := by
    rw [hl, show TP P = AH + 544 * (P.k * P.k) + 544 * P.k + 544 from rfl, h9]; omega_using []
  obtain fX : AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P + 504 ≤ SV P := by
    rw [show SV P = TP P + 1088 from rfl]; omega_using [fA]
  have hsv := hp.sv
  obtain hx : AH + 544 * (2 + 2) ≤ AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P := by rw [hl]; decide
  obtain fx3 : AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P + 504 ≤ kL P 3 := by omega_using [fX, hsv]
  obtain hin := inputX_K hp hk he hx fx3 kb H.tstk mt
  refine WP.mono_syms (Kem16P.pairOf_ok (sha3 := sha3) P hk1 hk2 (a := 2) (sq := Kem16P.sqXof sha3 P)
    (by decide) (by decide) (by decide) (by decide) pin hin
    (J := Kem16P.XofJ (kA s₀ 3) (kA s₀ 3 + BitVec.ofNat 64 (AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P))
      (Paired.seedState s.mem (kA s₀ 3 + BitVec.ofNat 64 SB) (Impl.MlKem.AArch64.Kem16P.lastIdx P) P.k))
    (fun m _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun h => absurd h (by decide)⟩)
    (fun m m' hf hj => xofJ_frame hp h3 m m' (by rw [kb.sp] at hf; exact hf) hj)
    (fun k hk v hv => Kem16P.sqXof_ok P (by rw [hl]; decide) rfl lay hk hv)
    (by rw [H.b.acc]; split; exacts [Or.inr rfl, Or.inl rfl])) fun t post sy => ?_
  simp only [Paired.seedBytes, H.b.rho] at post
  obtain ⟨bt, fr⟩ := BInvW.pairedX hp hk he hx fX H.b post
  refine ⟨⟨bt, fun N hN => ?_, ?_, H.tstk.of sy (by rw [bt.kb.sp, kb.sp])⟩, fun i hi => ?_⟩
  · unfold PrfK
    rw [bytesAt_frame fr (pairX_far hp hk he fx3 (b := 3) (o := TP P + 168 * N) (l := 128) (by decide) (by kl)
      (.inr ⟨⟨.inr (by lom), .inr (by lom), by lom⟩, .inr (by omega_using [fA])⟩)) (by decide)]
    exact H.prf N hN
  · exact Hybrid.tables_frame128 H.tables H.tstk sy post.keep.rd post.keep.wr post.keep.sp
      (fr.sub (pairX_wr hp kb he fx3))
  · have b := Paired.Blocks.xof hk1 hk2 post.extra.1 (j := i) (by omega_using [hi])
    simp only [Paired.seedBytes, H.b.rho] at b
    exact b

/-- The first parse keeps `PRF₂(σ, 5)` and the hash. -/
theorem mixJ_frame {s₀ : State} (hp : Pre P s₀) (h3 : P.k = 3) {S : Impl.MlKem.AArch64.Hybrid.HSrc} {Rr : Addr} {N : Nat}
    {m₀ : Mem} {E : List Byte} (m m' : Mem) (hf : Frame (pairWrites s₀ 4) m m')
    (h : Kem16P.MixJ S (kA s₀ 3) Rr (kA s₀ 3 + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 5)) N m₀ E 3 m) :
    Kem16P.MixJ S (kA s₀ 3) Rr (kA s₀ 3 + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 5)) N m₀ E 3 m' := by
  have hw := hp.wf
  obtain ⟨-, h9⟩ := lastIdx_facts h3
  have hsv := hp.sv
  have sv : SV P = TP P + 1088 := rfl
  obtain tp : TP P = AH + 544 * 9 + 544 * 3 + 544 := by
    rw [show TP P = AH + 544 * (P.k * P.k) + 544 * P.k + 544 from rfl, h9, h3]
  obtain cst : SS + 2048 ≤ AH := by decide
  refine ⟨fun hk => Kem16P.rate128_frame (h.1 hk) hf (pair_far hp (by omega_using [h9]) (b := 3)
    (o := TP P + 168 * 5) (l := 128) (by decide) (by omega_using [hsv, sv])
    (.inr ⟨.inr (by omega_using [tp, cst]), .inr (by omega_using [tp])⟩)), fun hk => ?_⟩
  rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame hf (by
    rw [stR_scratch]
    exact pair_far hp (by omega_using [h9]) (by decide) (by kl) (.inr ⟨.inl (by decide), .inl (by decide)⟩))]
  exact h.2 hk

/-- **The third pair of an odd matrix**: `PRF₂(σ, 5)`, and the first two blocks of `ek`. -/
theorem mix_step {s₀ s : State} (hp : Pre P s₀) (hk : Stk128K P s₀) (hr : Noise.Room P) (h3 : P.k = 3) {c : Nat}
    (H : IC P s₀ True c 4 1 s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.kgPairMix sha3 P) s fun t => IC P s₀ True c 6 1 t ∧ PrfK P s₀ t.mem 5 ∧
      stateAt t.mem (kA s₀ 3) =
        Hybrid.hstate (bytesAt t.mem (kA s₀ 1) P.ekLen) 2 (Hybrid.dB (Impl.MlKem.AArch64.Kem16.kgSrc P)) := by
  have hw := hp.wf
  have kb := H.b.kb
  obtain ⟨-, h9⟩ := lastIdx_facts h3
  obtain he : 4 + 1 < P.k * P.k := by omega_using [h9]
  obtain hk1 : 0 < P.k := by omega_using [h3]
  obtain hk2 : P.k ≤ 256 := by omega_using [h3]
  obtain mt := matrixTable_of hp kb H.tables
  obtain pin := pair_input hp he kb mt
  obtain lay := mix_layK hp hk h3 kb H.tstk mt
  have hsv := hp.sv
  have sv : SV P = TP P + 1088 := rfl
  obtain tp : TP P = AH + 544 * 9 + 544 * 3 + 544 := by
    rw [show TP P = AH + 544 * (P.k * P.k) + 544 * P.k + 544 from rfl, h9, h3]
  obtain fX : TP P + 168 * 5 + 128 ≤ SV P := by omega_using [sv]
  obtain fx3 : TP P + 168 * 5 + 128 ≤ kL P 3 := by omega_using [fX, hsv]
  obtain hx : AH + 544 * (4 + 2) ≤ TP P + 168 * 5 := by omega_using [tp]
  obtain hin := inputX_K hp hk he hx fx3 kb H.tstk mt
  obtain hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 5 < 65536 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff, tp]; decide
  refine WP.mono_syms (Kem16P.pairOf_ok (sha3 := sha3) P hk1 hk2 (a := 4)
    (sq := Kem16P.sqMix sha3 (Impl.MlKem.AArch64.Kem16.kgSrc P) (TP P) 5) (by decide) (by decide) (by decide)
    (by decide) pin hin
    (J := Kem16P.MixJ (Impl.MlKem.AArch64.Kem16.kgSrc P) (kA s₀ 3) (kA s₀ 3 + BitVec.ofNat 64 SG)
      (kA s₀ 3 + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 5)) 5 s.mem
      (bytesAt s.mem (kA s₀ 1) (Impl.MlKem.AArch64.Kem16.kgSrc P).len))
    (fun m _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
    (fun m m' hf hj => mixJ_frame hp h3 m m' (by rw [kb.sp] at hf; exact hf) hj)
    (fun k hk v hv => Kem16P.sqMix_ok (TP P) (by decide) hbo (srcOkK hw)
      (by simp only [Impl.MlKem.AArch64.Kem16.kgSrc, KemLay.ekLen, h3]; decide) rfl lay hk hv)
    (by rw [H.b.acc]; split; exacts [Or.inr rfl, Or.inl rfl])) fun t post sy => ?_
  simp only [Paired.seedBytes, H.b.rho] at post
  obtain ⟨bt, fr⟩ := BInvW.pairedX hp hk he hx fX H.b post
  have far {b o l : Nat} (hb : b < 4) (hf : o + l ≤ kL P b) hs := pairX_far hp hk he fx3 hb hf hs
  refine ⟨H.move hp hr bt (by decide) (by omega_using [h9]) fr
      (fun hf ho hs => far (b := 3) (by decide) hf (.inr ⟨⟨.inr (by lom), .inr (by lom), by lom⟩,
        by rcases hs with hs | hs
           · exact .inl (by omega_using [hs])
           · exact .inr (by omega_using [hs, fX])⟩))
      (fun e' he' => far (b := 3) (o := AH + 544 * e') (l := 544) (by decide) (by simp only [kL]; lom)
        (.inr ⟨⟨.inr (by lom), .inl (by lom), by lom⟩, .inl (by omega_using [he', tp])⟩))
      (fun hb hf => far (by omega_using [hb]) hf (.inl (by omega_using [hb])))
      (fun hl => ⟨hl, by omega_using [h9], ?_⟩)
      (Hybrid.tables_frame128 H.tables H.tstk sy post.keep.rd post.keep.wr post.keep.sp
        (fr.sub (pairX_wr hp kb he fx3)))
      (H.tstk.of sy (by rw [bt.kb.sp, kb.sp])), ?_, ?_⟩
  · rw [h9]
    exact far (b := 3) (o := AH + 544 * 8) (l := 544) (by decide) (matrixEntry_fit (e := 8) hw (by omega_using [h9]))
      (.inr ⟨⟨.inr (by decide), .inr (by decide), by decide⟩, .inl (by omega_using [tp])⟩)
  · have ob := Noise.output_prf (by decide) (post.extra.1 (by decide))
    rw [H.b.sig] at ob
    exact ob
  · rw [post.extra.2 (by decide), show P.ekLen = (Impl.MlKem.AArch64.Kem16.kgSrc P).len from rfl]
    refine congrArg (fun E => Hybrid.hstate E 2 _) ?_
    rw [show kA s₀ 1 = kA s₀ 1 + BitVec.ofNat 64 0 from (ptr_zero _).symm]
    refine (bytesAt_frame fr (far (b := 1) (o := 0) (l := kL P 1) (by decide) (by omega_using []) (.inl (by decide)))
      (by have := kL_le hw 1; omega_using [this])).symm

/-- The final entry of the matrix from its blocks, with what it writes. -/
theorem matrix_singletonX {s₀ s : State} (hp : Pre P s₀) (hk1 : 0 < P.k * P.k)
    (h : BInvW P s₀ (P.k * P.k - 1) s) (hx : XofK P s₀ s.mem) (tb : MatrixTable P s₀ s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.kgLast sha3 P) s fun t =>
      BInvW P s₀ (P.k * P.k) t ∧ Frame (lastWrites s₀ (P.k * P.k - 1)) s.mem t.mem ∧ Keep Paired.pairRegs s t ∧
        t.syms = s.syms := by
  have hw := hp.wf
  obtain he : P.k * P.k - 1 < P.k * P.k := by omega_using [hk1]
  obtain f1 : AH + 544 * (P.k * P.k - 1) + 544 ≤ kL P 3 := matrixEntry_fit hw he
  rw [Kem16P.kgLast_eq]
  refine WP.mono_syms (Kem16P.kgLastCode_ok (sha3 := sha3) (a := Impl.MlKem.AArch64.Kem16P.lastIdx P)
    (by decide) (by decide) (by decide) (by simp only [Impl.MlKem.AArch64.Kem16P.lastIdx]; lom) (by lom) (by lom)
    (last_input hp he h.kb tb)
    (sdisjK hp (o₁ := SB) (l₁ := 32) (by kl) f1 (.inl (by lom)))
    (by rw [h.acc]; split; exacts [Or.inr rfl, Or.inl rfl]) fun i hi => ?_) fun t ht sy => ?_
  · simp only [Paired.seedBytes, h.rho]
    exact hx i hi
  · have out := ht.outcome
    simp only [Paired.seedBytes, h.rho] at out
    have bt := h.singleton hp he out
    rw [Nat.sub_add_cancel hk1] at bt
    exact ⟨bt, by have f := out.frame; rw [h.kb.sp] at f; exact f, out.keep, sy⟩

/-- **The final entry** of an odd matrix, between the rows of `t̂`. -/
theorem lastX_step {s₀ s : State} (hp : Pre P s₀) (hr : Noise.Room P) {r h : Nat}
    (H : ILG P s₀ True (P.k * P.k - 1) r h s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.kgLast sha3 P) s (IL P s₀ (P.k * P.k) r h) := by
  have hw := hp.wf
  have kb := H.b.kb
  obtain ⟨hlt, hx⟩ := H.last trivial
  obtain hk1 : 0 < P.k * P.k := by omega_using [hlt]
  refine WP.mono (matrix_singletonX (sha3 := sha3) hp hk1 H.b hx (matrixTable_of hp kb H.tables))
    fun t ⟨bt, fr, kt, sy⟩ => ?_
  have far {b o l : Nat} (hb : b < 4) (hf : o + l ≤ kL P b) hs := last_far hp hlt hb hf hs
  obtain fS : 0 + 200 ≤ kL P 3 := by kl
  refine ⟨H.toIC.move hp hr bt (by omega_using []) (Nat.le_refl _) fr
    (fun hf ho _ => far (b := 3) (by decide) hf (.inr ⟨.inr (by lom), .inr (by lom)⟩))
    (fun e' he' => far (b := 3) (o := AH + 544 * e') (l := 544) (by decide) (by simp only [kL]; lom)
      (.inr ⟨.inr (by lom), .inl (by lom)⟩))
    (fun hb hf => far (by omega_using [hb]) hf (.inl (by omega_using [hb]))) False.elim ?_
    (H.tstk.of sy (by rw [bt.kb.sp, kb.sp])), ?_, H.hr⟩
  · exact H.tables.frameStack sy kt.rd kt.wr kt.sp (fr.sub fun q hq => by
      rw [kb.wr, hp.wr, kb.sp]
      simp only [lastWrites, Paired.fullWrites, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨⟨kA s₀ 3, kL P 3⟩, by simp, R.sub (A := kA s₀) (b := 3) (o := SS) (l := 2048) (by kl)⟩
      · exact ⟨⟨kA s₀ 3, kL P 3⟩, by simp, R.sub (A := kA s₀) (b := 3) (o := AH + 544 * (P.k * P.k - 1)) (l := 544)
          (matrixEntry_fit hw hlt)⟩
      · exact ⟨below s₀.sp 64, by simp, stk_sub s₀⟩)
  · rw [VG.Proof.Sha3.AArch64.Hybrid.X3.stateAt_frame fr (fun q hq => by
      rw [stR_scratch]; exact far (b := 3) (o := 0) (l := 200) (by decide) fS
        (.inr ⟨.inl (by lom), .inl (by lom)⟩) q hq), H.hash]
    rw [show kA s₀ 1 = kA s₀ 1 + BitVec.ofNat 64 0 from (ptr_zero _).symm,
      bytesAt_frame (p := kA s₀ 1 + BitVec.ofNat 64 0) (len := P.ekLen) fr
        (far (b := 1) (o := 0) (l := kL P 1) (by decide) (by omega_using []) (.inl (by decide)))
        (by have := kL_le hw 1; simp only [kL] at this; omega_using [this])]

end VG.Proof.MlKem.AArch64.KeyGen
