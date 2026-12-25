module

public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Matrix
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.LastG
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairG
public import VerifiedGarbage.Proof.MlKem.AArch64.Encaps
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Correct
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.KemMatrixTiming
import VerifiedGarbage.Proof.Framework.AArch64.Syms

/-!
# The matrix with `G` in it

When `Â` has a singleton, encapsulation samples it right after the pairs
hashing `ek`, with `G(m ‖ H(ek))` and the first four PRF outputs in its idle
Keccak states (`Kem16P.lastG`, `lastG_ok`); the pairs of the entries after it
compute the other PRF outputs (`Kem16P.matrixG`). `singleton_stepG`: the
singleton, in the matrix's invariant. When it has none, the first pair after
those hashing `ek` computes `G` in its idle state (`Kem16P.pairG`, `sqG_ok`;
`pair_stepG`: that pair, in the matrix's invariant), and the pairs after it the
PRF outputs left. `matrixG_ok`: the matrix.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Kem
open VG.Proof.MlKem.AArch64.Encaps
open VG.Proof.MlKem.AArch64.Hybrid (Stk128 MT3 HashOk HInvW mb_bW3 ekM stR_sc safe_frame frame far3)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (stR)
open VG.Proof.MlKem.AArch64.Noise (rateR Rate128)
open VG.Spec.Sha3 (keccakF bytesAt stateAt)
open VG.Spec.MlKem
open VG.Proof.MlKem

variable {P : KemLay}

/-- What `G` leaves: the key, `r` and `m`. -/
def GOk (P : KemLay) (s₀ : State) (m : Mem) : Prop :=
  bytesAt m (kA s₀ 2) 32 = (gE P s₀).1 ∧ bytesAt m (sA (enL P) s₀ RB) 32 = (gE P s₀).2 ∧
  bytesAt m (sA (enL P) s₀ MB) 32 = mE s₀

/-- The key is apart from `scratch`. -/
theorem key_scr {s₀ : State} (hp : Pre P (enL P) s₀) {o l : Nat} (f : o + l ≤ (enL P).len 4) :
    Region.Disjoint ⟨kA s₀ 2, 32⟩ (R (kA s₀) 4 o l) :=
  (hp.args.disj 2 (by enk) 4 (by enk) (by decide) (.inl (by enk))).sub_right (R.sub f)

/-- The key, `r` and `m` are apart from what the matrix writes after `G`. -/
theorem gok_frame {s₀ : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀) {m m' : Mem}
    (h : GOk P s₀ m) (hf : Frame (bWP P (enL P) s₀) m m') : GOk P s₀ m' := by
  have hw := hp.wf
  refine ⟨?_, ?_, ?_⟩
  · rw [bytesAt_frame hf (fun r hr => ?_) (by decide)]; exact h.1
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact key_far hp (.inl hr)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact key_scr hp (hp.fs (by lom))
        · exact ((hk.args 2 (by enk)).symm.sub_left (fun _ h => h))
    · rw [List.mem_singleton.mp hr]; exact key_scr hp (hp.fs (by lom))
  · rw [bytesAt_frame hf (r_far hp hk) (by decide)]; exact h.2.1
  · rw [bytesAt_frame hf (fun r hr => ?_) (by decide)]; exact h.2.2
    rcases List.mem_append.mp hr with hr | hr
    · exact mb_bW3 hp hk r hr
    · rw [List.mem_singleton.mp hr]; exact sdisj hp (by lom) (by lom) (by lom)

/-! ## The singleton -/

/-- The buffers of the singleton's four PRF outputs. -/
abbrev gB₀ (P : KemLay) (s₀ : State) : Addr := sA (enL P) s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 0)

/-- What the singleton computing `G` writes, sampling entry `e`. -/
abbrev gWritesM (P : KemLay) (s₀ : State) (e : Nat) : List Region :=
  gStartW (sA (enL P) s₀ SS) (kA s₀ (enL P).sc) (kA s₀ 2) (gB₀ P s₀) s₀.sp ++ [slotRegion (aP (enL P) s₀ e)]

theorem key_R (s₀ : State) : R (kA s₀) 2 0 32 = ⟨kA s₀ 2, 32⟩ := by simp only [R, ptr_zero]

/-- A buffer of `scratch` apart from what the singleton computing `G` writes. -/
theorem gWrites_far {s₀ : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀) {e : Nat}
    (he : e < P.k * P.k) {o l : Nat} (hf : o + l ≤ SV P + 48)
    (hs : (o + l ≤ SS ∨ SS + 2048 ≤ o) ∧ (o + l ≤ AH + 544 * e ∨ AH + 544 * (e + 1) ≤ o)) (h200 : 200 ≤ o)
    (hH : o + l ≤ HB ∨ HB + 32 ≤ o) (hR : o + l ≤ RB ∨ RB + 32 ≤ o)
    (hb : o + l ≤ TP P ∨ TP P + 672 ≤ o) :
    ∀ r ∈ gWritesM P s₀ e, (R (kA s₀) (enL P).sc o l).Disjoint r := by
  have hw := hp.wf
  intro r hr
  simp only [gWritesM, gStartW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sdisj hp (o₂ := SS) (l₂ := 2048) hf (by lom) hs.1
  · rw [stR_sc]; exact sdisj hp hf (by lom) (.inr (by omega_arith))
  · exact (hk.R hp.scb (hp.fs hf)).symm
  · exact sdisj hp (o₂ := HB) (l₂ := 32) hf (by lom) hH
  · exact (key_scr hp (hp.fs hf)).symm
  · exact sdisj hp (o₂ := RB) (l₂ := 32) hf (by lom) hR
  · exact sdisj hp (o₂ := TP P + 168 * 0) (l₂ := 672) hf (by lom) (by omega_arith)
  · exact sdisj hp (o₂ := AH + 544 * e) (l₂ := 544) hf (by lom) (by omega_arith)

/-- The singleton's writes are within what the matrix writes after `G`. -/
theorem gAfter_sub {s₀ : State} (hp : Pre P (enL P) s₀) {e : Nat} (he : e < P.k * P.k) :
    ∀ r ∈ gAfterW (sA (enL P) s₀ SS) (kA s₀ (enL P).sc) (gB₀ P s₀) s₀.sp ++ [slotRegion (aP (enL P) s₀ e)],
      ∃ r' ∈ bWP P (enL P) s₀, Region.Sub r r' := by
  have hw := hp.wf
  intro r hr
  simp only [gAfterW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨R (kA s₀) (enL P).sc SS 2048, by simp, fun _ h => h⟩
  · exact ⟨R (kA s₀) (enL P).sc 0 200, by simp, by rw [stR_sc]; exact fun _ h => h⟩
  · exact ⟨frame s₀.sp, by simp, fun _ h => h⟩
  · exact ⟨bufsR P (enL P) s₀, by simp, R.sub2 (o := TP P + 168 * 0) (l := 672) (by omega_arith) (by omega_arith)⟩
  · exact ⟨R (kA s₀) (enL P).sc AH (544 * (P.k * P.k)), by simp,
      R.sub2 (o := AH + 544 * e) (l := 544) (by omega_arith) (by omega_arith)⟩

/-- The paired matrix's invariant after the singleton computing `G`. -/
theorem BInvW.singletonG {s₀ s t : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀) {ρ : List Byte}
    {e : Nat} (he : e < P.k * P.k) (h : BInvW P (enL P) s₀ s.mem ρ e s)
    (ht : GPost (matSeed ρ (e / P.k) (e % P.k)) (sA (enL P) s₀ SS) (aP (enL P) s₀ e) (kA s₀ (enL P).sc)
      (kA s₀ 2) (gB₀ P s₀) 0 s t) :
    BInvW P (enL P) s₀ t.mem ρ (e + 1) t := by
  have hw := hp.wf
  obtain fr : Frame (gWritesM P s₀ e) s.mem t.mem := by
    obtain f := ht.frame; rw [h.kb.sp] at f; exact f
  have old {i : Nat} (hi : i < e) := gWrites_far hp hk he (o := AH + 544 * i) (l := 544)
    (by lom) (by constructor <;> lom) (by lom) (by lom) (by lom) (by lom)
  refine ⟨h.kb.frame ht.keep fr (by decide) ?_, Frame.refl _ _, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [gWritesM, gStartW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact safe_scr hp (o := SS) (l := 2048) (by lom)
    · rw [stR_sc]; exact safe_scr hp (by lom)
    · exact safe_frame hp hk
    · exact safe_scr hp (o := HB) (l := 32) (by lom)
    · rw [← key_R]; exact safe_R hp ⟨by enk, by enk⟩ (by enk) (.inl (by enk))
    · exact safe_scr hp (o := RB) (l := 32) (by lom)
    · exact safe_scr hp (o := TP P + 168 * 0) (l := 672) (by lom)
    · exact safe_scr hp (o := AH + 544 * e) (l := 544) (by lom)
  · rw [bytesAt_frame fr (gWrites_far hp hk he (o := SB) (l := 32) (by lom) (by constructor <;> lom)
      (by lom) (by lom) (by lom) (by lom)) (by decide)]
    exact h.rho
  · rw [ht.status, h.acc]
    by_cases ha : okR P ρ e <;>
      by_cases hb : (sampleNTT 280 (matSeed ρ (e / P.k) (e % P.k))).isSome <;>
      simp [okR_succ, ha, hb]
  · intro i hi
    rcases (by omega_arith : i < e ∨ i = e) with hi | rfl
    · exact reducedW_frame fr (old hi) (h.red i hi)
    · exact ht.reduced
  · intro i hi
    rcases (by omega_arith : i < e ∨ i = e) with hi | rfl
    · rw [polyAtW_frame fr (old hi)]; exact h.res i hi
    · exact ht.result

/-- What `lastG_ok` needs of a run's state. -/
structure GIn (p seed out table st K B₀ : Addr) (s : State) : Prop where
  x27 : s.gpr .x27 = st
  x26 : s.gpr .x26 = K
  readable : ∀ j < 4, InRegions (s.rd ++ s.wr) (seed + BitVec.ofNat 64 (8 * j)) 8
  context : Paired.SingleContext p out table s
  symbol : s.syms "VG_MLKEM_REJ_SHUFFLE" = table
  lay : LayG p st K B₀ s
  tW : ∀ r ∈ gStartW p st K B₀ s.sp, (Region.mk table 4096).Disjoint r
  sW : ∀ r ∈ gStartW p st K B₀ s.sp, (Region.mk seed 32).Disjoint r
  seedK : (Region.mk seed 32).Disjoint ⟨s.sp - 48, 48⟩

/-- The singleton's state, sampling entry `e` after the pairs hashing `ek`. -/
theorem singleton_gIn {s₀ s : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀) {e : Nat}
    (he : e < P.k * P.k) (kb : KB P (enL P) s₀ s) (tb : MT3 P (enL P) s₀ s)
    (hkey : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA s₀ 2, 32⟩) :
    GIn (sA (enL P) s₀ SS) (sA (enL P) s₀ SB) (aP (enL P) s₀ e) (s.syms "VG_MLKEM_REJ_SHUFFLE")
      (kA s₀ (enL P).sc) (kA s₀ 2) (gB₀ P s₀) s := by
  have hw := hp.wf
  have hf := hw.facts
  have hkk : P.k * P.k ≤ 16 := hf.2.2.1
  obtain tS : ∀ {o l : Nat}, o + l ≤ SV P + 48 →
      (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint (R (kA s₀) (enL P).sc o l) :=
    fun f => tb.t.apart.sub_right (scratch_sub hp f)
  obtain lay : LayG (sA (enL P) s₀ SS) (kA s₀ (enL P).sc) (kA s₀ 2) (gB₀ P s₀) s :=
    ⟨cov_s hp kb (o := SS) (l := 2048) (by lom), by rw [stR_sc]; exact cov_s hp kb (by lom),
      cov_s hp kb (o := HB) (l := 32) (by lom), cov_sr hp kb (o := MB) (l := 32) (by lom),
      by rw [← key_R]; exact cov_w hp kb ⟨by enk, by enk⟩ (by enk),
      cov_s hp kb (o := RB) (l := 32) (by lom), cov_s hp kb (o := TP P + 168 * 0) (l := 672) (by lom),
      by rw [kb.sp]; exact hk.sp,
      by rw [stR_sc]; exact sdisj hp (o₂ := SS) (l₂ := 2048) (by lom) (by lom) (by lom),
      by rw [kb.sp]; exact hk.R hp.scb (hp.fs (o := SS) (l := 2048) (by lom)),
      by rw [kb.sp, stR_sc]; exact hk.R hp.scb (hp.fs (by lom)),
      by rw [kb.sp]; exact hk.args 2 (by enk),
      by rw [kb.sp]; exact hk.R hp.scb (hp.fs (o := RB) (l := 32) (by lom)),
      by rw [kb.sp]; exact hk.R hp.scb (hp.fs (o := TP P + 168 * 0) (l := 672) (by lom)),
      sdisj hp (o₁ := SS) (l₁ := 2048) (o₂ := HB) (l₂ := 32) (by lom) (by lom) (by lom),
      sdisj hp (o₁ := SS) (l₁ := 2048) (o₂ := MB) (l₂ := 32) (by lom) (by lom) (by lom),
      (key_scr hp (o := SS) (l := 2048) (hp.fs (by lom))).symm,
      sdisj hp (o₁ := SS) (l₁ := 2048) (o₂ := RB) (l₂ := 32) (by lom) (by lom) (by lom),
      sdisj hp (o₁ := SS) (l₁ := 2048) (o₂ := TP P + 168 * 0) (l₂ := 672) (by lom) (by lom) (by lom),
      by rw [stR_sc]; exact (key_scr hp (o := 0) (l := 200) (hp.fs (by lom))).symm,
      by rw [stR_sc]; exact sdisj hp (o₂ := RB) (l₂ := 32) (by lom) (by lom) (by lom),
      by rw [stR_sc]; exact sdisj hp (o₂ := TP P + 168 * 0) (l₂ := 672) (by lom) (by lom) (by lom),
      key_scr hp (o := RB) (l := 32) (hp.fs (by lom)),
      key_scr hp (o := TP P + 168 * 0) (l := 672) (hp.fs (by lom)),
      sdisj hp (o₁ := RB) (l₁ := 32) (o₂ := TP P + 168 * 0) (l₂ := 672) (by lom) (by lom) (by lom)⟩
  obtain tW : ∀ r ∈ gStartW (sA (enL P) s₀ SS) (kA s₀ (enL P).sc) (kA s₀ 2) (gB₀ P s₀) s.sp,
      (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint r := by
    intro r hr
    simp only [gStartW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tS (o := SS) (l := 2048) (by lom)
    · rw [stR_sc]; exact tS (by lom)
    · rw [kb.sp]; exact tb.stk
    · exact tS (o := HB) (l := 32) (by lom)
    · exact hkey
    · exact tS (o := RB) (l := 32) (by lom)
    · exact tS (o := TP P + 168 * 0) (l := 672) (by lom)
  obtain sW : ∀ r ∈ gStartW (sA (enL P) s₀ SS) (kA s₀ (enL P).sc) (kA s₀ 2) (gB₀ P s₀) s.sp,
      (Region.mk (sA (enL P) s₀ SB) 32).Disjoint r := by
    intro r hr
    rw [kb.sp] at hr
    exact gWrites_far hp hk he (o := SB) (l := 32) (by lom) (by constructor <;> lom) (by lom) (by lom)
      (by lom) (by lom) r (List.mem_append_left _ hr)
  refine ⟨kb.x27, kb.x26, fun j hj => ?_, singleton_context hp he kb tb.t, rfl, lay, tW, sW,
    scr_stk hp kb (o := SB) (l := 32) (by lom)⟩
  rw [ptr_add]
  exact in_R (cov_sr hp kb (o := SB) (l := 32) (by lom)) (k := 8 * j) (by omega_arith) (by omega_arith)

/-- **The singleton computing `G` and PRF outputs** `0`, …, `3`, sampling entry `e`
after the pairs hashing `ek`. -/
theorem singleton_stepG {s₀ s : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀) {ρ : List Byte}
    {e : Nat} (he : e < P.k * P.k) (h : BInvW P (enL P) s₀ s.mem ρ e s) (tb : MT3 P (enL P) s₀ s)
    (hm : bytesAt s.mem (sA (enL P) s₀ MB) 32 = mE s₀)
    (hst : stateAt s.mem (kA s₀ (enL P).sc) =
      Spec.Sha3.absorb 136 (Spec.Sha3.pad 136 (BitVec.ofNat 8 6) (ekE P s₀)))
    (hkey : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA s₀ 2, 32⟩) :
    WP isa (Impl.MlKem.AArch64.Kem16P.lastG sha3 P e 0) s fun t => ∃ mG, GOk P s₀ mG ∧
      PInvW P (enL P) s₀ mG ρ (e + 1) 4 t ∧ MT3 P (enL P) s₀ t ∧ t.gpr .x30 = s.gpr .x30 := by
  have hw := hp.wf
  have hf := hw.facts
  have hkk : P.k * P.k ≤ 16 := hf.2.2.1
  have hk1 : 0 < P.k := hf.1
  obtain hk2 : P.k ≤ 256 := by omega_using [hf.2.1]
  obtain hoff : AH + 544 * e < 65536 := by simp only [KEM.AH]; omega_using [he, hkk]
  obtain hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (0 + 2) < 65536 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff]; lom
  obtain kb := h.kb
  obtain tS : ∀ {o l : Nat}, o + l ≤ SV P + 48 →
      (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint (R (kA s₀) (enL P).sc o l) :=
    fun f => tb.t.apart.sub_right (scratch_sub hp f)
  obtain gi := singleton_gIn hp hk he kb tb hkey
  refine WP.mono_syms (lastG_ok (sha3 := sha3) P (a := e) (N₀ := 0) (by decide) hbo hoff hk1 hk2 gi.x27 gi.x26
    rfl rfl rfl gi.readable (sdisj hp (by lom) (by lom) (by lom))
    (sdisj hp (o₂ := AH + 544 * e) (l₂ := 544) (by lom) (by lom) (by lom)) (Hybrid.x24_bit h)
    gi.context rfl gi.lay gi.tW gi.sW
    (sdisj hp (o₁ := TP P + 168 * 0) (l₁ := 672) (o₂ := AH + 544 * e) (l₂ := 544) (by lom) (by lom) (by lom)) rfl
    (by rw [kb.sp]; exact (hk.R hp.scb (hp.fs (o := AH + 544 * e) (l := 544) (by lom))).symm))
    fun t ht sy => ?_
  obtain seed : Paired.seedBytes s.mem (sA (enL P) s₀ SB) e P.k = matSeed ρ (e / P.k) (e % P.k) := by
    simp only [Paired.seedBytes, h.rho, matSeed]
  rw [seed] at ht
  obtain ⟨mG, f1, f2, key, r, prf⟩ := ht.g
  rw [kb.sp] at f1 f2
  have hm' : bytesAt s.mem (kA s₀ (enL P).sc + BitVec.ofNat 64 MB) 32 = mE s₀ := hm
  obtain hH : bytesAt s.mem (kA s₀ (enL P).sc) 32 = H (ekE P s₀) := by
    rw [Hybrid.bytesAt_squeeze, hst, H_eq]; rfl
  rw [hm', hH] at key r
  obtain fr : Frame (gWritesM P s₀ e) s.mem t.mem := by
    obtain f := ht.frame; rw [kb.sp] at f; exact f
  refine ⟨mG, ⟨key, r, ?_⟩, ⟨BInvW.singletonG hp hk he h ht, f2.sub (gAfter_sub hp he), fun N hN => ?_⟩,
    ⟨⟨?_, ?_, by rw [sy]; exact tb.t.apart, by rw [sy]; exact tb.t.stk⟩, by rw [sy]; exact tb.stk⟩, ht.keep.get .x30⟩
  · rw [bytesAt_frame f1 (fun r hr => gWrites_far hp hk he (o := MB) (l := 32) (by lom)
      (by constructor <;> lom) (by lom) (by lom) (by lom) (by lom) r (List.mem_append_left _ hr)) (by decide)]
    exact hm
  · obtain pr := prf N hN
    rw [Nat.zero_add] at pr
    show Rate128 t.mem (sA (enL P) s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N)) _
    obtain ea : sA (enL P) s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N) = bufAt (gB₀ P s₀) N := by
      simp only [bufAt, gB₀, Impl.MlKem.AArch64.Kem16P.bufOff, sA, ptr_add]
      exact congrArg (fun n => kA s₀ (enL P).sc + BitVec.ofNat 64 n) (by omega_arith)
    rw [ea]; exact pr
  · rw [sy]
    refine tb.t.artifact.frame fr fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · rw [← kb.sp] at hr; exact gi.tW r hr
    · rw [List.mem_singleton.mp hr]; exact tS (o := AH + 544 * e) (l := 544) (by lom)
  · rw [sy, ht.keep.rd, ht.keep.wr]; exact tb.t.readable

/-- The paired matrix's invariant at a call's entry. -/
theorem _root_.VG.Proof.MlKem.AArch64.Kem.BInvW.callEntry {s₀ s : State} {ρ : List Byte} {e : Nat} (h : BInvW P (enL P) s₀ s.mem ρ e s) :
    BInvW P (enL P) s₀ s.callEntry.mem ρ e s.callEntry :=
  ⟨h.kb.callEntry, h.fr, h.rho, by rw [State.callEntry_gpr s (by decide)]; exact h.acc, h.red, h.res⟩

/-- `singleton_stepG`, called. -/
theorem singleton_stepG_call {s₀ s : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀) {ρ : List Byte}
    {e : Nat} (he : e < P.k * P.k) (h : BInvW P (enL P) s₀ s.mem ρ e s) (tb : MT3 P (enL P) s₀ s)
    (hm : bytesAt s.mem (sA (enL P) s₀ MB) 32 = mE s₀)
    (hst : stateAt s.mem (kA s₀ (enL P).sc) =
      Spec.Sha3.absorb 136 (Spec.Sha3.pad 136 (BitVec.ofNat 8 6) (ekE P s₀)))
    (hkey : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA s₀ 2, 32⟩) :
    WP isa (Impl.MlKem.AArch64.Kem16P.lastGCall sha3 P e 0) s fun t => ∃ mG, GOk P s₀ mG ∧
      PInvW P (enL P) s₀ mG ρ (e + 1) 4 t ∧ MT3 P (enL P) s₀ t := by
  obtain ⟨tr, t, ex, ⟨mG, g, hi, ht, h30⟩⟩ := singleton_stepG (sha3 := sha3) hp hk he h.callEntry tb.callEntry hm hst hkey
  obtain hr : isa.ret s.callEntry t = some t := by
    simp only [isa, ret, h30, ite_true]
  exact ⟨_, t, Exec.call (call_callEntry s) ex hr, mG, g, hi, ht⟩

/-! ## The pair computing `G` -/

/-- What the pair computing `G` writes beside its own. -/
abbrev gXM (P : KemLay) (s₀ : State) : List Region := gX3 (kA s₀ 2) (sA (enL P) s₀ RB) (gB₀ P s₀)

/-- What the pair computing `G` writes, sampling entries `e` and `e + 1`. -/
abbrev pairGWritesM (P : KemLay) (s₀ : State) (e : Nat) : List Region :=
  pairWritesX (sA (enL P) s₀ SS) (aP (enL P) s₀ e) (aP (enL P) s₀ (e + 1)) (kA s₀ (enL P).sc) s₀.sp (gXM P s₀)

/-- A buffer of `scratch` apart from what the pair computing `G` writes beside its own. -/
theorem gXM_far {s₀ : State} (hp : Pre P (enL P) s₀) {o l : Nat} (hf : o + l ≤ SV P + 48)
    (hR : o + l ≤ RB ∨ RB + 32 ≤ o) (hb : o + l ≤ TP P ∨ TP P + 336 ≤ o) :
    ∀ r ∈ gXM P s₀, (R (kA s₀) (enL P).sc o l).Disjoint r := by
  have hw := hp.wf
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (key_scr hp (hp.fs hf)).symm
  · exact sdisj hp (o₂ := RB) (l₂ := 32) hf (by lom) hR
  · exact sdisj hp (o₂ := TP P + 168 * 0) (l₂ := 336) hf (by lom) (by omega_arith)

theorem pairG_far {s₀ : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀) {e : Nat}
    (he : e + 1 < P.k * P.k) {o l : Nat} (hf : o + l ≤ SV P + 48)
    (hs : (o + l ≤ SS ∨ SS + 2048 ≤ o) ∧ (o + l ≤ AH + 544 * e ∨ AH + 544 * (e + 2) ≤ o)) (h200 : 200 ≤ o)
    (hR : o + l ≤ RB ∨ RB + 32 ≤ o) (hb : o + l ≤ TP P ∨ TP P + 336 ≤ o) :
    ∀ r ∈ pairGWritesM P s₀ e, (R (kA s₀) (enL P).sc o l).Disjoint r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact far3 hp hk he hf hs h200 r hr
  · exact gXM_far hp hf hR hb r hr

/-- The paired matrix's invariant after the pair computing `G` (as `BInvW.pairedP`). -/
theorem BInvW.pairedG {s₀ s t : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀) {mA : Mem} {J : Mem → Prop}
    {ρ : List Byte} {e : Nat} (he : e + 1 < P.k * P.k) (h : BInvW P (enL P) s₀ mA ρ e s)
    (ht : PairXPost (matSeed ρ (e / P.k) (e % P.k)) (matSeed ρ ((e + 1) / P.k) ((e + 1) % P.k))
      (sA (enL P) s₀ SS) (aP (enL P) s₀ e) (aP (enL P) s₀ (e + 1)) (kA s₀ (enL P).sc) (gXM P s₀) J s t) :
    BInvW P (enL P) s₀ t.mem ρ (e + 2) t ∧ Frame (pairGWritesM P s₀ e) s.mem t.mem := by
  have hw := hp.wf
  obtain fr : Frame (pairGWritesM P s₀ e) s.mem t.mem := by
    obtain f := ht.frame; rw [h.kb.sp] at f; exact f
  have old {j : Nat} (hj : j < e) := pairG_far hp hk he (o := AH + 544 * j) (l := 544)
    (by lom) (by constructor <;> lom) (by lom) (by lom) (.inl (by lom))
  refine ⟨⟨h.kb.frame ht.keep fr (by decide) ?_, Frame.refl _ _, ?_, ?_, ?_, ?_⟩, fr⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [Paired.stepWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact safe_scr hp (by lom)
        · exact safe_scr hp (by lom)
        · exact safe_scr hp (by lom)
        · exact safe_stk hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [stR_sc]; exact safe_scr hp (by lom)
        · exact safe_frame hp hk
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [← key_R]; exact safe_R hp ⟨by enk, by enk⟩ (by enk) (.inl (by enk))
      · exact safe_scr hp (o := RB) (l := 32) (by lom)
      · exact safe_scr hp (o := TP P + 168 * 0) (l := 336) (by lom)
  · rw [bytesAt_frame fr (pairG_far hp hk he (o := SB) (l := 32) (by lom) (by constructor <;> lom) (by lom)
      (by lom) (.inl (by lom))) (by decide)]
    exact h.rho
  · obtain hall : okR P ρ (e + 2) ↔ (okR P ρ e ∧ (sampleNTT 280 (matSeed ρ (e / P.k) (e % P.k))).isSome) ∧
        (sampleNTT 280 (matSeed ρ ((e + 1) / P.k) ((e + 1) % P.k))).isSome := by
      rw [show e + 2 = (e + 1) + 1 by omega_arith, okR_succ, okR_succ]
    rw [ht.status, h.acc]
    by_cases ha : okR P ρ e <;>
      by_cases hb : (sampleNTT 280 (matSeed ρ (e / P.k) (e % P.k))).isSome <;>
      by_cases hc : (sampleNTT 280 (matSeed ρ ((e + 1) / P.k) ((e + 1) % P.k))).isSome <;>
      simp [hall, ha, hb, hc]
  · intro j hj
    rcases (by omega_arith : j < e ∨ j = e ∨ j = e + 1) with hj | rfl | rfl
    · exact reducedW_frame fr (old hj) (h.red j hj)
    · exact ht.reducedLeft
    · exact ht.reducedRight
  · intro j hj
    rcases (by omega_arith : j < e ∨ j = e ∨ j = e + 1) with hj | rfl | rfl
    · rw [polyAtW_frame fr (old hj)]; exact h.res j hj
    · exact ht.left
    · exact ht.right

/-- What the pair computing `G` needs of a run's state. -/
theorem pairG_input {s₀ s : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀)
    (hM : Hybrid.MsgOk P (enL P) (ekM P) s₀) {e : Nat} (he : e + 1 < P.k * P.k) (kb : KB P (enL P) s₀ s)
    (tb : MT3 P (enL P) s₀ s) (hkey : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA s₀ 2, 32⟩) :
    InputX (sA (enL P) s₀ SS) (aP (enL P) s₀ e) (aP (enL P) s₀ (e + 1)) (s.syms "VG_MLKEM_REJ_SHUFFLE")
      (kA s₀ (enL P).sc) (gXM P s₀) s ∧
    PairGLay (Impl.MlKem.AArch64.Hybrid.ekSrc P) (sA (enL P) s₀ SS) ((ekM P).reg s₀).base (kA s₀ (enL P).sc)
      (kA s₀ 2) (sA (enL P) s₀ RB) (gB₀ P s₀) s := by
  have hw := hp.wf
  obtain i := Hybrid.hash_input hp hk hM he kb tb
  obtain a := i.lay
  obtain lay : LayX (sA (enL P) s₀ SS) (kA s₀ (enL P).sc) (gXM P s₀) s :=
    ⟨a.scratch, a.state, a.sp, a.dSP, a.fP, a.fS,
      gXM_far hp (o := SS) (l := 2048) (by lom) (by lom) (.inl (by lom))⟩
  refine ⟨⟨lay, i.h28, i.tS, i.tF, fun r hr => ?_⟩, ⟨lay, a, kb.x27, kb.x26, rfl,
    cov_sr hp kb (o := MB) (l := 32) (by lom), Covers.of_forall fun r hr => ?_, fun r hr => ?_, fun r hr => ?_,
    key_scr hp (o := RB) (l := 32) (hp.fs (by lom)), key_scr hp (o := TP P + 168 * 0) (l := 336) (hp.fs (by lom)),
    sdisj hp (o₁ := RB) (l₁ := 32) (o₂ := TP P + 168 * 0) (l₂ := 336) (by lom) (by lom) (by lom)⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hkey
    · exact tb.t.apart.sub_right (scratch_sub hp (o := RB) (l := 32) (by lom))
    · exact tb.t.apart.sub_right (scratch_sub hp (o := TP P + 168 * 0) (l := 336) (by lom))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [← key_R]; exact cov_w hp kb ⟨by enk, by enk⟩ (by enk)
    · exact cov_s hp kb (o := RB) (l := 32) (by lom)
    · exact cov_s hp kb (o := TP P + 168 * 0) (l := 336) (by lom)
  · rw [stR_sc]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (key_scr hp (o := 0) (l := 200) (hp.fs (by lom))).symm
    · exact sdisj hp (o₂ := RB) (l₂ := 32) (by lom) (by lom) (by lom)
    · exact sdisj hp (o₂ := TP P + 168 * 0) (l₂ := 336) (by lom) (by lom) (by lom)
  · rw [kb.sp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hk.args 2 (by enk)
    · exact hk.R hp.scb (hp.fs (o := RB) (l := 32) (by lom))
    · exact hk.R hp.scb (hp.fs (o := TP P + 168 * 0) (l := 336) (by lom))

/-- `G`'s input. -/
abbrev gIn (P : KemLay) (s₀ : State) (m : Mem) : List Byte :=
  bytesAt m (kA s₀ (enL P).sc + BitVec.ofNat 64 MB) 32 ++ bytesAt m (kA s₀ (enL P).sc) 32

/-- The rest of what `Kem16P.pairOf_ok` asks of the pair computing `G`. -/
theorem pairG_keeps {s₀ s : State} (hp : Pre P (enL P) s₀) {e : Nat} (he : e + 1 < P.k * P.k)
    (kb : KB P (enL P) s₀ s) :
    (∀ m, Frame [⟨sA (enL P) s₀ SS, 2048⟩] s.mem m →
      PairGJ (kA s₀ (enL P).sc) (kA s₀ 2) (sA (enL P) s₀ RB) (gB₀ P s₀) (gIn P s₀ s.mem) 0 m) ∧
    ∀ {Bs : List Byte} m m', Frame (Paired.stepWrites (sA (enL P) s₀ SS) (aP (enL P) s₀ e) (aP (enL P) s₀ (e + 1)) s.sp) m m' →
      PairGJ (kA s₀ (enL P).sc) (kA s₀ 2) (sA (enL P) s₀ RB) (gB₀ P s₀) Bs 3 m →
      PairGJ (kA s₀ (enL P).sc) (kA s₀ 2) (sA (enL P) s₀ RB) (gB₀ P s₀) Bs 3 m' := by
  have hw := hp.wf
  refine ⟨fun m hm => pairGJ_zero
      (by rw [stR_sc]; exact sdisj hp (o₂ := SS) (l₂ := 2048) (by lom) (by lom) (by lom))
      (sdisj hp (o₁ := MB) (l₁ := 32) (o₂ := SS) (l₂ := 2048) (by lom) (by lom) (by lom)) hm,
    fun m m' hf => pairGJ_three hf fun r hr x hx => ?_⟩
  simp only [Paired.stepWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (gXM_far hp (o := SS) (l := 2048) (by lom) (by lom) (.inl (by lom)) x hx).symm
  · exact (gXM_far hp (o := AH + 544 * e) (l := 544) (by lom) (by lom) (.inl (by lom)) x hx).symm
  · exact (gXM_far hp (o := AH + 544 * (e + 1)) (l := 544) (by lom) (by lom) (.inl (by lom)) x hx).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [kb.sp]; exact (hp.args.stk 2 (by enk)).symm.sub_right (below_sub (a := 48) (b := 64) (by decide) (by decide))
    · exact scr_stk hp kb (o := RB) (l := 32) (by lom)
    · exact scr_stk hp kb (o := TP P + 168 * 0) (l := 336) (by lom)

/-- **The pair computing `G`** and PRF outputs `0` and `1`, sampling entries `e` and `e + 1`
after the pairs hashing `ek`. -/
theorem pair_stepG {s₀ s : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀)
    (hM : Hybrid.MsgOk P (enL P) (ekM P) s₀) {ρ : List Byte}
    {e : Nat} (he : e + 1 < P.k * P.k) (h : BInvW P (enL P) s₀ s.mem ρ e s) (tb : MT3 P (enL P) s₀ s)
    (hm : bytesAt s.mem (sA (enL P) s₀ MB) 32 = mE s₀)
    (hst : stateAt s.mem (kA s₀ (enL P).sc) =
      Spec.Sha3.absorb 136 (Spec.Sha3.pad 136 (BitVec.ofNat 8 6) (ekE P s₀)))
    (hkey : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA s₀ 2, 32⟩) :
    WP isa (Impl.MlKem.AArch64.Kem16P.pairG sha3 P e) s fun t => ∃ mG, GOk P s₀ mG ∧
      PInvW P (enL P) s₀ mG ρ (e + 2) 2 t ∧ MT3 P (enL P) s₀ t ∧ t.gpr .x30 = s.gpr .x30 := by
  have hw := hp.wf
  have hf := hw.facts
  have hkk : P.k * P.k ≤ 16 := hf.2.2.1
  have hk1 : 0 < P.k := hf.1
  obtain hk2 : P.k ≤ 256 := by omega_using [hf.2.1]
  obtain hoa : AH + 544 * e < 65536 := by simp only [KEM.AH]; omega_using [he, hkk]
  obtain hob : AH + 544 * (e + 1) < 65536 := by simp only [KEM.AH]; omega_using [he, hkk]
  obtain hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 1 < 65536 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff]; lom
  obtain kb := h.kb
  obtain pin := pair_input (L := enL P) hp he kb tb.t
  obtain ⟨hin, gl⟩ := pairG_input hp hk hM he kb tb hkey
  obtain ⟨j0, j3⟩ := pairG_keeps hp he kb
  rw [pairG_eq]
  refine WP.mono_syms (pairOf_ok (sha3 := sha3) P hk1 hk2 (by decide) (by decide) hoa hob pin hin j0 j3
    (fun k hk v hv => sqG_ok (sha3 := sha3) hbo rfl gl hk hv) (Hybrid.x24_bit h)) fun t ht sy => ?_
  have seed {j : Nat} : Paired.seedBytes s.mem (sA (enL P) s₀ SB) j P.k = matSeed ρ (j / P.k) (j % P.k) := by
    simp only [Paired.seedBytes, h.rho, matSeed]
  rw [seed, seed] at ht
  obtain ⟨bt, fr⟩ := BInvW.pairedG hp hk he h ht
  obtain ⟨-, gk, prf⟩ := ht.extra
  have hm' : bytesAt s.mem (kA s₀ (enL P).sc + BitVec.ofNat 64 MB) 32 = mE s₀ := hm
  obtain hH : bytesAt s.mem (kA s₀ (enL P).sc) 32 = H (ekE P s₀) := by
    rw [Hybrid.bytesAt_squeeze, hst, H_eq]; rfl
  obtain ⟨key, r⟩ := gk (by decide)
  rw [gIn, hm', hH] at key r
  refine ⟨t.mem, ⟨key, r, ?_⟩, ⟨bt, Frame.refl _ _, fun N hN => ?_⟩,
    ⟨⟨?_, by rw [sy, ht.keep.rd, ht.keep.wr]; exact tb.t.readable, by rw [sy]; exact tb.t.apart,
      by rw [sy]; exact tb.t.stk⟩, by rw [sy]; exact tb.stk⟩, ht.keep.get .x30⟩
  · rw [bytesAt_frame fr (pairG_far hp hk he (o := MB) (l := 32) (by lom) (by constructor <;> lom) (by lom)
      (by lom) (.inl (by lom))) (by decide)]
    exact hm
  · obtain pr := prf N (Nat.succ_lt_succ hN)
    show Rate128 t.mem (sA (enL P) s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N)) _
    obtain ea : sA (enL P) s₀ (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) N) = bufAt (gB₀ P s₀) N := by
      simp only [bufAt, gB₀, Impl.MlKem.AArch64.Kem16P.bufOff, sA, ptr_add]
      exact congrArg (fun n => kA s₀ (enL P).sc + BitVec.ofNat 64 n) (by omega_arith)
    rw [ea]; exact pr
  · rw [sy]
    refine tb.t.artifact.frame fr fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact (pair_scratch hp he r hr).elim tb.t.apart.sub_right tb.t.stk.sub_right
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hin.tS
        · exact tb.stk
    · exact hin.tX r hr

/-- `pair_stepG`, called. -/
theorem pair_stepG_call {s₀ s : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀)
    (hM : Hybrid.MsgOk P (enL P) (ekM P) s₀) {ρ : List Byte}
    {e : Nat} (he : e + 1 < P.k * P.k) (h : BInvW P (enL P) s₀ s.mem ρ e s) (tb : MT3 P (enL P) s₀ s)
    (hm : bytesAt s.mem (sA (enL P) s₀ MB) 32 = mE s₀)
    (hst : stateAt s.mem (kA s₀ (enL P).sc) =
      Spec.Sha3.absorb 136 (Spec.Sha3.pad 136 (BitVec.ofNat 8 6) (ekE P s₀)))
    (hkey : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA s₀ 2, 32⟩) :
    WP isa (Impl.MlKem.AArch64.Kem16P.pairGCall sha3 P e) s fun t => ∃ mG, GOk P s₀ mG ∧
      PInvW P (enL P) s₀ mG ρ (e + 2) 2 t ∧ MT3 P (enL P) s₀ t := by
  obtain ⟨tr, t, ex, ⟨mG, g, hi, ht, h30⟩⟩ := pair_stepG (sha3 := sha3) hp hk hM he h.callEntry tb.callEntry hm hst hkey
  obtain hr : isa.ret s.callEntry t = some t := by
    simp only [isa, ret, h30, ite_true]
  exact ⟨_, t, Exec.call (call_callEntry s) ex hr, mG, g, hi, ht⟩

/-! ## The matrix -/

theorem placedG_le {hp : Nat} (hw : P.Wf) : Impl.MlKem.AArch64.Kem16P.placedG P hp ≤ 9 := by
  unfold Impl.MlKem.AArch64.Kem16P.placedG
  split
  · have := hw.facts
    simp only [Impl.MlKem.AArch64.Kem16P.prfs]; omega_arith
  · exact placed_le hw

theorem placedG_odd {hp : Nat} (h : Impl.MlKem.AArch64.Kem16P.single P = true) :
    Impl.MlKem.AArch64.Kem16P.placedG P hp =
      min (Impl.MlKem.AArch64.Kem16P.prfs P) (4 + 3 * (Impl.MlKem.AArch64.Kem16P.pairs P - hp)) :=
  ite_eq_left h

/-- Without a singleton, the first pair's two PRF outputs and those of the pairs after it. -/
theorem prfStart_even (h : ¬ Impl.MlKem.AArch64.Kem16P.single P = true) :
    Impl.MlKem.AArch64.Kem16P.prfStart P 1 = 2 ∧ ∀ hp, Impl.MlKem.AArch64.Kem16P.placedG P hp =
      Impl.MlKem.AArch64.Kem16P.placed P hp ∧ Impl.MlKem.AArch64.Kem16P.placed P hp =
        min (Impl.MlKem.AArch64.Kem16P.prfs P)
          (Impl.MlKem.AArch64.Kem16P.prfStart P (Impl.MlKem.AArch64.Kem16P.pairs P - hp)) :=
  ⟨by unfold Impl.MlKem.AArch64.Kem16P.prfStart; rw [ite_eq_right h], fun hp =>
    ⟨ite_eq_right h, by unfold Impl.MlKem.AArch64.Kem16P.placed; rw [ite_eq_right h, Nat.add_zero]⟩⟩

/-- An even matrix's first pair after those hashing `ek`. -/
theorem even_facts {H : Nat} (hw : P.Wf) (h : ¬ Impl.MlKem.AArch64.Kem16P.single P = true) (hP : 2 * H < P.k * P.k) :
    2 * H + 1 < P.k * P.k ∧ 1 ≤ Impl.MlKem.AArch64.Kem16P.pairs P - H ∧
      2 * (H + (Impl.MlKem.AArch64.Kem16P.pairs P - H - 1 + 1)) = P.k * P.k ∧
      min (Impl.MlKem.AArch64.Kem16P.placed P H) 2 = 2 := by
  obtain hev : P.k * P.k % 2 = 0 := by
    simp only [Impl.MlKem.AArch64.Kem16P.single, decide_eq_true_eq] at h; omega_using [h]
  have hpairs : Impl.MlKem.AArch64.Kem16P.pairs P = P.k * P.k / 2 := rfl
  obtain h1 : 1 ≤ Impl.MlKem.AArch64.Kem16P.pairs P - H := by omega_using [hev, hpairs, hP]
  refine ⟨by omega_using [hev, hP], h1, by omega_using [hev, hpairs, hP], Nat.min_eq_right ?_⟩
  have := hw.facts.1
  rw [((prfStart_even h).2 H).2]
  unfold Impl.MlKem.AArch64.Kem16P.prfStart Impl.MlKem.AArch64.Kem16P.prfs
  rw [ite_eq_right h]
  omega_using [this, h1]

/-- **The matrix with `G` in it**: the pairs hashing `ek`, the singleton or the
pair computing `G` and the first PRF outputs, then the pairs computing the
rest, up to `placedG`. -/
theorem matrixG_ok {s₀ s : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀)
    (hM : Hybrid.MsgOk P (enL P) (ekM P) s₀) (ho : HashOk P (Impl.MlKem.AArch64.Hybrid.ekSrc P))
    (hE : 2 * Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P) < P.k * P.k) {mA : Mem} {ρ : List Byte}
    (hmA : bytesAt mA (sA (enL P) s₀ MB) 32 = mE s₀)
    (h : HInvW P (enL P) (ekM P) s₀ mA ρ (ekE P s₀) 0 0 s) (tb : MT3 P (enL P) s₀ s)
    (hkey : (Region.mk (s.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA s₀ 2, 32⟩) :
    WP isa (Impl.MlKem.AArch64.Kem16P.matrixG sha3 P (Impl.MlKem.AArch64.Hybrid.ekSrc P)) s fun t => ∃ mG,
      GOk P s₀ mG ∧ PInvW P (enL P) s₀ mG ρ (P.k * P.k)
        (Impl.MlKem.AArch64.Kem16P.placedG P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P))) t ∧
      MT3 P (enL P) s₀ t := by
  have hw := hp.wf
  have hk' : 0 < P.k := hw.facts.1
  have hP := ho.pairs
  obtain hdone : (ekE P s₀).length < 136 * (3 * Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P)) := by
    have h3 : (P.ekLen / 136 + 1) % 3 = 0 := ho.three
    have : (ekE P s₀).length = P.ekLen := bytesAt_length _ _ _
    simp only [Impl.MlKem.AArch64.Hybrid.hashPairs, Impl.MlKem.AArch64.Hybrid.blocks, Impl.MlKem.AArch64.Hybrid.ekSrc]
    omega_using [h3, this]
  obtain h9 := placedG_le (P := P) (hp := Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P)) hw
  generalize hH : Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P) = H at hP h9 hdone hE ⊢
  have hpairs : Impl.MlKem.AArch64.Kem16P.pairs P = P.k * P.k / 2 := rfl
  unfold Impl.MlKem.AArch64.Kem16P.matrixG
  simp only [hH]
  apply WPs.seqs (List.append_ne_nil_of_right_ne_nil _ (by split <;> exact List.cons_ne_nil _ _))
  refine WPs.append ?_
  -- The pairs hashing `ek`.
  refine WPs.mono (WPs.range (I := fun i t => HInvW P (enL P) (ekM P) s₀ mA ρ (ekE P s₀) (2 * i) i t ∧
      MT3 P (enL P) s₀ t ∧ t.syms = s.syms)
    (fun i hi t ht => ?_) ⟨h, tb, rfl⟩) fun t ht => ?_
  · have hb' : 136 * (3 * i + 2) < (ekM P).S.len := by
      have := ho.part; have := ho.three
      rw [← hH] at hi
      simp only [Impl.MlKem.AArch64.Hybrid.hashPairs, Impl.MlKem.AArch64.Hybrid.blocks] at hi
      simp only [ekM]
      omega_arith
    refine WP.mono_syms (Hybrid.paired_step3 (sha3 := sha3) hp hk hM (by omega_arith) hb' ht.1 ht.2.1)
      fun u hu su => ?_
    rw [show 2 * (i + 1) = 2 * i + 2 by omega_arith]
    exact ⟨hu.1, hu.2, su.trans ht.2.2⟩
  obtain hst := ht.1.hash
  rw [Hybrid.hstate_done hdone] at hst
  obtain hm : bytesAt t.mem (sA (enL P) s₀ MB) 32 = mE s₀ := by
    rw [bytesAt_frame ht.1.fr (mb_bW3 hp hk) (by decide)]; exact hmA
  obtain hky : (Region.mk (t.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint ⟨kA s₀ 2, 32⟩ := by rw [ht.2.2]; exact hkey
  by_cases hs : Impl.MlKem.AArch64.Kem16P.single P = true
  case neg =>
    -- The pair computing `G` and two PRF outputs, then the pairs computing the others.
    obtain ⟨he, h1, idx, h2⟩ := even_facts hw hs hE
    obtain ⟨p1, pe⟩ := prfStart_even hs
    rw [ite_eq_right hs, (pe H).1]
    refine WPs.cons (WP.mono (pair_stepG_call (sha3 := sha3) hp hk hM (e := 2 * H) he ht.1.b ht.2.1 hm hst hky)
      fun u ⟨mG, gu, pu, mu⟩ => ?_)
    refine WPs.mono (WPs.range (I := fun j t => PInvW P (enL P) s₀ mG ρ (2 * (H + (j + 1)))
        (min (Impl.MlKem.AArch64.Kem16P.placed P H) (Impl.MlKem.AArch64.Kem16P.prfStart P (j + 1))) t ∧
          MT3 P (enL P) s₀ t)
      (fun j hj t ht => prfPair_ok (sha3 := sha3) hp hk (by omega_using [hj, idx]) ht.1 ht.2)
      ⟨by rw [Nat.zero_add, p1, h2]; exact pu, mu⟩) fun t ht => ?_
    rw [idx, Nat.sub_add_cancel h1, Nat.min_eq_left (by rw [(pe H).2]; exact Nat.min_le_right _ _)] at ht
    exact ⟨mG, gu, ht.1, ht.2⟩
  obtain hodd : P.k * P.k % 2 = 1 := by simpa [Impl.MlKem.AArch64.Kem16P.single] using hs
  rw [ite_eq_left hs]
  -- The singleton: `G` and four PRF outputs.
  refine WPs.cons (WP.mono (singleton_stepG_call (sha3 := sha3) hp hk (e := 2 * H) hE ht.1.b ht.2.1 hm hst hky)
    fun u ⟨mG, gu, pu, mu⟩ => ?_)
  -- The pairs computing the other PRF outputs.
  refine WPs.mono (WPs.range (I := fun j t => PInvW P (enL P) s₀ mG ρ (2 * (H + j) + 1)
      (min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * j)) t ∧ MT3 P (enL P) s₀ t)
    (fun j hj t ht => ?_) ⟨⟨by rw [Nat.add_zero]; exact pu.b, pu.fr, fun N hN => pu.prf N (by omega_arith)⟩, mu⟩)
    fun t ht => ?_
  · have he : 2 * (H + j) + 1 + 1 < P.k * P.k := by omega_arith
    by_cases hc : Impl.MlKem.AArch64.Kem16P.pairCountG P H j = 0
    · rw [ite_eq_left hc]
      obtain hc' : Impl.MlKem.AArch64.Kem16P.placedG P H ≤ 4 + 3 * j := by
        simp only [Impl.MlKem.AArch64.Kem16P.pairCountG] at hc; omega_arith
      refine WP.mono (paired_stepQ_call (sha3 := sha3) hp he (by omega_arith) ht.1 ht.2) fun v hv => ?_
      rw [show 2 * (H + (j + 1)) + 1 = 2 * (H + j) + 1 + 2 by omega_arith,
        show min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * (j + 1)) =
          min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * j) by omega_arith]
      exact hv
    · rw [ite_eq_right hc]
      obtain hc' : 4 + 3 * j < Impl.MlKem.AArch64.Kem16P.placedG P H := by
        simp only [Impl.MlKem.AArch64.Kem16P.pairCountG] at hc; omega_arith
      have h0 := ht.1
      rw [show min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * j) = 4 + 3 * j by omega_arith] at h0
      refine WP.mono (paired_stepP_call (sha3 := sha3) hp hk he (by omega_arith)
        (by simp only [Impl.MlKem.AArch64.Kem16P.pairCountG]; omega_arith) h0 ht.2) fun v hv => ?_
      rw [show 2 * (H + (j + 1)) + 1 = 2 * (H + j) + 1 + 2 by omega_arith,
        show min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * (j + 1)) =
          4 + 3 * j + Impl.MlKem.AArch64.Kem16P.pairCountG P H j by
          simp only [Impl.MlKem.AArch64.Kem16P.pairCountG]; omega_arith]
      exact hv
  obtain idx : 2 * (H + (Impl.MlKem.AArch64.Kem16P.pairs P - H)) + 1 = P.k * P.k := by omega_arith
  rw [idx, show min (Impl.MlKem.AArch64.Kem16P.placedG P H) (4 + 3 * (Impl.MlKem.AArch64.Kem16P.pairs P - H)) =
    Impl.MlKem.AArch64.Kem16P.placedG P H by rw [placedG_odd hs]; omega_arith] at ht
  exact ⟨mG, gu, ht.1, ht.2⟩

end VG.Proof.MlKem.AArch64.Kem16P
