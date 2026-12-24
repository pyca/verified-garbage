module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaEnd
public import VerifiedGarbage.Proof.Weierstrass.InvToM
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaRun
public import VerifiedGarbage.Proof.Framework.IsPrime
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaStart
import VerifiedGarbage.Proof.Divstep.Iter
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvBatch
import VerifiedGarbage.Proof.Divstep.TcS
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The IFMA inversion on x86-64: its contract

The setup, the batches and the end, and the arithmetic that turns the end's
`a` and sign into `x ^ (m - 2)`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma VG.Impl.Mont.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass
open VG.Proof.Divstep

/-- An odd prime divides `2^k z` only through `z`. -/
theorem cancel_pow2 {m : Nat} (hpr : IsPrime m) (hm2 : 2 < m) {k : Nat} {z : Int} (h : (2 ^ k * z) % m = 0) :
    z % m = 0 := by
  have hd : (m : Int) ∣ 2 ^ k * z := Int.dvd_of_emod_eq_zero h
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 from rfl] at hd
  rcases hpr.dvd_or_dvd hd with h2 | hz
  · have := Nat.le_of_dvd (by decide) (hpr.dvd_of_dvd_pow h2)
    omega
  · exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr hz)

/-- The arithmetic of the end: `acc = ±norm a` is `x ^ (m - 2)` in Montgomery form. -/
theorem ifma_arith {m X e : Nat} [NeZero m] (hpr : IsPrime m) (hT : InvToM m) (hm2 : 2 < m) (hm364 : 2 ^ 364 < m)
    (hR : UnitMod m (2 ^ e)) (hX : X < m) {c d f g a b : Int} (Rk : RunOk m X c 19 885 d f g a b)
    (hc : c = ((2 ^ 19 * (2 ^ e) ^ 2 % m : Nat) : Int))
    (hdone : (divsteps 885 (1, (m : Int), (X : Int))).2.2 = 0 ∧
      (divsteps 885 (1, (m : Int), (X : Int))).2.1.natAbs = Int.gcd m X)
    {A acc : Nat} (hA : (A : Int) = norm m a) (hacc : acc = if -2 ^ 364 ≤ f ∧ f < 0 then m - A else A) :
    acc < m ∧ toM m (2 ^ e) acc = toM m (2 ^ e) X ^ (m - 2) := by
  obtain ⟨σ, hσ, hd⟩ := Rk.dfg
  rw [hd] at hdone
  obtain ⟨-, hfa⟩ := hdone
  dsimp only at hfa
  obtain ⟨A0, A1⟩ : 0 ≤ (A : Int) ∧ (A : Int) < m := by rw [hA]; exact norm_range Rk.a0 Rk.a1
  have hAm : A < m := by omega
  have hAa : (A : Int) ≡ a [ZMOD m] := hA ▸ norm_cong
  by_cases hX0 : X = 0
  · subst hX0
    have ha0 : a = 0 := Rk.zero (by simp)
    have hA0 : A = 0 := by rw [ha0] at hA; simp only [norm] at hA; omega
    rw [Nat.cast_zero, Int.gcd_zero_right, Int.natAbs_natCast] at hfa
    have hf : ¬ (-2 ^ 364 ≤ f ∧ f < 0) := by
      rcases hσ with rfl | rfl <;> omega
    have hacc0 : acc = 0 := by rw [hacc]; simp only [hf, ↓reduceIte, hA0]
    refine ⟨by omega, hT (a := 0) (Cs := 0) (K := 0) (f := 0) hm2 hR (by omega) (fun _ => rfl)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (by rw [hacc0]; simp)⟩
  · have hcop : Int.gcd m X = 1 := by rw [Int.gcd_natCast_natCast]; exact hpr.coprime_of_lt hX0 hX
    rw [hcop] at hfa
    have hf1 : f = 1 ∨ f = -1 := by rcases hσ with rfl | rfl <;> omega
    have hc' : c ≡ 2 ^ 19 * (2 ^ e) ^ 2 [ZMOD m] := by
      rw [hc]; push_cast; exact Int.emod_emod_of_dvd _ (dvd_refl _)
    have hcd : (m : Int) ∣ 2 ^ 19 * (2 ^ e) ^ 2 - c := Int.ModEq.dvd hc'
    have hfd : (m : Int) ∣ c * f - 2 ^ 19 * X * a := Int.dvd_of_emod_eq_zero Rk.fa
    obtain ⟨k2, hk2⟩ : (m : Int) ∣ a - A := Int.ModEq.dvd hAa
    have hR2 : ¬ (m : Int) ∣ (2 ^ e) ^ 2 := fun hd => by
      rw [Int.ofNat_dvd_left, Int.natAbs_pow, Int.natAbs_pow, show (2 : Int).natAbs = 2 from rfl] at hd
      have := Nat.le_of_dvd (by decide) (hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow hd))
      omega
    -- `acc · x ≡ R²`, and `acc < m`.
    obtain ⟨⟨k, hk⟩, hlt⟩ : (m : Int) ∣ (2 ^ e) ^ 2 - acc * X ∧ acc < m := by
      rcases hf1 with rfl | rfl
      · have hn : ¬ (-2 ^ 364 ≤ (1 : Int) ∧ (1 : Int) < 0) := by omega
        rw [hacc]; simp only [hn, ↓reduceIte]
        have h1 : (m : Int) ∣ 2 ^ 19 * ((2 ^ e) ^ 2 - X * a) := by
          have := Int.dvd_add hcd hfd
          rwa [show 2 ^ 19 * ((2 : Int) ^ e) ^ 2 - c + (c * 1 - 2 ^ 19 * X * a) = 2 ^ 19 * ((2 ^ e) ^ 2 - X * a) by
            ring] at this
        obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero (cancel_pow2 hpr hm2 (Int.emod_eq_zero_of_dvd h1))
        exact ⟨⟨k1 + X * k2, by linear_combination hk1 + (X : Int) * hk2⟩, hAm⟩
      · have hy : -2 ^ 364 ≤ (-1 : Int) ∧ (-1 : Int) < 0 := by omega
        rw [hacc]; simp only [hy, and_self, ↓reduceIte]
        have h1 : (m : Int) ∣ 2 ^ 19 * ((2 ^ e) ^ 2 + X * a) := by
          have := Int.dvd_sub hcd hfd
          rwa [show 2 ^ 19 * ((2 : Int) ^ e) ^ 2 - c - (c * -1 - 2 ^ 19 * X * a) = 2 ^ 19 * ((2 ^ e) ^ 2 + X * a) by
            ring] at this
        obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero (cancel_pow2 hpr hm2 (Int.emod_eq_zero_of_dvd h1))
        have hA0 : A ≠ 0 := fun h => by
          rw [h] at hk2
          exact hR2 ⟨k1 - X * k2, by push_cast at hk2; linear_combination hk1 - (X : Int) * hk2⟩
        refine ⟨⟨k1 - X - X * k2, ?_⟩, by omega⟩
        rw [Nat.cast_sub hAm.le]
        linear_combination hk1 - (X : Int) * hk2
    obtain ⟨a0, -, ha0⟩ := Nat.exists_mul_mod_eq_one_of_coprime (k := m) (n := X)
      (by rw [Int.gcd_natCast_natCast] at hcop; exact Nat.Coprime.symm hcop) (by omega)
    obtain ⟨q, hq⟩ : ∃ q : Int, (X : Int) * a0 = 1 + m * q := ⟨(X * a0 / m : Nat), by
      have := Nat.mod_add_div (X * a0) m; rw [ha0] at this
      have h' : ((X * a0 : Nat) : Int) = ((1 + m * (X * a0 / m) : Nat) : Int) := by rw [this]
      push_cast at h'; exact h'⟩
    refine ⟨hlt, hT (a := a0) (Cs := (2 ^ e) ^ 3) (K := 1) (f := 1) hm2 hR hX (fun h => absurd h hX0) (fun _ => ?_)
      (fun _ => ?_) ?_⟩
    · have h' : (((X * a0 % m : Nat) : Int)) = 1 := by rw [ha0]; rfl
      push_cast at h' ⊢
      rw [Int.one_mul, Int.mul_one, h', Int.emod_eq_of_lt (by omega) (by omega)]
    · push_cast; rw [Int.one_mul, Int.one_mul]
    · have h' : ((acc * 2 ^ e : Nat) : Int) % m = ((a0 * (2 ^ e) ^ 3 : Nat) : Int) % m := by
        refine Int.modEq_iff_dvd.mpr ⟨2 ^ e * (acc * q + a0 * k), ?_⟩
        push_cast
        linear_combination ((2 : Int) ^ e * a0) * hk + ((2 : Int) ^ e * acc) * hq
      exact_mod_cast h'

/-- The IFMA inversion's constants, which its caller stores: the seed
`2^19 R² mod m` at `sd` and `-m⁻¹ mod 2^64` at `md`, apart from the working area. -/
def SeedOkI (P : InvCfg) (size m : Nat) (mem : Mem) (base : Addr) : Prop :=
  match P.seed with
  | none => False
  | some (sd, md) => sd + 8 * P.M.n ≤ size ∧ md + 8 ≤ size ∧
      (sd + 8 * P.M.n ≤ P.tbl ∨ P.tbl + invTbl P.M.n ≤ sd) ∧ (md + 8 ≤ P.tbl ∨ P.tbl + invTbl P.M.n ≤ md) ∧
      wordsVal mem base sd P.M.n = P.seedOfI m ∧ word mem base md = P.M.minv

/-- The IFMA inversion leaves `[acc] = [base]^(m - 2)` (in Montgomery form), for six words and
a prime `m` above `2^364` (`2 ^ (64 n - 20)`). -/
theorem invI_ok {P : InvCfg} {base : Addr} {size m : Nat} [NeZero m] (hpr : IsPrime m) (hT : InvToM m)
    (hL : InvLay P size) (hn : P.M.n = 6) (hm364 : 2 ^ (64 * P.M.n - 20) < m) (hR : UnitMod m (2 ^ (64 * P.M.n))) {s : State}
    (hs : Scr s base size) (hM : ModOkW P.M size m s.mem base) (hX : wordsVal s.mem base P.base P.M.n < m)
    (hSd : SeedOkI P size m s.mem base) :
    WP isa (InvCfg.invI P) s fun s' => KeepRegs (invClob P.M.n) s s' ∧ Unch base (invW P) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc P.M.n < m ∧
      toM m (2 ^ (64 * P.M.n)) (wordsVal s'.mem base P.acc P.M.n) =
        toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base P.base P.M.n) ^ (m - 2) := by
  replace hm364 : 2 ^ 364 < m := Eq.mp (congrArg (fun k => 2 ^ k < m) (show 64 * P.M.n - 20 = 364 by rw [hn])) hm364
  have nw := hs.nowrap
  cases hseed : P.seed with
  | none => simp only [SeedOkI, hseed] at hSd
  | some p =>
  obtain ⟨sd, md⟩ := p
  simp only [SeedOkI, hseed] at hSd
  obtain ⟨hsd, hmd, asd, amd, hsv, hmv⟩ := hSd
  have htbl := hL.tbl; have hmt := hL.mo_tbl; have hbt := hL.base_tbl; have hmo := hM.mo; have hba := hL.base
  unfold invTbl at htbl hmt hbt asd amd
  rw [hn] at htbl hmt hbt asd amd hsd hmo hba
  have hm2 : 2 < m := by omega
  have hm2' : m % 2 = 1 := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩) (by omega)
    · omega
  have hmval : wordsVal s.mem base P.M.mo 6 = m := by rw [← hn]; exact hM.val
  have hmP : m < 2 ^ (64 * P.M.n) := hM.val ▸ wordsVal_lt _ _ _ _
  have hcm : wordsVal s.mem base sd 6 < m := by rw [← hn, hsv, InvCfg.seedOfI]; exact Nat.mod_lt _ (by omega)
  have G : IGlob base size P.tbl m (word s.mem base md).toNat (wordsVal s.mem base P.base P.M.n) := by
    refine ⟨by simp only [oCnt]; omega, nw, hm2', by omega, by rw [hn] at hmP; omega, ?_, BitVec.isLt _,
      Int.natCast_nonneg _, by exact_mod_cast hX⟩
    rw [hmv, ← Nat.mod_mod_of_dvd _ (by decide : 2 ^ 52 ∣ 2 ^ 64), hM.inv, Nat.zero_mod]
  simp only [InvCfg.invI, hseed]
  refine WP.seq (WP.mono (start_ok P hs (by simp only [oCnt]; omega) (by omega) (by omega) (by omega) hmd
    (by omega) (by omega) (by omega) (by omega) (by rw [hmval]; exact hcm))
    fun s₁ ⟨L₁, O₁, g₁, r₁, w₁⟩ => ?_)
  rw [hmval, show (6 : Nat) = P.M.n from hn.symm] at L₁
  refine WP.seq (WP.mono (loop_ok G (by decide) (by decide) L₁) fun s₂ L₂ => ?_)
  obtain ⟨j, n', N, d, f, g, a, b, B, hj, hnN, -, g₂, O₂, r₂, w₂⟩ := L₂
  rw [WP.block_append_iff]
  refine WP.mono (batchLast_ok G B (by omega)) fun s₃ ⟨a₃, b₃, B₃, g₃, O₃, r₃, w₃⟩ => ?_
  have U₃ : Unch base [(P.tbl, invTbl P.M.n)] s.mem s₃.mem := fun y hy => by
    have hy' := hy _ (List.mem_singleton_self _)
    simp only [invTbl, hn] at hy'
    rw [O₃ y (by simp only [oCW]; omega), O₂ y (by simp only [oCW]; omega), O₁ y (by omega)]
  have hM₃ : ModOkW P.M size m s₃.mem base := modOk_out hM U₃ (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; have := hL.mo_tbl; unfold invTbl at this; exact this) nw
  refine WP.mono (finI_ok P hn hL G B₃ hM₃ hseed) fun t ⟨d', f', g', a', b', R, A, hA, hacc, K₄, U₄⟩ => ?_
  have R' : RunOk m (wordsVal s.mem base P.base P.M.n) (wordsVal s.mem base sd P.M.n) 19 885 d' f' g' a' b' := by
    rw [show j + 1 + 1 = 19 by omega, show n' + N + 18 = 885 by omega] at R; exact R
  have hdone := divsteps_modulus (m := m) (g := (wordsVal s.mem base P.base P.M.n : Int)) (n := P.M.n) (N := 885) (by exact_mod_cast hm2')
    (Int.natCast_nonneg _) (by exact_mod_cast hX.le) (by exact_mod_cast hmP)
    (Or.inr (Or.inr (Or.inl ⟨by omega, le_rfl⟩)))
  obtain ⟨hlt, hval⟩ := ifma_arith hpr hT hm2 hm364 hR hX R' (by rw [hsv, InvCfg.seedOfI]) hdone hA hacc
  refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_, hlt, hval⟩
  · have hsub : ∀ r' ∈ chunkRegsR, r' ∈ invClob P.M.n := by rw [hn]; decide
    have hr' : r ∉ chunkRegsR := fun h => hr (hsub r h)
    rw [K₄.gpr r (fun h => hr (mem_invClob_of_powClob h)), g₃ r hr', g₂ r hr', g₁ r hr']
  · rw [K₄.rd, r₃, r₂, r₁]
  · rw [K₄.wr, w₃, w₂, w₁]
  · refine (U₃.trans U₄).mono fun w hw => ?_
    simp only [invW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with hw | hw | hw | hw <;> simp only [hw, true_or, or_true]

end VG.Proof.Weierstrass.X86_64.IV
