module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.IntSteps
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.IntLanes
import VerifiedGarbage.Proof.Divstep52.Bound

/-!
# The P-384 IFMA inversion on x86-64: a pass, as integers

The four lanes `f`, `g`, `d`, `e` after an update by a matrix `T` (`upd_lanes`): `f`, `g` the
exact quotients, `d`, `e` their quotients made exact by a multiple of the modulus.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52
open VG.Proof.Divstep52 (Mat Tracks mat run halfDelta)
local notation "DS" => VG.Proof.Divstep52.State
open VG.Proof.Poly1305.X86_64.Avx2 (sel4)
local notation "word" => VG.Proof.Divstep52.word

/-- The update's constants: the modulus's limbs, its inverse, which lanes are `d`, `e`, the bias. -/
def Consts (M : Int) (U : UIn) : Prop :=
  ∀ k, k < 4 → (∀ j, j < 8 → (U.m j k).toNat < 2 ^ 52) ∧ LIn.val8 (fun j => ((U.m j k).toNat : Int)) = M ∧
    U.bias k = word (2 ^ 51) ∧ (k < 2 → U.dev k = 0) ∧
    (2 ≤ k → U.dev k = BitVec.allOnes 64 ∧ (U.minv k).toNat % 2 ^ 52 * (U.m 0 k).toNat % 2 ^ 52 = 2 ^ 52 - 1)

/-- Lane `k`'s entry of the matrix, and its partner's. -/
def own (T : Mat) (k : Nat) : Int := if k % 2 = 0 then T.u else T.r
def across (T : Mat) (k : Nat) : Int := if k % 2 = 0 then T.v else T.q

/-- The update's matrix `T`. -/
def Mtx (U : UIn) (T : Mat) : Prop :=
  (-2 ^ 52 ≤ T.u ∧ T.u < 2 ^ 52) ∧ (-2 ^ 52 ≤ T.v ∧ T.v < 2 ^ 52) ∧ (-2 ^ 52 ≤ T.q ∧ T.q < 2 ^ 52) ∧
    (-2 ^ 52 ≤ T.r ∧ T.r < 2 ^ 52) ∧ 2 ∣ T.u + T.v ∧ 2 ∣ T.q + T.r ∧ T.RowsLe (2 ^ 52) ∧
    ∀ k, k < 4 → U.nd k = word (own T k) ∧ U.nc k = word (across T k) ∧ U.b1 k = decide (own T k < 0) ∧
      U.b2 k = decide (across T k < 0)

theorem own0 (T : Mat) : own T 0 = T.u := rfl
theorem own1 (T : Mat) : own T 1 = T.r := rfl
theorem own2 (T : Mat) : own T 2 = T.u := rfl
theorem own3 (T : Mat) : own T 3 = T.r := rfl
theorem across0 (T : Mat) : across T 0 = T.v := rfl
theorem across1 (T : Mat) : across T 1 = T.q := rfl
theorem across2 (T : Mat) : across T 2 = T.v := rfl
theorem across3 (T : Mat) : across T 3 = T.q := rfl

theorem sel177_eq : ∀ k, k < 4 → sel4 177 k = (if k % 2 = 0 then k + 1 else k - 1) := by decide

/-- Lane `k` after the update, its partner `k'`. -/
theorem lane_ok {M : Int} {U : UIn} {T : Mat} (hC : Consts M U) (hT : Mtx U T) {X : Nat → Int}
    (hX : ∀ k, k < 4 → Rep (fun j => U.x j k) (X k)) {k : Nat} (hk : k < 4) {B : Int}
    (hB : |X k| ≤ B ∧ |X (sel4 177 k)| ≤ B) (hM : 0 ≤ M) (hBM : B + M < (2 ^ 52) ^ 7 * 2 ^ 51)
    (hfg : k < 2 → 2 ^ 52 ∣ own T k * X k + across T k * X (sel4 177 k)) :
    ∃ R, Rep (fun j => U.outW j k) R ∧
      2 ^ 52 * R = own T k * X k + across T k * X (sel4 177 k) + ((U.t k).toNat : Int) * M ∧
      |R| ≤ B + M ∧ (k < 2 → U.t k = 0) := by
  obtain ⟨hm, hv, hbias, hd0, hd1⟩ := hC k hk
  obtain ⟨a1, a2, a3, a4, e1, e2, ⟨r1, r2⟩, hk'⟩ := hT
  obtain ⟨hnd, hnc, hb1, hb2⟩ := hk' k hk
  have hxk := hX k hk
  have hyk : Rep (fun j => U.y j k) (X (sel4 177 k)) := hX _ (VG.Proof.Weierstrass.X86_64.Inv52.sel177 k hk)
  have hl : U.Limbs k := fun j hj => ⟨hxk.1 j hj, hyk.1 j hj, hm j hj⟩
  have bo : (-2 ^ 52 ≤ own T k ∧ own T k < 2 ^ 52) ∧ (-2 ^ 52 ≤ across T k ∧ across T k < 2 ^ 52) ∧
      2 ∣ own T k + across T k ∧ |own T k| + |across T k| ≤ 2 ^ 52 := by
    unfold own across; split_ifs
    · exact ⟨a1, a2, e1, r1⟩
    · exact ⟨a4, a3, by rw [add_comm]; exact e2, by rw [add_comm]; exact r2⟩
  obtain ⟨⟨n1, n2⟩, ⟨n1', n2'⟩, ne, nr⟩ := bo
  have hd := U.d_word n1 n2 k hnd hb1
  have ha := U.a_word n1' n2' k hnc hb2
  have hdv : 2 ^ 52 ∣ own T k * X k + across T k * X (sel4 177 k) + ((U.t k).toNat : Int) * M := by
    by_cases h2 : k < 2
    · rw [U.t_zero (hd0 h2), show (0 : BitVec 64).toNat = 0 from rfl]; simpa using hfg h2
    · obtain ⟨hdev, hmv⟩ := hd1 (by omega)
      have := U.dvd_of_lo0 hd ha (U.lo0_dev hl hdev hmv)
      rwa [hxk.2, hyk.2, hv] at this
  obtain ⟨R, hR⟩ := hdv
  have ht := U.t_lt k
  have row := VG.Proof.Divstep52.abs_row_le nr hB.1 hB.2
  have hRb : |R| ≤ B + M := by
    have : |(2 : Int) ^ 52 * R| ≤ 2 ^ 52 * B + 2 ^ 52 * M := by
      rw [← hR]
      refine (abs_add_le _ _).trans ?_
      have : |((U.t k).toNat : Int) * M| ≤ 2 ^ 52 * M := by
        rw [abs_mul, abs_of_nonneg hM, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by omega) hM
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2 ^ 52)] at this
    nlinarith
  refine ⟨R, U.lane_rep hxk hyk hm n1 n2 n1' n2' ne hnd hnc hb1 hb2 hbias (by rw [hv]; exact hR.symm)
    (by have := abs_le.mp hRb; linarith [abs_nonneg (X k)]) (by have := abs_le.mp hRb; linarith),
    hR.symm, hRb, fun h2 => U.t_zero (hd0 h2)⟩

/-- The masks of the matrix's signs: lanes 0 and 2 the sign of `A`, lanes 1 and 3 of `D`. -/
theorem kmovw_smW {A D : Int} (a1 : -2 ^ 63 ≤ A) (a2 : A < 2 ^ 63) (d1 : -2 ^ 63 ≤ D) (d2 : D < 2 ^ 63)
    {k : Nat} (hk : k < 4) :
    (kmovw (smW (word A) (word D))).getLsbD k = decide (if k % 2 = 0 then A < 0 else D < 0) := by
  unfold smW
  rw [word_shr63 a1 a2, word_shr63 d1 d2]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  by_cases ha : A < 0 <;> by_cases hd : D < 0 <;> simp only [ha, hd, ite_true, ite_false] <;>
    rcases hk' with rfl | rfl | rfl | rfl <;> decide

/-- The low three limbs of a lane. -/
theorem rep_low3 {l : Nat → BitVec 64} {X : Int} (h : Rep l X) :
    (2 : Int) ^ 156 ∣ X - ((l 0).toNat + 2 ^ 52 * (l 1).toNat + 2 ^ 104 * (l 2).toNat) := by
  rw [← h.2]
  unfold V LIn.val8
  exact ⟨(l 3).toNat + 2 ^ 52 * ((l 4).toNat + 2 ^ 52 * ((l 5).toNat + 2 ^ 52 * ((l 6).toNat +
    2 ^ 52 * (l 7).toNat))) - (2 ^ 52) ^ 4 * 2 ^ 51, by ring⟩

/-- The next pass's words are those of the state after `51` steps, negated. -/
theorem next_ofState (P : PIn) {s : DS} (h : P.OfState s) (ho : s.f % 2 = 1) (hy : |s.y| + 51 ≤ 2 ^ 62)
    (hF : Rep (fun j => P.U.outW j 0) s.f) (hG : Rep (fun j => P.U.outW j 1) s.g) :
    P.next.OfState ⟨(run halfDelta s 51).y, -(run halfDelta s 51).f, -(run halfDelta s 51).g⟩ := by
  obtain ⟨m1, m2, m3, m4, mc⟩ := P.steps_mat h ho hy
  obtain ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩⟩ := mat51_entries s
  obtain ⟨sf, sg⟩ := VG.Proof.Divstep52.mat_spec halfDelta s ho 51
  have fl : P.I.fl = word (-(run halfDelta s 51).f) := by
    show lowW P.I.a1 P.I.a2 (P.U.outW 0 0) (P.U.outW 0 1) (P.U.outW 1 0) (P.U.outW 1 1) (P.U.outW 2 0)
      (P.U.outW 2 1) = _
    rewrite [m1, m2, lowW_eq (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ (rep_low3 hF) (rep_low3 hG)]
    refine congrArg word ?_
    rw [show -2 * (mat halfDelta s 51).u * s.f + -2 * (mat halfDelta s 51).v * s.g =
      2 ^ 52 * (-(run halfDelta s 51).f) by linear_combination (2 : Int) * sf]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have gl : P.I.gl = word (-(run halfDelta s 51).g) := by
    show lowW P.I.a3 P.I.a4 (P.U.outW 0 0) (P.U.outW 0 1) (P.U.outW 1 0) (P.U.outW 1 1) (P.U.outW 2 0)
      (P.U.outW 2 1) = _
    rewrite [m3, m4, lowW_eq (by omega) (by omega) (by omega) (by omega) _ _ _ _ _ _ (rep_low3 hF) (rep_low3 hG)]
    refine congrArg word ?_
    rw [show -2 * (mat halfDelta s 51).q * s.f + -2 * (mat halfDelta s 51).r * s.g =
      2 ^ 52 * (-(run halfDelta s 51).g) by linear_combination (2 : Int) * sg]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show P.I.fl &&& 0x3ffffff = _; rw [fl, and_26]
  · show P.I.gl &&& 0x3ffffff = _; rw [gl, and_26]
  · show P.I.fl >>> 26 = _; rw [fl]
  · show P.I.gl >>> 26 = _; rw [gl]
  · show (⟨(P.I.fl <<< 38) >>> 32, ((P.I.gl <<< 38) >>> 31) ||| (1 : BitVec 64) <<< (60 : Nat), P.I.c⟩ :
      VG.Proof.Divstep52.Regs VG.Proof.Divstep52.Word) = _
    rw [fl, gl, low_a, low_b, mc]

/-- From `g = 0` the steps only halve `g` and count. -/
theorem run_g_zero (s : DS) (hg : s.g = 0) (n : Nat) :
    run halfDelta s n = ⟨s.y + n, s.f, 0⟩ ∧ mat halfDelta s n = ⟨2 ^ n, 0, 0, 1⟩ := by
  induction n with
  | zero => obtain ⟨y, f, g⟩ := s; subst hg; exact ⟨by simp [run], rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · show VG.Proof.Divstep52.step _ (run halfDelta s n) = _
      rw [h1]; simp [VG.Proof.Divstep52.step, VG.Proof.Divstep52.halfDelta, VG.Proof.Divstep52.halfKind,
        VG.Proof.Divstep52.bit]; ring
    · rw [VG.Proof.Divstep52.mat_succ, h2, h1]
      simp [VG.Proof.Divstep52.stepMat, Mat.mul, pow_succ, mul_comm]

/-- What holds before a pass (or the finish): the update takes the lanes `X` by `T` to `s`'s `f`, `g`
and to `d`, `e` that track them (`d x ≡ c f`), the pass's words are `s`'s. -/
def PInv (M x c B : Int) (P : PIn) (s : DS) : Prop :=
  ∃ (X : Nat → Int) (T : Mat), Consts M P.U ∧ Mtx P.U T ∧ (∀ k, k < 4 → Rep (fun j => P.U.x j k) (X k)) ∧
    |X 0| ≤ M ∧ |X 1| ≤ M ∧ |X 2| ≤ B ∧ |X 3| ≤ B ∧
    2 ^ 52 * s.f = T.u * X 0 + T.v * X 1 ∧ 2 ^ 52 * s.g = T.q * X 0 + T.r * X 1 ∧
    Tracks M x c (X 0) (X 2) ∧ Tracks M x c (X 1) (X 3) ∧ P.OfState s ∧
    (x = 0 → X 1 = 0 ∧ M ∣ X 2 ∧ T.v = 0 ∧ T.q = 0)

theorem abs_le_of_row {u v a b M : Int} (h : |u| + |v| ≤ 2 ^ 52) (ha : |a| ≤ M) (hb : |b| ≤ M) {F : Int}
    (hF : 2 ^ 52 * F = u * a + v * b) : |F| ≤ M := by
  have := VG.Proof.Divstep52.abs_row_le h ha hb
  rw [← hF, abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2 ^ 52)] at this
  nlinarith

/-- The lanes after the update. -/
theorem PInv.lanes {M x c B : Int} {P : PIn} {s : DS} (h : PInv M x c B P s) (hM : 0 ≤ M) (hMo : M % 2 = 1)
    (hBM : B + M < (2 ^ 52) ^ 7 * 2 ^ 51) (hMM : M + M < (2 ^ 52) ^ 7 * 2 ^ 51) :
    ∃ D E, Rep (fun j => P.U.outW j 0) s.f ∧ Rep (fun j => P.U.outW j 1) s.g ∧
      Rep (fun j => P.U.outW j 2) D ∧ Rep (fun j => P.U.outW j 3) E ∧ |s.f| ≤ M ∧ |s.g| ≤ M ∧
      |D| ≤ B + M ∧ |E| ≤ B + M ∧ Tracks M x c s.f D ∧ Tracks M x c s.g E ∧ (x = 0 → s.g = 0 ∧ M ∣ D) := by
  obtain ⟨X, T, hC, hT, hX, b0, b1, b2, b3, hf, hg, td, te, -, hz⟩ := h
  have rows := hT.2.2.2.2.2.2.1
  have s0 : sel4 177 0 = 1 := by decide
  have s1 : sel4 177 1 = 0 := by decide
  have s2 : sel4 177 2 = 3 := by decide
  have s3 : sel4 177 3 = 2 := by decide
  have p0 : 0 < (2 : Int) ^ 52 := by norm_num
  obtain ⟨R0, h0, e0, -, t0⟩ := lane_ok hC hT hX (k := 0) (by decide) (B := M) ⟨b0, s0 ▸ b1⟩ hM hMM
    (fun _ => ⟨s.f, by rw [s0, own0, across0]; exact hf.symm⟩)
  obtain ⟨R1, h1, e1, -, t1⟩ := lane_ok hC hT hX (k := 1) (by decide) (B := M) ⟨b1, s1 ▸ b0⟩ hM hMM
    (fun _ => ⟨s.g, by rw [s1, own1, across1]; linear_combination -hg⟩)
  obtain ⟨D, h2, e2, d2, -⟩ := lane_ok hC hT hX (k := 2) (by decide) (B := B) ⟨b2, s2 ▸ b3⟩ hM hBM
    (fun h => absurd h (by decide))
  obtain ⟨E, h3, e3, d3, -⟩ := lane_ok hC hT hX (k := 3) (by decide) (B := B) ⟨b3, s3 ▸ b2⟩ hM hBM
    (fun h => absurd h (by decide))
  rw [t0 (by decide), show (0 : BitVec 64).toNat = 0 from rfl, s0] at e0
  rw [t1 (by decide), show (0 : BitVec 64).toNat = 0 from rfl, s1] at e1
  rw [s2] at e2; rw [s3] at e3
  rw [own0, across0] at e0; rw [own1, across1] at e1; rw [own2, across2] at e2; rw [own3, across3] at e3
  have r0 : R0 = s.f := mul_left_cancel₀ p0.ne' (by rw [e0, hf]; ring)
  have r1 : R1 = s.g := mul_left_cancel₀ p0.ne' (by rw [e1, hg]; ring)
  subst r0 r1
  refine ⟨D, E, h0, h1, h2, h3, abs_le_of_row rows.1 b0 b1 hf, abs_le_of_row rows.2 b0 b1 hg, d2, d3, ?_, ?_,
    fun hx => ?_⟩
  rotate_left 2
  · obtain ⟨z1, ⟨k2, hk2⟩, z3, z4⟩ := hz hx
    rw [z1, z4] at hg; rw [z3, hk2] at e2
    refine ⟨mul_left_cancel₀ p0.ne' (by rw [hg]; ring), ?_⟩
    exact VG.Proof.Divstep52.odd_dvd_of_dvd_pow_mul hMo 52 ⟨T.u * k2 + (P.U.t 2).toNat, by rw [e2]; ring⟩
  · exact Tracks.update (N := 52) (k := 52) (a := 1) hMo td te hf
      ⟨(P.U.t 2).toNat, by rw [e2]; ring⟩ ⟨0, by ring⟩
  · exact Tracks.update (N := 52) (k := 52) (a := 1) hMo td te hg
      ⟨(P.U.t 3).toNat, by rw [e3]; ring⟩ ⟨0, by ring⟩

/-- The next pass's matrix: `-2` times the `51` steps'. -/
def nextMat (s : DS) : Mat :=
  ⟨-2 * (mat halfDelta s 51).u, -2 * (mat halfDelta s 51).v, -2 * (mat halfDelta s 51).q, -2 * (mat halfDelta s 51).r⟩

/-- The state after a pass: `51` steps, negated. -/
def nextState (s : DS) : DS :=
  ⟨(run halfDelta s 51).y, -(run halfDelta s 51).f, -(run halfDelta s 51).g⟩

theorem mtx_next (P : PIn) {s : DS} (h : P.OfState s) (ho : s.f % 2 = 1) (hy : |s.y| + 51 ≤ 2 ^ 62) :
    Mtx P.U' (nextMat s) := by
  obtain ⟨m1, m2, m3, m4, -⟩ := P.steps_mat h ho hy
  obtain ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩⟩ := mat51_entries s
  obtain ⟨w1, w2⟩ := VG.Proof.Divstep52.mat_rowsLe halfDelta s 51
  refine ⟨⟨u1, u2⟩, ⟨v1, v2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩, ⟨-(mat halfDelta s 51).u - (mat halfDelta s 51).v, by
    simp only [nextMat]; ring⟩, ⟨-(mat halfDelta s 51).q - (mat halfDelta s 51).r, by simp only [nextMat]; ring⟩,
    ⟨?_, ?_⟩, fun k hk => ?_⟩
  · simp only [nextMat, abs_mul, abs_neg, abs_two]; norm_num at w1 ⊢; linarith
  · simp only [nextMat, abs_mul, abs_neg, abs_two]; norm_num at w2 ⊢; linarith
  · have k1 := kmovw_smW (A := -2 * (mat halfDelta s 51).u) (D := -2 * (mat halfDelta s 51).r)
      (by omega) (by omega) (by omega) (by omega) hk
    have k2 := kmovw_smW (A := -2 * (mat halfDelta s 51).v) (D := -2 * (mat halfDelta s 51).q)
      (by omega) (by omega) (by omega) (by omega) hk
    rw [← m1, ← m4] at k1; rw [← m2, ← m3] at k2
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (if k % 2 = 0 then P.I.a1 else P.I.a4) = _
      unfold own nextMat; split_ifs
      · exact m1
      · exact m4
    · show (if k % 2 = 0 then P.I.a2 else P.I.a3) = _
      unfold across nextMat; split_ifs
      · exact m2
      · exact m3
    · show (kmovw (smW P.I.a1 P.I.a4)).getLsbD k = _
      rw [k1]; unfold own nextMat; split_ifs <;> rfl
    · show (kmovw (smW P.I.a2 P.I.a3)).getLsbD k = _
      rw [k2]; unfold across nextMat; split_ifs <;> rfl

/-- A pass keeps the invariant, `d` and `e` growing by at most `M`. -/
theorem PInv.next {M x c B : Int} {P : PIn} {s : DS} (h : PInv M x c B P s) (hM : 0 ≤ M) (hMo : M % 2 = 1)
    (hBM : B + M < (2 ^ 52) ^ 7 * 2 ^ 51) (hMM : M + M < (2 ^ 52) ^ 7 * 2 ^ 51) (ho : s.f % 2 = 1)
    (hy : |s.y| + 51 ≤ 2 ^ 62) : PInv M x c (B + M) P.next (nextState s) := by
  obtain ⟨D, E, h0, h1, h2, h3, bf, bg, bd, be, td, te, hz⟩ := h.lanes hM hMo hBM hMM
  obtain ⟨X, T, hC, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := h
  obtain ⟨sf, sg⟩ := VG.Proof.Divstep52.mat_spec halfDelta s ho 51
  refine ⟨fun k => [s.f, s.g, D, E].getD k 0, nextMat s, hC, mtx_next P hs ho hy, fun k hk => ?_, bf, bg, bd, be,
    ?_, ?_, td, te, next_ofState P hs ho hy h0 h1, fun hx => ?_⟩
  · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · show 2 ^ 52 * -(run halfDelta s 51).f = -2 * (mat halfDelta s 51).u * s.f + -2 * (mat halfDelta s 51).v * s.g
    linear_combination (-2 : Int) * sf
  · show 2 ^ 52 * -(run halfDelta s 51).g = -2 * (mat halfDelta s 51).q * s.f + -2 * (mat halfDelta s 51).r * s.g
    linear_combination (-2 : Int) * sg
  · obtain ⟨g0, dd⟩ := hz hx
    have m0 := (run_g_zero s g0 51).2
    refine ⟨g0, dd, ?_, ?_⟩
    · show -2 * (mat halfDelta s 51).v = 0; rw [m0]; rfl
    · show -2 * (mat halfDelta s 51).q = 0; rw [m0]; rfl

/-- `n` passes keep the invariant. -/
theorem PInv.iter {M x c : Int} (hM : 0 ≤ M) (hMo : M % 2 = 1) (hMM : M + M < (2 ^ 52) ^ 7 * 2 ^ 51) :
    ∀ (n : Nat) {B : Int} {P : PIn} {s : DS}, PInv M x c B P s → s.f % 2 = 1 → |s.y| + 51 * n ≤ 2 ^ 62 →
      B + n * M < (2 ^ 52) ^ 7 * 2 ^ 51 →
      PInv M x c (B + n * M) (Nat.repeat PIn.next n P) (Nat.repeat nextState n s) ∧
        (Nat.repeat nextState n s).f % 2 = 1 ∧ |(Nat.repeat nextState n s).y| ≤ |s.y| + 51 * n
  | 0, B, P, s, h, ho, _, _ => ⟨by simp only [Nat.repeat, Nat.cast_zero, zero_mul, add_zero]; exact h, ho,
    by simp [Nat.repeat]⟩
  | n + 1, B, P, s, h, ho, hy, hb => by
    obtain ⟨ih, io, iy⟩ := PInv.iter hM hMo hMM n h ho (by omega) (by push_cast at hb; nlinarith)
    have hy' : |(Nat.repeat nextState n s).y| + 51 ≤ 2 ^ 62 := by push_cast at hy; omega
    refine ⟨?_, ?_, ?_⟩
    · have := ih.next hM hMo (by push_cast at hb; linarith) hMM io hy'
      obtain e : B + ((n + 1 : Nat) : Int) * M = B + n * M + M := by push_cast; ring
      exact e ▸ this
    · show (-(run halfDelta (Nat.repeat nextState n s) 51).f) % 2 = 1
      have := VG.Proof.Divstep52.run_odd halfDelta _ io 51
      omega
    · rewrite [show Nat.repeat nextState (n + 1) s = nextState (Nat.repeat nextState n s) from rfl]
      have := VG.Proof.Divstep52.run_y_abs_le halfDelta (Nat.repeat nextState n s) 51
      simp only [nextState]; push_cast; omega

theorem state_eta (s : DS) : (⟨s.y, s.f, s.g⟩ : DS) = s := rfl

/-- `n` passes' states are the steps', up to sign. -/
theorem repeat_nextState (s : DS) (ho : s.f % 2 = 1) :
    ∀ n, ∃ σ : Int, (σ = 1 ∨ σ = -1) ∧ Nat.repeat nextState n s =
      ⟨(run halfDelta s (51 * n)).y, σ * (run halfDelta s (51 * n)).f, σ * (run halfDelta s (51 * n)).g⟩
  | 0 => ⟨1, Or.inl rfl, by simp only [Nat.repeat, one_mul, run]⟩
  | n + 1 => by
    obtain ⟨σ, hσ, ih⟩ := repeat_nextState s ho n
    have ha : run halfDelta s (51 * (n + 1)) = run halfDelta (run halfDelta s (51 * n)) 51 := by
      rw [show 51 * (n + 1) = 51 * n + 51 by ring, VG.Proof.Divstep52.run_add]; rfl
    have ro := VG.Proof.Divstep52.run_odd halfDelta s ho (51 * n)
    show ∃ σ, _ ∧ nextState (Nat.repeat nextState n s) = _
    rw [ih, ha]
    rcases hσ with rfl | rfl
    · refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [one_mul, state_eta, nextState, neg_mul, one_mul]
    · refine ⟨1, Or.inl rfl, ?_⟩
      have := (VG.Proof.Divstep52.run_mat_neg halfDelta (run halfDelta s (51 * n)) ro 51).1
      simp only [neg_mul, one_mul, nextState] at this ⊢
      rw [this]; simp

/-- After `n` passes of `51` steps from `(m, x)`, `885` or more steps, `g = 0` and `f = ±gcd`. -/
theorem final_state {M x : Int} (hMo : M % 2 = 1) (hx0 : 0 ≤ x) (hxM : x ≤ M) (hM : M ≤ 2 ^ 384) {n : Nat}
    (hn : 885 ≤ 51 * n) :
    (Nat.repeat nextState n (VG.Proof.Divstep52.start M x)).g = 0 ∧
      (Nat.repeat nextState n (VG.Proof.Divstep52.start M x)).f.natAbs = Int.gcd M x := by
  obtain ⟨σ, hσ, e⟩ := repeat_nextState (VG.Proof.Divstep52.start M x) hMo n
  obtain ⟨hg, hf⟩ := VG.Proof.Divstep52.halfDelta_384 hMo hx0 hxM hM hn
  rw [e]
  rcases hσ with rfl | rfl <;> simp [hg, hf]

/-- The steps commute with `(f, g) ↦ (-f, -g)`. -/
theorem run_neg (r : VG.Proof.Divstep52.Rule) (y f g : Int) (hf : f % 2 = 1) :
    ∀ n, VG.Proof.Divstep52.run r ⟨y, -f, -g⟩ n =
      ⟨(VG.Proof.Divstep52.run r ⟨y, f, g⟩ n).y, -(VG.Proof.Divstep52.run r ⟨y, f, g⟩ n).f,
        -(VG.Proof.Divstep52.run r ⟨y, f, g⟩ n).g⟩
  | 0 => rfl
  | n + 1 => by
    show VG.Proof.Divstep52.step _ _ = ⟨(VG.Proof.Divstep52.step _ _).y, -(VG.Proof.Divstep52.step _ _).f,
      -(VG.Proof.Divstep52.step _ _).g⟩
    rw [run_neg r y f g hf n]
    exact VG.Proof.Divstep52.step_neg _ _ _ _ (VG.Proof.Divstep52.run_odd r ⟨y, f, g⟩ hf n)

/-- `final_state` from `-M` and `-x`. -/
theorem final_state_neg {M x : Int} (hMo : M % 2 = 1) (hx0 : 0 ≤ x) (hxM : x ≤ M) (hM : M ≤ 2 ^ 384) {n : Nat}
    (hn : 885 ≤ 51 * n) :
    (Nat.repeat nextState n (VG.Proof.Divstep52.start (-M) (-x))).g = 0 ∧
      (Nat.repeat nextState n (VG.Proof.Divstep52.start (-M) (-x))).f.natAbs = Int.gcd M x := by
  obtain ⟨σ, hσ, e⟩ := repeat_nextState (VG.Proof.Divstep52.start (-M) (-x)) (by show -M % 2 = 1; omega) n
  obtain ⟨hg, hf⟩ := VG.Proof.Divstep52.halfDelta_384 hMo hx0 hxM hM hn
  rw [e]
  show (⟨_, _, σ * (VG.Proof.Divstep52.run halfDelta ⟨0, -M, -x⟩ (51 * n)).g⟩ : DS).g = 0 ∧
    (σ * (VG.Proof.Divstep52.run halfDelta ⟨0, -M, -x⟩ (51 * n)).f).natAbs = _
  rw [run_neg halfDelta 0 M x hMo]
  rcases hσ with rfl | rfl <;> simp [VG.Proof.Divstep52.start] at hg hf ⊢ <;> simp [hg, hf]

end VG.Proof.Weierstrass.X86_64.Inv52
