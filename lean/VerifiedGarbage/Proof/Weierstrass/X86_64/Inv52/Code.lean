module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Finish
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Proof.Weierstrass.InvToM
import VerifiedGarbage.Proof.Weierstrass.InvArith
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.PassInt
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.StartOk
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Inv52.Pass
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.AddrArith
import Mathlib.Data.Int.ModEq

/-!
# The P-384 IFMA inversion on x86-64: the whole code

The integer facts of the finish (the sign of `f`, the reduction by `2^19`, the result below `m`),
and the code from the start through the passes to the finish.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

/-! ## Integer facts of the finish -/

/-- The sign of `f = ±1` is bit 1 of its low limb. -/
theorem rep_bit {l : Nat → BitVec 64} {f : Int} (h : Rep l f) (hf : f = 1 ∨ f = -1) :
    ((l 0).toNat / 2 % 2 = 1 ↔ f = -1) := by
  obtain ⟨hl, hv⟩ := h
  have e : V l = ((l 0).toNat : Int) + 2 ^ 52 * (((l 1).toNat : Int) + 2 ^ 52 * (((l 2).toNat : Int) +
      2 ^ 52 * (((l 3).toNat : Int) + 2 ^ 52 * (((l 4).toNat : Int) + 2 ^ 52 * (((l 5).toNat : Int) +
      2 ^ 52 * (((l 6).toNat : Int) + 2 ^ 52 * ((l 7).toNat : Int))))))) - (2 ^ 52) ^ 7 * 2 ^ 51 := by
    simp only [V, LIn.val8]
  have h0 := hl 0 (by decide)
  rw [hv] at e
  generalize ((l 1).toNat : Int) + 2 ^ 52 * (((l 2).toNat : Int) + 2 ^ 52 * (((l 3).toNat : Int) +
      2 ^ 52 * (((l 4).toNat : Int) + 2 ^ 52 * (((l 5).toNat : Int) + 2 ^ 52 * (((l 6).toNat : Int) +
      2 ^ 52 * ((l 7).toNat : Int)))))) = K at e
  omega

/-- The reduction by `2^19` divides exactly: `q = m' W mod 2^19` with `m' m ≡ -1 (mod 2^52)`. -/
theorem div19 {W M w0 m0 minv : Nat} (hW : W % 2 ^ 64 = w0) (hM : M % 2 ^ 64 = m0)
    (hmi : minv * m0 % 2 ^ 52 = 2 ^ 52 - 1) : (W + minv * w0 % 2 ^ 19 * M) % 2 ^ 19 = 0 := by
  have eW := Nat.mod_add_div W (2 ^ 64)
  have eM := Nat.mod_add_div M (2 ^ 64)
  have eq := Nat.mod_add_div (minv * w0) (2 ^ 19)
  have ek := Nat.mod_add_div (minv * m0) (2 ^ 52)
  rw [hW] at eW
  rw [hM] at eM
  rw [hmi] at ek
  generalize W / 2 ^ 64 = A at eW
  generalize M / 2 ^ 64 = B at eM
  generalize minv * w0 / 2 ^ 19 = C at eq
  generalize minv * m0 / 2 ^ 52 = K at ek
  generalize minv * w0 % 2 ^ 19 = Q at eq ⊢
  have key : ((W + Q * M : Nat) : Int) = 2 ^ 19 * ((w0 : Int) * 2 ^ 33 * (K + 1) + 2 ^ 45 * A + Q * 2 ^ 45 * B -
      (C : Int) * m0) := by
    have eW' : (W : Int) = w0 + 2 ^ 64 * A := by exact_mod_cast eW.symm
    have eM' : (M : Int) = m0 + 2 ^ 64 * B := by exact_mod_cast eM.symm
    have eq' : (Q : Int) + 2 ^ 19 * C = (minv : Int) * w0 := by exact_mod_cast eq
    have ek' : ((2 ^ 52 - 1 : Nat) : Int) + 2 ^ 52 * K = (minv : Int) * m0 := by exact_mod_cast ek
    rw [show ((2 ^ 52 - 1 : Nat) : Int) = 2 ^ 52 - 1 by norm_num] at ek'
    push_cast
    linear_combination eW' + (Q : Int) * eM' + (m0 : Int) * eq' - (w0 : Int) * ek'
  omega

/-- The finish's value: `W = ±D + 32 m` (modulo `2^448`), its reduction `R = (W + q m) / 2^19` below `2 m`, and
`R mod m` is `±D / 2^19` modulo `m`, `0` when `m ∣ D`. -/
theorem fin_int {M : Nat} {D : Int} (hM0 : 0 < M) (hMo : M % 2 = 1) (hM : M < (2 ^ 64) ^ 6) (hD : |D| < 31 * M)
    (b : Prop) [Decidable b] {W : Nat} (hWl : W < (2 ^ 64) ^ 7)
    (hW : (W : Int) % (2 ^ 64) ^ 7 = ((if b then -D else D) + 32 * M) % (2 ^ 64) ^ 7) {q : Nat} (hq : q < 2 ^ 19)
    (hdiv : (W + q * M) % 2 ^ 19 = 0) :
    (W + q * M) / 2 ^ 19 < 2 * M ∧
      (M : Int) ∣ (((W + q * M) / 2 ^ 19 % M : Nat) : Int) * 2 ^ 19 - (if b then -D else D) ∧
      ((M : Int) ∣ D → (W + q * M) / 2 ^ 19 % M = 0) := by
  generalize hS : (if b then -D else D) = S at hW ⊢
  have hSD : |S| = |D| := by rw [← hS]; split <;> simp
  have hS1 := (abs_lt.mp (hSD ▸ hD : |S| < 31 * (M : Int)))
  have hF : (W : Int) = S + 32 * M := by
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hWl), Int.emod_eq_of_lt (by omega) (by
      have : (M : Int) < (2 ^ 64) ^ 6 := by exact_mod_cast hM
      have : (0 : Int) < (2 ^ 64) ^ 6 := by positivity
      nlinarith)] at hW
    exact hW
  have hR := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
  generalize (W + q * M) / 2 ^ 19 = R at hR ⊢
  have hqM : q * M ≤ (2 ^ 19 - 1) * M := Nat.mul_le_mul_right _ (by omega)
  have hRi : (R : Int) * 2 ^ 19 = S + 32 * M + q * M := by
    rw [← hF]; exact_mod_cast hR
  refine ⟨?_, ?_, fun hd => ?_⟩
  · have : W < 63 * M := by omega
    omega
  · have e := Nat.mod_add_div R M
    have e' : ((R % M : Nat) : Int) = R - M * (R / M : Nat) := by
      have : ((R % M : Nat) : Int) + M * (R / M : Nat) = R := by exact_mod_cast e
      linarith
    rw [e']
    exact ⟨32 + q - (R / M : Nat) * 2 ^ 19, by linear_combination hRi⟩
  · have hdS : (M : Int) ∣ S := by
      rw [← hS]; split
      · exact (Int.dvd_neg).mpr hd
      · exact hd
    have h2 : (M : Int) ∣ 2 ^ 19 * R := by
      rw [mul_comm, hRi]
      exact Int.dvd_add (Int.dvd_add hdS (Dvd.intro_left _ rfl)) (Dvd.intro_left _ rfl)
    have h3 := VG.Proof.Divstep52.odd_dvd_of_dvd_pow_mul (by exact_mod_cast hMo) 19 h2
    exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast h3)

/-! ## The finish's update and stores: the working area only -/

theorem qword_sl (m : Mem) (p : Addr) (o : Nat) {k : Nat} (hk : k < 4) :
    qword256 (sl m p o 256) k = sl m p (o + 8 * k) 64 := by
  rw [qword256, show 64 * k = 8 * (8 * k) by omega, sl, sl, ← Offset.add_add]
  exact readW_extract _ _ (k := 8 * k) (n := 8) (by omega)

/-- The last update and its limbs stored, writing only the working area. -/
theorem fs_ok (U : UIn) {s : State} (hF : FrameOk s) (hB : Base U s) :
    WP isa (.block ((updStart ++ (List.range 8).flatMap (updLimb true)) ++ stg)) s fun t =>
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ Frame [area s] s.mem t.mem ∧
      (∀ j, j < 8 → ∀ k, k < 4 → sl t.mem (s.gpr .rdi) (STG + 32 * j + 8 * k) 64 = U.outW j k) ∧
      ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ X0 ∨ X0 + 96 ≤ o) → (o + n / 8 ≤ STG ∨ STG + 256 ≤ o) →
        sl t.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n := by
  have hF' : FrameOk (s.withRegions (s.rd ++ s.wr) [area s]) :=
    ⟨area s, List.mem_singleton_self _, by simp only [Region.Contains, State.withRegions_gpr, area,
      BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl], by simp only [area, FRAME]; omega⟩
  have hB' : Base U (s.withRegions (s.rd ++ s.wr) [area s]) := hB.of (fun _ => rfl) rfl fun _ _ _ => rfl
  have inner : WP isa (.block ((updStart ++ (List.range 8).flatMap (updLimb true)) ++ stg))
      (s.withRegions (s.rd ++ s.wr) [area s]) fun t =>
      t.gpr = s.gpr ∧ (∀ j, j < 8 → ∀ k, k < 4 → sl t.mem (s.gpr .rdi) (STG + 32 * j + 8 * k) 64 = U.outW j k) ∧
      ∀ o n, n % 8 = 0 → o + n / 8 < 2 ^ 62 → (o + n / 8 ≤ X0 ∨ X0 + 96 ≤ o) →
        (o + n / 8 ≤ STG ∨ STG + 256 ≤ o) → sl t.mem (s.gpr .rdi) o n = sl s.mem (s.gpr .rdi) o n := by
    rw [WP.block_append_iff]
    refine (fupd_ok U hF' hB').mono fun t1 ⟨_, p1, v1⟩ => ?_
    refine (stg_ok (v1.frame hF') 8 (by decide)).mono fun t ⟨g, _, _, _, hv, hs, hm⟩ => ?_
    have gt : t.gpr = s.gpr := by rw [g, v1.1]; rfl
    refine ⟨gt, fun j hj k hk => ?_, fun o n a b c d => ?_⟩
    · have e := hs j hj
      rw [gt] at e
      rw [← qword_sl _ _ _ hk, e, ← (p1 k hk).2.2.1 j hj]
      rfl
    · have e := hm o n a b (by simp only [STG] at d ⊢; omega)
      rw [gt, v1.1] at e
      rw [e]
      have e2 := v1.2.2.2.2 o n a b c
      rw [v1.1] at e2
      exact e2
  refine regionModel.wp_narrow (r := s.rd ++ s.wr) (w := [area s]) inner
    (Covers.append_left (Covers.refl _) (Covers.right hF.covers)) hF.covers rfl (.inl rfl)
    fun t s' _ hr hw hf ⟨hg, hj, hm⟩ => ⟨hg, hr, hw, hf, hj, hm⟩

theorem Wb_frame {s : State} {m m' : Mem} (h : Frame [area s] m m') {base : Addr} {C : Cfg} {Z : Nat}
    (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z) (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (i : Nat) (hi : i < 6) :
    Wb m' base C.mo i = Wb m base C.mo i :=
  wd_frameA h (dj_of hs (by omega) (by omega))

theorem val6_frame {s : State} {m m' : Mem} (h : Frame [area s] m m') {base : Addr} {C : Cfg} {Z : Nat}
    (hs : WS C s base Z) (hmo : C.mo + 48 ≤ Z) (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) :
    val6 (fun i => (Wb m' base C.mo i).toNat) = val6 (fun i => (Wb m base C.mo i).toNat) := by
  simp only [val6, Wb_frame h hs hmo amo 0 (by decide), Wb_frame h hs hmo amo 1 (by decide),
    Wb_frame h hs hmo amo 2 (by decide), Wb_frame h hs hmo amo 3 (by decide), Wb_frame h hs hmo amo 4 (by decide),
    Wb_frame h hs hmo amo 5 (by decide)]

theorem finish_eq' (C : Cfg) : finish C = ((updStart ++ (List.range 8).flatMap (updLimb true)) ++ stg) ++
    (wdc ++ (ngc ++ (a32 C ++ (rdc C ++ (csc C ++ endc C))))) := by
  simp only [finish_eq, List.append_assoc]

/-- The finish: from the last pass's lanes, `±d / 2^19 mod m` to `[out]`. -/
theorem fin_ok (C : Cfg) {P : PIn} {s : State} {base : Addr} {Z : Nat} (hs : WS C s base Z) (hP : PassPre P s)
    (hb : sl s.mem (s.gpr .rdi) BIASC 64 = 0x8000000000000) {f D : Int} (hf : Rep (fun j => P.U.outW j 0) f)
    (hD : Rep (fun j => P.U.outW j 2) D) {M : Nat} (hMv : val6 (fun i => (Wb s.mem base C.mo i).toNat) = M)
    (hDb : |D| < 31 * M) (hM0 : 0 < M) (hMo : M % 2 = 1) (hM : M < (2 ^ 64) ^ 6)
    (hmi : (wd s.mem base C.minv).toNat * (wd s.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z) (hout : C.out + 48 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (aout : C.out + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.out) :
    WP isa (.block (finish C)) s fun t =>
      t.gpr .rbp = s.gpr .rbp ∧ t.gpr .rbx = sl s.mem (s.gpr .rdi) SAV 64 ∧
      t.gpr .r12 = sl s.mem (s.gpr .rdi) (SAV + 8) 64 ∧ t.gpr .r13 = sl s.mem (s.gpr .rdi) (SAV + 16) 64 ∧
      t.gpr .r15 = sl s.mem (s.gpr .rdi) (SAV + 24) 64 ∧ t.gpr .rdi = s.gpr .rdi - BitVec.ofNat 64 C.fb ∧
      t.gpr .rsp = s.gpr .rsp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ x, (∀ r ∈ [area s], ¬ r.Contains x 1) →
        (VG.Proof.Mont.ofs base x < C.out ∨ C.out + 48 ≤ VG.Proof.Mont.ofs base x) → t.mem x = s.mem x) ∧
      VG.Proof.Mont.wordsVal t.mem base C.out 6 < M ∧
      ((f = 1 ∨ f = -1) → (M : Int) ∣ (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * 2 ^ 19 - f * D) ∧
      ((M : Int) ∣ D → VG.Proof.Mont.wordsVal t.mem base C.out 6 = 0) := by
  have hF : FrameOk s := hs.frame
  rw [finish_eq', WP.block_append_iff]
  refine (fs_ok P.U hF hP.2.1).mono fun t1 ⟨g1, rd1, wr1, fr1, sj1, so1⟩ => ?_
  have hs1 := hs.of (by rw [g1]) wr1
  have hF1 := hs1.frame
  have di1 : t1.gpr .rdi = s.gpr .rdi := by rw [g1]
  rw [WP.block_append_iff]
  refine (wdc_ok hF1 (L := fun j => P.U.outW j 2) (fun j hj => by rw [di1]; exact sj1 j hj 2 (by decide))
    (by rw [di1, so1 BIASC 64 (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))]; exact hb)).mono
    fun t2 ⟨w2, g2, r2, m2⟩ => ?_
  have di2 : t2.gpr .rdi = s.gpr .rdi := by rw [g2 .rdi (by decide), di1]
  have hs2 := hs1.of (g2 .rdi (by decide)) (restM_wr r2)
  have hF2 := hs2.frame
  rw [WP.block_append_iff]
  refine (ngc_ok hF2 (F0 := P.U.outW 0 0) (by
    rw [m2, di2, show STG = STG + 32 * 0 + 8 * 0 from rfl]; exact sj1 0 (by decide) 0 (by decide))).mono
    fun t3 ⟨v3, g3, r3, m3⟩ => ?_
  have hs3 := hs2.of (g3 .rdi (by decide)) (restM_wr r3)
  rw [WP.block_append_iff]
  refine (a32_ok C hs3 hmo).mono fun t4 ⟨v4, g4, r4, m4⟩ => ?_
  have hs4 := hs3.of (g4 .rdi (by decide)) (restM_wr r4)
  rw [WP.block_append_iff]
  refine (rdc_ok C hs4 hmo hmi8).mono fun t5 ⟨v5, g5, r5, m5⟩ => ?_
  have hs5 := hs4.of (g5 .rdi (by decide)) (restM_wr r5)
  -- the memory read: `t5.mem = t1.mem`, `m` and `m'` as at `s`
  have e41 : t4.mem = t1.mem := by rw [m4, m3, m2]
  have eM : val6 (fun i => (Wb t4.mem base C.mo i).toNat) = M := by
    rw [e41, val6_frame fr1 hs hmo amo, hMv]
  have eMi : wd t4.mem base C.minv = wd s.mem base C.minv := by
    rw [e41]; exact wd_frameA fr1 (dj_of hs hmi8 ami)
  have eM0 : wd t4.mem base C.mo = wd s.mem base C.mo := by
    rw [e41]; exact wd_frameA fr1 (dj_of hs (by omega) (by omega))
  rw [eM, eMi] at v5
  rw [m3, m2, val6_frame fr1 hs hmo amo, hMv] at v4
  -- the value
  have hW2 : Int.ModEq ((2 ^ 64) ^ 7) (W7 t2) D := by
    have e : W7 t2 = val7 fun i => (WV (fun j => P.U.outW j 2) i).toNat := by
      simp only [W7, val7, w2 0 (by decide), w2 1 (by decide), w2 2 (by decide), w2 3 (by decide),
        w2 4 (by decide), w2 5 (by decide), w2 6 (by decide)]
    show (W7 t2 : Int) % _ = D % _
    rw [e, WV_val _ hD.1, hD.2]
  have hW3 : Int.ModEq ((2 ^ 64) ^ 7) (W7 t3)
      (if (P.U.outW 0 0).toNat / 2 % 2 = 1 then -D else D) := by
    split_ifs with hc
    · simp only [hc, ↓reduceIte] at v3; exact (v3 : Int.ModEq _ _ _).trans hW2.neg
    · simp only [hc, ↓reduceIte] at v3; exact (v3 : Int.ModEq _ _ _).trans hW2
  have hW4 : Int.ModEq ((2 ^ 64) ^ 7) (W7 t4)
      ((if (P.U.outW 0 0).toNat / 2 % 2 = 1 then -D else D) + 32 * M) :=
    (v4 : Int.ModEq _ _ _).trans (hW3.add_right _)
  have hr8 : W7 t4 % 2 ^ 64 = (t4.gpr .r8).toNat := by
    have := (t4.gpr .r8).isLt
    simp only [W7, val7, w, W8, List.getD_cons_zero, List.getD_cons_succ]
    omega
  have hm0 : M % 2 ^ 64 = (wd s.mem base C.mo).toNat := by
    rw [← hMv]
    have := (wd s.mem base C.mo).isLt
    simp only [val6, Wb, Nat.mul_zero, Nat.add_zero]
    omega
  have hdiv := div19 hr8 hm0 hmi
  obtain ⟨hR, hRv, hR0⟩ := fin_int hM0 hMo hM hDb ((P.U.outW 0 0).toNat / 2 % 2 = 1) (W7_lt t4) hW4
    (q := (wd s.mem base C.minv).toNat * (t4.gpr .r8).toNat % 2 ^ 19) (Nat.mod_lt _ (by decide)) hdiv
  rw [← v5] at hR hRv hR0
  rw [WP.block_append_iff]
  refine (csc_ok C hs5 hmo hout (by rw [m5, eM]; exact hR)).mono fun t6 ⟨v6, o6, g6, r6⟩ => ?_
  rw [m5, eM] at v6
  have hs6 := hs5.of (g6 .rdi (by decide)) (restM_wr r6)
  refine (endc_ok C hs6.frame hfb).mono fun t ⟨b2, b3, b4, b5, b7, g7, m7, rd7, wr7⟩ => ?_
  have rr : ∀ {a b : State}, restM a = restM b → a.rd = b.rd := fun h => congrArg (fun x => x.2.2.2.2.2.2.2.1) h
  have di6 : t6.gpr .rdi = s.gpr .rdi := by
    rw [g6 .rdi (by decide), g5 .rdi (by decide), g4 .rdi (by decide), g3 .rdi (by decide), di2]
  have e51 : t5.mem = t1.mem := by rw [m5, e41]
  have hz := hs.nowrap
  have hfZ := hs.fbZ
  have aout' : C.out + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.out := aout
  have slk : ∀ o, (o + 8 ≤ X0 ∨ STG + 256 ≤ o) ∧ o + 8 ≤ FRAME →
      sl t6.mem (t6.gpr .rdi) o 64 = sl s.mem (s.gpr .rdi) o 64 := fun o ho => by
    have ew : ∀ m : Mem, sl m (s.gpr .rdi) o 64 = VG.Proof.Mont.word m base (C.fb + o) := fun m => by
      rw [sl, hs.rdi, Offset.add_add]
    simp only [X0, STG, FRAME] at ho
    rw [di6, ew, o6.word (d := C.fb + o) (by simp only [FRAME] at aout' ⊢; omega)
      (by simp only [FRAME] at hfZ ⊢; omega), e51, ← ew,
      so1 o 64 (by decide) (by omega) (by simp only [X0]; omega) (by simp only [STG]; omega)]
  refine ⟨by rw [g7 .rbp (by decide), g6 .rbp (by decide), g5 .rbp (by decide), g4 .rbp (by decide),
      g3 .rbp (by decide), g2 .rbp (by decide), g1], by rw [b2, slk SAV (by decide)], by rw [b3, slk (SAV + 8) (by decide)],
    by rw [b4, slk (SAV + 16) (by decide)], by rw [b5, slk (SAV + 24) (by decide)], by rw [b7, di6], ?_, ?_, ?_,
    fun x hx ho => ?_, ?_, fun h1 => ?_, fun hd => ?_⟩
  · rw [g7 .rsp (by decide), g6 .rsp (by decide), g5 .rsp (by decide), g4 .rsp (by decide), g3 .rsp (by decide),
      g2 .rsp (by decide), g1]
  · rw [rd7, rr r6, rr r5, rr r4, rr r3, rr r2, rd1]
  · rw [wr7, restM_wr r6, restM_wr r5, restM_wr r4, restM_wr r3, restM_wr r2, wr1]
  · rw [m7, o6 x ho, e51]
    exact fr1 x hx
  · rw [m7, v6]; exact Nat.mod_lt _ hM0
  · rw [m7, v6]
    have hb' := rep_bit hf h1
    rcases h1 with rfl | rfl
    · have : ¬ (P.U.outW 0 0).toNat / 2 % 2 = 1 := fun h => by have := hb'.mp h; omega
      simp only [this, ↓reduceIte] at hRv
      simpa using hRv
    · have : (P.U.outW 0 0).toNat / 2 % 2 = 1 := hb'.mpr rfl
      simp only [this, ↓reduceIte] at hRv
      simpa using hRv
  · rw [m7, v6]; exact hR0 hd

/-! ## The whole code -/

/-- A byte apart from `[fb, fb + FRAME)` of the working space is apart from the working area. -/
theorem not_area {x base : Addr} {fb : Nat} (h : (x - base).toNat < fb ∨ fb + FRAME ≤ (x - base).toNat)
    (hfb : fb + FRAME ≤ 2 ^ 64) : ¬ (⟨base + BitVec.ofNat 64 fb, FRAME⟩ : Region).Contains x 1 := by
  simp only [Region.Contains, FRAME] at h hfb ⊢
  have := base.isLt
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

/-- The code from `rdi` at the working space: `[out] = st / (x 2^19) mod m`, `0` for `x = 0`. -/
theorem val6_congr {m m' : Mem} {base : Addr} {o : Nat} (h : ∀ i, i < 6 → Wb m' base o i = Wb m base o i) :
    val6 (fun i => (Wb m' base o i).toNat) = val6 (fun i => (Wb m base o i).toNat) := by
  simp only [val6, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide)]

theorem code_ws (C : Cfg) {base : Addr} {Z : Nat} {s0 : State} (hdi : s0.gpr .rdi = base)
    (hw : (⟨base, Z⟩ : Region) ∈ s0.wr) (hn : base.toNat + Z ≤ 2 ^ 64) (hZ : C.fb + FRAME ≤ Z)
    (hfb : C.fb < 2 ^ 31) (hmo : C.mo + 48 ≤ Z) (hx : C.x + 48 ≤ Z) (hst : C.st + 48 ≤ Z) (hmi8 : C.minv + 8 ≤ Z)
    (hout : C.out + 48 ≤ Z)
    (amo : C.mo + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.mo) (ax : C.x + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.x)
    (ast : C.st + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.st) (ami : C.minv + 8 ≤ C.fb ∨ C.fb + FRAME ≤ C.minv)
    (aout : C.out + 48 ≤ C.fb ∨ C.fb + FRAME ≤ C.out) (hp1 : 18 ≤ C.passes) (hp2 : C.passes ≤ 28)
    {M x st : Nat} (hM : val6 (fun i => (Wb s0.mem base C.mo i).toNat) = M)
    (hxv : val6 (fun i => (Wb s0.mem base C.x i).toNat) = x)
    (hstv : val6 (fun i => (Wb s0.mem base C.st i).toNat) = st) (hxM : x < M) (hstM : st < M) (hMo : M % 2 = 1)
    (hMb : M < (2 ^ 64) ^ 6)
    (hmi : (wd s0.mem base C.minv).toNat * (wd s0.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1) :
    WP isa (code C) s0 fun t =>
      t.gpr .rbp = s0.gpr .rbp ∧ t.gpr .rbx = s0.gpr .rbx ∧ t.gpr .r12 = s0.gpr .r12 ∧
      t.gpr .r13 = s0.gpr .r13 ∧ t.gpr .r15 = s0.gpr .r15 ∧ t.gpr .rdi = s0.gpr .rdi ∧
      t.gpr .rsp = s0.gpr .rsp ∧ t.rd = s0.rd ∧ t.wr = s0.wr ∧
      Unch base [(C.fb, FRAME), (C.out, 48)] s0.mem t.mem ∧
      VG.Proof.Mont.wordsVal t.mem base C.out 6 < M ∧
      (x = 0 → VG.Proof.Mont.wordsVal t.mem base C.out 6 = 0) ∧
      (Nat.gcd M x = 1 → (M : Int) ∣ (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * 2 ^ 19 * x - st) := by
  refine WP.seq ((startW_ok C hdi hw hn hZ hfb hmo hx hst hmi8 amo ax ast ami).mono fun t1 hp => ?_)
  obtain ⟨hs1, sp1, rd1, wr1, hP1, cnt1, bp1, sSAV, sS8, sS16, sS24, sBI, ws1, fs1⟩ := hp
  have hcnt : sl t1.mem (t1.gpr .rdi) CNT 64 = BitVec.ofNat 64 C.passes := by
    rw [cnt1]; exact sx_fb (by omega)
  refine WP.seq ((loop_frame _ (by omega) (by omega) hP1 hcnt).mono fun t2 ⟨hP2, k2, l2, rd2, wr2, fr2⟩ => ?_)
  have di21 : t2.gpr .rdi = t1.gpr .rdi := k2 .rdi pregs_rdi
  have hs2 : WS C t2 base Z := hs1.of di21 wr2
  have tw : ∀ d, d + 8 ≤ Z → (d + 8 ≤ C.fb ∨ C.fb + FRAME ≤ d) → wd t2.mem base d = wd s0.mem base d :=
    fun d hd h => by rw [wd_frameA fr2 (dj_of hs1 hd h)]; exact ws1 d hd h
  have twb : ∀ o, o + 48 ≤ Z → (o + 48 ≤ C.fb ∨ C.fb + FRAME ≤ o) → ∀ i, i < 6 →
      Wb t2.mem base o i = Wb s0.mem base o i := fun o ho h i hi => tw _ (by omega) (by omega)
  -- the integers
  have hM0 : 0 < M := by omega
  have I0 := P0_inv C s0.mem base (M := M) (x := x) (st := st) (B := M) (by exact_mod_cast hM)
    (by exact_mod_cast hxv) (by exact_mod_cast hstv) (by exact_mod_cast hxM.le) (by exact_mod_cast hstM.le) hmi
  have hM384 : (M : Int) < (2 ^ 64) ^ 6 := by exact_mod_cast hMb
  have c1 : ((2 : Int) ^ 64) ^ 6 * 64 ≤ (2 ^ 52) ^ 7 * 2 ^ 51 := by norm_num
  have hMM : (M : Int) + M < (2 ^ 52) ^ 7 * 2 ^ 51 := by linarith
  have hp : (C.passes : Int) * M ≤ 28 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hp2) (by positivity)
  obtain ⟨In, -, -⟩ := PInv.iter (M := M) (x := x) (c := st) (by positivity) (by exact_mod_cast hMo) hMM C.passes I0
    (by show (-(M : Int)) % 2 = 1; omega) (by simp only [VG.Proof.Divstep52.start, abs_zero]; omega)
    (by linarith)
  obtain ⟨D, E, hf, -, hD, -, -, -, hDb, -, td, -, hz⟩ := In.lanes (by positivity) (by exact_mod_cast hMo)
    (by linarith) hMM
  obtain ⟨-, hfa⟩ := final_state_neg (M := M) (x := x) (by exact_mod_cast hMo) (by positivity)
    (by exact_mod_cast hxM.le) (by rw [show (2 : Int) ^ 384 = (2 ^ 64) ^ 6 by rw [← pow_mul]]; exact hM384.le)
    (n := C.passes) (by omega)
  -- the finish
  have hb2 : sl t2.mem (t2.gpr .rdi) BIASC 64 = 0x8000000000000 := by
    rw [di21, l2 BIASC 64 (by decide) (by decide) (Or.inr (Or.inl ⟨Nat.le_refl _, by decide⟩))]; exact sBI
  have hMv : val6 (fun i => (Wb t2.mem base C.mo i).toNat) = M := by rw [val6_congr (twb _ hmo amo), hM]
  have hmi2 : (wd t2.mem base C.minv).toNat * (wd t2.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1 := by
    rw [tw _ hmi8 ami, tw _ (by omega) (by omega)]; exact hmi
  refine (fin_ok C hs2 hP2 hb2 hf hD hMv (by linarith) hM0 hMo hMb hmi2 hfb hmo hmi8 hout amo ami aout).mono
    fun t ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, v1, v2, v3⟩ => ?_
  have slt : ∀ o, (o + 8 ≤ CNT ∨ MV ≤ o) → o + 8 < 2 ^ 62 →
      sl t2.mem (t2.gpr .rdi) o 64 = sl t1.mem (t1.gpr .rdi) o 64 := fun o h h' => by
    rw [di21, l2 o 64 (by decide) (by omega) (by rcases h with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)])]
  refine ⟨by rw [b1, k2 .rbp (by decide), bp1], by rw [b2, slt SAV (by decide) (by decide), sSAV],
    by rw [b3, slt (SAV + 8) (by decide) (by decide), sS8], by rw [b4, slt (SAV + 16) (by decide) (by decide), sS16],
    by rw [b5, slt (SAV + 24) (by decide) (by decide), sS24], ?_, by rw [b7, k2 .rsp (by decide), sp1],
    by rw [b8, rd2, rd1], by rw [b9, wr2, wr1], fun y hy => ?_, v1, fun h0 => v3 ?_, fun hg => ?_⟩
  · rw [b6, di21, hs1.rdi, BitVec.add_sub_cancel, hdi]
  · have hA : ∀ r ∈ [area t1], ¬ r.Contains y 1 := by
      intro r hr
      rw [List.mem_singleton.mp hr]
      unfold area
      rw [hs1.rdi]
      exact not_area (hy _ (List.mem_cons_self ..)) (by simp only [FRAME]; omega)
    have hA2 : ∀ r ∈ [area t2], ¬ r.Contains y 1 := by unfold area; rw [di21]; exact hA
    rw [b10 y hA2 (hy _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fr2 y hA]
    exact fs1 y hA
  · obtain ⟨-, hd⟩ := hz (by exact_mod_cast h0)
    exact hd
  · have hf1 : (Nat.repeat nextState C.passes (VG.Proof.Divstep52.start (-M) (-x))).f = 1 ∨
        (Nat.repeat nextState C.passes (VG.Proof.Divstep52.start (-M) (-x))).f = -1 := by
      have : (Nat.repeat nextState C.passes (VG.Proof.Divstep52.start (-M) (-x))).f.natAbs = 1 := by
        rw [hfa, Int.gcd_natCast_natCast, hg]
      omega
    have h1 := v2 hf1
    generalize (Nat.repeat nextState C.passes (VG.Proof.Divstep52.start (-M) (-x))).f = f at hf1 h1 td
    have hff : f * f = 1 := by rcases hf1 with rfl | rfl <;> rfl
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := td
    refine ⟨x * a + f * b, ?_⟩
    linear_combination (x : Int) * ha + f * hb + (st : Int) * hff

/-! ## The contract -/

theorem val6_wordsVal (m : Mem) (base : Addr) (o : Nat) :
    val6 (fun i => (Wb m base o i).toNat) = VG.Proof.Mont.wordsVal m base o 6 := by
  simp only [val6, Wb, wd, VG.Proof.Mont.wordsVal, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc,
    Nat.reduceMul, Nat.reduceAdd]

/-- An odd prime divides `2^k z` only through `z`. -/
theorem cancel_pow2' {m : Nat} (hpr : IsPrime m) (hm2 : 2 < m) {k : Nat} {z : Int} (h : (m : Int) ∣ 2 ^ k * z) :
    (m : Int) ∣ z := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_pow, show (2 : Int).natAbs = 2 from rfl] at h
  rcases hpr.dvd_or_dvd h with h2 | hz
  · have := Nat.le_of_dvd (by decide) (hpr.dvd_of_dvd_pow h2)
    omega
  · exact Int.ofNat_dvd_left.mpr hz

/-- `acc x ≡ R²` (or `acc = 0` for `x = 0`) is `acc = x ^ (m - 2)` in Montgomery form. -/
theorem toM_of_dvd {m X acc R : Nat} [NeZero m] (hT : InvToM m) (hm2 : 2 < m) (hR : UnitMod m R)
    (hX : X < m) (h0 : X = 0 → acc = 0) (hcop : X ≠ 0 → Nat.Coprime X m)
    (hd : X ≠ 0 → (m : Int) ∣ (R : Int) ^ 2 - acc * X) :
    toM m R acc = toM m R X ^ (m - 2) := by
  by_cases hX0 : X = 0
  · subst hX0
    have hacc0 := h0 rfl
    exact hT (a := 0) (Cs := 0) (K := 0) (f := 0) hm2 hR (by omega) (fun _ => rfl)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (by rw [hacc0]; simp)
  · obtain ⟨k, hk⟩ := hd hX0
    obtain ⟨a0, -, ha0⟩ := Nat.exists_mul_mod_eq_one_of_coprime (k := m) (n := X) (hcop hX0) (by omega)
    obtain ⟨q, hq⟩ : ∃ q : Int, (X : Int) * a0 = 1 + m * q := ⟨(X * a0 / m : Nat), by
      have := Nat.mod_add_div (X * a0) m; rw [ha0] at this
      have h' : ((X * a0 : Nat) : Int) = ((1 + m * (X * a0 / m) : Nat) : Int) := by rw [this]
      push_cast at h'; exact h'⟩
    refine hT (a := a0) (Cs := R ^ 3) (K := 1) (f := 1) hm2 hR hX (fun h => absurd h hX0) (fun _ => ?_)
      (fun _ => ?_) ?_
    · have h' : (((X * a0 % m : Nat) : Int)) = 1 := by rw [ha0]; rfl
      push_cast at h' ⊢
      rw [Int.one_mul, Int.mul_one, h', Int.emod_eq_of_lt (by omega) (by omega)]
    · push_cast; rw [Int.one_mul, Int.one_mul]
    · have h' : ((acc * R : Nat) : Int) % m = ((a0 * R ^ 3 : Nat) : Int) % m := by
        refine Int.modEq_iff_dvd.mpr ⟨R * (acc * q + a0 * k), ?_⟩
        push_cast
        linear_combination ((R : Int) * a0) * hk + ((R : Int) * acc) * hq
      exact_mod_cast h'

/-- The IFMA inversion is sound for every prime modulus. -/
theorem invSoundsI : InvSoundsI := by
  intro m _ hpr C base size hL h364 hR s hs hmo hx hst hmi
  have hm2 : 2 < m := by omega
  have hodd : m % 2 = 1 := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩) (by omega)
    · omega
  have hMb : m < (2 ^ 64) ^ 6 := by
    have key : ∀ k, VG.Proof.Mont.wordsVal s.mem base C.mo k < (2 ^ 64) ^ k := fun k =>
      (VG.Proof.Mont.wordsVal_lt _ _ _ k).trans_eq (Nat.pow_mul 2 64 k)
    exact hmo ▸ key 6
  have hsm : seed m < m := by unfold seed; exact Nat.mod_lt _ (by omega)
  have hmi52 : (wd s.mem base C.minv).toNat * (wd s.mem base C.mo).toNat % 2 ^ 52 = 2 ^ 52 - 1 := by
    show (VG.Proof.Mont.word s.mem base C.minv).toNat * (VG.Proof.Mont.word s.mem base C.mo).toNat % 2 ^ 52 = _
    rw [← Nat.mod_mod_of_dvd _ (by decide : 2 ^ 52 ∣ 2 ^ 64), hmi]
    norm_num
  refine (code_ws C hs.rdi hs.wr hs.nowrap hL.fb hL.fb31 hL.mo hL.x hL.st hL.minv hL.out hL.amo hL.ax hL.ast hL.ami
    hL.aout hL.p1 hL.p2 (M := m) (x := VG.Proof.Mont.wordsVal s.mem base C.x 6) (st := seed m)
    (by rw [val6_wordsVal]; exact hmo) (val6_wordsVal _ _ _) (by rw [val6_wordsVal]; exact hst) hx hsm hodd hMb
    hmi52).mono fun t ⟨b1, _, _, _, _, b6, b7, b8, b9, U, lt, z, g⟩ => ⟨⟨fun r hr => ?_, b8, b9⟩, U, lt, ?_⟩
  · cases r <;> first | exact b1 | exact b6 | exact b7 | exact absurd (by decide) hr
  · refine toM_of_dvd (invToM_of_prime hpr) hm2 hR hx z
      (fun h0 => (hpr.coprime_of_lt h0 hx).symm) fun h0 => ?_
    have hg := g (hpr.coprime_of_lt h0 hx)
    have hs' : (m : Int) ∣ 2 ^ 19 * (R384 : Int) ^ 2 - seed m := by
      refine ⟨(2 ^ 19 * R384 ^ 2 / m : Nat), ?_⟩
      have := Nat.mod_add_div (2 ^ 19 * R384 ^ 2) m
      unfold seed
      generalize R384 = R at this ⊢
      generalize 2 ^ 19 * R ^ 2 % m = r at this ⊢
      generalize 2 ^ 19 * R ^ 2 / m = q at this ⊢
      have h' : ((2 ^ 19 * R ^ 2 : Nat) : Int) = ((r + m * q : Nat) : Int) := by rw [this]
      push_cast at h' ⊢
      linear_combination h'
    have h2 : (m : Int) ∣ 2 ^ 19 * (((R384 : Nat) : Int) ^ 2 -
        (VG.Proof.Mont.wordsVal t.mem base C.out 6 : Int) * (VG.Proof.Mont.wordsVal s.mem base C.x 6 : Int)) := by
      obtain ⟨a, ha⟩ := hg
      obtain ⟨b, hb⟩ := hs'
      exact ⟨b - a, by push_cast; linear_combination hb - ha⟩
    have h3 := cancel_pow2' hpr hm2 h2
    rw [R384] at h3
    exact_mod_cast h3

end VG.Proof.Weierstrass.X86_64.Inv52
