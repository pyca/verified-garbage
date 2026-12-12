module

public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Main
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.Weierstrass.HambCheckS
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
public import VerifiedGarbage.Proof.Weierstrass.JacAdd
public import VerifiedGarbage.Impl.Weierstrass.JacMul
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Hamburg's comb on RISC-V with one accumulator over the rounds: what does not depend on the words

`Impl/Ecdsa/RISCV64/Comb.lean`'s `combFnA` (and P-521's `mulGP521`) adds
the combs of a round in ascending order (`posA_ok`: the comb `hCmbA nc q`
of step `q`), the combs below the top into a Jacobian accumulator `J` over
both rounds, the top combs into another, `T`. Here:

* what they stand for, as multiples of `P`, with `j` steps left (`aJ`,
  `aT`), and how each step changes them; at the end their sum is both
  rounds' (`aJ_zero`, `aT_zero`, `hHi_split`);
* what makes the incomplete additions exact (`HSafe`, and
  `Proof/Weierstrass/HambSafe.lean`), and that neither is `O` at the end
  (`aJ_zero_ne`, `aT_zero_ne`);
* the formulas in place: `maddJ S p q p` (`maddIP_run`),
  `dblJMul S p p` (`dblIP_run`) and `fromJ S p z p` (`fromJIP_run`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.RISCV64.CombH

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Proof.Mont
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Proof.Weierstrass (hDig hPre hAccJ hAccT hHi)

/-! ## The comb of a step -/

/-- The comb of step `q` with a round's combs in ascending order. -/
def hCmbA (nc q : Nat) : Nat := nc - 1 - hCmb nc q

theorem hCmbA_lt {nc q : Nat} (hq : q < 2 * nc) : hCmbA nc q < nc := by
  have := hCmb_lt hq; unfold hCmbA; omega_using [this]

/-- `t5 = c` and `t0 = 14 c + i` for step `q < 2 nc`, `c = hCmbA nc q`. -/
theorem posA_ok {s : State} {nc q : Nat} (hnc : nc < 2048) (hq : q < 2 * nc) (h1 : s.gpr .s1 = BitVec.ofNat 64 q) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.posA nc)) s fun s' =>
      s'.gpr .t5 = BitVec.ofNat 64 (hCmbA nc q) ∧ s'.gpr .t0 = BitVec.ofNat 64 (14 * hCmbA nc q + hRnd nc q) ∧
      Rest [.t0, .t1, .t2, .t5] s s' ∧ s'.mem = s.mem := by
  simp only [Impl.Ecdsa.RISCV64.CombH.Cfg.posA, liAt, hnc, show nc - 1 < 2048 by omega_using [hnc], ↓reduceIte,
    List.cons_append, List.nil_append]
  have hr := hRnd_le nc q
  have hcq : nc * hRnd nc q ≤ q := by
    unfold hRnd; split <;> rename_i h <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega_using [hq, h]
  have hc := hCmb_lt hq
  have ha := hCmbA_lt hq
  have hrn : nc * hRnd nc q ≤ nc := by
    have := Nat.mul_le_mul_left nc hr; rwa [Nat.mul_one] at this
  refine wp_li hnc fun s₁ u₁ => wp_sltu fun s₂ u₂ => Comb.wp_xori (by decide) fun s₃ u₃ => ?_
  refine wp_mul fun s₄ u₄ => wp_sub fun s₅ u₅ => wp_li (by omega_using [hnc]) fun s₆ u₆ => wp_sub fun s₇ u₇ => ?_
  refine wp_sll (by decide) fun s₈ u₈ => wp_sll (by decide) fun s₉ u₉ => ?_
  refine wp_sub fun s₁₀ u₁₀ => wp_add fun s₁₁ u₁₁ => WP.block_nil ?_
  obtain a1 : s₁.gpr .t0 = BitVec.ofNat 64 nc := u₁.gpr
  obtain q1 : s₁.gpr .s1 = BitVec.ofNat 64 q := by rw [u₁.other _ (by decide), h1]
  obtain a3 : s₃.gpr .t1 = BitVec.ofNat 64 (hRnd nc q) := by
    rw [u₃.gpr, u₂.gpr, q1, a1]
    have e : (BitVec.ofNat 64 q < BitVec.ofNat 64 nc) = (q < nc) := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hq, hnc]),
        Nat.mod_eq_of_lt (by omega_using [hnc])]
    unfold hRnd
    by_cases h : q < nc
    · simp only [e, h, ↓reduceIte]; decide
    · simp only [e, h, ↓reduceIte]; decide
  obtain a0 : s₃.gpr .t0 = BitVec.ofNat 64 nc := by rw [u₃.other _ (by decide), u₂.other _ (by decide), a1]
  obtain q3 : s₃.gpr .s1 = BitVec.ofNat 64 q := by rw [u₃.other _ (by decide), u₂.other _ (by decide), q1]
  obtain a4 : s₄.gpr .t2 = BitVec.ofNat 64 (nc * hRnd nc q) := by
    rw [u₄.gpr, a3, a0, bv_mul (by omega_using [hr]) (by omega_using [hnc]) (by rw [Nat.mul_comm]; omega_using [hrn, hnc]),
      Nat.mul_comm]
  obtain a5 : s₅.gpr .t5 = BitVec.ofNat 64 (hCmb nc q) := by
    rw [u₅.gpr, a4, u₄.other _ (by decide), q3, bv_sub (by omega_using [hq, hnc]) hcq]; rfl
  obtain r5 : s₅.gpr .t1 = BitVec.ofNat 64 (hRnd nc q) := by rw [u₅.other _ (by decide), u₄.other _ (by decide), a3]
  obtain a7 : s₇.gpr .t5 = BitVec.ofNat 64 (hCmbA nc q) := by
    rw [u₇.gpr, u₆.gpr, u₆.other _ (by decide), a5, bv_sub (by omega_using [hnc]) (by omega_using [hc])]; rfl
  obtain r7 : s₇.gpr .t1 = BitVec.ofNat 64 (hRnd nc q) := by rw [u₇.other _ (by decide), u₆.other _ (by decide), r5]
  obtain a8 : s₈.gpr .t0 = BitVec.ofNat 64 (16 * hCmbA nc q) := by
    rw [u₈.gpr, a7, bv_shl (by omega_using [ha, hnc]), Nat.mul_comm]
  obtain c8 : s₈.gpr .t5 = BitVec.ofNat 64 (hCmbA nc q) := by rw [u₈.other _ (by decide), a7]
  obtain a9 : s₉.gpr .t2 = BitVec.ofNat 64 (2 * hCmbA nc q) := by
    rw [u₉.gpr, c8, bv_shl (by omega_using [ha, hnc]), Nat.mul_comm]
  obtain a10 : s₁₀.gpr .t0 = BitVec.ofNat 64 (14 * hCmbA nc q) := by
    rw [u₁₀.gpr, a9, u₉.other _ (by decide), a8, bv_sub (by omega_using [ha, hnc]) (by omega_using [])]
    congr 1; omega_using []
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), c8]
  · rw [u₁₁.gpr, a10, u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide), r7,
      BitVec.ofNat_add_ofNat]
  · exact (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans
      ((u₇.rest (by decide)).trans ((u₈.rest (by decide)).trans ((u₉.rest (by decide)).trans
      ((u₁₀.rest (by decide)).trans (u₁₁.rest (by decide)))))))))))
  · rw [u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]

/-- `liAt` of a number below 2048: one `li`. -/
theorem liAt_lt {r : Reg} {v : Nat} (h : v < 2048) : liAt r v = [.li r (v : Int)] := by
  simp only [liAt, h, ↓reduceIte]

/-! ## The accumulators -/

section

open VG.Proof.Weierstrass (hAccJ_step hAccT_step hAccJ_top hAccT_top hPre_succ hHi_split)

/-- What `J` stands for with `j` steps left: round 1's combs below the top
up to step `j`, then from `j < nc` twice those and round 0's. -/
def aJ (B nc j : Nat) : Int :=
  if nc ≤ j then hPre B 7 2 1 (min (2 * nc - j) (nc - 1))
  else 2 * hAccJ B 7 2 nc 1 + hPre B 7 2 0 (min (nc - j) (nc - 1))

/-- What `T` stands for with `j ≤ nc` steps left: round 1's top comb,
twice it from `j < nc`, then with round 0's at the end. -/
def aT (B nc j : Nat) : Int :=
  if j = nc then hAccT B 7 2 nc 1 else if j = 0 then hAccT B 7 2 nc 0 else 2 * hAccT B 7 2 nc 1

theorem hRnd_hi {nc q : Nat} (h : nc ≤ q) : hRnd nc q = 1 := by
  unfold hRnd; rw [ite_f (by omega_using [h])]

theorem hRnd_lo {nc q : Nat} (h : q < nc) : hRnd nc q = 0 := by
  unfold hRnd; rw [ite_t h]

theorem hCmbA_hi {nc q : Nat} (h : nc ≤ q) : hCmbA nc q = nc - 1 - (q - nc) := by
  unfold hCmbA hCmb; rw [hRnd_hi h, Nat.mul_one]

theorem hCmbA_lo {nc q : Nat} (h : q < nc) : hCmbA nc q = nc - 1 - q := by
  unfold hCmbA hCmb; rw [hRnd_lo h, Nat.mul_zero, Nat.sub_zero]

theorem hPre_zero (B t s i : Nat) : hPre B t s i 0 = 0 := rfl

/-- Before the addition of step `q`'s digit to `J`. -/
theorem aJ_pre {B nc q : Nat} (hq : q < 2 * nc) (hne : q + 1 ≠ nc) :
    aJ B nc (q + 1) = 2 * hAccJ B 7 2 nc (hRnd nc q + 1) + hPre B 7 2 (hRnd nc q) (hCmbA nc q) := by
  unfold aJ
  by_cases h : nc ≤ q
  · rw [ite_t (show nc ≤ q + 1 by omega_using [h]), hRnd_hi h, hCmbA_hi h, hAccJ_top,
      show min (2 * nc - (q + 1)) (nc - 1) = nc - 1 - (q - nc) by omega_using [h, hq]]
    omega_using []
  · rw [ite_f (show ¬ nc ≤ q + 1 by omega_using [h, hne]), hRnd_lo (by omega_using [h]),
      hCmbA_lo (by omega_using [h]), show min (nc - (q + 1)) (nc - 1) = nc - 1 - q by omega_using [h]]

/-- After the addition of step `q`'s digit to `J`. -/
theorem aJ_post {B nc q : Nat} (hq : q < 2 * nc) (h0 : q ≠ 0) (hn : q ≠ nc) :
    aJ B nc q = 2 * hAccJ B 7 2 nc (hRnd nc q + 1) + hPre B 7 2 (hRnd nc q) (hCmbA nc q + 1) := by
  unfold aJ
  by_cases h : nc ≤ q
  · rw [ite_t h, hRnd_hi h, hCmbA_hi h, hAccJ_top,
      show min (2 * nc - q) (nc - 1) = nc - 1 - (q - nc) + 1 by omega_using [h, hq, hn]]
    omega_using []
  · rw [ite_f h, hRnd_lo (by omega_using [h]), hCmbA_lo (by omega_using [h]),
      show min (nc - q) (nc - 1) = nc - 1 - q + 1 by omega_using [h, h0]]


/-- Below the top, the comb of a step but round 1's first is not the lowest,
or the round is not the first. -/
theorem hCmbA_succ_lt {nc q : Nat} (hq : q < 2 * nc) (h0 : q ≠ 0) (hn : q ≠ nc) : hCmbA nc q + 1 < nc := by
  by_cases h : nc ≤ q
  · rw [hCmbA_hi h]; omega_using [h, hn, hq]
  · rw [hCmbA_lo (by omega_using [h])]; omega_using [h, h0]

theorem hCmbA_pos {nc q : Nat} (hq : q < 2 * nc) (h1 : q ≠ 2 * nc - 1) :
    1 ≤ hCmbA nc q ∨ hRnd nc q + 1 < 2 := by
  by_cases h : nc ≤ q
  · rw [hCmbA_hi h]; left; omega_using [h, h1, hq]
  · rw [hRnd_lo (by omega_using [h])]; right; decide



/-- The doubling before round 0's first comb. -/
theorem aJ_dbl {B nc : Nat} (h2 : 2 ≤ nc) :
    2 * aJ B nc nc = 2 * hAccJ B 7 2 nc (hRnd nc (nc - 1) + 1) + hPre B 7 2 (hRnd nc (nc - 1)) (hCmbA nc (nc - 1)) := by
  unfold aJ
  rw [ite_t (Nat.le_refl _), hRnd_lo (by omega_using [h2]), hCmbA_lo (by omega_using [h2]), Nat.sub_self,
    hPre_zero, Nat.zero_add, hAccJ_step (by decide), hAccJ_top, show min (2 * nc - nc) (nc - 1) = nc - 1 by omega_using [h2]]
  omega_using []

/-- Round 1's top comb leaves `J`. -/
theorem aJ_top1 {B nc : Nat} (h2 : 2 ≤ nc) : aJ B nc (nc + 1) = aJ B nc nc := by
  unfold aJ
  rw [ite_t (show nc ≤ nc + 1 by omega_using []), ite_t (Nat.le_refl _),
    show min (2 * nc - (nc + 1)) (nc - 1) = min (2 * nc - nc) (nc - 1) by omega_using [h2]]

/-- Round 0's top comb leaves `J`. -/
theorem aJ_top0 {B nc : Nat} (h2 : 2 ≤ nc) : aJ B nc (0 + 1) = aJ B nc 0 := by
  unfold aJ
  rw [ite_f (show ¬ nc ≤ 0 + 1 by omega_using [h2]), ite_f (show ¬ nc ≤ 0 by omega_using [h2]),
    show min (nc - (0 + 1)) (nc - 1) = min (nc - 0) (nc - 1) by omega_using [h2]]

/-- The first step's digit. -/
theorem aJ_first {B nc : Nat} (h2 : 2 ≤ nc) :
    aJ B nc (2 * nc - 1) = hDig B 7 2 (hCmbA nc (2 * nc - 1)) (hRnd nc (2 * nc - 1)) := by
  unfold aJ
  rw [ite_t (show nc ≤ 2 * nc - 1 by omega_using [h2]), hRnd_hi (show nc ≤ 2 * nc - 1 by omega_using [h2]),
    hCmbA_hi (show nc ≤ 2 * nc - 1 by omega_using [h2]),
    show min (2 * nc - (2 * nc - 1)) (nc - 1) = 0 + 1 by omega_using [h2],
    show nc - 1 - (2 * nc - 1 - nc) = 0 by omega_using [h2], hPre_succ, hPre_zero]
  omega_using []

/-- At the end, round 0's combs below the top and twice round 1's. -/
theorem aJ_zero {B nc : Nat} (h2 : 2 ≤ nc) : aJ B nc 0 = hAccJ B 7 2 nc 0 := by
  unfold aJ
  rw [ite_f (show ¬ nc ≤ 0 by omega_using [h2]), hAccJ_step (r := 0) (by decide),
    show min (nc - 0) (nc - 1) = nc - 1 by omega_using [h2], Nat.zero_add]
  omega_using []

/-- Round 1's top comb's digit. -/
theorem aT_first {B nc : Nat} : aT B nc nc = hDig B 7 2 (hCmbA nc nc) (hRnd nc nc) := by
  unfold aT
  rw [ite_t rfl, hRnd_hi (Nat.le_refl _), hCmbA_hi (Nat.le_refl _), Nat.sub_self, Nat.sub_zero,
    hAccT_step (by decide), hAccT_top]
  omega_using []

/-- `T`, doubled before round 0. -/
theorem aT_dbl {B nc : Nat} (h2 : 2 ≤ nc) : 2 * aT B nc nc = aT B nc (nc - 1) := by
  unfold aT
  rw [ite_t rfl, ite_f (show ¬ nc - 1 = nc by omega_using [h2]), ite_f (show ¬ nc - 1 = 0 by omega_using [h2])]

/-- The steps of round 0 below the top leave `T`. -/
theorem aT_mid {B nc j : Nat} (hj : 2 ≤ j) (hjn : j < nc) : aT B nc j = aT B nc (j - 1) := by
  unfold aT
  rw [ite_f (show ¬ j = nc by omega_using [hjn]), ite_f (show ¬ j = 0 by omega_using [hj]),
    ite_f (show ¬ j - 1 = nc by omega_using [hjn]), ite_f (show ¬ j - 1 = 0 by omega_using [hj])]

/-- Before round 0's top comb. -/
theorem aT_pre0 {B nc : Nat} (h2 : 2 ≤ nc) : aT B nc (0 + 1) = 2 * hAccT B 7 2 nc (hRnd nc 0 + 1) := by
  unfold aT
  rw [ite_f (show ¬ 0 + 1 = nc by omega_using [h2]), ite_f (show ¬ 0 + 1 = 0 by omega_using []),
    hRnd_lo (show 0 < nc by omega_using [h2])]

/-- After round 0's top comb. -/
theorem aT_zero {B nc : Nat} (h2 : 2 ≤ nc) :
    aT B nc 0 = 2 * hAccT B 7 2 nc (hRnd nc 0 + 1) + hDig B 7 2 (hCmbA nc 0) (hRnd nc 0) := by
  unfold aT
  rw [ite_f (show ¬ 0 = nc by omega_using [h2]), ite_t rfl, hRnd_lo (show 0 < nc by omega_using [h2]),
    hCmbA_lo (show 0 < nc by omega_using [h2]), Nat.sub_zero, hAccT_step (by decide)]
  omega_using []

/-- Both accumulators at the end: both rounds of the comb. -/
theorem aJ_aT {B nc : Nat} (h2 : 2 ≤ nc) : aJ B nc 0 + aT B nc 0 = hHi B 7 2 nc 0 := by
  rw [aJ_zero h2, hHi_split (by omega_using [h2])]
  unfold aT
  rw [ite_f (show ¬ 0 = nc by omega_using [h2]), ite_t rfl]

end

/-! ## Safety -/

section

open VG.Proof.Weierstrass
open VG.Spec.Weierstrass (Curve Fe Point)

/-- What the incomplete additions need of the curve: `a = -3`, `G` of
prime order `n`, odd, and at least the spans of the accumulators' sums
(`Proof/Weierstrass/HambSafe.lean`), and at least two combs. -/
structure HSafe (C : Curve) (nc : Nat) : Prop where
  am3 : AM3 C
  ord : Spec.Weierstrass.mul C.n (Spec.Weierstrass.G C) = .infinity
  pos : 0 < C.n
  cop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1
  odd : C.n % 2 = 1
  span : 2 ^ ((nc - 1) * 7 * 2) ≤ C.n
  top : 2 ^ (7 * 2) ≤ C.n
  nc2 : 2 ≤ nc

variable {C : Curve}


/-- `[n]G = O` from `[n]P = O`, for `G = 2 P`. -/
theorem mul_n_half (hL : Law C) {P : Point C} (hP : Spec.Weierstrass.onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = Spec.Weierstrass.G C) (hn : Spec.Weierstrass.mul C.n P = .infinity) :
    Spec.Weierstrass.mul C.n (Spec.Weierstrass.G C) = .infinity := by
  have hG : Spec.Weierstrass.onCurve C (Spec.Weierstrass.G C) = true := by rw [← h2]; exact hL.onCurve_add hP hP
  obtain ⟨A, _, f, hf⟩ := hL.group
  have hinf : f .infinity = 0 := by
    have := hf.mul hG 0
    rw [show Spec.Weierstrass.mul 0 (Spec.Weierstrass.G C) = .infinity by rw [Spec.Weierstrass.mul]; simp,
      Int.natCast_zero, Lean.Grind.IntModule.zero_zsmul] at this
    exact this
  refine hf.inj (hL.onCurve_mul hG _) rfl ?_
  rw [hf.mul hG, ← h2, hf.add hP hP, Lean.Grind.IntModule.zsmul_add, ← hf.mul hP, hn, hinf]
  grind

/-- A multiple by a number `n` does not divide is not `O`. -/
theorem zmul_ne_inf (hL : Law C) {P : Point C} {nc : Nat} {tbl : List (List (Nat × Nat))}
    (hH : HambOk C P nc 7 2 tbl) (hS : HSafe C nc) {v : Int} (h : ¬ (C.n : Int) ∣ v) : zmul v P ≠ .infinity := by
  intro e
  have h0 : zmul 0 P = .infinity := by simp [zmul, Spec.Weierstrass.mul]
  have := hL.zmul_dvd_half hH.onP hH.dbl hS.ord hS.pos hS.cop (e.trans h0.symm)
  rw [Int.sub_zero] at this
  exact h this

/-- `J` is not `O` at the end. -/
theorem aJ_zero_ne (hL : Law C) {P : Point C} {nc : Nat} {tbl : List (List (Nat × Nat))}
    (hH : HambOk C P nc 7 2 tbl) (hS : HSafe C nc) (B : Nat) : zmul (aJ B nc 0) P ≠ .infinity := by
  have h2 := hS.nc2
  refine zmul_ne_inf hL hH hS ?_
  have := (hamb_acc_safe (by decide) (by decide) h2 hS.odd hS.span (i := 0) (c := nc - 2) (by decide)
    (by omega_using [h2]) B (σ := 1) (Or.inl rfl)).1
  rw [aJ_zero h2, hAccJ_step (r := 0) (by decide), show nc - 1 = nc - 2 + 1 by omega_using [h2], hPre_succ]
  rw [Int.one_mul] at this
  intro hd; apply this
  have e2 : hPre B 7 2 0 (nc - 2) + hDig B 7 2 (nc - 2) 0 + 2 * hAccJ B 7 2 nc (0 + 1) =
      2 * hAccJ B 7 2 nc (0 + 1) + (hPre B 7 2 0 (nc - 2) + hDig B 7 2 (nc - 2) 0) := by omega_using []
  rwa [e2] at hd

/-- `T` is not `O` at the end. -/
theorem aT_zero_ne (hL : Law C) {P : Point C} {nc : Nat} {tbl : List (List (Nat × Nat))}
    (hH : HambOk C P nc 7 2 tbl) (hS : HSafe C nc) (B : Nat) : zmul (aT B nc 0) P ≠ .infinity := by
  have h2 := hS.nc2
  refine zmul_ne_inf hL hH hS ?_
  have := (hamb_top_safe (nc := nc) (by decide) (by decide) hS.odd hS.top (i := 0) (by decide) B (σ := 1)
    (Or.inl rfl)).1
  rw [aT_zero h2, hRnd_lo (show 0 < nc by omega_using [h2]), hCmbA_lo (show 0 < nc by omega_using [h2]), Nat.sub_zero]
  rwa [Int.one_mul] at this

/-- A Jacobian triple of a point other than `O` is a representative. -/
theorem invJ_rep_ne {X Y Z : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) (hQ : Q ≠ .infinity) :
    Rep C (X * Z) Y (Z * Z * Z) Q := by
  rcases h with ⟨h, -⟩ | h
  · exact absurd h hQ
  · exact h

/-- A Jacobian triple of a point other than `O` has `Z ≠ 0`. -/
theorem invJ_z_ne (hC : Law C) {X Y Z : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) (hQ : Q ≠ .infinity) : Z ≠ 0 :=
  fun hz => hQ ((h.z_zero_iff hC).mp hz)

end

/-! ## The formulas in place -/

section

open VG.Impl.Weierstrass VG.Proof.Weierstrass

/-- `maddJ S p q p` reads each coordinate of `p` before it writes it: the
mixed addition in place. -/
theorem maddIP_run {R : Type _} [Lean.Grind.CommRing R] (S : RcbSlots) (p q : Pt) (E : Nat → R)
    (hd : [S.t0, S.t1, S.t2, S.t3, S.t4, S.t5, p.x, p.y, p.z, q.x, q.y].Nodup) :
    (runOps (maddJ S p q p) E p.x, runOps (maddJ S p q p) E p.y, runOps (maddJ S p q p) E p.z) =
      maddJF (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hd
  obtain ⟨⟨h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10⟩, ⟨h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10⟩, ⟨h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h2_10⟩, ⟨h3_4, h3_5, h3_6, h3_7, h3_8, h3_9, h3_10⟩, ⟨h4_5, h4_6, h4_7, h4_8, h4_9, h4_10⟩, ⟨h5_6, h5_7, h5_8, h5_9, h5_10⟩, ⟨h6_7, h6_8, h6_9, h6_10⟩, ⟨h7_8, h7_9, h7_10⟩, ⟨h8_9, h8_10⟩, h9_10⟩ := hd
  have g0_1 := Ne.symm h0_1
  have g0_2 := Ne.symm h0_2
  have g0_3 := Ne.symm h0_3
  have g0_4 := Ne.symm h0_4
  have g0_5 := Ne.symm h0_5
  have g0_6 := Ne.symm h0_6
  have g0_7 := Ne.symm h0_7
  have g0_8 := Ne.symm h0_8
  have g0_9 := Ne.symm h0_9
  have g0_10 := Ne.symm h0_10
  have g1_2 := Ne.symm h1_2
  have g1_3 := Ne.symm h1_3
  have g1_4 := Ne.symm h1_4
  have g1_5 := Ne.symm h1_5
  have g1_6 := Ne.symm h1_6
  have g1_7 := Ne.symm h1_7
  have g1_8 := Ne.symm h1_8
  have g1_9 := Ne.symm h1_9
  have g1_10 := Ne.symm h1_10
  have g2_3 := Ne.symm h2_3
  have g2_4 := Ne.symm h2_4
  have g2_5 := Ne.symm h2_5
  have g2_6 := Ne.symm h2_6
  have g2_7 := Ne.symm h2_7
  have g2_8 := Ne.symm h2_8
  have g2_9 := Ne.symm h2_9
  have g2_10 := Ne.symm h2_10
  have g3_4 := Ne.symm h3_4
  have g3_5 := Ne.symm h3_5
  have g3_6 := Ne.symm h3_6
  have g3_7 := Ne.symm h3_7
  have g3_8 := Ne.symm h3_8
  have g3_9 := Ne.symm h3_9
  have g3_10 := Ne.symm h3_10
  have g4_5 := Ne.symm h4_5
  have g4_6 := Ne.symm h4_6
  have g4_7 := Ne.symm h4_7
  have g4_8 := Ne.symm h4_8
  have g4_9 := Ne.symm h4_9
  have g4_10 := Ne.symm h4_10
  have g5_6 := Ne.symm h5_6
  have g5_7 := Ne.symm h5_7
  have g5_8 := Ne.symm h5_8
  have g5_9 := Ne.symm h5_9
  have g5_10 := Ne.symm h5_10
  have g6_7 := Ne.symm h6_7
  have g6_8 := Ne.symm h6_8
  have g6_9 := Ne.symm h6_9
  have g6_10 := Ne.symm h6_10
  have g7_8 := Ne.symm h7_8
  have g7_9 := Ne.symm h7_9
  have g7_10 := Ne.symm h7_10
  have g8_9 := Ne.symm h8_9
  have g8_10 := Ne.symm h8_10
  have g9_10 := Ne.symm h9_10
  simp only [maddJ, runOps, List.foldl, FOp.run, Fun.update_apply, maddJF, *, ↓reduceIte]

/-- `dblJMul S p p`: the doubling in place. -/
theorem dblIP_run {R : Type _} [Lean.Grind.CommRing R] (S : RcbSlots) (p : Pt) (E : Nat → R)
    (hd : [S.t0, S.t1, S.t2, S.t3, p.x, p.y, p.z].Nodup) :
    (runOps (dblJMul S p p) E p.x, runOps (dblJMul S p p) E p.y, runOps (dblJMul S p p) E p.z) =
      dblJF (E p.x) (E p.y) (E p.z) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hd
  obtain ⟨⟨h0_1, h0_2, h0_3, h0_4, h0_5, h0_6⟩, ⟨h1_2, h1_3, h1_4, h1_5, h1_6⟩, ⟨h2_3, h2_4, h2_5, h2_6⟩, ⟨h3_4, h3_5, h3_6⟩, ⟨h4_5, h4_6⟩, h5_6⟩ := hd
  have g0_1 := Ne.symm h0_1
  have g0_2 := Ne.symm h0_2
  have g0_3 := Ne.symm h0_3
  have g0_4 := Ne.symm h0_4
  have g0_5 := Ne.symm h0_5
  have g0_6 := Ne.symm h0_6
  have g1_2 := Ne.symm h1_2
  have g1_3 := Ne.symm h1_3
  have g1_4 := Ne.symm h1_4
  have g1_5 := Ne.symm h1_5
  have g1_6 := Ne.symm h1_6
  have g2_3 := Ne.symm h2_3
  have g2_4 := Ne.symm h2_4
  have g2_5 := Ne.symm h2_5
  have g2_6 := Ne.symm h2_6
  have g3_4 := Ne.symm h3_4
  have g3_5 := Ne.symm h3_5
  have g3_6 := Ne.symm h3_6
  have g4_5 := Ne.symm h4_5
  have g4_6 := Ne.symm h4_6
  have g5_6 := Ne.symm h5_6
  simp only [dblJMul, runOps, List.foldl, FOp.run, Fun.update_apply, dblJF, Prod.mk.injEq, *, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `fromJ S p z p`: `(XZ : Y : Z³)` in place, `z.x` holding zero. -/
theorem fromJIP_run {R : Type _} [Lean.Grind.CommRing R] (S : RcbSlots) (p z : Pt) (E : Nat → R)
    (hd : [S.t0, p.x, p.y, p.z, z.x].Nodup) :
    (runOps (fromJ S p z p) E p.x, runOps (fromJ S p z p) E p.y, runOps (fromJ S p z p) E p.z) =
      (E p.x * E p.z, E p.y + E z.x, E p.z * E p.z * E p.z) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hd
  obtain ⟨⟨h0_1, h0_2, h0_3, h0_4⟩, ⟨h1_2, h1_3, h1_4⟩, ⟨h2_3, h2_4⟩, h3_4⟩ := hd
  have g0_1 := Ne.symm h0_1
  have g0_2 := Ne.symm h0_2
  have g0_3 := Ne.symm h0_3
  have g0_4 := Ne.symm h0_4
  have g1_2 := Ne.symm h1_2
  have g1_3 := Ne.symm h1_3
  have g1_4 := Ne.symm h1_4
  have g2_3 := Ne.symm h2_3
  have g2_4 := Ne.symm h2_4
  have g3_4 := Ne.symm h3_4
  simp only [fromJ, runOps, List.foldl, FOp.run, Fun.update_apply, *, ↓reduceIte]

end

/-! ## Four rounds, the top combs scaled

P-521's comb (`Impl/Ecdsa/RISCV64/CombU.lean`) has 4 rounds: step `q`'s round
is `hRnd4 nc q` (`⌊q / nc⌋`), its comb `hCmb4 nc q`, ascending in a round. The
top comb's entries of round `i` are read already scaled by `2^i` (the table's
rows past the combs', `HambS`), so `T` sums them without doublings. -/

section

open VG.Proof.Weierstrass
open VG.Proof.Weierstrass (hAccJ_step hAccT_step hAccJ_top hAccT_top hPre_succ hHi_split hamb_top_safe
  dvd_of_dvd_two_pow zmul_neg)
open VG.Spec.Weierstrass (Curve Fe Point)

/-- The round of step `q`, for `q < 4 nc`. -/
def hRnd4 (nc q : Nat) : Nat := if q < nc then 0 else if q < 2 * nc then 1 else if q < 3 * nc then 2 else 3

/-- The comb of step `q`: a round's combs ascending as `q` goes down. -/
def hCmb4 (nc q : Nat) : Nat := nc - 1 - (q - nc * hRnd4 nc q)

theorem hRnd4_lt (nc q : Nat) : hRnd4 nc q < 4 := by
  unfold hRnd4
  by_cases h1 : q < nc
  · rw [ite_t h1]; decide
  by_cases h2 : q < 2 * nc
  · rw [ite_f h1, ite_t h2]; decide
  by_cases h3 : q < 3 * nc
  · rw [ite_f h1, ite_f h2, ite_t h3]; decide
  · rw [ite_f h1, ite_f h2, ite_f h3]; decide

theorem hRnd4_bounds {nc q : Nat} (hq : q < 4 * nc) : nc * hRnd4 nc q ≤ q ∧ q < nc * hRnd4 nc q + nc := by
  unfold hRnd4
  by_cases h1 : q < nc
  · rw [ite_t h1]; omega_using [h1]
  by_cases h2 : q < 2 * nc
  · rw [ite_f h1, ite_t h2]; omega_using [h1, h2]
  by_cases h3 : q < 3 * nc
  · rw [ite_f h1, ite_f h2, ite_t h3]; omega_using [h2, h3]
  · rw [ite_f h1, ite_f h2, ite_f h3]; omega_using [h3, hq]

/-- The round is the `k` whose combs' steps hold `q`. -/
theorem hRnd4_eq {nc q k : Nat} (hk : k < 4) (h1 : nc * k ≤ q) (h2 : q < nc * k + nc) : hRnd4 nc q = k := by
  unfold hRnd4
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega_using [hk]) with rfl | rfl | rfl | rfl
  · rw [ite_t (by omega_using [h2])]
  · rw [ite_f (by omega_using [h1]), ite_t (by omega_using [h2])]
  · rw [ite_f (by omega_using [h1]), ite_f (by omega_using [h1]), ite_t (by omega_using [h2])]
  · rw [ite_f (by omega_using [h1]), ite_f (by omega_using [h1]), ite_f (by omega_using [h1])]

theorem hCmb4_lt {nc q : Nat} (hq : q < 4 * nc) : hCmb4 nc q < nc := by
  have := hRnd4_bounds hq; unfold hCmb4; omega_using [this, hq]

/-- What `J` stands for with `j` steps left: before step `j - 1` of round
`i` and comb `c`, the rounds above by Horner's rule, doubled and with round
`i`'s combs below `c` once `c ≥ 1`; at the end, every round's combs below
the top. -/
def aJ4 (B nc j : Nat) : Int :=
  if j = 0 then hAccJ B 7 4 nc 0 else
  if hCmb4 nc (j - 1) = 0 then hAccJ B 7 4 nc (hRnd4 nc (j - 1) + 1)
  else 2 * hAccJ B 7 4 nc (hRnd4 nc (j - 1) + 1) + hPre B 7 4 (hRnd4 nc (j - 1)) (hCmb4 nc (j - 1))

/-- What `T` stands for with `j` steps left: the top combs of the rounds
above step `j - 1`'s, each scaled by `2^` its round; at the end, all of them. -/
def aT4 (B nc j : Nat) : Int :=
  if j = 0 then hAccT B 7 4 nc 0 else 2 ^ hRnd4 nc (j - 1) * (2 * hAccT B 7 4 nc (hRnd4 nc (j - 1) + 1))

/-- The step after a step with an offset in its round stays in the round. -/
theorem hRnd4_pred {nc q : Nat} (hq : q < 4 * nc) (h : nc * hRnd4 nc q < q) :
    hRnd4 nc (q - 1) = hRnd4 nc q ∧ hCmb4 nc (q - 1) = hCmb4 nc q + 1 := by
  obtain ⟨b1, b2⟩ := hRnd4_bounds hq
  have e := hRnd4_eq (nc := nc) (q := q - 1) (hRnd4_lt nc q)
    (by generalize nc * hRnd4 nc q = a at h ⊢; omega_using [h])
    (by generalize nc * hRnd4 nc q = a at b2 ⊢; omega_using [b2, h])
  refine ⟨e, ?_⟩
  unfold hCmb4; rw [e]
  generalize nc * hRnd4 nc q = a at b1 b2 h ⊢
  omega_using [b1, b2, h]

/-- The step after a round's top comb is the first of the round below. -/
theorem hRnd4_top {nc q : Nat} (h1 : 1 ≤ nc) (h0 : 1 ≤ q) (h : q = nc * hRnd4 nc q) :
    hRnd4 nc (q - 1) + 1 = hRnd4 nc q ∧ hCmb4 nc (q - 1) = 0 := by
  have hi : 1 ≤ hRnd4 nc q := by
    rcases Nat.eq_zero_or_pos (hRnd4 nc q) with e | e
    · rw [e, Nat.mul_zero] at h; omega_using [h, h0]
    · exact e
  have hk : hRnd4 nc q - 1 < 4 := by have := hRnd4_lt nc q; omega_using [this]
  have m : nc * (hRnd4 nc q - 1) = nc * hRnd4 nc q - nc := Nat.mul_sub_one nc _
  have hle : nc ≤ nc * hRnd4 nc q := Nat.le_mul_of_pos_right nc hi
  have e := hRnd4_eq (nc := nc) (q := q - 1) (k := hRnd4 nc q - 1) hk
    (by rw [m]; generalize nc * hRnd4 nc q = a at h hle ⊢; omega_using [h, hle, h1, h0])
    (by rw [m]; generalize nc * hRnd4 nc q = a at h hle ⊢; omega_using [h, hle, h1])
  refine ⟨by omega_using [e, hi], ?_⟩
  unfold hCmb4; rw [e, m]
  generalize nc * hRnd4 nc q = a at h hle ⊢
  omega_using [h, hle, h1, h0]

/-- The comb is the top one exactly at a round's start. -/
theorem hCmb4_top_iff {nc q : Nat} (hq : q < 4 * nc) (h1 : 1 ≤ nc) :
    hCmb4 nc q = nc - 1 ↔ q = nc * hRnd4 nc q := by
  have b := hRnd4_bounds hq; unfold hCmb4; omega_using [b, h1]

/-- The comb is the first one exactly at a round's end. -/
theorem hCmb4_zero_iff {nc q : Nat} (hq : q < 4 * nc) (h1 : 1 ≤ nc) :
    hCmb4 nc q = 0 ↔ q + 1 = nc * hRnd4 nc q + nc := by
  have b := hRnd4_bounds hq; unfold hCmb4; omega_using [b, h1]

/-- Before the addition of step `q`'s digit to `J`, after the doubling for
a round's first comb. -/
theorem aJ4_pre {B nc q : Nat} (hc : hCmb4 nc q ≠ 0) :
    aJ4 B nc (q + 1) = 2 * hAccJ B 7 4 nc (hRnd4 nc q + 1) + hPre B 7 4 (hRnd4 nc q) (hCmb4 nc q) := by
  unfold aJ4; rw [ite_f (by omega_using []), Nat.add_sub_cancel, ite_f hc]

theorem aJ4_dbl {B nc q : Nat} (hc : hCmb4 nc q = 0) :
    2 * aJ4 B nc (q + 1) = 2 * hAccJ B 7 4 nc (hRnd4 nc q + 1) + hPre B 7 4 (hRnd4 nc q) (hCmb4 nc q) := by
  unfold aJ4; rw [ite_f (by omega_using []), Nat.add_sub_cancel, ite_t hc, hc, hPre_zero]; omega_using []

/-- After the addition of step `q`'s digit (not a top comb's) to `J`. -/
theorem aJ4_post {B nc q : Nat} (hq : q < 4 * nc) (ht : q ≠ nc * hRnd4 nc q) :
    aJ4 B nc q = 2 * hAccJ B 7 4 nc (hRnd4 nc q + 1) + hPre B 7 4 (hRnd4 nc q) (hCmb4 nc q + 1) := by
  have b := hRnd4_bounds hq
  have hlt : nc * hRnd4 nc q < q := by omega_using [b, ht]
  obtain ⟨e1, e2⟩ := hRnd4_pred hq hlt
  unfold aJ4
  rw [ite_f (by omega_using [hlt]), e2, ite_f (by omega_using []), e1]

/-- A top comb leaves `J`. -/
theorem aJ4_top {B nc q : Nat} (hq : q < 4 * nc) (h2 : 2 ≤ nc) (ht : q = nc * hRnd4 nc q) :
    aJ4 B nc (q + 1) = aJ4 B nc q := by
  have hc : hCmb4 nc q = nc - 1 := (hCmb4_top_iff hq (by omega_using [h2])).mpr ht
  rw [aJ4_pre (by omega_using [hc, h2]), hc]
  have hs := hAccJ_step (B := B) (t := 7) (s := 4) (nc := nc) (r := hRnd4 nc q) (hRnd4_lt nc q)
  unfold aJ4
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · rw [ite_t rfl]
    rw [show hRnd4 nc 0 = 0 by unfold hRnd4; rw [ite_t (by omega_using [h2])]] at hs ⊢
    omega_using [hs]
  · obtain ⟨e1, e2⟩ := hRnd4_top (by omega_using [h2]) hq0 ht
    rw [ite_f (by omega_using [hq0]), ite_t e2, e1]
    omega_using [hs]

/-- The first step's digit. -/
theorem aJ4_first {B nc : Nat} (h2 : 2 ≤ nc) :
    aJ4 B nc (4 * nc - 1) = hDig B 7 4 (hCmb4 nc (4 * nc - 1)) (hRnd4 nc (4 * nc - 1)) := by
  have hr : hRnd4 nc (4 * nc - 1) = 3 := by
    unfold hRnd4; rw [ite_f (by omega_using [h2]), ite_f (by omega_using [h2]), ite_f (by omega_using [h2])]
  have hc : hCmb4 nc (4 * nc - 1) = 0 := by unfold hCmb4; rw [hr]; omega_using [h2]
  have hr' : hRnd4 nc (4 * nc - 1 - 1) = 3 := by
    unfold hRnd4; rw [ite_f (by omega_using [h2]), ite_f (by omega_using [h2]), ite_f (by omega_using [h2])]
  have hc' : hCmb4 nc (4 * nc - 1 - 1) = 1 := by unfold hCmb4; rw [hr']; omega_using [h2]
  unfold aJ4
  rw [ite_f (by omega_using [h2]), hc', ite_f (by decide), hr', hr, hc, show (3 + 1 : Nat) = 4 from rfl,
    hAccJ_top, show (1 : Nat) = 0 + 1 from rfl, hPre_succ, hPre_zero]
  omega_using []

/-- At the end, every round's combs below the top. -/
theorem aJ4_zero (B nc : Nat) : aJ4 B nc 0 = hAccJ B 7 4 nc 0 := by unfold aJ4; rw [ite_t rfl]

/-- Before a top comb's scaled digit is added to `T`. -/
theorem aT4_pre {B nc q : Nat} :
    aT4 B nc (q + 1) = 2 ^ hRnd4 nc q * (2 * hAccT B 7 4 nc (hRnd4 nc q + 1)) := by
  unfold aT4; rw [ite_f (by omega_using []), Nat.add_sub_cancel]

/-- After it. -/
theorem aT4_post {B nc q : Nat} (hq : q < 4 * nc) (h2 : 2 ≤ nc) (ht : q = nc * hRnd4 nc q) :
    aT4 B nc q = 2 ^ hRnd4 nc q * (2 * hAccT B 7 4 nc (hRnd4 nc q + 1)) +
      2 ^ hRnd4 nc q * hDig B 7 4 (nc - 1) (hRnd4 nc q) := by
  have hs := hAccT_step (B := B) (t := 7) (s := 4) (nc := nc) (r := hRnd4 nc q) (hRnd4_lt nc q)
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · have r0 : hRnd4 nc 0 = 0 := hRnd4_eq (by decide) (by omega_using []) (by omega_using [h2])
    rw [r0] at hs ⊢
    unfold aT4
    rw [ite_t rfl, hs]
    simp only [Int.pow_zero, Int.one_mul]
    omega_using []
  · obtain ⟨e1, -⟩ := hRnd4_top (by omega_using [h2]) hq0 ht
    unfold aT4
    rw [ite_f (by omega_using [hq0])]
    generalize hR : hRnd4 nc (q - 1) = r at e1
    have p : (2 : Int) ^ hRnd4 nc q = 2 ^ r * 2 := by rw [← e1, Int.pow_succ]
    rw [e1, hs, p]
    grind

/-- The first top comb's digit. -/
theorem aT4_first {B nc : Nat} (h2 : 2 ≤ nc) :
    aT4 B nc (3 * nc) = 2 ^ hRnd4 nc (3 * nc) * hDig B 7 4 (nc - 1) (hRnd4 nc (3 * nc)) := by
  have hr : hRnd4 nc (3 * nc) = 3 := by
    unfold hRnd4; rw [ite_f (by omega_using [h2]), ite_f (by omega_using [h2]), ite_f (by omega_using [h2])]
  have := aT4_post (B := B) (q := 3 * nc) (by omega_using [h2]) h2 (by rw [hr]; omega_using [])
  rw [this, hr, show (3 + 1 : Nat) = 4 from rfl, hAccT_top]; omega_using []

/-- Steps but the top combs leave `T`. -/
theorem aT4_mid {B nc q : Nat} (hq : q < 4 * nc) (ht : q ≠ nc * hRnd4 nc q) :
    aT4 B nc (q + 1) = aT4 B nc q := by
  have b := hRnd4_bounds hq
  obtain ⟨e1, -⟩ := hRnd4_pred hq (by omega_using [b, ht])
  unfold aT4
  rw [ite_f (by omega_using []), ite_f (by omega_using [b, ht]), Nat.add_sub_cancel, e1]

theorem aT4_zero (B nc : Nat) : aT4 B nc 0 = hAccT B 7 4 nc 0 := by unfold aT4; rw [ite_t rfl]

theorem aJ4_aT4 {B nc : Nat} (h2 : 2 ≤ nc) : aJ4 B nc 0 + aT4 B nc 0 = hHi B 7 4 nc 0 := by
  rw [aJ4_zero, aT4_zero, hHi_split (by omega_using [h2])]

variable {C : Curve}

/-- What the incomplete additions need of the curve with 4 rounds of 7 teeth. -/
structure HSafe4 (C : Curve) (nc : Nat) : Prop where
  am3 : AM3 C
  ord : Spec.Weierstrass.mul C.n (Spec.Weierstrass.G C) = .infinity
  pos : 0 < C.n
  cop : ∀ m, 0 < m → m < C.n → Nat.gcd m C.n = 1
  odd : C.n % 2 = 1
  span : 2 ^ ((nc - 1) * 7 * 4) ≤ C.n
  top : 2 ^ (7 * 4) ≤ C.n
  nc2 : 2 ≤ nc

theorem zmul_ne_inf4 (hL : Law C) {P : Point C} {nc : Nat} {tbl : List (List (Nat × Nat))}
    (hH : HambOk C P nc 7 4 tbl) (hS : HSafe4 C nc) {v : Int} (h : ¬ (C.n : Int) ∣ v) : zmul v P ≠ .infinity := by
  intro e
  have h0 : zmul 0 P = .infinity := by simp [zmul, Spec.Weierstrass.mul]
  have := hL.zmul_dvd_half hH.onP hH.dbl hS.ord hS.pos hS.cop (e.trans h0.symm)
  rw [Int.sub_zero] at this
  exact h this

theorem aJ4_zero_ne (hL : Law C) {P : Point C} {nc : Nat} {tbl : List (List (Nat × Nat))}
    (hH : HambOk C P nc 7 4 tbl) (hS : HSafe4 C nc) (B : Nat) : zmul (aJ4 B nc 0) P ≠ .infinity := by
  have h2 := hS.nc2
  refine zmul_ne_inf4 hL hH hS ?_
  have := (hamb_acc_safe (by decide) (by decide) h2 hS.odd hS.span (i := 0) (c := nc - 2) (by decide)
    (by omega_using [h2]) B (σ := 1) (Or.inl rfl)).1
  rw [aJ4_zero, hAccJ_step (r := 0) (by decide), show nc - 1 = nc - 2 + 1 by omega_using [h2], hPre_succ]
  rw [Int.one_mul] at this
  intro hd; apply this
  have e2 : hPre B 7 4 0 (nc - 2) + hDig B 7 4 (nc - 2) 0 + 2 * hAccJ B 7 4 nc (0 + 1) =
      2 * hAccJ B 7 4 nc (0 + 1) + (hPre B 7 4 0 (nc - 2) + hDig B 7 4 (nc - 2) 0) := by omega_using []
  rwa [e2] at hd

theorem aT4_zero_ne (hL : Law C) {P : Point C} {nc : Nat} {tbl : List (List (Nat × Nat))}
    (hH : HambOk C P nc 7 4 tbl) (hS : HSafe4 C nc) (B : Nat) : zmul (aT4 B nc 0) P ≠ .infinity := by
  refine zmul_ne_inf4 hL hH hS ?_
  have := (hamb_top_safe (nc := nc) (by decide) (by decide) hS.odd hS.top (i := 0) (by decide) B (σ := 1)
    (Or.inl rfl)).1
  rw [aT4_zero, hAccT_step (r := 0) (by decide)]
  rw [Int.one_mul] at this
  intro hd; apply this
  rwa [show hDig B 7 4 (nc - 1) 0 + 2 * hAccT B 7 4 nc (0 + 1) =
    2 * hAccT B 7 4 nc (0 + 1) + hDig B 7 4 (nc - 1) 0 by omega_using []] at hd

/-- `hamb_top_ne` times `2^i`: before round `i`'s top comb, `T` is not `±`
its scaled entry, and below the first round, not the point at infinity. -/
theorem hamb_top4_ne (hL : Law C) {P : Point C} {nc : Nat} {tbl : List (List (Nat × Nat))}
    (hH : HambOk C P nc 7 4 tbl) (hS : HSafe4 C nc) {i : Nat} (hi : i < 4) (B : Nat) :
    zmul (2 ^ i * (2 * hAccT B 7 4 nc (i + 1))) P ≠ zmul (2 ^ i * hDig B 7 4 (nc - 1) i) P ∧
      zmul (2 ^ i * (2 * hAccT B 7 4 nc (i + 1))) P ≠ negPt (zmul (2 ^ i * hDig B 7 4 (nc - 1) i) P) ∧
      (i + 1 < 4 → zmul (2 ^ i * (2 * hAccT B 7 4 nc (i + 1))) P ≠ .infinity) :=
  hamb_topC_ne hL hH.onP hH.dbl hS.ord hS.pos hS.cop hS.odd (by decide) (by decide) hS.top hi B

end

end VG.Proof.Ecdsa.RISCV64.CombH
