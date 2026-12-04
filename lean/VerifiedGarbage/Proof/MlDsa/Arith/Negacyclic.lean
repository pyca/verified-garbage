module

-- separate module: the algebra of `R_q`, which a change to the windows does not rebuild
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Proof.MlDsa.Arith.Zq
import VerifiedGarbage.Proof.MlDsa.Arith.VectorNtt
import VerifiedGarbage.Proof.MlDsa.Arith.Representation
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-DSA: the product of `T_q` is the product of `R_q`

`NTT⁻¹(NTT(c) ∘ NTT(s)) = c · s` in `R_q = ℤ_q[X]/(X²⁵⁶ + 1)` (`inv_mul`), for
code that multiplies by a polynomial `c` with few nonzero coefficients
without the `NTT`.

`NTT(f)` is `f` at the roots `root (256 + b)` of `X²⁵⁶ + 1` (`ntt_get`): after
the layers down to `len`, block `b` of `len` coefficients is `f` modulo
`X^len - root (256 / len + b)`. `NTT⁻¹` undoes `NTT` (`inv_ntt`), and at a
root of `X²⁵⁶ + 1`, the value of `Xⁱ · s` (`rot`) is `rootⁱ` times that of `s`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arith

open VG.Spec.MlDsa

/-! ## Sums -/

/-- `g 0 + … + g (m - 1)`. -/
def sumN (g : Nat → Zq) : Nat → Zq
  | 0 => 0
  | m + 1 => sumN g m + g m

theorem sumN_congr {g h : Nat → Zq} : ∀ {m}, (∀ k < m, g k = h k) → sumN g m = sumN h m
  | 0, _ => rfl
  | m + 1, e => by rw [sumN, sumN, sumN_congr fun k hk => e k (Nat.lt_succ_of_lt hk), e m (Nat.lt_succ_self m)]

theorem sumN_add (g h : Nat → Zq) : ∀ m, sumN (fun k => g k + h k) m = sumN g m + sumN h m
  | 0 => by simp only [sumN]; grind
  | m + 1 => by simp only [sumN, sumN_add g h m]; grind

theorem sumN_mul (c : Zq) (g : Nat → Zq) : ∀ m, sumN (fun k => c * g k) m = c * sumN g m
  | 0 => by simp only [sumN]; grind
  | m + 1 => by simp only [sumN, sumN_mul c g m]; grind

theorem sumN_zero : ∀ m, sumN (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by simp only [sumN, sumN_zero m]; grind

theorem sumN_append (g : Nat → Zq) (a : Nat) : ∀ b, sumN g (a + b) = sumN g a + sumN (fun k => g (a + k)) b
  | 0 => by simp only [sumN, Nat.add_zero]; grind
  | b + 1 => by rw [← Nat.add_assoc]; simp only [sumN, sumN_append g a b]; grind

theorem sumN_two (g : Nat → Zq) : ∀ m, sumN g (2 * m) = sumN (fun k => g (2 * k) + g (2 * k + 1)) m
  | 0 => rfl
  | m + 1 => by rw [Nat.mul_succ]; simp only [sumN, sumN_two g m]; grind

theorem sumN_swap (g : Nat → Nat → Zq) (a : Nat) :
    ∀ b, sumN (fun i => sumN (g i) a) b = sumN (fun k => sumN (fun i => g i k) b) a
  | 0 => (sumN_zero a).symm
  | b + 1 => by simp only [sumN, sumN_swap g a b, ← sumN_add]

/-! ## The roots -/

/-- `X^(512 / N') - root N` with `N' ≤ N` the greatest power of 2: what block `N - N'` is taken modulo. -/
def root (N : Nat) : Zq := if N % 2 = 0 then zetas (N / 2) else -zetas (N / 2)

private theorem root_sq_nat : ∀ m < 255, zetaNat (m + 1) * zetaNat (m + 1) % 8380417 =
    if (m + 1) % 2 = 0 then zetaNat ((m + 1) / 2) else 8380417 - zetaNat ((m + 1) / 2) := by decide +kernel

theorem root_sq {m : Nat} (h0 : 0 < m) (h : m < 256) : zetas m * zetas m = root m := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e := root_sq_nat m (by omega)
  apply Fin.ext
  rw [val_mul, ← zetaNat_eq]
  refine e.trans ?_
  rw [root]
  split
  · rw [zetaNat_eq]
  · rename_i hm
    rw [val_neg, ← zetaNat_eq]
    have : ∀ k < 128, 8380417 - zetaNat k < 8380417 := by decide +kernel
    exact (Nat.mod_eq_of_lt (this _ (by omega))).symm

private theorem root_pow_nat : ∀ m < 128, zetaNat (128 + m) ^ 256 % 8380417 = 8380416 := by decide +kernel

theorem root_pow {b : Nat} (h : b < 256) : root (256 + b) ^ 256 = -1 := by
  have e : zetas (128 + b / 2) ^ 256 = -1 := by
    apply Fin.ext
    rw [val_pow, ← zetaNat_eq]
    exact root_pow_nat _ (by omega)
  rw [root, show (256 + b) / 2 = 128 + b / 2 by omega]
  split
  · exact e
  · have : ∀ x : Zq, (-x) ^ 256 = x ^ 256 := fun x => by grind
    rw [this, e]

/-! ## The NTT -/

/-- `f` at `r`: `f 0 + f 1 · r + … + f 255 · r²⁵⁵`. -/
def ev (r : Zq) (f : Nat → Zq) : Zq := sumN (fun k => f k * r ^ k) 256

/-- `w` is what `NTT(f)` is after the layers down to `L`, for `m L = 256`. -/
private def Lay (f w : Poly) (m L : Nat) : Prop :=
  ∀ j < 256, w[j]! = sumN (fun k => f[j % L + k * L]! * root (m + j / L) ^ k) m

private theorem pow_two_mul (z : Zq) : ∀ k, z ^ (2 * k) = (z * z) ^ k
  | 0 => by grind
  | k + 1 => by
    rw [Nat.mul_succ, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, pow_two_mul z k]
    grind

private theorem lay_step {f w : Poly} {m L : Nat} (hL : 0 < L) (hm : 0 < m) (h : 2 * L * m = 256) (hw : Lay f w m (2 * L)) :
    Lay f (nttLayer w L) (2 * m) L := by
  intro j hj
  have hLm : L * m = 128 := by have := Nat.mul_assoc 2 L m; omega
  have hd : 128 / L = m := by
    rw [← hLm]; exact Nat.mul_div_cancel_left _ hL
  have hjd : j / (2 * L) < m := Nat.div_lt_of_lt_mul (by omega)
  have hdm := Nat.div_add_mod j (2 * L)
  have hlt := Nat.mod_lt j (show 0 < 2 * L by omega)
  have hmL : m ≤ 128 := by
    have : 1 * m ≤ L * m := Nat.mul_le_mul_right _ hL
    have : 2 * L * m = 2 * (L * m) := Nat.mul_assoc ..
    omega
  have hz := root_sq (m := m + j / (2 * L)) (by omega) (by omega)
  have g := layF_get nttBlk_ok w hL (fun c => m + c) (b := m) (Nat.le_of_eq h) hj
  have hs : nttLayer w L = layF (fun f len k st t => blockN bfly f len (zetas k) st t) w L (fun c => m + c) m := by
    rw [nttLayer, hd]; rfl
  rw [hs, g, ite_eq_left (by omega), sumN_two]
  generalize hc : j / (2 * L) = c at *
  generalize hr : j % (2 * L) = r at *
  have hLc : 2 * L * c = L * (2 * c) := by rw [Nat.mul_comm 2 L, Nat.mul_assoc]
  split
  · rename_i hr2
    have e1 : j / L = 2 * c := by
      rw [← hdm, hLc, Nat.mul_add_div hL, Nat.div_eq_of_lt hr2]; rfl
    have e2 : j % L = r := by
      rw [← hdm, hLc, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2]
    have hj2 : j + L < 256 := by
      have : 2 * L * (c + 1) ≤ 2 * L * m := Nat.mul_le_mul_left _ hjd
      rw [Nat.mul_succ] at this; omega
    have e3 : (j + L) / (2 * L) = c := by
      rw [← hdm, Nat.add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    have e4 : (j + L) % (2 * L) = r + L := by
      rw [← hdm, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hroot : root (2 * m + 2 * c) = zetas (m + c) := by
      rw [root, ite_eq_left (by omega), show (2 * m + 2 * c) / 2 = m + c by omega]
    rw [hw j hj, hw (j + L) hj2, hc, hr, e1, e2, e3, e4, ← sumN_mul, ← sumN_add, hroot]
    refine sumN_congr fun k _ => ?_
    rw [Lean.Grind.Semiring.pow_succ, pow_two_mul, hz, show r + 2 * k * L = r + k * (2 * L) by grind,
      show r + (2 * k + 1) * L = r + L + k * (2 * L) by grind]
    grind
  · rename_i hr2
    obtain ⟨r, rfl⟩ : ∃ t, r = L + t := ⟨r - L, by omega⟩
    have e1 : j / L = 2 * c + 1 := by
      rw [← hdm, hLc, Nat.mul_add_div hL, Nat.add_div_left _ hL, Nat.div_eq_of_lt (by omega)]
    have e2 : j % L = r := by
      rw [← hdm, hLc, Nat.mul_add_mod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have e0 : j - L = 2 * L * c + r := by omega
    have e3 : (j - L) / (2 * L) = c := by
      rw [e0, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    have e4 : (j - L) % (2 * L) = r := by
      rw [e0, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hroot : root (2 * m + (2 * c + 1)) = -zetas (m + c) := by
      rw [root, ite_eq_right (by omega), show (2 * m + (2 * c + 1)) / 2 = m + c by omega]
    have hneg : -zetas (m + c) * -zetas (m + c) = root (m + c) := by rw [← hz]; grind
    show w[j - L]! - zetas (m + c) * w[j]! = _
    rw [hw j hj, hw (j - L) (by omega), hc, hr, e1, e2, e3, e4, hroot,
      show ∀ x y : Zq, x - zetas (m + c) * y = x + -zetas (m + c) * y from fun x y => by grind, ← sumN_mul, ← sumN_add]
    refine sumN_congr fun k _ => ?_
    rw [Lean.Grind.Semiring.pow_succ, pow_two_mul, hneg, show r + 2 * k * L = r + k * (2 * L) by grind,
      show r + (2 * k + 1) * L = L + r + k * (2 * L) by grind]
    grind

/-- `NTT(f)` is `f` at the roots of `X²⁵⁶ + 1`. -/
theorem ntt_get (f : Poly) {b : Nat} (hb : b < 256) : (ntt f)[b]! = ev (root (256 + b)) (f[·]!) := by
  have h0 : Lay f f 1 (2 * 128) := fun j hj => by
    simp only [sumN, Nat.mod_eq_of_lt hj, Nat.zero_mul, Nat.add_zero, Lean.Grind.Semiring.pow_zero]
    grind
  have h := lay_step (L := 1) (m := 128) (by decide) (by decide) rfl <| lay_step (L := 2) (m := 64) (by decide) (by decide) rfl <|
    lay_step (L := 4) (m := 32) (by decide) (by decide) rfl <| lay_step (L := 8) (m := 16) (by decide) (by decide) rfl <|
    lay_step (L := 16) (m := 8) (by decide) (by decide) rfl <| lay_step (L := 32) (m := 4) (by decide) (by decide) rfl <|
    lay_step (L := 64) (m := 2) (by decide) (by decide) rfl <| lay_step (L := 128) (m := 1) (by decide) (by decide) rfl h0
  simp only [ntt_eq_layers, nttLens, List.foldl_cons, List.foldl_nil]
  rw [h b hb]
  simp only [Nat.mod_one, Nat.zero_add, Nat.mul_one, Nat.div_one, Nat.reduceMul, ev]

/-! ## `NTT⁻¹` undoes `NTT` -/

open Montgomery (scale scale_get invLayer_scale scale_scale scale_one)

private theorem inv_zeta_nat : ∀ m < 8, ∀ c < 2 ^ m, zetaNat (2 * 2 ^ m - 1 - c) * zetaNat (2 ^ m + c) % 8380417 = 8380416 := by
  decide +kernel

private theorem inv_layer {m L : Nat} (hm : m < 8) (h : L * 2 ^ m = 128) (w : Poly) :
    nttInvLayer (nttLayer w L) L = scale 2 w := by
  generalize hM : 2 ^ m = M at *
  have hL : 0 < L := by rcases Nat.eq_zero_or_pos L with rfl | h'; · omega
                        · exact h'
  have hM0 : 0 < M := hM ▸ Nat.two_pow_pos m
  have hd : 128 / L = M := by rw [← h]; exact Nat.mul_div_cancel_left _ hL
  have hd2 : 256 / L = 2 * M := by
    rw [show 256 = L * (2 * M) by rw [Nat.mul_left_comm]; omega]; exact Nat.mul_div_cancel_left _ hL
  have h2 : 2 * L * M = 256 := by have := Nat.mul_assoc 2 L M; omega
  have hs : nttLayer w L = layF (fun f len k st t => blockN bfly f len (zetas k) st t) w L (fun c => M + c) M := by
    rw [nttLayer, hd]; rfl
  have hi : ∀ v, nttInvLayer v L =
      layF (fun f len k st t => blockN bflyInv f len (-zetas k) st t) v L (fun c => 2 * M - 1 - c) M := fun v => by
    rw [nttInvLayer, hd, hd2]; rfl
  refine ext_getElem! fun j hj => ?_
  have hj : j < 256 := hj
  have G := fun {i} (hi : i < 256) => layF_get nttBlk_ok w hL (fun c => M + c) (b := M) (Nat.le_of_eq h2) hi
  rw [hi, layF_get nttInvBlk_ok _ hL (fun c => 2 * M - 1 - c) (Nat.le_of_eq h2) hj, ite_eq_left (by omega), scale_get, hs]
  have hjd : j / (2 * L) < M := Nat.div_lt_of_lt_mul (by omega)
  have hdm := Nat.div_add_mod j (2 * L)
  have hlt := Nat.mod_lt j (show 0 < 2 * L by omega)
  have hz : zetas (2 * M - 1 - j / (2 * L)) * zetas (M + j / (2 * L)) = -1 := by
    apply Fin.ext
    rw [val_mul, ← zetaNat_eq, ← zetaNat_eq]
    subst hM
    exact inv_zeta_nat m hm _ hjd
  generalize hc : j / (2 * L) = c at *
  generalize hr : j % (2 * L) = r at *
  split
  · rename_i hr2
    have hj2 : j + L < 256 := by
      have : 2 * L * (c + 1) ≤ 2 * L * M := Nat.mul_le_mul_left _ hjd
      rw [Nat.mul_succ] at this; omega
    have e3 : (j + L) / (2 * L) = c := by
      rw [← hdm, Nat.add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    have e4 : (j + L) % (2 * L) = r + L := by
      rw [← hdm, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have g1 := G hj
    have g2 := G hj2
    rw [ite_eq_left (by omega), hc, hr, ite_eq_left hr2] at g1
    rw [ite_eq_left (by omega), e3, e4, ite_eq_right (by omega), Nat.add_sub_cancel] at g2
    rw [g1, g2]
    grind
  · rename_i hr2
    obtain ⟨r, rfl⟩ : ∃ t, r = L + t := ⟨r - L, by omega⟩
    have e0 : j - L = 2 * L * c + r := by omega
    have e3 : (j - L) / (2 * L) = c := by
      rw [e0, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; rfl
    have e4 : (j - L) % (2 * L) = r := by
      rw [e0, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have g1 := G hj
    have g2 := G (i := j - L) (by omega)
    rw [ite_eq_left (by omega), hc, hr, ite_eq_right hr2] at g1
    rw [ite_eq_left (by omega), e3, e4, ite_eq_left (by omega), Nat.sub_add_cancel (by omega)] at g2
    rw [g1, g2]
    grind

/-- `NTT⁻¹` undoes `NTT`. -/
theorem inv_ntt (f : Poly) : nttInv (ntt f) = f := by
  have e0 := fun w => inv_layer (m := 0) (L := 128) (by decide) rfl w
  have e1 := fun w => inv_layer (m := 1) (L := 64) (by decide) rfl w
  have e2 := fun w => inv_layer (m := 2) (L := 32) (by decide) rfl w
  have e3 := fun w => inv_layer (m := 3) (L := 16) (by decide) rfl w
  have e4 := fun w => inv_layer (m := 4) (L := 8) (by decide) rfl w
  have e5 := fun w => inv_layer (m := 5) (L := 4) (by decide) rfl w
  have e6 := fun w => inv_layer (m := 6) (L := 2) (by decide) rfl w
  have e7 := fun w => inv_layer (m := 7) (L := 1) (by decide) rfl w
  simp only [nttInv_eq_layers, ntt_eq_layers, nttLens, nttInvLens, List.foldl_cons, List.foldl_nil, e0, e1, e2, e3, e4, e5, e6,
    e7, invLayer_scale, scale_scale]
  exact (scale_scale _ _ _).trans ((congrArg (scale · f) (by decide +kernel)).trans (scale_one f))

/-! ## The product -/

/-- `Xⁱ · s` in `R_q`, for `i ≤ 256`. -/
def rot (s : Nat → Zq) (i j : Nat) : Zq := if i ≤ j then s (j - i) else -s (256 + j - i)

/-- `c · s` in `R_q`. -/
def mulR (c s : Nat → Zq) (j : Nat) : Zq := sumN (fun i => c i * rot s i j) 256

theorem ev_rot {r : Zq} (hr : r ^ 256 = -1) (s : Nat → Zq) {i : Nat} (hi : i ≤ 256) : ev r (rot s i) = r ^ i * ev r s := by
  obtain ⟨m, hm⟩ : ∃ m, 256 = i + m := ⟨256 - i, by omega⟩
  have pa : ∀ a b, r ^ (a + b) = r ^ a * r ^ b := Lean.Grind.Semiring.pow_add r
  have e1 : ev r (rot s i) = sumN (fun k => rot s i k * r ^ k) i + sumN (fun k => rot s i (i + k) * r ^ (i + k)) m := by
    rw [ev, ← sumN_append, ← hm]
  have e2 : ev r s = sumN (fun k => s k * r ^ k) m + sumN (fun k => s (m + k) * r ^ (m + k)) i := by
    rw [ev, ← sumN_append, Nat.add_comm m, ← hm]
  have e3 : r ^ i * r ^ m = -1 := by rw [← pa, ← hm, hr]
  rw [e1, e2, show ∀ a b c : Zq, a * (b + c) = a * c + a * b from fun a b c => by grind, ← sumN_mul, ← sumN_mul]
  refine congr (congrArg _ (sumN_congr fun k hk => ?_)) (sumN_congr fun k _ => ?_)
  · rw [rot, ite_eq_right (by omega), show 256 + k - i = m + k by omega, pa m k]
    grind
  · rw [rot, ite_eq_left (by omega), Nat.add_sub_cancel_left, pa]
    grind

theorem ev_mulR {r : Zq} (hr : r ^ 256 = -1) (c s : Nat → Zq) : ev r (mulR c s) = ev r c * ev r s := by
  have e : ∀ k, mulR c s k * r ^ k = sumN (fun i => c i * rot s i k * r ^ k) 256 := fun k => by
    rw [mulR, show ∀ a b : Zq, a * b = b * a from fun a b => by grind, ← sumN_mul]
    exact sumN_congr fun i _ => by grind
  have e2 : ev r (mulR c s) = sumN (fun i => ev r s * (c i * r ^ i)) 256 := by
    rw [ev, sumN_congr fun k _ => e k, ← sumN_swap (fun i k => c i * rot s i k * r ^ k)]
    refine sumN_congr fun i hi => ?_
    rw [show ev r s * (c i * r ^ i) = c i * (r ^ i * ev r s) by grind, ← ev_rot hr s (Nat.le_of_lt hi), ev, ← sumN_mul]
    exact sumN_congr fun k _ => by grind
  rw [e2, sumN_mul, ← ev]
  grind

/-- The product of `T_q` of two `NTT`s is the `NTT` of the product of `R_q`. -/
theorem inv_mul (c s : Poly) {j : Nat} (hj : j < 256) :
    (nttInv (multiplyNTT (ntt c) (ntt s)))[j]! = mulR (c[·]!) (s[·]!) j := by
  have hg : ∀ k < 256, (Vector.ofFn fun i : Fin 256 => mulR (c[·]!) (s[·]!) i.val : Poly)[k]! = mulR (c[·]!) (s[·]!) k :=
    fun k hk => by rw [getElem!_eq _ hk, Vector.getElem_ofFn]
  have e : multiplyNTT (ntt c) (ntt s) = ntt (Vector.ofFn fun i : Fin 256 => mulR (c[·]!) (s[·]!) i.val) := by
    refine ext_getElem! fun b hb => ?_
    rw [mul_get _ _ hb, ntt_get _ hb, ntt_get _ hb, ntt_get _ hb, ← ev_mulR (root_pow hb)]
    refine (sumN_congr fun k hk => ?_).symm
    exact congrArg (fun x => x * root (256 + b) ^ k) (hg k hk)
  rw [e, inv_ntt, hg j hj]

end VG.Proof.MlDsa.Arith
