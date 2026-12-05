import Simulator

/-! # The leak of one attempt, for each parameter set

`leak_mldsa44`, `leak_mldsa65` and `leak_mldsa87`: the average over `A` of what one attempt leaks. -/

open Finset Matrix RejOrder

noncomputable section

namespace RejNear

set_option maxRecDepth 100000

theorem params2_44 : Params 8380417 (2 ^ 17) 95232 (2 * 78) 44 := by constructor <;> norm_num
theorem params2_65 : Params 8380417 (2 ^ 19) 261888 (2 * 196) 16 := by constructor <;> norm_num
theorem params2_87 : Params 8380417 (2 ^ 19) 261888 (2 * 120) 16 := by constructor <;> norm_num

theorem num_44 : 2 ^ (2 * 388) * numR 330 8380417 256 4 (8380417 - 8366644) 8366644 (8380417 + 1)
      ((2 * 2 ^ 17) ^ 4) 17
    ≤ ((2 * 2 ^ 17) ^ 4) ^ (17 + 1) * 8366644 ^ (2 * (4 * 256)) := by
  decide +kernel

theorem num_65 : 2 ^ (2 * 524) * numR 330 8380417 256 6 (8380417 - 8367856) 8367856 (8380417 + 1)
      ((2 * 2 ^ 19) ^ 5) 16
    ≤ ((2 * 2 ^ 19) ^ 5) ^ (16 + 1) * 8367856 ^ (2 * (6 * 256)) := by
  decide +kernel

theorem num_87 : 2 ^ (2 * 700) * numR 330 8380417 256 8 (8380417 - 8372720) 8372720 (8380417 + 1)
      ((2 * 2 ^ 19) ^ 7) 18
    ≤ ((2 * 2 ^ 19) ^ 7) ^ (18 + 1) * 8372720 ^ (2 * (8 * 256)) := by
  decide +kernel

/-- **ML-DSA-44.** -/
theorem leak_mldsa44 {u : Fin (4 * 256) → ℤ} {v : Fin (4 * 256) → ℤ}
    (hu : Bounded 78 u) (hv : Bounded 78 v) :
    avg (fun A : Matrix (Fin 4) (Fin 4) Rq => leak (2 ^ 17) 95232 78 (ringMat A) u v)
      ≤ 1 / 2 ^ 339 := by
  refine (avg_ringMat fun M => leak (2 ^ 17) 95232 78 M u v).trans_le ?_
  refine (avg_leak_le isNTTMul_mldsa zetaMLDSA_root (by norm_num) params_mldsa44 params2_44 hu hv
    (by norm_num) 330 17 388 8366644 (by norm_num) num_44).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show 388 = 49 + 339 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **ML-DSA-65.** -/
theorem leak_mldsa65 {u : Fin (5 * 256) → ℤ} {v : Fin (6 * 256) → ℤ}
    (hu : Bounded 196 u) (hv : Bounded 196 v) :
    avg (fun A : Matrix (Fin 6) (Fin 5) Rq => leak (2 ^ 19) 261888 196 (ringMat A) u v)
      ≤ 1 / 2 ^ 452 := by
  refine (avg_ringMat fun M => leak (2 ^ 19) 261888 196 M u v).trans_le ?_
  refine (avg_leak_le isNTTMul_mldsa zetaMLDSA_root (by norm_num) params_mldsa65 params2_65 hu hv
    (by norm_num) 330 16 524 8367856 (by norm_num) num_65).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show 524 = 72 + 452 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **ML-DSA-87.** -/
theorem leak_mldsa87 {u : Fin (7 * 256) → ℤ} {v : Fin (8 * 256) → ℤ}
    (hu : Bounded 120 u) (hv : Bounded 120 v) :
    avg (fun A : Matrix (Fin 8) (Fin 7) Rq => leak (2 ^ 19) 261888 120 (ringMat A) u v)
      ≤ 1 / 2 ^ 604 := by
  refine (avg_ringMat fun M => leak (2 ^ 19) 261888 120 M u v).trans_le ?_
  refine (avg_leak_le isNTTMul_mldsa zetaMLDSA_root (by norm_num) params_mldsa87 params2_87 hu hv
    (by norm_num) 330 18 700 8372720 (by norm_num) num_87).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show 700 = 96 + 604 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end RejNear
end
