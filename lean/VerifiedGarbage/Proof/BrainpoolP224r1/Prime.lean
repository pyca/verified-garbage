module
-- separate module: the target proofs (inversion modulo `n` by divsteps) import `n_prime` without the algebra of `Curve.lean`, as brainpoolP384r1's do

import VerifiedGarbage.Proof.Framework.Pratt
public import VerifiedGarbage.Spec.BrainpoolP224r1
public import VerifiedGarbage.Proof.Framework.IsPrime

/-!
# The brainpoolP224r1 field prime is prime

Pratt certificates (`Proof/Framework/Pratt.lean`) for RFC 5639's `p` and
`q` (here `n`), one theorem per prime of each tree, from the factors of
`p - 1` and `n - 1`. Factors below `2^16` are prime by trial division
(`prime_small`). The group law needs only `p` prime (`Weierstrass.Good`);
the inversions modulo `n` by divsteps need `n` prime.
-/

@[expose] public section

namespace VG.Proof.BrainpoolP224r1

open VG.Proof.Pratt

theorem small_2 : IsPrime 2 := prime_small _ (by decide +kernel)
theorem small_3 : IsPrime 3 := prime_small _ (by decide +kernel)
theorem small_5 : IsPrime 5 := prime_small _ (by decide +kernel)
theorem small_11 : IsPrime 11 := prime_small _ (by decide +kernel)
theorem small_89 : IsPrime 89 := prime_small _ (by decide +kernel)
theorem small_257 : IsPrime 257 := prime_small _ (by decide +kernel)
theorem small_1091 : IsPrime 1091 := prime_small _ (by decide +kernel)
theorem small_2713 : IsPrime 2713 := prime_small _ (by decide +kernel)
theorem small_6553 : IsPrime 6553 := prime_small _ (by decide +kernel)
theorem small_139 : IsPrime 139 := prime_small _ (by decide +kernel)
theorem small_211 : IsPrime 211 := prime_small _ (by decide +kernel)
theorem small_449 : IsPrime 449 := prime_small _ (by decide +kernel)
theorem small_1933 : IsPrime 1933 := prime_small _ (by decide +kernel)
theorem small_2887 : IsPrime 2887 := prime_small _ (by decide +kernel)
theorem small_13 : IsPrime 13 := prime_small _ (by decide +kernel)
theorem small_7 : IsPrime 7 := prime_small _ (by decide +kernel)
theorem small_73 : IsPrime 73 := prime_small _ (by decide +kernel)
theorem small_3877 : IsPrime 3877 := prime_small _ (by decide +kernel)
theorem small_113 : IsPrime 113 := prime_small _ (by decide +kernel)
theorem small_293 : IsPrime 293 := prime_small _ (by decide +kernel)
theorem small_14081 : IsPrime 14081 := prime_small _ (by decide +kernel)
theorem small_137 : IsPrime 137 := prime_small _ (by decide +kernel)
theorem small_311 : IsPrime 311 := prime_small _ (by decide +kernel)
theorem small_3257 : IsPrime 3257 := prime_small _ (by decide +kernel)
theorem small_173 : IsPrime 173 := prime_small _ (by decide +kernel)
theorem small_29 : IsPrime 29 := prime_small _ (by decide +kernel)
theorem small_31 : IsPrime 31 := prime_small _ (by decide +kernel)
theorem small_103 : IsPrime 103 := prime_small _ (by decide +kernel)
theorem small_1427 : IsPrime 1427 := prime_small _ (by decide +kernel)
theorem small_9631 : IsPrime 9631 := prime_small _ (by decide +kernel)
theorem small_131 : IsPrime 131 := prime_small _ (by decide +kernel)
theorem small_241 : IsPrime 241 := prime_small _ (by decide +kernel)
theorem small_5431 : IsPrime 5431 := prime_small _ (by decide +kernel)
theorem small_109 : IsPrime 109 := prime_small _ (by decide +kernel)
theorem small_22367 : IsPrime 22367 := prime_small _ (by decide +kernel)
theorem small_61 : IsPrime 61 := prime_small _ (by decide +kernel)
theorem small_67 : IsPrime 67 := prime_small _ (by decide +kernel)
theorem small_19 : IsPrime 19 := prime_small _ (by decide +kernel)
theorem small_53 : IsPrime 53 := prime_small _ (by decide +kernel)
theorem small_1409 : IsPrime 1409 := prime_small _ (by decide +kernel)
theorem small_773 : IsPrime 773 := prime_small _ (by decide +kernel)
theorem small_43 : IsPrime 43 := prime_small _ (by decide +kernel)
theorem small_239 : IsPrime 239 := prime_small _ (by decide +kernel)
theorem small_461 : IsPrime 461 := prime_small _ (by decide +kernel)

theorem prime_1322801685354439 : IsPrime 1322801685354439 := by
  refine prime_of_cert 1322801685354439 3 51 [2, 3, 3, 139, 211, 449, 1933, 2887] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_3
  · exact small_3
  · exact small_139
  · exact small_211
  · exact small_449
  · exact small_1933
  · exact small_2887

theorem prime_2203433 : IsPrime 2203433 := by
  refine prime_of_cert 2203433 3 22 [2, 2, 2, 7, 7, 7, 11, 73] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_2
  · exact small_2
  · exact small_7
  · exact small_7
  · exact small_7
  · exact small_11
  · exact small_73

theorem prime_1942793987 : IsPrime 1942793987 := by
  refine prime_of_cert 1942793987 2 31 [2, 7, 137, 311, 3257] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_7
  · exact small_137
  · exact small_311
  · exact small_3257

theorem prime_273564821309471 : IsPrime 273564821309471 := by
  refine prime_of_cert 273564821309471 23 48 [2, 5, 14081, 1942793987] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_5
  · exact small_14081
  · exact prime_1942793987

theorem prime_18114915337470550679 : IsPrime 18114915337470550679 := by
  refine prime_of_cert 18114915337470550679 11 64 [2, 113, 293, 273564821309471] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_113
  · exact small_293
  · exact prime_273564821309471

theorem prime_1685556642320959799579593 : IsPrime 1685556642320959799579593 := by
  refine prime_of_cert 1685556642320959799579593 7 81 [2, 2, 2, 3, 3877, 18114915337470550679] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_2
  · exact small_2
  · exact small_3
  · exact small_3877
  · exact prime_18114915337470550679

theorem prime_13036179062997789943375385313119191 : IsPrime 13036179062997789943375385313119191 := by
  refine prime_of_cert 13036179062997789943375385313119191 15 114 [2, 3, 3, 3, 5, 13, 2203433, 1685556642320959799579593] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_3
  · exact small_3
  · exact small_3
  · exact small_5
  · exact small_13
  · exact prime_2203433
  · exact prime_1685556642320959799579593

theorem prime_22721622932454352787552537995910928073340732145944992304435472941311 : IsPrime 22721622932454352787552537995910928073340732145944992304435472941311 := by
  refine prime_of_cert 22721622932454352787552537995910928073340732145944992304435472941311 3 224 [2, 3, 3, 3, 5, 11, 89, 257, 1091, 2713, 6553, 1322801685354439, 13036179062997789943375385313119191] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_3
  · exact small_3
  · exact small_3
  · exact small_5
  · exact small_11
  · exact small_89
  · exact small_257
  · exact small_1091
  · exact small_2713
  · exact small_6553
  · exact prime_1322801685354439
  · exact prime_13036179062997789943375385313119191

theorem p_prime : IsPrime Spec.BrainpoolP224r1.p := by
  rw [show Spec.BrainpoolP224r1.p = 22721622932454352787552537995910928073340732145944992304435472941311 by decide +kernel]
  exact prime_22721622932454352787552537995910928073340732145944992304435472941311

theorem prime_173359 : IsPrime 173359 := by
  refine prime_of_cert 173359 3 18 [2, 3, 3, 9631] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_3
  · exact small_3
  · exact small_9631

theorem prime_9478738254589 : IsPrime 9478738254589 := by
  refine prime_of_cert 9478738254589 2 44 [2, 2, 3, 31, 103, 1427, 173359] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_2
  · exact small_3
  · exact small_31
  · exact small_103
  · exact small_1427
  · exact prime_173359

theorem prime_114799 : IsPrime 114799 := by
  refine prime_of_cert 114799 3 17 [2, 3, 19, 19, 53] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_3
  · exact small_19
  · exact small_19
  · exact small_53

theorem prime_236713 : IsPrime 236713 := by
  refine prime_of_cert 236713 5 18 [2, 2, 2, 3, 7, 1409] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_2
  · exact small_2
  · exact small_3
  · exact small_7
  · exact small_1409

theorem prime_324661 : IsPrime 324661 := by
  refine prime_of_cert 324661 2 19 [2, 2, 3, 5, 7, 773] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_2
  · exact small_3
  · exact small_5
  · exact small_7
  · exact small_773

theorem prime_440717 : IsPrime 440717 := by
  refine prime_of_cert 440717 2 19 [2, 2, 239, 461] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_2
  · exact small_239
  · exact small_461

theorem prime_37901663 : IsPrime 37901663 := by
  refine prime_of_cert 37901663 5 26 [2, 43, 440717] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact small_2
  · exact small_43
  · exact prime_440717

theorem prime_73831150867459 : IsPrime 73831150867459 := by
  refine prime_of_cert 73831150867459 2 47 [2, 3, 324661, 37901663] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_3
  · exact prime_324661
  · exact prime_37901663

theorem prime_806539990497420485986591867 : IsPrime 806539990497420485986591867 := by
  refine prime_of_cert 806539990497420485986591867 2 90 [2, 3, 67, 114799, 236713, 73831150867459] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_3
  · exact small_67
  · exact prime_114799
  · exact prime_236713
  · exact prime_73831150867459

theorem prime_8065399904974204859865918671 : IsPrime 8065399904974204859865918671 := by
  refine prime_of_cert 8065399904974204859865918671 13 93 [2, 5, 806539990497420485986591867] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact small_2
  · exact small_5
  · exact prime_806539990497420485986591867

theorem prime_983978788406852992903642077863 : IsPrime 983978788406852992903642077863 := by
  refine prime_of_cert 983978788406852992903642077863 5 100 [2, 61, 8065399904974204859865918671] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact small_2
  · exact small_61
  · exact prime_8065399904974204859865918671

theorem prime_1161088527226980043552900118830014153077 : IsPrime 1161088527226980043552900118830014153077 := by
  refine prime_of_cert 1161088527226980043552900118830014153077 2 130 [2, 2, 11, 11, 109, 22367, 983978788406852992903642077863] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_2
  · exact small_11
  · exact small_11
  · exact small_109
  · exact small_22367
  · exact prime_983978788406852992903642077863

theorem prime_1990826783253337021526517590177438885463180347771 : IsPrime 1990826783253337021526517590177438885463180347771 := by
  refine prime_of_cert 1990826783253337021526517590177438885463180347771 2 161 [2, 5, 131, 241, 5431, 1161088527226980043552900118830014153077] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_5
  · exact small_131
  · exact small_241
  · exact small_5431
  · exact prime_1161088527226980043552900118830014153077

theorem prime_21889810146873172242343485545193568027521720946368744885738498041 : IsPrime 21889810146873172242343485545193568027521720946368744885738498041 := by
  refine prime_of_cert 21889810146873172242343485545193568027521720946368744885738498041 3 214 [2, 2, 2, 5, 29, 9478738254589, 1990826783253337021526517590177438885463180347771] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_2
  · exact small_2
  · exact small_5
  · exact small_29
  · exact prime_9478738254589
  · exact prime_1990826783253337021526517590177438885463180347771

theorem prime_22721622932454352787552537995910923612567546342330757191396560966559 : IsPrime 22721622932454352787552537995910923612567546342330757191396560966559 := by
  refine prime_of_cert 22721622932454352787552537995910923612567546342330757191396560966559 3 224 [2, 3, 173, 21889810146873172242343485545193568027521720946368744885738498041] (by decide) (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact small_2
  · exact small_3
  · exact small_173
  · exact prime_21889810146873172242343485545193568027521720946368744885738498041

theorem n_prime : IsPrime Spec.BrainpoolP224r1.n := by
  rw [show Spec.BrainpoolP224r1.n = 22721622932454352787552537995910923612567546342330757191396560966559 by decide +kernel]
  exact prime_22721622932454352787552537995910923612567546342330757191396560966559

end VG.Proof.BrainpoolP224r1
