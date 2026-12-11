module

public import VerifiedGarbage.Proof.Weierstrass.HambDec
public import VerifiedGarbage.Spec.P521

/-! # p521: the six-tooth signed comb's sums are never multiples of `n`

The (44, 6, 2) comb reads `N = 528` bits, so `2^N` is not below `2 n` and
the bound of `Proof/Weierstrass/HambSafe.lean` does not apply. Its sums of
digits are still at most `(4^264 - 1) / 3` (round `1`, digits `±1`) or
`4^264 - 1` (round `0`, digits `2 ε + h`) in size, so they could only be
`j n` for `|j| ≤ 42` or `|j| ≤ 128`: the kernel checks that none of these
has digits of the comb's shape (`decCheck`).
-/

-- separate module: the kernel's checks of the comb's sums, the curve's and not the target's, which no change
-- to a proof that uses them should repeat.

@[expose] public section

namespace VG.Proof.P521

open VG.Proof.Weierstrass

/-- Round `1`'s digits from tooth `a` on: `0` below `a`, `±1` from `a`. -/
def hd1 (a : Nat) (q : Nat) : List Int := if q < a then [0] else [1, -1]

/-- Round `0`'s digits `2 ε + h` from tooth `a` on: `h = 0` below `a`, `±1` from `a`. -/
def hd0 (a : Nat) (q : Nat) : List Int := if q < a then [2, -2] else [1, -1, 3, -3]

theorem hcomb6R1 : (List.range 44).all (fun c => decCheck (hd1 (c * 6)) 264 Spec.P521.curve.n 42 (fun _ => false)) = true := by
  decide +kernel

theorem hcomb6R0 : (List.range 43).all (fun c => decCheck (hd0 (c * 6 + 12)) 264 Spec.P521.curve.n 128 (fun _ => false)) = true := by
  decide +kernel

end VG.Proof.P521
