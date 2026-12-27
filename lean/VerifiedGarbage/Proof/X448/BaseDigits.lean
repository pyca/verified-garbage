module

public import VerifiedGarbage.Proof.Ed448.SignedComb
public import VerifiedGarbage.Proof.X448.BaseTable
import Mathlib.Algebra.Module.NatInt
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import VerifiedGarbage.Proof.X448.Ladder

/-!
# The fixed-base comb's digits and partial sums

As `Proof/Ed25519/CombDigits.lean` for Ed25519's comb, for `8n` bits (448 for
X448, 456 for Ed448). The scalar `S < 256^n` has `2n` nibbles `n_i`; the digits
are `d_i = n_i - 8`, from `-8` to `7`. Step `j < n` adds `d_{2j+1} 256^j` to one
accumulator and `d_{2j} 256^j` to another, both starting at `G = combG n`; 16
times the first plus the second is `S` (`comb_total`), since
`G = 8 Σ_{j < n} 256^j`.

A negative digit adds the negation `(-x, y)` of the table entry `|d|`.
-/

@[expose] public section

namespace VG.Proof.X448

open VG.Impl.X448 VG.Proof.Ed448 VG.Proof.EdwardsLaw
open Spec.X448 (Fe)

theorem basePt_neg (q : Fe × Fe) : basePt (negAff q) = negPoint (basePt q) := rfl

end VG.Proof.X448
