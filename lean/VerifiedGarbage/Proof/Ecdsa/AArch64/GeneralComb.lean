module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Points
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JacPrefix
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.SumAll
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.Comb
import VerifiedGarbage.Proof.Weierstrass.Law3
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Ecdsa.AArch64.Fixed
import VerifiedGarbage.Proof.Ecdsa.AArch64.Padd

/-!
# ECDSA on AArch64: Hamburg's signed comb for `a = -3`

`GeneralSum.hcombWith`, Hamburg's signed comb, computes `[k]G` from the bits
of `k + c₀`, given additions that add: for `a = -3`, calls
of the curve's complete additions' function.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

open VG.Proof.Ecdsa.Verify.AArch64 (HFixed GMulOk GMulCT GW)

variable {c : VG.Impl.Ecdsa.AArch64.Cfg}

/-! ## Hamburg's signed comb -/

/-- What `k + c₀` and its bits write: `T0`'s and `T1`'s slots, and the first
table of bits with the word after it. -/
abbrev hPrepW (c : Cfg) : List (Nat × Nat) := slW c [T0, T1] ++ [(bitsAt c.n 0, 64 * (c.n + 1))]

theorem apart_hPrepW {i : Nat} (hi : i < 45) (hl : i ∉ [T0, T1]) (hT : i ≠ TMP) :
    ∀ w ∈ hPrepW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
  apart_append (apart_slW hl) fun w hw => by
    rw [List.mem_singleton.mp hw]; exact .inl (sl_below_bits c hi 0 _ hT)

end VG.Proof.Ecdsa.AArch64
