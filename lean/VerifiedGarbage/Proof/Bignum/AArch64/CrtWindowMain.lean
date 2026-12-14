module

public import VerifiedGarbage.Proof.Bignum.AArch64.CrtFront
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowBody
public import VerifiedGarbage.Proof.Bignum.AArch64.PdRest
public import VerifiedGarbage.Proof.Bignum.CrtResult
import VerifiedGarbage.Proof.Bignum.AArch64.CrtBack
public import VerifiedGarbage.Impl.Rsa.AArch64.WindowFive
public import VerifiedGarbage.Proof.Bignum.CrtWindowFiveLayout
import VerifiedGarbage.Proof.Bignum.AArch64.CrtQ
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtP
public import VerifiedGarbage.Proof.Bignum.CrtPRanges
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Impl.Rsa.AArch64.WindowLoop
import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowExp
import VerifiedGarbage.Proof.Bignum.AArch64.CrtSetup
import VerifiedGarbage.Proof.Bignum.CrtMath
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Bignum.Math

/-! ### `Bignum.AArch64.CrtWindowP`, which this module and modules that import it used -/

section

/-! ### `Bignum.AArch64.CrtWindowQ`, which this module and modules that import it used -/

section

/-! ### `Bignum.AArch64.CrtWindowPow`, which this module and modules that import it used -/

section

/-! ### `Bignum.CrtWindowFrameWide`, which this module and modules that import it used -/

section

/-! Frames for prime workspaces with 32-entry exponentiation tables. -/

@[expose] public section
namespace VG.Proof.Bignum.CrtWindowFive
open VG VG.Impl.Bignum VG.Proof.Bignum

/-- What code in a prime's workspace may change, at `B`: all but its link,
`w_X`, `-X⁻¹` and its arrays' bases. -/
def xRange32 (o wx : Nat) : Nat × Nat := (o + 8 * 17, slot wx 8 + tabBytes32 wx - 8 * 17)

theorem to_x32 {B : Addr} {o wx : Nat} {rs : List (Nat × Nat)} {m m' : Mem} (h : Frm (off B o) rs m m')
    (hr : ∀ r ∈ rs, 8 * 17 ≤ r.1 ∧ r.1 + r.2 ≤ slot wx 8) (ho : o + slot wx 8 ≤ 2 ^ 64)
    {rs' : List (Nat × Nat)} (hx : xRange32 o wx ∈ rs') : Frm B rs' m m' := by
  have h256 : 8 * 17 ≤ slot wx 8 := by unfold slot hdrBytes; omega_using []
  refine (Frm.rebase h (by omega_using [ho, h256]) fun r hr' => by have := hr r hr'; omega_using [ho, this]).widen fun r hr' => ⟨_, hx, ?_⟩
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr'
  have := hr r₀ hr₀
  simp only [xRange32]
  omega_using [this]

/-- `to_x32` for changes that reach the table. -/
theorem to_xT32 {B : Addr} {o wx : Nat} {rs : List (Nat × Nat)} {m m' : Mem} (h : Frm (off B o) rs m m')
    (hr : ∀ r ∈ rs, 8 * 17 ≤ r.1 ∧ r.1 + r.2 ≤ slot wx 8 + tabBytes32 wx) (ho : o + (slot wx 8 + tabBytes32 wx) ≤ 2 ^ 64)
    {rs' : List (Nat × Nat)} (hx : xRange32 o wx ∈ rs') : Frm B rs' m m' := by
  have h256 : 8 * 17 ≤ slot wx 8 := by unfold slot hdrBytes; omega_using []
  refine (Frm.rebase h (by omega_using [ho, h256]) fun r hr' => by have := hr r hr'; omega_using [ho, this]).widen fun r hr' => ⟨_, hx, ?_⟩
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr'
  have := hr r₀ hr₀
  simp only [xRange32]
  omega_using [this]

/-- The words of the modulus' header and arrays, below `o`, past code in
the prime's workspace. -/
theorem x_below32 {B : Addr} {o wx : Nat} {m m' : Mem} (h : Frm B [xRange32 o wx] m m') {d : Nat}
    (hd : d + 8 ≤ o) (ho : o < 2 ^ 64) : word m' B d = word m B d :=
  h.word_eq (fun r hr => by rw [List.mem_singleton.mp hr]; simp only [xRange32]; omega_using [hd]) (by omega_using [hd, ho])


end VG.Proof.Bignum.CrtWindowFive

end

end

/-!
# RSA with the CRT on AArch64: `c^d mod X`

In a prime's phase, from `c G mod n` in the modulus' `Y` and `R_X mod X` in
the prime's: `c R_X mod X` by `redc`, then `Y := Y^d` (`powPhase_ok`):
`c^d R_X mod X` if `X` divides `n`.
-/

@[expose] public section

namespace VG.Proof.Bignum.AArch64.WindowFive

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Crt VG.Impl.Rsa.AArch64.Crt
open VG.Proof.Bignum
open VG.Proof.Bignum.CrtWindowFive (xRange32 tabBytes32 to_x32 to_xT32 x_below32)
open VG.Proof.MlKem.AArch64 (Keep)

/-- The prime's `-X⁻¹`, `X` and 1 past a change within `CrtWindowFive.crtExpRanges`. -/
theorem XVals.of_exp {s t : State} {B : Addr} {o wx : Nat} {mx : BitVec 64} {X : Nat}
    (h : XVals s B o wx mx X) (hf : Frm (off B o) (CrtWindowFive.crtExpRanges wx) s.mem t.mem)
    (hz : (off B o).toNat + slot wx 8 ≤ 2 ^ 64) : XVals t B o wx mx X := by
  have rN := CrtWindowFive.crtExpRanges_arr wx (j := Public.aN) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rO := CrtWindowFive.crtExpRanges_arr wx (j := Public.aOne) (by decide) (by decide) (by decide) (by decide) (by decide)
  have lN := slot_le (w := wx) (show Public.aN < 8 by decide)
  have lO := slot_le (w := wx) (show Public.aOne < 8 by decide)
  exact ⟨by rw [hf.wv_eq (fun r hr => by have := rN r hr; omega_arith) (by omega_arith)]; exact h.n,
    by rw [hf.word_eq (fun r hr => by have := rN r hr; omega_arith) (by omega_arith)]; exact h.inv,
    by rw [hf.wv_eq (fun r hr => by have := rO r hr; omega_arith) (by omega_arith)]; exact h.one⟩

end VG.Proof.Bignum.AArch64.WindowFive

end

end
