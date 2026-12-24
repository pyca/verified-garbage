module

public import VerifiedGarbage.Proof.Divstep52.Basic
public import VerifiedGarbage.Proof.Divstep.Steps
import VerifiedGarbage.Proof.Divstep.Iter

/-! # The half-delta divsteps of `Divstep52` are those of `Proof/Divstep`

`Proof/Divstep` counts `d = 2δ`, starting at `1`; `Divstep52` counts `y = δ - 1/2`, starting at `0`.
The two runs agree step by step (`d = 2y + 1`), so the bounds proven there (`divsteps_885`) hold
for `run halfDelta`. -/

@[expose] public section
namespace VG.Proof.Divstep52

local notation "dstep" => VG.Proof.Divstep.divstep
local notation "dsteps" => VG.Proof.Divstep.divsteps

/-- The state of `Proof/Divstep` that a `Divstep52` state is. -/
def State.toD (s : State) : Int × Int × Int := (2 * s.y + 1, s.f, s.g)

theorem step_toD (s : State) : (step halfKind s).toD = dstep s.toD := by
  unfold step VG.Proof.Divstep.divstep State.toD
  simp only [halfKind, sign, bit, Bool.false_eq_true, ↓reduceIte]
  rcases Int.emod_two_eq_zero_or_one s.g with hk | hk <;> rw [hk] <;>
    split_ifs <;> simp only [Prod.mk.injEq, zero_mul, one_mul, true_and, and_true] <;> omega

theorem run_toD (s : State) (n : Nat) : (run halfDelta s n).toD = dsteps n s.toD := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, VG.Proof.Divstep.divsteps_succ, ← ih]; exact step_toD _

/-- 384-bit moduli: 885 half-delta divsteps end in `g = 0` and `|f| = gcd`. -/
theorem halfDelta_384 {f g : Int} (hf : f % 2 = 1) (hg : 0 ≤ g) (hgf : g ≤ f) (hf2 : f ≤ 2 ^ 384)
    {n : Nat} (hn : 885 ≤ n) :
    (run halfDelta (start f g) n).g = 0 ∧ (run halfDelta (start f g) n).f.natAbs = Int.gcd f g := by
  have h := VG.Proof.Divstep.divsteps_885 hf hg hgf hf2 hn
  have e := run_toD (start f g) n
  simp only [State.toD, start, mul_zero, zero_add] at e
  rw [← e] at h
  exact h

end VG.Proof.Divstep52
