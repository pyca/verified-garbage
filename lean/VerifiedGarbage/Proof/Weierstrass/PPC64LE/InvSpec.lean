module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.Inv
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Pow
public import VerifiedGarbage.Proof.Framework.IsPrime
public import VerifiedGarbage.Proof.Weierstrass.Law
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Inversion by divsteps on PPC64LE: what it computes

What the proofs of the functions that invert need, without the algebra of
its proof (`InvMain.lean`): the slots (`InvLay`), what the inversion writes
(`invW`), the configuration's facts about the modulus (`InvOk`: batches
enough for its bits, and the constants), and `InvSound m`, that a call of the
inversion leaves `[acc] = [base]^(m - 2)` (in Montgomery form), which a prime
`m` gives (`InvSounds`). The proof of that needs Mathlib's algebra, so the
proofs of the functions take it as a hypothesis, and a curve's law on PPC64LE
(`HasLawInv`, `Proof/<Curve>/PPC64LE/Law.lean`) supplies it with its group
law, as on x86-64 (`Proof/Weierstrass/X86_64/InvSpec.lean`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.PPC64LE

open VG VG.PPC64LE VG.Impl.Weierstrass.PPC64LE VG.Impl.Weierstrass.PPC64LE.Inv VG.Proof.Mont.PPC64LE
open VG.Proof.Mont (wordsVal)
open VG.Proof.Weierstrass (Unch)

/-- The inversion's slots: the result, the input, the table's `6 n + 6` words and
the own working space's `n + 7`, apart from each other and from the modulus,
at offsets of whole words. -/
structure InvLay (P : InvCfg) (size : Nat) : Prop where
  n2 : 2 ≤ P.M.n
  n10 : P.M.n < 10
  acc : P.acc + 8 * P.M.n ≤ size
  base : P.base + 8 * P.M.n ≤ size
  tbl : P.tbl + 48 * (P.M.n + 1) ≤ size
  wk : P.wk + 8 * (P.M.n + 7) ≤ size
  mo : P.M.mo + 8 * P.M.n ≤ size
  acc4 : P.acc % 4 = 0
  base4 : P.base % 4 = 0
  tbl4 : P.tbl % 4 = 0
  wk4 : P.wk % 4 = 0
  mo4 : P.M.mo % 4 = 0
  tbl_wk : P.tbl + 48 * (P.M.n + 1) ≤ P.wk ∨ P.wk + 8 * (P.M.n + 7) ≤ P.tbl
  mo_tbl : P.M.mo + 8 * P.M.n ≤ P.tbl ∨ P.tbl + 48 * (P.M.n + 1) ≤ P.M.mo
  mo_wk : P.M.mo + 8 * P.M.n ≤ P.wk ∨ P.wk + 8 * (P.M.n + 7) ≤ P.M.mo
  base_tbl : P.base + 8 * P.M.n ≤ P.tbl ∨ P.tbl + 48 * (P.M.n + 1) ≤ P.base
  base_wk : P.base + 8 * P.M.n ≤ P.wk ∨ P.wk + 8 * (P.M.n + 7) ≤ P.base
  acc_tbl : P.acc + 8 * P.M.n ≤ P.tbl ∨ P.tbl + 48 * (P.M.n + 1) ≤ P.acc
  acc_mo : P.acc + 8 * P.M.n ≤ P.M.mo ∨ P.M.mo + 8 * P.M.n ≤ P.acc

/-- The inversion is the modulus's: batches enough for its divsteps to end
(`Divstep.divsteps_modulus`), counts the loop can take, and the constants
`C = 2^(4 B) R³ mod m` and `Cn = m - C`. -/
structure InvOk (P : InvCfg) (m : Nat) : Prop where
  B1 : 1 ≤ P.B
  B15 : 4 * P.B < 2 ^ 15
  C : P.C = 2 ^ (4 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 % m
  Cpos : 0 < P.C
  Cn : P.Cn = m - P.C
  bound : (P.M.n ≤ 4 ∧ 590 ≤ 60 * P.B) ∨ (P.M.n ≤ 5 ∧ 738 ≤ 60 * P.B) ∨ (P.M.n ≤ 6 ∧ 885 ≤ 60 * P.B) ∨
    (P.M.n ≤ 8 ∧ 1180 ≤ 60 * P.B) ∨ (m.log2 < 521 ∧ 1201 ≤ 60 * P.B)

/-- `InvOk` for `InvCfg.ofMod`: its constant nonzero, and its batches for the modulus's words. -/
theorem InvOk.ofMod {M : Impl.Mont.Mod} {acc base tbl wk m : Nat} (hC : 0 < (InvCfg.ofMod M acc base tbl wk m).C)
    (hm : M.n ≤ 8 ∨ m.log2 < 521) : InvOk (InvCfg.ofMod M acc base tbl wk m) m := by
  obtain hB : (M.n ≤ 4 ∧ (InvCfg.ofMod M acc base tbl wk m).B = 10) ∨
      (M.n ≤ 5 ∧ (InvCfg.ofMod M acc base tbl wk m).B = 13) ∨
      (M.n ≤ 6 ∧ (InvCfg.ofMod M acc base tbl wk m).B = 15) ∨
      (M.n ≤ 8 ∧ (InvCfg.ofMod M acc base tbl wk m).B = 20) ∨
      (8 < M.n ∧ (InvCfg.ofMod M acc base tbl wk m).B = 21) := by
    simp only [InvCfg.ofMod]; (repeat' split) <;> omega
  refine ⟨by omega, by omega, rfl, hC, rfl, ?_⟩
  show (M.n ≤ 4 ∧ _) ∨ (M.n ≤ 5 ∧ _) ∨ (M.n ≤ 6 ∧ _) ∨ (M.n ≤ 8 ∧ _) ∨ (_ ∧ _)
  rcases hB with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
  · exact .inl ⟨h, by decide⟩
  · exact .inr (.inl ⟨h, by decide⟩)
  · exact .inr (.inr (.inl ⟨h, by decide⟩))
  · exact .inr (.inr (.inr (.inl ⟨h, by decide⟩)))
  · exact .inr (.inr (.inr (.inr ⟨hm.resolve_left (Nat.not_le.2 h), by decide⟩)))

/-- What the inversion writes: the result, the table, its own working space
and the functions'. -/
def invW (P : InvCfg) : List (Nat × Nat) :=
  [(P.acc, 8 * P.M.n), (P.tbl, 48 * P.L), (P.wk, 8 * (P.M.n + 7)), (Impl.Weierstrass.PPC64LE.Mont.own P.M.n, 64 * P.M.n)]

/-- A call of the inversion modulo `m` leaves `[acc] = [base]^(m - 2)` (in
Montgomery form), keeping the link register at `[sv]`. -/
def InvSound (m : Nat) [NeZero m] : Prop :=
  ∀ {P : InvCfg} {S : Impl.Weierstrass.Mont.Modulus}, S.k = P.M.n → S.m = m → Mont.ModOk P.M.n m →
    InvLay P 8192 → P.acc + 8 * P.M.n ≤ Impl.Weierstrass.PPC64LE.Mont.own P.M.n →
    P.tbl + 48 * P.L ≤ Impl.Weierstrass.PPC64LE.Mont.own P.M.n → 2 < m → UnitMod m (2 ^ (64 * P.M.n)) →
    ∀ {base : Addr} {s : State}, Mont.WsReg s base → Proof.Mont.ModOkW P.M 8192 m s.mem base →
    wordsVal s.mem base P.base P.M.n < m → InvOk P m →
    ∀ {sv : Nat}, sv % 4 = 0 → sv + 8 ≤ 8192 → (∀ w ∈ invW P, sv + 8 ≤ w.1 ∨ w.1 + w.2 ≤ sv) →
    (sv + 8 ≤ P.base ∨ P.base + 8 * P.M.n ≤ sv) → (sv + 8 ≤ P.M.mo ∨ P.M.mo + 8 * P.M.n ≤ sv) →
    WP isa (P.call S sv) s fun s' => Rk powClob s s' ∧ Unch base ((sv, 8) :: invW P) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc P.M.n < m ∧
      toM m (2 ^ (64 * P.M.n)) (wordsVal s'.mem base P.acc P.M.n) =
        toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base P.base P.M.n) ^ (m - 2)

/-- Every prime modulus's inversion is sound (`InvMain.lean`'s `invSound_of_toM`
and `InvArith.lean`'s `invToM_of_prime`). -/
def InvSounds : Prop := ∀ {m : Nat} [NeZero m], IsPrime m → InvSound m

/-- The group law of `C` and the soundness of the inversions, as a value: what a
curve's proofs on PPC64LE take (`Proof/<Curve>/PPC64LE/Law.lean`). -/
structure HasLawInv (C : Spec.Weierstrass.Curve) : Type extends Proof.Weierstrass.HasLaw C where
  inv : InvSounds

end VG.Proof.Weierstrass.PPC64LE
