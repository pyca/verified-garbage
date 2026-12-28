module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521HalfData
public import VerifiedGarbage.Proof.Fe48.X86_64.P521TreeComb

-- separate module: its kernel checks of the halves' element lists build alongside `P521Comb8Front`, which `P521Comb8Mid` also imports

/-!
# The P-521 comb of eight lanes: the halves' elements where the code meets lookups

Where the halves' elements are at their start (`hK0`) and where the late leaves join them (`hK3`, `hK5`), and that the
elements kept across a lookup are in slots it does not write. Checked by the kernel.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Comb8

open VG.Proof.Fe48.X86_64
open VG.Proof.Fe48.X86_64.P521Half
open VG.Proof.Fe48.X86_64.P521.HComb (cB)

/-- Leaf `i`'s slot in a half. -/
def leafSlot (i : Nat) : Nat := if i < 2 then 84 + 22 * i else 206 + 22 * (i - 2)

theorem hK0_len : hK0.length = 76 ∧ hS0.length = 76 := by decide +kernel

theorem hK0_leaf : ∀ e < 72, hK0.getD e .zero =
      ⟨leafSlot (e / 8) + 11 * (e / 4 % 2), e % 4, 16777216, if e / 4 % 2 = 0 then 0 else 16777216⟩ ∧
    hS0.getD e [] = [⟨e, 1, false⟩] := by decide +kernel

theorem hK0_const : ∀ k < 4, hK0.getD (72 + k) .zero = ⟨169, k, (cB k).1, (cB k).2⟩ ∧
    hS0.getD (72 + k) [] = [⟨88 + k, 1, false⟩] := by decide +kernel

/-- Leaf `9 + r`'s elements, at slot `b`. -/
def lateK (b : Nat) : List EntS :=
  (List.range 8).map fun e => ⟨b + 11 * (e / 4), e % 4, 16777216, if e / 4 = 0 then 0 else 16777216⟩
def lateS (a : Nat) : List (List Tm) := (List.range 8).map fun e => [⟨a + e, 1, false⟩]

theorem hK3_eq : hK3 = hE2 ++ lateK 206 ∧ hS3 = hT2 ++ lateS 72 ∧ hE2.length = hT2.length := by decide +kernel
theorem hK5_eq : hK5 = hE4 ++ lateK 393 ∧ hS5 = hT4 ++ lateS 80 ∧ hE4.length = hT4.length := by decide +kernel

/-- An element in a slot apart from the parts `W` of a half. -/
def KeptIn (W : List (Nat × Nat)) (e : EntS) : Bool :=
  decide (32 ≤ e.b) && decide (e.k < 4) && decide (32 * (e.b - 32) + 352 ≤ 12288) &&
    W.all fun w => decide (32 * (e.b - 32) + 352 ≤ w.1) || decide (w.1 + w.2 ≤ 32 * (e.b - 32))

theorem hE2_kept : hE2.all (KeptIn [(1440, 96), (3616, 288), (5568, 704)]) = true := by decide +kernel
theorem hE4_kept : hE4.all (KeptIn [(1440, 96), (3616, 288), (11552, 704)]) = true := by decide +kernel

end VG.Proof.Fe48.X86_64.P521Comb8
