module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384ChainLoop
public import VerifiedGarbage.Proof.Fe48.X86_64.P384ChainRun
public import VerifiedGarbage.Proof.Fe48.X86_64.P384GroupRun

/-!
# P-384 on x86-64 with AVX512_IFMA: the chain, run

Between windows the chain holds `kR`: a window's elements (`wK0`) and the other lanes of the group's results. A
column copied to lane 3 (`cpCol`) is a linear block, checked (`cp_run0`, …).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384ChainLoop

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N VG.Proof.Fe48.X86_64.P384Chain
open VG.Impl.Fe48.X86_64.P384ChainLoop VG.Impl.Fe48.X86_64
open VG.Proof.Fe48.X86_64.P384Group (parG)

/-- What the chain holds between windows: a window's elements, then lanes 0–2 of the group's results. -/
def kR : List EntS := wK0 ++ [⟨68, 0, 3, 0⟩, ⟨68, 1, 3, 0⟩, ⟨68, 2, 3, 0⟩, ⟨84, 0, 2, 0⟩, ⟨84, 1, 2, 0⟩, ⟨84, 2, 2, 0⟩,
  ⟨92, 0, 1, 0⟩, ⟨92, 1, 1, 0⟩, ⟨92, 2, 1, 0⟩]

/-- The copy's outputs: each element of `kR` itself, but lane 3 of the group's results from lane `l`. -/
def cpO (l : Nat) : List Out :=
  (List.range 24).map fun i =>
    let e := kR.getD i .zero
    ⟨e.b, e.k, [⟨if i = 4 ∨ i = 5 ∨ i = 6 then 15 + 3 * (i - 4) + l else i, 1, false⟩]⟩

theorem cp_run0 : RunS parG 8 8 7 14 0 16 zN kR [.lin (cpO 0) (cpCol 0)] kR := by decide +kernel
theorem cp_run1 : RunS parG 8 8 7 14 0 16 zN kR [.lin (cpO 1) (cpCol 1)] kR := by decide +kernel
theorem cp_run2 : RunS parG 8 8 7 14 0 16 zN kR [.lin (cpO 2) (cpCol 2)] kR := by decide +kernel

end VG.Proof.Fe48.X86_64.P384ChainLoop
