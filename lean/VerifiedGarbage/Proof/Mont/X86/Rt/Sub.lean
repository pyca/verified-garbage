module

public import VerifiedGarbage.Proof.Mont.X86.WordOps
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Mont.X86.Rt.Step
public import VerifiedGarbage.Proof.Mont.X86.Rt.Base
public import VerifiedGarbage.Proof.Mont.X86.ArgFar
public import VerifiedGarbage.Proof.Mont.X86.Row
public import VerifiedGarbage.Proof.Mont.X86.Loop
public import VerifiedGarbage.Proof.Mont.X86.OutsZ

/-! # The subtraction of the modulus, in the run-time width multiplication

`subM`'s loop: `[tmp] = [src] - [mo]`, `N` words, the borrow as a mask in
`ecx`, with `ebp`, `esi` and `ebx` at the three numbers and `edi` counting
`4 N` bytes down, as `chainSubW_ok` at fixed offsets.
-/

@[expose] public section

namespace VG.Proof.Mont.X86.Rt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont.X86.Rt VG.Proof.Mont VG.Proof.Mont.X86

/-- `Rt.restore`: the carry flag from the mask in `ecx`, through `edx`. -/
theorem wp_restoreRt {is : List Instr} {s : State} {Q : State → Prop} {c : Bool}
    (hc : s.gpr .ecx = cmask c) (k : ∀ t, Upd s t .edx 0 → t.cf = some c → WP isa (.block is) t Q) :
    WP isa (.block (Rt.restore ++ is)) s Q := by
  refine wp_movS rfl fun s₁ u₁ _ => wp_cmp fun s₂ f₂ c₂ _ => k s₂ ?_ ?_
  · exact ⟨by rw [f₂.gpr, u₁.gpr], fun r h => by rw [f₂.gpr, u₁.other r h], by rw [f₂.mem, u₁.mem],
      by rw [f₂.rd, u₁.rd], by rw [f₂.wr, u₁.wr], by rw [f₂.syms, u₁.syms]⟩
  · rw [c₂, u₁.gpr, u₁.other _ (by decide), hc]
    cases c <;> rfl

/-- What the subtraction's loop changes. -/
abbrev clob7 : List Reg := [.eax, .ebx, .ecx, .edx, .ebp, .esi, .edi]

end VG.Proof.Mont.X86.Rt
