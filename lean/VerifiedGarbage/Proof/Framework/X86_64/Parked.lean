module

public import VerifiedGarbage.Impl.Aes.X86_64.Sbox
public import VerifiedGarbage.Proof.Framework.X86_64.XmmKeep
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Interleave
public import VerifiedGarbage.Proof.Framework.Block

/-!
# A register kept in an `xmm` register around code that writes it

`WP.parked`: `Impl.Aes.X86_64.parked x r c` does what `c` does, and leaves `r` as it was.
-/

@[expose] public section

namespace VG.X86_64

open VG.Impl.Aes.X86_64 (parked)

/-- The state in which the code between starts. -/
def parkState (x : XReg) (r : Reg) (s : State) : State := s.setXmm x ((0 : BitVec 64) ++ s.gpr r)

theorem WP.parked {x : XReg} {r : Reg} {c : Prog isa} (hc : keepsXCode x c = true) {s : State} {Q : State → Prop}
    (h : WP isa c (parkState x r s) Q) :
    WP isa (parked x r c) s fun t => ∃ u, Q u ∧ t = u.setReg r (s.gpr r) := by
  refine WP.seq (WP.of_runBlock ⟨parkState x r s, rfl, WP.seq (WP.mono (WP.xKeep hc h) fun u ⟨q, hx⟩ => ?_)⟩)
  refine WP.of_runBlock ⟨u.setReg r ((u.xmm x).extractLsb' 0 64), rfl, u, q, ?_⟩
  rw [hx, parkState, RegUpd.xmm_setXmm_self, BitVec.extractLsb'_append_eq_right]

/-- `WP.parked`, for straight-line code. -/
theorem runBlock_parked {x : XReg} {r : Reg} {is : List Instr} (hc : is.all (keepsXI x) = true) {s u : State}
    (h : runBlock isa is (parkState x r s) = some u) :
    runBlock isa (([.xop (.movq x r)] : List Instr) ++ is ++ ([.movqR r x] : List Instr)) s = some (u.setReg r (s.gpr r)) := by
  obtain ⟨_, _, _, hu, hx⟩ := WP.xKeep (c := .block is) (Q := (· = u)) hc (WP.of_runBlock ⟨u, h, rfl⟩)
  rw [Interleave.runBlock_append, Interleave.runBlock_append, show runBlock isa [Instr.xop (.movq x r)] s = some (parkState x r s) from rfl,
    Option.bind_some, h, Option.bind_some]
  rw [hu] at hx
  show some (u.setReg r ((u.xmm x).extractLsb' 0 64)) = _
  rw [hx, parkState, RegUpd.xmm_setXmm_self, BitVec.extractLsb'_append_eq_right]

end VG.X86_64
