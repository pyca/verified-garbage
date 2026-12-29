module

import VerifiedGarbage.Proof.Modes.LocalBlock
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Spec.Cast5.Contract
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Impl.Cast5.AArch64.TblKey
import VerifiedGarbage.Proof.Cast5.AArch64.TblKey
import VerifiedGarbage.Proof.Cast5.AArch64.TblLit
import VerifiedGarbage.Proof.Cast5.ModeScratch
import VerifiedGarbage.Proof.Framework.Offset

/-!
# CAST5's key expansion on AArch64, without secret residue

The postcondition of `vg_cast5_expand_key` reads the memory on return only
within `schedule` (`Scrub.ScrubAllOk`, as x86-64's
`Proof/Cast5/X86_64/Scrub.lean` proves it): the code, which has no frames,
returns with every register it may leave secret cleared (`scrubAll 0`,
the function as emitted).
-/

@[expose] public section

namespace VG.Proof.Cast5.AArch64.Scrub

open VG.AArch64 VG.AArch64.Scrub

/-- The memory agrees on the `n` bytes at `p`, from its agreeing on a
region of at least `n` bytes there. -/
theorem agree_of {m₁ m₂ : Mem} {p : Addr} {L n : Nat} (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a)
    (hn : n ≤ L) : ∀ i < n, m₂ (p + BitVec.ofNat 64 i) = m₁ (p + BitVec.ofNat 64 i) := by
  intro i hi
  refine (h _ ?_).symm
  by_cases hw : i < 2 ^ 64
  · exact VG.Offset.contains_base _ (by omega_using [hn, hi]) hw
  · simp only [Region.Contains]
    have := (p + BitVec.ofNat 64 i - p).isLt
    omega_using [hn, hi, hw]

theorem expandKeyOk :
    ScrubAllOk (Spec.Cast5.expandKeyContract abi) 0 (Spec.Cast5.expandKeySig.retBits abi.ptrBits) :=
  scrubAllOk_regs0 (sig := Spec.Cast5.expandKeySig) (Nat.le_of_ble_eq_true rfl) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [_, _, sch, _], _ =>
      simp only [Spec.Cast5.expandKeySig, Sig.bufs, List.mem_cons, forall_eq_or_imp] at hb
      show Spec.Cast5.scheduleAt m₂ sch = _
      rw [Proof.Cast5.scheduleAt_congr (agree_of hb.2.1 (by decide))]
      exact h

/-- `vg_cast5_expand_key`, cleanup included, before its frame
(`Impl.Cast5.AArch64.Tbl.Fn.expandKey.body`): it meets its contract in constant
time and returns without secret residue. What the cleanup needs of the code
(`Scrub.scrubSide`) is evaluated here, by the kernel. -/
theorem expandKey.body :
    VerifiedScrubbed target Impl.Cast5.AArch64.Tbl.Fn.expandKey.body (Spec.Cast5.expandKeyContract abi) 0 :=
  verifiedScrubbedAll (api := Spec.Cast5.expandKeyApi)
    { code := Impl.Cast5.AArch64.Tbl.expandKey, verified := Proof.Cast5.AArch64.Tbl.expandKey_verified } _
    expandKeyOk (by dsimp only; lit_decide)

/-- `vg_cast5_expand_key` as emitted, in its frame. -/
theorem expandKey :
    VerifiedScrubbed target Impl.Cast5.AArch64.Tbl.Fn.expandKey (Spec.Cast5.expandKeyContract abi (0 + 16 * 1 + 16)) 0 :=
  framed_recorded (d := 1) .abi .abi (Proof.Modes.cast5ExpandKey_local _) expandKey.body
    (recordable_scrubAll (by lit_decide) fun _ => tablesCall_of_noIcall (by lit_decide)) (by decide)
    (sat_regsOf [0, 16, 0, 0] (by decide) (by decide) (by decide +kernel) (show Spec.Cast5.validKey _ by unfold Spec.Cast5.validKey; decide +kernel))

end VG.Proof.Cast5.AArch64.Scrub
