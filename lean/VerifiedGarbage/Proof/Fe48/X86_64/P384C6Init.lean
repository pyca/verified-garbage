module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384C6TRun
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Fe48.X86_64.P384C6Chain
import all Init.Data.Nat.Bitwise.Basic

/-!
# P-384's six-base comb: the chain's start

After the table phase, the slot of constants' lane 3 becomes 1 (`setOne`), the first column's entry is looked up
into place 102, and the start's blocks (`initSteps`, `iL`, checked by `i_run`) set the chain's elements `chK`: the
entry `T`, `R4 = (0, 0, 0, 1)` and `R5 = (y, 1, x, x_T)` for `2 P` at the table's scale.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384C6

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384C6 VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64

/-- What the start's blocks write: their slots and the products' spill. -/
def zI : List (Nat × Nat) := [(640, 256), (2752, 256), (3264, 32), (4832, 256), (5344, 256)]

def parI : Par := { parC with zs := zI }

theorem parI_sub : SubZ parI.zs zN := by decide

theorem prodsI : ProdsS parI Spec.P384.p 8 8 U 7 14 0 zN sqrNI mulNI := prodsC parI_sub

theorem parL_I : ParL parI := ⟨by decide +kernel, rfl, fun _ _ => rfl⟩

def iK0 : List EntS := [⟨102, 2, 5, 0⟩, ⟨102, 3, 8, 0⟩, ⟨60, 0, 2, -1⟩, ⟨60, 1, 8, -7⟩, ⟨60, 2, 13, -12⟩, ⟨60, 3, 1, 0⟩, ⟨167, 0, 1, 0⟩, ⟨159, 0, 1, 0⟩]

def iL : List BlkL := [
  lpB ([⟨199, 0, [⟨0, 1, false⟩]⟩, ⟨199, 1, [⟨1, 1, false⟩]⟩, ⟨199, 2, [⟨0, 1, false⟩]⟩, ⟨199, 3, [⟨1, 1, false⟩]⟩, ⟨52, 0, []⟩, ⟨52, 1, []⟩, ⟨52, 2, []⟩, ⟨52, 3, [⟨5, 1, false⟩]⟩] ++ idO4 [(60, 2)] ++ [⟨167, 0, [⟨6, 1, false⟩]⟩, ⟨159, 0, [⟨7, 1, false⟩]⟩]) [102, 60]
    [⟨199, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨52, [[], [], [], [⟨1, 3, 1, false⟩]]⟩],
  lpB ([⟨183, 0, [⟨12, 1, false⟩]⟩, ⟨183, 1, [⟨11, 1, false⟩]⟩, ⟨183, 2, [⟨13, 1, false⟩]⟩, ⟨183, 3, [⟨0, 1, false⟩]⟩, ⟨118, 0, [⟨11, 1, false⟩]⟩, ⟨118, 1, [⟨11, 1, false⟩]⟩, ⟨118, 2, [⟨11, 1, false⟩]⟩, ⟨118, 3, [⟨11, 1, false⟩]⟩] ++ idO4 [(199, 0), (52, 4), (60, 8)]) [167, 60, 159, 199]
    [⟨183, [[⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩]]⟩,
    ⟨118, [[⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩],
  .lin (idO4 [(183, 0), (118, 4), (199, 8), (52, 12), (60, 16)]) 16 16 [],
  .prod false 4832 2752 4832]

def iIds : List Nat := [8]

def iS0 : List (List Tm) := [[⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨4, 1, false⟩], [⟨5, 1, false⟩], [⟨6, 1, false⟩], [⟨7, 1, false⟩]]

def iO : List (Nat × List Tm × List Tm) := [(32, [⟨6, 1, false⟩], [⟨5, 1, false⟩]),
  (33, [⟨5, 1, false⟩], [⟨5, 1, false⟩]),
  (34, [⟨7, 1, false⟩], [⟨5, 1, false⟩]),
  (35, [⟨0, 1, false⟩], [⟨5, 1, false⟩])]

def iK1 : List EntS := [⟨183, 0, 1, 0⟩, ⟨183, 1, 1, 0⟩, ⟨183, 2, 1, 0⟩, ⟨183, 3, 1, 0⟩, ⟨199, 0, 5, 0⟩, ⟨199, 1, 8, 0⟩, ⟨199, 2, 5, 0⟩, ⟨199, 3, 8, 0⟩, ⟨52, 0, 1, 0⟩, ⟨52, 1, 8, 0⟩, ⟨52, 2, 1, 0⟩, ⟨52, 3, 1, 0⟩, ⟨60, 0, 2, -1⟩, ⟨60, 1, 8, -7⟩, ⟨60, 2, 13, -12⟩, ⟨60, 3, 1, 0⟩]

def iS1 : List (List Tm) := [[⟨32, 1, false⟩], [⟨33, 1, false⟩], [⟨34, 1, false⟩], [⟨35, 1, false⟩], [⟨0, 1, false⟩], [⟨1, 1, false⟩], [⟨0, 1, false⟩], [⟨1, 1, false⟩], [], [], [], [⟨5, 1, false⟩], [⟨2, 1, false⟩], [⟨3, 1, false⟩], [⟨4, 1, false⟩], [⟨5, 1, false⟩]]

theorem i_eq : (steps initSteps).inlineAll = seqCL sqrNI mulNI iL := by kernel_rfl

theorem i_run : RunL parI 8 7 14 0 64 zN iK0 iL iK1 := by decide +kernel

theorem i_num : numbered (iL.map BlkL.blk) iIds = true := by decide +kernel

theorem i_sym : symRun iS0 (iL.map BlkL.blk) iIds = iS1 := by decide +kernel

theorem i_obl : oblig iS0 (iL.map BlkL.blk) iIds = iO := by decide +kernel

theorem iO_ok : OkO 8 iO = true := by decide

/-- The start's blocks, run from their inputs' values. -/
theorem init_wp (I : Nat → Fin Spec.P384.p) {s : State} (hc : Ctx parI s) (hk : KOk kFix s)
    (hH : HoldsS U 0 8 s iK0 I) :
    WP isa (steps initSteps).inlineAll s fun t => VsL parI s t ∧ Ctx parI t ∧ KOk kFix t ∧
      HoldsS U 0 8 t iK1 fun i => evF (envO I iO) (iS1.getD i []) := by
  rw [i_eq]
  refine WP.mono (run_okL parL_I (by decide) (by decide) prodsI i_run hc hk (hH.congr (y := fun i =>
      evF (envO I iO) (iS0.getD i [])) fun i hi => ?_) fun _ _ => by
    rw [seqX_sym (envO I iO) (iL.map BlkL.blk) iS0 iIds i_num (by rw [i_obl]; exact envO_ok iO 8 I iO_ok), i_sym])
    fun _ ⟨v, c, k, H⟩ => ⟨v, c, k, H⟩
  have hi' : i < 8 := hi
  rw [show iS0.getD i [] = [⟨i, 1, false⟩] by revert hi'; decide +revert, evF_one, envO_low iO 8 I iO_ok i hi']

end VG.Proof.Fe48.X86_64.P384C6
