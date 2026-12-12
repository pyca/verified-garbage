module

-- separate module: the `a = -3` XYZZ doubling in place on any target's slots, which each target's comb proof
-- for such a curve uses (one target's module never imports another's).

public import VerifiedGarbage.Impl.Weierstrass.XyzzM3IP
public import VerifiedGarbage.Proof.Weierstrass.Xyzz
public import VerifiedGarbage.Proof.Weierstrass.Env

/-!
# The XYZZ doubling for `a = -3`, in place

What `dblZM3IP` (`Impl/Weierstrass/XyzzM3IP.lean`) computes on distinct
slots: `dblZF`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open VG.Impl.Weierstrass

/-- The doubling in place: `dblZF` of the slots' values. -/
theorem dblZM3IP_run {R : Type _} [Lean.Grind.CommRing R] (S : RcbSlots) (p : Pt) (zzz : Nat) (E : Nat → R)
    (hd : [S.t0, S.t1, S.t2, S.t3, S.t4, p.x, p.y, p.z, zzz].Nodup) :
    (runOps (dblZM3IP S p zzz) E p.x, runOps (dblZM3IP S p zzz) E p.y, runOps (dblZM3IP S p zzz) E p.z,
      runOps (dblZM3IP S p zzz) E zzz) = dblZF (E p.x) (E p.y) (E p.z) (E zzz) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hd
  obtain ⟨⟨h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8⟩, ⟨h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8⟩, ⟨h2_3, h2_4, h2_5, h2_6, h2_7, h2_8⟩, ⟨h3_4, h3_5, h3_6, h3_7, h3_8⟩, ⟨h4_5, h4_6, h4_7, h4_8⟩, ⟨h5_6, h5_7, h5_8⟩, ⟨h6_7, h6_8⟩, h7_8⟩ := hd
  have g0_1 := Ne.symm h0_1
  have g0_2 := Ne.symm h0_2
  have g0_3 := Ne.symm h0_3
  have g0_4 := Ne.symm h0_4
  have g0_5 := Ne.symm h0_5
  have g0_6 := Ne.symm h0_6
  have g0_7 := Ne.symm h0_7
  have g0_8 := Ne.symm h0_8
  have g1_2 := Ne.symm h1_2
  have g1_3 := Ne.symm h1_3
  have g1_4 := Ne.symm h1_4
  have g1_5 := Ne.symm h1_5
  have g1_6 := Ne.symm h1_6
  have g1_7 := Ne.symm h1_7
  have g1_8 := Ne.symm h1_8
  have g2_3 := Ne.symm h2_3
  have g2_4 := Ne.symm h2_4
  have g2_5 := Ne.symm h2_5
  have g2_6 := Ne.symm h2_6
  have g2_7 := Ne.symm h2_7
  have g2_8 := Ne.symm h2_8
  have g3_4 := Ne.symm h3_4
  have g3_5 := Ne.symm h3_5
  have g3_6 := Ne.symm h3_6
  have g3_7 := Ne.symm h3_7
  have g3_8 := Ne.symm h3_8
  have g4_5 := Ne.symm h4_5
  have g4_6 := Ne.symm h4_6
  have g4_7 := Ne.symm h4_7
  have g4_8 := Ne.symm h4_8
  have g5_6 := Ne.symm h5_6
  have g5_7 := Ne.symm h5_7
  have g5_8 := Ne.symm h5_8
  have g6_7 := Ne.symm h6_7
  have g6_8 := Ne.symm h6_8
  have g7_8 := Ne.symm h7_8
  simp only [dblZM3IP, dblZF, runOps, List.foldl, FOp.run, Fun.update_apply, *, ↓reduceIte]

end VG.Proof.Weierstrass
