module

-- separate module: the XYZZ formulas in place on any target's slots, which each target's comb proof uses (one
-- target's module never imports another's).

public import VerifiedGarbage.Impl.Weierstrass.XyzzIP
public import VerifiedGarbage.Proof.Weierstrass.XyzzAny
public import VerifiedGarbage.Proof.Weierstrass.Env

/-!
# XYZZ formulas in place

What `maddZIP`, `dblZAIP` and `ztohIP` (`Impl/Weierstrass/XyzzIP.lean`)
compute on distinct slots: `maddZF`, `dblZFA` and `(X ZZZ, Y ZZ, ZZ ZZZ)`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open VG.Impl.Weierstrass

/-- The mixed addition in place: `maddZF` of the slots' values. -/
theorem maddZIP_run {R : Type _} [Lean.Grind.CommRing R] (S : RcbSlots) (p q : Pt) (zzz : Nat) (E : Nat → R)
   
    (hd : [S.t0, S.t1, S.t2, S.t3, S.t4, p.x, p.y, p.z, q.x, q.y, zzz].Nodup) :
    (runOps (maddZIP S p q zzz) E p.x, runOps (maddZIP S p q zzz) E p.y, runOps (maddZIP S p q zzz) E p.z, runOps (maddZIP S p q zzz) E zzz) =
      maddZF (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) (E zzz) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hd
  obtain ⟨⟨h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10⟩, ⟨h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10⟩, ⟨h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h2_10⟩, ⟨h3_4, h3_5, h3_6, h3_7, h3_8, h3_9, h3_10⟩, ⟨h4_5, h4_6, h4_7, h4_8, h4_9, h4_10⟩, ⟨h5_6, h5_7, h5_8, h5_9, h5_10⟩, ⟨h6_7, h6_8, h6_9, h6_10⟩, ⟨h7_8, h7_9, h7_10⟩, ⟨h8_9, h8_10⟩, h9_10⟩ := hd
  have g0_1 := Ne.symm h0_1
  have g0_2 := Ne.symm h0_2
  have g0_3 := Ne.symm h0_3
  have g0_4 := Ne.symm h0_4
  have g0_5 := Ne.symm h0_5
  have g0_6 := Ne.symm h0_6
  have g0_7 := Ne.symm h0_7
  have g0_8 := Ne.symm h0_8
  have g0_9 := Ne.symm h0_9
  have g0_10 := Ne.symm h0_10
  have g1_2 := Ne.symm h1_2
  have g1_3 := Ne.symm h1_3
  have g1_4 := Ne.symm h1_4
  have g1_5 := Ne.symm h1_5
  have g1_6 := Ne.symm h1_6
  have g1_7 := Ne.symm h1_7
  have g1_8 := Ne.symm h1_8
  have g1_9 := Ne.symm h1_9
  have g1_10 := Ne.symm h1_10
  have g2_3 := Ne.symm h2_3
  have g2_4 := Ne.symm h2_4
  have g2_5 := Ne.symm h2_5
  have g2_6 := Ne.symm h2_6
  have g2_7 := Ne.symm h2_7
  have g2_8 := Ne.symm h2_8
  have g2_9 := Ne.symm h2_9
  have g2_10 := Ne.symm h2_10
  have g3_4 := Ne.symm h3_4
  have g3_5 := Ne.symm h3_5
  have g3_6 := Ne.symm h3_6
  have g3_7 := Ne.symm h3_7
  have g3_8 := Ne.symm h3_8
  have g3_9 := Ne.symm h3_9
  have g3_10 := Ne.symm h3_10
  have g4_5 := Ne.symm h4_5
  have g4_6 := Ne.symm h4_6
  have g4_7 := Ne.symm h4_7
  have g4_8 := Ne.symm h4_8
  have g4_9 := Ne.symm h4_9
  have g4_10 := Ne.symm h4_10
  have g5_6 := Ne.symm h5_6
  have g5_7 := Ne.symm h5_7
  have g5_8 := Ne.symm h5_8
  have g5_9 := Ne.symm h5_9
  have g5_10 := Ne.symm h5_10
  have g6_7 := Ne.symm h6_7
  have g6_8 := Ne.symm h6_8
  have g6_9 := Ne.symm h6_9
  have g6_10 := Ne.symm h6_10
  have g7_8 := Ne.symm h7_8
  have g7_9 := Ne.symm h7_9
  have g7_10 := Ne.symm h7_10
  have g8_9 := Ne.symm h8_9
  have g8_10 := Ne.symm h8_10
  have g9_10 := Ne.symm h9_10
  simp only [maddZIP, maddZF, runOps, List.foldl, FOp.run, Fun.update_apply, *, ↓reduceIte]

/-- The doubling in place: `dblZFA` of the slots' values. -/
theorem dblZAIP_run {R : Type _} [Lean.Grind.CommRing R] (S : RcbSlots) (p : Pt) (zzz : Nat) (E : Nat → R)
   
    (hd : [S.t0, S.t1, S.t2, S.t3, S.t4, S.t5, S.a, p.x, p.y, p.z, zzz].Nodup) :
    (runOps (dblZAIP S p zzz) E p.x, runOps (dblZAIP S p zzz) E p.y, runOps (dblZAIP S p zzz) E p.z, runOps (dblZAIP S p zzz) E zzz) =
      dblZFA (E S.a) (E p.x) (E p.y) (E p.z) (E zzz) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hd
  obtain ⟨⟨h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10⟩, ⟨h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10⟩, ⟨h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h2_10⟩, ⟨h3_4, h3_5, h3_6, h3_7, h3_8, h3_9, h3_10⟩, ⟨h4_5, h4_6, h4_7, h4_8, h4_9, h4_10⟩, ⟨h5_6, h5_7, h5_8, h5_9, h5_10⟩, ⟨h6_7, h6_8, h6_9, h6_10⟩, ⟨h7_8, h7_9, h7_10⟩, ⟨h8_9, h8_10⟩, h9_10⟩ := hd
  have g0_1 := Ne.symm h0_1
  have g0_2 := Ne.symm h0_2
  have g0_3 := Ne.symm h0_3
  have g0_4 := Ne.symm h0_4
  have g0_5 := Ne.symm h0_5
  have g0_6 := Ne.symm h0_6
  have g0_7 := Ne.symm h0_7
  have g0_8 := Ne.symm h0_8
  have g0_9 := Ne.symm h0_9
  have g0_10 := Ne.symm h0_10
  have g1_2 := Ne.symm h1_2
  have g1_3 := Ne.symm h1_3
  have g1_4 := Ne.symm h1_4
  have g1_5 := Ne.symm h1_5
  have g1_6 := Ne.symm h1_6
  have g1_7 := Ne.symm h1_7
  have g1_8 := Ne.symm h1_8
  have g1_9 := Ne.symm h1_9
  have g1_10 := Ne.symm h1_10
  have g2_3 := Ne.symm h2_3
  have g2_4 := Ne.symm h2_4
  have g2_5 := Ne.symm h2_5
  have g2_6 := Ne.symm h2_6
  have g2_7 := Ne.symm h2_7
  have g2_8 := Ne.symm h2_8
  have g2_9 := Ne.symm h2_9
  have g2_10 := Ne.symm h2_10
  have g3_4 := Ne.symm h3_4
  have g3_5 := Ne.symm h3_5
  have g3_6 := Ne.symm h3_6
  have g3_7 := Ne.symm h3_7
  have g3_8 := Ne.symm h3_8
  have g3_9 := Ne.symm h3_9
  have g3_10 := Ne.symm h3_10
  have g4_5 := Ne.symm h4_5
  have g4_6 := Ne.symm h4_6
  have g4_7 := Ne.symm h4_7
  have g4_8 := Ne.symm h4_8
  have g4_9 := Ne.symm h4_9
  have g4_10 := Ne.symm h4_10
  have g5_6 := Ne.symm h5_6
  have g5_7 := Ne.symm h5_7
  have g5_8 := Ne.symm h5_8
  have g5_9 := Ne.symm h5_9
  have g5_10 := Ne.symm h5_10
  have g6_7 := Ne.symm h6_7
  have g6_8 := Ne.symm h6_8
  have g6_9 := Ne.symm h6_9
  have g6_10 := Ne.symm h6_10
  have g7_8 := Ne.symm h7_8
  have g7_9 := Ne.symm h7_9
  have g7_10 := Ne.symm h7_10
  have g8_9 := Ne.symm h8_9
  have g8_10 := Ne.symm h8_10
  have g9_10 := Ne.symm h9_10
  simp only [dblZAIP, dblZFA, runOps, List.foldl, FOp.run, Fun.update_apply, *, ↓reduceIte]

/-- The conversion in place. -/
theorem ztohIP_run {R : Type _} [Lean.Grind.CommRing R] (p : Pt) (zzz : Nat) (E : Nat → R)
   
    (hd : [p.x, p.y, p.z, zzz].Nodup) :
    (runOps (ztohIP p zzz) E p.x, runOps (ztohIP p zzz) E p.y, runOps (ztohIP p zzz) E p.z) =
      (E p.x * E zzz, E p.y * E p.z, E p.z * E zzz) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hd
  obtain ⟨⟨h0_1, h0_2, h0_3⟩, ⟨h1_2, h1_3⟩, h2_3⟩ := hd
  have g0_1 := Ne.symm h0_1
  have g0_2 := Ne.symm h0_2
  have g0_3 := Ne.symm h0_3
  have g1_2 := Ne.symm h1_2
  have g1_3 := Ne.symm h1_3
  have g2_3 := Ne.symm h2_3
  simp only [ztohIP, runOps, List.foldl, FOp.run, Fun.update_apply, *, ↓reduceIte]

end VG.Proof.Weierstrass
