module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.JacMixedTiming
import VerifiedGarbage.Proof.Weierstrass.AArch64.JacMixedAddB
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.AddTiming
import VerifiedGarbage.Proof.Weierstrass.AArch64.JacMixedAdd
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Add
import VerifiedGarbage.Proof.Weierstrass.JacMul

/-! Public-data mixed addition with called kernels retains a common field environment. -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass
open VG.Impl.Weierstrass.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64

theorem jacMixedAddB_relCT {K : WinCfg} {base : Addr} {size m : Nat} [NeZero m]
    {Sl : Nat → Prop} (hL : Lay K.M size Sl) (hAl : Aligned K.M Sl)
    (hm : UnitMod m (2^(64*K.M.n))) {p q o : Pt} (hA : RcbApart K.S p q o)
    (hSl : ∀ x∈rcbW K.S o ++ rcbR K.S p q, Sl x)
    (hLow : Low K.M (rcbW K.S o ++ rcbR K.S p q))
    {V : List Nat} {E : Nat → Fin m} (hV : ∀ x∈rcbR K.S p q, x∈V)
    (hOne : K.one<m) {F : WinCfg.LinFns} (hc : JacMixedChecks K F p q o)
    {dbl : Prog isa} {L : List Nat} (hLV : ∀ x ∈ L, x ∈ [o.x,o.y,o.z]++V)
    (hd : ∀ E, RelCT isa (FieldPair K.M base size m Sl L E) dbl
      (fun s t => ∃ E', FieldPair K.M base size m Sl L E' s t)) :
    RelCT isa (FieldPair K.M base size m Sl V E) (Jacobian.jacMixedAdd K F dbl p q o)
      (fun s t => ∃ E', FieldPair K.M base size m Sl L E' s t) := by
  have os : ∀ x∈[o.x,o.y,o.z], Sl x := by
    intro x hx; apply hSl x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [rcbW]
  have pv : ∀ x∈[p.x,p.y,p.z], x∈V := by
    intro x hx; apply hV x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [rcbR]
  have qv : ∀ x∈[q.x,q.y,q.z], x∈V := by
    intro x hx; apply hV x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [rcbR]
  rw [Jacobian.jacMixedAdd]
  apply fieldBranch_relCT hL hAl hm (pv _ (by simp)) (hc.zero _ (by simp))
  · intro _
    exact (copyPoint_relCT hL hAl os qv hc.copyQ).mono (fun _ _ h => h) (fun _ _ h => ⟨_,h.sub hLV⟩)
  · intro _
    have hi : RelCT isa (FieldPair K.M base size m Sl V E)
        (.block (copy K.M.n K.S.t2 p.x ++ copy K.M.n K.S.t4 p.y))
        (FieldPair K.M base size m Sl (K.S.t4::K.S.t2::V) (jacMixedInit K.S p E)) := by
      apply fieldWP_relCT hc.init
      intro s hs
      exact WP.mono (jacMixedInit_ok hL hAl hSl hs hV) fun _ ⟨hk,it⟩ => ⟨it,hk.sp⟩
    apply RelCT.seq hi
    have hh : RelCT isa (FieldPair K.M base size m Sl (K.S.t4::K.S.t2::V) (jacMixedInit K.S p E)) (WinCfg.linProg (some F) K.M (jacMixedHead K.S p q) .v28 0)
        (FieldPair K.M base size m Sl (validAfter (jacMixedHead K.S p q) (K.S.t4::K.S.t2::V)) (runOps (jacMixedHead K.S p q) (jacMixedInit K.S p E))) := by
      apply fieldWP_relCT hc.head
      intro s hi
      exact WP.mono (jacMixedHeadB_ok hL hAl hm hA hSl hLow hi hV hc.lin.1) fun _ ⟨hk,it,_,_⟩ => ⟨it,hk.sp⟩
    apply RelCT.seq hh
    have oldV : ∀ x∈V, x∈validAfter (jacMixedHead K.S p q) (K.S.t4::K.S.t2::V) :=
      fun x hx => (mem_validAfter _ _).mpr (Or.inl (by simp [hx]))
    have subV : ∀ x∈[o.x,o.y,o.z]++V, x∈[o.x,o.y,o.z]++validAfter (jacMixedHead K.S p q) (K.S.t4::K.S.t2::V) := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (oldV x hx)
    apply fieldBranch_relCT hL hAl hm (a:=K.S.t3) (by
      rw [mem_validAfter]; right; simp [jacMixedHead,FOp.out]) (hc.zero _ (by simp))
    · intro _
      apply fieldBranch_relCT hL hAl hm (a:=K.S.t5) (by
        rw [mem_validAfter]; right; simp [jacMixedHead,FOp.out]) (hc.zero _ (by simp))
      · intro _
        refine RelCT.seq ((copyPoint_relCT hL hAl os (fun x hx => oldV x (pv x hx)) hc.copyP).mono
          (fun _ _ h => h) (fun _ _ h => (h.sub subV).sub hLV)) (hd _)
      · intro _
        exact (infinity_relCT hL hAl os hOne hc.infinity).mono
          (fun _ _ h => h) (fun _ _ h => ⟨_,(h.sub subV).sub hLV⟩)
    · intro _
      have ht : RelCT isa
          (FieldPair K.M base size m Sl (validAfter (jacMixedHead K.S p q) (K.S.t4::K.S.t2::V)) (runOps (jacMixedHead K.S p q) (jacMixedInit K.S p E)))
          (WinCfg.linProg (some F) K.M (jacMixedTail K.S p q o) .v28 0)
          (FieldPair K.M base size m Sl ([o.x,o.y,o.z]++V)
            (runOps (jacMixedHead K.S p q ++ jacMixedTail K.S p q o) (jacMixedInit K.S p E))) := by
        apply fieldWP_relCT hc.tail
        intro s hi
        exact WP.mono (jacMixedTailB_ok hL hAl hm hA hSl hLow hi hV hc.lin.2) fun _ ⟨hk,it,_⟩ => ⟨it,hk.sp⟩
      exact ht.mono (fun _ _ h => h) (fun _ _ h => ⟨_,h.sub hLV⟩)

end VG.Proof.Weierstrass.AArch64
