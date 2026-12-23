module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseStage

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.Inverse (Alloc Root groups layers)
open VG.Proof.MlKem.AArch64 (VChg)

/-- A root supplier packages either static-table loads or hoisted roots, whose loads write `clob`.
Its invariant includes the immutable root storage and the modulus vector. -/
structure RootPlan where
  root : Nat → Root
  clob : List VReg
  value : Nat → Nat → Int
  invariant : State → Prop
  apart : ∀ r∈clob, r∉dataRegs
  stable : ∀ {s t : State}, VChg dataRegs s t → invariant s → invariant t
  load_ok : ∀ i : Fin 7, ∀ {s : State} {rest : List Instr} {Q : State → Prop}, invariant s →
    (∀ t, VChg clob s t → invariant t →
      RootIn t (root i.val).zr (root i.val).br (value i.val) → WP isa (.block rest) t Q) →
    WP isa (.block ((root i.val).load ++ rest)) s Q

def runValues (z : Nat → Nat → Int) (i : Nat) : Nat → Vector (BitVec 128) 8 → Vector (BitVec 128) 8
  | 0,v => v
  | n+1,v => runValues z (i+1) n (stageValues i v (z i))

theorem layers_ok (plan : RootPlan) (n i : Nat) (hin : i+n=7) {A : Alloc} (hA : AllocOk A)
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Vector (BitVec 128) 8}
    (hbank : Bank s A.regs v) (hplan : plan.invariant s)
    (k : ∀ t, VChg (dataRegs++plan.clob) s t → plan.invariant t →
      Bank t ((groups.drop i).foldl Alloc.after A).regs (runValues plan.value i n v) →
      WP isa (.block rest) t Q) :
    WP isa (.block (layers plan.root i A (groups.drop i) ++ rest)) s Q := by
  induction n generalizing i s v A with
  | zero =>
    have hd : groups.drop i=[] := List.drop_eq_nil_of_le (by change 7≤i; omega_using [hin])
    rw [hd] at k ⊢
    exact k s (VChg.refl _ _) hplan hbank
  | succ n ih =>
    have hi : i<7 := by omega_using [hin]
    have hd : groups.drop i=stagePairs ⟨i,hi⟩ :: groups.drop (i+1) := List.drop_eq_getElem_cons hi
    rw [hd] at k ⊢
    simp only [layers,List.append_assoc]
    refine plan.load_ok ⟨i,hi⟩ hplan fun a ha hpa hz => ?_
    have hba : Bank a A.regs v := by
      intro j
      rw [ha.get _ (fun h => plan.apart _ h (hA.mem j))]
      exact hbank j
    refine butterflies_ok _ hA hba hz fun b hc hbb => ?_
    rw [groupValues_stage] at hbb
    refine ih (i+1) (by omega_using [hin]) (hA.after _) hbb (plan.stable hc hpa) fun t ht hpt hbt => ?_
    refine k t (VChg.mono ((ha.trans hc).trans ht) ?_) hpt hbt
    intro r hr
    simp only [List.mem_append] at hr ⊢
    grind only

/-- All seven groups, before their surrounding loads and stores. The theorem retains the exact
representatives, not only residues. -/
theorem run_ok (plan : RootPlan) {A : Alloc} (hA : AllocOk A)
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Vector (BitVec 128) 8}
    (hbank : Bank s A.regs v) (hplan : plan.invariant s)
    (k : ∀ t, VChg (dataRegs++plan.clob) s t → plan.invariant t →
      Bank t A.done.regs (runValues plan.value 0 7 v) → WP isa (.block rest) t Q) :
    WP isa (.block (layers plan.root 0 A groups ++ rest)) s Q :=
  layers_ok plan 7 0 rfl hA hbank hplan k

theorem AllocOk.done {A : Alloc} (h : AllocOk A) : AllocOk A.done := by
  unfold Alloc.done
  generalize groups = gs
  induction gs generalizing A with
  | nil => exact h
  | cons g gs ih => exact ih (h.after g)

end VG.Proof.MlDsa.AArch64.Optimized.Inverse
