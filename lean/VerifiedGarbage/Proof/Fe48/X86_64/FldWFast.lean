module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldFast
public import VerifiedGarbage.Proof.Fe48.X86_64.FldW

/-! # Programs of blocks over 11 limbs, checked faster

`RunW` (`FldW.lean`) by the checks of `FldFast.lean`. -/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64.P521K (stR11)

/-- A block of `BlkW`: `nx` of the elements after it, if it is right. -/
noncomputable def stepFW (P : Par) (Ya Yb Yc Yo : Int) (X : Nat) (zs : List (Nat × Nat)) (K : List EntS) (nx : List EntS → Bool)
    (b : BlkW) : Bool :=
  BlkW.rec (motive := fun _ => Bool)
    (fun o m6 m7 is => bif linFK P (kmL m6 m7) 11 X K o is then kF (outKS K o) nx else false)
    (fun o m6 m7 body => bif body.all (safeI .r11) then bif linFK P (kmL m6 m7) 11 X K o (unrollN 11 body) then kF (outKS K o) nx else false else false)
    (fun k a b o => bif (bif Nat.beq a 0 then true else linF P 11 X K (ldOutsW k.c K) (ldRW k.sq a b)) then
      kF (prodK1W k a K) fun K1 =>
        bif argsF P.al 11 11 (fun i hi lo => bif decide (hi ≤ bif Nat.blt i 4 then k.ya Ya Yc else k.yb Yb Yc) then leX lo 0 else false) zs k.c K1 then
          kF (oneW Yo ++ K1.drop k.c) fun K2 =>
            bif Nat.beq o 0 then nx K2 else
              bif linF P 11 X K2 (stOuts (o / 32 + 32) K2) (stR11.map (rbI (o : Int))) then kF (outKS K2 (stOuts (o / 32 + 32) K2)) nx else false
        else false else false) b

/-- Whether the blocks can run from `K`, and give `K'`. -/
noncomputable def seqFW (P : Par) (Ya Yb Yc Yo : Int) (X : Nat) (zs : List (Nat × Nat)) (K' : List EntS) (l : List BlkW) :
    List EntS → Bool :=
  List.rec (motive := fun _ => List EntS → Bool) (fun K => decide (LeKS K K')) (fun b _ ih K => stepFW P Ya Yb Yc Yo X zs K ih b) l

theorem stepFW_ok {P : Par} (hal : P.al < 32) {Ya Yb Yc Yo : Int} {X : Nat} {zs : List (Nat × Nat)} {K : List EntS}
    {nx : List EntS → Bool} : ∀ {b : BlkW}, stepFW P Ya Yb Yc Yo X zs K nx b = true → b.Ok P Ya Yb Yc Yo X zs K ∧ nx (b.ents Yo K) = true
  | .lin o m6 m7 is, h => by
    obtain ⟨h1, h⟩ := bif_true (show (bif linFK P (kmL m6 m7) 11 X K o is then kF (outKS K o) nx else false) = true from h)
    exact ⟨linFK_ok hal h1, (kF_eq _ _).symm.trans h⟩
  | .loop o m6 m7 body, h => by
    obtain ⟨h0, h⟩ := bif_true (show (bif body.all (safeI .r11) then _ else false) = true from h)
    obtain ⟨h1, h⟩ := bif_true h
    exact ⟨⟨h0, linFK_ok hal h1⟩, (kF_eq _ _).symm.trans h⟩
  | .prod k a b o, h => by
    obtain ⟨h1, h⟩ := bif_true (show (bif (bif Nat.beq a 0 then true else linF P 11 X K (ldOutsW k.c K) (ldRW k.sq a b)) then _ else false) = true from h)
    rw [kF_eq] at h
    obtain ⟨h2, h⟩ := bif_true h
    rw [kF_eq] at h
    replace h : (bif Nat.beq o 0 then nx (prodK2W Yo k a K) else bif linF P 11 X (prodK2W Yo k a K) (stOuts (o / 32 + 32) (prodK2W Yo k a K))
      (stR11.map (rbI (o : Int))) then kF (outKS (prodK2W Yo k a K) (stOuts (o / 32 + 32) (prodK2W Yo k a K))) nx else false) = true := h
    have hl : a ≠ 0 → linChkS P 11 X K (ldOutsW k.c K) (ldRW k.sq a b) = some () := fun ha => by
      rw [show Nat.beq a 0 = false from Bool.eq_false_iff.mpr fun h => ha (Nat.beq_eq.mp h)] at h1
      exact linF_ok hal h1
    obtain ⟨a1, a2, a3⟩ := argsF_ok h2
    have hA : ArgsW P.al 11 11 (k.ya Ya Yc) (k.yb Yb Yc) zs k.c (prodK1W k a K) := ⟨a1, fun i hi => by
      obtain ⟨e1, e2, e3⟩ := a2 i hi
      obtain ⟨e3, e4⟩ := bif_true e3
      refine ⟨e1, e2, Int.le_trans (of_decide_eq_true e3) (Int.le_of_eq ?_), leX_ok e4⟩
      by_cases h4 : i < 4
      · rw [Nat.blt_eq.mpr h4, ite_eq_left h4]; rfl
      · rw [show Nat.blt i 4 = false from Bool.eq_false_iff.mpr fun h => h4 (Nat.blt_eq.mp h), ite_eq_right h4]; rfl, a3⟩
    show ((a ≠ 0 → _) ∧ _ ∧ (o ≠ 0 → _)) ∧ nx (if o = 0 then _ else _) = true
    by_cases ho : o = 0
    · rw [Nat.beq_eq.mpr ho] at h
      rw [ite_eq_left ho]
      exact ⟨⟨hl, hA, fun h => absurd ho h⟩, h⟩
    · rw [show Nat.beq o 0 = false from Bool.eq_false_iff.mpr fun h => ho (Nat.beq_eq.mp h)] at h
      obtain ⟨h3, h⟩ := bif_true (show (bif linF P 11 X _ _ _ then _ else false) = true from h)
      rw [kF_eq] at h
      rw [ite_eq_right ho]
      exact ⟨⟨hl, hA, fun _ => linF_ok hal h3⟩, h⟩

/-- `RunW` by the fast check. -/
theorem RunW.of_fast {P : Par} {Ya Yb Yc Yo : Int} {X : Nat} {zs : List (Nat × Nat)} {K : List EntS} {l : List BlkW} {K' : List EntS}
    (hal : P.al < 32) (h : seqFW P Ya Yb Yc Yo X zs K' l K = true) : RunW P Ya Yb Yc Yo X zs K l K' := by
  induction l generalizing K with
  | nil => exact ⟨trivial, of_decide_eq_true h⟩
  | cons b l ih =>
    obtain ⟨h1, h⟩ := stepFW_ok hal (show stepFW P Ya Yb Yc Yo X zs K (seqFW P Ya Yb Yc Yo X zs K' l) b = true from h)
    exact ⟨⟨h1, (ih h).ok⟩, (ih h).le⟩

end VG.Proof.Fe48.X86_64
