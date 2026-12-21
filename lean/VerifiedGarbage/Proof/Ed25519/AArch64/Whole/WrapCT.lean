module

public import VerifiedGarbage.Proof.Ed25519.AArch64.Whole.Wrap
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Ed25519.AArch64.Whole.Wrap
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub

@[expose] public section

namespace VG.Proof.Ed25519.AArch64.Whole
open VG VG.AArch64 VG.Impl.Ed25519.AArch64.Whole

/-- The trace from wider permissions is determined by any terminating
execution with the narrowed body permissions. -/
theorem body_trace {c : Prog isa} {s : State} {rd wr : List Region} {P : State → Prop}
    (hb : WP isa c (s.withRegions rd wr) P)
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr)
    {trace : List Leak} {t : State} (he : Exec isa c s trace t) :
    ∃ u, Exec isa c (s.withRegions rd wr) trace u := by
  obtain ⟨tr, u, hu, _⟩ := hb
  have hw' := Exec.widen hu (rd := s.rd) (wr := s.wr) (by simpa using hc) (by simpa using hw)
  simp only [State.withRegions_withRegions, State.withRegions_self] at hw'
  obtain ⟨rfl, _⟩ := Exec.det he hw'
  exact ⟨_, hu⟩

theorem saveArgs_ct : RelCT isa (fun s t => s.sp = t.sp) (.block saveArgs) (fun _ _ => True) := by
  refine (RelCT.taint (A := taint) (Taint.ofRegs []) (fun s t h => ?_) (by taint_decide))
  exact ⟨h, fun _ hr => False.elim (by simp at hr)⟩

/-- The saved-argument prologue and both frames preserve body constant time. -/
theorem wrap_ct {kb : Nat} {body : Prog isa} {Pre : State → Prop} {Pub : State → State → Prop}
    (hcl : ∀ s, Pre s → 336 + kb ≤ s.sp.toNat ∧ (∀ r ∈ s.rd, (below s.sp (336 + kb)).Disjoint r) ∧
      ∀ r ∈ s.wr, (below s.sp (336 + kb)).Disjoint r)
    (hsp : ∀ s t, Pub s t → s.sp = t.sp)
    (hb : ∀ s, Pre s → ∀ p, Saved (entered s) 6 p →
      WP isa body (p.withRegions (bodyRd s) (bodyWr s)) (fun _ => True))
    (hct : ∀ s t, Pre s → Pre t → Pub s t → RelCT isa
      (fun a b => ∃ p q, Saved (entered s) 6 p ∧ Saved (entered t) 6 q ∧
        a = p.withRegions (bodyRd s) (bodyWr s) ∧ b = q.withRegions (bodyRd t) (bodyWr t))
      body (fun _ _ => True)) : ConstantTime isa Pre Pub (wrap body) := by
  apply RelCT.constantTime
  have hrun : ∀ s, Pre s → 320 + 16 ≤ s.sp.toNat ∧ (∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r) ∧
      WP isa (.seq (.block saveArgs) body) (allocated 320 (inner s)) fun _ => True := fun s ps => by
    obtain ⟨h₁, h₂, h₃⟩ := hcl s ps
    have hlt := s.sp.isLt
    have hs : Region.Sub (record s) (below s.sp (336 + kb)) := below_sub (by omega_using []) (by omega_using [h₁, hlt])
    refine ⟨by omega_using [h₁], fun r h => ((List.mem_append.mp h).elim (h₂ r) (h₃ r)).sub_left hs,
      WP.seq (WP.mono (saveArgs_ok (s := entered s) (by simp [entered_wr, entered_sp])) fun p hp => ?_)⟩
    obtain ⟨_, _, hu, _⟩ := hb s ps p hp
    have hw' := Exec.widen hu (rd := p.rd) (wr := p.wr) (by simpa using (saved_covers hp).1) (by simpa using (saved_covers hp).2)
    simp only [State.withRegions_withRegions, State.withRegions_self] at hw'
    exact ⟨_, _, hw', trivial⟩
  refine RelCT.framedAlloc (R := fun _ _ => True) (fun s t h => hsp s t h.2.2) (by decide)
    (fun a b h s hs => hs.elim (fun e => e ▸ hrun a h.1) fun e => e ▸ hrun b h.2.1) ?_
  rintro a b ta tb a' b' ⟨s, t, ⟨ps, pt, pub⟩, rfl, rfl⟩ ea eb
  cases ea with
  | seq esa eba =>
    cases eb with
    | seq esb ebb =>
      obtain ⟨_, pa, exa, hpa⟩ := saveArgs_ok (s := entered s) (by rw [entered_wr, entered_sp]; exact List.mem_cons_self)
      obtain ⟨_, pb, exb, hpb⟩ := saveArgs_ok (s := entered t) (by rw [entered_wr, entered_sp]; exact List.mem_cons_self)
      obtain ⟨_, rfl⟩ := Exec.det esa exa
      obtain ⟨_, rfl⟩ := Exec.det esb exb
      have trsave := (saveArgs_ct _ _ _ _ _ _ (by
        change (entered s).sp = (entered t).sp
        rw [entered_sp, entered_sp]
        exact congrArg (fun x : Addr => x - 336) (hsp s t pub)) esa esb).1
      obtain ⟨ua, eua⟩ := body_trace (hb s ps _ hpa) (saved_covers hpa).1 (saved_covers hpa).2 eba
      obtain ⟨ub, eub⟩ := body_trace (hb t pt _ hpb) (saved_covers hpb).1 (saved_covers hpb).2 ebb
      have trbody := (hct s t ps pt pub _ _ _ _ _ _ ⟨_, _, hpa, hpb, rfl, rfl⟩ eua eub).1
      exact ⟨by rw [trsave, trbody], trivial⟩

end VG.Proof.Ed25519.AArch64.Whole
