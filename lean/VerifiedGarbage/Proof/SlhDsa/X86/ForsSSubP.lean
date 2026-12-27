module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSSubB
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.X86.Copy

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, the subtrees' loop

A subtree (`subtree_piece`): its leaves, its heights, its root to the
subtree roots; and the loop of a tree's subtrees (`subtrees_piece`),
correct and constant time.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (Piece E0 P0)

section
variable {p : Params} {stack stk4 stkL : Nat} {nm lv : String} {t4 : Prog isa}
  (hps : PSet p) (hst : 36 + stk4 ≤ stack) (hstL : 36 + stkL ≤ stack)
  (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4)
  (hvL : Verified X86.target (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4) (levelsContract p stkL))
  (hspL : NoSp (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4))
  (hsuL : stackUse (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4) ≤ stkL)

/-- `esp` and `ebx` agree in two runs of the body. -/
theorem rb_pub {s₀ s₀' s s' : State} (hpub : PubF p stack s₀ s₀') (h : RB s₀ s) (h' : RB s₀' s') :
    s.gpr .esp = s'.gpr .esp ∧ s.gpr .ebx = s'.gpr .ebx := by
  obtain ⟨e₁, e₂, -⟩ := pub_eq hpub
  exact ⟨by rw [h.esp, h'.esp, e₂], by rw [h.ebx, h'.ebx, e₁]⟩

include hps hst hstL hv hsp hsu hvL hspL hsuL in
/-- Subtree `u` of tree `tt`. -/
theorem subtree_piece {tt u : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) :
    Piece (FP p stack) (PubF p stack) (fun s₀ s => SI p stack s₀ tt u s)
      (fun s₀ s => SI p stack s₀ tt (u + 1) s ∧ isa.eval .ne s = some (decide (u + 1 < 2 ^ (p.a - sA p))))
      (Impl.SlhDsa.X86.Fors.subtreeBody (LL p) p.a nm lv t4) := by
  have hp := hps.pf
  have hst' : 36 ≤ stack := by omega_using [hst]
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have hs6 : 6 ≤ sA p := by have := hp.a6; simp only [sA, Impl.SlhDsa.X86.Fors.s]; omega_using [this]
  have hs9 : sA p ≤ 9 := Nat.min_le_right _ _
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have e : 2 ^ (p.a - sA p) * 2 ^ sA p = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
  have h1 : u * 2 ^ sA p + 2 ^ sA p ≤ 2 ^ p.a := by rw [← Nat.succ_mul, ← e]; exact Nat.mul_le_mul_right _ hu
  have ha : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hp.a14
  rw [subtreeBody_eq, subtreeHeights_eq]
  refine Piece.seq ((leaves_piece hps hst hv hsp hsu htt hu).mono (fun s₀ s _ h =>
      ⟨⟨h.toRB, h.esi, by rw [h.edi, Nat.mul_zero, Nat.add_zero]⟩, h.kl, by rw [Nat.mul_zero, Nat.add_zero]; exact h.sk,
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩) (fun _ _ _ h => h))
    (Piece.seq (B := fun s₀ s => SB p stack s₀ tt u s) (Piece.seq (B := fun s₀ s => SQ p stack s₀ tt u s) ?_
      (Piece.seq (B := fun s₀ s => SAm p stack s₀ tt u s) ?_
        (Piece.seq (B := fun s₀ s => SA p stack s₀ tt u s) ?_ ?_))) ?_)
  · -- the parameters and arguments of `levels`
    refine Piece.blockApp (Piece.seq (B := fun s₀ s => LE p stack s₀ tt u s) ?_ (Piece.blockApp
      (Piece.seq (B := fun s₀ s => SP p stack s₀ tt u s) ?_ (Piece.blockApp
      (Piece.seq (B := fun s₀ s => SP p stack s₀ tt u s ∧ s.gpr .edx = Gb s₀ + BitVec.ofNat 32 (tt * D p)) ?_ ?_)))))
    · refine pieceSse [.esp, .ebx, .esi, .edi] (fun s₀ s h₀ h => bH0_wp hp hst' h₀ htt hu h)
        (fun s₀ s₀' s s' _ _ hpub h h' r hr => ?_) (t_bH0 hps)
      obtain ⟨c₁, c₂⟩ := rb_pub hpub h.toRB h'.toRB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact c₁
      · exact c₂
      · rw [h.esi, h'.esi]
      · rw [h.edi, h'.edi]
    · refine pieceSse [.esp, .ebx, .esi, .edi] (fun s₀ s h₀ h => bH1_wp hp hst' h₀ htt hu h)
        (fun s₀ s₀' s s' _ _ hpub h h' r hr => ?_) (t_bH1 hps)
      obtain ⟨c₁, c₂⟩ := rb_pub hpub h.toRB h'.toRB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact c₁
      · exact c₂
      · rw [h.esi, h'.esi]
      · rw [h.edi, h'.edi]
    · refine pieceSse [.esp, .ebx, .esi] (fun s₀ s h₀ h => (treeSig_wp hp hst' h₀ h.toRB h.esi h.kl.gf).mono
        fun s' ⟨g, m, r, w, d⟩ => ⟨?_, d⟩) (fun s₀ s₀' s s' _ _ hpub h h' r hr => ?_) t_treeSig
      · exact ⟨⟨by rw [g _ (by decide), h.esp], by rw [g _ (by decide), h.ebx], by rw [r, h.rd], by rw [w, h.wr]⟩,
          by rw [g _ (by decide), h.esi], by rw [m]; exact h.v1, by rw [m]; exact h.kl, by rw [m]; exact h.sk,
          by rw [m]; exact h.nodes, by rw [m]; exact h.v0, by rw [m]; exact h.v5, by rw [m]; exact h.v6,
          by rw [m]; exact h.v7, by rw [m]; exact h.v8⟩
      · obtain ⟨c₁, c₂⟩ := rb_pub hpub h.toRB h'.toRB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact c₁
        · exact c₂
        · rw [h.esi, h'.esi]
    · refine pieceSse [.esp, .ebx, .esi, .edx] (fun s₀ s h₀ ⟨h, hd⟩ => bH2_wp h hd)
        (fun s₀ s₀' s s' _ _ hpub ⟨h, hd⟩ ⟨h', hd'⟩ r hr => ?_) (t_bH2 hps)
      obtain ⟨c₁, c₂⟩ := rb_pub hpub h.toRB h'.toRB
      obtain ⟨-, -, e₃⟩ := pub_eq hpub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact c₁
      · exact c₂
      · rw [h.esi, h'.esi]
      · rw [hd, hd', e₃]
  · -- `levels`
    have hix : ∀ s₀, ixS p s₀ tt < 2 ^ p.a := fun s₀ => ixS_lt tt
    refine (lv_piece hp hstL hvL hspL hsuL (A := fun s₀ s => SQ p stack s₀ tt u s) (idx := fun s₀ => ixS p s₀ tt)
      htt (by omega_using [hs6]) (by omega_using [hs])
      (by
        have : 2 ^ sA p ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hs9
        rw [nodeSlots_eq]; have := Nat.mul_le_mul (show 2 ^ sA p + 8 ≤ 520 by omega_using [this]) hn32
        omega_using [this])
      (by rw [Nat.pow_zero, Nat.div_one]; omega_using [h1, ha])
      fun s₀ s _ h => ⟨h.lvc, by rw [Nat.pow_zero, Nat.div_one]; have := hix s₀; omega_using [this, ha]⟩).mono
      (fun _ _ _ h => h) fun s₀ s' h₀ ⟨s, h, L⟩ => SA_of hp hst' h₀ htt hu h L
  · -- `edi` back from variable 1
    refine pieceSse [.esp, .ebx, .esi] (fun s₀ s h₀ h => reload_wp h₀ h)
      (fun s₀ s₀' s s' _ _ hpub h h' r hr => ?_) t_reload
    obtain ⟨c₁, c₂⟩ := rb_pub hpub h.toRB h'.toRB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact c₁
    · exact c₂
    · rw [h.esi, h'.esi]
  · -- the root to the subtree roots
    refine pieceSse [.esp, .ebx, .esi, .edi] (fun s₀ s h₀ h => bH3_wp hp h₀ htt hu h hst')
      (fun s₀ s₀' s s' _ _ hpub h h' r hr => ?_) (t_bH3 hps)
    obtain ⟨c₁, c₂⟩ := rb_pub hpub h.toRB h'.toRB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact c₁
    · exact c₂
    · rw [h.esi, h'.esi]
    · rw [h.edi, h'.edi]
  · -- the next subtree
    refine pieceSse [.esp, .ebx, .esi, .edi] (fun s₀ s h₀ h => bSE_wp hp hu h)
      (fun s₀ s₀' s s' _ _ hpub h h' r hr => ?_) (t_bSE hps)
    obtain ⟨c₁, c₂⟩ := rb_pub hpub h.toRB h'.toRB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact c₁
    · exact c₂
    · rw [h.esi, h'.esi]
    · rw [h.edi, h'.edi]

include hps hst hstL hv hsp hsu hvL hspL hsuL in
/-- The subtrees of tree `tt`. -/
theorem subtrees_piece {tt : Nat} (htt : tt < p.k) :
    Piece (FP p stack) (PubF p stack) (fun s₀ s => SI p stack s₀ tt 0 s)
      (fun s₀ s => SI p stack s₀ tt (2 ^ (p.a - sA p)) s)
      (.loop (Impl.SlhDsa.X86.Fors.subtreeBody (LL p) p.a nm lv t4) .ne) :=
  Piece.loop (fun u s₀ s => SI p stack s₀ tt u s) (Nat.two_pow_pos _) fun _ hu =>
    subtree_piece hps hst hstL hv hsp hsu hvL hspL hsuL htt hu

end

end VG.Proof.SlhDsa.X86.ForsS
