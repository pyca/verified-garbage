module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSSubP
public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSTopC
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.X86.Copy

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, the trees' loop

A tree (`tree_piece`): its index, its part of the signature zeroed, its
subtrees, the heights above them, its root; and the loop of the trees
(`trees_piece`), correct and constant time.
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

/-- The registers `esp`, `ebx`, `esi` agree in two runs. -/
theorem rb3_pub {s₀ s₀' s s' : State} {t : Nat} (hpub : PubF p stack s₀ s₀') (h : RB s₀ s) (h' : RB s₀' s')
    (he : s.gpr .esi = BitVec.ofNat 32 t) (he' : s'.gpr .esi = BitVec.ofNat 32 t) :
    ∀ r ∈ [Reg.esp, .ebx, .esi], s.gpr r = s'.gpr r := fun r hr => by
  obtain ⟨c₁, c₂⟩ := rb_pub hpub h h'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact c₁
  · exact c₂
  · rw [he, he']

include hps hst hstL hv hsp hsu hvL hspL hsuL in
/-- Tree `tt`. -/
theorem tree_piece {tt : Nat} (htt : tt < p.k) :
    Piece (FP p stack) (PubF p stack) (fun s₀ s => TI p stack s₀ tt s)
      (fun s₀ s => TI p stack s₀ (tt + 1) s ∧ isa.eval .ne s = some (decide (tt + 1 < p.k)))
      (Impl.SlhDsa.X86.Fors.treeBody (LL p) p.a p.k nm lv t4) := by
  have hp := hps.pf
  have hst' : 36 ≤ stack := by omega_using [hst]
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  rw [treeBody_eq]
  refine Piece.seq (B := fun s₀ s => SI p stack s₀ tt 0 s) ?_ (Piece.seq (subtrees_piece hps hst hstL hv hsp hsu hvL hspL hsuL htt)
    (Piece.seq (B := fun s₀ s => TE p stack s₀ tt s) ?_ ?_))
  · -- the tree's index and its signature zeroed
    refine Piece.blockApp (Piece.seq (B := fun s₀ s => TR p stack s₀ tt s) ?_ (Piece.blockApp
      (Piece.seq (B := fun s₀ s => TR p stack s₀ tt s ∧ s.gpr .edx = Gb s₀ + BitVec.ofNat 32 (tt * D p)) ?_ ?_)))
    · exact pieceSse [.esp, .ebx, .esi] (fun s₀ s h₀ h => bR1_wp hp hst' h₀ htt h)
        (fun s₀ s₀' s s' _ _ hpub h h' => rb3_pub hpub h.toRB h'.toRB h.esi h'.esi) t_bR1
    · refine pieceSse [.esp, .ebx, .esi] (fun s₀ s h₀ h => (treeSig_wp hp hst' h₀ h.toRB h.esi h.kt.gf).mono
        fun s' ⟨g, m, r, w, d⟩ => ⟨?_, d⟩) (fun s₀ s₀' s s' _ _ hpub h h' => rb3_pub hpub h.toRB h'.toRB h.esi h'.esi)
        t_treeSig
      exact ⟨⟨⟨by rw [g _ (by decide), h.esp], by rw [g _ (by decide), h.ebx], by rw [r, h.rd], by rw [w, h.wr]⟩,
        by rw [g _ (by decide), h.esi], by rw [m]; exact h.kt, by rw [m]; exact h.trees, by rw [m]; exact h.roots⟩,
        by rw [m]; exact h.var0⟩
    · refine pieceSse [.esp, .ebx, .esi, .edx] (fun s₀ s h₀ ⟨h, hd⟩ => bR2_wp hp h₀ htt h hd hst')
        (fun s₀ s₀' s s' _ _ hpub ⟨h, hd⟩ ⟨h', hd'⟩ r hr => ?_) (t_bR2 hps)
      obtain ⟨c₁, c₂⟩ := rb_pub hpub h.toRB h'.toRB
      obtain ⟨-, -, e₃⟩ := pub_eq hpub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact c₁
      · exact c₂
      · rw [h.esi, h'.esi]
      · rw [hd, hd', e₃]
  · -- the heights above the subtrees, the root
    by_cases hlt : sA p < p.a
    · rw [topHeights_lt _ _ _ _ hlt]
      refine Piece.seq (B := fun s₀ s => TS p stack s₀ tt s) (Piece.seq (B := fun s₀ s => TQ p stack s₀ tt s)
        (Piece.blockApp (Piece.seq (B := fun s₀ s => TP p stack s₀ tt s) ?_ (Piece.blockApp
          (Piece.seq (B := fun s₀ s => TP p stack s₀ tt s ∧ s.gpr .edx = Gb s₀ + BitVec.ofNat 32 (tt * D p)) ?_ ?_)))) ?_) ?_
      · exact pieceSse [.esp, .ebx, .esi] (fun s₀ s h₀ h => bT1_wp hps hst' h₀ htt hlt h)
          (fun s₀ s₀' s s' _ _ hpub h h' => rb3_pub hpub h.toRB h'.toRB h.esi h'.esi) (t_bT1 hps)
      · refine pieceSse [.esp, .ebx, .esi] (fun s₀ s h₀ h => (treeSig_wp hp hst' h₀ h.toRB h.esi h.ks.gf).mono
          fun s' ⟨g, m, r, w, d⟩ => ⟨?_, d⟩) (fun s₀ s₀' s s' _ _ hpub h h' => rb3_pub hpub h.toRB h'.toRB h.esi h'.esi)
          t_treeSig
        exact ⟨⟨by rw [g _ (by decide), h.esp], by rw [g _ (by decide), h.ebx], by rw [r, h.rd], by rw [w, h.wr]⟩,
          by rw [g _ (by decide), h.esi], by rw [m]; exact h.ks, by rw [m]; exact h.auth, by rw [m]; exact h.high,
          by rw [m]; exact h.sk, by rw [m]; exact h.nodes, by rw [m]; exact h.v0, by rw [m]; exact h.v5,
          by rw [m]; exact h.v6, by rw [m]; exact h.v7, by rw [m]; exact h.v8⟩
      · refine pieceSse [.esp, .ebx, .esi, .edx] (fun s₀ s h₀ ⟨h, hd⟩ => bT2_wp h hd)
          (fun s₀ s₀' s s' _ _ hpub ⟨h, hd⟩ ⟨h', hd'⟩ r hr => ?_) (t_bT2 hps)
        obtain ⟨c₁, c₂⟩ := rb_pub hpub h.toRB h'.toRB
        obtain ⟨-, -, e₃⟩ := pub_eq hpub
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact c₁
        · exact c₂
        · rw [h.esi, h'.esi]
        · rw [hd, hd', e₃]
      · have hix : ∀ s₀, ixS p s₀ tt < 2 ^ p.a := fun s₀ => ixS_lt tt
        have ha : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hp.a14
        have rf : 2 ^ (p.a - sA p) * p.n ≤ 1024 := hp.rf
        have hn16 : 16 ≤ p.n := by rcases hp.n with h | h <;> omega_using [h]
        have h2 : 2 ^ (p.a - sA p) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by have := hp.a14; omega_using [this])
        exact (lv_piece hp hstL hvL hspL hsuL (A := fun s₀ s => TQ p stack s₀ tt s) (idx := fun s₀ => ixS p s₀ tt)
          htt (by omega_using [hlt]) (by omega_using [hs])
          (by rw [nodeSlots_eq, Nat.add_mul]; omega_using [rf, hn32])
          (by rw [Nat.zero_div]; omega_using [h2])
          fun s₀ s _ h => ⟨h.lvc hlt, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by have := hix s₀; omega_using [this, ha])⟩).mono
          (fun _ _ _ h => h) fun s₀ s' h₀ ⟨s, h, L⟩ => TS_of hp hst' h₀ htt hlt h L
      · exact pieceSse [.esp, .ebx, .esi] (fun s₀ s h₀ h => bT3_wp hp hst' h₀ htt h)
          (fun s₀ s₀' s s' _ _ hpub h h' => rb3_pub hpub h.toRB h'.toRB h.esi h'.esi) (t_bT3 hps)
    · rw [topHeights_ge _ _ _ _ hlt]
      refine Piece.seq (B := fun s₀ s => TS p stack s₀ tt s) ?_ ?_
      · exact pieceSse [.esp, .ebx, .esi] (fun s₀ s h₀ h => WP.block_nil (TS_of_ge hlt h))
          (fun s₀ s₀' s s' _ _ hpub h h' => rb3_pub hpub h.toRB h'.toRB h.esi h'.esi) t_nil
      · exact pieceSse [.esp, .ebx, .esi] (fun s₀ s h₀ h => bT3_wp hp hst' h₀ htt h)
          (fun s₀ s₀' s s' _ _ hpub h h' => rb3_pub hpub h.toRB h'.toRB h.esi h'.esi) (t_bT3 hps)
  · -- the next tree
    exact pieceSse [.esp, .ebx, .esi] (fun s₀ s h₀ h => bRE_wp hp htt h)
      (fun s₀ s₀' s s' _ _ hpub h h' => rb3_pub hpub h.toRB h'.toRB h.esi h'.esi) (t_bRE hps)

include hps hst hstL hv hsp hsu hvL hspL hsuL in
/-- The trees. -/
theorem trees_piece :
    Piece (FP p stack) (PubF p stack) (fun s₀ s => TI p stack s₀ 0 s) (fun s₀ s => TI p stack s₀ p.k s)
      (.loop (Impl.SlhDsa.X86.Fors.treeBody (LL p) p.a p.k nm lv t4) .ne) :=
  Piece.loop (fun tt s₀ s => TI p stack s₀ tt s) (by have := hps.pf.k1; omega_using [this]) fun _ htt =>
    tree_piece hps hst hstL hv hsp hsu hvL hspL hsuL htt

end

end VG.Proof.SlhDsa.X86.ForsS
