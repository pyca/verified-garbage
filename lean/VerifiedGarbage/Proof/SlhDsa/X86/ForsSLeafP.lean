module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLeafC
public import VerifiedGarbage.Proof.MlKem.X86.Piece
import VerifiedGarbage.Proof.Framework.RelSplit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.X86.Copy

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, the leaves' loop

An iteration of the leaves of a subtree (`leaf_piece`) and their loop
(`leaves_piece`), correct and constant time: their registers that address
memory, the pointers and counters, are functions of the entry state's
public `esp`, `scratch` and signature pointer, and of the loops' counters.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (Piece E0 P0)

/-- The public data: `forsContract`'s. -/
abbrev PubF (p : Params) (stack : Nat) : State → State → Prop := (forsContract p stack).pub

theorem pub_eq {p : Params} {stack : Nat} {s₀ s₀' : State} (h : PubF p stack s₀ s₀') :
    Sb s₀ = Sb s₀' ∧ Eb s₀ = Eb s₀' ∧ Gb s₀ = Gb s₀' := by
  obtain ⟨e₁, e₂, e₃⟩ := h
  exact ⟨e₁, by simp only [Eb, E0]; rw [e₂], e₃⟩

/-- A block as a sequence of two. -/
theorem Piece.blockApp {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop}
    {l₁ l₂ : List Instr} (h : Piece Pre Pub A B (.seq (.block l₁) (.block l₂))) : Piece Pre Pub A B (.block (l₁ ++ l₂)) where
  wp s₀ s h₀ ha := by
    obtain ⟨t, s', e, hb⟩ := h.wp s₀ s h₀ ha
    cases e with
    | seq e₁ e₂ => exact WP.block_append ⟨_, _, e₁, _, _, e₂, hb⟩
  ct s₀ s₀' h₀ h₀' hp := RelCT.block_append (h.ct s₀ s₀' h₀ h₀' hp)

section
variable {p : Params} {stack stk4 : Nat} {nm : String} {t4 : Prog isa}
  (hps : PSet p) (hst : 36 + stk4 ≤ stack)
  (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4)

theorem geoA (hp : PF p) : Geo (famOf p) p.n Layout.oA Layout.strideA (2 * p.n + 32) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hn8 : p.n % 8 = 0 := by rcases hp.n with h | h <;> omega_using [h]
  exact ⟨by simp only [workLen, Layout.oA]; omega_using [], by simp only [Layout.oA, Layout.strideA, oKeccak_eq]; omega_using [],
    by simp only [Layout.strideA]; omega_using [hn32], by omega_using [], by omega_using [hn8],
    by simp only [Layout.strideA]; omega_using [hn32], (FamOk.of_fam7 hp.fam).lenF⟩

include hps hst hv hsp hsu in
/-- A call of `thash4` on the lanes `A`, from a state of the body. -/
theorem thA_piece {A : State → State → Prop} (hA : ∀ s₀ s, FP p stack s₀ → A s₀ s → RB s₀ s ∧ GF p stack s₀ s.mem) :
    Piece (FP p stack) (PubF p stack) A
      (fun s₀ s' => ∃ s, A s₀ s ∧ TPost (famOf p) p.n Layout.oA Layout.strideA (2 * p.n + 32) stk4 s s')
      (Impl.SlhDsa.X86.thashCall nm t4 Layout.oA Layout.strideA (2 * p.n + 32)) :=
  thashCall_piece hv hsp hsu (geoA hps.pf) Sb Eb
    (fun s₀ s h₀ h => ⟨TC_of hps.pf hst h₀ (hA s₀ s h₀ h).1 (hA s₀ s h₀ h).2, (hA s₀ s h₀ h).1.ebx,
      (hA s₀ s h₀ h).1.esp⟩)
    (fun _ _ _ _ hp => ⟨(pub_eq hp).1, (pub_eq hp).2.1⟩)

include hps hst hv hsp hsu in
/-- An iteration of the leaves' loop. -/
theorem leaf_piece {tt u j : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) (hj : 4 * j + 4 ≤ 2 ^ sA p) :
    Piece (FP p stack) (PubF p stack) (fun s₀ s => LI p stack s₀ tt u j s)
      (fun s₀ s => LI p stack s₀ tt u (j + 1) s ∧ isa.eval .b s = some (decide (j + 1 < 2 ^ sA p / 4)))
      (Impl.SlhDsa.X86.Fors.leafBody (LL p) p.a nm t4) := by
  have hp := hps.pf
  have hst' : 36 ≤ stack := by omega_using [hst]
  rw [leafBody_eq]
  refine Piece.seq (B := fun s₀ s => P1 p stack s₀ tt u j s) ?_ (Piece.seq (B := fun s₀ s => P2 p stack s₀ tt u j s) ?_
    (Piece.seq (B := fun s₀ s => P4 p stack s₀ tt u j s) ?_ (Piece.seq (B := fun s₀ s => P5 p stack s₀ tt u j s) ?_ ?_)))
  · refine pieceSse [.esp, .ebx, .esi, .edi, .ebp] (fun s₀ s h₀ h => bL1_wp hp hst' h₀ htt hu hj h)
      (fun s₀ s₀' s s' _ _ hpub h h' r hr => ?_) (t_bL1 hps)
    obtain ⟨e₁, e₂, -⟩ := pub_eq hpub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [h.esp, h'.esp, e₂]
    · rw [h.ebx, h'.ebx, e₁]
    · rw [h.esi, h'.esi]
    · rw [h.edi, h'.edi]
    · rw [h.ebp, h'.ebp]
  · exact (thA_piece hps hst hv hsp hsu (A := fun s₀ s => P1 p stack s₀ tt u j s)
      (fun _ _ _ h => ⟨h.toRB, h.kl.gf⟩)).mono (fun _ _ _ h => h)
      (fun s₀ s' h₀ ⟨s, h₁, tp⟩ => P2_of hp hst h₀ htt hu hj h₁ tp)
  · refine Piece.blockApp (Piece.seq (B := fun s₀ s => P2 p stack s₀ tt u j s ∧
      s.gpr .edx = Gb s₀ + BitVec.ofNat 32 (tt * D p)) ?_ ?_)
    · refine pieceSse [.esp, .ebx, .esi] (fun s₀ s h₀ h => (treeSig_wp hp hst' h₀ h.toRB h.esi h.kl.gf).mono
        fun s' ⟨g, m, r, w, d⟩ => ⟨?_, d⟩) (fun s₀ s₀' s s' _ _ hpub h h' r hr => ?_) t_treeSig
      · exact ⟨⟨⟨by rw [g _ (by decide), h.esp], by rw [g _ (by decide), h.ebx], by rw [r, h.rd], by rw [w, h.wr]⟩,
          by rw [g _ (by decide), h.esi], by rw [g _ (by decide), h.edi], by rw [g _ (by decide), h.ebp]⟩,
          by rw [m]; exact h.kl, by rw [m]; exact h.sk, by rw [m]; exact h.nodes, by rw [m]; exact h.field,
          by rw [m]; exact h.msg⟩
      · obtain ⟨e₁, e₂, -⟩ := pub_eq hpub
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [h.esp, h'.esp, e₂]
        · rw [h.ebx, h'.ebx, e₁]
        · rw [h.esi, h'.esi]
    · refine pieceSse [.esp, .ebx, .edx] (fun s₀ s h₀ ⟨h, hd⟩ => bL3_wp hp hst' h₀ htt hu hj h hd)
        (fun s₀ s₀' s s' _ _ hpub ⟨h, hd⟩ ⟨h', hd'⟩ r hr => ?_) (t_bL3 hps)
      obtain ⟨e₁, e₂, e₃⟩ := pub_eq hpub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [h.esp, h'.esp, e₂]
      · rw [h.ebx, h'.ebx, e₁]
      · rw [hd, hd', e₃]
  · exact (thA_piece hps hst hv hsp hsu (A := fun s₀ s => P4 p stack s₀ tt u j s)
      (fun _ _ _ h => ⟨h.toRB, h.kl.gf⟩)).mono (fun _ _ _ h => h)
      (fun s₀ s' h₀ ⟨s, h₁, tp⟩ => P5_of hp hst h₀ htt hu hj h₁ tp)
  · refine pieceSse [.esp, .ebx, .ebp] (fun s₀ s h₀ h => bL5_wp hp hst' h₀ htt hu hj h)
      (fun s₀ s₀' s s' _ _ hpub h h' r hr => ?_) (t_bL5 hps)
    obtain ⟨e₁, e₂, -⟩ := pub_eq hpub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [h.esp, h'.esp, e₂]
    · rw [h.ebx, h'.ebx, e₁]
    · rw [h.ebp, h'.ebp]

include hps hst hv hsp hsu in
/-- The leaves' loop of subtree `u` of tree `tt`. -/
theorem leaves_piece {tt u : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) :
    Piece (FP p stack) (PubF p stack) (fun s₀ s => LI p stack s₀ tt u 0 s)
      (fun s₀ s => LI p stack s₀ tt u (2 ^ sA p / 4) s)
      (.loop (Impl.SlhDsa.X86.Fors.leafBody (LL p) p.a nm t4) .b) := by
  have hs6 : 6 ≤ sA p := by have := hps.pf.a6; simp only [sA, Impl.SlhDsa.X86.Fors.s]; omega_using [this]
  have h64 : 64 ≤ 2 ^ sA p := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hs6; omega_using [this]
  exact Piece.loop (fun j s₀ s => LI p stack s₀ tt u j s) (by omega_using [h64]) fun j hj =>
    leaf_piece hps hst hv hsp hsu htt hu (by omega_using [hj, h64])

end

end VG.Proof.SlhDsa.X86.ForsS
