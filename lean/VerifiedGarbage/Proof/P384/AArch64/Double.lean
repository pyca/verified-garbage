module

public import VerifiedGarbage.Proof.P384.AArch64.Steps
public import VerifiedGarbage.Impl.P384.AArch64.Window
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Proof.Fe58.AArch64.Sym
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Literal
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
meta import VerifiedGarbage.Proof.P384.AArch64.Steps
meta import VerifiedGarbage.Impl.P384.AArch64.Window
meta import VerifiedGarbage.Proof.Fe58.AArch64.P521
meta import VerifiedGarbage.Proof.Fe58.AArch64.Sym
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Literal
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# P-384's doubling on AArch64, as one block

The doubling (`dbl1`) is one block of code (`DblCode.double`), `dblS`'s field
operations inlined, scheduled together and their registers allocated again. A
certificate (`Sym.build`, untrusted) names each value both compute, and the
kernel checks (`dbl_check`) that the block ends with the words of slots 0 to 3
and 8 that the steps inlined (`stepsI dblS`) end with, `x28` and `x30` as they
were, and nothing from slot 12 on written: slots 4 to 7, 10 and 11 hold its
spills. The block writes `x19`, which `dbl1` saves in lane 1 of `OV`; `dbl1_ok` takes what the steps do
(`stepsI_ev`) to the block (`Sym.T.transfer`).
-/

-- separate module: the kernel's check of the block, which a change to the multiplication's proofs does not rebuild

@[expose] public section

namespace VG.Proof.P384.AArch64

open VG VG.AArch64 VG.Impl.P384.AArch64
open VG.Proof.Mont.AArch64.P384Field (p)
open VG.Proof.Fe58.AArch64 (T M Kp Kv Area ins_ex ex M.set M.setV)

meta section
deriving instance Lean.ToExpr for VG.Proof.Fe58.AArch64.Sym.Op
deriving instance Lean.ToExpr for VG.Proof.Fe58.AArch64.Sym.Node
deriving instance Lean.ToExpr for VG.Proof.Weierstrass.AArch64.Forward.Tree
deriving instance Lean.ToExpr for VG.Proof.Fe58.AArch64.Sym.Built
end

materialize_value dblInline := stepsI dblS

forward_state dblCert := ((VG.Proof.Fe58.AArch64.Sym.build 72 (stepsI dblS) DblCode.double).getD ⟨.empty, [], []⟩ : VG.Proof.Fe58.AArch64.Sym.Built)

/-- The words that the doubling must leave as the steps do: slots 0 to 3, and the twelve words of slot 8. -/
abbrev dblObs : List Nat := List.range 24 ++ [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]

kernel_fn VG.Proof.Fe58.AArch64.Sym.checkK

theorem dbl_check : VG.Proof.Fe58.AArch64.Sym.checkK dblCert.nodes 72 (stepsI dblS) DblCode.double dblCert.wa dblCert.wb dblObs [.x28, .x29, .x30] = true := by
  rw [show stepsI dblS = dblInline.lit from dblInline.lit_eq]
  lit_decide

/-- The slots whose elements the doubling gives: the accumulator's, in slots 0 to 3 and 8, and those from slot 12 on. -/
def dblV (V : List Nat) : List Nat := (outV V dblS).filter fun n => decide (n ≤ 3 ∨ n = 8 ∨ 12 ≤ n)

theorem dbl_wr : ∀ i, wrSs dblS i → i < 60 := fun i ⟨s, hs, h1, h2⟩ => by
  have hall : ∀ s ∈ dblS, s.o + (if s.o = 8 then 2 else 1) ≤ 10 := by decide
  have := hall s hs
  split at this <;> rename_i c
  · rw [ite_eq_left c] at h2; omega
  · rw [ite_eq_right c] at h2; omega

theorem dbl_regs {r : Reg} (hr : r ∉ stepR) : r = .x0 ∨ r = .x19 ∨ r = .x28 ∨ r = .x29 := by
  revert hr; cases r <;> decide

section
variable {b : Area} {q : Nat} [NeZero q]

theorem sl_eq {m m' : M} {i : Nat} (h8 : i ≠ 8) (h : ∀ k, 6 * i ≤ k → k < 6 * i + 6 → m'.w k = m.w k) : sl m' i = sl m i := by
  rw [sl, sl, ite_eq_right h8]
  exact wv_congr h

theorem dbl1_ok (hq : q = p) {h : Fin q} (hh : 2 * h = 1) {V : List Nat} {m : M} (h0 : m.g .x0 = b) (hB : Bd V m)
    (hs : (V.all okV && okSs 48 V dblS) = true) :
    T b dbl1 m fun m' => Bd (dblV V) m' ∧ (∀ n ∈ dblV V, ev q m' n = evs h (ev q m) dblS n) ∧ Kv stepR [OV] (fun i => i < 72) m m' := by
  refine T.call fun n gn vn wn => ?_
  -- `x19` into lane 1 of `OV`.
  obtain ⟨n1, hn1⟩ : ∃ n1, n.setV OV (setLane (n.v OV) 64 1 (n.g .x19)) = n1 := ⟨_, rfl⟩
  refine T.cons (m' := n1) (by rw [← hn1]; exact ins_ex (by decide)) ?_
  have g1 : n1.g = n.g := by rw [← hn1]; rfl
  have w1 : n1.w = n.w := by rw [← hn1]; rfl
  have l1 : (n1.v OV).extractLsb' (64 * 1) 64 = n.g .x19 := by
    rw [← hn1]; simp only [M.setV, ite_true]; rw [extract_setLane64 _ _ (by decide) (by decide), ite_eq_left rfl]
  have v1 : ∀ r, r ∉ [OV] → n1.v r = n.v r := fun r hr => by
    rw [← hn1]; simp only [M.setV]; exact ite_eq_right fun e => hr (by rw [e]; exact List.mem_singleton_self _)
  clear hn1
  have hn0 : n1.g .x0 = b := by rw [g1]; exact (gn _ (by decide) (by decide) (by decide)).trans h0
  have sn : ∀ i, sl n1 i = sl m i := fun i => by rw [sl, sl, w1, wn]
  have hBn : Bd V n1 := fun i hi h8 => (sn i).symm ▸ hB i hi h8
  obtain ⟨m1, m2, r1, r2, ho, hk, hx0, hhi, hv, _⟩ := VG.Proof.Fe58.AArch64.Sym.checkK_ok (b := b) (Nat.le_trans (by decide) b.le) dbl_check (m := n1) hn0
  refine T.app (VG.Proof.Fe58.AArch64.Sym.T.transfer (Q' := fun m' => T b (.block [.umov .x .x19 OV 1]) m' _) (stepsI_ev hq hh b.six48 dblS hn0 hBn hs) r1 r2 fun ⟨b1, e1, k1⟩ => ?_)
  -- `x19` back.
  refine T.cons (m' := m2.set .x19 ((m2.v OV).extractLsb' (64 * 1) 64)) (by simp only [ex, show 1 < 2 by decide, ite_true]) (T.nil ?_)
  have w3 : (m2.set .x19 ((m2.v OV).extractLsb' (64 * 1) 64)).w = m2.w := rfl
  have g3 : ∀ r, r ≠ .x19 → (m2.set .x19 ((m2.v OV).extractLsb' (64 * 1) 64)).g r = m2.g r := fun r hr => by simp only [M.set, hr, ite_false]
  have x3 : (m2.set .x19 ((m2.v OV).extractLsb' (64 * 1) 64)).g .x19 = n.g .x19 := by
    rw [← l1, ← hv]; simp only [M.set, ite_true]
  have v3 : (m2.set .x19 ((m2.v OV).extractLsb' (64 * 1) 64)).v = m2.v := rfl
  generalize m2.set .x19 ((m2.v OV).extractLsb' (64 * 1) 64) = m3 at w3 g3 x3 v3 ⊢
  have s32 : ∀ i, sl m3 i = sl m2 i := fun i => by rw [sl, sl, w3]
  have s21 : ∀ i ∈ dblV V, i ≠ 8 → sl m2 i = sl m1 i := fun i hi h8 => by
    have hc := of_decide_eq_true (List.mem_filter.mp hi).2
    refine sl_eq h8 fun k h1 h2 => ?_
    rcases hc with hc | hc | hc
    · exact ho k (by simp only [List.mem_append, List.mem_range]; omega)
    · exact absurd hc h8
    · exact (hhi k (by omega)).trans (k1.w k fun hw => by have := dbl_wr k hw; omega).symm
  have mo : ∀ i ∈ dblV V, i ∈ outV V dblS := fun i hi => (List.mem_filter.mp hi).1
  refine ⟨(g3 _ (by decide)).trans ((hk .x30 (by simp)).trans (congrFun g1 _)), fun i hi h8 => (s32 i).symm ▸ (s21 i hi h8).symm ▸ b1 i (mo i hi) h8,
    fun i hi => ?_, ⟨fun r hr => ?_, fun r hr => ?_, fun i hi => ?_⟩⟩
  · have e : ev q n1 = ev q m := funext fun j => congrArg (Fin.ofNat q) (sn j)
    rw [← e, ← e1 i (mo i hi)]
    by_cases h8 : i = 8
    · subst h8
      refine congrArg (Fin.ofNat q) ?_
      show wv m3.w 48 12 = wv m1.w 48 12
      rw [w3]
      exact wv_congr fun k h1 h2 => ho k (by simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]; omega)
    · exact congrArg (Fin.ofNat q) ((s32 i).trans (s21 i hi h8))
  · rcases dbl_regs hr with rfl | rfl | rfl | rfl
    · exact (g3 _ (by decide)).trans (hx0.trans ((congrFun g1 _).trans (gn _ (by decide) (by decide) (by decide))))
    · exact x3.trans (gn _ (by decide) (by decide) (by decide))
    · exact (g3 _ (by decide)).trans ((hk .x28 (by simp)).trans ((congrFun g1 _).trans (gn _ (by decide) (by decide) (by decide))))
    · exact (g3 _ (by decide)).trans ((hk .x29 (by simp)).trans ((congrFun g1 _).trans (gn _ (by decide) (by decide) (by decide))))
  · rw [v3, hv, v1 r hr, vn]
  · rw [w3, hhi i (by omega), w1, wn]

end

end VG.Proof.P384.AArch64
