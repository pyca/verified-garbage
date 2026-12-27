module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLeafB
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Fld
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, the capture

The block between the leaves' calls (`bL3_wp`): each lane's private key value
XORed into the tree's under the mask of its leaf being the tree's index
(`captureSk`), and the lanes' type `FORS_TREE`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout setField)
open VG.Proof.MlKem.X86 (E0 P0 frameR)
open VG.Proof.SlhDsa (fld xorB)

/-- The bytes after a masked XOR. -/
theorem sk_step {m m' : Mem} {A B : Addr} {n : Nat} {b : Bool} {L O : List Byte} (hL : bytesAt m B n = L)
    (hO : bytesAt m A n = O)
    (h : ∀ i < n, m' (A + BitVec.ofNat 64 i) =
      if b then m (B + BitVec.ofNat 64 i) ^^^ m (A + BitVec.ofNat 64 i) else m (A + BitVec.ofNat 64 i)) :
    bytesAt m' A n = if b then xorB L O else O := by
  subst hL hO
  cases b
  · exact Proof.MlKem.bytesAt_congr fun i hi => by simpa using h i hi
  · simp only [↓reduceIte, xorB]
    apply List.ext_getElem (by simp [Proof.MlKem.bytesAt_length])
    intro i h₁ h₂
    rw [Proof.MlKem.bytesAt_getElem, List.getElem_zipWith, Proof.MlKem.bytesAt_getElem, Proof.MlKem.bytesAt_getElem]
    rw [Proof.MlKem.bytesAt_length] at h₁
    simpa using h i h₁

/-- An address's first field set. -/
theorem field_set {m : Mem} {A : Addr} {x0 R : List Byte} (hx0 : x0.length = 4) (h : bytesAt m A 16 = x0 ++ R)
    (v : BitVec 32) : bytesAt (m.writeW A (bswap v)) A 16 = toByte v.toNat 4 ++ R := by
  have hR : bytesAt m (A + BitVec.ofNat 64 4) 12 = R := by
    rw [show (16 : Nat) = 4 + 12 from rfl, Proof.MlKem.bytesAt_add] at h
    exact List.append_inj_right h (by rw [Proof.MlKem.bytesAt_length, hx0])
  rw [show (16 : Nat) = 4 + 12 from rfl, Proof.MlKem.bytesAt_add, bytes_bswap, ← hR]
  congr 1
  refine Proof.MlKem.bytesAt_congr fun i hi => wW_out m _ ?_
  rw [Offset.add_add, Mem.sub_ofNat_toNat A (by omega_using [hi])]
  omega_using []

local macro "ap_simp" : tactic => `(tactic| simp only [leafL, subL, treeL, lanesA, workL, stkP, thP,
  List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range, Pt.apS, Pt.apG, Pt.Ok,
  List.not_mem_nil, false_implies, implies_true, and_true, true_and, laneA_eq, laneB_eq, oVar_eq, oFrame_eq, oN_eq,
  oRoots_eq, oFidx_eq, oKeccak_eq, nodeSlots_eq, oSigTmp_eq, Layout.oA, Layout.strideA, Layout.oB, Layout.strideB])

/-- Apartness from parts, closed by `omega` on each part. -/
local macro "ap_tac" : tactic => `(tactic| (ap_simp <;> and_intros <;> (try intro j hj) <;> omega_arith))

/-- The lanes' first fields. -/
def lanesF (p : Params) : List Pt := (List.range 4).map fun k => .s (Layout.laneA k + p.n + 16) 4

theorem toNat_add32 {X : BitVec 32} {x : Nat} (h : X.toNat + x < 2 ^ 32) : (X + BitVec.ofNat 32 x).toNat = X.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x) (by omega_using [h]), Nat.mod_eq_of_lt h]

section
variable {p stack s₀} (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

omit hst in
/-- The capture of lane `k'`. -/
theorem cap_wp {tt u j k' : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) (hj : 4 * j + 4 ≤ 2 ^ sA p)
    (hk' : k' < 4) {s v : State} (h : P2 p stack s₀ tt u j s) (hdx : s.gpr .edx = Gb s₀ + BitVec.ofNat 32 (tt * D p))
    (gv : ∀ r, r ≠ .eax → r ≠ .ecx → v.gpr r = s.gpr r) (rv : v.rd = s.rd) (wv : v.wr = s.wr)
    (fv : Frame ([Pt.g (tt * D p) p.n].map (Pt.reg (lay p stack s₀))) s.mem v.mem)
    (skv' : SkF p s₀ tt (u * 2 ^ sA p + 4 * j + k') v.mem) {is : List Instr} {Q : State → Prop}
    (kv : ∀ v', (∀ r, r ≠ .eax → r ≠ .ecx → v'.gpr r = s.gpr r) → v'.rd = s.rd → v'.wr = s.wr →
      Frame ([Pt.g (tt * D p) p.n].map (Pt.reg (lay p stack s₀))) s.mem v'.mem →
      SkF p s₀ tt (u * 2 ^ sA p + 4 * j + (k' + 1)) v'.mem → WP isa (.block is) v' Q) :
    WP isa (.block (Impl.SlhDsa.X86.Fors.captureSk (LL p) k' ++ is)) v Q := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hn16 : 16 ≤ p.n := by rcases hp.n with h | h <;> omega_using [h]
  have e4 : 4 * (p.n / 4) = p.n := by rcases hp.n with h | h <;> omega_using [h]
  have hD : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hnD : p.n ≤ D p := Nat.le_mul_of_pos_left p.n (show 0 < p.a + 1 by omega_using [])
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have gfit : (Gb s₀).toNat + p.forsSigLen ≤ 2 ^ 32 := by
    have := h₀.R.out_fit; simp only [Proof.MlKem.X86.toNat_setWidth64] at this; exact this
  have eG : addr (Gb s₀ + BitVec.ofNat 32 (tt * D p)) 0 = Ga s₀ + BitVec.ofNat 64 (tt * D p) := by
    rw [addr_reg (by omega_using [gfit, hD, hnD, hn16]), Nat.add_zero]
  have hix : ixS p s₀ tt < 2 ^ p.a := Proof.SlhDsa.base2b_getD_lt _ _ _ _
  have h2a : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hp.a14
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have hc : u * 2 ^ sA p + 4 * j + 4 ≤ 2 ^ p.a := by
    have e : 2 ^ (p.a - sA p) * 2 ^ sA p = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
    have : u * 2 ^ sA p + 2 ^ sA p ≤ 2 ^ p.a := by rw [← Nat.succ_mul, ← e]; exact Nat.mul_le_mul_right _ hu
    omega_using [this, hj]
  have hokG : ∀ x ∈ [Pt.g (tt * D p) p.n], x.Ok (lay p stack s₀) := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, lay]; omega_using [hD, hnD]
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ v.wr := by rw [wv]; exact h.scr h₀
  have hsig : (⟨Ga s₀, p.forsSigLen⟩ : Region) ∈ v.wr := by rw [wv]; exact h.sig h₀
  -- the variable: the tree's index
  have hv0 : v.mem.readW (addr (Sb s₀) (Layout.oVar 2 0)) 32 = BitVec.ofNat 32 (ixS p s₀ tt) := by
    rw [addr_scr fit (by rw [oVar_eq]; omega_using []), ← h.kl.var0]
    exact keepRW h₀ fv hokG (by rw [oVar_eq, oSigTmp_eq]; omega_using []) (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; trivial)
  simp only [Impl.SlhDsa.X86.Fors.captureSk, List.append_assoc, List.cons_append]
  refine wp_mov fun v₁ e₁ => wp_addi fun v₃ e₃ => wp_xorm (b := .ebx)
    (by rw [e₃.other _ (by decide), e₁.other _ (by decide), gv _ (by decide) (by decide), h.ebx])
    (by rw [e₃.rd, e₃.wr, e₁.rd, e₁.wr]; exact inR_app (in_scr hscr fit (by rw [oVar_eq]; omega_using [])
      (by decide))) fun v₄ e₄ => wp_subi fun v₅ e₅ _ _ => wp_shr (by decide) fun v₆ e₆ _ =>
    wp_movi fun v₇ e₇ => wp_sub fun v₈ e₈ _ => ?_
  have hax : v₃.gpr .eax = BitVec.ofNat 32 (u * 2 ^ sA p + 4 * j + k') := by
    rw [e₃.gpr, e₁.gpr, gv _ (by decide) (by decide), h.edi, BitVec.ofNat_add_ofNat]
  have hcx : v₈.gpr .ecx = if decide (u * 2 ^ sA p + 4 * j + k' = ixS p s₀ tt) = true then BitVec.allOnes 32 else 0 := by
    rw [e₈.gpr, e₇.gpr, e₇.other _ (by decide), e₆.gpr, e₅.gpr, e₄.gpr, hax, e₃.mem, e₁.mem, hv0]
    simp only [decide_eq_true_eq]
    exact mask_bv (by omega_using [hc, h2a, hk']) (by omega_using [hix, h2a])
  have g₈ : ∀ r, r ≠ .eax → r ≠ .ecx → v₈.gpr r = v.gpr r := fun r h₁ h₂ => by
    rw [e₈.other _ h₂, e₇.other _ h₂, e₆.other _ h₁, e₅.other _ h₁, e₄.other _ h₁, e₃.other _ h₁, e₁.other _ h₁]
  have m₈ : v₈.mem = v.mem := by rw [e₈.mem, e₇.mem, e₆.mem, e₅.mem, e₄.mem, e₃.mem, e₁.mem]
  have r₈ : v₈.rd = v.rd := by rw [e₈.rd, e₇.rd, e₆.rd, e₅.rd, e₄.rd, e₃.rd, e₁.rd]
  have w₈ : v₈.wr = v.wr := by rw [e₈.wr, e₇.wr, e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₁.wr]
  have hGd : (Gb s₀ + BitVec.ofNat 32 (tt * D p)).toNat = (Gb s₀).toNat + tt * D p :=
    toNat_add32 (by omega_using [gfit, hD, hnD, hn16])
  have hA : Layout.laneA k' = 3296 + 128 * k' := laneA_eq k'
  refine xorw_wp (so := Layout.laneA k' + (LL p).msgOff) (W := (LL p).n / 4) (S := Sb s₀)
    (Dg := Gb s₀ + BitVec.ofNat 32 (tt * D p)) (decide (u * 2 ^ sA p + 4 * j + k' = ixS p s₀ tt))
    (by rw [g₈ _ (by decide) (by decide), gv _ (by decide) (by decide), h.ebx])
    (by rw [g₈ _ (by decide) (by decide), gv _ (by decide) (by decide), hdx]) hcx
    (by simp only [LL, Impl.SlhDsa.X86.Shake.layout, Layout.msgOff]; omega_using [fit, hA, hk', hn32, e4])
    (by rw [hGd]; simp only [LL, Impl.SlhDsa.X86.Shake.layout]; omega_using [gfit, hD, hnD, e4])
    (fun i hi => by
      rw [r₈, w₈]; refine inR_app (in_scr hscr fit ?_ (by decide))
      simp only [LL, Impl.SlhDsa.X86.Shake.layout, Layout.msgOff] at hi ⊢; omega_using [hi, hA, hk', hn32, e4])
    (fun i hi => by
      rw [w₈]; refine ⟨_, hsig, ?_⟩
      simp only [LL, Impl.SlhDsa.X86.Shake.layout] at hi
      rw [addr_reg (by omega_using [gfit, hD, hnD, hi, e4])]
      exact Offset.contains_base _ (by omega_using [hD, hnD, hi, e4]) (by omega_using [hD, hnD, hi, e4, gfit]))
    (by rw [eG, addr_scr fit (by simp only [LL, Impl.SlhDsa.X86.Shake.layout, Layout.msgOff]; omega_using [hA, hk', hn32])]
        simp only [LL, Impl.SlhDsa.X86.Shake.layout]
        rw [e4]
        exact (h₀.R.out_scr.sub_left (Offset.sub_base _ (by omega_using [hD, hnD]))).sub_right
          (Offset.sub_base _ (by simp only [Layout.msgOff]; rw [oSigTmp_eq]; omega_using [hA, hk', hn32])))
    fun v' g' r' w' f' b' => kv v' ?_ ?_ ?_ ?_ ?_
  · intro r h₁ h₂; rw [g' _ h₁, g₈ _ h₁ h₂, gv _ h₁ h₂]
  · rw [r', r₈, rv]
  · rw [w', w₈, wv]
  · rw [m₈] at f'
    refine fv.trans (f'.sub fun r hr => ?_)
    simp only [List.mem_singleton] at hr; subst hr
    simp only [LL, Impl.SlhDsa.X86.Shake.layout]
    rw [eG, e4]
    exact ⟨_, List.mem_singleton_self _, fun _ h => h⟩
  · have hL : bytesAt v.mem (at' (Sa s₀) (Layout.laneA k' + p.n + 32)) p.n = skv p s₀ (lx p tt u j + k') := by
      rw [keepR h₀ fv hokG (by rw [hA, oSigTmp_eq]; omega_using [hk', hn32]) (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; trivial)]
      exact h.msg k' hk'
    have hO : bytesAt v.mem (Ga s₀ + BitVec.ofNat 64 (tt * D p)) p.n = if ixS p s₀ tt < u * 2 ^ sA p + 4 * j + k' then
        skv p s₀ (tt * 2 ^ p.a + ixS p s₀ tt) else toByte 0 p.n := skv'
    have eso : Layout.laneA k' + (LL p).msgOff = Layout.laneA k' + p.n + 32 := by
      simp only [LL, Impl.SlhDsa.X86.Shake.layout, Layout.msgOff]; omega_using []
    rw [m₈, eG, eso, addr_scr fit (by rw [hA]; omega_using [hk', hn32]),
      show 4 * ((LL p).n / 4) = p.n from e4] at b'
    have hsk := sk_step hL hO b'
    show bytesAt v'.mem (Ga s₀ + BitVec.ofNat 64 (tt * D p)) p.n = _
    rw [hsk]
    by_cases e : u * 2 ^ sA p + 4 * j + k' = ixS p s₀ tt
    · have e1 : ¬ ixS p s₀ tt < u * 2 ^ sA p + 4 * j + k' := by omega_using [e]
      have e2 : ixS p s₀ tt < u * 2 ^ sA p + 4 * j + (k' + 1) := by omega_using [e]
      have e3 : lx p tt u j + k' = tt * 2 ^ p.a + ixS p s₀ tt := by simp only [lx]; omega_using [e]
      have hl : (skv p s₀ (lx p tt u j + k')).length = p.n := by rw [skv_eq]; exact Proof.SlhDsa.prf_length hn32 _ _ _
      rw [ite_eq_left (decide_eq_true e), ite_eq_right e1, ite_eq_left e2, X86_64.Fors.xorB_zero_right hl, e3]
    · rw [ite_eq_right (by rw [decide_eq_false e]; exact Bool.false_ne_true)]
      by_cases e2 : ixS p s₀ tt < u * 2 ^ sA p + 4 * j + k'
      · rw [ite_eq_left e2, ite_eq_left (by omega_using [e2])]
      · rw [ite_eq_right e2, ite_eq_right (by omega_using [e2, e])]

theorem bL3_wp {tt u j : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) (hj : 4 * j + 4 ≤ 2 ^ sA p)
    {s : State} (h : P2 p stack s₀ tt u j s) (hdx : s.gpr .edx = Gb s₀ + BitVec.ofNat 32 (tt * D p)) :
    WP isa (.block (bL3 p)) s (P4 p stack s₀ tt u j) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have e4 : 4 * (p.n / 4) = p.n := by rcases hp.n with h | h <;> omega_using [h]
  have hD : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hnD : p.n ≤ D p := Nat.le_mul_of_pos_left p.n (show 0 < p.a + 1 by omega_using [])
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have gfit : (Gb s₀).toNat + p.forsSigLen ≤ 2 ^ 32 := by
    have := h₀.R.out_fit; simp only [Proof.MlKem.X86.toNat_setWidth64] at this; exact this
  have hn16 : 16 ≤ p.n := by rcases hp.n with h | h <;> omega_using [h]
  have eG : addr (Gb s₀ + BitVec.ofNat 32 (tt * D p)) 0 = Ga s₀ + BitVec.ofNat 64 (tt * D p) := by
    rw [addr_reg (by omega_using [gfit, hD, hnD, hn16]), Nat.add_zero]
  have hix : ixS p s₀ tt < 2 ^ p.a := Proof.SlhDsa.base2b_getD_lt _ _ _ _
  have h2a : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hp.a14
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have hc : u * 2 ^ sA p + 4 * j + 4 ≤ 2 ^ p.a := by
    have e : 2 ^ (p.a - sA p) * 2 ^ sA p = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
    have : u * 2 ^ sA p + 2 ^ sA p ≤ 2 ^ p.a := by rw [← Nat.succ_mul, ← e]; exact Nat.mul_le_mul_right _ hu
    omega_using [this, hj]
  have hsig : (⟨Ga s₀, p.forsSigLen⟩ : Region) ∈ s.wr := h.scr h₀ |> fun _ => h.sig h₀
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := h.scr h₀
  have hokG : ∀ x ∈ [Pt.g (tt * D p) p.n], x.Ok (lay p stack s₀) := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, lay]; omega_using [hD, hnD]
  simp only [bL3]
  let c := u * 2 ^ sA p + 4 * j
  let QA : Nat → State → Prop := fun k' v => (∀ r, r ≠ .eax → r ≠ .ecx → v.gpr r = s.gpr r) ∧ v.rd = s.rd ∧
    v.wr = s.wr ∧ Frame ([Pt.g (tt * D p) p.n].map (Pt.reg (lay p stack s₀))) s.mem v.mem ∧
    SkF p s₀ tt (c + k') v.mem
  refine flatMap_wp QA 4 (fun k' hk' v is Q ⟨gv, rv, wv, fv, skv'⟩ kv => ?_) s _ _
    ⟨fun _ _ _ => rfl, rfl, rfl, Frame.refl _ _, h.sk⟩ fun v ⟨gv, rv, wv, fv, skv'⟩ => ?_
  · -- the capture of lane `k'`
    exact cap_wp hp h₀ htt hu hj hk' h hdx gv rv wv fv skv' fun v' g' r' w' f' sk' => kv v' ⟨g', r', w', f', sk'⟩
  · -- the type of the lanes
    have hokF : ∀ x ∈ lanesF p, x.Ok (lay p stack s₀) := fun x hx => by
      simp only [lanesF, List.mem_map, List.mem_range] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      simp only [Pt.Ok, laneA_eq, oSigTmp_eq]; omega_using [hk, hn32]
    have f6v : ∀ k' < 4, Lfield p s₀ 6 (lx p tt u j) k' v.mem := fun k' hk' => by
      rw [Lfield, keepR h₀ fv hokG (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk', hn32]) (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; trivial)]
      exact h.field k' hk'
    let QB : Nat → State → Prop := fun k' w => (∀ r, r ≠ .eax → w.gpr r = v.gpr r) ∧ w.rd = v.rd ∧ w.wr = v.wr ∧
      Frame ((lanesF p).map (Pt.reg (lay p stack s₀))) v.mem w.mem ∧
      (∀ k'' < 4, k'' < k' → Lfield p s₀ 3 (lx p tt u j) k'' w.mem) ∧
      (∀ k'' < 4, k' ≤ k'' → Lfield p s₀ 6 (lx p tt u j) k'' w.mem)
    rw [← List.append_nil ((List.range 4).flatMap _)]
    refine flatMap_wp QB 4 (fun k' hk' w is Q ⟨gw, rw', ww, fw, f3, f6⟩ kw => ?_) v [] _
      ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ _ h => absurd h (Nat.not_lt_zero _),
        fun k'' hk'' _ => f6v k'' hk''⟩ fun w ⟨gw, rw', ww, fw, f3, _⟩ => WP.block_nil ?_
    · have hA : Layout.laneA k' = 3296 + 128 * k' := laneA_eq k'
      have ea : addr (Sb s₀) (Layout.laneA k' + (LL p).adrsOff + 16) = at' (Sa s₀) (Layout.laneA k' + p.n + 16) :=
        addr_scr fit (by simp only [LL, Impl.SlhDsa.X86.Shake.layout, Layout.adrsOff]; omega_using [hA, hk', hn32])
      have hd : Layout.laneA k' + (LL p).adrsOff + 16 + 4 ≤ 65536 := by
        simp only [LL, Impl.SlhDsa.X86.Shake.layout, Layout.adrsOff]; omega_using [hA, hk', hn32]
      refine setField_wp (b := .ebx) (by decide) (by rw [gw _ (by decide), gv _ (by decide) (by decide), h.ebx])
        (by rw [ww, wv]; exact in_scr (h.scr h₀) fit hd (by decide)) fun w' g' m' r' w₂ => kw w'
          ⟨fun r hr => by rw [g' _ hr, gw _ hr], by rw [r', rw'], by rw [w₂, ww], ?_, fun k'' hk'' hlt => ?_,
            fun k'' hk'' hle => ?_⟩
      · rw [m', ea]
        refine fw.trans ((wframe _ _ _).sub fun r hr => ?_)
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (f := fun k => Pt.s (Layout.laneA k + p.n + 16) 4)
          (List.mem_range.mpr hk')), fun _ h => h⟩
      · have hA' : Layout.laneA k'' = 3296 + 128 * k'' := laneA_eq k''
        rw [Lfield, m', ea]
        by_cases e : k'' = k'
        · subst e
          have := f6 k'' hk'' (Nat.le_refl _)
          rw [Lfield] at this
          rw [field_set (by simp [toByte]) this, toNat_ofNat32 (by decide)]
        · rw [keep1 (wframe _ _ _) (.inl (by omega_using [hA, hA', hlt, e])) (by omega_using [hA, hk', hn32])
            (by omega_using [hA', hk'', hn32])]
          exact f3 k'' hk'' (by omega_using [hlt, e])
      · have hA' : Layout.laneA k'' = 3296 + 128 * k'' := laneA_eq k''
        rw [Lfield, m', ea, keep1 (wframe _ _ _) (.inr (by omega_using [hA, hA', hle])) (by omega_using [hA, hk', hn32])
          (by omega_using [hA', hk'', hn32])]
        exact f6 k'' hk'' (by omega_using [hle])
    · -- the state after
      have fr : Frame (([Pt.g (tt * D p) p.n] ++ lanesF p).map (Pt.reg (lay p stack s₀))) s.mem w.mem := Frame.app fv fw
      have hok : ∀ x ∈ [Pt.g (tt * D p) p.n] ++ lanesF p, x.Ok (lay p stack s₀) := fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hokG x hx
        · exact hokF x hx
      have gs : ∀ r, r ≠ .eax → r ≠ .ecx → w.gpr r = s.gpr r := fun r h₁ h₂ => by rw [gw _ h₁, gv _ h₁ h₂]
      refine ⟨⟨⟨by rw [gs _ (by decide) (by decide), h.esp], by rw [gs _ (by decide) (by decide), h.ebx],
        by rw [rw', rv, h.rd], by rw [ww, wv, h.wr]⟩, by rw [gs _ (by decide) (by decide), h.esi],
        by rw [gs _ (by decide) (by decide), h.edi]⟩,
        KL.frame h₀ hp hst htt (Nat.le_of_lt hu) h.kl (Frame.pts fr fun x hx => ?_), ?_,
        NodesF.keep h₀ fr hok ?_ hn32 ?_ h.nodes, fun k' hk' => f3 k' hk' hk', fun k' hk' => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · simp only [List.mem_singleton] at hx; subst hx
          exact ⟨_, by simp [leafL], fun _ h => h⟩
        · simp only [lanesF, List.mem_map, List.mem_range] at hx
          obtain ⟨k, hk, rfl⟩ := hx
          exact ⟨_, lanesA_leafL (List.mem_map_of_mem (f := fun k => Pt.s (Layout.laneA k + p.n + 16) (16 + 2 * p.n))
            (List.mem_range.mpr hk)), Pt.sub_s _ (Nat.le_refl _) (by omega_using [])⟩
      · exact (keepRG h₀ fw hokF (o := tt * D p + 0) (by omega_using [hD, hnD]) (fun x hx => by
          simp only [lanesF, List.mem_map, List.mem_range] at hx
          obtain ⟨k, hk, rfl⟩ := hx; trivial)).trans skv'
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · simp only [List.mem_singleton] at hx; subst hx; trivial
        · simp only [lanesF, List.mem_map, List.mem_range] at hx
          obtain ⟨k, hk, rfl⟩ := hx
          simp only [Pt.apS, laneA_eq, oN_eq]; omega_using [hk, hn32]
      · have : sA p ≤ 9 := Nat.min_le_right _ _
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) this; omega_using [this, hj]
      · rw [Lmsg, keepR h₀ fr hok (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk', hn32]) (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · simp only [List.mem_singleton] at hx; subst hx; trivial
          · simp only [lanesF, List.mem_map, List.mem_range] at hx
            obtain ⟨k, hk, rfl⟩ := hx
            simp only [Pt.apS, laneA_eq]; omega_using [hk, hk', hn32])]
        exact h.msg k' hk' 

omit hp hst h₀ in
theorem and_mask {v s : Nat} (hv : v < 2 ^ 32) (hs : s ≤ 31) :
    BitVec.ofNat 32 v &&& BitVec.ofNat 32 (2 ^ s - 1) = BitVec.ofNat 32 (v % 2 ^ s) := by
  have h2 : 2 ^ s ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hs
  have h3 : v % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos _)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (a := 2 ^ s - 1) (by omega_using [h2]), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (a := v % 2 ^ s) (by omega_using [h3, h2])]

omit hp hst h₀ in
theorem mod_low {u s x : Nat} (hx : x < 2 ^ s) : (u * 2 ^ s + x) % 2 ^ s = x := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

/-- The leaves to the nodes, and the next group. -/
theorem bL5_wp {tt u j : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) (hj : 4 * j + 4 ≤ 2 ^ sA p)
    {s : State} (h : P5 p stack s₀ tt u j s) :
    WP isa (.block (bL5 p)) s fun s' => LI p stack s₀ tt u (j + 1) s' ∧
      isa.eval .ne s' = some (decide (j + 1 < 2 ^ sA p / 4)) := by
  have hs31 : Impl.SlhDsa.X86.Fors.s p.a ≤ 31 := Nat.le_trans (Nat.min_le_right _ _) (by decide)
  have h2a : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hp.a14
  have hc : u * 2 ^ sA p + 4 * j + 4 ≤ 2 ^ p.a := by
    have hs : sA p ≤ p.a := Nat.min_le_left _ _
    have e : 2 ^ (p.a - sA p) * 2 ^ sA p = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
    have : u * 2 ^ sA p + 2 ^ sA p ≤ 2 ^ p.a := by rw [← Nat.succ_mul, ← e]; exact Nat.mul_le_mul_right _ hu
    omega_using [this, hj]
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have e4 : 4 * (p.n / 4) = p.n := by rcases hp.n with h | h <;> omega_using [h]
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have hs6 : 6 ≤ sA p := by have := hp.a6; simp only [sA, Impl.SlhDsa.X86.Fors.s]; omega_using [this]
  have hs9 : 2 ^ sA p ≤ 512 := by
    have : sA p ≤ 9 := Nat.min_le_right _ _
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) this; omega_using [this]
  have h4s : 4 * (2 ^ sA p / 4) = 2 ^ sA p := by
    have : 2 ^ sA p = 2 ^ (sA p - 2) * 4 := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega_using [hs6])]
    rw [this, Nat.mul_div_cancel _ (by decide)]; exact Nat.mul_comm _ _
  have hjn : 4 * j * p.n + 4 * p.n ≤ 512 * 32 := by
    have := Nat.mul_le_mul (show 4 * j + 4 ≤ 512 by omega_using [hj, hs9]) hn32
    rw [Nat.add_mul, Nat.mul_assoc] at this; rw [Nat.mul_assoc]; omega_using [this]
  have hT : (Sb s₀ + BitVec.ofNat 32 (4 * j * p.n)).toNat = (Sb s₀).toNat + 4 * j * p.n := toNat_add32 (by
    omega_using [fit, hjn])
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := h.scr h₀
  have hokN : ∀ x ∈ [Pt.s (Layout.oN + 4 * j * p.n) (4 * p.n)], x.Ok (lay p stack s₀) := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, oN_eq, oSigTmp_eq]; omega_using [hjn]
  simp only [bL5, LL, Impl.SlhDsa.X86.Shake.layout, Impl.SlhDsa.X86.mulN, Layout.msgOff, List.append_assoc,
    List.cons_append]
  refine Wp.wp_mov fun u₁ e₁ => Wp.wp_andi fun uA eA => Wp.wp_imul3 fun u₂ e₂ => Wp.wp_add fun u₃ e₃ _ => ?_
  have hdx : u₃.gpr .edx = Sb s₀ + BitVec.ofNat 32 (4 * j * p.n) := by
    rw [e₃.gpr, e₂.gpr, eA.gpr, e₁.gpr, e₂.other _ (by decide), eA.other _ (by decide), e₁.other _ (by decide), h.edi,
      h.ebx, and_mask (by omega_using [hc, h2a]) hs31, mod_low (by omega_using [hj]), BitVec.ofNat_mul_ofNat,
      BitVec.add_comm]
  have g₃ : ∀ r, r ≠ .edx → u₃.gpr r = s.gpr r := fun r hr => by
    rw [e₃.other _ hr, e₂.other _ hr, eA.other _ hr, e₁.other _ hr]
  have m₃ : u₃.mem = s.mem := by rw [e₃.mem, e₂.mem, eA.mem, e₁.mem]
  have r₃ : u₃.rd = s.rd := by rw [e₃.rd, e₂.rd, eA.rd, e₁.rd]
  have w₃ : u₃.wr = s.wr := by rw [e₃.wr, e₂.wr, eA.wr, e₁.wr]
  have eN : ∀ k', 4 * j * p.n + (Layout.oN + p.n * k') = Layout.oN + (4 * j + k') * p.n := fun k' => by
    rw [Nat.add_mul, Nat.mul_comm k' p.n]; omega_using []
  let Q : Nat → State → Prop := fun k' v => (∀ r, r ≠ .eax → v.gpr r = u₃.gpr r) ∧ v.rd = u₃.rd ∧ v.wr = u₃.wr ∧
    Frame ([Pt.s (Layout.oN + 4 * j * p.n) (4 * p.n)].map (Pt.reg (lay p stack s₀))) s.mem v.mem ∧
    ∀ k'' < k', bytesAt v.mem (at' (Sa s₀) (Layout.oN + (4 * j + k'') * p.n)) p.n = nd p s₀ (lx p tt u j + k'') 0
  refine flatMap_wp Q 4 (fun k' hk' v is Q' ⟨gv, rv, wv, fv, nv⟩ kv => ?_) u₃ _ _
    ⟨fun _ _ => rfl, rfl, rfl, by rw [m₃]; exact Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun v ⟨gv, rv, wv, fv, nv⟩ => ?_
  · -- lane `k'` to node `4j + k'`
    have hA : Layout.laneA k' = 3296 + 128 * k' := laneA_eq k'
    have hkn : p.n * k' + p.n ≤ 4 * p.n := by
      have := Nat.mul_le_mul_left p.n (show k' + 1 ≤ 4 by omega_using [hk']); rw [Nat.mul_succ] at this
      rw [Nat.mul_comm 4]; exact this
    have eT : ∀ i, i ≤ p.n → addr (Sb s₀ + BitVec.ofNat 32 (4 * j * p.n)) (Layout.oN + p.n * k' + i) =
        at' (Sa s₀) (Layout.oN + 4 * j * p.n + p.n * k' + i) := fun i hi => by
      rw [addr_reg (by rw [oN_eq]; omega_using [fit, hjn, hkn, hi])]; congr 2; omega_using []
    have eT0 : addr (Sb s₀ + BitVec.ofNat 32 (4 * j * p.n)) (Layout.oN + p.n * k') =
        at' (Sa s₀) (Layout.oN + 4 * j * p.n + p.n * k') := by
      rw [addr_reg (by rw [oN_eq]; omega_using [fit, hjn, hkn])]; congr 2; omega_using []
    have eS : ∀ i, i ≤ p.n → addr (Sb s₀) (Layout.laneA k' + (p.n + 32) + i) =
        at' (Sa s₀) (Layout.laneA k' + p.n + 32 + i) := fun i hi => by
      rw [addr_scr fit (by omega_using [hA, hk', hn32, hi]),
        show Layout.laneA k' + (p.n + 32) + i = Layout.laneA k' + p.n + 32 + i by omega_using []]
    have eS0 : addr (Sb s₀) (Layout.laneA k' + (p.n + 32)) = at' (Sa s₀) (Layout.laneA k' + p.n + 32) := by
      rw [addr_scr fit (by omega_using [hA, hk', hn32]),
        show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega_using []]
    refine copy_wp (t := .edx) (sr := .ebx) (by decide) (by decide) (by rw [gv _ (by decide), hdx])
      (by rw [gv _ (by decide), g₃ _ (by decide), h.ebx]) (by rw [hT, oN_eq]; omega_using [fit, hjn, hkn, e4])
      (by omega_using [fit, hA, hk', hn32, e4])
      (by
        rw [rv, wv, r₃, w₃]
        exact inR_app (in_scr hscr fit (by omega_using [hA, hk', hn32, e4]) (by rw [e4]; rcases hp.n with h | h <;> omega_using [h])))
      (by
        rw [wv, w₃, eT0]
        exact ⟨_, hscr, Offset.contains_base _ (by simp only [scratchLen]; rw [oN_eq]; omega_using [hjn, hkn, e4])
          (by rw [oN_eq]; omega_using [hjn, hkn, e4])⟩)
      (by
        rw [eT0, eS0, e4]
        exact Offset.disjoint _ (.inr (by rw [oN_eq]; omega_using [hA, hk', hn32])) (by rw [oN_eq]; omega_using [hjn, hkn])
          (by omega_using [hA, hk', hn32]))
      fun v' g' r' w' f' c' => kv v' ⟨fun r hr => by rw [g' _ hr, gv _ hr], by rw [r', rv], by rw [w', wv], ?_,
        fun k'' hk'' => ?_⟩
    · rw [eT0, e4] at f'
      refine fv.trans (f'.sub fun r hr => ?_)
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨Pt.reg (lay p stack s₀) (.s (Layout.oN + 4 * j * p.n) (4 * p.n)),
        List.mem_map_of_mem (List.mem_singleton_self _), Offset.sub _ (by omega_using []) (by omega_using [hkn])⟩
    · rw [eT0, eS0, e4] at c'
      rw [eT0, e4] at f'
      by_cases e : k'' = k'
      · subst e
        have eA : Layout.oN + 4 * j * p.n + p.n * k'' = Layout.oN + (4 * j + k'') * p.n := by
          rw [Nat.add_mul, Nat.mul_comm k'' p.n]; omega_using []
        rw [← eA, c', keepR h₀ fv hokN (by omega_using [hA, hk', hn32, oSigTmp_eq])
          (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apS, oN_eq]; omega_using [hA, hk', hn32])]
        exact h.msg k'' hk'
      · have hlt : k'' < k' := by omega_using [hk'', e]
        have h1 : (4 * j + k'') * p.n + p.n ≤ 4 * j * p.n + p.n * k' := by
          rw [← Nat.succ_mul, Nat.mul_comm p.n k', ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega_using [hlt])
        rw [keep1 f' (.inl (by omega_using [h1])) (by rw [oN_eq]; omega_using [hjn, hkn])
          (by rw [oN_eq]; omega_using [h1, hjn, hkn])]
        exact nv k'' hlt
  · -- the next group
    refine Wp.wp_addi fun v₁ e₁ => Wp.wp_mov fun vM eM => Wp.wp_andi fun vA eA' =>
      Wp.wp_cmpi fun v₂ e₂ _ z₂ => WP.block_nil ⟨?_, ?_⟩
    · have hb : v₂.gpr .edi = BitVec.ofNat 32 (u * 2 ^ sA p + 4 * (j + 1)) := by
        rw [e₂.gpr, eA'.other _ (by decide), eM.other _ (by decide), e₁.gpr, gv _ (by decide), g₃ _ (by decide), h.edi,
          show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, BitVec.ofNat_add_ofNat]
        congr 1
      have gs : ∀ r, r ≠ .eax → r ≠ .edx → r ≠ .edi → v₂.gpr r = s.gpr r := fun r h₁ h₂ h₃ => by
        rw [e₂.gpr, eA'.other _ h₁, eM.other _ h₁, e₁.other _ h₃, gv _ h₁, g₃ _ h₂]
      have fr : Frame ([Pt.s (Layout.oN + 4 * j * p.n) (4 * p.n)].map (Pt.reg (lay p stack s₀))) s.mem v₂.mem := by
        rw [e₂.mem, eA'.mem, eM.mem, e₁.mem]; exact fv
      have hapS : ∀ (o l : Nat), (o + l ≤ Layout.oN + 4 * j * p.n ∨ Layout.oN + 4 * j * p.n + 4 * p.n ≤ o) →
          ∀ x ∈ [Pt.s (Layout.oN + 4 * j * p.n) (4 * p.n)], x.apS o l := fun o l h x hx => by
        simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apS]; omega_using [h]
      refine ⟨⟨⟨by rw [gs _ (by decide) (by decide) (by decide), h.esp], by rw [gs _ (by decide) (by decide) (by decide), h.ebx],
        by rw [e₂.rd, eA'.rd, eM.rd, e₁.rd, rv, r₃, h.rd], by rw [e₂.wr, eA'.wr, eM.wr, e₁.wr, wv, w₃, h.wr]⟩,
        by rw [gs _ (by decide) (by decide) (by decide), h.esi], hb⟩,
        KL.frame h₀ hp hst htt (Nat.le_of_lt hu) h.kl (Frame.pts fr fun x hx => ?_), ?_, ?_⟩
      · simp only [List.mem_singleton] at hx; subst hx
        exact ⟨.s Layout.oN (32 * Layout.nodeSlots), by simp [leafL], Pt.sub_s _ (by omega_using [])
          (by rw [nodeSlots_eq]; omega_using [hjn])⟩
      · rw [show u * 2 ^ sA p + 4 * (j + 1) = u * 2 ^ sA p + 4 * j + 4 by omega_using []]
        exact (keepRG h₀ fr hokN (o := tt * D p + 0) (by
          have hD : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
          have hnD : p.n ≤ D p := Nat.le_mul_of_pos_left p.n (show 0 < p.a + 1 by omega_using [])
          omega_using [hD, hnD]) (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial)).trans h.sk
      · intro i hi
        by_cases hi' : i < 4 * j
        · have h1 : i * p.n + p.n ≤ 4 * j * p.n := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi'
          rw [keepR h₀ fr hokN (by rw [oN_eq, oSigTmp_eq]; omega_using [h1, hjn]) (hapS _ _ (.inl (by omega_using [h1])))]
          exact h.nodes i hi'
        · obtain ⟨k'', rfl⟩ : ∃ k'', i = 4 * j + k'' := ⟨i - 4 * j, by omega_using [hi']⟩
          rw [e₂.mem, eA'.mem, eM.mem, e₁.mem, nv k'' (by omega_using [hi]), lx]; congr 1; omega_using []
    · show v₂.zf.map (!·) = _
      have es : (2 : Nat) ^ Impl.SlhDsa.X86.Fors.s p.a = 2 ^ sA p := rfl
      rw [z₂, eA'.gpr, eM.gpr, e₁.gpr, gv _ (by decide), g₃ _ (by decide), h.edi,
        show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, BitVec.ofNat_add_ofNat, and_mask (by omega_using [hc, h2a]) hs31,
        es, Nat.add_assoc]
      by_cases hl : j + 1 < 2 ^ sA p / 4
      · rw [mod_low (by omega_using [hl, h4s]), decide_eq_true hl]
        have : BitVec.ofNat 32 (4 * j + 4) ≠ 0 := fun e => by
          have := congrArg BitVec.toNat e
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hj, hs9])] at this
          simp at this
        simpa using this
      · rw [show 4 * j + 4 = 2 ^ sA p by omega_using [hl, hj, h4s], decide_eq_false hl,
          show (u * 2 ^ sA p + 2 ^ sA p) % 2 ^ sA p = 0 by simp]
        simp

end

end VG.Proof.SlhDsa.X86.ForsS
