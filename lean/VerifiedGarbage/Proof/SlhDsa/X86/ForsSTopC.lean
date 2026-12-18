module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSTopB
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, a tree's root and the next tree

The tree's root to lane 0 of the lanes `B`, its part of the signature
complete (`bT3_wp`), and the next tree (`bRE_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)

section
variable {p stack} {s₀ : State} (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

omit hp hst h₀ in
theorem rootOff_bounds : Layout.oN ≤ Impl.SlhDsa.X86.Fors.rootOff p.a ∧
    Impl.SlhDsa.X86.Fors.rootOff p.a + 32 ≤ Layout.oDigest := by
  unfold Impl.SlhDsa.X86.Fors.rootOff
  split <;> simp only [oN_eq, oRoots_eq, oDigest_eq] <;> omega_using []

/-- The tree's root to lane 0 of the lanes `B`. -/
theorem bT3_wp {tt : Nat} (htt : tt < p.k) {s : State} (h : TS p stack s₀ tt s) :
    WP isa (.block (bT3 p)) s (TE p stack s₀ tt) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have e4 : 4 * (p.n / 4) = p.n := by rcases hp.n with h | h <;> omega_using [h]
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have hkn := hp.kn
  have hk := hp.k33
  have htn : tt * p.n + p.n ≤ p.k * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  obtain ⟨ro1, ro2⟩ := rootOff_bounds (p := p)
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := h.scr h₀
  simp only [bT3, Impl.SlhDsa.X86.mulN, LL, Impl.SlhDsa.X86.Shake.layout, Layout.msgOff, List.cons_append,
    List.nil_append]
  refine wp_mov fun u₁ e₁ => wp_imul3 fun u₂ e₂ => wp_add fun u₃ e₃ _ => ?_
  have d₃ : u₃.gpr .edx = Sb s₀ + BitVec.ofNat 32 (tt * p.n) := by
    rw [e₃.gpr, e₂.gpr, e₁.gpr, e₂.other _ (by decide), e₁.other _ (by decide), h.esi, h.ebx, BitVec.ofNat_mul_ofNat,
      BitVec.add_comm]
  have g₃ : ∀ r, r ≠ .edx → u₃.gpr r = s.gpr r := fun r hr => by
    rw [e₃.other _ hr, e₂.other _ hr, e₁.other _ hr]
  have m₃ : u₃.mem = s.mem := by rw [e₃.mem, e₂.mem, e₁.mem]
  have r₃ : u₃.rd = s.rd := by rw [e₃.rd, e₂.rd, e₁.rd]
  have w₃ : u₃.wr = s.wr := by rw [e₃.wr, e₂.wr, e₁.wr]
  have hT : (Sb s₀ + BitVec.ofNat 32 (tt * p.n)).toNat = (Sb s₀).toNat + tt * p.n := toNat_add32 (by
    omega_using [fit, htn, hkn])
  have eT : ∀ i, i ≤ p.n → addr (Sb s₀ + BitVec.ofNat 32 (tt * p.n)) (Layout.laneB 0 + (p.n + 32) + i) =
      at' (Sa s₀) (Layout.laneB 0 + p.n + 32 + tt * p.n + i) := fun i hi => by
    rw [addr_reg (by rw [laneB_eq]; omega_using [fit, htn, hkn, hi, hn32])]; congr 2; omega_using []
  have eT0 : addr (Sb s₀ + BitVec.ofNat 32 (tt * p.n)) (Layout.laneB 0 + (p.n + 32)) =
      at' (Sa s₀) (Layout.laneB 0 + p.n + 32 + tt * p.n) := by
    have := eT 0 (Nat.zero_le _); rwa [Nat.add_zero, Nat.add_zero] at this
  have eS0 : addr (Sb s₀) (Impl.SlhDsa.X86.Fors.rootOff p.a) = at' (Sa s₀) (Impl.SlhDsa.X86.Fors.rootOff p.a) :=
    addr_scr fit (by rw [oDigest_eq] at ro2; omega_using [ro2])
  rw [← List.append_nil (Impl.SlhDsa.X86.copyWords _ _ _ _ _)]
  refine copy_wp (t := .edx) (sr := .ebx) (d₂ := Layout.laneB 0 + (p.n + 32))
    (d₁ := Impl.SlhDsa.X86.Fors.rootOff p.a) (w := p.n / 4) (by decide) (by decide) d₃ (by rw [g₃ _ (by decide), h.ebx])
    (by rw [hT, laneB_eq]; omega_using [fit, htn, hkn, e4, hn32]) (by rw [oDigest_eq] at ro2; omega_using [fit, e4, hn32, ro2])
    (fun i hi => by
      rw [r₃, w₃]
      exact inR_app (in_scr hscr fit (by rw [oDigest_eq] at ro2; omega_using [hi, e4, hn32, ro2]) (by decide)))
    (fun i hi => by
      rw [w₃, eT _ (by omega_using [hi, e4])]
      exact ⟨_, hscr, Offset.contains_base _ (by simp only [scratchLen]; rw [laneB_eq]; omega_using [htn, hkn, hi, e4, hn32])
        (by rw [laneB_eq]; omega_using [htn, hkn, hi, e4, hn32])⟩)
    (by
      rw [eT0, eS0, e4]
      exact Offset.disjoint _ (.inl (by rw [laneB_eq]; rw [oN_eq] at ro1; omega_using [htn, hkn, hn32, ro1]))
        (by rw [laneB_eq]; omega_using [htn, hkn, hn32]) (by rw [oDigest_eq] at ro2; omega_using [hn32, ro2]))
    fun v g' r' w' f' c' => WP.block_nil ?_
  rw [eT0, e4] at f'
  rw [eT0, eS0, e4, m₃] at c'
  have fr : Frame ([Pt.s (Layout.laneB 0 + p.n + 32 + tt * p.n) p.n].map (Pt.reg (lay p stack s₀))) s.mem v.mem := by
    rw [← m₃]; exact f'
  have hok : ∀ x ∈ [Pt.s (Layout.laneB 0 + p.n + 32 + tt * p.n) p.n], x.Ok (lay p stack s₀) := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, laneB_eq, oSigTmp_eq]; omega_using [htn, hkn, hn32]
  have hD : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have gs : ∀ r, r ≠ .eax → r ≠ .edx → v.gpr r = s.gpr r := fun r h₁ h₂ => by rw [g' r h₁, g₃ r h₂]
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have e : 2 ^ (p.a - sA p) * 2 ^ sA p = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
  refine ⟨⟨by rw [gs _ (by decide) (by decide), h.esp], by rw [gs _ (by decide) (by decide), h.ebx],
      by rw [r', r₃, h.rd], by rw [w', w₃, h.wr]⟩, by rw [gs _ (by decide) (by decide), h.esi],
    KT.frame h₀ hp hst h.ks.toKT (Frame.pts fr fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨.s (Layout.laneB 0 + p.n + 32) (p.k * p.n), by simp [treeL], Pt.sub_s _ (Nat.le_add_right _ _)
        (by omega_using [htn])⟩), fun t ht => ?_, fun t ht => ?_⟩
  · by_cases htt' : t < tt
    · rw [← h.ks.trees t htt']
      have h1 : t * D p + D p ≤ tt * D p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt'
      exact keepRG h₀ fr hok (by omega_using [hD, h1]) (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial)
    · rw [show t = tt by omega_using [ht, htt']]
      rw [show sigT p s₀ tt 0 = Ga s₀ + BitVec.ofNat 64 (tt * D p + 0) from rfl, keepRG h₀ fr hok (by omega_using [hD])
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial)]
      have sk := h.sk
      rw [e] at sk
      exact tree_part sk h.auth
  · by_cases htt' : t < tt
    · rw [← h.ks.roots t htt']
      have h1 : t * p.n + p.n ≤ tt * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt'
      exact keepR h₀ fr hok (by rw [laneB_eq, oSigTmp_eq]; omega_using [h1, htn, hkn, hn32])
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apS]; omega_using [h1])
    · rw [show t = tt by omega_using [ht, htt'], c']
      exact h.root

omit hst h₀ in
/-- The next tree. -/
theorem bRE_wp {tt : Nat} (htt : tt < p.k) {s : State} (h : TE p stack s₀ tt s) :
    WP isa (.block (bRE p)) s fun s' => TI p stack s₀ (tt + 1) s' ∧
      isa.eval .ne s' = some (decide (tt + 1 < p.k)) := by
  have hk := hp.k33
  simp only [bRE]
  refine wp_addi fun v₁ e₁ => wp_cmpi fun v₂ e₂ _ z₂ => WP.block_nil ⟨?_, ?_⟩
  · have gs : ∀ r, r ≠ .esi → v₂.gpr r = s.gpr r := fun r hr => by rw [e₂.gpr, e₁.other _ hr]
    have m₂ : v₂.mem = s.mem := by rw [e₂.mem, e₁.mem]
    refine ⟨⟨by rw [gs _ (by decide), h.esp], by rw [gs _ (by decide), h.ebx], by rw [e₂.rd, e₁.rd, h.rd],
      by rw [e₂.wr, e₁.wr, h.wr]⟩, ?_, by rw [m₂]; exact h.kt, by rw [m₂]; exact h.trees, by rw [m₂]; exact h.roots⟩
    rw [e₂.gpr, e₁.gpr, h.esi, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.ofNat_add_ofNat]
  · show v₂.zf.map (!·) = _
    rw [z₂, e₁.gpr, h.esi, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, BitVec.ofNat_add_ofNat, Option.map_some,
      Proof.MlKem.X86.sub_beq_zero, toNat_ofNat32 (by omega_using [htt, hk]), toNat_ofNat32 (by omega_using [hk])]
    by_cases hl : tt + 1 < p.k
    · rw [decide_eq_true hl, decide_eq_false (by omega_using [hl])]; rfl
    · rw [decide_eq_false hl, decide_eq_true (by omega_using [hl, htt])]; rfl

end

end VG.Proof.SlhDsa.X86.ForsS
