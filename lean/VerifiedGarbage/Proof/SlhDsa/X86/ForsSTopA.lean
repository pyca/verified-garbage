module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSTreeA
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, the heights above the subtrees

For `s < a`, the block before the tree's call of `levels` over its subtree
roots: the roots copied to the nodes, frame 4's variables (`bT1_wp`), the
arguments (`bT2_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)

/-- A slice of equal byte strings. -/
theorem bytesAt_slice {m m' : Mem} {A B : Addr} {L o l : Nat} (h : bytesAt m A L = bytesAt m' B L)
    (hl : o + l ≤ L) : bytesAt m (A + BitVec.ofNat 64 o) l = bytesAt m' (B + BitVec.ofNat 64 o) l := by
  rw [show L = o + (l + (L - o - l)) by omega_using [hl], Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add,
    Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add] at h
  obtain ⟨-, h⟩ := List.append_inj h (by simp [bytesAt])
  exact (List.append_inj h (by simp [bytesAt])).1

section
variable (p stack) (s₀ : State)

/-- The tree's subtree roots at the nodes, with frame 4's variables for its
`levels`. -/
structure TP (tt : Nat) (s : State) : Prop extends RB s₀ s where
  esi : s.gpr .esi = BitVec.ofNat 32 tt
  ks : KS p stack s₀ tt s.mem
  auth : AuthF p s₀ tt (2 ^ (p.a - sA p)) s.mem
  high : HighF p s₀ tt s.mem
  sk : SkF p s₀ tt (2 ^ (p.a - sA p) * 2 ^ sA p) s.mem
  nodes : ∀ v < 2 ^ (p.a - sA p),
    bytesAt s.mem (at' (Sa s₀) (Layout.oN + v * p.n)) p.n = nd p s₀ (tt * 2 ^ (p.a - sA p) + v) (sA p)
  v0 : varAt s.mem (Sa s₀) 4 0 = ixS p s₀ tt / 2 ^ sA p
  v5 : varAt s.mem (Sa s₀) 4 5 = 0
  v6 : varAt s.mem (Sa s₀) 4 6 = tt * 2 ^ (p.a - sA p - 1)
  v7 : varAt s.mem (Sa s₀) 4 7 = 3
  v8 : varAt s.mem (Sa s₀) 4 8 = KP s₀

/-- With the arguments of `levels`. -/
structure TQ (tt : Nat) (s : State) : Prop extends TP p stack s₀ tt s where
  eax : s.gpr .eax = Sb s₀ + BitVec.ofNat 32 Layout.oN
  ecx : s.gpr .ecx = BitVec.ofNat 32 (2 ^ (p.a - sA p))
  edx : s.gpr .edx = BitVec.ofNat 32 (sA p)
  ebp : s.gpr .ebp = Gb s₀ + BitVec.ofNat 32 (tt * D p + p.n + sA p * p.n)

end

section
variable {p stack} {s₀ : State}

theorem TQ.lvc {tt : Nat} (hlt : sA p < p.a) {s : State} (h : TQ p stack s₀ tt s) :
    LvC p stack tt (sA p) (p.a - sA p) (tt * 2 ^ p.a) 0 (ixS p s₀ tt) s₀ s := by
  refine ⟨h.toRB, h.ks.gf, h.eax, h.ecx, h.edx, h.ebp, h.v0, by rw [h.v5, Nat.zero_div], ?_, h.v7, h.v8⟩
  rw [h.v6, mul_pow_div (by omega_using [hlt]), Nat.sub_sub]

variable (hps : PSet p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)
include hps hst h₀

/-- The subtree roots to the nodes, and frame 4's variables. -/
theorem bT1_wp {tt : Nat} (htt : tt < p.k) (hlt : sA p < p.a) {s : State}
    (h : SI p stack s₀ tt (2 ^ (p.a - sA p)) s) : WP isa (.block (bT1 p)) s (TP p stack s₀ tt) := by
  have hp := hps.pf
  have hne : p.a - sA p - 1 ≠ 0 := by
    rcases hps with rfl | rfl | rfl | rfl <;> revert hlt <;> decide
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have rf : 2 ^ (p.a - sA p) * p.n ≤ 1024 := hp.rf
  have e4 : 4 * (2 ^ (p.a - sA p) * p.n / 4) = 2 ^ (p.a - sA p) * p.n := by
    have : p.n % 4 = 0 := by rcases hp.n with h | h <;> omega_using [h]
    have : 2 ^ (p.a - sA p) * p.n % 4 = 0 := by rw [Nat.mul_mod, this, Nat.mul_zero]
    omega_using [this]
  have hs6 : 6 ≤ sA p := by have := hp.a6; simp only [sA, Impl.SlhDsa.X86.Fors.s]; omega_using [this]
  have hs9 : sA p ≤ 9 := Nat.min_le_right _ _
  have a14 := hp.a14
  have hk2 : p.k * 2 ^ p.a ≤ 2 ^ 19 := hp.k2a
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := h.scr h₀
  have es : Impl.SlhDsa.X86.Fors.s p.a = sA p := rfl
  have hne' : ¬ p.a - Impl.SlhDsa.X86.Fors.s p.a - 1 = 0 := hne
  simp only [bT1, hne', ↓reduceIte, LL, Impl.SlhDsa.X86.Shake.layout, List.append_assoc, List.cons_append,
    List.nil_append]
  have eN : addr (Sb s₀) Layout.oN = at' (Sa s₀) Layout.oN := addr_scr fit (by rw [oN_eq]; omega_using [])
  have eR : addr (Sb s₀) Layout.oRoots = at' (Sa s₀) Layout.oRoots := addr_scr fit (by rw [oRoots_eq]; omega_using [])
  refine copy_wp (t := .ebx) (sr := .ebx) (d₂ := Layout.oN) (d₁ := Layout.oRoots) (w := 2 ^ (p.a - sA p) * p.n / 4)
    (by decide) (by decide) h.ebx h.ebx (by rw [oN_eq]; omega_using [fit, rf, e4]) (by rw [oRoots_eq]; omega_using [fit, rf, e4])
    (inR_app (in_scr hscr fit (by rw [oRoots_eq]; omega_using [rf, e4]) (by rw [e4]; exact Nat.mul_pos (Nat.two_pow_pos _) (by rcases hp.n with h | h <;> omega_using [h]))))
    (in_scr hscr fit (by rw [oN_eq]; omega_using [rf, e4]) (by rw [e4]; exact Nat.mul_pos (Nat.two_pow_pos _) (by rcases hp.n with h | h <;> omega_using [h])))
    (by
      rw [eN, eR, e4]
      exact Offset.disjoint _ (.inl (by rw [oN_eq, oRoots_eq]; omega_using [rf]))
        (by rw [oN_eq]; omega_using [rf]) (by rw [oRoots_eq]; omega_using [rf]))
    fun u₁ g₁ r₁ w₁ f₁ c₁ => ?_
  rw [eN, e4] at f₁
  rw [eN, eR, e4] at c₁
  have hix := ixS_lt (p := p) (s₀ := s₀) tt
  have ha : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) a14
  have hscr₁ : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ u₁.wr := by rw [w₁]; exact hscr
  have dV : ∀ q ∈ [(⟨at' (Sa s₀) Layout.oN, 2 ^ (p.a - sA p) * p.n⟩ : Region)],
      Region.Disjoint ⟨at' (Sa s₀) (Layout.oVar 2 0), 4⟩ q := fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    exact Offset.disjoint _ (.inl (by rw [oVar_eq, oN_eq]; omega_using [])) (by rw [oVar_eq]; omega_using [])
      (by rw [oN_eq]; omega_using [rf])
  have ho : Layout.oVar 2 0 + 4 ≤ 65536 := by rw [oVar_eq]; omega_using []
  refine wp_ldm (b := .ebx) (o := Layout.oVar 2 0) (by rw [g₁ _ (by decide), h.ebx])
      (by rw [r₁, w₁]; exact inR_app (in_scr hscr fit ho (by decide))) fun u₂ e₂ =>
    wp_shr (by omega_using [hs6, hs9, es]) fun u₃ e₃ _ => wp_mov fun u₄ e₄ => wp_imul3 fun u₅ e₅ => ?_
  have m₅ : u₅.mem = u₁.mem := by rw [e₅.mem, e₄.mem, e₃.mem, e₂.mem]
  have g₅ : ∀ r, r ≠ .eax → r ≠ .ecx → u₅.gpr r = s.gpr r := fun r h₁ h₂ => by
    rw [e₅.other _ h₂, e₄.other _ h₂, e₃.other _ h₁, e₂.other _ h₁, g₁ _ h₁]
  have a₅ : (u₅.gpr .eax).toNat = ixS p s₀ tt / 2 ^ sA p := by
    rw [e₅.other _ (by decide), e₄.other _ (by decide), e₃.gpr, e₂.gpr, addr_scr fit (by omega_using [ho]),
      readW_of_bytes (m' := s.mem) (b := at' (Sa s₀) (Layout.oVar 2 0))
        (Proof.MlKem.bytesAt_frame f₁ dV (by decide)), h.kl.var0, BitVec.toNat_ushiftRight,
      toNat_ofNat32 (by omega_using [hix, ha]), Nat.shiftRight_eq_div_pow, es]
  have c₅ : (u₅.gpr .ecx).toNat = tt * 2 ^ (p.a - sA p - 1) := by
    have : 2 ^ (p.a - sA p - 1) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega_using [a14])
    have : tt * 2 ^ (p.a - sA p - 1) ≤ 33 * 2 ^ 14 := Nat.mul_le_mul (by have := hp.k33; omega_using [this, htt]) this
    rw [e₅.gpr, e₄.gpr, e₃.other _ (by decide), e₂.other _ (by decide), g₁ _ (by decide), h.esi, BitVec.ofNat_mul_ofNat, es,
      toNat_ofNat32 (by omega_using [this])]
  have dF : Region.Disjoint ⟨at' (Sa s₀) (Layout.oFrame 4), 128⟩ (argsR s₀ 2) :=
    (h₀.R.args_scr.symm.sub_left (Offset.sub_base _ (by simp only [scratchLen]; rw [oFrame_eq]; omega_using [])))
  have dN : Region.Disjoint ⟨at' (Sa s₀) Layout.oN, 2 ^ (p.a - sA p) * p.n⟩ (argsR s₀ 2) :=
    (h₀.R.args_scr.symm.sub_left (Offset.sub_base _ (by simp only [scratchLen]; rw [oN_eq]; omega_using [rf])))
  rw [← List.append_nil (Impl.SlhDsa.X86.Tree.setParams _ _ _ _ _)]
  refine setParams_wp fit (by rw [g₅ _ (by decide) (by decide), h.ebx]) (by rw [e₅.wr, e₄.wr, e₃.wr, e₂.wr]; exact hscr₁)
    (v0 := u₅.gpr .eax) (v5 := 0) (v6 := u₅.gpr .ecx) (v7 := 3) (v8 := arg s₀ 1) (MovV.reg .eax u₅)
    (fun w g r wr f => MovV.imm 0 w) (fun w g r wr f => ?_) (fun w g r wr f => MovV.imm 3 w) (fun w g r wr f => ?_)
    fun v g r wr f ⟨x0, x5, x6, x7, x8⟩ => WP.block_nil ?_
  · have := MovV.reg .ecx w; rwa [g _ (by decide)] at this
  · have hb : w.gpr .esp = Eb s₀ := by rw [g _ (by decide), g₅ _ (by decide) (by decide), h.esp]
    have := MovV.mem (b := .esp) (o := 20 + 4 * 1) hb
      (by rw [r, wr, e₅.rd, e₄.rd, e₃.rd, e₂.rd, e₅.wr, e₄.wr, e₃.wr, e₂.wr, r₁, w₁]; exact h.argIn h₀ (by decide))
    have hc := Proof.MlKem.X86.arg_contains (s₀ := s₀) (by decide : 1 < 2) h₀.R.sp'
    rwa [addr_arg, readW_of_bytes (m' := u₅.mem) (b := argAddr s₀ 1) (Proof.MlKem.bytesAt_frame f (fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        exact (dF.sub_right (Proof.MlKem.X86.sub_of_contains hc)).symm) (by decide)), m₅,
      readW_of_bytes (m' := s.mem) (b := argAddr s₀ 1) (Proof.MlKem.bytesAt_frame f₁ (fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        exact (dN.sub_right (Proof.MlKem.X86.sub_of_contains hc)).symm) (by decide)),
      h.kl.gf.arg hp hst h₀ (by decide)] at this
  · have fr : Frame ([Pt.s Layout.oN (2 ^ (p.a - sA p) * p.n), Pt.s (Layout.oFrame 4) 128].map
        (Pt.reg (lay p stack s₀))) s.mem v.mem := by
      have := Frame.app (Y := lay p stack s₀) (ps := [Pt.s Layout.oN (2 ^ (p.a - sA p) * p.n)])
        (qs := [Pt.s (Layout.oFrame 4) 128]) f₁ (by rw [← m₅]; exact f)
      exact this
    have hok : ∀ x ∈ [Pt.s Layout.oN (2 ^ (p.a - sA p) * p.n), Pt.s (Layout.oFrame 4) 128], x.Ok (lay p stack s₀) :=
      fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp only [Pt.Ok, oN_eq, oFrame_eq, oSigTmp_eq] <;> omega_using [rf]
    have hapG : ∀ x ∈ [Pt.s Layout.oN (2 ^ (p.a - sA p) * p.n), Pt.s (Layout.oFrame 4) 128], ∀ o l, x.apG o l :=
      fun x hx o l => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> trivial
    obtain ⟨ks, hi, -⟩ := KL.frameS h₀ hp hst htt (Nat.le_refl _) h.kl.toKS h.kl.high h.kl.subRoots fr
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨.s Layout.oN (32 * Layout.nodeSlots), by simp [subL],
            Pt.sub_s _ (Nat.le_refl _) (by rw [nodeSlots_eq]; omega_using [rf])⟩
        · exact ⟨_, by simp [subL], fun _ h => h⟩) hok (fun x hx => hapG x hx _ _)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp only [Pt.apS, oN_eq, oFrame_eq, oRoots_eq] <;> omega_using [rf])
    have gs : ∀ r, r ≠ .eax → r ≠ .ecx → v.gpr r = s.gpr r := fun r h₁ h₂ => by rw [g r h₁, g₅ r h₁ h₂]
    refine ⟨⟨by rw [gs _ (by decide) (by decide), h.esp], by rw [gs _ (by decide) (by decide), h.ebx],
        by rw [r, e₅.rd, e₄.rd, e₃.rd, e₂.rd, r₁, h.rd], by rw [wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, w₁, h.wr]⟩,
      by rw [gs _ (by decide) (by decide), h.esi], ks,
      AuthF.keep h₀ htt h.kl.auth fr hok (fun x hx => hapG x hx _ _), hi,
      SkF.keep h₀ htt h.sk fr hok (fun x hx => hapG x hx _ _), fun w hw => ?_,
      by rw [x0, a₅], by rw [x5]; rfl, by rw [x6, c₅], by rw [x7]; rfl, x8⟩
    have hw' : w * p.n + p.n ≤ 2 ^ (p.a - sA p) * p.n := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hw
    have fV : Frame [⟨at' (Sa s₀) (Layout.oFrame 4), 128⟩] u₁.mem v.mem := by rw [← m₅]; exact f
    rw [Proof.MlKem.bytesAt_frame fV (fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        exact Offset.disjoint _ (.inr (by rw [oN_eq, oFrame_eq]; omega_using [])) (by rw [oN_eq]; omega_using [hw', rf])
          (by rw [oFrame_eq]; omega_using [])) (by omega_using [hn32]),
      show at' (Sa s₀) (Layout.oN + w * p.n) = at' (Sa s₀) Layout.oN + BitVec.ofNat 64 (w * p.n) by
        rw [at', at', BitVec.add_assoc, BitVec.ofNat_add_ofNat],
      bytesAt_slice c₁ hw', at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact h.kl.subRoots w hw

omit hps hst h₀ in
/-- The arguments of `levels`, after the tree's signature. -/
theorem bT2_wp {tt : Nat} {s : State} (h : TP p stack s₀ tt s)
    (hd : s.gpr .edx = Gb s₀ + BitVec.ofNat 32 (tt * D p)) : WP isa (.block (bT2 p)) s (TQ p stack s₀ tt) := by
  simp only [bT2, Impl.SlhDsa.X86.scr, List.cons_append, List.nil_append]
  refine wp_mov fun u₁ e₁ => wp_addi fun u₂ e₂ => wp_mov fun u₃ e₃ => wp_addi fun u₄ e₄ => wp_movi fun u₅ e₅ =>
    wp_movi fun u₆ e₆ => WP.block_nil ?_
  have gs : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → r ≠ .ebp → u₆.gpr r = s.gpr r := fun r h₁ h₂ h₃ h₄ => by
    rw [e₆.other _ h₃, e₅.other _ h₂, e₄.other _ h₁, e₃.other _ h₁, e₂.other _ h₄, e₁.other _ h₄]
  have m₆ : u₆.mem = s.mem := by rw [e₆.mem, e₅.mem, e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  refine ⟨⟨⟨by rw [gs _ (by decide) (by decide) (by decide) (by decide), h.esp],
      by rw [gs _ (by decide) (by decide) (by decide) (by decide), h.ebx],
      by rw [e₆.rd, e₅.rd, e₄.rd, e₃.rd, e₂.rd, e₁.rd, h.rd], by rw [e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr, h.wr]⟩,
    by rw [gs _ (by decide) (by decide) (by decide) (by decide), h.esi],
    by rw [m₆]; exact h.ks, by rw [m₆]; exact h.auth, by rw [m₆]; exact h.high, by rw [m₆]; exact h.sk,
    by rw [m₆]; exact h.nodes, by rw [m₆]; exact h.v0, by rw [m₆]; exact h.v5, by rw [m₆]; exact h.v6,
    by rw [m₆]; exact h.v7, by rw [m₆]; exact h.v8⟩, ?_, ?_, ?_, ?_⟩
  · rw [e₆.other _ (by decide), e₅.other _ (by decide), e₄.gpr, e₃.gpr, e₂.other _ (by decide), e₁.other _ (by decide),
      h.ebx]
  · rw [e₆.other _ (by decide), e₅.gpr]
  · rw [e₆.gpr]
  · rw [e₆.other _ (by decide), e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr, e₁.gpr,
      hd, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_assoc]
    rfl

end

end VG.Proof.SlhDsa.X86.ForsS
