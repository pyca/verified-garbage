module

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSSubB
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.Fld
import VerifiedGarbage.Proof.SlhDsa.ForsSpec

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, a tree's start

The trees' invariant (`TI`), and a tree's first block: its index to frame
2's variable 0 (`bR1_wp`), its part of the signature zeroed (`bR2_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)
open VG.Proof.SlhDsa.X86_64.Fors (acc)

section
variable (p stack) (s₀ : State)

/-- Before tree `tt`. -/
structure TI (tt : Nat) (s : State) : Prop extends RB s₀ s where
  esi : s.gpr .esi = BitVec.ofNat 32 tt
  kt : KT p stack s₀ s.mem
  trees : TreesF p s₀ tt s.mem
  roots : RootsF p s₀ tt s.mem

/-- With the tree's index in frame 2's variable 0. -/
structure TR (tt : Nat) (s : State) : Prop extends TI p stack s₀ tt s where
  var0 : Var0F p s₀ tt s.mem

end

/-- `n` stores of a zero `eax` at `edx`. -/
theorem zero_wp {u : State} {is : List Instr} {Q : State → Prop} {G : BitVec 32} {W : Nat}
    (hd : u.gpr .edx = G) (ha : u.gpr .eax = 0) (fitG : G.toNat + 4 * W ≤ 2 ^ 32)
    (hout : ∀ i < W, InRegions u.wr (addr G (4 * i)) 4)
    (k : ∀ u', u'.gpr = u.gpr → u'.rd = u.rd → u'.wr = u.wr → Frame [⟨G.setWidth 64, 4 * W⟩] u.mem u'.mem →
      bytesAt u'.mem (G.setWidth 64) (4 * W) = List.replicate (4 * W) 0 → WP isa (.block is) u' Q) :
    WP isa (.block ((List.range W).map (fun w => .store (Impl.MlKem.X86.at_ .edx (4 * w)) .eax) ++ is)) u Q := by
  rw [List.map_eq_flatMap]
  let P : Nat → State → Prop := fun i u' => u'.gpr = u.gpr ∧ u'.rd = u.rd ∧ u'.wr = u.wr ∧
    Frame [⟨G.setWidth 64, 4 * W⟩] u.mem u'.mem ∧ bytesAt u'.mem (G.setWidth 64) (4 * i) = List.replicate (4 * i) 0
  refine flatMap_wp P W (fun i hi u₁ is₁ Q₁ ⟨g₁, r₁, w₁, f₁, b₁⟩ k₁ => ?_) u is Q
    ⟨rfl, rfl, rfl, Frame.refl _ _, by simp [bytesAt]⟩ fun u' ⟨g, r, w', f, b⟩ => k u' g r w' f b
  have eT : addr G (4 * i) = G.setWidth 64 + BitVec.ofNat 64 (4 * i) := by
    have := addr_add (X := G) (d := 0) (e := 4 * i) (by omega_using [fitG, hi])
    rw [Nat.zero_add] at this; rw [this]; simp only [addr]; rw [BitVec.add_zero]
  refine wp_stm (b := .edx) (by rw [g₁, hd]) (by rw [w₁]; exact hout i hi) fun u₂ e₂ => k₁ u₂ ?_
  have hw : 4 * W < 2 ^ 64 := by omega_using [fitG]
  refine ⟨by rw [e₂.gpr, g₁], by rw [e₂.rd, r₁], by rw [e₂.wr, w₁], ?_, ?_⟩
  · rw [e₂.mem]
    exact f₁.writeW (List.mem_singleton_self _) _ (by
      rw [eT]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hw, hi]))
  · rw [e₂.mem, show 4 * (i + 1) = 4 * i + 4 by omega_using [], Proof.MlKem.bytesAt_add, ← List.replicate_append_replicate]
    congr 1
    · rw [← b₁]
      refine Proof.MlKem.bytesAt_congr fun j hj => ?_
      rw [eT]; exact wW_ne _ _ _ (.inl hj) (by omega_using [hw, hi]) (by omega_using [hw, hj, hi])
    · rw [g₁, ha, eT]
      apply List.ext_getElem (by simp [bytesAt])
      intro j h₁ h₂
      simp only [bytesAt, List.getElem_map, List.getElem_range, List.getElem_replicate]
      rw [List.length_replicate] at h₂
      rw [wW_at _ _ _ h₂]
      simp

section
variable {p stack} {s₀ : State} (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

/-- The tree's index to frame 2's variable 0. -/
theorem bR1_wp {tt : Nat} (htt : tt < p.k) {s : State} (h : TI p stack s₀ tt s) :
    WP isa (.block bR1) s (TR p stack s₀ tt) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have hk := hp.k33
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := h.scr h₀
  simp only [bR1, Impl.SlhDsa.X86.Fors.var]
  refine wp_mov fun u₁ e₁ => wp_imul3 fun u₂ e₂ => wp_add fun u₃ e₃ _ => ?_
  have a₃ : u₃.gpr .eax = Sb s₀ + BitVec.ofNat 32 (8 * tt) := by
    rw [e₃.gpr, e₂.gpr, e₁.gpr, e₂.other _ (by decide), e₁.other _ (by decide), h.esi, h.ebx,
      show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, BitVec.ofNat_mul_ofNat, BitVec.add_comm, Nat.mul_comm]
  have g₃ : ∀ r, r ≠ .eax → u₃.gpr r = s.gpr r := fun r hr => by
    rw [e₃.other _ hr, e₂.other _ hr, e₁.other _ hr]
  have m₃ : u₃.mem = s.mem := by rw [e₃.mem, e₂.mem, e₁.mem]
  have r₃ : u₃.rd = s.rd := by rw [e₃.rd, e₂.rd, e₁.rd]
  have w₃ : u₃.wr = s.wr := by rw [e₃.wr, e₂.wr, e₁.wr]
  have eF : addr (Sb s₀ + BitVec.ofNat 32 (8 * tt)) Layout.oFidx = at' (Sa s₀) (Layout.oFidx + 8 * tt) := by
    rw [addr_reg (by rw [oFidx_eq]; omega_using [fit, htt, hk]), Nat.add_comm]
  have eV : addr (Sb s₀) (Layout.oVar 2 0) = at' (Sa s₀) (Layout.oVar 2 0) :=
    addr_scr fit (by rw [oVar_eq]; omega_using [])
  refine wp_ldm (b := .eax) a₃ (by
      rw [r₃, w₃, eF]
      exact inR_app ⟨_, hscr, Offset.contains_base _ (by simp only [scratchLen]; rw [oFidx_eq]; omega_using [htt, hk])
        (by rw [oFidx_eq]; omega_using [htt, hk])⟩) fun u₄ e₄ =>
    wp_stm (b := .ebx) (by rw [e₄.other _ (by decide), g₃ _ (by decide), h.ebx])
      (by rw [e₄.wr, w₃]; exact in_scr hscr fit (by rw [oVar_eq]; omega_using []) (by decide)) fun u₅ e₅ => WP.block_nil ?_
  have v₅ : u₅.gpr .eax = BitVec.ofNat 32 (ixS p s₀ tt) := by
    rw [e₅.gpr, e₄.gpr, eF, m₃]; exact h.kt.fidx tt htt
  have fr : Frame ([Pt.s (Layout.oVar 2 0) 4].map (Pt.reg (lay p stack s₀))) s.mem u₅.mem := by
    rw [e₅.mem, e₄.mem, m₃, eV]; exact wframe _ _ _
  have hok : ∀ x ∈ [Pt.s (Layout.oVar 2 0) 4], x.Ok (lay p stack s₀) := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, oVar_eq, oSigTmp_eq]; omega_using []
  have gs : ∀ r, r ≠ .eax → u₅.gpr r = s.gpr r := fun r hr => by rw [e₅.gpr, e₄.other _ hr, g₃ _ hr]
  refine ⟨⟨⟨by rw [gs _ (by decide), h.esp], by rw [gs _ (by decide), h.ebx], by rw [e₅.rd, e₄.rd, r₃, h.rd],
      by rw [e₅.wr, e₄.wr, w₃, h.wr]⟩, by rw [gs _ (by decide), h.esi],
    KT.frame h₀ hp hst h.kt (Frame.pts fr fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact ⟨_, by simp [treeL], fun _ h => h⟩),
    fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · have hD : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
    have h1 : t * D p + D p ≤ tt * D p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
    rw [← h.trees t ht]
    exact keepRG h₀ fr hok (by omega_using [hD, h1]) (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial)
  · have h1 : t * p.n + p.n ≤ p.k * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega_using [ht, htt])
    have hkn := hp.kn
    rw [← h.roots t ht]
    exact keepR h₀ fr hok (by rw [laneB_eq, oSigTmp_eq]; omega_using [h1, hkn, hn32])
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apS, oVar_eq, laneB_eq]; omega_using [])
  · show u₅.mem.readW (at' (Sa s₀) (Layout.oVar 2 0)) 32 = _
    rw [e₅.mem, e₄.mem, eV, Mem.readW_writeW_self32, e₄.gpr, eF, m₃]; exact h.kt.fidx tt htt

omit hst in
/-- The tree's part of the signature zeroed, and its first subtree. -/
theorem bR2_wp {tt : Nat} (htt : tt < p.k) {s : State} (h : TR p stack s₀ tt s)
    (hd : s.gpr .edx = Gb s₀ + BitVec.ofNat 32 (tt * D p)) (hst : 36 ≤ stack) :
    WP isa (.block (bR2 p)) s (SI p stack s₀ tt 0) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have e4 : 4 * ((p.a + 1) * p.n / 4) = D p := by
    have : p.n % 4 = 0 := by rcases hp.n with h | h <;> omega_using [h]
    have : (p.a + 1) * p.n % 4 = 0 := by rw [Nat.mul_mod, this, Nat.mul_zero]
    show _ = (p.a + 1) * p.n; omega_using [this]
  have gfit : (Gb s₀).toNat + p.forsSigLen ≤ 2 ^ 32 := by
    have := h₀.R.out_fit; simp only [Proof.MlKem.X86.toNat_setWidth64] at this; exact this
  have hD : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hT : (Gb s₀ + BitVec.ofNat 32 (tt * D p)).toNat = (Gb s₀).toNat + tt * D p := toNat_add32 (by
    have : 0 < D p := Nat.mul_pos (Nat.succ_pos _) (by rcases hp.n with h | h <;> omega_using [h])
    omega_using [gfit, hD, this])
  have eG : (Gb s₀ + BitVec.ofNat 32 (tt * D p)).setWidth 64 = sigT p s₀ tt 0 := by
    rw [Proof.MlKem.X86.ea_off (by
      have : 0 < D p := Nat.mul_pos (Nat.succ_pos _) (by rcases hp.n with h | h <;> omega_using [h])
      omega_using [gfit, hD, this])]
    rfl
  have hsig : (⟨Ga s₀, p.forsSigLen⟩ : Region) ∈ s.wr := h.sig h₀
  simp only [bR2, LL, Impl.SlhDsa.X86.Shake.layout, List.cons_append, List.nil_append]
  refine wp_movi fun u₁ e₁ => zero_wp (G := Gb s₀ + BitVec.ofNat 32 (tt * D p))
    (by rw [e₁.other _ (by decide), hd]) e₁.gpr (by rw [hT, e4]; omega_using [gfit, hD])
    (fun i hi => ?_) fun u₂ g₂ r₂ w₂ f₂ z₂ => wp_movi fun u₃ e₃ => WP.block_nil ?_
  · rw [e₁.wr]
    have eA : addr (Gb s₀ + BitVec.ofNat 32 (tt * D p)) (4 * i) = Ga s₀ + BitVec.ofNat 64 (tt * D p + 4 * i) :=
      Proof.MlKem.X86.addr_add (by rw [Nat.add_assoc]; omega_using [gfit, hD, hi, e4])
    rw [eA]
    exact ⟨_, hsig, Offset.contains_base _ (by omega_using [hD, hi, e4]) (by omega_using [hD, hi, e4, gfit])⟩
  · rw [e4, eG] at f₂ z₂
    rw [e₁.mem] at f₂
    have fr : Frame ([Pt.g (tt * D p) (D p)].map (Pt.reg (lay p stack s₀))) s.mem u₃.mem := by
      rw [e₃.mem]; exact f₂
    have hok : ∀ x ∈ [Pt.g (tt * D p) (D p)], x.Ok (lay p stack s₀) := fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, lay]; omega_using [hD]
    have gs : ∀ r, r ≠ .eax → r ≠ .edi → u₃.gpr r = s.gpr r := fun r h₁ h₂ => by
      rw [e₃.other _ h₂, g₂, e₁.other _ h₁]
    have zz : ∀ o l, o + l ≤ D p → bytesAt u₃.mem (sigT p s₀ tt o) l = toByte 0 l := fun o l hl => by
      rw [toByte_zero, e₃.mem]
      have key := z₂
      rw [show D p = o + (l + (D p - o - l)) by omega_using [hl], Proof.MlKem.bytesAt_add, Proof.MlKem.bytesAt_add,
        ← List.replicate_append_replicate, ← List.replicate_append_replicate] at key
      obtain ⟨-, key⟩ := List.append_inj key (by simp [bytesAt])
      obtain ⟨key, -⟩ := List.append_inj key (by simp [bytesAt])
      rw [← key, show sigT p s₀ tt o = sigT p s₀ tt 0 + BitVec.ofNat 64 o by
        show _ = Ga s₀ + BitVec.ofNat 64 (tt * D p + 0) + _; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_zero]]
    have hs : sA p ≤ p.a := Nat.min_le_left _ _
    have hpn : ∀ r, r < p.a → p.n + r * p.n + p.n ≤ D p := fun r hr => by
      have := Nat.mul_le_mul_right p.n (show r + 1 + 1 ≤ p.a + 1 by omega_using [hr])
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this; show _ ≤ (p.a + 1) * p.n; omega_using [this]
    refine ⟨⟨by rw [gs _ (by decide) (by decide), h.esp], by rw [gs _ (by decide) (by decide), h.ebx],
        by rw [e₃.rd, r₂, e₁.rd, h.rd], by rw [e₃.wr, w₂, e₁.wr, h.wr]⟩, by rw [gs _ (by decide) (by decide), h.esi],
      by rw [e₃.gpr, Nat.zero_mul]; rfl,
      ⟨⟨KT.frame h₀ hp hst h.kt (Frame.pts fr fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx
          exact ⟨.g 0 p.forsSigLen, by simp [treeL], Pt.sub_g _ (Nat.zero_le _) (by omega_using [hD])⟩),
        fun t ht => ?_, fun t ht => ?_, ?_⟩, fun r hr => ?_, fun r h₁ h₂ => ?_, fun v hv => absurd hv (Nat.not_lt_zero _)⟩, ?_⟩
    · have h1 : t * D p + D p ≤ tt * D p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
      rw [← h.trees t ht]
      exact keepRG h₀ fr hok (by omega_using [hD, h1]) (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apG]; omega_using [h1])
    · have h1 : t * p.n + p.n ≤ p.k * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega_using [ht, htt])
      have hkn := hp.kn
      rw [← h.roots t ht]
      exact keepR h₀ fr hok (by rw [laneB_eq, oSigTmp_eq]; omega_using [h1, hkn, hn32])
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial)
    · show u₃.mem.readW (at' (Sa s₀) (Layout.oVar 2 0)) 32 = _
      rw [← h.var0]
      exact keepRW h₀ fr hok (by rw [oVar_eq, oSigTmp_eq]; omega_using [])
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial)
    · rw [zz _ _ (hpn r (by omega_using [hr, hs])), X86_64.Fors.acc_zero]
    · exact zz _ _ (hpn r h₂)
    · show bytesAt u₃.mem (sigT p s₀ tt 0) p.n = _
      rw [Nat.zero_mul, ite_eq_right (Nat.not_lt_zero _)]
      exact zz 0 p.n (by have := hpn 0 (by have := hp.a6; omega_using [this]); omega_using [this])

end

end VG.Proof.SlhDsa.X86.ForsS
