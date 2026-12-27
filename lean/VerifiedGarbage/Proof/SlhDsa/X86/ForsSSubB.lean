module

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSSubA
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.ForsSpec

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, a subtree's heights

What a subtree's call of `levels` gives (`SA_of`): its root, and the nodes
of the tree's authentication path it has XORed in; its root to the subtree
roots (`bH3_wp`), and the next subtree (`bSE_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)
open VG.Proof.SlhDsa (upNodes pick xorB)
open VG.Proof.SlhDsa.X86_64.Fors (acc)

theorem nodesAt_getD (p : Params) (m : Mem) (a : Addr) {c j : Nat} (hj : j < c) :
    (nodesAt p m a c).getD j [] = bytesAt m (a + BitVec.ofNat 64 (j * p.n)) p.n := by
  simp only [nodesAt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]

theorem mul_pow_div {u s r : Nat} (h : r ≤ s) : u * 2 ^ s / 2 ^ r = u * 2 ^ (s - r) := by
  rw [show 2 ^ s = 2 ^ (s - r) * 2 ^ r by rw [← Nat.pow_add, Nat.sub_add_cancel h], ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (Nat.two_pow_pos r)]

section
variable (p stack) (s₀ : State)

/-- After a subtree's `levels`. -/
structure SA (tt u : Nat) (s : State) : Prop extends RB s₀ s where
  esi : s.gpr .esi = BitVec.ofNat 32 tt
  edi : s.gpr .edi = BitVec.ofNat 32 (u * 2 ^ sA p)
  ks : KS p stack s₀ tt s.mem
  auth : AuthF p s₀ tt (u + 1) s.mem
  high : HighF p s₀ tt s.mem
  subRoots : SubRootsF p s₀ tt u s.mem
  sk : SkF p s₀ tt ((u + 1) * 2 ^ sA p) s.mem
  root : bytesAt s.mem (at' (Sa s₀) Layout.oN) p.n = nd p s₀ (tt * 2 ^ (p.a - sA p) + u) (sA p)

/-- Right after a subtree's call of `levels`, with `u·2^s` in variable 1. -/
structure SAm (tt u : Nat) (s : State) : Prop extends RB s₀ s where
  esi : s.gpr .esi = BitVec.ofNat 32 tt
  v1 : s.mem.readW (at' (Sa s₀) (Layout.oVar 2 1)) 32 = BitVec.ofNat 32 (u * 2 ^ sA p)
  ks : KS p stack s₀ tt s.mem
  auth : AuthF p s₀ tt (u + 1) s.mem
  high : HighF p s₀ tt s.mem
  subRoots : SubRootsF p s₀ tt u s.mem
  sk : SkF p s₀ tt ((u + 1) * 2 ^ sA p) s.mem
  root : bytesAt s.mem (at' (Sa s₀) Layout.oN) p.n = nd p s₀ (tt * 2 ^ (p.a - sA p) + u) (sA p)

/-- After the subtree's root is with the others. -/
structure SB (tt u : Nat) (s : State) : Prop extends RB s₀ s where
  esi : s.gpr .esi = BitVec.ofNat 32 tt
  edi : s.gpr .edi = BitVec.ofNat 32 (u * 2 ^ sA p)
  kl : KL p stack s₀ tt (u + 1) s.mem
  sk : SkF p s₀ tt ((u + 1) * 2 ^ sA p) s.mem

end

set_option hygiene false in
/-- Apartness from `lvP`'s parts. -/
local macro "lv_ap" : tactic => `(tactic| (
  intro x hx
  simp only [lvP, lanesA, workL, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with ((⟨_, _, rfl⟩ | rfl | rfl | rfl) | rfl | rfl | rfl | rfl) <;>
    simp only [Pt.apS, Pt.apG, laneA_eq, oFrame_eq, oN_eq, oKeccak_eq, nodeSlots_eq, oRoots_eq] <;>
    first | trivial | omega_arith))

section
variable {p stack} {s₀ : State} (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

omit hp hst h₀ in
/-- `lvP` within `subL`. -/
theorem lvP_sub {tt z0 h : Nat} (hzh : z0 + h ≤ p.a) :
    ∀ x ∈ lvP p stack s₀ tt z0 h, ∃ y ∈ subL p stack s₀ tt,
      Region.Sub (x.reg (lay p stack s₀)) (y.reg (lay p stack s₀)) := by
  have hs : ∀ y ∈ subL p stack s₀ tt, ∃ y' ∈ subL p stack s₀ tt,
      Region.Sub (y.reg (lay p stack s₀)) (y'.reg (lay p stack s₀)) := fun y hy => ⟨y, hy, fun _ h => h⟩
  intro x hx
  simp only [lvP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (h | h) | rfl | rfl | rfl | rfl
  · exact hs _ (by simp only [subL, List.mem_append]; exact .inl (.inl h))
  · exact hs _ (by simp only [subL, List.mem_append]; exact .inl (.inr h))
  · exact hs _ (by simp [subL])
  · exact hs _ (by simp [subL])
  · refine ⟨.g (tt * D p) (D p), by simp [subL], Pt.sub_g _ (by omega_using []) ?_⟩
    have := Nat.mul_le_mul_right p.n (show z0 + h + 1 ≤ p.a + 1 by omega_using [hzh])
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
    have eD : D p = (p.a + 1) * p.n := rfl
    omega_using [this, eD]
  · exact hs _ (by simp [subL])

theorem lvP_ok {tt z0 h : Nat} (htt : tt < p.k) (hzh : z0 + h ≤ p.a) :
    ∀ x ∈ lvP p stack s₀ tt z0 h, x.Ok (lay p stack s₀) := by
  have hn : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hD : tt * D p + D p ≤ p.forsSigLen := by
    rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hA : p.n + z0 * p.n + h * p.n ≤ D p := by
    have := Nat.mul_le_mul_right p.n (show z0 + h + 1 ≤ p.a + 1 by omega_using [hzh])
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this; simp only [D]; omega_using [this]
  intro x hx
  simp only [lvP, lanesA, workL, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with ((⟨k, hk, rfl⟩ | rfl | rfl | rfl) | rfl | rfl | rfl | rfl) <;>
    simp only [Pt.Ok, laneA_eq, oFrame_eq, oN_eq, oKeccak_eq, nodeSlots_eq, oSigTmp_eq] <;> try omega_arith
  · simp only [lay]; omega_using [hD, hA]
  · exact below_inner (by omega_using [hst]) h₀.R.sp

/-- What the subtree's `levels` gives. -/
theorem SA_of {tt u : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) {s s' : State}
    (H : SQ p stack s₀ tt u s)
    (L : LvPost p stack tt 0 (sA p) (tt * 2 ^ p.a + u * 2 ^ sA p) (u * 2 ^ sA p) (ixS p s₀ tt) s₀ s s') :
    SAm p stack s₀ tt u s' := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have hun : u * p.n + p.n ≤ 1024 := by
    have rf : 2 ^ (p.a - sA p) * p.n ≤ 1024 := hp.rf
    have : (u + 1) * p.n ≤ 2 ^ (p.a - sA p) * p.n := Nat.mul_le_mul_right _ hu
    rw [Nat.succ_mul] at this; omega_using [this, rf]
  have hok := lvP_ok hp hst h₀ htt (z0 := 0) (h := sA p) (by omega_using [hs])
  have fr := L.frame
  obtain ⟨ks, hi, sr⟩ := KL.frameS h₀ hp hst htt (Nat.le_of_lt hu) H.kl.toKS H.kl.high H.kl.subRoots fr (lvP_sub (by omega_using [hs])) hok
    (by lv_ap) (by lv_ap)
  have cs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r := L.cs
  -- the nodes `levels` computes
  have hU := X86_64.Fors.up_node p (skS p s₀) (pkS p s₀) (a16S p s₀) (KP s₀) (base := tt * 2 ^ p.a + u * 2 ^ sA p)
    (z := 0) (m := sA p) (L := nodesAt p s.mem (at' (Sa s₀) Layout.oN) (2 ^ sA p))
    (by simp [nodesAt])
    (by rw [Nat.zero_add]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hs) _) (Nat.dvd_mul_left _ _))
    (fun j hj => by
      rw [nodesAt_getD p _ _ hj, Nat.pow_zero, Nat.div_one, at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact H.nodes j hj)
  rw [show FORS_TREE = 3 from rfl] at hU
  refine ⟨⟨by rw [cs _ (by decide), H.esp], by rw [cs _ (by decide), H.ebx], by rw [L.rd, H.rd], by rw [L.wr, H.wr]⟩,
    by rw [cs _ (by decide), H.esi],
    by rw [← H.v1]; exact keepRW h₀ fr hok (by rw [oVar_eq, oSigTmp_eq]; omega_using []) (by rw [oVar_eq]; lv_ap),
    ks, fun r hr => ?_, hi, sr,
    SkF.keep h₀ htt H.sk fr hok (by lv_ap), ?_⟩
  · -- the path's node of height `r`
    obtain ⟨hlen, hget⟩ := hU r (Nat.le_of_lt hr)
    have la := L.auth r hr
    have a0 := H.kl.auth r hr
    rw [show tt * D p + p.n + 0 * p.n + r * p.n = tt * D p + (p.n + r * p.n) by omega_using [], Nat.zero_add,
      mul_pow_div (Nat.le_of_lt hr)] at la
    rw [show sigT p s₀ tt (p.n + r * p.n) = Ga s₀ + BitVec.ofNat 64 (tt * D p + (p.n + r * p.n)) from rfl] at a0 ⊢
    rw [la, a0, X86_64.Fors.pick_eq hlen (fun x => nd p s₀ (tt * 2 ^ (p.a - r) + x) r) fun j hj => by
      rw [hget j hj, Nat.zero_add, Proof.SlhDsa.div_two_pow_of_le (Nat.le_trans (Nat.le_of_lt hr) hs),
        mul_pow_div (Nat.le_of_lt hr), Nat.add_assoc]; rfl]
    exact X86_64.Fors.acc_succ p (skS p s₀) (pkS p s₀) (a16S p s₀) (KP s₀) hn32 tt (ixS p s₀ tt) (sA p) p.a r u
  · -- the subtree's root
    obtain ⟨-, hget⟩ := hU (sA p) (Nat.le_refl _)
    rw [L.root, hget 0 (by rw [Nat.sub_self]; decide), Nat.zero_add, Proof.SlhDsa.div_two_pow_of_le hs,
      mul_pow_div (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    rfl

omit hp hst in
/-- `edi` reloaded from variable 1. -/
theorem reload_wp {tt u : Nat} {s : State} (h : SAm p stack s₀ tt u s) :
    WP isa (.block [.mov .edi (.mem (Impl.SlhDsa.X86.Fors.var 1))]) s (SA p stack s₀ tt u) := by
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have eV : addr (Sb s₀) (Layout.oVar 2 1) = at' (Sa s₀) (Layout.oVar 2 1) :=
    addr_scr fit (by rw [oVar_eq]; omega_using [])
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := h.scr h₀
  refine wp_ldm (b := .ebx) h.ebx (inR_app (in_scr (d := Layout.oVar 2 1) hscr fit (by rw [oVar_eq]; omega_using []) (by decide)))
    fun v e => WP.block_nil ?_
  have m : v.mem = s.mem := e.mem
  have gs : ∀ r, r ≠ .edi → v.gpr r = s.gpr r := fun r hr => e.other _ hr
  exact ⟨⟨by rw [gs _ (by decide), h.esp], by rw [gs _ (by decide), h.ebx], by rw [e.rd, h.rd], by rw [e.wr, h.wr]⟩,
    by rw [gs _ (by decide), h.esi], by rw [e.gpr, eV, h.v1], by rw [m]; exact h.ks, by rw [m]; exact h.auth,
    by rw [m]; exact h.high, by rw [m]; exact h.subRoots, by rw [m]; exact h.sk, by rw [m]; exact h.root⟩

omit hst in
/-- The subtree's root to the subtree roots. -/
theorem bH3_wp {tt u : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) {s : State} (h : SA p stack s₀ tt u s)
    (hst : 36 ≤ stack) : WP isa (.block (bH3 p)) s (SB p stack s₀ tt u) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have e4 : 4 * (p.n / 4) = p.n := by rcases hp.n with h | h <;> omega_using [h]
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have hs6 : 6 ≤ sA p := by have := hp.a6; simp only [sA, Impl.SlhDsa.X86.Fors.s]; omega_using [this]
  have hs9 : sA p ≤ 9 := Nat.min_le_right _ _
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have a14 := hp.a14
  have hun : u * p.n + p.n ≤ 1024 := by
    have rf : 2 ^ (p.a - sA p) * p.n ≤ 1024 := hp.rf
    have : (u + 1) * p.n ≤ 2 ^ (p.a - sA p) * p.n := Nat.mul_le_mul_right _ hu
    rw [Nat.succ_mul] at this; omega_using [this, rf]
  have e : 2 ^ (p.a - sA p) * 2 ^ sA p = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
  have h1 : u * 2 ^ sA p + 2 ^ sA p ≤ 2 ^ p.a := by rw [← Nat.succ_mul, ← e]; exact Nat.mul_le_mul_right _ hu
  have ha : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) a14
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := h.scr h₀
  have hs0 : ¬ Impl.SlhDsa.X86.Fors.s p.a = 0 := by
    have : Impl.SlhDsa.X86.Fors.s p.a = sA p := rfl; omega_using [this, hs6]
  simp only [bH3, hs0, ↓reduceIte, Impl.SlhDsa.X86.mulN, LL, Impl.SlhDsa.X86.Shake.layout, List.cons_append,
    List.nil_append]
  refine wp_mov fun u₁ e₁ => wp_shr (by have : Impl.SlhDsa.X86.Fors.s p.a = sA p := rfl; omega_using [this, hs6, hs9])
    fun u₂ e₂ _ => wp_imul3 fun u₃ e₃ => wp_add fun u₄ e₄ _ => ?_
  have hu1 : u ≤ u * 2 ^ sA p := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hsh : (BitVec.ofNat 32 (u * 2 ^ sA p) >>> Impl.SlhDsa.X86.Fors.s p.a) = BitVec.ofNat 32 u := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, toNat_ofNat32 (by omega_using [h1, ha]), Nat.shiftRight_eq_div_pow,
      toNat_ofNat32 (by omega_using [h1, ha, hu1]), show Impl.SlhDsa.X86.Fors.s p.a = sA p from rfl,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have d₄ : u₄.gpr .edx = Sb s₀ + BitVec.ofNat 32 (u * p.n) := by
    rw [e₄.gpr, e₃.gpr, e₂.gpr, e₁.gpr, e₃.other _ (by decide), e₂.other _ (by decide), e₁.other _ (by decide),
      h.edi, h.ebx, hsh, BitVec.ofNat_mul_ofNat, BitVec.add_comm]
  have g₄ : ∀ r, r ≠ .edx → u₄.gpr r = s.gpr r := fun r hr => by
    rw [e₄.other _ hr, e₃.other _ hr, e₂.other _ hr, e₁.other _ hr]
  have m₄ : u₄.mem = s.mem := by rw [e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  have r₄ : u₄.rd = s.rd := by rw [e₄.rd, e₃.rd, e₂.rd, e₁.rd]
  have w₄ : u₄.wr = s.wr := by rw [e₄.wr, e₃.wr, e₂.wr, e₁.wr]
  have hT : (Sb s₀ + BitVec.ofNat 32 (u * p.n)).toNat = (Sb s₀).toNat + u * p.n := toNat_add32 (by
    omega_using [fit, hun])
  have eT : ∀ i, i ≤ p.n → addr (Sb s₀ + BitVec.ofNat 32 (u * p.n)) (Layout.oRoots + i) =
      at' (Sa s₀) (Layout.oRoots + u * p.n + i) := fun i hi => by
    rw [addr_reg (by rw [oRoots_eq]; omega_using [fit, hun, hi])]; congr 2; omega_using []
  have eT0 : addr (Sb s₀ + BitVec.ofNat 32 (u * p.n)) Layout.oRoots = at' (Sa s₀) (Layout.oRoots + u * p.n) := by
    have := eT 0 (Nat.zero_le _); rwa [Nat.add_zero, Nat.add_zero] at this
  have eS0 : addr (Sb s₀) Layout.oN = at' (Sa s₀) Layout.oN := addr_scr fit (by rw [oN_eq]; omega_using [])
  rw [← List.append_nil (Impl.SlhDsa.X86.copyWords _ _ _ _ _)]
  refine copy_wp (t := .edx) (sr := .ebx) (d₂ := Layout.oRoots) (d₁ := Layout.oN) (w := p.n / 4) (by decide) (by decide) d₄ (by rw [g₄ _ (by decide), h.ebx])
    (by rw [hT, oRoots_eq]; omega_using [fit, hun, e4]) (by rw [oN_eq]; omega_using [fit, e4, hn32])
    (by
      rw [r₄, w₄]
      exact inR_app (in_scr hscr fit (by rw [oN_eq]; omega_using [e4, hn32]) (by rw [e4]; rcases hp.n with h | h <;> omega_using [h])))
    (by
      rw [w₄, eT0]
      exact ⟨_, hscr, Offset.contains_base _ (by simp only [scratchLen]; rw [oRoots_eq]; omega_using [hun, e4])
        (by rw [oRoots_eq]; omega_using [hun, e4])⟩)
    (by
      rw [eT0, eS0, e4]
      exact Offset.disjoint _ (.inr (by rw [oN_eq, oRoots_eq]; omega_using [hn32]))
        (by rw [oRoots_eq]; omega_using [hun]) (by rw [oN_eq]; omega_using [hn32]))
    fun v g' r' w' f' c' => WP.block_nil ?_
  rw [eT0, e4] at f'
  rw [eT0, eS0, e4, m₄] at c'
  have fr : Frame ([Pt.s (Layout.oRoots + u * p.n) p.n].map (Pt.reg (lay p stack s₀))) s.mem v.mem := by
    rw [← m₄]; exact f'
  have hok : ∀ x ∈ [Pt.s (Layout.oRoots + u * p.n) p.n], x.Ok (lay p stack s₀) := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, oRoots_eq, oSigTmp_eq]; omega_using [hun]
  have hap1 : ∀ x ∈ [Pt.s (Layout.oRoots + u * p.n) p.n], ∀ o l, x.apG o l := fun x hx o l => by
    simp only [List.mem_singleton] at hx; subst hx; trivial
  obtain ⟨ks, hi, sr⟩ := KL.frameS h₀ hp hst htt (Nat.le_of_lt hu) h.ks h.high h.subRoots fr
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨.s Layout.oRoots 1024, by simp [subL], Pt.sub_s _ (Nat.le_add_right _ _) (by omega_using [hun])⟩)
    hok (fun x hx => hap1 x hx _ _)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apS]; omega_using [])
  have gs : ∀ r, r ≠ .eax → r ≠ .edx → v.gpr r = s.gpr r := fun r h₁ h₂ => by rw [g' r h₁, g₄ r h₂]
  refine ⟨⟨by rw [gs _ (by decide) (by decide), h.esp], by rw [gs _ (by decide) (by decide), h.ebx],
      by rw [r', r₄, h.rd], by rw [w', w₄, h.wr]⟩, by rw [gs _ (by decide) (by decide), h.esi],
    by rw [gs _ (by decide) (by decide), h.edi],
    ⟨ks, AuthF.keep h₀ htt h.auth fr hok (fun x hx => hap1 x hx _ _), hi, fun w hw => ?_⟩,
    SkF.keep h₀ htt h.sk fr hok (fun x hx => hap1 x hx _ _)⟩
  by_cases hwu : w < u
  · exact sr w hwu
  · rw [show w = u by omega_using [hw, hwu], ← h.root, ← c']

omit hst h₀ in
/-- The next subtree. -/
theorem bSE_wp {tt u : Nat} (hu : u < 2 ^ (p.a - sA p)) {s : State} (h : SB p stack s₀ tt u s) :
    WP isa (.block (bSE p)) s fun s' => SI p stack s₀ tt (u + 1) s' ∧
      isa.eval .ne s' = some (decide (u + 1 < 2 ^ (p.a - sA p))) := by
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have a14 := hp.a14
  have e : 2 ^ (p.a - sA p) * 2 ^ sA p = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
  have h1 : (u + 1) * 2 ^ sA p ≤ 2 ^ p.a := by rw [← e]; exact Nat.mul_le_mul_right _ hu
  have ha : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) a14
  simp only [bSE]
  refine wp_addi fun v₁ e₁ => wp_cmpi fun v₂ e₂ _ z₂ => WP.block_nil ⟨?_, ?_⟩
  · have gs : ∀ r, r ≠ .edi → v₂.gpr r = s.gpr r := fun r hr => by rw [e₂.gpr, e₁.other _ hr]
    have m₂ : v₂.mem = s.mem := by rw [e₂.mem, e₁.mem]
    refine ⟨⟨by rw [gs _ (by decide), h.esp], by rw [gs _ (by decide), h.ebx], by rw [e₂.rd, e₁.rd, h.rd],
      by rw [e₂.wr, e₁.wr, h.wr]⟩, by rw [gs _ (by decide), h.esi], ?_, by rw [m₂]; exact h.kl, by rw [m₂]; exact h.sk⟩
    rw [e₂.gpr, e₁.gpr, h.edi, BitVec.ofNat_add_ofNat, Nat.succ_mul]
  · show v₂.zf.map (!·) = _
    have es : (2 : Nat) ^ Impl.SlhDsa.X86.Fors.s p.a = 2 ^ sA p := rfl
    have hpos : 0 < 2 ^ sA p := Nat.two_pow_pos _
    rw [z₂, e₁.gpr, h.edi, BitVec.ofNat_add_ofNat, Option.map_some, Proof.MlKem.X86.sub_beq_zero, es,
      ← Nat.add_one_mul, toNat_ofNat32 (by omega_using [h1, ha]), toNat_ofNat32 (by omega_using [ha])]
    by_cases hl : u + 1 < 2 ^ (p.a - sA p)
    · have : (u + 1) * 2 ^ sA p < 2 ^ (p.a - sA p) * 2 ^ sA p := Nat.mul_lt_mul_of_pos_right hl hpos
      rw [decide_eq_true hl, decide_eq_false (by omega_using [this, e])]; rfl
    · rw [show u + 1 = 2 ^ (p.a - sA p) by omega_using [hl, hu], e, decide_eq_true rfl,
        decide_eq_false (Nat.lt_irrefl _)]; rfl

end

end VG.Proof.SlhDsa.X86.ForsS
