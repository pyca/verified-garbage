module

-- separate module: a stage of `forsSign`'s proof, so that a change to one stage rebuilds only the stages after it

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLv
public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSCodeB
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
public import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, the parameters of `levels`

Frame 4's variables a block of `Tree.setParams` sets (`setParams_wp`), what
a frame apart from the tree's path and the subtree roots keeps of the
subtrees' invariant (`KL.frameS`), and the subtree's blocks before its call
of `levels` (`bH1_wp`, `bH2_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)

/-! ## Frame 4's variables -/

theorem varAt_wself (m : Mem) (S : Addr) (i : Nat) (v : BitVec 32) :
    varAt (m.writeW (at' S (Layout.oVar 4 i)) v) S 4 i = v.toNat := by
  simp only [varAt]; rw [Mem.readW_writeW_self32]

theorem varAt_wne (m : Mem) (S : Addr) {i j : Nat} (v : BitVec 32) (hij : i ≠ j) (hi : i < 16) (hj : j < 16) :
    varAt (m.writeW (at' S (Layout.oVar 4 j)) v) S 4 i = varAt m S 4 i := by
  simp only [varAt]
  exact congrArg BitVec.toNat <| readW_of_bytes (keep1 (d := Layout.oVar 4 j) (q := Layout.oVar 4 i) (wframe m _ v) (by rw [oVar_eq, oVar_eq]; omega_using [hij])
    (by rw [oVar_eq]; omega_using [hj]) (by rw [oVar_eq]; omega_using [hi]))

/-- `mov eax, x` gives `v`. -/
def MovV (x : Src) (u : State) (v : BitVec 32) : Prop :=
  ∀ (is : List Instr) (Q : State → Prop), (∀ u', Upd u u' .eax v → WP isa (.block is) u' Q) →
    WP isa (.block (.mov .eax x :: is)) u Q

theorem MovV.reg (r : Reg) (u : State) : MovV (.reg r) u (u.gpr r) := fun _ _ k => wp_mov k
theorem MovV.imm (v : BitVec 32) (u : State) : MovV (.imm v) u v := fun _ _ k => wp_movi k
theorem MovV.mem {b : Reg} {B : BitVec 32} {o : Nat} {u : State} (hb : u.gpr b = B)
    (hin : InRegions (u.rd ++ u.wr) (addr B o) 4) : MovV (.mem ⟨b, o⟩) u (u.mem.readW (addr B o) 32) :=
  fun _ _ k => wp_ldm hb hin k

section
variable {S : BitVec 32} (fit : S.toNat + 65536 ≤ 2 ^ 32)

/-- What a source gives in every state from `u` that only `eax` and
frame 4 tell apart. -/
def MovV' (S : BitVec 32) (x : Src) (u : State) (v : BitVec 32) : Prop :=
  ∀ w : State, (∀ r, r ≠ .eax → w.gpr r = u.gpr r) → w.rd = u.rd → w.wr = u.wr →
    Frame [⟨at' (S.setWidth 64) (Layout.oFrame 4), 128⟩] u.mem w.mem → MovV x w v

include fit in
/-- A store of `eax` to variable `i` of frame 4. -/
theorem stv_wp {u : State} {i : Nat} (hi : i < 16) (hb : u.gpr .ebx = S)
    (hscr : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ u.wr) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', u'.gpr = u.gpr → u'.rd = u.rd → u'.wr = u.wr →
      u'.mem = u.mem.writeW (at' (S.setWidth 64) (Layout.oVar 4 i)) (u.gpr .eax) → WP isa (.block is) u' Q) :
    WP isa (.block (.store (Impl.SlhDsa.X86.Tree.var i) .eax :: is)) u Q := by
  have ho : Layout.oVar 4 i + 4 ≤ 65536 := by rw [oVar_eq]; omega_using [hi]
  refine wp_stm (b := .ebx) hb (in_scr hscr fit ho (by decide)) fun u' e => k u' e.gpr e.rd e.wr ?_
  rw [e.mem, addr_scr fit (by omega_using [ho])]

include fit in
/-- `setParams x₀ x₅ x₆ x₇ x₈`: frame 4's variables 0, 5, 6, 7, 8. -/
theorem setParams_wp {u : State} {x0 x5 x6 x7 x8 : Src} {v0 v5 v6 v7 v8 : BitVec 32}
    (hb : u.gpr .ebx = S) (hscr : (⟨S.setWidth 64, scratchLen⟩ : Region) ∈ u.wr)
    (h0 : MovV x0 u v0) (h5 : MovV' S x5 u v5) (h6 : MovV' S x6 u v6) (h7 : MovV' S x7 u v7)
    (h8 : MovV' S x8 u v8) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', (∀ r, r ≠ .eax → u'.gpr r = u.gpr r) → u'.rd = u.rd → u'.wr = u.wr →
      Frame [⟨at' (S.setWidth 64) (Layout.oFrame 4), 128⟩] u.mem u'.mem →
      varAt u'.mem (S.setWidth 64) 4 0 = v0.toNat ∧ varAt u'.mem (S.setWidth 64) 4 5 = v5.toNat ∧
      varAt u'.mem (S.setWidth 64) 4 6 = v6.toNat ∧ varAt u'.mem (S.setWidth 64) 4 7 = v7.toNat ∧
      varAt u'.mem (S.setWidth 64) 4 8 = v8.toNat → WP isa (.block is) u' Q) :
    WP isa (.block (Impl.SlhDsa.X86.Tree.setParams x0 x5 x6 x7 x8 ++ is)) u Q := by
  let F : Region := ⟨at' (S.setWidth 64) (Layout.oFrame 4), 128⟩
  have hc : ∀ i < 16, F.Contains (at' (S.setWidth 64) (Layout.oVar 4 i)) 4 := fun i hi => by
    show Region.Contains ⟨S.setWidth 64 + BitVec.ofNat 64 (Layout.oFrame 4), 128⟩
      (S.setWidth 64 + BitVec.ofNat 64 (Layout.oVar 4 i)) 4
    rw [oVar_eq, show 2400 + 128 * 4 + 8 * i = Layout.oFrame 4 + 8 * i by rw [oFrame_eq], ← Offset.add_add]
    exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
  -- the state after `j` of the five
  let G : State → Prop := fun w => (∀ r, r ≠ .eax → w.gpr r = u.gpr r) ∧ w.rd = u.rd ∧ w.wr = u.wr ∧
    Frame [F] u.mem w.mem
  have step : ∀ {i : Nat} (hi : i < 16) {x : Src} {v : BitVec 32} {w : State} (hw : G w) (hx : MovV x w v)
      {is' : List Instr} {Q' : State → Prop}
      (k' : ∀ w', G w' → w'.mem = w.mem.writeW (at' (S.setWidth 64) (Layout.oVar 4 i)) v → WP isa (.block is') w' Q'),
      WP isa (.block (.mov .eax x :: .store (Impl.SlhDsa.X86.Tree.var i) .eax :: is')) w Q' :=
    fun {i} hi {_} {_} {w} ⟨g, r, wr, f⟩ hx {_} {_} k' => hx _ _ fun w₁ e₁ =>
      stv_wp fit hi (by rw [e₁.other _ (by decide), g _ (by decide), hb]) (by rw [e₁.wr, wr]; exact hscr)
        fun w₂ g₂ r₂ w₂' m₂ => k' w₂ ⟨fun r hr => by rw [g₂, e₁.other _ hr, g _ hr], by rw [r₂, e₁.rd, r],
          by rw [w₂', e₁.wr, wr], by rw [m₂, e₁.mem, e₁.gpr]; exact f.writeW (List.mem_singleton_self _) _ (hc i hi)⟩
          (by rw [m₂, e₁.mem, e₁.gpr])
  simp only [Impl.SlhDsa.X86.Tree.setParams, List.cons_append, List.nil_append]
  refine step (by decide) ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _⟩ h0 fun w₁ g₁ m₁ =>
    step (by decide) g₁ (h5 w₁ g₁.1 g₁.2.1 g₁.2.2.1 g₁.2.2.2) fun w₂ g₂ m₂ =>
      step (by decide) g₂ (h6 w₂ g₂.1 g₂.2.1 g₂.2.2.1 g₂.2.2.2) fun w₃ g₃ m₃ =>
      step (by decide) g₃ (h7 w₃ g₃.1 g₃.2.1 g₃.2.2.1 g₃.2.2.2) fun w₄ g₄ m₄ =>
      step (by decide) g₄ (h8 w₄ g₄.1 g₄.2.1 g₄.2.2.1 g₄.2.2.2) fun w₅ ⟨g₅, r₅, wr₅, f₅⟩ m₅ => k w₅ g₅ r₅ wr₅ f₅ ?_
  rw [m₅, m₄, m₃, m₂, m₁]
  refine ⟨?_, ?_, ?_, ?_, varAt_wself _ _ _ _⟩
  · rw [varAt_wne _ _ _ (by decide) (by decide) (by decide), varAt_wne _ _ _ (by decide) (by decide) (by decide),
      varAt_wne _ _ _ (by decide) (by decide) (by decide), varAt_wne _ _ _ (by decide) (by decide) (by decide),
      varAt_wself]
  · rw [varAt_wne _ _ _ (by decide) (by decide) (by decide), varAt_wne _ _ _ (by decide) (by decide) (by decide),
      varAt_wne _ _ _ (by decide) (by decide) (by decide), varAt_wself]
  · rw [varAt_wne _ _ _ (by decide) (by decide) (by decide), varAt_wne _ _ _ (by decide) (by decide) (by decide),
      varAt_wself]
  · rw [varAt_wne _ _ _ (by decide) (by decide) (by decide), varAt_wself]

end

/-! ## What a frame apart from the path and the subtree roots keeps -/

theorem Pt.apG_mono {x : Pt} {o l o' l' : Nat} (h : x.apG o l) (h₁ : o ≤ o') (h₂ : o' + l' ≤ o + l) : x.apG o' l' := by
  cases x with
  | g a b => simp only [Pt.apG] at h ⊢; omega_using [h, h₁, h₂]
  | s => trivial
  | k => trivial

section
variable {p stack} {s₀ : State} (h₀ : FP p stack s₀) (hp : PF p) (hst : 36 ≤ stack)
include h₀ hp hst

/-- The tree's part of `KL` but the path's nodes of the subtrees. -/
theorem KL.frameS {tt u : Nat} (htt : tt < p.k) (hu : u ≤ 2 ^ (p.a - sA p)) {ps : List Pt} {m m' : Mem}
    (hks : KS p stack s₀ tt m) (hhi : HighF p s₀ tt m) (hsr : SubRootsF p s₀ tt u m)
    (hf : Frame (ps.map (Pt.reg (lay p stack s₀))) m m')
    (hsub : ∀ x ∈ ps, ∃ y ∈ subL p stack s₀ tt, Region.Sub (x.reg (lay p stack s₀)) (y.reg (lay p stack s₀)))
    (hok : ∀ x ∈ ps, x.Ok (lay p stack s₀))
    (hH : ∀ x ∈ ps, x.apG (tt * D p + p.n + sA p * p.n) ((p.a - sA p) * p.n))
    (hR : ∀ x ∈ ps, x.apS Layout.oRoots (u * p.n)) :
    KS p stack s₀ tt m' ∧ HighF p s₀ tt m' ∧ SubRootsF p s₀ tt u m' := by
  have eD : D p = (p.a + 1) * p.n := rfl
  have h2 : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have e1 : (p.a + 1) * p.n = p.a * p.n + p.n := Nat.succ_mul _ _
  have ea : (p.a - sA p) * p.n + sA p * p.n = p.a * p.n := by rw [← Nat.add_mul, Nat.sub_add_cancel hs]
  refine ⟨KS.frame h₀ hp hst htt hks (Frame.pts hf hsub), fun r h₁ h₂ => ?_, fun v hv => ?_⟩
  · have h3 : r * p.n + p.n ≤ p.a * p.n := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega_using [h₂])
    have h4 : sA p * p.n ≤ r * p.n := Nat.mul_le_mul_right _ h₁
    rw [← hhi r h₁ h₂]
    exact keepRG h₀ hf hok (by omega_using [h2, h3, e1, eD])
      (fun x hx => Pt.apG_mono (hH x hx) (by omega_using [h4]) (by omega_using [h3, ea]))
  · have h3 : v * p.n + p.n ≤ 1024 := by
      have rf : 2 ^ (p.a - sA p) * p.n ≤ 1024 := hp.rf
      have : (v + 1) * p.n ≤ 2 ^ (p.a - sA p) * p.n := Nat.mul_le_mul_right _ (by omega_using [hv, hu])
      rw [Nat.succ_mul] at this; omega_using [this, rf]
    have h4 : v * p.n + p.n ≤ u * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv
    rw [← hsr v hv]
    exact keepR h₀ hf hok (by rw [oRoots_eq, oSigTmp_eq]; omega_using [h3])
      (fun x hx => Pt.apS_mono (hR x hx) (by omega_using []) (by omega_using [h4]))

omit hp hst in
/-- The path's nodes, apart from a frame. -/
theorem AuthF.keep {tt u : Nat} (htt : tt < p.k) {ps : List Pt} {m m' : Mem}
    (h : AuthF p s₀ tt u m) (hf : Frame (ps.map (Pt.reg (lay p stack s₀))) m m')
    (hok : ∀ x ∈ ps, x.Ok (lay p stack s₀)) (hA : ∀ x ∈ ps, x.apG (tt * D p + p.n) (sA p * p.n)) :
    AuthF p s₀ tt u m' := fun r hr => by
  have eD : D p = (p.a + 1) * p.n := rfl
  have h2 : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have e1 : (p.a + 1) * p.n = p.a * p.n + p.n := Nat.succ_mul _ _
  have h3 : r * p.n + p.n ≤ sA p * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  have h5 : sA p * p.n ≤ p.a * p.n := Nat.mul_le_mul_right _ hs
  rw [← h r hr]
  exact keepRG h₀ hf hok (by omega_using [h2, h3, h5, e1, eD])
    (fun x hx => Pt.apG_mono (hA x hx) (by omega_using []) (by omega_using [h3]))

omit hp hst in
/-- The tree's private key value, apart from a frame. -/
theorem SkF.keep {tt c : Nat} (htt : tt < p.k) {ps : List Pt} {m m' : Mem}
    (h : SkF p s₀ tt c m) (hf : Frame (ps.map (Pt.reg (lay p stack s₀))) m m')
    (hok : ∀ x ∈ ps, x.Ok (lay p stack s₀)) (hA : ∀ x ∈ ps, x.apG (tt * D p) p.n) : SkF p s₀ tt c m' := by
  have h2 : tt * D p + D p ≤ p.forsSigLen := by rw [sigLen_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hnD : p.n ≤ D p := Nat.le_mul_of_pos_left p.n (show 0 < p.a + 1 by omega_using [])
  exact (keepRG h₀ hf hok (o := tt * D p + 0) (by omega_using [h2, hnD]) hA).trans h

end

/-! ## The subtree before `levels` -/

section
variable (p stack) (s₀ : State)

/-- Before subtree `u` of tree `tt`. -/
structure SI (tt u : Nat) (s : State) : Prop extends RB s₀ s where
  esi : s.gpr .esi = BitVec.ofNat 32 tt
  edi : s.gpr .edi = BitVec.ofNat 32 (u * 2 ^ sA p)
  kl : KL p stack s₀ tt u s.mem
  sk : SkF p s₀ tt (u * 2 ^ sA p) s.mem

/-- After the subtree's leaves, with `u·2^s` back in `edi` and in variable 1
of frame 2. -/
structure LE (tt u : Nat) (s : State) : Prop extends RB s₀ s where
  esi : s.gpr .esi = BitVec.ofNat 32 tt
  edi : s.gpr .edi = BitVec.ofNat 32 (u * 2 ^ sA p)
  v1 : s.mem.readW (at' (Sa s₀) (Layout.oVar 2 1)) 32 = BitVec.ofNat 32 (u * 2 ^ sA p)
  kl : KL p stack s₀ tt u s.mem
  sk : SkF p s₀ tt (u * 2 ^ sA p + 4 * (2 ^ sA p / 4)) s.mem
  nodes : NodesF p s₀ tt (u * 2 ^ sA p) (4 * (2 ^ sA p / 4)) s.mem

/-- After the subtree's leaves, with frame 4's variables set for `levels`. -/
structure SP (tt u : Nat) (s : State) : Prop extends RB s₀ s where
  esi : s.gpr .esi = BitVec.ofNat 32 tt
  v1 : s.mem.readW (at' (Sa s₀) (Layout.oVar 2 1)) 32 = BitVec.ofNat 32 (u * 2 ^ sA p)
  kl : KL p stack s₀ tt u s.mem
  sk : SkF p s₀ tt ((u + 1) * 2 ^ sA p) s.mem
  nodes : NodesF p s₀ tt (u * 2 ^ sA p) (2 ^ sA p) s.mem
  v0 : varAt s.mem (Sa s₀) 4 0 = ixS p s₀ tt
  v5 : varAt s.mem (Sa s₀) 4 5 = u * 2 ^ sA p
  v6 : varAt s.mem (Sa s₀) 4 6 = (tt * 2 ^ p.a + u * 2 ^ sA p) / 2
  v7 : varAt s.mem (Sa s₀) 4 7 = 3
  v8 : varAt s.mem (Sa s₀) 4 8 = KP s₀

/-- With the arguments of `levels`. -/
structure SQ (tt u : Nat) (s : State) : Prop extends SP p stack s₀ tt u s where
  eax : s.gpr .eax = Sb s₀ + BitVec.ofNat 32 Layout.oN
  ecx : s.gpr .ecx = BitVec.ofNat 32 (2 ^ sA p)
  edx : s.gpr .edx = BitVec.ofNat 32 0
  edi : s.gpr .edi = Gb s₀ + BitVec.ofNat 32 (tt * D p + p.n + 0 * p.n)

end

section
variable {p stack} {s₀ : State}

theorem SQ.lvc {tt u : Nat} {s : State} (h : SQ p stack s₀ tt u s) :
    LvC p stack tt 0 (sA p) (tt * 2 ^ p.a + u * 2 ^ sA p) (u * 2 ^ sA p) (ixS p s₀ tt) s₀ s :=
  ⟨h.toRB, h.kl.gf, h.eax, h.ecx, h.edx, h.edi, by rw [h.v0, Nat.pow_zero, Nat.div_one],
    by rw [h.v5, Nat.pow_zero, Nat.div_one], by rw [h.v6, Nat.zero_add, Nat.pow_one], h.v7, h.v8⟩

theorem ixS_lt (t : Nat) : ixS p s₀ t < 2 ^ p.a := base2b_getD_lt _ _ _ _

variable (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

/-- `edi` back to the subtree's first leaf, and to variable 1. -/
theorem bH0_wp {tt u : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) {s : State}
    (h : LI p stack s₀ tt u (2 ^ sA p / 4) s) : WP isa (.block (bH0 p)) s (LE p stack s₀ tt u) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have hs6 : 6 ≤ sA p := by have := hp.a6; simp only [sA, Impl.SlhDsa.X86.Fors.s]; omega_using [this]
  have h4s : 4 * (2 ^ sA p / 4) = 2 ^ sA p := by
    have : 2 ^ sA p = 2 ^ (sA p - 2) * 4 := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega_using [hs6])]
    rw [this, Nat.mul_div_cancel _ (by decide)]; exact Nat.mul_comm _ _
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := h.scr h₀
  have eV : addr (Sb s₀) (Layout.oVar 2 1) = at' (Sa s₀) (Layout.oVar 2 1) :=
    addr_scr fit (by rw [oVar_eq]; omega_using [])
  simp only [bH0]
  refine wp_subi fun u₁ e₁ _ _ => wp_stm (b := .ebx) (by rw [e₁.other _ (by decide), h.ebx])
    (by rw [e₁.wr]; exact in_scr hscr fit (by rw [oVar_eq]; omega_using []) (by decide)) fun u₂ e₂ => WP.block_nil ?_
  have hdi : u₁.gpr .edi = BitVec.ofNat 32 (u * 2 ^ sA p) := by
    rw [e₁.gpr, h.edi, h4s, ← BitVec.ofNat_add_ofNat, BitVec.add_sub_cancel]
  have fr : Frame ([Pt.s (Layout.oVar 2 1) 4].map (Pt.reg (lay p stack s₀))) s.mem u₂.mem := by
    rw [e₂.mem, e₁.mem, eV]; exact wframe _ _ _
  have hok : ∀ x ∈ [Pt.s (Layout.oVar 2 1) 4], x.Ok (lay p stack s₀) := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, oVar_eq, oSigTmp_eq]; omega_using []
  have gs : ∀ r, r ≠ .edi → u₂.gpr r = s.gpr r := fun r hr => by rw [e₂.gpr, e₁.other _ hr]
  obtain ⟨ks, hi, sr⟩ := KL.frameS h₀ hp hst htt (Nat.le_of_lt hu) h.kl.toKS h.kl.high h.kl.subRoots fr
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨_, by simp [subL], fun _ h => h⟩) hok
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apS, oVar_eq, oRoots_eq]; omega_using [])
  refine ⟨⟨by rw [gs _ (by decide), h.esp], by rw [gs _ (by decide), h.ebx], by rw [e₂.rd, e₁.rd, h.rd],
      by rw [e₂.wr, e₁.wr, h.wr]⟩, by rw [gs _ (by decide), h.esi], by rw [e₂.gpr, hdi], ?_,
    ⟨ks, AuthF.keep h₀ htt h.kl.auth fr hok (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial),
      hi, sr⟩,
    SkF.keep h₀ htt h.sk fr hok (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial),
    NodesF.keep h₀ fr hok (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apS, oVar_eq, oN_eq]; omega_using []) hn32
      (by have : sA p ≤ 9 := Nat.min_le_right _ _
          have := Nat.pow_le_pow_right (show 0 < 2 by decide) this; omega_using [this, h4s]) h.nodes⟩
  show u₂.mem.readW (at' (Sa s₀) (Layout.oVar 2 1)) 32 = _
  rw [e₂.mem, eV, Mem.readW_writeW_self32, hdi]

/-- Frame 4's variables for the subtree's `levels`. -/
theorem bH1_wp {tt u : Nat} (htt : tt < p.k) (hu : u < 2 ^ (p.a - sA p)) {s : State}
    (h : LE p stack s₀ tt u s) : WP isa (.block (bH1 p)) s (SP p stack s₀ tt u) := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have fit : (Sb s₀).toNat + 65536 ≤ 2 ^ 32 := h₀.R.scr_fit
  have hk2 : p.k * 2 ^ p.a ≤ 2 ^ 19 := hp.k2a
  have a14 := hp.a14
  have hs6 : 6 ≤ sA p := by have := hp.a6; simp only [sA, Impl.SlhDsa.X86.Fors.s]; omega_using [this]
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have h4s : 4 * (2 ^ sA p / 4) = 2 ^ sA p := by
    have : 2 ^ sA p = 2 ^ (sA p - 2) * 4 := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega_using [hs6])]
    rw [this, Nat.mul_div_cancel _ (by decide)]; exact Nat.mul_comm _ _
  have e : 2 ^ (p.a - sA p) * 2 ^ sA p = 2 ^ p.a := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
  have h1 : u * 2 ^ sA p + 2 ^ sA p ≤ 2 ^ p.a := by rw [← Nat.succ_mul, ← e]; exact Nat.mul_le_mul_right _ hu
  have h2 : tt * 2 ^ p.a + 2 ^ p.a ≤ p.k * 2 ^ p.a := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ htt
  have hscr : (⟨(Sb s₀).setWidth 64, scratchLen⟩ : Region) ∈ s.wr := h.scr h₀
  have hix := ixS_lt (p := p) (s₀ := s₀) tt
  have ha : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) a14
  simp only [bH1, List.cons_append, List.nil_append]
  refine wp_mov fun u₁ e₁ => wp_imul3 fun u₂ e₂ => wp_add fun u₃ e₃ _ => wp_shr (by decide) fun u₄ e₄ _ => ?_
  have g₄ : ∀ r, r ≠ .ecx → u₄.gpr r = s.gpr r := fun r hr => by
    rw [e₄.other _ hr, e₃.other _ hr, e₂.other _ hr, e₁.other _ hr]
  have c₄ : (u₄.gpr .ecx).toNat = (tt * 2 ^ p.a + u * 2 ^ sA p) / 2 := by
    rw [e₄.gpr, e₃.gpr, e₂.gpr, e₁.gpr, e₂.other _ (by decide), e₁.other _ (by decide), h.esi, h.edi, BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat,
      BitVec.toNat_ushiftRight, toNat_ofNat32 (by omega_using [h1, h2, hk2]), Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have m₄ : u₄.mem = s.mem := by rw [e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  have r₄ : u₄.rd = s.rd := by rw [e₄.rd, e₃.rd, e₂.rd, e₁.rd]
  have w₄ : u₄.wr = s.wr := by rw [e₄.wr, e₃.wr, e₂.wr, e₁.wr]
  -- what a frame of frame 4 keeps
  have dF : Region.Disjoint ⟨at' (Sa s₀) (Layout.oFrame 4), 128⟩ (argsR s₀ 2) :=
    (h₀.R.args_scr.symm.sub_left (Offset.sub_base _ (by simp only [scratchLen]; rw [oFrame_eq]; omega_using [])))
  rw [← List.append_nil (Impl.SlhDsa.X86.Tree.setParams _ _ _ _ _)]
  refine setParams_wp fit (by rw [g₄ _ (by decide), h.ebx]) (by rw [w₄]; exact hscr)
    (v0 := BitVec.ofNat 32 (ixS p s₀ tt)) (v5 := BitVec.ofNat 32 (u * 2 ^ sA p)) (v6 := u₄.gpr .ecx) (v7 := 3)
    (v8 := arg s₀ 1) ?_ (fun w g r wr f => ?_) (fun w g r wr f => ?_)
    (fun w g r wr f => MovV.imm 3 w) (fun w g r wr f => ?_) fun v g r wr f ⟨x0, x5, x6, x7, x8⟩ => WP.block_nil ?_
  · have ho : Layout.oVar 2 0 + 4 ≤ 65536 := by rw [oVar_eq]; omega_using []
    have := MovV.mem (u := u₄) (b := .ebx) (o := Layout.oVar 2 0) (by rw [g₄ _ (by decide), h.ebx])
      (by rw [r₄, w₄]; exact inR_app (in_scr hscr fit ho (by decide)))
    rwa [addr_scr fit (by omega_using [ho]), m₄, h.kl.var0] at this
  · have := MovV.reg .edi w; rwa [g _ (by decide), g₄ _ (by decide), h.edi] at this
  · have := MovV.reg .ecx w; rwa [g _ (by decide)] at this
  · have hb : w.gpr .esp = Eb s₀ := by rw [g _ (by decide), g₄ _ (by decide), h.esp]
    have := MovV.mem (b := .esp) (o := 20 + 4 * 1) hb (by rw [r, wr, r₄, w₄]; exact h.argIn h₀ (by decide))
    have hc := Proof.MlKem.X86.arg_contains (s₀ := s₀) (by decide : 1 < 2) h₀.R.sp'
    rwa [addr_arg, readW_of_bytes (m' := u₄.mem) (b := argAddr s₀ 1) (Proof.MlKem.bytesAt_frame f (fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        exact (dF.sub_right (Proof.MlKem.X86.sub_of_contains hc)).symm) (by decide)), m₄,
      h.kl.gf.arg hp hst h₀ (by decide)] at this
  · have fr : Frame ([Pt.s (Layout.oFrame 4) 128].map (Pt.reg (lay p stack s₀))) s.mem v.mem := by rw [← m₄]; exact f
    have hok : ∀ x ∈ [Pt.s (Layout.oFrame 4) 128], x.Ok (lay p stack s₀) := fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.Ok, oFrame_eq, oSigTmp_eq]; omega_using []
    have gs : ∀ r, r ≠ .eax → r ≠ .ecx → v.gpr r = s.gpr r := fun r h₁ h₂ => by rw [g r h₁, g₄ r h₂]
    obtain ⟨ks, hi, sr⟩ := KL.frameS h₀ hp hst htt (Nat.le_of_lt hu) h.kl.toKS h.kl.high h.kl.subRoots fr
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨_, by simp [subL], fun _ h => h⟩) hok
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial)
      (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apS, oFrame_eq, oRoots_eq]; omega_using [])
    refine ⟨⟨by rw [gs _ (by decide) (by decide), h.esp], by rw [gs _ (by decide) (by decide), h.ebx],
        by rw [r, r₄, h.rd], by rw [wr, w₄, h.wr]⟩, by rw [gs _ (by decide) (by decide), h.esi],
      by rw [← h.v1]; exact keepRW h₀ fr hok (by rw [oVar_eq, oSigTmp_eq]; omega_using []) (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apS, oVar_eq, oFrame_eq]; omega_using []),
      ⟨ks, AuthF.keep h₀ htt h.kl.auth fr hok (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial),
        hi, sr⟩,
      ?_, ?_, by rw [x0, toNat_ofNat32 (by omega_using [hix, ha])], by rw [x5, toNat_ofNat32 (by omega_using [h1, ha])],
      by rw [x6, c₄], by rw [x7]; rfl, x8⟩
    · have := SkF.keep h₀ htt h.sk fr hok (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; trivial)
      rwa [h4s, ← Nat.succ_mul] at this
    · have := NodesF.keep h₀ fr hok (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; simp only [Pt.apS, oFrame_eq, oN_eq]; omega_using []) hn32
        (by have : sA p ≤ 9 := Nat.min_le_right _ _
            have := Nat.pow_le_pow_right (show 0 < 2 by decide) this; omega_using [this, h4s]) h.nodes
      rwa [h4s] at this

omit hp hst h₀ in
/-- The arguments of `levels`, after the tree's signature. -/
theorem bH2_wp {tt u : Nat} {s : State} (h : SP p stack s₀ tt u s)
    (hd : s.gpr .edx = Gb s₀ + BitVec.ofNat 32 (tt * D p)) : WP isa (.block (bH2 p)) s (SQ p stack s₀ tt u) := by
  simp only [bH2, Impl.SlhDsa.X86.scr, List.cons_append, List.nil_append]
  refine wp_mov fun u₁ e₁ => wp_addi fun u₂ e₂ => wp_mov fun u₃ e₃ => wp_addi fun u₄ e₄ => wp_movi fun u₅ e₅ =>
    wp_movi fun u₆ e₆ => WP.block_nil ?_
  have gs : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → r ≠ .edi → u₆.gpr r = s.gpr r := fun r h₁ h₂ h₃ h₄ => by
    rw [e₆.other _ h₃, e₅.other _ h₂, e₄.other _ h₁, e₃.other _ h₁, e₂.other _ h₄, e₁.other _ h₄]
  have m₆ : u₆.mem = s.mem := by rw [e₆.mem, e₅.mem, e₄.mem, e₃.mem, e₂.mem, e₁.mem]
  refine ⟨⟨⟨by rw [gs _ (by decide) (by decide) (by decide) (by decide), h.esp],
      by rw [gs _ (by decide) (by decide) (by decide) (by decide), h.ebx],
      by rw [e₆.rd, e₅.rd, e₄.rd, e₃.rd, e₂.rd, e₁.rd, h.rd], by rw [e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr, h.wr]⟩,
    by rw [gs _ (by decide) (by decide) (by decide) (by decide), h.esi],
    by rw [m₆]; exact h.v1, by rw [m₆]; exact h.kl, by rw [m₆]; exact h.sk, by rw [m₆]; exact h.nodes, by rw [m₆]; exact h.v0,
    by rw [m₆]; exact h.v5, by rw [m₆]; exact h.v6, by rw [m₆]; exact h.v7, by rw [m₆]; exact h.v8⟩, ?_, ?_, ?_, ?_⟩
  · rw [e₆.other _ (by decide), e₅.other _ (by decide), e₄.gpr, e₃.gpr, e₂.other _ (by decide), e₁.other _ (by decide),
      h.ebx]
  · rw [e₆.other _ (by decide), e₅.gpr]
  · rw [e₆.gpr]; rfl
  · rw [e₆.other _ (by decide), e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr, e₁.gpr,
      hd, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.zero_mul, Nat.add_zero]
    rfl

end

end VG.Proof.SlhDsa.X86.ForsS
