module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyForsMain
public import VerifiedGarbage.Proof.SlhDsa.AArch64.VerifyForsCTBase
public import VerifiedGarbage.Proof.SlhDsa.AArch64.ForsCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA (SHAKE) on AArch64: `forsPk` is constant time

Two runs of `forsPk` from states of its precondition that agree on its
public data, which include the digest and so the FORS indices, leak the
same trace (`forsPk_ct`). Each run keeps the facts of its own correctness
(with the indices `I` of the first run, which are the second's too); the
registers the taint analysis needs public hold the same values in both,
functions of the indices and of the counters: so do the conditions of the
branches and loops.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.ForsPk

open VG VG.AArch64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt shake256)
open VG.Impl.SlhDsa.AArch64 (Layout)
open VG.Proof.SlhDsa.AArch64.TreeBase (relSeq relLoop wpLoop)
open VG.Proof.SlhDsa.AArch64.Fors (Agree As)
open VG.Proof.MlKem.AArch64 (Only Keep)

variable {p : Params}

/-- `FK` with other indices that agree on the trees. -/
theorem FK.ofI {σ : State} {S sig : Addr} {pk a : List Byte} {I I' : Nat → Nat} {t : State}
    (h : FK p σ S sig pk a I t) (hI : ∀ i < p.k, I i = I' i) : FK p σ S sig pk a I' t :=
  ⟨h.x19, h.x20, h.x21, h.cs, h.sp, h.rd, h.wr, h.vcs, h.env, h.saved, fun i hi => by rw [h.fidx i hi, hI i hi],
    h.frame, h.sp_le, h.stk⟩

section
variable (hF : FP p) (hA : As p) {σ₁ σ₂ : State} {S sig : Addr} (c₁ : Ctx p σ₁ S sig) (c₂ : Ctx p σ₂ S sig)
  {pk₁ a₁ pk₂ a₂ : List Byte} {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a)
  (hsp : σ₁.sp = σ₂.sp) (hkp : σ₁.gpr .x2 = σ₂.gpr .x2) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.AArch64.Shake.Fns}
  (ht : f.t4 = T.code)

/-! ## A height -/

include hF hA c₁ c₂ hIa hsp in
theorem lane_rel {t₀ z : Nat} (ht₀ : t₀ + 4 ≤ p.k) {X₁ X₂ : Nat → List Byte} {u₁ u₂ : State} {j : Nat}
    (hj : j < 4) :
    RelCT isa (fun a b => (UP p σ₁ S sig pk₁ a₁ I t₀ z X₁ u₁ j a ∧ LaneRegs S t₀ j a) ∧
      (UP p σ₂ S sig pk₂ a₂ I t₀ z X₂ u₂ j b ∧ LaneRegs S t₀ j b))
      (Impl.SlhDsa.AArch64.Verify.forsUpLane p) fun _ _ => True := by
  have hi : lOf p I t₀ j / 2 ^ z < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hF.leaf (tOf_lt ht₀ hj) (hIa _ (tOf_lt ht₀ hj)))
  have ld : ∀ {σ : State} {pk a : List Byte} {X : Nat → List Byte} {u₀ x : State}, Ctx p σ S sig →
      UP p σ S sig pk a I t₀ z X u₀ j x ∧ LaneRegs S t₀ j x → WP isa (.block (upLoad p)) x fun y =>
        y.sp = σ.sp ∧ y.gpr .x10 = BitVec.ofNat 64 (lOf p I t₀ j / 2 ^ z) ∧ y.gpr .x19 = S ∧ y.gpr .x21 = sig ∧
          y.gpr .x23 = BitVec.ofNat 64 z ∧ LaneRegs S t₀ j y := fun c ⟨h, hr⟩ =>
    WP.mono (upLoad_ok hF hj hi hr (by rw [h.fk.wr]; exact c.scr) (h.todo j hj (Nat.le_refl _))) fun y ⟨o, e⟩ =>
      ⟨by rw [o.sp, h.fk.sp], e, by rw [o.get .x19, h.fk.x19], by rw [o.get .x21, h.fk.x21],
        by rw [o.get .x23, h.x23], ⟨by rw [o.get .x24, hr.x24], by rw [o.get .x25, hr.x25]⟩⟩
  refine relSeq (ct_upLoad hA fun x y ⟨hx, hy⟩ => ⟨by rw [hx.1.fk.sp, hy.1.fk.sp, hsp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx.2.x24, hy.2.x24]⟩) (fun a h => ld c₁ h) (fun b h => ld c₂ h) ?_
  refine ct_upRest hA (fun x y ⟨hx, hy⟩ => ⟨by rw [hx.1, hy.1, hsp], fun r hr => ?_⟩) rfl
  obtain ⟨-, a1, a2, a3, a4, a5⟩ := hx
  obtain ⟨-, b1, b2, b3, b4, b5⟩ := hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [a1, b1]
  · rw [a2, b2]
  · rw [a3, b3]
  · rw [a4, b4]
  · rw [a5.x24, b5.x24]
  · rw [a5.x25, b5.x25]

theorem up0 {σ : State} {pk a : List Byte} {t₀ m : Nat} {u₀ u : State}
    (h : HI p σ S sig pk a I t₀ u₀ m u) :
    UP p σ S sig pk a I t₀ (p.a - m) (fun k' => rootZ p σ.mem sig pk a (σ.gpr .x2).toNat I (tOf t₀ k') (p.a - m))
      u₀ 0 u :=
  ⟨h.2.2.1.fk, h.2.2.1.x22, h.2.2.2, h.2.2.1.frame, fun _ h' => absurd h' (by omega),
    fun k' hk _ => h.2.2.1.lanes k' hk⟩

include hF hA c₁ c₂ hIa hsp ht in
theorem up_rel {t₀ : Nat} (ht₀ : t₀ + 4 ≤ p.k) {u₁ u₂ : State} (m : Nat) :
    RelCT isa (fun a b => HI p σ₁ S sig pk₁ a₁ I t₀ u₁ m a ∧ HI p σ₂ S sig pk₂ a₂ I t₀ u₂ m b)
      (Impl.SlhDsa.AArch64.Verify.forsUp p f) fun _ _ => True := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  by_cases hm : 1 ≤ m ∧ m ≤ p.a
  swap
  · exact RelCT.of_false fun a b ⟨h, _⟩ => hm ⟨h.1, h.2.1⟩
  have hz : p.a - m < p.a := by omega
  let X₁ := fun k' => rootZ p σ₁.mem sig pk₁ a₁ (σ₁.gpr .x2).toNat I (tOf t₀ k') (p.a - m)
  let X₂ := fun k' => rootZ p σ₂.mem sig pk₂ a₂ (σ₂.gpr .x2).toNat I (tOf t₀ k') (p.a - m)
  unfold Impl.SlhDsa.AArch64.Verify.forsUp
  refine RelCT.mono (P := fun a b => UP p σ₁ S sig pk₁ a₁ I t₀ (p.a - m) X₁ u₁ 0 a ∧
    UP p σ₂ S sig pk₂ a₂ I t₀ (p.a - m) X₂ u₂ 0 b) ?_ (fun a b ⟨ha, hb⟩ => ⟨up0 ha, up0 hb⟩) fun _ _ h => h
  have hk := hF.k
  refine relSeq (overLanes_rel (by omega) (UP.stable hF) (UP.stable hF) (sp := σ₁.sp) (fun _ _ h => h.fk.sp)
      (fun _ _ h => by rw [h.fk.sp, hsp]) (fun K hK => lane_rel hF hA c₁ c₂ hIa hsp ht₀ hK)
      (upStep hF c₁ hIa ht₀ hz) (upStep hF c₂ hIa ht₀ hz) (fun _ h => ⟨h.fk.x19, h.x22⟩) fun _ h => ⟨h.fk.x19, h.x22⟩)
    (fun a h => upLanes_ok hF c₁ hIa ht₀ hz h) (fun b h => upLanes_ok hF c₂ hIa ht₀ hz h) ?_
  rw [ht]
  refine relSeq (B₁ := fun w => w.sp = σ₁.sp) (B₂ := fun w => w.sp = σ₂.sp)
    (Fors.tcall_ct T f.t4name ⟨p.n, p.len⟩ rfl hn32 (hlo := hF.sz.fok.lenH) (fun h => ct_argsH hA h) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by simp only [Layout.strideA]; omega) (by simp only [Layout.strideA]; omega) c₁.fit
      (fun a h => ⟨h.fk.x19, by rw [h.fk.wr]; exact c₁.scr⟩) (fun b h => ⟨h.fk.x19, by rw [h.fk.wr]; exact c₂.scr⟩)
      (fun a b ha hb => by rw [ha.fk.sp, hb.fk.sp, hsp]) (fun a h => ⟨h.fk.spLe, h.fk.stkS⟩)
      (fun b h => ⟨h.fk.spLe, h.fk.stkS⟩))
    (fun a h => WP.mono (Fors.tcall_wp T f.t4name ⟨p.n, p.len⟩ rfl hn32 (hlo := hF.sz.fok.lenH) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by simp only [Layout.strideA]; omega) (by simp only [Layout.strideA]; omega) h.fk.x19
      (by rw [h.fk.wr]; exact c₁.scr) c₁.fit h.fk.spLe h.fk.stkS) fun w hw => by rw [hw.1, h.fk.sp])
    (fun b h => WP.mono (Fors.tcall_wp T f.t4name ⟨p.n, p.len⟩ rfl hn32 (hlo := hF.sz.fok.lenH) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by simp only [Layout.strideA]; omega) (by simp only [Layout.strideA]; omega) h.fk.x19
      (by rw [h.fk.wr]; exact c₂.scr) c₂.fit h.fk.spLe h.fk.stkS) fun w hw => by rw [hw.1, h.fk.sp]) ?_
  exact ct_utail hA fun x y ⟨hx, hy⟩ => ⟨by rw [hx, hy, hsp], fun _ h => absurd h List.not_mem_nil⟩

include hF hA c₁ c₂ hIa hsp ht in
theorem heights_rel {t₀ : Nat} (ht₀ : t₀ + 4 ≤ p.k) {u₁ u₂ : State} :
    RelCT isa (fun a b => HI p σ₁ S sig pk₁ a₁ I t₀ u₁ p.a a ∧ HI p σ₂ S sig pk₂ a₂ I t₀ u₂ p.a b)
      (.loop (Impl.SlhDsa.AArch64.Verify.forsUp p f) (.nonzero .x .x9)) fun a b =>
      GS p σ₁ S sig pk₁ a₁ I t₀ p.a (fun k' => rootZ p σ₁.mem sig pk₁ a₁ (σ₁.gpr .x2).toNat I (tOf t₀ k') p.a) u₁ a ∧
      GS p σ₂ S sig pk₂ a₂ I t₀ p.a (fun k' => rootZ p σ₂.mem sig pk₂ a₂ (σ₂.gpr .x2).toNat I (tOf t₀ k') p.a) u₂ b :=
  relLoop (fun m => decide (m ≠ 1)) (· - 1) (up_rel hF hA c₁ c₂ hIa hsp T ht ht₀)
    (heights_step hF c₁ hIa T ht ht₀) (heights_step hF c₂ hIa T ht ht₀) p.a

/-- The start of the heights. -/
theorem heights_start {σ : State} {S sig : Addr} {pk a : List Byte} {t₀ : Nat} {u t : State}
    (hF : FP p) (hg : GS p σ S sig pk a I t₀ 0 (fun k' => F p pk (adrsOf a 3 (σ.gpr .x2).toNat 0 (lOf p I t₀ k'))
      (skOf p σ.mem sig t₀ k')) u t) :
    WP isa (.block [.movz .x .x23 0 0]) t (HI p σ S sig pk a I t₀ u p.a) := by
  refine MlKem.AArch64.wp_movz fun t₂ o₂ e₂ => WP.block_nil ⟨hF.a1, Nat.le_refl _, ?_, ?_⟩
  · rw [Nat.sub_self]
    exact ⟨hg.fk.keep hF o₂.keep (by decide) (by decide) (by decide) (by decide) (by rw [o₂.mem]; exact Frame.refl _ _),
      by rw [o₂.get .x22, hg.x22], fun k' hk' => ⟨by rw [o₂.mem, (hg.lanes k' hk').fld], by rw [o₂.mem, (hg.lanes k' hk').msg]; rfl⟩,
      by rw [o₂.mem]; exact hg.frame⟩
  · rw [e₂, Nat.sub_self]; rfl

include hF hA c₁ c₂ hIa hsp hkp ht in
theorem leaves_rel {t₀ : Nat} (ht₀ : t₀ + 4 ≤ p.k) :
    RelCT isa (fun a b => GP p σ₁ S sig pk₁ a₁ I t₀ a ∧ GP p σ₂ S sig pk₂ a₂ I t₀ b)
      (Impl.SlhDsa.AArch64.Verify.forsLeaves p f) fun _ _ => True := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  unfold Impl.SlhDsa.AArch64.Verify.forsLeaves
  have hk := hF.k
  refine relSeq (B₁ := fun u => FK p σ₁ S sig pk₁ a₁ I u) (B₂ := fun u => FK p σ₂ S sig pk₂ a₂ I u) ?_
    (fun a h => WP.mono (leavesBlock_ok hF c₁ hIa ht₀ h.fk h.x22) fun _ h' => h'.fk)
    (fun b h => WP.mono (leavesBlock_ok hF c₂ hIa ht₀ h.fk h.x22) fun _ h' => h'.fk) ?_
  · refine RelCT.mono (P := fun a b => ∃ u₁ u₂, (LV p σ₁ S sig pk₁ a₁ I t₀ u₁ 0 a ∧ u₁.gpr .x22 = BitVec.ofNat 64 t₀) ∧
        (LV p σ₂ S sig pk₂ a₂ I t₀ u₂ 0 b ∧ u₂.gpr .x22 = BitVec.ofNat 64 t₀)) ?_ (fun a b ⟨ha, hb⟩ =>
      ⟨a, b, ⟨⟨ha.fk, Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (by omega)⟩, ha.x22⟩,
        ⟨⟨hb.fk, Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (by omega)⟩, hb.x22⟩⟩) fun _ _ h => h
    refine RelCT.exists_ fun u₁ => RelCT.exists_ fun u₂ => ?_
    refine overLanes_rel (I₁ := fun K u => LV p σ₁ S sig pk₁ a₁ I t₀ u₁ K u ∧ u₁.gpr .x22 = BitVec.ofNat 64 t₀)
      (I₂ := fun K u => LV p σ₂ S sig pk₂ a₂ I t₀ u₂ K u ∧ u₂.gpr .x22 = BitVec.ofNat 64 t₀) (S := S) (t₀ := t₀) (by omega)
      (fun K u u' o h => ⟨LV.stable hF K u u' o h.1, h.2⟩) (fun K u u' o h => ⟨LV.stable hF K u u' o h.1, h.2⟩)
      (sp := σ₁.sp) (fun _ _ h => h.1.fk.sp) (fun _ _ h => by rw [h.1.fk.sp, hsp]) (fun K _ => ?_)
      (fun K hK u h hr => WP.mono (leafStep hF c₁ hIa ht₀ K hK u h.1 hr) fun _ h' => ⟨⟨h'.1, h.2⟩, h'.2⟩)
      (fun K hK u h hr => WP.mono (leafStep hF c₂ hIa ht₀ K hK u h.1 hr) fun _ h' => ⟨⟨h'.1, h.2⟩, h'.2⟩)
      (fun _ h => ⟨h.1.fk.x19, by rw [h.1.keep.get .x22, h.2]⟩) fun _ h => ⟨h.1.fk.x19, by rw [h.1.keep.get .x22, h.2]⟩
    exact ct_leafLane hA fun x y ⟨hx, hy⟩ => ⟨by rw [hx.1.1.fk.sp, hy.1.1.fk.sp, hsp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hx.1.1.fk.x19, hy.1.1.fk.x19]
      · rw [hx.1.1.fk.x20, hy.1.1.fk.x20, hkp]
      · rw [hx.1.1.fk.x21, hy.1.1.fk.x21]
      · rw [hx.2.x24, hy.2.x24]
      · rw [hx.2.x25, hy.2.x25]⟩
  rw [ht]
  exact Fors.tcall_ct T f.t4name ⟨p.n, p.len⟩ rfl hn32 (hlo := hF.sz.fok.lenF) (fun h => Fors.ct_argsA hF.sz hA h) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by simp only [Layout.strideA]; omega) (by simp only [Layout.strideA]; omega)
    c₁.fit (fun a h => ⟨h.x19, by rw [h.wr]; exact c₁.scr⟩) (fun b h => ⟨h.x19, by rw [h.wr]; exact c₂.scr⟩)
    (fun a b ha hb => by rw [ha.sp, hb.sp, hsp]) (fun a h => ⟨h.spLe, h.stkS⟩) (fun b h => ⟨h.spLe, h.stkS⟩)

include hF hA c₁ c₂ hIa hsp hkp ht in
theorem group_rel (t₀ : Nat) :
    RelCT isa (fun a b => GP p σ₁ S sig pk₁ a₁ I t₀ a ∧ GP p σ₂ S sig pk₂ a₂ I t₀ b)
      (Impl.SlhDsa.AArch64.Verify.forsGroup p f) fun _ _ => True := by
  by_cases ht₀ : t₀ + 4 ≤ p.k
  swap
  · exact RelCT.of_false fun a b ⟨h, _⟩ => ht₀ h.le
  unfold Impl.SlhDsa.AArch64.Verify.forsGroup
  refine relSeq (B₁ := fun t => ∃ u, GP p σ₁ S sig pk₁ a₁ I t₀ u ∧ GS p σ₁ S sig pk₁ a₁ I t₀ 0
      (fun k' => F p pk₁ (adrsOf a₁ 3 (σ₁.gpr .x2).toNat 0 (lOf p I t₀ k')) (skOf p σ₁.mem sig t₀ k')) u t)
    (B₂ := fun t => ∃ u, GP p σ₂ S sig pk₂ a₂ I t₀ u ∧ GS p σ₂ S sig pk₂ a₂ I t₀ 0
      (fun k' => F p pk₂ (adrsOf a₂ 3 (σ₂.gpr .x2).toNat 0 (lOf p I t₀ k')) (skOf p σ₂.mem sig t₀ k')) u t)
    (leaves_rel hF hA c₁ c₂ hIa hsp hkp T ht ht₀)
    (fun a h => WP.mono (forsLeaves_ok hF c₁ hIa T ht ht₀ h.fk h.x22) fun t h' => ⟨a, h, h'.1⟩)
    (fun b h => WP.mono (forsLeaves_ok hF c₂ hIa T ht ht₀ h.fk h.x22) fun t h' => ⟨b, h, h'.1⟩) ?_
  refine RelCT.mono (P := fun a b => ∃ (u₁ u₂ : State) (_ : GP p σ₁ S sig pk₁ a₁ I t₀ u₁) (_ : GP p σ₂ S sig pk₂ a₂ I t₀ u₂),
      GS p σ₁ S sig pk₁ a₁ I t₀ 0
      (fun k' => F p pk₁ (adrsOf a₁ 3 (σ₁.gpr .x2).toNat 0 (lOf p I t₀ k')) (skOf p σ₁.mem sig t₀ k')) u₁ a ∧
      GS p σ₂ S sig pk₂ a₂ I t₀ 0
      (fun k' => F p pk₂ (adrsOf a₂ 3 (σ₂.gpr .x2).toNat 0 (lOf p I t₀ k')) (skOf p σ₂.mem sig t₀ k')) u₂ b)
    ?_ (fun a b ⟨⟨u₁, h₁⟩, ⟨u₂, h₂⟩⟩ => ⟨u₁, u₂, h₁.1, h₂.1, h₁.2, h₂.2⟩) fun _ _ h => h
  refine RelCT.exists_ fun u₁ => RelCT.exists_ fun u₂ => RelCT.exists_ fun g₁ => RelCT.exists_ fun g₂ => ?_
  refine relSeq (ct_x23 fun x y ⟨hx, hy⟩ => ⟨by rw [hx.fk.sp, hy.fk.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩)
    (fun a h => heights_start hF h) (fun b h => heights_start hF h) ?_
  refine relSeq (RelCT.mono (heights_rel hF hA c₁ c₂ hIa hsp T ht ht₀) (fun _ _ h => h) fun _ _ _ => trivial)
    (fun a h => wpLoop _ _ (heights_step hF c₁ hIa T ht ht₀) _ h)
    (fun b h => wpLoop _ _ (heights_step hF c₂ hIa T ht ht₀) _ h) ?_
  have hk := hF.k
  have rl : ∀ {σ : State} {pk a : List Byte} {u v : State}, GP p σ S sig pk a I t₀ u →
      GS p σ S sig pk a I t₀ p.a (fun k' => rootZ p σ.mem sig pk a (σ.gpr .x2).toNat I (tOf t₀ k') p.a) u v →
      Tops p σ S sig pk a I t₀ v ∧ RL p σ S sig pk a I t₀ v 0 v := fun hg hv =>
    ⟨fun k' hk' => (hv.lanes k' hk').msg, hv.fk, hv.x22, Frame.refl _ _, fun c' hc h => by
      rcases h with h | ⟨k', hk', _⟩
      · exact hg.roots.keep hF hg.fk.stk hv.frame c' hc h
      · exact absurd hk' (by omega)⟩
  refine RelCT.mono (P := fun a b => ∃ v₁ v₂, (Tops p σ₁ S sig pk₁ a₁ I t₀ v₁ ∧ RL p σ₁ S sig pk₁ a₁ I t₀ v₁ 0 a) ∧
      (Tops p σ₂ S sig pk₂ a₂ I t₀ v₂ ∧ RL p σ₂ S sig pk₂ a₂ I t₀ v₂ 0 b)) ?_
    (fun a b ⟨ha, hb⟩ => ⟨a, b, rl g₁ ha, rl g₂ hb⟩) fun _ _ h => h
  refine RelCT.exists_ fun v₁ => RelCT.exists_ fun v₂ => ?_
  have st : ∀ {σ : State} {pk a : List Byte} {v : State} (_ : Ctx p σ S sig), ∀ K < 4, ∀ u,
      (Tops p σ S sig pk a I t₀ v ∧ RL p σ S sig pk a I t₀ v K u) → LaneRegs S t₀ K u →
      WP isa (.block (Impl.SlhDsa.AArch64.Verify.rootLane p)) u fun u' =>
        (Tops p σ S sig pk a I t₀ v ∧ RL p σ S sig pk a I t₀ v (K + 1) u') ∧ LaneRegs S t₀ K u' ∧
          u'.gpr .x22 = u.gpr .x22 := fun c K hK u h hr =>
    WP.mono (rootStep hF c ht₀ h.1 K hK u h.2 hr) fun _ h' => ⟨⟨h.1, h'.1⟩, h'.2⟩
  have sb : ∀ {σ : State} {pk a : List Byte} {v : State},
      Stable fun K u => Tops p σ S sig pk a I t₀ v ∧ RL p σ S sig pk a I t₀ v K u :=
    fun K u u' o h => ⟨h.1, RL.stable hF K u u' o h.2⟩
  refine relSeq (overLanes_rel (S := S) (t₀ := t₀) (by omega) sb sb (sp := σ₁.sp) (fun _ _ h => h.2.fk.sp)
      (fun _ _ h => by rw [h.2.fk.sp, hsp]) (fun K _ => ?_) (st c₁) (st c₂) (fun _ h => ⟨h.2.fk.x19, h.2.x22⟩)
      fun _ h => ⟨h.2.fk.x19, h.2.x22⟩)
    (fun a h => overLanes_ok (by omega) sb (st c₁) h.2.fk.x19 h.2.x22 h)
    (fun b h => overLanes_ok (by omega) sb (st c₂) h.2.fk.x19 h.2.x22 h) ?_
  · exact ct_rootLane hA fun x y ⟨hx, hy⟩ => ⟨by rw [hx.1.2.fk.sp, hy.1.2.fk.sp, hsp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hx.1.2.fk.x19, hy.1.2.fk.x19]
      · rw [hx.2.x24, hy.2.x24]
      · rw [hx.2.x25, hy.2.x25]⟩
  · exact ct_nextGroup fun x y ⟨hx, hy⟩ => ⟨by rw [hx.2.fk.sp, hy.2.fk.sp, hsp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [hx.2.x22, hy.2.x22]⟩

end

end VG.Proof.SlhDsa.AArch64.ForsPk
