module

-- separate module: the two-run proofs of `forsSign`'s subtrees, rebuilt only when they change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsSubH
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsCTLeaf
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: `forsSign`'s subtrees are constant time

The heights of a subtree (`subH_ct`), in two runs of the same subtree `U2`
of the same tree `V4`, with the same signature `AU` (`HPre`, what `sbc_ok`
needs): its first block by the taint analysis, the call of `levels` by its
contract (`RelCT.call`), whose public arguments `SB` gives the same in both
runs, the root's copy by the taint analysis.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Fors

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Impl.SlhDsa.PPC64LE.Fors (s)
open VG.Proof.SlhDsa.PPC64LE.TreeBase
open VG.Proof.X25519.PPC64LE (Upd Mupd wp_li)

variable {p : Params}

/-- What the heights of a subtree need: the subtree `U2` of the tree `V4`,
the signature `AU` at `dA` in the writable region `⟨SG, L⟩`, the tree's index
`idx`, `Env`, and the stack pointer `sp`. -/
structure HPre (p : Params) (S SG AU : Addr) (L dA U2 V4 idx : Nat) (pk a16 : List Byte) (sp₀ : BitVec 64)
    (u : State) : Prop where
  r19 : u.gpr .r19 = S
  kp : (u.gpr .r20).toNat < 2 ^ 32
  r21 : u.gpr .r21 = BitVec.ofNat 64 idx
  idx : idx < 2 ^ 32
  r24 : u.gpr .r24 = AU
  r25 : u.gpr .r25 = BitVec.ofNat 64 U2
  r27 : u.gpr .r27 = BitVec.ofNat 64 V4
  X : V4 + U2 < 2 ^ 32
  scr : (⟨S, 65536⟩ : Region) ∈ u.wr
  wG : (⟨SG, L⟩ : Region) ∈ u.wr
  AU : AU = SG + BitVec.ofNat 64 dA
  dA : dA + p.n + s p.a * p.n ≤ L
  Gf : SG.toNat + L ≤ 2 ^ 64
  fit : S.toNat + 65536 ≤ 2 ^ 64
  Gd : Region.Disjoint ⟨SG, L⟩ ⟨S, Layout.oSigTmp⟩
  env : Env p u.mem S pk a16
  sp : u.sp = sp₀
  R : U2 / 2 ^ s p.a < 32
  sp_le : t4Stack ≤ sp₀.toNat
  stk : (below sp₀ t4Stack).Disjoint ⟨S, 65536⟩
  stkG : (below sp₀ t4Stack).Disjoint ⟨SG, L⟩

theorem HPre.stkAU {S SG AU : Addr} {L dA U2 V4 idx : Nat} {pk a16 : List Byte} {sp : BitVec 64} {u : State}
    (h : HPre p S SG AU L dA U2 V4 idx pk a16 sp u) : (below sp t4Stack).Disjoint ⟨AU, p.n⟩ :=
  h.stkG.sub_right (by rw [h.AU]; exact Offset.sub_base SG (by have := h.dA; omega))

theorem HPre.sbc (hz : Sz p) (hA : As p) {S SG AU : Addr} {L dA U2 V4 idx : Nat} {pk a16 : List Byte}
    {sp : BitVec 64} {u : State} (h : HPre p S SG AU L dA U2 V4 idx pk a16 sp u) :
    WP isa (.block (sbList p.n p.a)) u (SBC p S AU pk a16 u) :=
  sbc_ok hz h.r19 h.kp h.r21 h.idx h.r24 h.r25 h.r27 h.X h.scr h.wG h.AU h.dA h.Gf h.fit h.Gd
    (by have := hA.facts.2.1; have := s_ge this; omega) h.env (by rw [h.sp]; exact h.sp_le)
    (by rw [h.sp]; exact h.stk) (by rw [h.sp]; exact h.stkG)

/-- The public arguments of `levels`, the same in two runs. -/
theorem sbc_pub {S AU : Addr} {pk₁ a₁ pk₂ a₂ : List Byte} {u₁ v₁ u₂ v₂ : State}
    (h₁ : SBC p S AU pk₁ a₁ u₁ v₁) (h₂ : SBC p S AU pk₂ a₂ u₂ v₂) (h24₁ : u₁.gpr .r24 = AU)
    (h24₂ : u₂.gpr .r24 = AU) (hsp : u₁.sp = u₂.sp) {W : List Region} :
    (levelsContract p).pub (v₁.callEntry.withRegions [] W) (v₂.callEntry.withRegions [] W) := by
  simp only [levelsContract]
  rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide),
    Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide),
    Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide),
    Wots4.ce_gpr _ _ (by decide), State.withRegions_sp, State.withRegions_sp, State.callEntry_sp,
    State.callEntry_sp, h₁.sb.r3, h₂.sb.r3, h₁.sb.r4, h₂.sb.r4, h₁.sb.r5, h₂.sb.r5, h₁.sb.r6, h₂.sb.r6,
    h₁.sb.r7, h₂.sb.r7, h24₁, h24₂, h₁.sb.keep.sp, h₂.sb.keep.sp, hsp]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After the call of `levels`: what the root's copy needs. -/
abbrev RC (S : Addr) (U2 : Nat) (sp : BitVec 64) (w : State) : Prop :=
  w.gpr .r19 = S ∧ w.gpr .r25 = BitVec.ofNat 64 U2 ∧ w.sp = sp ∧ (⟨S, 65536⟩ : Region) ∈ w.wr

theorem sbc_call {t4name ln : String} {t4 : Prog isa}
    (hL : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Tree.levels ⟨p.n, p.len⟩ t4name t4) (levelsContract p))
    (hT : t4.noFrames = true)
    {S SG AU : Addr} {L dA U2 V4 idx : Nat} {pk a16 : List Byte} {sp : BitVec 64} {u v : State}
    (hu : HPre p S SG AU L dA U2 V4 idx pk a16 sp u) (hv : SBC p S AU pk a16 u v) :
    WP isa (.call ln (Impl.SlhDsa.PPC64LE.Tree.levels ⟨p.n, p.len⟩ t4name t4)) v (RC S U2 sp) :=
  WP.call hL.1 hv.pre hv.c₁ hv.c₂ (fun s' _ h₂ h₃ _ h₅ _ _ =>
    ⟨by rw [h₅ .r19 (by decide), hv.sb.keep.gpr .r19 (by decide), hu.r19],
      by rw [h₅ .r25 (by decide), hv.sb.keep.gpr .r25 (by decide), hu.r25],
      by rw [h₃, hv.sb.keep.sp, hu.sp], by rw [h₂, hv.sb.keep.wr]; exact hu.scr⟩) (levels_nf _ t4name hT)

/-- The heights of a subtree, in two runs of the same subtree. -/
theorem subH_ct (hz : Sz p) (hA : As p) {t4name ln : String} {t4 : Prog isa}
    (hL : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Tree.levels ⟨p.n, p.len⟩ t4name t4) (levelsContract p))
    (hT : t4.noFrames = true)
    {S SG AU : Addr} {L dA U2 V4 idx₁ idx₂ : Nat} {pk₁ a₁ pk₂ a₂ : List Byte} {sp : BitVec 64} :
    RelCT isa (fun a b => HPre p S SG AU L dA U2 V4 idx₁ pk₁ a₁ sp a ∧ HPre p S SG AU L dA U2 V4 idx₂ pk₂ a₂ sp b)
      (Impl.SlhDsa.PPC64LE.Fors.subtreeHeights ⟨p.n, p.len⟩ p.a t4name ln t4) fun _ _ => True := by
  unfold Impl.SlhDsa.PPC64LE.Fors.subtreeHeights
  refine relSeq (c₁ := .block (sbList p.n p.a))
    (B₁ := fun v => ∃ u, HPre p S SG AU L dA U2 V4 idx₁ pk₁ a₁ sp u ∧ SBC p S AU pk₁ a₁ u v)
    (B₂ := fun v => ∃ u, HPre p S SG AU L dA U2 V4 idx₂ pk₂ a₂ sp u ∧ SBC p S AU pk₂ a₂ u v)
    (ct_sb hA fun a b ⟨ha, hb⟩ => ⟨by rw [ha.sp, hb.sp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [ha.r19, hb.r19]
      · rw [ha.r24, hb.r24]
      · rw [ha.r25, hb.r25]
      · rw [ha.r27, hb.r27]⟩)
    (fun u hu => WP.mono (hu.sbc hz hA) fun v hv => ⟨u, hu, hv⟩)
    (fun u hu => WP.mono (hu.sbc hz hA) fun v hv => ⟨u, hu, hv⟩) ?_
  refine relSeq (B₁ := RC S U2 sp) (B₂ := RC S U2 sp)
    (RelCT.call hL.1 hL.2.1 [] (sbW p.n p.a S AU) fun v w ⟨⟨u, hu, hv⟩, ⟨u', hu', hw⟩⟩ =>
      ⟨hv.pre, hw.pre, sbc_pub hv hw hu.r24 hu'.r24 (by rw [hu.sp, hu'.sp]), hv.c₁, hv.c₂, hw.c₁, hw.c₂⟩)
    (fun v ⟨u, hu, hv⟩ => sbc_call hL hT hu hv) (fun v ⟨u, hu, hv⟩ => sbc_call hL hT hu hv)
    (ct_root hA fun a b ⟨ha, hb⟩ => ⟨by rw [ha.2.2.1, hb.2.2.1], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [ha.1, hb.1]
      · rw [ha.2.1, hb.2.1]⟩)

/-- The heights of a subtree keep the stack pointer. -/
theorem subH_sp (hz : Sz p) (hA : As p) {t4name ln : String} {t4 : Prog isa}
    (hL : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Tree.levels ⟨p.n, p.len⟩ t4name t4) (levelsContract p))
    (hT : t4.noFrames = true)
    {S SG AU : Addr} {L dA U2 V4 idx : Nat} {pk a16 : List Byte} {sp : BitVec 64} {u : State}
    (hu : HPre p S SG AU L dA U2 V4 idx pk a16 sp u) :
    WP isa (Impl.SlhDsa.PPC64LE.Fors.subtreeHeights ⟨p.n, p.len⟩ p.a t4name ln t4) u fun w => w.sp = sp := by
  unfold Impl.SlhDsa.PPC64LE.Fors.subtreeHeights
  refine WP.seq (WP.mono (hu.sbc hz hA) fun v hv => WP.seq (WP.mono (sbc_call hL hT hu hv) fun w hw => ?_))
  exact rc_ok hz hw.1 hw.2.1 (by have := hu.X; omega) hu.R hw.2.2.2 fun u' k _ _ => by rw [k.sp, hw.2.2.1]

/-! ## A subtree -/

/-- What a subtree needs, at the entry of `subtreeBody`. -/
structure SPre (p : Params) (S SG AU : Addr) (L dA U2 V4 idx : Nat) (pk a16 sk : List Byte) (sp : BitVec 64)
    (u : State) : Prop where
  h : HPre p S SG AU L dA U2 V4 idx pk a16 sp u
  sk : SkAt p u.mem S sk
  XX : V4 + U2 + 2 ^ s p.a < 2 ^ 32
  out : InRegions u.wr AU p.n
  d : Region.Disjoint ⟨AU, p.n⟩ ⟨S, Layout.oSigTmp⟩

/-- `r26 ← 0`. -/
theorem wp_j0 {u : State} : WP isa (.block [.li .r26 0]) u fun t => Upd u t .r26 (BitVec.ofNat 64 0) :=
  wp_li (by decide) fun t e => WP.block_nil e

theorem s2_of (hA : As p) : 2 ≤ s p.a := by have := hA.facts.2.1; have := s_ge this; omega

/-- The loop of leaves' invariant, at its entry. -/
theorem li0 (hA : As p) {S AU : Addr} {V4 U2 idx : Nat} {pk a16 sk : List Byte} {t : State}
    (h26 : t.gpr .r26 = 0) (hE : Env p t.mem S pk a16) (hsk : SkAt p t.mem S sk) :
    LI p S AU pk a16 sk (t.gpr .r20).toNat V4 U2 idx t (2 ^ (s p.a - 2)) t := by
  have hs2 := s2_of hA
  have h4 : 2 ^ s p.a = 4 * 2 ^ (s p.a - 2) := by
    rw [show s p.a = s p.a - 2 + 2 by omega, Nat.pow_add, Nat.add_sub_cancel]; omega
  exact ⟨0, by omega, Nat.one_le_two_pow,
    ⟨fun _ _ _ => rfl, by rw [h26]; rfl, rfl, rfl, rfl, hE, hsk,
      fun _ h => absurd h (Nat.not_lt_zero _), fun j _ => by rw [ite_eq_right (by omega)], Frame.refl _ _⟩⟩

section
variable {S SG AU : Addr} {L dA U2 V4 idx : Nat} {pk a16 sk : List Byte} {sp : BitVec 64} {u t : State}

/-- `SPre` after `r26 ← 0`. -/
abbrev SJ (p : Params) (S SG AU : Addr) (L dA U2 V4 idx : Nat) (pk a16 sk : List Byte) (sp : BitVec 64)
    (t : State) : Prop :=
  ∃ u, SPre p S SG AU L dA U2 V4 idx pk a16 sk sp u ∧ Upd u t .r26 (BitVec.ofNat 64 0)

theorem SJ.leaves (hz : Sz p) (hA : As p) (T : Thash4Impl p.family p.n) (name : String)
    (hp : SPre p S SG AU L dA U2 V4 idx pk a16 sk sp u) (hup : Upd u t .r26 (BitVec.ofNat 64 0)) :
    WP isa (.loop (Impl.SlhDsa.PPC64LE.Fors.leafBody ⟨p.n, p.len⟩ p.a name T.code) (.nonzero .d .r9)) t
      (LS p S AU pk a16 sk (t.gpr .r20).toNat V4 U2 idx t (2 ^ s p.a)) :=
  leaves_ok hz T name (s2_of hA) (by rw [hup.other _ (by decide), hp.h.r19]) (by rw [hup.other _ (by decide)]; exact hp.h.kp)
    (by rw [hup.other _ (by decide), hp.h.r21]) hp.h.idx (by rw [hup.other _ (by decide), hp.h.r24])
    (by rw [hup.other _ (by decide), hp.h.r25]) hup.gpr (by rw [hup.other _ (by decide), hp.h.r27])
    (by rw [hup.wr]; exact hp.h.scr) hp.h.fit hp.XX (by rw [hup.wr]; exact hp.out) hp.d
    (by rw [hup.mem]; exact hp.h.env) (by rw [hup.mem]; exact hp.sk) (by rw [hup.sp, hp.h.sp]; exact hp.h.sp_le)
    (by rw [hup.sp, hp.h.sp]; exact hp.h.stk) (by rw [hup.sp, hp.h.sp]; exact hp.h.stkAU)

/-- After the loop of leaves: `HPre`. -/
theorem SJ.hpre (hp : SPre p S SG AU L dA U2 V4 idx pk a16 sk sp u) (hup : Upd u t .r26 (BitVec.ofNat 64 0)) {w : State}
    (hw : LS p S AU pk a16 sk (t.gpr .r20).toNat V4 U2 idx t (2 ^ s p.a) w) :
    HPre p S SG AU L dA U2 V4 idx pk a16 sp w := by
  have g : ∀ r ∈ preserved, r ≠ .r26 → w.gpr r = u.gpr r := fun r hr h₁ => by
    rw [hw.cs r hr h₁, hup.other _ h₁]
  have hu := hp.h
  exact ⟨by rw [g .r19 (by decide) (by decide), hu.r19],
    by rw [g .r20 (by decide) (by decide)]; exact hu.kp,
    by rw [g .r21 (by decide) (by decide), hu.r21], hu.idx,
    by rw [g .r24 (by decide) (by decide), hu.r24],
    by rw [g .r25 (by decide) (by decide), hu.r25],
    by rw [g .r27 (by decide) (by decide), hu.r27], hu.X,
    by rw [hw.wr, hup.wr]; exact hu.scr, by rw [hw.wr, hup.wr]; exact hu.wG, hu.AU, hu.dA, hu.Gf, hu.fit, hu.Gd,
    hw.env, by rw [hw.sp, hup.sp, hu.sp], hu.R, hu.sp_le, hu.stk, hu.stkG⟩

end

/-- Two runs from the same states. -/
theorem RelCT.pointwise {P Q : State → State → Prop} {c : Prog isa}
    (h : ∀ a b, P a b → RelCT isa (fun x y => x = a ∧ y = b) c Q) : RelCT isa P c Q :=
  fun s₁ s₂ _ _ _ _ hp e₁ e₂ => h s₁ s₂ hp s₁ s₂ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂

/-- A subtree, in two runs of the same subtree of the same tree. -/
theorem sub_ct (hz : Sz p) (hA : As p) (T : Thash4Impl p.family p.n) (t4name ln : String)
    (hL : Verified PPC64LE.target (Impl.SlhDsa.PPC64LE.Tree.levels ⟨p.n, p.len⟩ t4name T.code) (levelsContract p))
    {S SG AU : Addr} {L dA U2 V4 idx₁ idx₂ : Nat} {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte} {sp : BitVec 64} :
    RelCT isa (fun a b => SPre p S SG AU L dA U2 V4 idx₁ pk₁ a₁ sk₁ sp a ∧
        SPre p S SG AU L dA U2 V4 idx₂ pk₂ a₂ sk₂ sp b)
      (Impl.SlhDsa.PPC64LE.Fors.subtreeBody ⟨p.n, p.len⟩ p.a t4name ln T.code) fun _ _ => True := by
  unfold Impl.SlhDsa.PPC64LE.Fors.subtreeBody
  refine relSeq (B₁ := SJ p S SG AU L dA U2 V4 idx₁ pk₁ a₁ sk₁ sp) (B₂ := SJ p S SG AU L dA U2 V4 idx₂ pk₂ a₂ sk₂ sp)
    (ct_j0 fun a b ⟨ha, hb⟩ => ⟨by rw [ha.h.sp, hb.h.sp], fun _ h => absurd h List.not_mem_nil⟩)
    (fun u hu => WP.mono wp_j0 fun t ht => ⟨u, hu, ht⟩) (fun u hu => WP.mono wp_j0 fun t ht => ⟨u, hu, ht⟩) ?_
  refine relSeq (B₁ := HPre p S SG AU L dA U2 V4 idx₁ pk₁ a₁ sp) (B₂ := HPre p S SG AU L dA U2 V4 idx₂ pk₂ a₂ sp)
    (RelCT.pointwise ?_)
    (fun t ⟨u, hu, hup⟩ => WP.mono (SJ.leaves hz hA T t4name hu hup) fun w hw => SJ.hpre hu hup hw)
    (fun t ⟨u, hu, hup⟩ => WP.mono (SJ.leaves hz hA T t4name hu hup) fun w hw => SJ.hpre hu hup hw) ?_
  · rintro a b ⟨⟨ua, h₁, ha⟩, ⟨ub, h₂, hb⟩⟩
    refine RelCT.mono (leaves_ct hz hA T t4name (pk₁ := pk₁) (a₁ := a₁) (sk₁ := sk₁) (pk₂ := pk₂) (a₂ := a₂)
      (sk₂ := sk₂) (t₁ := a) (t₂ := b)
      (by rw [ha.other _ (by decide), h₁.h.r19]) (by rw [ha.other _ (by decide)]; exact h₁.h.kp)
      (by rw [ha.other _ (by decide), h₁.h.r21]) h₁.h.idx (by rw [ha.other _ (by decide), h₁.h.r24])
      (by rw [ha.other _ (by decide), h₁.h.r25]) (by rw [ha.other _ (by decide), h₁.h.r27]) (by rw [ha.wr]; exact h₁.h.scr)
      (by rw [ha.wr]; exact h₁.out)
      (by rw [hb.other _ (by decide), h₂.h.r19]) (by rw [hb.other _ (by decide)]; exact h₂.h.kp)
      (by rw [hb.other _ (by decide), h₂.h.r21]) h₂.h.idx (by rw [hb.other _ (by decide), h₂.h.r24])
      (by rw [hb.other _ (by decide), h₂.h.r25]) (by rw [hb.other _ (by decide), h₂.h.r27]) (by rw [hb.wr]; exact h₂.h.scr)
      (by rw [hb.wr]; exact h₂.out)
      h₁.h.fit h₁.XX h₁.d (by rw [ha.sp, hb.sp, h₁.h.sp, h₂.h.sp]) (by rw [ha.sp, h₁.h.sp]; exact h₁.h.sp_le)
      (by rw [ha.sp, h₁.h.sp]; exact h₁.h.stk) (by rw [ha.sp, h₁.h.sp]; exact h₁.h.stkAU) (2 ^ (s p.a - 2)))
      (fun x y ⟨ex, ey⟩ => by
        subst ex ey
        exact ⟨li0 hA ha.gpr (by rw [ha.mem]; exact h₁.h.env) (by rw [ha.mem]; exact h₁.sk),
          li0 hA hb.gpr (by rw [hb.mem]; exact h₂.h.env) (by rw [hb.mem]; exact h₂.sk)⟩)
      fun _ _ _ => trivial
  refine relSeq (B₁ := fun w => w.sp = sp) (B₂ := fun w => w.sp = sp) (subH_ct hz hA hL T.noFrames)
    (fun u hu => subH_sp hz hA hL T.noFrames hu) (fun u hu => subH_sp hz hA hL T.noFrames hu) (ct_nextSub hA fun a b ⟨ha, hb⟩ => ⟨by rw [ha, hb], fun _ h => absurd h List.not_mem_nil⟩)

end VG.Proof.SlhDsa.PPC64LE.Fors
