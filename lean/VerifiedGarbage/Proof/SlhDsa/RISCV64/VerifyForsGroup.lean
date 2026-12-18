module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyForsLane
import VerifiedGarbage.Proof.SlhDsa.RISCV64.WotsChain
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V, `forsPk`: a group of four trees

A lane's step at height `z` (`upLane_ok`): its node and the authentication
path's node `z`, read a byte at a time from the signature, in the order the
bit of its index says, and its address's height and index; the four lanes
and their `H` (`forsUp_ok`); the heights' loop (`heights_step`); each
lane's root to its place in lane 0 of `B` (`roots_ok`); a group
(`forsGroup_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.ForsPk

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (layout)
open VG.Proof.SlhDsa (adrsOf)

variable {p : Params}

/-! ## A lane's step -/

/-- The authentication path's node `z` of lane `k`'s tree. -/
abbrev authOf (p : Params) (m : Mem) (sig : Addr) (t₀ k' z : Nat) : List Byte :=
  bytesAt m (sig + BitVec.ofNat 64 (sigOff p (tOf p t₀ k') + p.n + z * p.n)) p.n

/-- What lane `k`'s step at height `z` leaves. -/
structure UL (p : Params) (S : Addr) (kp z L : Nat) (X A : List Byte) (t t' : State) (k' : Nat) : Prop where
  keep : Keep (laneRegs k') t t'
  frame : Frame [tailA p S k'] t.mem t'.mem
  idx : t'.gpr (Verify.idxReg k') = BitVec.ofNat 64 (L / 2 ^ (z + 1))
  fld : bytesAt t'.mem (at' S (Layout.laneA k' + p.n + 16)) 16 = ufld 3 kp (z + 1) (L / 2 ^ (z + 1))
  msg : bytesAt t'.mem (at' S (Layout.laneA k' + p.n + 32)) (2 * p.n) = if L / 2 ^ z % 2 = 0 then X ++ A else A ++ X

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

theorem upLane_ok (hF : FP p) (hIa : ∀ i < p.k, I i < 2 ^ p.a) {k' t₀ z : Nat} (hk' : k' < 4)
    (ht₀ : t₀ < 2 ^ 32) (hz : z < p.a) {t : State} (hK : FK p σ S sig pk a I t)
    (h5 : t.gpr .s5 = BitVec.ofNat 64 t₀) (h6 : t.gpr .s6 = BitVec.ofNat 64 z) {X : List Byte}
    (hl : Lane p S (σ.gpr .a2).toNat z (lOf p I t₀ k' / 2 ^ z) X t k') :
    WP isa (Verify.forsUpLane p k') t
      (UL p S (σ.gpr .a2).toNat z (lOf p I t₀ k') X (authOf p σ.mem sig t₀ k' z) t · k') := by
  have hn32 := hF.n32
  have hn16 := hF.n16
  have hn8 := hF.n8
  have ha14 := hF.a14
  have hL := laneA_eq k'
  have hw := hK.wS
  obtain ⟨T, eT⟩ : ∃ T, T = tOf p t₀ k' := ⟨_, rfl⟩
  have hT : T < p.k := by rw [eT]; exact tOf_lt hF _ _
  obtain ⟨L, eL⟩ : ∃ L, L = lOf p I t₀ k' := ⟨_, rfl⟩
  have hLT : L < 2 ^ 32 := by
    rw [eL]; show tOf p t₀ k' * 2 ^ p.a + I (tOf p t₀ k') < 2 ^ 32
    rw [← eT]; exact hF.leaf hT (hIa T hT)
  rw [← eL] at hl ⊢
  have hLz : L / 2 ^ z < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hLT
  have hsl := forsSig_le hT (j := z + 1) (by omega)
  have hso : sigOff p T + p.n + z * p.n + p.n ≤ p.forsSigLen := by
    have e1 : p.n * (z + 1) = p.n * z + p.n := Nat.mul_succ _ _
    simp only [sigOff]; rw [Nat.mul_comm z p.n]; omega
  have e8 : 8 * (p.n / 8) = p.n := by omega
  unfold Verify.forsUpLane
  simp only [layout, Layout.adrsOff, Layout.msgOff]
  refine WP.seq ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine treeT_ok hF hk' ht₀ h5 fun t₁ o₁ e₁ => ?_
  rw [← eT] at e₁
  refine treeSig_ok hF e₁ (by rw [o₁.get .s4 (by decide), hK.s4]) fun t₂ o₂ e₂ => ?_
  refine wp_mv fun t₃ u₃ => mulN_ok hF.sz.nv (r := .t5) (tmp := .t6) (by decide) fun t₄ o₄ e₄ => ?_
  refine wp_add fun t₅ u₅ => wp_addi (by omega) fun t₆ u₆ => wp_li (by decide) fun t₇ u₇ => wp_and fun t₈ u₈ => ?_
  have O₆ : Only [.t2, .t5, .t6, .a4, .t4] t t₆ :=
    (o₁.trans (o₂.trans ((upd_only u₃).trans (o₄.trans ((upd_only u₅).trans (upd_only u₆)))))).mono (by decide)
  have O₈ : Only [.t2, .t5, .t6, .a4, .t4, .t0] t t₈ :=
    (O₆.trans ((upd_only u₇).trans (upd_only u₈))).mono (by decide)
  have hx₈ : t₈.gpr (Verify.idxReg k') = BitVec.ofNat 64 (L / 2 ^ z) := by
    rw [O₈.get _ (idx_nmem hk'), hl.idx]
  have hb₀ : t₈.gpr .t0 = BitVec.ofNat 64 (L / 2 ^ z % 2) := by
    rw [u₈.gpr, u₇.gpr, u₇.other _ (not_idx hk').symm, O₆.get _ (idx_nmem hk'), hl.idx, XmssPk.and1 _ (by omega)]
  have h4₈ : t₈.gpr .t4 = sig + BitVec.ofNat 64 (sigOff p T + p.n + z * p.n) := by
    rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.gpr, e₄, o₄.get .t4 (by decide),
      u₃.other _ (by decide), e₂, u₃.gpr, o₂.get .s6 (by decide), o₁.get .s6 (by decide), h6,
      BitVec.ofNat_mul_ofNat, addr_add, addr_add]
    exact congrArg (fun x => sig + BitVec.ofNat 64 x) (by omega)
  have hm₈ : t₈.mem = t.mem := O₈.mem
  have hb2 : t₈.gpr .s2 = S := by rw [O₈.get .s2 (by decide), hK.s2]
  have hw₈ : (⟨S, 65536⟩ : Region) ∈ t₈.wr := by rw [O₈.wr]; exact hw
  have hK₈ : FK p σ S sig pk a I t₈ := hK.regs hF (by decide) O₈.keep hm₈
  have hA : bytesAt t₈.mem (sig + BitVec.ofNat 64 (sigOff p T + p.n + z * p.n)) p.n = authOf p σ.mem sig t₀ k' z := by
    rw [hK₈.sigB hF.sz hso, authOf, ← eT]
  have hX : bytesAt t₈.mem (at' S (Layout.laneA k' + p.n + 32)) p.n = X := by rw [hm₈, hl.msg]
  have hsrc : InRegions (t₈.rd ++ t₈.wr) (t₈.gpr .t4 + BitVec.ofNat 64 0) (8 * (p.n / 8)) := by
    rw [h4₈, BitVec.add_zero, e8]; exact hK₈.inSig hso (by omega)
  have hsd : ∀ {o : Nat}, o + p.n ≤ 65536 → Region.Disjoint ⟨S + BitVec.ofNat 64 o, 8 * (p.n / 8)⟩
      ⟨t₈.gpr .t4 + BitVec.ofNat 64 0, 8 * (p.n / 8)⟩ := fun ho => by
    rw [h4₈, BitVec.add_zero, e8]; exact hK₈.dsig hso ho
  let MP : State → Prop := fun u => Keep [.t6, .a5, .a6, .a7] t₈ u ∧
    Frame [⟨at' S (Layout.laneA k' + p.n + 32), 2 * p.n⟩] t₈.mem u.mem ∧
    bytesAt u.mem (at' S (Layout.laneA k' + p.n + 32)) (2 * p.n) =
      if L / 2 ^ z % 2 = 0 then X ++ authOf p σ.mem sig t₀ k' z else authOf p σ.mem sig t₀ k' z ++ X
  have sub2 : ∀ x, x + p.n ≤ 2 * p.n → ∀ r ∈ [(⟨at' S (Layout.laneA k' + p.n + 32 + x), p.n⟩ : Region)],
      ∃ R ∈ [(⟨at' S (Layout.laneA k' + p.n + 32), 2 * p.n⟩ : Region)], Region.Sub r R := fun x hx r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega) (by omega)⟩
  refine WP.block_nil (WP.seq (WP.mono (Q := MP) (WP.ite _ (Steps.eval_zero_ofNat _ _ (by omega) hb₀) (fun hb₁ => ?_)
    (fun hb₀' => ?_)) fun u hu => ?_))
  · rw [← List.append_nil (copyWordsU _ _ _ _ _)]
    refine copyWordsU_ok (t := .s2) (sr := .t4) (d₂ := Layout.laneA k' + (p.n + 32) + p.n) (d₁ := 0) (w := p.n / 8)
      (by decide) (by decide) (by omega) (by omega) (by rw [hb2]; exact hK.al (by omega) (by omega))
      ⟨hsrc, by rw [hb2]; exact in_scr hw₈ (by omega), by rw [hb2]; exact hsd (by omega), by omega⟩
      fun u k₁ f₁ c₁ => WP.block_nil ⟨k₁.mono (by decide), ?_, ?_⟩
    · rw [hb2, e8, show Layout.laneA k' + (p.n + 32) + p.n = Layout.laneA k' + p.n + 32 + p.n by omega] at f₁
      exact f₁.sub (sub2 p.n (by omega))
    · rw [hb2, e8, show Layout.laneA k' + (p.n + 32) + p.n = Layout.laneA k' + p.n + 32 + p.n by omega] at f₁ c₁
      rw [h4₈, BitVec.add_zero] at c₁
      simp only [of_decide_eq_true hb₁, ↓reduceIte]
      rw [show 2 * p.n = p.n + p.n by omega, Wots4.bytesAt_split, c₁, hA,
        Wots4.keepScr f₁ (by omega) (by omega) (by omega), hX]
  · refine copyWords_ok (t := .s2) (sr := .s2) (d₂ := Layout.laneA k' + (p.n + 32) + p.n)
      (d₁ := Layout.laneA k' + (p.n + 32)) (w := p.n / 8) (by decide) (by decide) (by omega) (by omega)
      (by rw [hb2]; exact hK.al (by omega) (by omega)) (by rw [hb2]; exact hK.al (by omega) (by omega))
      ⟨by rw [hb2]; exact in_scr' hw₈ (by omega), by rw [hb2]; exact in_scr hw₈ (by omega),
        by rw [hb2, e8]; exact disj_scr S (by omega) (by omega) (by omega), by omega⟩ fun u₁ k₁ f₁ c₁ => ?_
    rw [hb2, e8, show Layout.laneA k' + (p.n + 32) + p.n = Layout.laneA k' + p.n + 32 + p.n by omega] at f₁ c₁
    rw [show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega] at c₁
    have hb₁ : u₁.gpr .s2 = S := by rw [k₁.get .s2 (by decide), hb2]
    have h4₁ : u₁.gpr .t4 = t₈.gpr .t4 := k₁.get .t4 (by decide)
    rw [← List.append_nil (copyWordsU _ _ _ _ _)]
    refine copyWordsU_ok (t := .s2) (sr := .t4) (d₂ := Layout.laneA k' + (p.n + 32)) (d₁ := 0) (w := p.n / 8)
      (by decide) (by decide) (by omega) (by omega) (by rw [hb₁]; exact hK.al (by omega) (by omega))
      ⟨by rw [h4₁, k₁.rd, k₁.wr]; exact hsrc, by rw [hb₁]; exact in_scr (by rw [k₁.wr]; exact hw₈) (by omega),
        by rw [hb₁, h4₁]; exact hsd (by omega), by omega⟩
      fun u k₂ f₂ c₂ => WP.block_nil ⟨(k₁.trans k₂).mono (by decide), ?_, ?_⟩
    · rw [hb₁, e8, show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega] at f₂
      exact (f₁.sub (sub2 p.n (by omega))).trans (f₂.sub (by
        have := sub2 0 (by omega); rwa [Nat.add_zero] at this))
    · rw [hb₁, e8, show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega] at f₂ c₂
      rw [h4₁, h4₈, BitVec.add_zero] at c₂
      have hdec : ¬ (L / 2 ^ z % 2 = 0) := fun h => by simp [h] at hb₀'
      simp only [hdec, ↓reduceIte]
      have hA₁ : bytesAt u₁.mem (sig + BitVec.ofNat 64 (sigOff p T + p.n + z * p.n)) p.n =
          authOf p σ.mem sig t₀ k' z := by
        rw [← hA]
        exact bytesAt_frame f₁ (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact (hK₈.dsig hso (by omega)).symm) (by omega)
      rw [show 2 * p.n = p.n + p.n by omega, Wots4.bytesAt_split, c₂, hA₁,
        Wots4.keepScr f₂ (by omega) (by omega) (by omega), c₁, hX]
  · obtain ⟨ku, fu, bu⟩ := hu
    have hbu : u.gpr .s2 = S := by rw [ku.get .s2 (by decide), hb2]
    have hwu : (⟨S, 65536⟩ : Region) ∈ u.wr := by rw [ku.wr]; exact hw₈
    refine wp_srl (by decide) fun u₁ v₁ => wp_addi (by decide) fun u₂ v₂ => ?_
    have hid₂ : u₂.gpr (Verify.idxReg k') = BitVec.ofNat 64 (L / 2 ^ (z + 1)) := by
      rw [v₂.other _ (not_idx hk').symm, v₁.gpr, ku.get _ (idx_nmem hk'), hx₈,
        XmssPk.shr_ofNat _ _ (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have h2₂ : u₂.gpr .t2 = BitVec.ofNat 64 (z + 1) := by
      rw [v₂.gpr, v₁.other .s6 (not_idx hk'), ku.get .s6 (by decide), O₈.get .s6 (by decide), h6,
        BitVec.ofNat_add_ofNat]
    have hb₂ : u₂.gpr .s2 = S := by rw [v₂.other _ (by decide), v₁.other .s2 (not_idx hk'), hbu]
    have hw₂ : (⟨S, 65536⟩ : Region) ∈ u₂.wr := by rw [v₂.wr, v₁.wr]; exact hwu
    have hzl : (BitVec.ofNat 64 (z + 1)).toNat = z + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hil : (BitVec.ofNat 64 (L / 2 ^ (z + 1))).toNat = L / 2 ^ (z + 1) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := Nat.div_le_self L (2 ^ (z + 1)); omega)
    refine setFieldR_ok (b := .s2) (r := .t2) (by decide) (by decide) (by omega)
      (by rw [hb₂]; exact in_scr hw₂ (by omega)) fun u₃ f₃ => ?_
    have hb₃ : u₃.gpr .s2 = S := by rw [f₃.keep.get .s2 (by decide), hb₂]
    rw [← List.append_nil (setFieldR _ _ _)]
    refine setFieldR_ok (b := .s2) (r := Verify.idxReg k') (by decide) (not_idx hk').symm (by omega)
      (by rw [hb₃]; exact in_scr (by rw [f₃.keep.wr]; exact hw₂) (by omega)) fun u₄ f₄ => WP.block_nil ?_
    have e₃ := f₃.frame; have e₄ := f₄.frame; have b₃ := f₃.bytes; have b₄ := f₄.bytes
    rw [hb₂] at e₃ b₃
    rw [hb₃] at e₄ b₄
    rw [h2₂, hzl] at b₃
    rw [f₃.keep.get _ (idx_nmem hk'), hid₂, hil] at b₄
    have hm₂ : u₂.mem = u.mem := by rw [v₂.mem, v₁.mem]
    rw [hm₂] at e₃
    have hfl : bytesAt u.mem (at' S (Layout.laneA k' + p.n + 16)) 16 =
        bytesAt t.mem (at' S (Layout.laneA k' + p.n + 16)) 16 := by
      rw [Wots4.keepScr fu (by omega) (by omega) (by omega), hm₈]
    obtain ⟨s₁, s₂⟩ := split16 (Proof.SlhDsa.length_toByte' 3 4) (Proof.SlhDsa.length_toByte' _ 4) (hfl.trans hl.fld)
    have kfin : Keep baseR u₁ u₄ :=
      ((upd_only v₂).keep.trans (f₃.keep.trans f₄.keep)).mono (by decide)
    have ka : Keep baseR t u := (O₈.keep.trans ku).mono (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hv₁ : Upd u u₁ (Verify.idxReg k') (u.gpr (Verify.idxReg k') >>> 1) := v₁
      exact keep_idx ka hv₁ kfin
    · rw [hm₈] at fu
      exact ((fu.sub (sub_tail S (x := 32) (by omega) (by simp only [Layout.strideA]; omega) hn32)).trans
        (e₃.sub (sub_tail S (x := 24) (by omega) (by simp only [Layout.strideA]; omega) hn32))).trans
        (e₄.sub (sub_tail S (x := 28) (by omega) (by simp only [Layout.strideA]; omega) hn32))
    · rw [f₄.keep.get _ (idx_nmem hk'), f₃.keep.get _ (idx_nmem hk'), hid₂]
    · refine fld4 (m₁ := u.mem) (m₂ := u.mem) (by omega) (Frame.refl _ _)
        (by rw [show Layout.laneA k' + p.n + 16 + 8 = Layout.laneA k' + p.n + 24 by omega]; exact e₃)
        (by rw [show Layout.laneA k' + p.n + 16 + 12 = Layout.laneA k' + p.n + 28 by omega]; exact e₄) s₁ s₂
        (by rw [show Layout.laneA k' + p.n + 16 + 8 = Layout.laneA k' + p.n + 24 by omega]; exact b₃)
        (by rw [show Layout.laneA k' + p.n + 16 + 12 = Layout.laneA k' + p.n + 28 by omega]; exact b₄)
    · rw [Wots4.keepScr e₄ (by omega) (by omega) (by omega), Wots4.keepScr e₃ (by omega) (by omega) (by omega), bu]

end

/-! ## The four lanes' steps and their `H` -/

/-- A lane done at height `z`: its message `Y` for `H`. -/
structure LU (p : Params) (S : Addr) (kp z L : Nat) (Y : List Byte) (t : State) (k' : Nat) : Prop where
  idx : t.gpr (Verify.idxReg k') = BitVec.ofNat 64 (L / 2 ^ (z + 1))
  fld : bytesAt t.mem (at' S (Layout.laneA k' + p.n + 16)) 16 = ufld 3 kp (z + 1) (L / 2 ^ (z + 1))
  msg : bytesAt t.mem (at' S (Layout.laneA k' + p.n + 32)) (2 * p.n) = Y

theorem LU.keep {S : Addr} {kp z L : Nat} {Y : List Byte} {t t' : State} {j k : Nat} (hn : p.n ≤ 32)
    (h : LU p S kp z L Y t j) (hj : j < 4) (hk : k < 4) (hjk : j ≠ k)
    (hr : t'.gpr (Verify.idxReg j) = t.gpr (Verify.idxReg j))
    (hf : Frame [tailA p S k] t.mem t'.mem) : LU p S kp z L Y t' j := by
  have := laneA_eq j
  have := laneA_eq k
  refine ⟨by rw [hr, h.idx], ?_, ?_⟩
  · rw [Wots4.keepScr hf (by simp only [Layout.strideA]; omega) (by simp only [Layout.strideA]; omega) (by omega), h.fld]
  · rw [Wots4.keepScr hf (by simp only [Layout.strideA]; omega) (by simp only [Layout.strideA]; omega) (by omega), h.msg]

/-- Lane `k`'s message at height `z`, from its node `X`. -/
abbrev yOf (p : Params) (m : Mem) (sig : Addr) (I : Nat → Nat) (t₀ z k' : Nat) (X : List Byte) : List Byte :=
  if lOf p I t₀ k' / 2 ^ z % 2 = 0 then X ++ authOf p m sig t₀ k' z else authOf p m sig t₀ k' z ++ X

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

/-- After the first `j` lanes of height `z`. -/
structure UP (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (t₀ z : Nat)
    (X : Nat → List Byte) (j : Nat) (u : State) : Prop where
  fk : FK p σ S sig pk a I u
  s5 : u.gpr .s5 = BitVec.ofNat 64 t₀
  s6 : u.gpr .s6 = BitVec.ofNat 64 z
  roots : RT p σ S sig pk a I t₀ u.mem
  done : ∀ k' < j, LU p S (σ.gpr .a2).toNat z (lOf p I t₀ k') (yOf p σ.mem sig I t₀ z k' (X k')) u k'
  todo : ∀ k' < 4, j ≤ k' → Lane p S (σ.gpr .a2).toNat z (lOf p I t₀ k' / 2 ^ z) (X k') u k'

theorem upStep (hF : FP p) (hIa : ∀ i < p.k, I i < 2 ^ p.a) {t₀ z : Nat} (ht₀ : t₀ < 2 ^ 32) (hz : z < p.a)
    {X : Nat → List Byte} {j : Nat} (hj : j < 4) {u : State} (h : UP p σ S sig pk a I t₀ z X j u) :
    WP isa (Verify.forsUpLane p j) u (UP p σ S sig pk a I t₀ z X (j + 1)) := by
  have hn32 := hF.n32
  refine WP.mono (upLane_ok hF hIa hj ht₀ hz h.fk h.s5 h.s6 (h.todo j hj (Nat.le_refl _))) fun u' ul => ?_
  refine ⟨h.fk.step hF (fr_lane hj) ul.keep ul.frame (tailA_safe hF.sz S hj),
    by rw [ul.keep.get .s5 (not_lane hj), h.s5], by rw [ul.keep.get .s6 (not_lane hj), h.s6],
    h.roots.keep hF ul.frame (roots_tail hF S hj), fun k' hk' => ?_,
    fun k' hk₄ hk' => (h.todo k' hk₄ (by omega)).keep hn32 hk₄ hj (by omega)
      (ul.keep.get _ (idx_not_lane hk₄ hj (by omega))) ul.frame⟩
  by_cases e : k' = j
  · subst e; exact ⟨ul.idx, ul.fld, ul.msg⟩
  · exact (h.done k' (by omega)).keep hn32 (by omega) hj e (ul.keep.get _ (idx_not_lane (by omega) hj e)) ul.frame

/-- `forsUp` at height `z`: each lane's node the `H` of its message. -/
theorem forsUp_ok (hF : FP p) (hIa : ∀ i < p.k, I i < 2 ^ p.a) {f : Shake.Fns} (hv : Wots4.T4Ok p f.t4)
    (hd : sdepth f.t4 ≤ t4Stack) {t₀ z : Nat} (ht₀ : t₀ < 2 ^ 32) (hz : z < p.a) {X : Nat → List Byte} {t : State}
    (hg : GS p σ S sig pk a I t₀ z X t) (h6 : t.gpr .s6 = BitVec.ofNat 64 z) :
    WP isa (Verify.forsUp p f) t fun t' =>
      GS p σ S sig pk a I t₀ (z + 1) (fun k' => H p pk (adrsOf a 3 (σ.gpr .a2).toNat (z + 1)
        (lOf p I t₀ k' / 2 ^ (z + 1))) (yOf p σ.mem sig I t₀ z k' (X k'))) t' ∧
      t'.gpr .s6 = BitVec.ofNat 64 (z + 1) ∧ t'.gpr .t0 = BitVec.ofNat 64 (z + 1) - BitVec.ofNat 64 p.a := by
  have hn32 := hF.n32
  have hn16 := hF.n16
  have hn8 := hF.n8
  have u0 : UP p σ S sig pk a I t₀ z X 0 t :=
    ⟨hg.fk, hg.s5, h6, hg.roots, fun _ h => absurd h (by omega), fun k' hk _ => hg.lanes k' hk⟩
  unfold Verify.forsUp
  refine WP.seq (WP.mono (upStep hF hIa ht₀ hz (by decide) u0) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (upStep hF hIa ht₀ hz (by decide) h₁) fun t₂ h₂ => ?_)
  refine WP.seq (WP.mono (upStep hF hIa ht₀ hz (by decide) h₂) fun t₃ h₃ => ?_)
  refine WP.seq (WP.mono (upStep hF hIa ht₀ hz (by decide) h₃) fun t₄ h₄ => ?_)
  refine WP.seq (th4_ok hF hv hd f.t4name (len := 3 * p.n + 32) (by omega) (by omega) (by omega)
    hF.sz.fok.lenH h₄.fk fun t₅ X₅ hpr ho hf => ?_)
  refine wp_addi (by decide) fun t₆ u₆ => wp_subi (by have := hF.a14; omega) fun t₇ u₇ => WP.block_nil ?_
  have O : Only [.s6, .t0] t₅ t₇ := ((upd_only u₆).trans (upd_only u₇)).mono (by decide)
  have h6₅ : t₅.gpr .s6 = BitVec.ofNat 64 z := by rw [hpr .s6 (by decide), h₄.s6]
  have h6₆ : t₆.gpr .s6 = BitVec.ofNat 64 (z + 1) := by rw [u₆.gpr, h6₅, BitVec.ofNat_add_ofNat]
  refine ⟨⟨X₅.regs hF (by decide) O.keep O.mem, by rw [O.get .s5 (by decide), hpr .s5 (by decide), h₄.s5],
    fun k' hk' => ?_, by rw [O.mem]; exact h₄.roots.keep hF hf (roots_t4ch hF h₄.fk.reg.stk_scr)⟩,
    by rw [u₇.other _ (by decide), h6₆], by rw [u₇.gpr, h6₆]⟩
  have hl := h₄.done k' hk'
  refine lane_call hF hk' h₄.fk hl.idx hl.fld
    (by rw [O.get _ (idx_nmem hk'), hpr _ (idx_preserved hk')]) (by rw [O.mem]; exact hf)
    (by rw [O.mem]; exact ho k' hk') (M := yOf p σ.mem sig I t₀ z k' (X k'))
    (by rw [show 3 * p.n + 32 - p.n - 32 = 2 * p.n by omega]; exact hl.msg) (by omega) ?_
  rw [← hF.sz.fok.tw.H _ _ _ (env_pk h₄.fk.env) (Proof.SlhDsa.adrsOf_length (env_a16 h₄.fk.env) _ _ _ _)]
  simp only [adrsOf, ufld, List.append_assoc]

end

/-! ## The heights -/

theorem rootZ_succ {m : Mem} {sig : Addr} {pk a : List Byte} {kp : Nat} {I : Nat → Nat} {t₀ z : Nat} (k' : Nat)
    (hz : z < p.a) :
    H p pk (adrsOf a 3 kp (z + 1) (lOf p I t₀ k' / 2 ^ (z + 1)))
        (yOf p m sig I t₀ z k' (rootZ p m sig pk a kp I (tOf p t₀ k') z)) =
      rootZ p m sig pk a kp I (tOf p t₀ k') (z + 1) := by
  have hzn : p.n * z + p.n ≤ p.a * p.n := by
    rw [Nat.mul_comm p.a p.n, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hz
  simp only [rootZ, Proof.SlhDsa.path, yOf, authOf, lOf]
  rw [chunk, XmssPk.bytesAt_drop_take _ _ hzn, addr_add, Nat.mul_comm p.n z]

/-- The heights' loop at measure `m`: height `a - m`. -/
def HI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (t₀ : Nat) (m : Nat)
    (u : State) : Prop :=
  1 ≤ m ∧ m ≤ p.a ∧ GS p σ S sig pk a I t₀ (p.a - m)
    (fun k' => rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I (tOf p t₀ k') (p.a - m)) u ∧
    u.gpr .s6 = BitVec.ofNat 64 (p.a - m)

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

/-- A pass of the heights' loop. -/
theorem heights_step (hF : FP p) (hIa : ∀ i < p.k, I i < 2 ^ p.a) {f : Shake.Fns} (hv : Wots4.T4Ok p f.t4)
    (hd : sdepth f.t4 ≤ t4Stack) {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) (m : Nat) (u : State)
    (hu : HI p σ S sig pk a I t₀ m u) :
    WP isa (Verify.forsUp p f) u fun u' =>
      isa.eval (.nonzero .t0) u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → GS p σ S sig pk a I t₀ p.a
        (fun k' => rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I (tOf p t₀ k') p.a) u') ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ HI p σ S sig pk a I t₀ (m - 1) u') := by
  obtain ⟨hm1, hma, hg, h6⟩ := hu
  have ha := hF.a14
  refine WP.mono (forsUp_ok hF hIa hv hd ht₀ (by omega) hg h6) fun u' ⟨hg', h6', h0'⟩ => ?_
  have e : ∀ k', H p pk (adrsOf a 3 (σ.gpr .a2).toNat (p.a - m + 1) (lOf p I t₀ k' / 2 ^ (p.a - m + 1)))
      (yOf p σ.mem sig I t₀ (p.a - m) k' (rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I (tOf p t₀ k') (p.a - m))) =
      rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I (tOf p t₀ k') (p.a - m + 1) := fun k' => rootZ_succ k' (by omega)
  simp only [e] at hg'
  have hev : isa.eval (.nonzero .t0) u' = some (decide (m ≠ 1)) := by
    rw [Steps.eval_nonzero, h0', XmssPk.sub_bne (by omega) (by omega)]
    exact congrArg some (decide_eq_decide.mpr ⟨fun h h' => h (by omega), fun h h' => h (by omega)⟩)
  refine ⟨hev, fun hd => ?_, fun hd => ?_⟩
  · have : m = 1 := by simpa using hd
    subst this
    rwa [show p.a - 1 + 1 = p.a by omega] at hg'
  · have : m ≠ 1 := by simpa using hd
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · rwa [show p.a - m + 1 = p.a - (m - 1) by omega] at hg'
    · rw [h6']; congr 1; omega

end

/-! ## The roots -/

/-- The block of lane `k`'s root. -/
abbrev rootL (p : Params) (k' : Nat) : List Instr :=
  Verify.treeT p k' ++ [Thash4.mov .t3 .t2] ++ mulN p.n .t3 .t5 ++ [.add .t3 .t3 .s2] ++
    lea .t4 .t3 (Layout.laneB 0 + (layout p).msgOff) ++
    copyWords .t4 0 .s2 (Layout.laneA k' + (layout p).msgOff) (p.n / 8)

/-- The registers a root's block changes. -/
abbrev rootR : List Reg := [.t2, .t3, .t4, .t5, .t6, .a4]

theorem root_sep {c T n : Nat} (h : c ≠ T) : c * n + n ≤ T * n ∨ T * n + n ≤ c * n := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact .inl (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h)
  · exact .inr (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h)

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

theorem rootLane_ok (hF : FP p) {k' t₀ : Nat} (hk' : k' < 4) (ht₀ : t₀ < 2 ^ 32) {u : State}
    (hK : FK p σ S sig pk a I u) (h5 : u.gpr .s5 = BitVec.ofNat 64 t₀) {is : List Instr} {Q : State → Prop}
    (K : ∀ u', Keep rootR u u' → Frame [⟨rootAt p S (tOf p t₀ k'), p.n⟩] u.mem u'.mem →
      bytesAt u'.mem (rootAt p S (tOf p t₀ k')) p.n = bytesAt u.mem (at' S (Layout.laneA k' + p.n + 32)) p.n →
      WP isa (.block is) u' Q) :
    WP isa (.block (rootL p k' ++ is)) u Q := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  have hL := laneA_eq k'
  have hB := laneB0_eq
  have hT := tOf_lt hF t₀ k'
  have hTn := root_le hT
  have hkn := hF.kn
  have e8 : 8 * (p.n / 8) = p.n := by omega
  have hTn8 : tOf p t₀ k' * p.n % 8 = 0 := by rw [Nat.mul_mod, hn8, Nat.mul_zero, Nat.zero_mod]
  simp only [rootL, layout, Layout.msgOff, List.append_assoc, List.cons_append, List.nil_append]
  refine treeT_ok hF hk' ht₀ h5 fun u₁ o₁ e₁ => wp_mv fun u₂ v₂ =>
    mulN_ok hF.sz.nv (r := .t3) (tmp := .t5) (by decide) fun u₃ o₃ e₃ => wp_add fun u₄ v₄ => ?_
  refine lea_ok (Or.inr (by decide)) (by rw [hB]; omega) fun u₅ o₅ e₅ => ?_
  have O : Only rootR u u₅ := ((o₁.trans (upd_only v₂)).trans (o₃.trans ((upd_only v₄).trans o₅))).mono (by decide)
  have hb : u₅.gpr .s2 = S := by rw [O.get .s2 (by decide), hK.s2]
  have hd : u₅.gpr .t4 + BitVec.ofNat 64 0 = rootAt p S (tOf p t₀ k') := by
    rw [BitVec.add_zero, e₅, v₄.gpr, e₃, v₂.gpr, e₁, o₃.get .s2 (by decide), v₂.other .s2 (by decide),
      o₁.get .s2 (by decide), hK.s2, BitVec.ofNat_mul_ofNat, BitVec.add_comm _ S, BitVec.add_assoc,
      BitVec.ofNat_add_ofNat]
    exact congrArg (fun x => S + BitVec.ofNat 64 x) (by omega)
  have hw : (⟨S, 65536⟩ : Region) ∈ u₅.wr := by rw [O.wr]; exact hK.wS
  refine copyWords_ok (t := .t4) (sr := .s2) (d₂ := 0) (d₁ := Layout.laneA k' + (p.n + 32)) (w := p.n / 8)
    (by decide) (by decide) (by omega) (by omega)
    (by rw [hb]; exact hK.al (by omega) (by omega))
    (by rw [hd]; exact hK.al (by rw [hB]; omega) (by rw [hB]; omega))
    ⟨by rw [hb]; exact in_scr' hw (by omega), by rw [hd, e8]; exact in_scr hw (by rw [hB]; omega),
      by rw [hd, hb, e8]; exact disj_scr S (by rw [hB]; omega) (by rw [hB]; omega) (by omega), by omega⟩
    fun u' k₁ f₁ c₁ => ?_
  rw [hd, e8] at f₁ c₁
  rw [hb, show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega, O.mem] at c₁
  rw [O.mem] at f₁
  exact K u' ((O.keep.trans k₁).mono (by decide)) f₁ c₁

/-- The roots' block: each lane's root to its place, then the next group's first tree. -/
theorem roots_ok (hF : FP p) {t₀ : Nat} (ht₀ : t₀ < p.k) {u : State} (hK : FK p σ S sig pk a I u)
    (h5 : u.gpr .s5 = BitVec.ofNat 64 t₀)
    (hl : ∀ k' < 4, bytesAt u.mem (at' S (Layout.laneA k' + p.n + 32)) p.n =
      rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I (tOf p t₀ k') p.a)
    (hR : RT p σ S sig pk a I t₀ u.mem) :
    WP isa (.block ((List.range 4).flatMap (rootL p) ++
      ([.addi .s5 .s5 4, .addi .t0 .s5 (-(p.k : Int)), .shift .srl .d .t0 .t0 63] : List Instr))) u fun u' =>
      FK p σ S sig pk a I u' ∧ u'.gpr .s5 = BitVec.ofNat 64 (t₀ + 4) ∧
      u'.gpr .t0 = BitVec.ofNat 64 (if t₀ + 4 < p.k then 1 else 0) ∧ RT p σ S sig pk a I (t₀ + 4) u'.mem := by
  have hn32 := hF.n32
  have hkn := hF.kn
  have hk := hF.k35
  have hB := laneB0_eq
  let P : Nat → State → Prop := fun j v => FK p σ S sig pk a I v ∧ Keep rootR u v ∧
    Frame [rootsR p S] u.mem v.mem ∧ ∀ c' < p.k, (c' < t₀ ∨ ∃ k' < j, c' = tOf p t₀ k') →
      bytesAt v.mem (rootAt p S c') p.n = rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I c' p.a
  have hsubR : ∀ {T : Nat}, T < p.k → ∀ r ∈ [(⟨rootAt p S T, p.n⟩ : Region)], ∃ R ∈ [rootsR p S],
      Region.Sub r R := fun hT r hr => by
    have := root_le hT
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub S (by omega) (by omega)⟩
  refine WP.block_append (WP.mono (wp_range_flatMap (f := rootL p) (P := P) 4
    ⟨hK, Keep.refl _ _, Frame.refl _ _, fun c' hc h => ?_⟩ fun j hj v ⟨hv, kv, fv, rv⟩ => ?_)
    fun v ⟨hv, kv, fv, rv⟩ => ?_)
  · rcases h with h | ⟨k', hk', _⟩
    · exact hR c' hc h
    · exact absurd hk' (by omega)
  · have hT := tOf_lt hF t₀ j
    rw [← List.append_nil (rootL p j)]
    refine rootLane_ok hF hj (by omega) hv (by rw [kv.get .s5 (by decide), h5]) fun v' k₁ f₁ c₁ => WP.block_nil
      ⟨hv.step hF (by decide) k₁ f₁ fun r hr => by
          have := root_le hT
          simp only [List.mem_singleton] at hr; subst hr
          exact ⟨_, _, rfl, .inr (.inr (.inr ⟨by rw [hB]; omega, by rw [hB]; simp only [Layout.strideB]; omega⟩))⟩,
        (kv.trans k₁).mono (by decide), fv.trans (f₁.sub (hsubR hT)), fun c' hc h => ?_⟩
    by_cases e : c' = tOf p t₀ j
    · rw [e, c₁, Wots4.keepScr fv (by rw [laneA_eq, hB]; omega) (by rw [hB]; omega) (by rw [laneA_eq]; omega), hl j hj]
    · have := root_le hc
      have := root_le hT
      have hs := root_sep (n := p.n) e
      show bytesAt v'.mem (at' S (Layout.laneB 0 + p.n + 32 + c' * p.n)) p.n = _
      rw [Wots4.keepScr (a := Layout.laneB 0 + p.n + 32 + tOf p t₀ j * p.n) f₁ (by omega) (by rw [hB]; omega)
        (by rw [hB]; omega)]
      refine rv c' hc (h.imp_right fun ⟨k'', hk'', h'⟩ => ⟨k'', ?_, h'⟩)
      by_contra hne
      exact e (by rw [h', show k'' = j by omega])
  · refine wp_addi (by decide) fun v₁ w₁ => wp_subi (by omega) fun v₂ w₂ => wp_srl (by decide) fun v₃ w₃ =>
      WP.block_nil ?_
    have O : Only [.s5, .t0] v v₃ := ((upd_only w₁).trans ((upd_only w₂).trans (upd_only w₃))).mono (by decide)
    have h5' : v₁.gpr .s5 = BitVec.ofNat 64 (t₀ + 4) := by
      rw [w₁.gpr, kv.get .s5 (by decide), h5, BitVec.ofNat_add_ofNat]
    refine ⟨hv.regs hF (by decide) O.keep O.mem, by rw [w₃.other _ (by decide), w₂.other _ (by decide), h5'],
      by rw [w₃.gpr, w₂.gpr, h5', lt_bit (by omega) (by omega)], fun c' hc h => ?_⟩
    rw [O.mem]
    refine rv c' hc ?_
    by_cases h' : c' < t₀
    · exact .inl h'
    · exact .inr ⟨c' - t₀, by omega, by simp only [tOf]; omega⟩

end

/-! ## A group -/

/-- What a group from `t₀` needs. -/
structure GP (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (I : Nat → Nat) (t₀ : Nat) (u : State) :
    Prop where
  fk : FK p σ S sig pk a I u
  s5 : u.gpr .s5 = BitVec.ofNat 64 t₀
  lt : t₀ < p.k
  roots : RT p σ S sig pk a I t₀ u.mem

section
variable {σ : State} {S sig : Addr} {pk a : List Byte} {I : Nat → Nat}

/-- The heights' start: height 0. -/
theorem li6_ok (hF : FP p) {t₀ : Nat} {t : State}
    (g₁ : GS p σ S sig pk a I t₀ 0 (fun k' => rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I (tOf p t₀ k') 0) t) :
    WP isa (.block [.li .s6 0]) t (HI p σ S sig pk a I t₀ p.a) := by
  have ha := hF.a6
  refine wp_li (imm := 0) (by decide) fun t₂ u₂ => WP.block_nil ?_
  refine ⟨by omega, Nat.le_refl _, ?_, ?_⟩
  · rw [Nat.sub_self]
    exact ⟨g₁.fk.regs hF (by decide) (upd_only u₂).keep u₂.mem, by rw [u₂.other _ (by decide), g₁.s5],
      fun k' hk' => ⟨by rw [u₂.other _ (not_idx hk' (r := .s6)).symm, (g₁.lanes k' hk').idx],
        by rw [u₂.mem, (g₁.lanes k' hk').fld], by rw [u₂.mem, (g₁.lanes k' hk').msg]⟩,
      by rw [u₂.mem]; exact g₁.roots⟩
  · rw [u₂.gpr, Nat.sub_self]

/-- A group: the roots of its trees, and the next group's first tree. -/
theorem forsGroup_ok (hF : FP p) (hIa : ∀ i < p.k, I i < 2 ^ p.a) {f : Shake.Fns} (hv : Wots4.T4Ok p f.t4)
    (hd : sdepth f.t4 ≤ t4Stack) {t₀ : Nat} {u : State} (hg : GP p σ S sig pk a I t₀ u) :
    WP isa (Verify.forsGroup p f) u fun u' =>
      FK p σ S sig pk a I u' ∧ u'.gpr .s5 = BitVec.ofNat 64 (t₀ + 4) ∧
      u'.gpr .t0 = BitVec.ofNat 64 (if t₀ + 4 < p.k then 1 else 0) ∧ RT p σ S sig pk a I (t₀ + 4) u'.mem := by
  have hk := hF.k35
  have ha := hF.a6
  have ht₀ : t₀ < 2 ^ 32 := by have := hg.lt; omega
  unfold Verify.forsGroup
  refine WP.seq (WP.mono (forsLeaves_ok hF hIa hv hd ht₀ hg.fk hg.s5 hg.roots) fun t₁ g₁ => ?_)
  refine WP.seq (WP.mono (li6_ok hF g₁) fun t₂ hu => ?_)
  refine WP.seq (WP.mono (wpLoop (I := HI p σ S sig pk a I t₀) (Q := GS p σ S sig pk a I t₀ p.a
      (fun k' => rootZ p σ.mem sig pk a (σ.gpr .a2).toNat I (tOf p t₀ k') p.a)) (fun m => decide (m ≠ 1)) (· - 1)
    (heights_step hF hIa hv hd ht₀) p.a hu) fun v hv => ?_)
  exact roots_ok hF hg.lt hv.fk hv.s5 (fun k' hk' => by
    have := (hv.lanes k' hk').msg; exact this) hv.roots

end

end VG.Proof.SlhDsa.RISCV64.ForsPk
