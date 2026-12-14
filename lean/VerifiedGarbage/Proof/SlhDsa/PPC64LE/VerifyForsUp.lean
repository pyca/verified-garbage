module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsLeaves
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `forsPk`: a lane at a height

As AArch64's (`Proof/SlhDsa/AArch64/VerifyForsUp.lean`). `forsUpLane k` at
height `z` (`upLane_ok`): lane `k`'s message its node and the authentication
path's node `z`, in the order bit `z` of its leaf says; its address's height
`z + 1` and index `⌊L / 2^(z+1)⌋`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.ForsPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Rest)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr bytesAt_frame readW_frame)

variable {p : Params}

/-- The first two fields of 16 bytes. -/
theorem split16 {m : Mem} {S : Addr} {d : Nat} {A B C D : List Byte} (hA : A.length = 4) (hB : B.length = 4)
    (h : bytesAt m (at' S d) 16 = A ++ (B ++ (C ++ D))) :
    bytesAt m (at' S d) 4 = A ∧ bytesAt m (at' S (d + 4)) 4 = B := by
  rw [show (16 : Nat) = 4 + 12 from rfl, bytesAt_cat] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [TreeBase.bytesAt_length, hA])
  rw [show (12 : Nat) = 4 + 8 from rfl, bytesAt_cat] at h₂
  exact ⟨h₁, (List.append_inj h₂ (by rw [TreeBase.bytesAt_length, hB])).1⟩

theorem and1 (x : Nat) : BitVec.ofNat 64 x &&& BitVec.ofNat 64 1 = BitVec.ofNat 64 (x % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (1 % 2 ^ 64 : Nat) = 1 from rfl, Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (by decide)]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))).symm

theorem shr1 (x : Nat) (hx : x < 2 ^ 64) : BitVec.ofNat 64 x >>> 1 = BitVec.ofNat 64 (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hx]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)).symm

/-- The authentication path's node `z` of lane `k`'s tree. -/
abbrev authOf (p : Params) (m : Mem) (sig : Addr) (t₀ k' z : Nat) : List Byte :=
  bytesAt m (sig + BitVec.ofNat 64 (sigOff p (tOf p t₀ k') + p.n + z * p.n)) p.n

/-- What lane `k`'s step at height `z` leaves. -/
structure UL (p : Params) (S : Addr) (kp z L : Nat) (X A : List Byte) (t t' : State) (k' : Nat) : Prop where
  keep : Keep (laneRegs k') t t'
  frame : Frame [tailA p S k'] t.mem t'.mem
  idx : t'.gpr (idxReg k') = BitVec.ofNat 64 (L / 2 ^ (z + 1))
  fld : bytesAt t'.mem (at' S (Layout.laneA k' + p.n + 16)) 16 = ufld 3 kp (z + 1) (L / 2 ^ (z + 1))
  msg : bytesAt t'.mem (at' S (Layout.laneA k' + p.n + 32)) (2 * p.n) = if L / 2 ^ z % 2 = 0 then X ++ A else A ++ X

theorem idx_ne' : ∀ j < 4, ∀ r ∈ [Reg.r19, .r20, .r21, .r22, .r23], r ∉ [idxReg j] := by decide

theorem idx_n6 : ∀ j < 4, idxReg j ∉ [Reg.r6, .r7, .r8, .r9, .r10, .r12] := by decide

theorem idx_n9 : ∀ j < 4, idxReg j ∉ [Reg.r9] := by decide

theorem idx_n10 : ∀ j < 4, idxReg j ∉ [Reg.r10] := by decide

theorem upLane_ok (hF : FP p) {σ : State} {S sig : Addr} (c : Ctx p σ S sig) {pk a : List Byte}
    {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a) {k' t₀ z : Nat} (hk' : k' < 4) (ht₀ : t₀ < 2 ^ 32)
    (hz : z < p.a) {t : State} (hK : FK p σ S sig pk a I t) (h22 : t.gpr .r22 = BitVec.ofNat 64 t₀)
    (h23 : t.gpr .r23 = BitVec.ofNat 64 z) {X : List Byte}
    (hl : Lane p S (σ.gpr .r5).toNat z (lOf p I t₀ k' / 2 ^ z) X t k') :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.forsUpLane p k') t
      (UL p S (σ.gpr .r5).toNat z (lOf p I t₀ k') X (authOf p σ.mem sig t₀ k' z) t · k') := by
  have hn32 := hF.n32
  have hn16 := hF.n16
  have hn8 := hF.n8
  have hL := ForsPk.laneA_eq k'
  have hw : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [hK.wr]; exact c.scr
  obtain ⟨T, eT⟩ : ∃ T, T = tOf p t₀ k' := ⟨_, rfl⟩
  have hT : T < p.k := by rw [eT]; exact tOf_lt hF _ _
  have hLT : lOf p I t₀ k' < 2 ^ 32 := by
    show tOf p t₀ k' * 2 ^ p.a + I (tOf p t₀ k') < 2 ^ 32
    rw [← eT]; exact hF.leaf hT (hIa T hT)
  have hsl := forsSig_le hT (j := z + 1) (by omega)
  have hso : sigOff p T + p.n + z * p.n + p.n ≤ p.forsSigLen := by
    have e1 : p.n * (z + 1) = p.n * z + p.n := Nat.mul_succ _ _
    simp only [sigOff]; rw [Nat.mul_comm z p.n]; omega
  have hsf := c.sfit
  have e8 : 8 * (p.n / 8) = p.n := by omega
  have hi6 := idx_n6 k' hk'
  unfold Impl.SlhDsa.PPC64LE.Verify.forsUpLane
  simp only [Impl.SlhDsa.PPC64LE.Shake.layout, Layout.adrsOff, Layout.msgOff]
  refine WP.seq ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine treeT_ok hF hk' ht₀ h22 fun t₁ o₁ e₁ => ?_
  rw [← eT] at e₁
  refine treeSig_ok hF e₁ (by rw [o₁.vg .r21, hK.r21]) fun t₂ o₂ e₂ => ?_
  refine wo_mov (by decide) fun t₃ o₃ e₃ => ?_
  rw [o₂.vg .r23, o₁.vg .r23, h23] at e₃
  refine wo_mulN hF.nv (r := .r8) (tmp := .r7) (by decide) e₃ fun t₄ o₄ e₄ => ?_
  refine wo_add fun t₅ o₅ e₅ => wo_addi (by decide) (by omega) fun t₆ o₆ e₆ =>
    wo_li (by decide) fun t₇ o₇ e₇ => wo_and fun t₈ o₈ e₈ => WP.block_nil ?_
  have o₁₈ : Only [.r6, .r7, .r8, .r9, .r10, .r12] t t₈ :=
    (o₁.vcat (o₂.vcat (o₃.vcat (o₄.vcat (o₅.vcat (o₆.vcat (o₇.vcat o₈))))))).mono (by decide)
  have hx₈ : t₈.gpr (idxReg k') = BitVec.ofNat 64 (lOf p I t₀ k' / 2 ^ z) := by
    rw [o₁₈.gpr _ hi6, hl.idx]
  have hb₉ : t₈.gpr .r9 = BitVec.ofNat 64 (lOf p I t₀ k' / 2 ^ z % 2) := by
    have o₁₇ : Only [.r6, .r7, .r8, .r9, .r10, .r12] t t₇ :=
      (o₁.vcat (o₂.vcat (o₃.vcat (o₄.vcat (o₅.vcat (o₆.vcat o₇)))))).mono (by decide)
    rw [e₈, e₇, o₁₇.gpr _ hi6, hl.idx, and1]
  have h12 : t₈.gpr .r12 = sig + BitVec.ofNat 64 (sigOff p T + p.n + z * p.n) := by
    rw [o₈.vg .r12, o₇.vg .r12, e₆, e₅, o₄.vg .r12, o₃.vg .r12, e₂, e₄, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    congr 2; rw [Nat.mul_comm z p.n]; omega
  have hm₈ : t₈.mem = t.mem := o₁₈.mem
  have hb19 : t₈.gpr .r19 = S := by rw [o₁₈.vg .r19, hK.r19]
  have hw₈ : (⟨S, 65536⟩ : Region) ∈ t₈.wr := by rw [o₁₈.wr]; exact hw
  have hrd₈ : t₈.rd = σ.rd := by rw [o₁₈.rd, hK.rd]
  have hso' : sigOff p T + p.n + z * p.n + 8 * (p.n / 8) ≤ p.forsSigLen := by rw [e8]; exact hso
  have hA : bytesAt t₈.mem (sig + BitVec.ofNat 64 (sigOff p T + p.n + z * p.n)) p.n = authOf p σ.mem sig t₀ k' z := by
    rw [hm₈, hK.sig hF c hso, authOf, ← eT]
  have hX : bytesAt t₈.mem (at' S (Layout.laneA k' + p.n + 32)) p.n = X := by rw [hm₈, hl.msg]
  have hsrc : InRegions (t₈.rd ++ t₈.wr) (t₈.gpr .r12 + BitVec.ofNat 64 0) (8 * (p.n / 8)) :=
    ⟨_, List.mem_append_left _ (by rw [hrd₈]; exact c.sigR), by
      rw [h12, BitVec.add_zero]; exact Offset.contains_base sig hso' (by omega)⟩
  have hsd : ∀ {o : Nat}, o + p.n ≤ 65536 → Region.Disjoint ⟨S + BitVec.ofNat 64 o, 8 * (p.n / 8)⟩
      ⟨t₈.gpr .r12 + BitVec.ofNat 64 0, 8 * (p.n / 8)⟩ := fun ho => by
    rw [h12, BitVec.add_zero]
    exact ((c.sss.sub_left (Offset.sub_base sig hso')).sub_right (Offset.sub_base S (by omega))).symm
  let MP : State → Prop := fun u => Keep [.r7] t₈ u ∧
    Frame [⟨at' S (Layout.laneA k' + p.n + 32), 2 * p.n⟩] t₈.mem u.mem ∧
    bytesAt u.mem (at' S (Layout.laneA k' + p.n + 32)) (2 * p.n) =
      if lOf p I t₀ k' / 2 ^ z % 2 = 0 then X ++ authOf p σ.mem sig t₀ k' z else authOf p σ.mem sig t₀ k' z ++ X
  have hb : isa.eval (.zero .d .r9) t₈ = some (decide (lOf p I t₀ k' / 2 ^ z % 2 = 0)) :=
    eval_zero_ofNat _ _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)) hb₉
  have sub2 : ∀ x, x + p.n ≤ 2 * p.n → ∀ r ∈ [(⟨at' S (Layout.laneA k' + p.n + 32 + x), p.n⟩ : Region)],
      ∃ R ∈ [(⟨at' S (Layout.laneA k' + p.n + 32), 2 * p.n⟩ : Region)], Region.Sub r R := fun x hx =>
    sub1 S (by omega) (by omega)
  refine WP.seq (WP.mono (Q := MP) (WP.ite _ hb (fun hb₁ => ?_) (fun hb₀ => ?_)) fun u hu => ?_)
  · rw [← List.append_nil (Impl.SlhDsa.PPC64LE.copyWords _ _ _ _ _)]
    refine copyW (t := .r19) (sr := .r12) (d₂ := Layout.laneA k' + (p.n + 32) + p.n) (d₁ := 0) (w := p.n / 8)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by omega) hsrc
      (by rw [hb19]; exact in_scr hw₈ (by omega)) (by rw [hb19]; exact hsd (by omega)) (by omega) (by omega)
      fun u k₁ f₁ c₁ => WP.block_nil ⟨k₁, ?_, ?_⟩
    · rw [hb19, e8, show Layout.laneA k' + (p.n + 32) + p.n = Layout.laneA k' + p.n + 32 + p.n by omega] at f₁
      exact f₁.sub (sub2 p.n (by omega))
    · rw [hb19, e8, show Layout.laneA k' + (p.n + 32) + p.n = Layout.laneA k' + p.n + 32 + p.n by omega] at f₁ c₁
      rw [h12, BitVec.add_zero] at c₁
      simp only [of_decide_eq_true hb₁, ↓reduceIte]
      rw [show 2 * p.n = p.n + p.n by omega, bytesAt_cat, c₁, hA,
        k1 f₁ (by omega) (by omega) (by omega), hX]
  · refine copyW (t := .r19) (sr := .r19) (d₂ := Layout.laneA k' + (p.n + 32) + p.n)
      (d₁ := Layout.laneA k' + (p.n + 32)) (w := p.n / 8)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by omega) (by omega)
      (by rw [hb19]; exact in_scr' hw₈ (by omega)) (by rw [hb19]; exact in_scr hw₈ (by omega))
      (by rw [hb19, e8]; exact disj_scr S (by omega) (by omega) (by omega)) (by omega) (by omega)
      fun u₁ k₁ f₁ c₁ => ?_
    rw [hb19, e8, show Layout.laneA k' + (p.n + 32) + p.n = Layout.laneA k' + p.n + 32 + p.n by omega] at f₁ c₁
    rw [show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega] at c₁
    have hb₁ : u₁.gpr .r19 = S := by rw [k₁.vg .r19, hb19]
    have h12₁ : u₁.gpr .r12 = t₈.gpr .r12 := k₁.vg .r12
    rw [← List.append_nil (Impl.SlhDsa.PPC64LE.copyWords _ _ _ _ _)]
    refine copyW (t := .r19) (sr := .r12) (d₂ := Layout.laneA k' + (p.n + 32)) (d₁ := 0) (w := p.n / 8)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by omega) (by rw [h12₁, k₁.rd, k₁.wr]; exact hsrc)
      (by rw [hb₁]; exact in_scr (by rw [k₁.wr]; exact hw₈) (by omega))
      (by rw [hb₁, h12₁]; exact hsd (by omega)) (by omega) (by omega)
      fun u k₂ f₂ c₂ => WP.block_nil ⟨(k₁.trans k₂), ?_, ?_⟩
    · rw [hb₁, e8, show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega] at f₂
      exact (f₁.sub (sub2 p.n (by omega))).trans (f₂.sub (sub2 0 (by omega)))
    · rw [hb₁, e8, show Layout.laneA k' + (p.n + 32) = Layout.laneA k' + p.n + 32 by omega] at f₂ c₂
      rw [h12₁, h12, BitVec.add_zero] at c₂
      have hdec : ¬ (lOf p I t₀ k' / 2 ^ z % 2 = 0) := fun h => by simp [h] at hb₀
      simp only [hdec, ↓reduceIte]
      rw [show 2 * p.n = p.n + p.n by omega, bytesAt_cat, c₂, sig_frame c f₁ (by omega) hso, hA,
        k1 f₂ (by omega) (by omega) (by omega), c₁, hX]
  · obtain ⟨ku, fu, bu⟩ := hu
    have hbu : u.gpr .r19 = S := by rw [ku.vg .r19, hb19]
    have hwu : (⟨S, 65536⟩ : Region) ∈ u.wr := by rw [ku.wr]; exact hw₈
    have hi7 : idxReg k' ∉ [Reg.r7] := fun h => hi6 (by simp only [List.mem_singleton] at h; rw [h]; simp)
    refine wo_lsr (by decide) fun u₁ o₁' e₁' => wo_addi (by decide) (by decide) fun u₂ o₂' e₂' => ?_
    have hid₂ : u₂.gpr (idxReg k') = BitVec.ofNat 64 (lOf p I t₀ k' / 2 ^ (z + 1)) := by
      rw [o₂'.gpr _ (idx_n10 k' hk'), e₁', ku.gpr _ hi7, hx₈,
        shr1 _ (by have := Nat.div_le_self (lOf p I t₀ k') (2 ^ z); omega), Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have h10₂ : u₂.gpr .r10 = BitVec.ofNat 64 (z + 1) := by
      rw [e₂', o₁'.gpr .r23 (idx_ne' k' hk' _ (by decide)), ku.vg .r23, o₁₈.vg .r23, h23, BitVec.ofNat_add_ofNat]
    have hb₂ : u₂.gpr .r19 = S := by
      rw [o₂'.vg .r19, o₁'.gpr .r19 (idx_ne' k' hk' _ (by decide)), hbu]
    have hw₂ : (⟨S, 65536⟩ : Region) ∈ u₂.wr := by rw [o₂'.wr, o₁'.wr]; exact hwu
    have hzl : (BitVec.ofNat 64 (z + 1)).toNat = z + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hF.a; omega)
    have hil : (BitVec.ofNat 64 (lOf p I t₀ k' / 2 ^ (z + 1))).toNat = lOf p I t₀ k' / 2 ^ (z + 1) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := Nat.div_le_self (lOf p I t₀ k') (2 ^ (z + 1)); omega)
    refine Blocks.setFieldR_ok (r := .r10) ⟨by decide, by decide⟩ (by decide) (by omega)
      (by rw [h10₂, hzl]; have := hF.a; omega) (by rw [hb₂]; exact in_scr hw₂ (by omega)) fun u₃ f₃ => ?_
    have hb₃ : u₃.gpr .r19 = S := by rw [f₃.gpr .r19 (by decide), hb₂]
    have hi9 : idxReg k' ≠ .r9 := fun h => idx_n9 k' hk' (by rw [h]; simp)
    rw [← List.append_nil (Impl.SlhDsa.PPC64LE.setFieldR _ _ _)]
    refine Blocks.setFieldR_ok (r := idxReg k') ⟨by decide, by decide⟩ hi9 (by omega)
      (by rw [f₃.gpr _ hi9, hid₂, hil]; have := Nat.div_le_self (lOf p I t₀ k') (2 ^ (z + 1)); omega)
      (by rw [hb₃]; exact in_scr (by rw [f₃.wr]; exact hw₂) (by omega)) fun u₄ f₄ => WP.block_nil ?_
    have e₃ := f₃.frame; have e₄ := f₄.frame; have b₃ := f₃.bytes; have b₄ := f₄.bytes
    rw [hb₂] at e₃ b₃
    rw [hb₃] at e₄ b₄
    rw [h10₂, hzl] at b₃
    rw [f₃.gpr _ hi9, hid₂, hil] at b₄
    have hm₂ : u₂.mem = u.mem := by rw [o₂'.mem, o₁'.mem]
    rw [hm₂] at e₃
    have hfl : bytesAt u.mem (at' S (Layout.laneA k' + p.n + 16)) 16 = bytesAt t.mem (at' S (Layout.laneA k' + p.n + 16)) 16 := by
      rw [k1 fu (by omega) (by omega) (by omega), hm₈]
    obtain ⟨s₁, s₂⟩ := split16 (length_toByte' 3 4) (length_toByte' _ 4) (hfl.trans hl.fld)
    have hidx₄ : u₄.gpr (idxReg k') = BitVec.ofNat 64 (lOf p I t₀ k' / 2 ^ (z + 1)) := by
      rw [f₄.gpr _ hi9, f₃.gpr _ hi9, hid₂]
    have st : ∀ x l, 16 ≤ x → x + l ≤ 16 + p.n + 16 + 16 → ∀ r ∈ [(⟨at' S (Layout.laneA k' + p.n + x), l⟩ : Region)],
        ∃ R ∈ [tailA p S k'], Region.Sub r R := fun x l h₁ h₂ =>
      sub1 S (by omega) (by simp only [Layout.strideA]; omega)
    have st' : ∀ r ∈ [(⟨at' S (Layout.laneA k' + p.n + 32), 2 * p.n⟩ : Region)], ∃ R ∈ [tailA p S k'],
        Region.Sub r R := sub1 S (by omega) (by simp only [Layout.strideA]; omega)
    refine ⟨?_, ?_, hidx₄, ?_, ?_⟩
    · exact ((((o₁₈.keep.vcat ku).vcat o₁'.keep).vcat o₂'.keep).vcat
        ((FieldPost.keep f₃).vcat (FieldPost.keep f₄))).mono (by
        rcases k4 hk' with rfl | rfl | rfl | rfl <;> decide)
    · rw [hm₈] at fu
      exact ((fu.sub st').trans (e₃.sub (st 24 4 (by omega) (by omega)))).trans (e₄.sub (st 28 4 (by omega) (by omega)))
    · refine fld4 (m₁ := u.mem) (m₂ := u.mem) (by omega) (Frame.refl _ _)
        (by rw [show Layout.laneA k' + p.n + 16 + 8 = Layout.laneA k' + p.n + 24 by omega]; exact e₃)
        (by rw [show Layout.laneA k' + p.n + 16 + 12 = Layout.laneA k' + p.n + 28 by omega]; exact e₄) s₁ s₂
        (by rw [show Layout.laneA k' + p.n + 16 + 8 = Layout.laneA k' + p.n + 24 by omega]; exact b₃)
        (by rw [show Layout.laneA k' + p.n + 16 + 12 = Layout.laneA k' + p.n + 28 by omega]; exact b₄)
    · rw [k1 e₄ (by omega) (by omega) (by omega), k1 e₃ (by omega) (by omega) (by omega), bu]

end VG.Proof.SlhDsa.PPC64LE.ForsPk
