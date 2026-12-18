module

-- separate module: `XK` past a block's changes and a lane's chain, which the steps' proofs do not change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyXmssBase
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `xmssPk`: a lane's chain, and what the code may write

As AArch64's (`Proof/SlhDsa/AArch64/VerifyXmssLanes.lean`). The least of two
digits without a branch (`min_eq`); a lane's chain `c = min(c₀ + k, len - 1)`
and its digit (`chainOf_ok`); the ranges of `scratch` the code may write
(`Safe`), and `XK` past a block that writes only those (`XK.step`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.XmssPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr bytesAt_frame getD_bytesAt)
open VG.Proof.SlhDsa.PPC64LE.ForsPk (wo_add wo_sub wo_and wo_xor wo_li wo_addi wo_subi wo_lsl wo_lsr wo_mov wo_mulN
  copyW wp_flatRange bytesAt_cat lt_bit neg_bit clamp_eq)

variable {p : Params}

/-- The least of two digits: `d ^ ((d ^ m) & mask)`, `mask` all ones iff `m < d`. -/
theorem min_eq {m d : Nat} (hm : m < 2 ^ 62) (hd : d < 2 ^ 62) :
    ((BitVec.ofNat 64 d ^^^ BitVec.ofNat 64 m) &&&
      (BitVec.ofNat 64 0 - (BitVec.ofNat 64 m - BitVec.ofNat 64 d) >>> 63)) ^^^ BitVec.ofNat 64 d =
      BitVec.ofNat 64 (min m d) := by
  rw [lt_bit (by omega) (by omega), neg_bit]
  by_cases h : m < d
  · simp only [h, ↓reduceIte, BitVec.and_allOnes]
    rw [Nat.min_eq_left (by omega), BitVec.xor_assoc, BitVec.xor_comm (BitVec.ofNat 64 m),
      ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · simp [h]
    rw [Nat.min_eq_right (by omega)]

/-! ## A lane's chain and digit -/

/-- The chain of lane `k` of group `g`. -/
def cOf (p : Params) (g k : Nat) : Nat := min (4 * g + k) (p.len - 1)

theorem cOf_lt (hz : Sz p) (g k : Nat) : cOf p g k < p.len := by
  have := hz.len; simp only [cOf]; omega

/-- `chainOf p k`: the chain of lane `k` of group `g` (`r22 = 4g`) to `r10`,
its digit to `r11`. -/
theorem chainOf_ok (hz : Sz p) {g k : Nat} (hg : 4 * g < p.len) (hk : k < 4) {t : State} {S : Addr}
    (h19 : t.gpr .r19 = S) (h22 : t.gpr .r22 = BitVec.ofNat 64 (4 * g)) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Only [.r10, .r8, .r7, .r6, .r11] t t' → t'.gpr .r10 = BitVec.ofNat 64 (cOf p g k) →
      t'.gpr .r11 = BitVec.ofNat 64 (digitAt t.mem S (cOf p g k)) → WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.chainOf p k ++ is)) t Q := by
  have hl := hz.len
  have hn32 := hz.n32
  simp only [Impl.SlhDsa.PPC64LE.Verify.chainOf, List.cons_append, List.nil_append]
  refine wo_addi (by decide) (by omega) fun t₁ o₁ e₁ => wo_li (by omega) fun t₂ o₂ e₂ =>
    wo_sub fun t₃ o₃ e₃ => wo_lsr (by decide) fun t₄ o₄ e₄ => wo_subi (by decide) (by omega) fun t₅ o₅ e₅ =>
    wo_li (by decide) fun t₆ o₆ e₆ => wo_sub fun t₇ o₇ e₇ => wo_and fun t₈ o₈ e₈ => wo_sub fun t₉ o₉ e₉ =>
    wo_add fun t₁₀ o₁₀ e₁₀ => ?_
  have hc₀ : 4 * g + k < 2 ^ 62 := by omega
  have v₁ : t₂.gpr .r10 = BitVec.ofNat 64 (4 * g + k) := by rw [o₂.vg .r10, e₁, h22, BitVec.ofNat_add]
  have v₄ : t₄.gpr .r10 = BitVec.ofNat 64 (4 * g + k) := by rw [o₄.vg .r10, o₃.vg .r10, v₁]
  have r8_4 : t₄.gpr .r8 = (BitVec.ofNat 64 (p.len - 1) - BitVec.ofNat 64 (4 * g + k)) >>> 63 := by
    rw [e₄, e₃, e₂, v₁]
  have r6_7 : t₇.gpr .r6 = BitVec.ofNat 64 0 - (BitVec.ofNat 64 (p.len - 1) - BitVec.ofNat 64 (4 * g + k)) >>> 63 := by
    rw [e₇, e₆, o₆.vg .r8, o₅.vg .r8, r8_4]
  have r7_7 : t₇.gpr .r7 = BitVec.ofNat 64 (4 * g + k) - BitVec.ofNat 64 (p.len - 1) := by
    rw [o₇.vg .r7, o₆.vg .r7, e₅, v₄]
  have r10_8 : t₈.gpr .r10 = BitVec.ofNat 64 (4 * g + k) := by
    rw [o₈.vg .r10, o₇.vg .r10, o₆.vg .r10, o₅.vg .r10, v₄]
  have v₉ : t₉.gpr .r10 = BitVec.ofNat 64 (cOf p g k) := by
    rw [e₉, e₈, r10_8, r6_7, r7_7, clamp_eq hc₀ (by omega)]
    rfl
  have g19 : t₉.gpr .r19 = S := by
    rw [o₉.vg .r19, o₈.vg .r19, o₇.vg .r19, o₆.vg .r19, o₅.vg .r19, o₄.vg .r19, o₃.vg .r19, o₂.vg .r19,
      o₁.vg .r19, h19]
  have hcl := cOf_lt hz g k
  have O₁₀ : Only [.r10, .r8, .r7, .r6, .r11] t t₁₀ :=
    (o₁.vcat (o₂.vcat (o₃.vcat (o₄.vcat (o₅.vcat (o₆.vcat (o₇.vcat (o₈.vcat (o₉.vcat o₁₀))))))))).mono (by decide)
  refine VG.Proof.X25519.PPC64LE.wp_lbz (a := at' S (Layout.oDigits + cOf p g k)) (by decide) (by decide)
    (by rw [e₁₀, g19, v₉, Blocks.ofNat_add', Nat.add_comm (cOf p g k)])
    (by rw [O₁₀.rd, O₁₀.wr]; exact in_scr' hw (by simp only [Layout.oDigits]; omega))
    fun t₁₁ u₁₁ => K t₁₁ ((O₁₀.vcat (Only.ofUpd u₁₁)).mono (by decide)) ?_ ?_
  · rw [u₁₁.other _ (by decide), o₁₀.vg .r10, v₉]
  · rw [u₁₁.gpr, O₁₀.mem]; rfl

/-! ## What `xmssPk` may write -/

/-- An offset range of `scratch` the code may write: `thash4`'s work, the
message at `oMsg`, or a lane's tail (from `n + 16`, past its `PK.seed` and
`a16`). -/
def Safe (p : Params) (o l : Nat) : Prop :=
  o + l ≤ workUsed ∨ (Layout.oMsg ≤ o ∧ o + l ≤ Layout.oMsg + 64) ∨
    ∃ k < 4, (Layout.laneA k + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneA k + Layout.strideA) ∨
      (Layout.laneB k + p.n + 16 ≤ o ∧ o + l ≤ Layout.laneB k + Layout.strideB)

theorem Safe.sub (hz : Sz p) {o l : Nat} (h : Safe p o l) (S : Addr) :
    ∃ R ∈ changes p S, Region.Sub ⟨at' S o, l⟩ R := by
  have hn32 := hz.n32
  rcases h with h | ⟨h₁, h₂⟩ | ⟨k, hk, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · exact ⟨⟨S, workUsed⟩, by simp [changes], Offset.sub_base S h⟩
  · exact ⟨⟨at' S Layout.oMsg, 64⟩, by simp [changes], Offset.sub S h₁ h₂⟩
  · refine ⟨⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩, ?_, Offset.sub S h₁ (by
      simp only [Layout.strideA] at h₂ ⊢; omega)⟩
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self⟩))
  · refine ⟨⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩, ?_, Offset.sub S h₁ (by
      simp only [Layout.strideB] at h₂ ⊢; omega)⟩
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_of_mem _ List.mem_cons_self⟩))

/-- The ranges a safe range is apart from: the saved slots, the digits and the
lanes' `PK.seed` and `a16`. -/
def Kept (p : Params) (o' l' : Nat) : Prop :=
  (1152 ≤ o' ∧ o' + l' ≤ 1224) ∨ (Layout.oDigits ≤ o' ∧ o' + l' ≤ Layout.oDigits + 128) ∨
    ∃ k < 4, (Layout.laneA k ≤ o' ∧ o' + l' ≤ Layout.laneA k + p.n + 16) ∨
      (Layout.laneB k ≤ o' ∧ o' + l' ≤ Layout.laneB k + p.n + 16)

theorem Safe.apart (hz : Sz p) {o l : Nat} (h : Safe p o l) {o' l' : Nat} (h' : Kept p o' l') :
    o + l ≤ o' ∨ o' + l' ≤ o := by
  have hn32 := hz.n32
  have hn16 := hz.n16
  simp only [Safe, Kept, workUsed, Layout.oMsg, Layout.oDigits, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB,
    Layout.strideA, Layout.strideB] at h h' ⊢
  rcases h with h | ⟨h₁, h₂⟩ | ⟨k, hk, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;>
  rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨k', hk', ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩⟩ <;>
  first
    | omega
    | (rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> omega)
    | (rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 by omega) with rfl | rfl | rfl | rfl <;> omega)
    | (rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
        rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 by omega) with rfl | rfl | rfl | rfl <;> omega)

theorem Safe.lt (hz : Sz p) {o l : Nat} (h : Safe p o l) : o + l ≤ 65536 := by
  have hn32 := hz.n32
  simp only [Safe, workUsed, Layout.oMsg, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA,
    Layout.strideB] at h
  omega

theorem Kept.lt (hz : Sz p) {o l : Nat} (h : Kept p o l) : o + l ≤ 65536 := by
  have hn32 := hz.n32
  simp only [Kept, Layout.oDigits, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA,
    Layout.strideB] at h
  omega

/-- A range apart from every safe one, as `Region.Disjoint`. -/
theorem safe_disj (hz : Sz p) {S : Addr} {W : List Region} (hW : ∀ r ∈ W, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l)
    {o' l' : Nat} (h' : Kept p o' l') : ∀ r ∈ W, Region.Disjoint ⟨at' S o', l'⟩ r := by
  have hb := Kept.lt hz h'
  intro r hr
  obtain ⟨o, l, rfl, hs⟩ := hW r hr
  have := (Safe.apart hz hs h').symm
  exact Offset.disjoint S this (by omega) (by have := Safe.lt hz hs; omega)

/-- A range of `scratch` apart from every safe one and from the stack. -/
theorem safe_disjS (hz : Sz p) {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {W : List Region}
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below sp t4Stack)
    {o' l' : Nat} (h' : Kept p o' l') : ∀ r ∈ W, Region.Disjoint ⟨at' S o', l'⟩ r := by
  intro r hr
  rcases hW r hr with hs | rfl
  · exact safe_disj hz (W := [r]) (fun r' hr' => by
      simp only [List.mem_singleton] at hr'; subst hr'; exact hs) h' r (List.mem_singleton_self _)
  · exact (hstk.sub_right (TreeBase.sub_scr S (Kept.lt hz h'))).symm

/-- The table is apart from every safe range and from the stack. -/
theorem safe_tab (hz : Sz p) {S sp : Addr} (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) {W : List Region}
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below sp t4Stack) :
    ∀ r ∈ W, Region.Disjoint (tabR S) r := by
  have hn32 := hz.n32
  intro r hr
  rcases hW r hr with ⟨o, l, rfl, hs⟩ | rfl
  · refine Offset.disjoint S ?_ (by simp only [tabOff, tabLen]; omega) (by have := Safe.lt hz hs; omega)
    rcases hs with h | ⟨h₁, h₂⟩ | ⟨k, hk, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ <;>
      simp only [workUsed, Layout.oMsg, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB, Layout.strideA,
        Layout.strideB, tabOff, tabLen] at * <;> omega
  · exact (hstk.sub_right (TreeBase.sub_scr S (by simp only [tabOff, tabLen]; omega))).symm

/-- The registers every block keeps. -/
abbrev xBR : List Reg := [.r19, .r20, .r21, .r2, .r14, .r15, .r16, .r17, .r18, .r27, .r28, .r29, .r30, .r31]

theorem xKR_xBR : ∀ r ∈ xKR, r ∈ xBR := by decide

/-- `XK` past a block that writes the registers `R`, safe ranges and the stack only. -/
theorem XK.stepS (hz : Sz p) {σ t t' : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hx : XK p σ S sig pk a D t) {R : List Reg} (hR : ∀ r ∈ xBR, r ∉ R)
    (hk : Keep R t t') {W : List Region} (hf : Frame W t.mem t'.mem)
    (hW : ∀ r ∈ W, (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below σ.sp t4Stack) : XK p σ S sig pk a D t' := by
  have hn32 := hz.n32
  have hl := hz.len
  have keepB : ∀ {o' l' : Nat}, Kept p o' l' → bytesAt t'.mem (at' S o') l' = bytesAt t.mem (at' S o') l' :=
    fun {o' l'} h' => bytesAt_frame hf (safe_disjS hz hx.stk hW (o' := o') (l' := l') h') (by
      have := Kept.lt hz h'; omega)
  refine ⟨by rw [hk.gpr _ (hR _ (by decide)), hx.r19], by rw [hk.gpr _ (hR _ (by decide)), hx.r20],
    by rw [hk.gpr _ (hR _ (by decide)), hx.r21], fun r hr => by rw [hk.gpr _ (hR r (xKR_xBR r hr)), hx.kept r hr],
    by rw [hk.sp, hx.sp], by rw [hk.rd, hx.rd], by rw [hk.wr, hx.wr],
    ⟨fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_, fun k hk' => ?_,
      (famOf p).tab_frame hx.env.tab hf (safe_tab hz hx.stk hW)⟩,
    savedX_frame hx.saved hf (safe_disjS hz hx.stk hW (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)), fun i hi => ?_,
    hx.frame.trans (hf.sub fun r hr => ?_), hx.sp_le, hx.stk⟩
  · rw [keepB (o' := Layout.laneA k) (l' := p.n) (.inr (.inr ⟨k, hk', .inl ⟨Nat.le_refl _, by omega⟩⟩)),
      hx.env.seedA k hk']
  · rw [keepB (o' := Layout.laneB k) (l' := p.n) (.inr (.inr ⟨k, hk', .inr ⟨Nat.le_refl _, by omega⟩⟩)),
      hx.env.seedB k hk']
  · rw [keepB (o' := Layout.laneA k + p.n) (l' := 16) (.inr (.inr ⟨k, hk', .inl ⟨by omega, by omega⟩⟩)),
      hx.env.adrsA k hk']
  · rw [keepB (o' := Layout.laneB k + p.n) (l' := 16) (.inr (.inr ⟨k, hk', .inr ⟨by omega, by omega⟩⟩)),
      hx.env.adrsB k hk']
  · have e := keepB (o' := Layout.oDigits + i) (l' := 1) (.inr (.inl ⟨by omega, by omega⟩))
    simp only [digitAt]
    have e' := congrArg (fun l => l.getD 0 0) e
    simp only [getD_bytesAt _ _ (show 0 < 1 by decide), BitVec.add_zero] at e'
    rw [e']; exact hx.dig i hi
  · rcases hW r hr with ⟨o, l, rfl, hs⟩ | rfl
    · obtain ⟨R, hR', hs'⟩ := Safe.sub hz hs S
      exact ⟨R, List.mem_append_left _ hR', hs'⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), fun _ h => h⟩

/-- `XK` past a block that writes the registers `R` and safe ranges `W` only. -/
theorem XK.step (hz : Sz p) {σ t t' : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hx : XK p σ S sig pk a D t) {R : List Reg} (hR : ∀ r ∈ xBR, r ∉ R)
    (hk : Keep R t t') {W : List Region} (hf : Frame W t.mem t'.mem)
    (hW : ∀ r ∈ W, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) : XK p σ S sig pk a D t' :=
  hx.stepS hz hR hk hf fun r hr => .inl (hW r hr)

/-- `XK` past a block that writes registers only. -/
theorem XK.regs (hz : Sz p) {σ t t' : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hx : XK p σ S sig pk a D t) {R : List Reg} (hR : ∀ r ∈ xBR, r ∉ R) (hk : Keep R t t') (hm : t'.mem = t.mem) :
    XK p σ S sig pk a D t' :=
  hx.step hz hR hk (W := []) (by rw [hm]; exact Frame.refl _ _) fun r hr => absurd hr List.not_mem_nil

end VG.Proof.SlhDsa.PPC64LE.XmssPk
