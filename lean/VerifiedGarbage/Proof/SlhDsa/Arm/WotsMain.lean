module

public import VerifiedGarbage.Proof.SlhDsa.Arm.WotsChain
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

-- separate module: `WotsCT` runs the taint analysis, which needs a `meta import` of each of its imports;
-- keeping the correctness proofs here keeps them out of that.

/-!
# SLH-DSA on ARMv7: `wotsLeaves4` meets its contract

As on AArch64 (`Proof/SlhDsa/AArch64/WotsMain.lean`): the ends of chain `i`
of the four lanes to their messages in `B` (`toB_ok`), what holds before
each chain (`ChainInv`), a whole chain (`chainBody_ok`), the loop of the
`len` chains, the public keys (`leaves_ok`: `T_len` of the chain ends in the
lanes of `B`, to the nodes), the restore of the caller's registers, and the
whole function (`wots4_correct`): from a state satisfying `wots4Contract`'s
precondition, it returns in a state satisfying its postcondition, keeping
what the calling convention keeps.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Wots4

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm
open VG.Proof.SlhDsa (fld)

variable {p : Params} {σ : State} {S sig : BitVec 32} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-! ## The ends of the chains to `B` -/

/-- Chain `i` of lane `k`'s message in `B`. -/
abbrev bm (p : Params) (m : Mem) (S : BitVec 32) (k i : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneB k + p.n + 32 + i * p.n)) p.n

theorem bm_fit (hz : Sz p) {k i : Nat} (_hk : k < 4) (hi : i < p.len) :
    Layout.laneB k + p.n + 32 + i * p.n + p.n ≤ Layout.laneB k + Layout.strideB := by
  have hl := lenN hi
  rw [hz.len] at hl
  rw [strideB_eq]
  rcases hz.nv with e | e | e <;> rw [e] at hl ⊢ <;> omega_using [hl]

/-- Where chain `i` of lane `k` goes in `B`. -/
abbrev bR (p : Params) (S : BitVec 32) (k i : Nat) : Region := ⟨at' S (Layout.laneB k + p.n + 32 + i * p.n), p.n⟩

theorem bR_wch (hz : Sz p) {k i : Nat} (hk : k < 4) (hi : i < p.len) (S sig : BitVec 32) (kp : Nat) :
    ∃ R ∈ wch p S sig kp, Region.Sub (bR p S k i) R := by
  have hf := bm_fit hz hk hi
  rw [laneB_eq, strideB_eq] at hf
  exact ⟨_, tailB_mem k hk S sig kp, Offset.sub _ (by rw [laneB_eq]; omega_using [])
    (by rw [laneB_eq, strideB_eq]; omega_using [hf])⟩

theorem bR_save (hz : Sz p) {k i : Nat} (hk : k < 4) (hi : i < p.len) (S : BitVec 32) :
    Region.Disjoint (saveR S) (bR p S k i) := by
  have hf := bm_fit hz hk hi
  rw [laneB_eq, strideB_eq] at hf
  exact Entry.dscr (Or.inl (by rw [laneB_eq]; omega_using [])) (by decide)
    (by rw [laneB_eq]; omega_using [hf, hk])

/-- Two places of chain ends in `B`. -/
theorem bR_disj (hz : Sz p) {k i k' i' : Nat} (hk : k < 4) (hi : i < p.len) (hk' : k' < 4) (hi' : i' < p.len)
    (h : k ≠ k' ∨ i ≠ i') (S : BitVec 32) : Region.Disjoint (bR p S k i) (bR p S k' i') := by
  have hf := bm_fit hz hk hi
  rw [laneB_eq, strideB_eq] at hf
  have hf' := bm_fit hz hk' hi'
  rw [laneB_eq, strideB_eq] at hf'
  have hc : Layout.laneB k + p.n + 32 + i * p.n + p.n ≤ Layout.laneB k' + p.n + 32 + i' * p.n ∨
      Layout.laneB k' + p.n + 32 + i' * p.n + p.n ≤ Layout.laneB k + p.n + 32 + i * p.n := by
    rw [laneB_eq, laneB_eq]
    rcases h with h | h
    · rcases Nat.lt_or_gt_of_ne h with h | h <;> omega_using [h, hf, hf']
    · rcases Nat.lt_or_gt_of_ne h with h | h
      · by_cases e : k = k'
        · subst e; left
          have := Nat.mul_le_mul_right p.n (show i + 1 ≤ i' by omega_using [h]); rw [Nat.add_mul, Nat.one_mul] at this
          omega_using [this]
        · rcases Nat.lt_or_gt_of_ne e with e | e <;> omega_using [e, hf, hf']
      · by_cases e : k = k'
        · subst e; right
          have := Nat.mul_le_mul_right p.n (show i' + 1 ≤ i by omega_using [h]); rw [Nat.add_mul, Nat.one_mul] at this
          omega_using [this]
        · rcases Nat.lt_or_gt_of_ne e with e | e <;> omega_using [e, hf, hf']
  exact Entry.dscr hc (by rw [laneB_eq]; omega_using [hf, hk]) (by rw [laneB_eq]; omega_using [hf', hk'])

/-- A place of a chain end in `B` and a range of a lane of `A`. -/
theorem bR_la (hz : Sz p) {k i k' o l : Nat} (hk : k < 4) (hi : i < p.len) (hk' : k' < 4) (ho : o + l ≤ p.n + 32)
    (S : BitVec 32) : Region.Disjoint (bR p S k i) ⟨at' S (Layout.laneA k' + p.n + o), l⟩ := by
  have hn := hz.n32
  have hf := bm_fit hz hk hi
  rw [laneB_eq, strideB_eq] at hf
  exact Entry.dscr (Or.inr (by rw [laneA_eq, laneB_eq]; omega_using [hk', ho, hn]))
    (by rw [laneB_eq]; omega_using [hf, hk]) (by rw [laneA_eq]; omega_using [hk', ho, hn])

/-- A chain end in `B` and a fields' range of a lane of `B`. -/
theorem bR_fB (hz : Sz p) {k i k' o : Nat} (hk : k < 4) (hi : i < p.len) (hk' : k' < 4) (ho₁ : 16 ≤ o)
    (ho : o + 4 ≤ 32) (S : BitVec 32) : Region.Disjoint (bR p S k i) ⟨at' S (Layout.laneB k' + p.n + o), 4⟩ := by
  have hn := hz.n32
  have hf := bm_fit hz hk hi
  rw [laneB_eq, strideB_eq] at hf
  have hc : Layout.laneB k' + p.n + o + 4 ≤ Layout.laneB k + p.n + 32 + i * p.n ∨
      Layout.laneB k + p.n + 32 + i * p.n + p.n ≤ Layout.laneB k' + p.n + o := by
    rw [laneB_eq, laneB_eq]
    by_cases e : k = k'
    · subst e; left; omega_using [ho]
    · rcases Nat.lt_or_gt_of_ne e with e | e <;> omega_using [e, hf, ho, ho₁]
  exact Entry.dscr hc.symm (by rw [laneB_eq]; omega_using [hf, hk])
    (by rw [laneB_eq]; omega_using [hk', ho, hn])

/-- A chain end in `B` and a chain of the signature. -/
theorem bR_sig (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k i i' : Nat} (hk : k < 4) (hi : i < p.len)
    (hi' : i' < p.len) : Region.Disjoint (bR p S k i) ⟨at' sig (i' * p.n), p.n⟩ := by
  have hf := bm_fit hz hk hi
  rw [laneB_eq, strideB_eq] at hf
  exact (hE.dsig (lenN hi') (by rw [oSigTmp_eq, laneB_eq]; omega_using [hf, hk])).symm

/-- `(i·n + S) + c`, as an offset of `S`. -/
theorem ptr_eq (S : BitVec 32) (a c : Nat) :
    BitVec.ofNat 32 a + S + BitVec.ofNat 32 c = S + BitVec.ofNat 32 (c + a) := by
  rw [BitVec.add_comm (BitVec.ofNat 32 a) S, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

/-- Before step `K` of `toB`'s loop: the lanes below `K` copied. -/
structure TB (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t t₃ : State) (i K : Nat) (u : State) : Prop where
  base : Base hE u
  gpr : ∀ g, g ≠ .r1 → g ≠ .r2 → g ≠ .r3 → g ≠ .r12 → u.gpr g = t₃.gpr g
  ends : ∀ k < K, bytesAt u.mem (at' S (Layout.laneB k + p.n + 32 + i * p.n)) p.n = la p t.mem S k 32 p.n
  frame : Frame ((List.range K).map fun k => bR p S k i) t₃.mem u.mem
  r1 : u.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneB K + (L p).msgOff + i * p.n)
  r2 : u.gpr .r2 = S + BitVec.ofNat 32 (Layout.laneA K + (L p).msgOff)
  r3 : u.gpr .r3 = BitVec.ofNat 32 (4 - K)

/-- `toB`: the end of chain `i` of each lane to its message in `B`, a lane a step. -/
theorem toB_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i : Nat} (hi : i < p.len) {t : State}
    (hb : Base hE t) (hr6 : t.gpr .r6 = BitVec.ofNat 32 i) {is : List Instr} {Q : State → Prop}
    (kk : ∀ t', Base hE t' → (∀ g ∉ TMP, t'.gpr g = t.gpr g) →
      (∀ k < 4, bytesAt t'.mem (at' S (Layout.laneB k + p.n + 32 + i * p.n)) p.n = la p t.mem S k 32 p.n) →
      Frame ((List.range 4).map fun k => bR p S k i) t.mem t'.mem → WP isa (.block is) t' Q) :
    WP isa (.seq (Wots.toB (L p)) (.block is)) t Q := by
  have hn := hz.n32
  have h4 := hz.n4
  have hf := hE.scr_fit
  have hl35 := hz.len
  unfold Wots.toB
  refine WP.seq (WP.seq ?_)
  simp only [mov, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_movr fun t₁ u₁ => mulN_ok hz.nv (r := .r0) fun t₂ u₂ => wp_dp (eval_reg _ _) fun t₃ u₃ => ?_
  have hm₃ : t₃.mem = t.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have hg₃ : ∀ g ∉ TMP, t₃.gpr g = t.gpr g := fun g hg => by
    rw [u₃.other _ (nt hg .r0), u₂.other _ (nt hg .r0), u₁.other _ (nt hg .r0)]
  have hb₃ : Base hE t₃ := hb.regs hm₃ (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr])
    (by rw [u₃.sp, u₂.sp, u₁.sp]) fun g h' => hg₃ g (br_tmp h')
  have hdx : t₃.gpr .r0 = BitVec.ofNat 32 (i * p.n) + S := by
    rw [u₃.gpr, u₂.other .r4 (by decide), u₁.other .r4 (by decide), u₂.gpr, u₁.gpr, hr6,
      toNat_small (by omega_using [hi, hl35, hn]), hb.r4]
    simp only [dpAp]
  refine lea_ok (d := .r1) (b := .r0) (.inl (by decide)) fun t₄ u₄ =>
    lea_ok (d := .r2) (b := .r4) (.inl (by decide)) fun t₅ u₅ => wp_mov (eval_imm (by decide)) fun t₆ u₆ =>
    WP.block_nil ?_
  have hm₆ : t₆.mem = t₃.mem := by rw [u₆.mem, u₅.mem, u₄.mem]
  refine WP.loop (M := isa) (fun m u => ∃ K, K < 4 ∧ m = 4 - K ∧ TB hE t t₃ i K u) ?_ 4 t₆
    ⟨0, by decide, rfl, ⟨hb₃.regs hm₆ (by rw [u₆.rd, u₅.rd, u₄.rd]) (by rw [u₆.wr, u₅.wr, u₄.wr])
        (by rw [u₆.sp, u₅.sp, u₄.sp]) (fun g hg => by
          rw [u₆.other _ (ne_of_mem hg (by decide)), u₅.other _ (ne_of_mem hg (by decide)),
            u₄.other _ (ne_of_mem hg (by decide))]),
      fun g h1 h2 h3 _ => by rw [u₆.other _ h3, u₅.other _ h2, u₄.other _ h1], fun _ h => absurd h (by omega_using []),
      by rw [hm₆]; simpa using Frame.refl [] t₃.mem,
      by rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, hdx, ptr_eq],
      by rw [u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), hb₃.r4], by rw [u₆.gpr]; rfl⟩⟩
  rintro m u ⟨K, hK, rfl, hu⟩
  have hfit := bm_fit hz hK hi
  rw [laneB_eq, strideB_eq] at hfit
  have hc : S.toNat + (Layout.laneB K + (L p).msgOff + i * p.n) < 2 ^ 32 := by
    simp only [Layout.msgOff]; rw [laneB_eq]; omega_using [hfit, hK, hf, hn]
  have hcA : S.toNat + (Layout.laneA K + (L p).msgOff) < 2 ^ 32 := by
    simp only [Layout.msgOff]; rw [laneA_eq]; omega_using [hK, hf, hn]
  have hbr : at' (u.gpr .r1) 0 = at' S (Layout.laneB K + p.n + 32 + i * p.n) := by
    rw [hu.r1, at'_reg 0 hc, Nat.add_zero]; simp only [Layout.msgOff, Nat.add_assoc]
  have hba : at' (u.gpr .r2) 0 = at' S (Layout.laneA K + p.n + 32) := by
    rw [hu.r2, at'_reg 0 hcA, Nat.add_zero]; simp only [Layout.msgOff, Nat.add_assoc]
  refine WP.block_append (WP.mono (copyWords_ok (t := .r1) (sr := .r2) (d₂ := 0) (d₁ := 0)
    (w := p.n / 4) (by decide) (by decide) (by omega_using [h4, hn]) (by omega_using [h4, hn])
    (by rw [hu.r2, toNat_reg hcA]; simp only [Layout.msgOff]; rw [laneA_eq]; omega_using [h4, hn, hK, hf])
    (by rw [hu.r1, toNat_reg hc]; simp only [Layout.msgOff]; rw [laneB_eq]; omega_using [h4, hfit, hK, hf])
    (by rw [hba, h4]; exact hE.inScr' hu.base.wr (by rw [laneA_eq]; omega_using [hK, hn]))
    (by rw [hbr, h4]; exact hE.inScr hu.base.wr (by rw [laneB_eq]; omega_using [hfit, hK]))
    (by rw [hbr, hba, h4]; exact bR_la hz hK hi hK (o := 32) (l := p.n) (by omega_using []) S)) fun u' c => ?_)
  rw [hbr, hba, h4] at c
  have hf' : Frame [bR p S K i] u.mem u'.mem := c.frame
  have hb' : Base hE u' := hu.base.ofFrame c.keep.rd c.keep.wr c.keep.sp (fun g hg => c.gpr g (ne_of_mem hg (by decide))
      (ne_of_mem hg (by decide))) c.frame
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact bR_wch hz hK hi S sig kp)
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact bR_save hz hK hi S)
  have hends : ∀ k < K + 1, bytesAt u'.mem (at' S (Layout.laneB k + p.n + 32 + i * p.n)) p.n =
      la p t.mem S k 32 p.n := fun k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · rw [bytesAt_frame hf' (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact bR_disj hz (by omega_using [hk', hK]) hi hK hi (Or.inl (by omega_using [hk'])) S) (by omega_using [hn]),
        hu.ends k hk']
    · have e₁ : bytesAt u'.mem (at' S (Layout.laneB k + p.n + 32 + i * p.n)) p.n =
          bytesAt u.mem (at' S (Layout.laneA k + p.n + 32)) p.n :=
        bytesAt_ext fun q hq => c.bytes q (by omega_using [hq, h4])
      rw [e₁]
      have e₂ := bytesAt_frame (a := at' S (Layout.laneA k + p.n + 32)) (n := p.n) hu.frame (fun r hr => by
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
        exact (bR_la hz (by have := List.mem_range.mp hk'; omega_using [this, hK]) hi hK (o := 32) (l := p.n)
          (by omega_using []) S).symm)
        (by omega_using [hn])
      rw [e₂, hm₃]
  have hfr : Frame ((List.range (K + 1)).map fun k => bR p S k i) t₃.mem u'.mem := by
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact frame_cat hu.frame hf'
  have g' : ∀ g, g ≠ .r12 → u'.gpr g = u.gpr g := fun g h => c.gpr g h h
  refine wp_addi (by decide) fun w₁ v₁ => wp_addi (by decide) fun w₂ v₂ => wp_subs (eval_imm (by decide))
    fun w₃ v₃ => WP.block_nil ?_
  have m₃ : w₃.mem = u'.mem := by rw [v₃.fl.mem, v₂.mem, v₁.mem]
  have T' : TB hE t t₃ i (K + 1) w₃ := by
    refine ⟨hb'.regs m₃ (by rw [v₃.fl.rd, v₂.rd, v₁.rd]) (by rw [v₃.fl.wr, v₂.wr, v₁.wr])
        (by rw [v₃.fl.sp, v₂.sp, v₁.sp]) (fun g hg => by
          rw [v₃.other _ (ne_of_mem hg (by decide)), v₂.other _ (ne_of_mem hg (by decide)),
            v₁.other _ (ne_of_mem hg (by decide))]),
      fun g h1 h2 h3 h12 => by rw [v₃.other _ h3, v₂.other _ h2, v₁.other _ h1, g' g h12, hu.gpr g h1 h2 h3 h12],
      fun k hk => by rw [m₃]; exact hends k hk, by rw [m₃]; exact hfr, ?_, ?_, ?_⟩
    · rw [v₃.other _ (by decide), v₂.other _ (by decide), v₁.gpr, g' _ (by decide), hu.r1, BitVec.add_assoc,
        ← BitVec.ofNat_add, show Layout.laneB K + (L p).msgOff + i * p.n + Layout.strideB =
          Layout.laneB (K + 1) + (L p).msgOff + i * p.n by rw [laneB_eq, laneB_eq, strideB_eq]; omega_using []]
    · rw [v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), g' _ (by decide), hu.r2, BitVec.add_assoc,
        ← BitVec.ofNat_add, show Layout.laneA K + (L p).msgOff + Layout.strideA =
          Layout.laneA (K + 1) + (L p).msgOff by
          simp only [laneA_eq, show Layout.strideA = 128 from rfl]; omega_using []]
    · rw [v₃.gpr, v₂.other _ (by decide), v₁.other _ (by decide), g' _ (by decide), hu.r3]
      exact VG.Arm.ZeroLoop.count_pred hK
  have hz₃ : w₃.z = decide (K + 1 = 4) := by
    rw [v₃.fl.z, v₂.other _ (by decide), v₁.other _ (by decide), g' _ (by decide), hu.r3,
      VG.Arm.ZeroLoop.count_pred hK]
    exact VG.Arm.ZeroLoop.count_z (by decide) hK
  by_cases e : K + 1 = 4
  · refine .inl ⟨by show some (!w₃.z) = some false; rw [hz₃, decide_eq_true e]; rfl, ?_⟩
    rw [e] at T'
    exact kk w₃ T'.base (fun g hg => by
        rw [T'.gpr g (nt hg .r1) (nt hg .r2) (nt hg .r3) (nt hg .r12), hg₃ g hg]) T'.ends
      (by rw [← hm₃]; exact T'.frame)
  · exact .inr ⟨by show some (!w₃.z) = some true; rw [hz₃, decide_eq_false e]; rfl, 4 - (K + 1),
      by omega_using [hK], K + 1, by omega_using [hK, e], rfl, T'⟩

/-! ## A chain of the four lanes -/

/-- Before chain `i`: the ends of the chains before it in `B`, the
signature's chains before it captured. -/
structure ChainInv (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (i : Nat) (t : State) : Prop where
  base : Base hE t
  r6 : t.gpr .r6 = BitVec.ofNat 32 i
  lanes : ∀ k < 4, LaneSet p t.mem S kp k
  ends : ∀ k < 4, ∀ i' < i, bm p t.mem S k i' = cv p skSeed pkSeed a16 kp k i' 15
  sigs : ∀ i' < p.len, sigC p t.mem sig i' = if InR kp idx ∧ i' < i then
    wotsChainAt p skSeed pkSeed a16 idx i' (digitAt σ.mem S i') else sigC p σ.mem sig i'

theorem bR_AZ (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k i' i : Nat} (hk : k < 4)
    (hi' : i' < p.len) (hi : i < p.len) : ∀ r ∈ AZ p S sig i, Region.Disjoint (bR p S k i') r := by
  have hf := bm_fit hz hk hi'
  rw [laneB_eq, strideB_eq] at hf
  exact B_AZ hE hz (a := Layout.laneB k + p.n + 32 + i' * p.n) (l := p.n) (by rw [laneB_eq]; omega_using [])
    (by rw [laneB_eq]; omega_using [hf, hk]) hi

theorem fB_AZ (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k o i : Nat} (hk : k < 4) (ho : o ≤ 28)
    (hi : i < p.len) : ∀ r ∈ AZ p S sig i, Region.Disjoint ⟨at' S (Layout.laneB k + p.n + o), 4⟩ r := by
  have hn := hz.n32
  exact B_AZ hE hz (a := Layout.laneB k + p.n + o) (l := 4) (by rw [laneB_eq]; omega_using [])
    (by rw [laneB_eq]; omega_using [hn, hk, ho]) hi

/-- A range of `scratch` before the signature's copy and a chain of the signature. -/
theorem scr_sig (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {i a l : Nat} (hi : i < p.len)
    (ha : a + l ≤ Layout.oSigTmp) : Region.Disjoint ⟨at' S a, l⟩ ⟨at' sig (i * p.n), p.n⟩ :=
  (hE.dsig (lenN hi) ha).symm

theorem LaneSet.frame {m m' : Mem} {k : Nat} {rs : List Region} (hl : LaneSet p m S kp k) (hf : Frame rs m m')
    (hA : ∀ r ∈ rs, Region.Disjoint ⟨at' S (Layout.laneA k + p.n + 20), 4⟩ r)
    (hB : ∀ o, 16 ≤ o → o ≤ 28 → ∀ r ∈ rs, Region.Disjoint ⟨at' S (Layout.laneB k + p.n + o), 4⟩ r) :
    LaneSet p m' S kp k :=
  ⟨(bytesAt_frame hf hA (by decide)).trans hl.a20,
    (bytesAt_frame hf (hB 16 (by decide) (by decide)) (by decide)).trans hl.b16,
    (bytesAt_frame hf (hB 20 (by decide) (by decide)) (by decide)).trans hl.b20,
    (bytesAt_frame hf (hB 24 (by decide) (by decide)) (by decide)).trans hl.b24,
    (bytesAt_frame hf (hB 28 (by decide) (by decide)) (by decide)).trans hl.b28⟩

/-- Chain `i` of the four lanes. -/
theorem chainBody_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (T : Thash4Impl p.family p.n)
    (name : String) {i : Nat} (hi : i < p.len) {t₀ : State} (h : ChainInv hE i t₀) :
    WP isa (Wots.chainBody (L p) name T.code) t₀ (fun t' => ChainInv hE (i + 1) t' ∧
      t'.z = decide (i + 1 = p.len)) := by
  have hn := hz.n32
  have hlen : p.len < 256 := by have := hz.len; omega_using [this, hn]
  refine chainHead_ok hE hz T name hi h.base h.r6 (fun k hk => (h.lanes k hk).a20) fun t ht => ?_
  refine WP.seq (WP.mono (steps_ok hE hz T name hi ht) fun u₁ hu₁ => ?_)
  obtain ⟨u, hu, hb₁, hg₁, hs₁, hf₁⟩ := hu₁
  have hr₁ : u₁.gpr .r6 = BitVec.ofNat 32 i := by rw [hg₁ _ (by decide) (by decide), hu.r6]
  refine toB_ok hE hz hi hb₁ hr₁ fun u₂ hb₂ hg₂ he₂ hf₂ => ?_
  refine wp_addi (by decide) fun u₃ v₃ => wp_cmpi (enc_small hlen) fun u₄ g₄ f₄ => WP.block_nil ?_
  have hm : u₄.mem = u₂.mem := by rw [f₄.mem, v₃.mem]
  have hr₃ : u₃.gpr .r6 = BitVec.ofNat 32 (i + 1) := by
    rw [v₃.gpr, hg₂ _ (by decide), hr₁, ofNat_succ]
  have hfB : ∀ {R : Region}, (∀ k < 4, Region.Disjoint R (bR p S k i)) → ∀ r ∈ (List.range 4).map fun k => bR p S k i,
      Region.Disjoint R r := fun hR r hr => by
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
    exact hR k' (List.mem_range.mp hk')
  have hfS : ∀ {R : Region}, Region.Disjoint R ⟨at' sig (i * p.n), p.n⟩ →
      ∀ r ∈ [(⟨at' sig (i * p.n), p.n⟩ : Region)], Region.Disjoint R r := fun hR r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hR
  refine ⟨⟨hb₂.regs hm (by rw [f₄.rd, v₃.rd]) (by rw [f₄.wr, v₃.wr]) (by rw [f₄.sp, v₃.sp]) fun g hg => by
      rw [g₄, v₃.other g (ne_of_mem hg (by decide))],
    by rw [g₄, hr₃], fun k hk => ?_, fun k hk i' hi' => ?_, fun i' hi' => ?_⟩, ?_⟩
  · obtain ⟨_, la₀⟩ := hu.lanes k hk
    have l₀ : LaneSet p u.mem S kp k :=
      ⟨la₀.f20, (bytesAt_frame hu.fr (fB_AZ hE hz hk (o := 16) (by decide) hi) (by decide)).trans (h.lanes k hk).b16,
        (bytesAt_frame hu.fr (fB_AZ hE hz hk (o := 20) (by decide) hi) (by decide)).trans (h.lanes k hk).b20,
        (bytesAt_frame hu.fr (fB_AZ hE hz hk (o := 24) (by decide) hi) (by decide)).trans (h.lanes k hk).b24,
        (bytesAt_frame hu.fr (fB_AZ hE hz hk (o := 28) (by decide) hi) (by decide)).trans (h.lanes k hk).b28⟩
    have l₁ := l₀.frame hf₁ (hfS (scr_sig hE hi (a := Layout.laneA k + p.n + 20) (l := 4)
        (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn])))
      fun o _ ho => hfS (scr_sig hE hi (a := Layout.laneB k + p.n + o) (l := 4)
        (by rw [laneB_eq, oSigTmp_eq]; omega_using [hk, hn, ho]))
    rw [hm]
    exact l₁.frame hf₂ (hfB fun k' hk' => (bR_la hz hk' hi hk (o := 20) (l := 4) (by omega_using [hn]) S).symm)
      fun o ho₁ ho => hfB fun k' hk' => (bR_fB hz hk' hi hk ho₁ (by omega_using [ho]) S).symm
  · have hi'l : i' < p.len := by omega_using [hi', hi]
    rw [hm]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
    · show bytesAt _ _ _ = _
      rw [bytesAt_frame hf₂ (hfB fun k' hk' => bR_disj hz hk hi'l hk' hi (Or.inr (by omega_using [hlt])) S)
          (by omega_using [hn]),
        bytesAt_frame hf₁ (hfS (bR_sig hE hz hk hi'l hi)) (by omega_using [hn]),
        bytesAt_frame hu.fr (bR_AZ hE hz hk hi'l hi) (by omega_using [hn])]
      exact h.ends k hk i' hlt
    · show bytesAt _ _ _ = _
      rw [he₂ k hk]
      obtain ⟨_, la₀⟩ := hu.lanes k hk
      show bytesAt _ _ _ = _
      rw [bytesAt_frame hf₁ (hfS (scr_sig hE hi (a := Layout.laneA k + p.n + 32) (l := p.n)
        (by rw [laneA_eq, oSigTmp_eq]; omega_using [hk, hn]))) (by omega_using [hn])]
      exact la₀.msg
  · rw [hm]
    show bytesAt _ _ _ = _
    rw [bytesAt_frame hf₂ (hfB fun k' hk' => (bR_sig hE hz hk' hi hi').symm) (by omega_using [hn])]
    by_cases e : i' = i
    · subst e
      show sigC p u₁.mem sig i' = _
      rw [hs₁, hu.sigc]
      refine (sig_step (InR kp idx) (fun x => wotsChainAt p skSeed pkSeed a16 idx i' x) _).trans ?_
      have hd := hE.dig i' hi'
      by_cases hP : InR kp idx
      · rw [ite_eq_left (⟨hP, by omega_using [hd]⟩ : InR kp idx ∧ digitAt σ.mem S i' < 15 + 1),
          ite_eq_left (⟨hP, Nat.lt_succ_self i'⟩ : InR kp idx ∧ i' < i' + 1)]
      · rw [ite_eq_right (fun h' => hP h'.1), ite_eq_right (fun h' => hP h'.1), h.sigs i' hi',
          ite_eq_right (fun h' => hP h'.1)]
    · rw [bytesAt_frame hf₁ (hfS (sig_AZ hE hz hi hi' e _ (by simp [AZ]))) (by omega_using [hn]),
        bytesAt_frame hu.fr (sig_AZ hE hz hi hi' e) (by omega_using [hn])]
      show sigC p t₀.mem sig i' = _
      rw [h.sigs i' hi']
      by_cases hc : InR kp idx ∧ i' < i
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega_using [hc.2]⟩]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1, by omega_using [h'.2, e]⟩)]
  · rw [f₄.z, hr₃]; exact z_eq (a := i + 1) (b := p.len) (by omega_using [hi, hlen]) (by omega_using [hlen])

/-- The `len` chains. -/
theorem chains_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (T : Thash4Impl p.family p.n)
    (name : String) {t : State} (h : ChainInv hE 0 t) :
    WP isa (.loop (Wots.chainBody (L p) name T.code) .ne) t (ChainInv hE p.len) := by
  have hl : 1 ≤ p.len := by have := hz.len; omega_using [this]
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ p.len ∧ ChainInv hE (p.len - n) u)
    (fun n u hu => ?_) p.len t ⟨hl, Nat.le_refl _, by rw [Nat.sub_self]; exact h⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  refine WP.mono (chainBody_ok hE hz T name (by omega_using [h₁, h₂]) hu) fun u' ⟨hu', hz'⟩ => ?_
  have ev : isa.eval .ne u' = some (!u'.z) := rfl
  by_cases e : p.len - n + 1 = p.len
  · rw [e] at hu'
    exact Or.inl ⟨by rw [ev, hz', decide_eq_true e]; rfl, hu'⟩
  · refine Or.inr ⟨by rw [ev, hz', decide_eq_false e]; rfl, n - 1, by omega_using [h₁],
      ⟨by omega_using [e, h₁, h₂], by omega_using [h₂], ?_⟩⟩
    rw [show p.len - (n - 1) = p.len - n + 1 by omega_using [h₁, h₂, e]]; exact hu'

/-! ## The public keys -/

theorem bytesAt_flat (m : Mem) (S : BitVec 32) (b n : Nat) :
    ∀ L, bytesAt m (at' S b) (L * n) = (List.range L).flatMap fun i => bytesAt m (at' S (b + i * n)) n
  | 0 => by simp [bytesAt]
  | L + 1 => by
    rw [Nat.add_mul, Nat.one_mul, bytesAt_split, bytesAt_flat m S b n L, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

theorem w_eq (hz : Sz p) : p.w - 1 = 15 := by simp [Params.w, hz.lgw]

/-- `wots_pkGen`, as `T_len` of the chain ends. -/
theorem pkGen_eq (hz : Sz p) (h16 : a16.length = 16) (hpk : pkSeed.length = p.n) {κ : Nat} (hκ : κ < 2 ^ 32) :
    wotsPkGen p skSeed pkSeed (wotsAdrs a16 κ) = (famOf p).th pkSeed (pkSeed ++ fld a16 WOTS_PK κ 0 0 ++
      (List.range p.len).flatMap fun i => wotsChainAt p skSeed pkSeed a16 κ i 15) p.n := by
  have e : wotsPkGen p skSeed pkSeed (wotsAdrs a16 κ) = T p pkSeed (wotsPkAdrs (wotsAdrs a16 κ))
      ((List.range p.len).flatMap fun i => wotsChainAt p skSeed pkSeed a16 κ i (p.w - 1)) := rfl
  rw [e, w_eq hz, VG.Proof.SlhDsa.wotsAdrs_fld h16, VG.Proof.SlhDsa.wotsPkAdrs_fld h16 _ _ _ _ hκ]
  exact (hz.fok.tw.T _ _ _ hpk (VG.Proof.SlhDsa.fld_length h16 _ _ _ _)).symm

theorem flatMap_range_congr {f g : Nat → List Byte} : ∀ {K : Nat}, (∀ i < K, f i = g i) →
    (List.range K).flatMap f = (List.range K).flatMap g
  | 0, _ => rfl
  | K + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, flatMap_range_congr fun i hi => h i (by omega_using [hi]),
      List.flatMap_singleton, List.flatMap_singleton, h K (by omega_using [])]

/-- The node of key pair `kp + k`. -/
abbrev nR (p : Params) (S : BitVec 32) (kp k : Nat) : Region := ⟨at' S (Layout.oN + kp * p.n + p.n * k), p.n⟩

theorem nR_fit (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {k : Nat} (hk : k < 4) :
    Layout.oN + kp * p.n + p.n * k + p.n ≤ 28736 := by
  have hkp := hE.kpN
  rw [nodeSlots_eq, Nat.add_mul] at hkp
  have : p.n * k + p.n ≤ 4 * p.n := by
    have := Nat.mul_le_mul_left p.n (show k + 1 ≤ 4 by omega_using [hk]); rw [Nat.mul_add, Nat.mul_one] at this
    omega_using [this]
  rw [oN_eq]; omega_using [hkp, this]

/-- Before step `K` of the copy of the public keys: those of the lanes below
`K` at their nodes. -/
structure LV (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t₅ : State) (K : Nat) (u : State) : Prop where
  base : Base hE u
  gpr : ∀ g, g ≠ .r0 → g ≠ .r1 → g ≠ .r2 → g ≠ .r12 → u.gpr g = t₅.gpr g
  nodes : ∀ k < K, bytesAt u.mem (at' S (Layout.oN + kp * p.n + p.n * k)) p.n =
    wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))
  frame : Frame ((List.range K).map fun k => nR p S kp k) t₅.mem u.mem
  r0 : u.gpr .r0 = S + BitVec.ofNat 32 (Layout.oN + kp * p.n + p.n * K)
  r1 : u.gpr .r1 = S + BitVec.ofNat 32 (Layout.laneB K + (L p).msgOff)
  r2 : u.gpr .r2 = BitVec.ofNat 32 (4 - K)

/-- The public keys: `T_len` of the lanes of `B`, copied to the nodes. -/
theorem leaves_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (T : Thash4Impl p.family p.n)
    (name : String) {t : State} (h : ChainInv hE p.len t) :
    WP isa (Wots.leaves (L p) name T.code) t (fun t' => Base hE t' ∧
      (∀ k < 4, bytesAt t'.mem (at' S (Layout.oN + (kp + k) * p.n)) p.n =
        wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))) ∧
      ∀ i' < p.len, sigC p t'.mem sig i' = sigC p t.mem sig i') := by
  have hn := hz.n32
  have h4 := hz.n4
  have hl := hz.len
  have hf := hE.scr_fit
  have h16 := Env.a16_len hE.env
  have hkp := hE.kp_lt hz
  have hlm : (p.n + 32 + p.len * p.n) % 8 = 0 := by rw [hl]; rcases hz.nv with e | e | e <;> rw [e]
  have hll : p.n + 32 + p.len * p.n ≤ 2208 := by rw [hl]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  refine WP.seq (tcall_ok hE hz T name (o := 3264) (st := 2208) (len := p.n + 32 + p.len * p.n) (Or.inr ⟨rfl, rfl⟩)
    (by omega_using []) hlm hll hz.fok.lenT h.base fun t₁ hb₁ hcs₁ hout₁ hf₁ => ?_)
  have hmsg : ∀ k < 4, bytesAt t.mem (at' S (3264 + k * 2208)) (p.n + 32 + p.len * p.n) =
      pkSeed ++ fld a16 WOTS_PK (kp + k) 0 0 ++
        (List.range p.len).flatMap fun i => wotsChainAt p skSeed pkSeed a16 (kp + k) i 15 := by
    intro k hk
    have henv := h.base.env hz
    obtain ⟨_, b16, b20, b24, b28⟩ := h.lanes k hk
    simp only [fB] at b16 b20 b24 b28
    rw [show 3264 + k * 2208 = Layout.laneB k by rw [laneB_eq]; omega_using [], lane_msg, henv.seedB k hk,
      henv.adrsB k hk, b16, b20, b24, b28, bytesAt_flat]
    rw [flatMap_range_congr fun i hi => h.ends k hk i hi]
    simp only [fld, List.append_assoc, WOTS_PK]
  have hpk : ∀ k < 4, bytesAt t₁.mem (at' S (Layout.laneB k + p.n + 32)) p.n =
      wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k)) := fun k hk => by
    have e := hout₁ k hk
    rw [hmsg k hk, Env.keyB (h.base.env hz),
      show 3264 + k * 2208 + p.n + 32 = Layout.laneB k + p.n + 32 by rw [laneB_eq]; omega_using []] at e
    rw [e, pkGen_eq hz h16 (Env.pk_len (h.base.env hz)) (by omega_using [hkp, hk])]
  have hsig₁ : ∀ i' < p.len, sigC p t₁.mem sig i' = sigC p t.mem sig i' := fun i' hi' =>
    sig_t4 hE hz (Or.inr ⟨rfl, rfl⟩) hi' hf₁
  refine WP.seq ?_
  simp only [Wots.leafPtr, mov, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_movr fun t₂ u₂ => mulN_ok hz.nv (r := .r0) fun t₃ u₃ => wp_dp (eval_reg _ _) fun t₄ u₄ =>
    addI_ok (tmp := .r1) (by decide) fun t₅ u₅ => ?_
  have hm₅ : t₅.mem = t₁.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem]
  have hg₅ : ∀ g ∉ TMP, t₅.gpr g = t₁.gpr g := fun g hg => by
    rw [u₅.other _ (nt hg .r0) (nt hg .r1), u₄.other _ (nt hg .r0), u₃.other _ (nt hg .r0), u₂.other _ (nt hg .r0)]
  have hb₅ : Base hE t₅ := hb₁.regs hm₅ (by rw [u₅.keep.rd, u₄.rd, u₃.rd, u₂.rd])
    (by rw [u₅.keep.wr, u₄.wr, u₃.wr, u₂.wr]) (by rw [u₅.keep.sp, u₄.sp, u₃.sp, u₂.sp]) fun g h' => hg₅ g (br_tmp h')
  have hkn : kp * p.n < 2 ^ 32 := by have := hE.kpN; rw [nodeSlots_eq, Nat.add_mul] at this; omega_using [this]
  have hdx : t₅.gpr .r0 = S + BitVec.ofNat 32 (Layout.oN + kp * p.n) := by
    rw [u₅.gpr, u₄.gpr, u₃.other .r4 (by decide), u₂.other .r4 (by decide), u₃.gpr, u₂.gpr, hb₁.r5,
      toNat_small (by omega_using [hkp]), hb₁.r4]
    simp only [dpAp]
    rw [ptr_eq]
  have hN : S.toNat + (Layout.oN + kp * p.n) + 4 * p.n ≤ 2 ^ 32 := by
    have := nR_fit hE (k := 3) (by decide); omega_using [this, hf]
  have hcN : S.toNat + (Layout.oN + kp * p.n) < 2 ^ 32 := by have := hz.n16; omega_using [hN, this]
  refine lea_ok (d := .r1) (b := .r4) (.inl (by decide)) fun t₆ u₆ => wp_mov (eval_imm (by decide)) fun t₇ u₇ =>
    WP.block_nil ?_
  have hm₇ : t₇.mem = t₅.mem := by rw [u₇.mem, u₆.mem]
  have fin : ∀ u, LV hE t₅ 4 u → Base hE u ∧
      (∀ k < 4, bytesAt u.mem (at' S (Layout.oN + (kp + k) * p.n)) p.n =
        wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))) ∧
      ∀ i' < p.len, sigC p u.mem sig i' = sigC p t.mem sig i' := fun u hu => by
    refine ⟨hu.base, fun k hk => ?_, fun i' hi' => ?_⟩
    · rw [show Layout.oN + (kp + k) * p.n = Layout.oN + kp * p.n + p.n * k by rw [Nat.add_mul, Nat.mul_comm k]; omega_using []]
      exact hu.nodes k hk
    · rw [← hsig₁ i' hi', ← hm₅]
      exact bytesAt_frame hu.frame (fun r hr => by
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
        have hf₂ := nR_fit hE (show k' < 4 from List.mem_range.mp hk')
        exact hE.dsig (lenN hi') (by rw [oSigTmp_eq]; omega_using [hf₂])) (by omega_using [hn])
  refine WP.loop (M := isa) (fun m u => ∃ K, K < 4 ∧ m = 4 - K ∧ LV hE t₅ K u) ?_ 4 t₇
    ⟨0, by decide, rfl, ⟨hb₅.regs hm₇ (by rw [u₇.rd, u₆.rd]) (by rw [u₇.wr, u₆.wr]) (by rw [u₇.sp, u₆.sp])
        (fun g hg => by rw [u₇.other _ (ne_of_mem hg (by decide)), u₆.other _ (ne_of_mem hg (by decide))]),
      fun g _ h1 h2 _ => by rw [u₇.other _ h2, u₆.other _ h1], fun _ h => absurd h (by omega_using []),
      by rw [hm₇]; simpa using Frame.refl [] t₅.mem,
      by rw [u₇.other _ (by decide), u₆.other _ (by decide), hdx, Nat.mul_zero, Nat.add_zero],
      by rw [u₇.other _ (by decide), u₆.gpr, hb₅.r4], by rw [u₇.gpr]; rfl⟩⟩
  rintro m u ⟨K, hK, rfl, hu⟩
  have hfit := nR_fit hE hK
  have hnK : p.n * K ≤ 32 * 3 := Nat.mul_le_mul hn (by omega_using [hK])
  have hcB : S.toNat + (Layout.laneB K + (L p).msgOff) < 2 ^ 32 := by
    simp only [Layout.msgOff]; rw [laneB_eq]; omega_using [hK, hn, hf]
  have hcK : S.toNat + (Layout.oN + kp * p.n + p.n * K) < 2 ^ 32 := by omega_using [hfit, hf]
  have hsrc : at' (u.gpr .r1) 0 = at' S (Layout.laneB K + p.n + 32) := by
    rw [hu.r1, at'_reg 0 hcB, Nat.add_zero]; simp only [Layout.msgOff, Nat.add_assoc]
  have hdst : at' (u.gpr .r0) 0 = at' S (Layout.oN + kp * p.n + p.n * K) := by
    rw [hu.r0, at'_reg 0 hcK, Nat.add_zero]
  refine WP.block_append (WP.mono (copyWords_ok (t := .r0) (sr := .r1) (d₂ := 0) (d₁ := 0) (w := p.n / 4) (by decide)
    (by decide) (by omega_using [h4, hn]) (by omega_using [h4, hn])
    (by rw [hu.r1, toNat_reg hcB]; simp only [Layout.msgOff] at hcB ⊢; rw [laneB_eq] at hcB ⊢
        omega_using [h4, hK, hn, hf])
    (by rw [hu.r0, toNat_reg hcK]; omega_using [h4, hfit, hf])
    (by rw [hsrc, h4]; exact hE.inScr' hu.base.wr (by rw [laneB_eq]; omega_using [hK, hn]))
    (by rw [hdst, h4]; exact hE.inScr hu.base.wr (by omega_using [hfit]))
    (by rw [hdst, hsrc, h4]
        exact Entry.dscr (Or.inr (by rw [laneB_eq, oN_eq]; omega_using [hK, hn]))
          (by omega_using [hfit]) (by rw [laneB_eq]; omega_using [hK, hn]))) fun u' c => ?_)
  rw [hdst, hsrc, h4] at c
  have hf' : Frame [nR p S kp K] u.mem u'.mem := c.frame
  have hfar : ∀ {a l : Nat}, a + l ≤ Layout.oN → Region.Disjoint ⟨at' S a, l⟩ (nR p S kp K) := fun ha =>
    Entry.dscr (Or.inl (by omega_using [ha])) (by rw [oN_eq] at ha; omega_using [ha]) (by omega_using [hfit])
  have hb' : Base hE u' := hu.base.ofFrame c.keep.rd c.keep.wr c.keep.sp (fun g hg => c.gpr g (ne_of_mem hg (by decide))
      (ne_of_mem hg (by decide))) c.frame
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      refine ⟨⟨at' S (Layout.oN + kp * p.n), 4 * p.n⟩, nodes_mem S sig kp, Offset.sub _ (by omega_using []) ?_⟩
      have := Nat.mul_le_mul_left p.n (show K + 1 ≤ 4 by omega_using [hK]); rw [Nat.mul_add, Nat.mul_one] at this
      omega_using [this])
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hfar (by rw [oN_eq]; decide))
  have hnodes : ∀ k < K + 1, bytesAt u'.mem (at' S (Layout.oN + kp * p.n + p.n * k)) p.n =
      wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k)) := fun k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · rw [bytesAt_frame hf' (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          have hf₂ := nR_fit hE (show k < 4 by omega_using [hk', hK])
          refine Entry.dscr (Or.inl ?_) (by omega_using [hf₂]) (by omega_using [hfit])
          have := Nat.mul_le_mul_left p.n (show k + 1 ≤ K by omega_using [hk']); rw [Nat.mul_add, Nat.mul_one] at this
          omega_using [this]) (by omega_using [hn]),
        hu.nodes k hk']
    · have e₁ : bytesAt u'.mem (at' S (Layout.oN + kp * p.n + p.n * k)) p.n =
          bytesAt u.mem (at' S (Layout.laneB k + p.n + 32)) p.n :=
        bytesAt_ext fun q hq => c.bytes q (by omega_using [hq, h4])
      rw [e₁, bytesAt_frame hu.frame (fun r hr => by
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
          have hf₂ := nR_fit hE (show k' < 4 by have := List.mem_range.mp hk'; omega_using [this, hK])
          exact Entry.dscr (Or.inl (by rw [laneB_eq, oN_eq]; omega_using [hK, hn]))
            (by rw [laneB_eq]; omega_using [hK, hn]) (by omega_using [hf₂])) (by omega_using [hn]),
        hm₅, hpk k hK]
  have hfr : Frame ((List.range (K + 1)).map fun k => nR p S kp k) t₅.mem u'.mem := by
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact frame_cat hu.frame hf'
  have g' : ∀ g, g ≠ .r12 → u'.gpr g = u.gpr g := fun g h => c.gpr g h h
  refine wp_addi (enc_small (show p.n < 256 by omega_using [hn])) fun w₁ v₁ => wp_addi (by decide) fun w₂ v₂ =>
    wp_subs (eval_imm (by decide)) fun w₃ v₃ => WP.block_nil ?_
  have m₃ : w₃.mem = u'.mem := by rw [v₃.fl.mem, v₂.mem, v₁.mem]
  have T' : LV hE t₅ (K + 1) w₃ := by
    refine ⟨hb'.regs m₃ (by rw [v₃.fl.rd, v₂.rd, v₁.rd]) (by rw [v₃.fl.wr, v₂.wr, v₁.wr])
        (by rw [v₃.fl.sp, v₂.sp, v₁.sp]) (fun g hg => by
          rw [v₃.other _ (ne_of_mem hg (by decide)), v₂.other _ (ne_of_mem hg (by decide)),
            v₁.other _ (ne_of_mem hg (by decide))]),
      fun g h0 h1 h2 h12 => by rw [v₃.other _ h2, v₂.other _ h1, v₁.other _ h0, g' g h12, hu.gpr g h0 h1 h2 h12],
      fun k hk => by rw [m₃]; exact hnodes k hk, by rw [m₃]; exact hfr, ?_, ?_, ?_⟩
    · rw [v₃.other _ (by decide), v₂.other _ (by decide), v₁.gpr, g' _ (by decide), hu.r0, BitVec.add_assoc,
        ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_assoc]
    · rw [v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), g' _ (by decide), hu.r1, BitVec.add_assoc,
        ← BitVec.ofNat_add, show Layout.laneB K + (L p).msgOff + Layout.strideB = Layout.laneB (K + 1) + (L p).msgOff by
          rw [laneB_eq, laneB_eq, strideB_eq]; omega_using []]
    · rw [v₃.gpr, v₂.other _ (by decide), v₁.other _ (by decide), g' _ (by decide), hu.r2]
      exact VG.Arm.ZeroLoop.count_pred hK
  have hz₃ : w₃.z = decide (K + 1 = 4) := by
    rw [v₃.fl.z, v₂.other _ (by decide), v₁.other _ (by decide), g' _ (by decide), hu.r2,
      VG.Arm.ZeroLoop.count_pred hK]
    exact VG.Arm.ZeroLoop.count_z (by decide) hK
  by_cases e : K + 1 = 4
  · refine .inl ⟨by show some (!w₃.z) = some false; rw [hz₃, decide_eq_true e]; rfl, fin w₃ ?_⟩
    rw [e] at T'; exact T'
  · exact .inr ⟨by show some (!w₃.z) = some true; rw [hz₃, decide_eq_false e]; rfl, 4 - (K + 1),
      by omega_using [hK], K + 1, by omega_using [hK, e], rfl, T'⟩

/-! ## The epilogue, and the whole function -/

theorem restore_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {t : State} (hb : Base hE t) {Q : State → Prop}
    (k : ∀ t', t'.mem = t.mem → t'.sp = t.sp → (∀ r ∈ preserved, t'.gpr r = σ.gpr r) → Q t') :
    WP isa (.block (restoreRegs 0 Wots.saved)) t Q := by
  have hf := hE.scr_fit
  refine WP.mono (restoreRegsAt_ok (s := t) (o := Layout.oSave 0 0) (rs := Wots.saved) (by decide) (by decide)
    (by rw [hb.r4]; simp only [oSave_eq, Wots.saved, List.length_cons, List.length_nil]; omega_using [hf])
    (by rw [hb.r4]; exact hE.inScr' hb.wr (by decide))) fun t' rp => k t' rp.mem rp.keep.sp fun r hr => ?_
  rw [hb.r4] at rp
  have H : ∀ i (h : i < 7), t'.gpr (Wots.saved[i]'(by simp only [Wots.saved, List.length_cons, List.length_nil]; omega_using [h])) =
      σ.gpr (Wots.saved.getD i .r4) := fun i h => by
    rw [rp.regs i _, ← at'_add, show Layout.oSave 0 0 + 4 * i = Layout.oSave 0 i by simp [oSave_eq]]
    exact hb.saved i h
  simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H 0 (by decide)
  · exact H 1 (by decide)
  · exact H 2 (by decide)
  · exact H 3 (by decide)
  · exact H 4 (by decide)
  · exact H 5 (by decide)
  · rw [rp.other _ (by decide)]; exact hb.keep _ (by decide)
  · rw [rp.other _ (by decide)]; exact hb.keep _ (by decide)
  · exact H 6 (by decide)

/-- What `wotsLeaves4` does, from the entry state `σ`. -/
structure Wots4Post (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t : State) : Prop where
  cs : ∀ r ∈ preserved, t.gpr r = σ.gpr r
  sp : t.sp = σ.sp
  frame : Frame (wch p S sig kp) σ.mem t.mem
  env : Env p t.mem S pkSeed a16
  nodes : ∀ k < 4, bytesAt t.mem (at' S (Layout.oN + (kp + k) * p.n)) p.n =
    wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))
  sigs : ∀ i < p.len, sigC p t.mem sig i = if InR kp idx then
    wotsChainAt p skSeed pkSeed a16 idx i (digitAt σ.mem S i) else sigC p σ.mem sig i

/-- The prologue and the setup: the invariant of the chains, before the first. -/
theorem start_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) :
    WP isa (Wots.start (L p)) σ (ChainInv hE 0) := by
  have hn := hz.n32
  refine WP.mono (setup_ok hE hz) fun t ht => ?_
  refine ⟨ht.base, by rw [ht.r6]; rfl, ht.lanes, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun i' hi' => ?_⟩
  rw [ite_eq_right (fun h => Nat.not_lt_zero _ h.2)]
  exact bytesAt_frame ht.scr (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hE.reg.out_scr.sub_left (Offset.sub_base _ (lenN hi'))) (by omega_using [hn])

theorem wots4_wp (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) (T : Thash4Impl p.family p.n)
    (name : String) : WP isa (Wots.wotsLeaves4 (L p) name T.code) σ (Wots4Post hE) := by
  refine WP.seq (WP.mono (start_ok hE hz) fun t h0 => ?_)
  refine WP.seq (WP.mono (chains_ok hE hz T name h0) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (leaves_ok hE hz T name h₁) fun t₂ h₂ => ?_)
  refine restore_ok hE h₂.1 fun t₃ m₃ sp₃ cs₃ => ⟨cs₃, by rw [sp₃]; exact h₂.1.sp,
    by rw [m₃]; exact h₂.1.frame, by rw [m₃]; exact h₂.1.env hz, by rw [m₃]; exact h₂.2.1, fun i hi => ?_⟩
  show bytesAt _ _ _ = _
  rw [m₃]
  show sigC p t₂.mem sig i = _
  rw [h₂.2.2 i hi, h₁.sigs i hi]
  by_cases hP : InR kp idx
  · rw [ite_eq_left (⟨hP, hi⟩ : InR kp idx ∧ i < p.len), ite_eq_left hP]
  · rw [ite_eq_right (fun h => hP h.1), ite_eq_right hP]

theorem sig_flat (m : Mem) (sig : BitVec 32) (n L : Nat) :
    bytesAt m (State.addr sig) (L * n) = (List.range L).flatMap fun i => bytesAt m (at' sig (i * n)) n := by
  have := bytesAt_flat m sig 0 n L
  simp only [Nat.zero_add] at this
  rwa [show at' sig 0 = State.addr sig from BitVec.add_zero _] at this

/-- The entry facts of a state of the precondition, with its `scratch`,
`sig` and `kp` given. -/
theorem entry_of {s : State} (h : (wots4Contract p).pre s) {S sig : BitVec 32} {kp : Nat}
    (hS : s.gpr .r0 = S) (hsig : s.gpr .r3 = sig) (hkp : (s.gpr .r1).toNat = kp) :
    ∃ pkSeed a16, Entry p s S sig kp (s.gpr .r2).toNat pkSeed a16 (bytesAt s.mem (at' S Layout.oSkSeed) p.n) := by
  subst hS hsig hkp
  obtain ⟨hreg, ⟨pkSeed, a16, henv⟩, hkp4, hkpN, hidx, hdig⟩ := h
  exact ⟨pkSeed, a16, rfl, by simp, by simp, rfl, hreg, henv, rfl, hkp4, hkpN, hidx, hdig⟩

/-- The first part of `Verified`: from every state of the precondition,
`wotsLeaves4` returns, keeping what the calling convention keeps, in a state
of the postcondition. -/
theorem wots4_correct (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) :
    ∀ s, (wots4Contract p).pre s → ∃ t s', Exec isa (Wots.wotsLeaves4 (L p) name T.code) s t s' ∧
      abiPreserved s s' ∧ (wots4Contract p).post s s' := by
  intro s hpre
  obtain ⟨pkSeed, a16, hE⟩ := entry_of hpre rfl rfl rfl
  have henv := hE.env
  obtain ⟨t, s', he, q⟩ := wots4_wp hE hz T name
  refine ⟨t, s', he, ⟨q.cs, q.sp⟩, ?_⟩
  intro pkSeed' a16' skSeed' henv' hsk'
  have e₁ : pkSeed' = pkSeed := by rw [← henv'.seedA 0 (by decide), henv.seedA 0 (by decide)]
  have e₂ : a16' = a16 := by rw [← henv'.adrsA 0 (by decide), henv.adrsA 0 (by decide)]
  have e₃ : skSeed' = bytesAt s.mem (at' (s.gpr .r0) Layout.oSkSeed) p.n := hsk'.symm
  subst e₁ e₂ e₃
  refine ⟨q.env, q.nodes, fun hP i hi => by
      have := q.sigs i hi; rw [ite_eq_left hP] at this; exact this,
    fun hP => ?_, q.frame⟩
  rw [sig_flat, sig_flat]
  exact flatMap_range_congr fun i hi => by have := q.sigs i hi; rw [ite_eq_right hP] at this; exact this

end VG.Proof.SlhDsa.Arm.Wots4
