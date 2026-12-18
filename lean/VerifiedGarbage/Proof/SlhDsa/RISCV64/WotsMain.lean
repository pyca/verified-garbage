module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.WotsChain
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: `WotsCT` runs the taint analysis, which needs a `meta import` of each of its imports;
-- keeping the correctness proofs here keeps them out of that.

/-!
# SLH-DSA on RISC-V: `wotsLeaves4` meets its contract

As on AArch64 (`Proof/SlhDsa/AArch64/WotsMain.lean`): the ends of chain `i`
of the four lanes to their messages in `B` (`toB_ok`), what holds before
each chain (`ChainInv`), a whole chain (`chainBody_ok`), the loop of the
`len` chains, the public keys (`leaves_ok`: `T_len` of the chain ends in the
lanes of `B`, to the nodes), the restore of the caller's registers, and the
whole function (`wots4_correct`): from a state satisfying `wots4Contract`'s
precondition, it returns in a state satisfying its postcondition, keeping
what the calling convention keeps, for any `thash` of four lanes that meets
its contract (`T4Ok`) and takes at most `t4Stack` bytes of stack.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Wots4

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Proof.SlhDsa (fld)

variable {p : Params} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-! ## The ends of the chains to `B` -/

/-- Chain `i` of lane `k`'s message in `B`. -/
abbrev bm (p : Params) (m : Mem) (S : Addr) (k i : Nat) : List Byte :=
  bytesAt m (at' S (Layout.laneB k + p.n + 32 + i * p.n)) p.n

theorem bm_fit (hz : Sz p) {k i : Nat} (_hk : k < 4) (hi : i < p.len) :
    Layout.laneB k + p.n + 32 + i * p.n + p.n ≤ Layout.laneB k + Layout.strideB := by
  have hl := lenN hi
  rw [hz.len] at hl
  rw [strideB_eq]
  rcases hz.nv with e | e | e <;> rw [e] at hl ⊢ <;> omega_using [hl]

/-- Where chain `i` of lane `k` goes in `B`. -/
abbrev bR (p : Params) (S : Addr) (k i : Nat) : Region := ⟨at' S (Layout.laneB k + p.n + 32 + i * p.n), p.n⟩

theorem bR_wch (hz : Sz p) {k i : Nat} (hk : k < 4) (hi : i < p.len) (S sig : Addr) (kp : Nat) (sp : Addr) :
    ∃ R ∈ wch p S sig kp sp, Region.Sub (bR p S k i) R := by
  have hf := bm_fit hz hk hi
  exact ⟨_, tailB_mem k hk S sig kp sp, Offset.sub S (by omega_using []) (by omega_using [hf])⟩

theorem bR_save (hz : Sz p) {k i : Nat} (hk : k < 4) (hi : i < p.len) (S : Addr) :
    Region.Disjoint (saveR S) (bR p S k i) := by
  have hf := bm_fit hz hk hi
  rw [laneB_eq, strideB_eq] at hf
  exact disj_scr S (Or.inl (by rw [laneB_eq]; omega_using [])) (by decide)
    (by rw [laneB_eq]; omega_using [hf, hk])

/-- Two places of chain ends in `B`. -/
theorem bR_disj (hz : Sz p) {k i k' i' : Nat} (hk : k < 4) (hi : i < p.len) (hk' : k' < 4) (hi' : i' < p.len)
    (h : k ≠ k' ∨ i ≠ i') (S : Addr) : Region.Disjoint (bR p S k i) (bR p S k' i') := by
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
  exact disj_scr S hc (by rw [laneB_eq]; omega_using [hf, hk]) (by rw [laneB_eq]; omega_using [hf', hk'])

/-- A place of a chain end in `B` and a range of a lane of `A`. -/
theorem bR_la (hz : Sz p) {k i k' o l : Nat} (hk : k < 4) (hi : i < p.len) (hk' : k' < 4) (ho : o + l ≤ p.n + 32)
    (S : Addr) : Region.Disjoint (bR p S k i) ⟨at' S (Layout.laneA k' + p.n + o), l⟩ := by
  have hn := hz.n32
  have hf := bm_fit hz hk hi
  rw [laneB_eq, strideB_eq] at hf
  exact disj_scr S (Or.inr (by rw [laneA_eq, laneB_eq]; omega_using [hk', ho, hn]))
    (by rw [laneB_eq]; omega_using [hf, hk]) (by rw [laneA_eq]; omega_using [hk', ho, hn])

/-- A chain end in `B` and a fields' range of a lane of `B`. -/
theorem bR_fB (hz : Sz p) {k i k' o : Nat} (hk : k < 4) (hi : i < p.len) (hk' : k' < 4) (ho₁ : 16 ≤ o)
    (ho : o + 4 ≤ 32) (S : Addr) : Region.Disjoint (bR p S k i) ⟨at' S (Layout.laneB k' + p.n + o), 4⟩ := by
  have hn := hz.n32
  have hf := bm_fit hz hk hi
  rw [laneB_eq, strideB_eq] at hf
  have hc : Layout.laneB k' + p.n + o + 4 ≤ Layout.laneB k + p.n + 32 + i * p.n ∨
      Layout.laneB k + p.n + 32 + i * p.n + p.n ≤ Layout.laneB k' + p.n + o := by
    rw [laneB_eq, laneB_eq]
    by_cases e : k = k'
    · subst e; left; omega_using [ho]
    · rcases Nat.lt_or_gt_of_ne e with e | e <;> omega_using [e, hf, ho, ho₁]
  exact disj_scr S hc.symm (by rw [laneB_eq]; omega_using [hf, hk])
    (by rw [laneB_eq]; omega_using [hk', ho, hn])

/-- A chain end in `B` and a chain of the signature. -/
theorem bR_sig (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k i i' : Nat} (hk : k < 4)
    (hi : i < p.len) (hi' : i' < p.len) : Region.Disjoint (bR p S k i) ⟨sig + BitVec.ofNat 64 (i' * p.n), p.n⟩ := by
  have hf := bm_fit hz hk hi
  rw [laneB_eq, strideB_eq] at hf
  exact (hE.dsig (lenN hi') (by rw [oSigTmp_eq, laneB_eq]; omega_using [hf, hk])).symm

theorem al8_B (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {a : Nat} (ha : a + 8 ≤ 65536)
    (h8 : a % 8 = 0) : (at' S a).toNat % 8 = 0 := by
  have := hE.scr_fit
  exact al_at hE.scr_al (by omega_using [this, ha]) h8

theorem m8 {n : Nat} (h8 : n % 8 = 0) (i : Nat) : i * n % 8 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h8) i)

variable {is : List Instr} {Q : State → Prop}

/-- `toB`: the end of chain `i` of each lane to its message in `B`. -/
theorem toB_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {i : Nat} (hi : i < p.len) {t : State}
    (hb : Base hE t) (hr4 : t.gpr .s4 = BitVec.ofNat 64 i)
    (kk : ∀ t', Base hE t' → (∀ g ∉ TMP, t'.gpr g = t.gpr g) →
      (∀ k < 4, bytesAt t'.mem (at' S (Layout.laneB k + p.n + 32 + i * p.n)) p.n = la p t.mem S k 32 p.n) →
      Frame ((List.range 4).map fun k => bR p S k i) t.mem t'.mem → WP isa (.block is) t' Q) :
    WP isa (.block (Wots.toB (L p) ++ is)) t Q := by
  have hn := hz.n32
  have h8 := hz.n8
  have hw8 : 8 * (p.n / 8) = p.n := by omega_using [h8]
  simp only [Wots.toB, Thash4.mov, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_mv fun t₁ u₁ => mulN_ok hz.nv (r := .t2) (tmp := .t3) (by decide) fun t₂ o₂ e₂ =>
    wp_add fun t₃ u₃ => ?_
  have hm₃ : t₃.mem = t.mem := by rw [u₃.mem, o₂.mem, u₁.mem]
  have hg₃ : ∀ g ∉ TMP, t₃.gpr g = t.gpr g := fun g hg => by
    rw [u₃.other _ (ne_of_mem (show Reg.t2 ∈ TMP by decide) hg).symm, o₂.get g (ntm hg),
      u₁.other _ (ne_of_mem (show Reg.t2 ∈ TMP by decide) hg).symm]
  have hb₃ : Base hE t₃ := hb.regs hm₃ (by rw [u₃.rd, o₂.rd, u₁.rd]) (by rw [u₃.wr, o₂.wr, u₁.wr])
    (by rw [u₃.sp, o₂.sp, u₁.sp]) fun g h' => hg₃ g (br_tmp h')
  have hdx : t₃.gpr .t2 = at' S (i * p.n) := by
    rw [u₃.gpr, e₂, u₁.gpr, hr4, o₂.get _ (by decide), u₁.other _ (by decide), hb.s2, BitVec.ofNat_mul_ofNat,
      BitVec.add_comm]
  refine WP.block_append (WP.mono (wp_range_flatMap 4 (P := fun K u => Base hE u ∧
      (∀ g, g ∉ [Reg.t3, .t6] → u.gpr g = t₃.gpr g) ∧
      (∀ k < K, bytesAt u.mem (at' S (Layout.laneB k + p.n + 32 + i * p.n)) p.n = la p t.mem S k 32 p.n) ∧
      Frame ((List.range K).map fun k => bR p S k i) t₃.mem u.mem)
    ⟨hb₃, fun _ _ => rfl, fun _ h => absurd h (by omega_using []), by simpa using Frame.refl [] t₃.mem⟩
    fun K hK u hu => ?_) fun u hu => ?_)
  · have hdxu : u.gpr .t2 = at' S (i * p.n) := by rw [hu.2.1 _ (by decide), hdx]
    have hfit := bm_fit hz hK hi
    have hlt := laneA_lt hz hK (o := p.n + 32) (by omega_using [])
    simp only []
    rw [← List.append_nil (copyWords .t3 0 .s2 _ _)]
    refine lea_ok (Or.inr (by decide)) (by simp only [Layout.msgOff]; rw [laneB_eq]; omega_using [hK, hn])
      fun u₁ o₁ e₁ => ?_
    have hb₁ : Base hE u₁ := hu.1.only o₁ (by decide)
    have hdst : u₁.gpr .t3 + BitVec.ofNat 64 0 = at' S (Layout.laneB K + p.n + 32 + i * p.n) := by
      rw [add0, e₁, hdxu, at_add,
        show i * p.n + (Layout.laneB K + (L p).msgOff) = Layout.laneB K + p.n + 32 + i * p.n by
          simp only [Layout.msgOff]; omega_using []]
    have hsrc : u₁.gpr .s2 + BitVec.ofNat 64 (Layout.laneA K + (L p).msgOff) = at' S (Layout.laneA K + p.n + 32) := by
      rw [hb₁.s2]; simp only [Layout.msgOff, Nat.add_assoc]
    have hB8 : (Layout.laneB K + p.n + 32 + i * p.n) % 8 = 0 := by
      have := m8 h8 i
      rw [laneB_eq]; omega_using [h8, this]
    have hfB : Layout.laneB K + p.n + 32 + i * p.n + p.n ≤ 12320 := by
      rw [laneB_eq, strideB_eq] at hfit; rw [laneB_eq]; omega_using [hfit, hK]
    have hA8 : (Layout.laneA K + p.n + 32) % 8 = 0 := by rw [laneA_eq]; omega_using [h8]
    refine copyWords_ok (d₁ := Layout.laneA K + (L p).msgOff) (d₂ := 0) (w := p.n / 8) (by decide) (by decide)
      (by simp only [Layout.msgOff]; omega_using [hw8, hlt]) (by omega_using [hw8, hn])
      (by rw [hsrc]; exact al8_B hE (by omega_using [hlt]) hA8)
      (by rw [hdst]; exact al8_B hE (by omega_using [hfB]) hB8)
      ⟨by rw [hsrc, hw8]; exact hE.inScr' hb₁.wr (by omega_using [hlt]),
        by rw [hdst, hw8]; exact hE.inScr hb₁.wr (by omega_using [hfB]),
        by rw [hdst, hsrc, hw8]; exact bR_la hz hK hi hK (o := 32) (l := p.n) (by omega_using []) S,
        by omega_using [hw8, hn]⟩ fun u' c hf' hb' => WP.block_nil ?_
    rw [hdst, hw8] at hf' hb'
    rw [hsrc, o₁.mem] at hb'
    have hf'' : Frame [bR p S K i] u.mem u'.mem := by rw [← o₁.mem]; exact hf'
    refine ⟨hb₁.ofFrame c.rd c.wr c.sp (fun g hg => c.gpr g (nBR (by decide) hg)) hf'
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact bR_wch hz hK hi S sig kp _)
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact bR_save hz hK hi S),
      fun g hg => by
        rw [c.gpr g (fun h => hg (by simp only [List.mem_singleton] at h; subst h; decide)),
          o₁.get g (fun h => hg (by simp only [List.mem_singleton] at h; subst h; decide)), hu.2.1 g hg],
      fun k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · rw [bytesAt_frame hf'' (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact bR_disj hz (by omega_using [hk', hK]) hi hK hi (Or.inl (by omega_using [hk'])) S) (by omega_using [hn]),
          hu.2.2.1 k hk']
      · rw [hb']
        have e₂ := bytesAt_frame (a := at' S (Layout.laneA k + p.n + 32)) (n := p.n) hu.2.2.2 (fun r hr => by
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
          exact (bR_la hz (by have := List.mem_range.mp hk'; omega_using [this, hK]) hi hK (o := 32) (l := p.n)
            (by omega_using []) S).symm)
          (by omega_using [hn])
        rw [e₂, hm₃]
    · rw [List.range_succ, List.map_append, List.map_singleton]
      exact frame_cat hu.2.2.2 hf''
  · exact kk u hu.1 (fun g hg => by rw [hu.2.1 g (ntm hg), hg₃ g hg]) hu.2.2.1 (by rw [← hm₃]; exact hu.2.2.2)

/-! ## A chain of the four lanes -/

/-- Before chain `i`: the ends of the chains before it in `B`, the
signature's chains before it captured. -/
structure ChainInv (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (i : Nat) (t : State) : Prop where
  base : Base hE t
  s4 : t.gpr .s4 = BitVec.ofNat 64 i
  lanes : ∀ k < 4, LaneSet p t.mem S kp k
  ends : ∀ k < 4, ∀ i' < i, bm p t.mem S k i' = cv p skSeed pkSeed a16 kp k i' 15
  sigs : ∀ i' < p.len, sigC p t.mem sig i' = if InR kp idx ∧ i' < i then
    wotsChainAt p skSeed pkSeed a16 idx i' (digitAt σ.mem S i') else sigC p σ.mem sig i'

theorem bR_AZ (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k i' i : Nat} (hk : k < 4)
    (hi' : i' < p.len) (hi : i < p.len) : ∀ r ∈ AZ p S sig i σ.sp, Region.Disjoint (bR p S k i') r := by
  have hf := bm_fit hz hk hi'
  rw [laneB_eq, strideB_eq] at hf
  exact B_AZ hE hz (a := Layout.laneB k + p.n + 32 + i' * p.n) (l := p.n) (by rw [laneB_eq]; omega_using [])
    (by rw [laneB_eq]; omega_using [hf, hk]) hi

theorem fB_AZ (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {k o i : Nat} (hk : k < 4) (ho : o ≤ 28)
    (hi : i < p.len) : ∀ r ∈ AZ p S sig i σ.sp, Region.Disjoint ⟨at' S (Layout.laneB k + p.n + o), 4⟩ r := by
  have hn := hz.n32
  exact B_AZ hE hz (a := Layout.laneB k + p.n + o) (l := 4) (by rw [laneB_eq]; omega_using [])
    (by rw [laneB_eq]; omega_using [hn, hk, ho]) hi

/-- A range of `scratch` before the signature's copy and a chain of the signature. -/
theorem scr_sig (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {i a l : Nat} (hi : i < p.len)
    (ha : a + l ≤ Layout.oSigTmp) : Region.Disjoint ⟨at' S a, l⟩ ⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩ :=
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
theorem chainBody_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t4 : Prog isa} (hv : T4Ok p t4)
    (hd : sdepth t4 ≤ t4Stack) (name : String) {i : Nat} (hi : i < p.len) {t₀ : State} (h : ChainInv hE i t₀) :
    WP isa (Wots.chainBody (L p) name t4) t₀ (fun t' => ChainInv hE (i + 1) t' ∧
      t'.gpr .t0 = BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 p.len) := by
  have hn := hz.n32
  have hlen : p.len ≤ 2048 := by have := hz.len; omega_using [this, hn]
  refine chainHead_ok hE hz hv hd name hi h.base h.s4 (fun k hk => (h.lanes k hk).a20) fun t ht => ?_
  refine WP.seq (WP.mono (steps_ok hE hz hv hd name hi ht) fun u hu => ?_)
  rw [List.append_assoc]
  refine WP.block_append (WP.mono (capture_ok hE hz hi (by decide) hu.base hu.s4 hu.s5 fun k hk => by
      obtain ⟨_, l⟩ := hu.lanes k hk; exact l.msg) fun u₁ ⟨hb₁, hg₁, hs₁, hf₁⟩ => ?_)
  have hr₁ : u₁.gpr .s4 = BitVec.ofNat 64 i := by rw [hg₁ _ (by decide), hu.s4]
  refine toB_ok hE hz hi hb₁ hr₁ fun u₂ hb₂ hg₂ he₂ hf₂ => ?_
  refine wp_addi (imm := 1) (by decide) fun u₃ v₃ => wp_subi (imm := (L p).len) hlen fun u₄ v₄ => WP.block_nil ?_
  have hm : u₄.mem = u₂.mem := by rw [v₄.mem, v₃.mem]
  have hr₃ : u₃.gpr .s4 = BitVec.ofNat 64 (i + 1) := by
    rw [v₃.gpr, hg₂ _ (by decide), hr₁, ← BitVec.ofNat_add]
  have hfB : ∀ {R : Region}, (∀ k < 4, Region.Disjoint R (bR p S k i)) → ∀ r ∈ (List.range 4).map fun k => bR p S k i,
      Region.Disjoint R r := fun hR r hr => by
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
    exact hR k' (List.mem_range.mp hk')
  have hfS : ∀ {R : Region}, Region.Disjoint R ⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩ →
      ∀ r ∈ [(⟨sig + BitVec.ofNat 64 (i * p.n), p.n⟩ : Region)], Region.Disjoint R r := fun hR r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hR
  refine ⟨⟨hb₂.regs hm (by rw [v₄.rd, v₃.rd]) (by rw [v₄.wr, v₃.wr]) (by rw [v₄.sp, v₃.sp]) fun g hg => by
      rw [v₄.other g (ne_of_mem hg (by decide)), v₃.other g (ne_of_mem hg (by decide))],
    by rw [v₄.other _ (by decide), hr₃], fun k hk => ?_, fun k hk i' hi' => ?_, fun i' hi' => ?_⟩, ?_⟩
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
  · rw [v₄.gpr, hr₃]

/-- The `len` chains. -/
theorem chains_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t4 : Prog isa} (hv : T4Ok p t4)
    (hd : sdepth t4 ≤ t4Stack) (name : String) {t : State} (h : ChainInv hE 0 t) :
    WP isa (.loop (Wots.chainBody (L p) name t4) (.nonzero .t0)) t (ChainInv hE p.len) := by
  have hl : 1 ≤ p.len := by have := hz.len; omega_using [this]
  have hl64 : p.len < 2 ^ 63 := by have h1 := hz.len; have h2 := hz.n32; omega_using [h1, h2]
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ p.len ∧ ChainInv hE (p.len - n) u)
    (fun n u hu => ?_) p.len t ⟨hl, Nat.le_refl _, by rw [Nat.sub_self]; exact h⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  refine WP.mono (chainBody_ok hE hz hv hd name (by omega_using [h₁, h₂]) hu) fun u' ⟨hu', h9⟩ => ?_
  have ev := eval_nz h9 (by omega_using [h₂, hl64]) (by omega_using [hl64])
  by_cases e : p.len - n + 1 = p.len
  · rw [e] at hu'
    exact Or.inl ⟨by rw [ev, decide_eq_true e]; rfl, hu'⟩
  · refine Or.inr ⟨by rw [ev, decide_eq_false e]; rfl, n - 1, by omega_using [h₁],
      ⟨by omega_using [e, h₁, h₂], by omega_using [h₂], ?_⟩⟩
    rw [show p.len - (n - 1) = p.len - n + 1 by omega_using [h₁, h₂, e]]; exact hu'

/-! ## The public keys -/

theorem bytesAt_flat (m : Mem) (S : Addr) (b n : Nat) :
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
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      flatMap_range_congr fun i hi => h i (by omega_using [hi]),
      List.flatMap_singleton, List.flatMap_singleton, h K (by omega_using [])]

/-- The node of key pair `kp + k`. -/
abbrev nR (p : Params) (S : Addr) (kp k : Nat) : Region := ⟨at' S (Layout.oN + kp * p.n + p.n * k), p.n⟩

theorem nR_fit (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {k : Nat} (hk : k < 4) :
    Layout.oN + kp * p.n + p.n * k + p.n ≤ 28960 := by
  have hkp := hE.kpN
  rw [nodeSlots_eq, Nat.add_mul] at hkp
  have : p.n * k + p.n ≤ 4 * p.n := by
    have := Nat.mul_le_mul_left p.n (show k + 1 ≤ 4 by omega_using [hk]); rw [Nat.mul_add, Nat.mul_one] at this
    omega_using [this]
  rw [oN_eq]; omega_using [hkp, this]

theorem Env.keyB {m : Mem} (h : Env p m S pkSeed a16) : bytesAt m (at' S 3488) p.n = pkSeed := h.seedB 0 (by decide)

/-- The public keys: `T_len` of the lanes of `B`, copied to the nodes. -/
theorem leaves_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t4 : Prog isa} (hv : T4Ok p t4)
    (hd : sdepth t4 ≤ t4Stack) (name : String) {t : State} (h : ChainInv hE p.len t) :
    WP isa (Wots.leaves (L p) name t4) t (fun t' => Base hE t' ∧
      (∀ k < 4, bytesAt t'.mem (at' S (Layout.oN + (kp + k) * p.n)) p.n =
        wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))) ∧
      ∀ i' < p.len, sigC p t'.mem sig i' = sigC p t.mem sig i') := by
  have hn := hz.n32
  have h8 := hz.n8
  have hl := hz.len
  have h16 := env_a16 hE.env
  have hkp := hE.kp_lt hz
  have hlm : (p.n + 32 + p.len * p.n) % 8 = 0 := by rw [hl]; rcases hz.nv with e | e | e <;> rw [e]
  have hll : p.n + 32 + p.len * p.n ≤ 2208 := by rw [hl]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  refine WP.seq (tcall_ok hE hz hv hd name (o := 3488) (st := 2208) (len := p.n + 32 + p.len * p.n)
    (Or.inr ⟨rfl, rfl⟩) (by omega_using []) hlm hll hz.fok.lenT h.base fun t₁ hb₁ hcs₁ hout₁ hf₁ => ?_)
  have hmsg : ∀ k < 4, bytesAt t.mem (at' S (3488 + k * 2208)) (p.n + 32 + p.len * p.n) =
      pkSeed ++ fld a16 WOTS_PK (kp + k) 0 0 ++
        (List.range p.len).flatMap fun i => wotsChainAt p skSeed pkSeed a16 (kp + k) i 15 := by
    intro k hk
    have henv := h.base.env hz
    obtain ⟨_, b16, b20, b24, b28⟩ := h.lanes k hk
    simp only [fB] at b16 b20 b24 b28
    rw [show 3488 + k * 2208 = Layout.laneB k by rw [laneB_eq]; omega_using [], lane_msg, henv.seedB k hk,
      henv.adrsB k hk, b16, b20, b24, b28, bytesAt_flat]
    rw [flatMap_range_congr fun i hi => h.ends k hk i hi]
    simp only [fld, List.append_assoc, WOTS_PK]
  have hpk : ∀ k < 4, bytesAt t₁.mem (at' S (Layout.laneB k + p.n + 32)) p.n =
      wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k)) := fun k hk => by
    have e := hout₁ k hk
    rw [hmsg k hk, Env.keyB (h.base.env hz),
      show 3488 + k * 2208 + p.n + 32 = Layout.laneB k + p.n + 32 by rw [laneB_eq]; omega_using []] at e
    rw [e, pkGen_eq hz h16 (env_pk (h.base.env hz)) (by omega_using [hkp, hk])]
  have hsig₁ : ∀ i' < p.len, sigC p t₁.mem sig i' = sigC p t.mem sig i' := fun i' hi' =>
    sig_t4 hE hz (Or.inr ⟨rfl, rfl⟩) hi' hf₁
  simp only [Wots.leafPtr, Thash4.mov, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_mv fun t₂ u₂ => mulN_ok hz.nv (r := .t2) (tmp := .t3) (by decide) fun t₃ o₃ e₃ =>
    wp_add fun t₄ u₄ => lea_ok (d := .t3) (b := .t2) (Or.inr (by decide)) (by rw [oN_eq]; decide)
    fun t₅ o₅ e₅ => ?_
  have hm₅ : t₅.mem = t₁.mem := by rw [o₅.mem, u₄.mem, o₃.mem, u₂.mem]
  have hg₅ : ∀ g ∉ TMP, t₅.gpr g = t₁.gpr g := fun g hg => by
    rw [o₅.get g (ntm hg), u₄.other _ (ne_of_mem (show Reg.t2 ∈ TMP by decide) hg).symm, o₃.get g (ntm hg),
      u₂.other _ (ne_of_mem (show Reg.t2 ∈ TMP by decide) hg).symm]
  have hb₅ : Base hE t₅ := hb₁.regs hm₅ (by rw [o₅.rd, u₄.rd, o₃.rd, u₂.rd]) (by rw [o₅.wr, u₄.wr, o₃.wr, u₂.wr])
    (by rw [o₅.sp, u₄.sp, o₃.sp, u₂.sp]) fun g h' => hg₅ g (br_tmp h')
  have hdx : t₅.gpr .t3 = at' S (Layout.oN + kp * p.n) := by
    rw [e₅, u₄.gpr, e₃, u₂.gpr, o₃.get _ (by decide), u₂.other _ (by decide), hb₁.s3, hb₁.s2,
      BitVec.ofNat_mul_ofNat, BitVec.add_comm (BitVec.ofNat 64 (kp * p.n)) S, at_add, Nat.add_comm]
  refine WP.mono (wp_range_flatMap 4 (P := fun K u => Base hE u ∧ (∀ g, g ∉ [Reg.t4, .t6] → u.gpr g = t₅.gpr g) ∧
      (∀ k < K, bytesAt u.mem (at' S (Layout.oN + kp * p.n + p.n * k)) p.n =
        wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))) ∧
      Frame ((List.range K).map fun k => nR p S kp k) t₅.mem u.mem)
    ⟨hb₅, fun _ _ => rfl, fun _ h => absurd h (by omega_using []), by simpa using Frame.refl [] t₅.mem⟩
    fun K hK u hu => ?_) fun u hu => ?_
  · have hdxu : u.gpr .t3 = at' S (Layout.oN + kp * p.n) := by rw [hu.2.1 _ (by decide), hdx]
    have hfit := nR_fit hE hK
    have hw8 : 8 * (p.n / 8) = p.n := by omega_using [h8]
    have hnK : p.n * K ≤ 32 * 4 := Nat.mul_le_mul hn (Nat.le_of_lt hK)
    simp only []
    rw [← List.append_nil (copyWords .t3 _ .t4 0 _)]
    refine lea_ok (d := .t4) (b := .s2) (Or.inr (by decide))
      (by simp only [Layout.msgOff]; rw [laneB_eq]; omega_using [hK, hn]) fun u₁ o₁ e₁ => ?_
    have hb₁' : Base hE u₁ := hu.1.only o₁ (by decide)
    have hsrc : u₁.gpr .t4 + BitVec.ofNat 64 0 = at' S (Layout.laneB K + p.n + 32) := by
      rw [add0, e₁, hu.1.s2]; simp only [Layout.msgOff, Nat.add_assoc]
    have hdst : u₁.gpr .t3 + BitVec.ofNat 64 (p.n * K) = at' S (Layout.oN + kp * p.n + p.n * K) := by
      rw [o₁.get _ (by decide), hdxu, at_add]
    have hN8 : (Layout.oN + kp * p.n + p.n * K) % 8 = 0 := by
      have e₁ := m8 h8 kp
      have e₂ := m8 h8 K
      rw [Nat.mul_comm p.n K, oN_eq]; omega_using [h8, e₁, e₂]
    have hB8 : (Layout.laneB K + p.n + 32) % 8 = 0 := by rw [laneB_eq]; omega_using [h8]
    refine copyWords_ok (d₁ := 0) (d₂ := p.n * K) (w := p.n / 8) (by decide) (by decide)
      (by omega_using [hw8, hn]) (by omega_using [hw8, hnK, hn])
      (by rw [hsrc]; exact al8_B hE (by rw [laneB_eq]; omega_using [hK, hn]) hB8)
      (by rw [hdst]; exact al8_B hE (by omega_using [hfit, hn]) hN8)
      ⟨by rw [hsrc, hw8]; exact hE.inScr' hb₁'.wr (by rw [laneB_eq]; omega_using [hK, hn]),
        by rw [hdst, hw8]; exact hE.inScr hb₁'.wr (by omega_using [hfit]),
        by rw [hdst, hsrc, hw8]
           exact disj_scr S (Or.inr (by rw [laneB_eq, oN_eq]; omega_using [hK, hn]))
            (by omega_using [hfit]) (by rw [laneB_eq]; omega_using [hK, hn]),
        by omega_using [hw8, hn]⟩ fun u' c hf' hb' => WP.block_nil ?_
    rw [hdst, hw8] at hf' hb'
    rw [hsrc, o₁.mem] at hb'
    have hf'' : Frame [nR p S kp K] u.mem u'.mem := by rw [← o₁.mem]; exact hf'
    have hfar : ∀ {a l : Nat}, a + l ≤ Layout.oN → Region.Disjoint ⟨at' S a, l⟩ (nR p S kp K) := fun ha =>
      disj_scr S (Or.inl (by omega_using [ha])) (by rw [oN_eq] at ha; omega_using [ha]) (by omega_using [hfit])
    refine ⟨hb₁'.ofFrame c.rd c.wr c.sp (fun g hg => c.gpr g (nBR (by decide) hg)) hf'
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        refine ⟨⟨at' S (Layout.oN + kp * p.n), 4 * p.n⟩, nodes_mem S sig kp _, Offset.sub S (by omega_using []) ?_⟩
        have := Nat.mul_le_mul_left p.n (show K + 1 ≤ 4 by omega_using [hK]); rw [Nat.mul_add, Nat.mul_one] at this
        omega_using [this])
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hfar (by rw [oN_eq]; decide)),
      fun g hg => by
        rw [c.gpr g (fun h => hg (by simp only [List.mem_singleton] at h; subst h; decide)),
          o₁.get g (fun h => hg (by simp only [List.mem_singleton] at h; subst h; decide)), hu.2.1 g hg],
      fun k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · rw [bytesAt_frame hf'' (fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            have hf₂ := nR_fit hE (show k < 4 by omega_using [hk', hK])
            refine disj_scr S (Or.inl ?_) (by omega_using [hf₂]) (by omega_using [hfit])
            have := Nat.mul_le_mul_left p.n (show k + 1 ≤ K by omega_using [hk']); rw [Nat.mul_add, Nat.mul_one] at this
            omega_using [this]) (by omega_using [hn]),
          hu.2.2.1 k hk']
      · rw [hb', bytesAt_frame hu.2.2.2 (fun r hr => by
            obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
            have hf₂ := nR_fit hE (show k' < 4 by have := List.mem_range.mp hk'; omega_using [this, hK])
            exact disj_scr S (Or.inl (by rw [laneB_eq, oN_eq]; omega_using [hK, hn]))
              (by rw [laneB_eq]; omega_using [hK, hn]) (by omega_using [hf₂])) (by omega_using [hn]),
          hm₅, hpk k hK]
    · rw [List.range_succ, List.map_append, List.map_singleton]
      exact frame_cat hu.2.2.2 hf''
  · obtain ⟨hb, _, hn', hf⟩ := hu
    refine ⟨hb, fun k hk => ?_, fun i' hi' => ?_⟩
    · rw [show Layout.oN + (kp + k) * p.n = Layout.oN + kp * p.n + p.n * k by
        rw [Nat.add_mul, Nat.mul_comm k]; omega_using []]
      exact hn' k hk
    · rw [← hsig₁ i' hi', ← hm₅]
      exact bytesAt_frame hf (fun r hr => by
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
        have hf₂ := nR_fit hE (show k' < 4 from List.mem_range.mp hk')
        exact hE.dsig (lenN hi') (by rw [oSigTmp_eq]; omega_using [hf₂])) (by omega_using [hn])

/-! ## The epilogue, and the whole function -/

theorem restore_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) {t : State} (hb : Base hE t) {Q : State → Prop}
    (k : ∀ t', t'.mem = t.mem → t'.sp = t.sp → (∀ r ∈ preserved, t'.gpr r = σ.gpr r) →
      t'.gpr .ra = σ.gpr .ra → Q t') :
    WP isa (.block (restoreRegs 0 Wots.saved)) t Q := by
  have hfit := hE.scr_fit
  rw [← List.append_nil (restoreRegs 0 Wots.saved), restoreRegs, show Layout.oSave 0 0 = 0 from rfl]
  refine restoreRegsAt_ok (by decide) (by decide) (by rw [hb.s2]; exact al_at hE.scr_al (by omega_using [hfit]) (by decide))
    (by rw [hb.s2]; exact hE.inScr' hb.wr (by decide)) fun t' ho hv => WP.block_nil ?_
  have hs : ∀ i (h : i < 7), t'.gpr (Wots.saved[i]'h) = σ.gpr (Wots.saved.getD i .s2) := fun i h => by
    rw [hv i h, hb.s2, Nat.zero_add]; exact hb.saved i h
  refine k t' (by rw [ho.mem]) (by rw [ho.sp]) (fun r hr => ?_) (hs 6 (by decide))
  have hk : ∀ r ∈ KR, t'.gpr r = σ.gpr r := fun r hr' => by
    rw [ho.get r (by revert hr'; revert r; decide), hb.keep r hr']
  simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hk _ (by decide)
  · exact hk _ (by decide)
  · exact hs 0 (by decide)
  · exact hs 1 (by decide)
  · exact hs 2 (by decide)
  · exact hs 3 (by decide)
  · exact hs 4 (by decide)
  · exact hs 5 (by decide)
  · exact hk _ (by decide)
  · exact hk _ (by decide)
  · exact hk _ (by decide)
  · exact hk _ (by decide)

/-- What `wotsLeaves4` does, from the entry state `σ`. -/
structure Wots4Post (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (t : State) : Prop where
  cs : ∀ r ∈ preserved, t.gpr r = σ.gpr r
  sp : t.sp = σ.sp
  ra : t.gpr .ra = σ.gpr .ra
  frame : Frame (wch p S sig kp σ.sp) σ.mem t.mem
  env : Env p t.mem S pkSeed a16
  nodes : ∀ k < 4, bytesAt t.mem (at' S (Layout.oN + (kp + k) * p.n)) p.n =
    wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))
  sigs : ∀ i < p.len, sigC p t.mem sig i = if InR kp idx then
    wotsChainAt p skSeed pkSeed a16 idx i (digitAt σ.mem S i) else sigC p σ.mem sig i

/-- The prologue and the setup: the invariant of the chains, before the first. -/
theorem start_ok (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) :
    WP isa (.block (Wots.pro ++ Wots.setup (L p))) σ (ChainInv hE 0) := by
  have hn := hz.n32
  refine WP.mono (setup_ok hE hz) fun t ht => ?_
  refine ⟨ht.base, by rw [ht.s4]; rfl, ht.lanes, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun i' hi' => ?_⟩
  rw [ite_eq_right (fun h => Nat.not_lt_zero _ h.2)]
  exact bytesAt_frame ht.scr (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hE.reg.out_scr.sub_left (Offset.sub_base sig (lenN hi'))) (by omega_using [hn])

theorem wots4_wp (hE : Entry p σ S sig kp idx pkSeed a16 skSeed) (hz : Sz p) {t4 : Prog isa} (hv : T4Ok p t4)
    (hd : sdepth t4 ≤ t4Stack) (name : String) : WP isa (Wots.wotsLeaves4 (L p) name t4) σ (Wots4Post hE) := by
  refine WP.seq (WP.mono (start_ok hE hz) fun t h0 => ?_)
  refine WP.seq (WP.mono (chains_ok hE hz hv hd name h0) fun t₁ h₁ => ?_)
  refine WP.seq (WP.mono (leaves_ok hE hz hv hd name h₁) fun t₂ h₂ => ?_)
  refine restore_ok hE h₂.1 fun t₃ m₃ sp₃ cs₃ ra₃ => ⟨cs₃, by rw [sp₃]; exact h₂.1.sp, ra₃,
    by rw [m₃]; exact h₂.1.frame, by rw [m₃]; exact h₂.1.env hz, by rw [m₃]; exact h₂.2.1, fun i hi => ?_⟩
  show bytesAt _ _ _ = _
  rw [m₃]
  show sigC p t₂.mem sig i = _
  rw [h₂.2.2 i hi, h₁.sigs i hi]
  by_cases hP : InR kp idx
  · rw [ite_eq_left (⟨hP, hi⟩ : InR kp idx ∧ i < p.len), ite_eq_left hP]
  · rw [ite_eq_right (fun h => hP h.1), ite_eq_right hP]

theorem sig_flat (m : Mem) (sig : Addr) (n L : Nat) :
    bytesAt m sig (L * n) = (List.range L).flatMap fun i => bytesAt m (sig + BitVec.ofNat 64 (i * n)) n := by
  have := bytesAt_flat m sig 0 n L
  simp only [at', Nat.zero_add] at this
  rwa [show sig + BitVec.ofNat 64 0 = sig from BitVec.add_zero sig] at this

/-- The first part of `Verified`: from every state of the precondition,
`wotsLeaves4`, calling a `thash` of four lanes that meets its contract and
takes at most `t4Stack` bytes of stack, returns, keeping what the calling
convention keeps, in a state of the postcondition. -/
theorem wots4_correct (hz : Sz p) {t4 : Prog isa} (hv : T4Ok p t4) (hd : sdepth t4 ≤ t4Stack) (name : String) :
    ∀ s, (wots4Contract p).pre s → ∃ t s', Exec isa (Wots.wotsLeaves4 (L p) name t4) s t s' ∧
      abiPreserved s s' ∧ (wots4Contract p).post s s' := by
  intro s ⟨hreg, ⟨pkSeed, a16, henv⟩, hkp4, hkpN, hidx, hdig⟩
  have hE : Entry p s (s.gpr .a0) (s.gpr .a3) (s.gpr .a1).toNat (s.gpr .a2).toNat pkSeed a16
      (bytesAt s.mem (at' (s.gpr .a0) Layout.oSkSeed) p.n) :=
    ⟨rfl, by simp, by simp, rfl, hreg, henv, rfl, hkp4, hkpN, hidx, hdig⟩
  obtain ⟨t, s', he, q⟩ := wots4_wp hE hz hv hd name
  refine ⟨t, s', he, ⟨q.cs, q.sp, q.ra⟩, ?_⟩
  intro pkSeed' a16' skSeed' henv' hsk'
  have e₁ : pkSeed' = pkSeed := by rw [← henv'.seedA 0 (by decide), henv.seedA 0 (by decide)]
  have e₂ : a16' = a16 := by rw [← henv'.adrsA 0 (by decide), henv.adrsA 0 (by decide)]
  have e₃ : skSeed' = bytesAt s.mem (at' (s.gpr .a0) Layout.oSkSeed) p.n := hsk'.symm
  subst e₁ e₂ e₃
  refine ⟨q.env, q.nodes, fun hP i hi => by
      have := q.sigs i hi; rw [ite_eq_left hP] at this; exact this,
    fun hP => ?_, q.frame⟩
  rw [sig_flat, sig_flat]
  exact flatMap_range_congr fun i hi => by have := q.sigs i hi; rw [ite_eq_right hP] at this; exact this

/-- The stack `wotsLeaves4` takes: its callee's. -/
theorem wots4_sdepth (L : Layout) (name : String) (t4 : Prog isa) :
    sdepth (Wots.wotsLeaves4 L name t4) = sdepth t4 := by
  simp only [Wots.wotsLeaves4, Wots.chainBody, Wots.stepBody, Wots.leaves, thashCall, sdepth]
  omega_using []

end VG.Proof.SlhDsa.RISCV64.Wots4
