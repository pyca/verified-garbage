module

-- separate module: the groups and their loop, which the proofs of the WOTS+ key and the path do not change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyXmssStep
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `xmssPk`: the chains

As AArch64's (`Proof/SlhDsa/AArch64/VerifyXmssChains.lean`). A group of four
chains (`chainGroup_ok`), the table's next four entries: the lanes, the steps
from the least digit to 14, each lane's end, `chain(sig_c, d_c, 15 - d_c)`
(`chain_restore`), copied to chain `c`'s place in lane 0 of `B`; and the loop
over the groups (`chains_ok`), whose groups take every chain, since the table
holds each once (`pcOf_surj`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.XmssPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest)
open VG.Proof.SlhDsa (adrsOf)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr bytesAt_frame regions_scr)
open VG.Proof.SlhDsa.PPC64LE.ForsPk (wo_add wo_sub wo_and wo_xor wo_li wo_addi wo_subi wo_lsl wo_lsr wo_mov wo_mulN
  copyW wp_flatRange)

variable {p : Params}

/-- Where chain `c`'s end goes: lane 0 of `B`'s message, at `c·n`. -/
abbrev endAt (p : Params) (c : Nat) : Nat := Layout.laneB 0 + p.n + 32 + c * p.n

/-- A lane's end to its chain's place, after its chain and digit. -/
def endTail (p : Params) (k : Nat) : List Instr :=
  [Impl.SlhDsa.PPC64LE.Thash4.mov .r12 .r10] ++ Impl.SlhDsa.PPC64LE.mulN p.n .r12 .r8 ++
    ([.add .r12 .r12 .r19] : List Instr) ++
    Impl.SlhDsa.PPC64LE.copyWords .r12 (Layout.laneB 0 + (p.n + 32)) .r19 (Layout.laneA k + (p.n + 32)) (p.n / 8)

/-- Lane `k`'s end to chain `c`'s place in lane 0 of `B`, after its chain (`chainIdx`), from `t₀`. -/
theorem endRest_ok (hz : Sz p) {g k : Nat} (hk : k < 4) {t : State} {S : Addr} {D : List Nat}
    (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (hT : TblOk p D S t.mem) {t₀ : State} (o₀ : Only [.r10, .r8, .r7, .r6] t t₀)
    (c₀ : t₀.gpr .r10 = BitVec.ofNat 64 (cOf p D g k)) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep [.r6, .r7, .r8, .r10, .r11, .r12] t t' →
      Frame [⟨at' S (endAt p (cOf p D g k)), p.n⟩] t.mem t'.mem →
      bytesAt t'.mem (at' S (endAt p (cOf p D g k))) p.n = bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n →
      WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.chainDig ++ (endTail p k ++ is))) t₀ Q := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hl := hz.len
  have hcl := cOf_lt hz hT.dlt g k
  have hcn : cOf p D g k * p.n + p.n ≤ p.len * p.n := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hln : p.len * p.n ≤ 67 * 32 := Nat.mul_le_mul (by omega) hn32
  have eA : Layout.laneA k = 3216 + 128 * k := rfl
  have eB : Layout.laneB 0 = 3728 := rfl
  simp only [endTail, List.append_assoc, List.cons_append, List.nil_append]
  refine chainDig_ok hz hcl (by rw [o₀.vg .r19, h19]) c₀ (by rw [o₀.wr]; exact hw) fun t₁ o₁' _ => ?_
  have o₁ : Only [.r10, .r8, .r7, .r6, .r11] t t₁ := (o₀.vcat o₁').mono (by decide)
  have c₁ : t₁.gpr .r10 = BitVec.ofNat 64 (cOf p D g k) := by rw [o₁'.vg .r10, c₀]
  refine wo_mov (by decide) fun t₂ o₂ e₂ => ?_
  rw [c₁] at e₂
  refine wo_mulN hz.nv (r := .r12) (tmp := .r8) (by decide) e₂ fun t₃ o₃ e₃ => wo_add fun t₄ o₄ e₄ => ?_
  have O₄ : Only [.r10, .r8, .r7, .r6, .r11, .r12] t t₄ := (o₁.vcat (o₂.vcat (o₃.vcat o₄))).mono (by decide)
  have g19 : t₄.gpr .r19 = S := by rw [O₄.vg .r19, h19]
  have e12 : t₄.gpr .r12 = S + BitVec.ofNat 64 (cOf p D g k * p.n) := by
    rw [e₄, e₃, o₃.vg .r19, o₂.vg .r19, o₁.vg .r19, h19, BitVec.add_comm]
  have h8n : 8 * (p.n / 8) = p.n := by omega
  have ed : S + BitVec.ofNat 64 (cOf p D g k * p.n) + BitVec.ofNat 64 (Layout.laneB 0 + (p.n + 32)) =
      at' S (endAt p (cOf p D g k)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; simp only [endAt]; omega
  refine copyW (t := .r12) (sr := .r19) (d₂ := Layout.laneB 0 + (p.n + 32)) (d₁ := Layout.laneA k + (p.n + 32))
    (w := p.n / 8) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by rw [eA]; omega) (by rw [eB]; omega)
    (by rw [g19, O₄.rd, O₄.wr, h8n]; exact in_scr' hw (by rw [eA]; omega))
    (by rw [e12, ed, O₄.wr, h8n]; exact in_scr hw (by simp only [endAt, Layout.laneB, Layout.oB, Layout.strideB]; omega))
    (by rw [e12, ed, g19, h8n]
        exact Offset.disjoint S (by simp only [endAt, Layout.laneB, Layout.oB, Layout.strideB]; rw [eA]; omega)
          (by simp only [endAt, Layout.laneB, Layout.oB, Layout.strideB]; omega) (by rw [eA]; omega))
    (by rw [eA]; omega) (by rw [eB]; omega) fun t₅ k₅ f₅ b₅ => ?_
  rw [e12, ed, h8n, O₄.mem] at f₅
  rw [e12, ed, h8n, g19, O₄.mem, show Layout.laneA k + (p.n + 32) = Layout.laneA k + p.n + 32 by omega] at b₅
  exact K t₅ ((O₄.keep.vcat k₅).mono (by decide)) f₅ b₅

/-- Lane `k`'s end to chain `c`'s place in lane 0 of `B`. -/
theorem endCopy_ok (hz : Sz p) {g k : Nat} (hg : 4 * g < p.len) (hk : k < 4) {t : State} {S : Addr} {D : List Nat}
    (h19 : t.gpr .r19 = S) (h22 : t.gpr .r22 = BitVec.ofNat 64 (4 * g)) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (hT : TblOk p D S t.mem) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep [.r6, .r7, .r8, .r10, .r11, .r12] t t' →
      Frame [⟨at' S (endAt p (cOf p D g k)), p.n⟩] t.mem t'.mem →
      bytesAt t'.mem (at' S (endAt p (cOf p D g k))) p.n = bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n →
      WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.chainOf k ++ (endTail p k ++ is))) t Q := by
  rw [Impl.SlhDsa.PPC64LE.Verify.chainOf, List.append_assoc]
  exact chainIdx_ok hz hg hk h19 h22 hw hT fun t₀ o₀ c₀ => endRest_ok hz hk h19 hw hT o₀ c₀ K

/-- Chain `c`'s value from the signature. -/
abbrev Xc (p : Params) (σ : State) (sig : Addr) (c : Nat) : List Byte :=
  bytesAt σ.mem (sig + BitVec.ofNat 64 (c * p.n)) p.n

/-- Chain `c`'s end, `chain(sig_c, d_c, 15 - d_c)`. -/
def chainEnd (p : Params) (σ : State) (sig : Addr) (pk a : List Byte) (D : List Nat) (c : Nat) : List Byte :=
  chain p (Xc p σ sig c) (D.getD c 0) (15 - D.getD c 0) pk (adrsOf a 0 (σ.gpr .r4).toNat c 0)

theorem V_end {pk a : List Byte} (ha : a.length = 16) {idx c d t₀ : Nat} {X : List Byte} (h₀ : t₀ ≤ d) (hd : d ≤ 15) :
    V p pk a idx c d X t₀ 15 = chain p X d (15 - d) pk (adrsOf a 0 idx c 0) := by
  rw [← chain_restore p pk (adrsOf a 0 idx c 0) X h₀ hd]
  simp only [V, restoreRun, setHashAddress_adrsOf ha]

theorem mnOf_le (p : Params) (D : List Nat) (m : Mem) (S : Addr) (g : Nat) :
    ∀ j, ∀ k < j, mnOf p D m S g j ≤ digitAt m S (cOf p D g k)
  | 0, k, hk => absurd hk (by omega)
  | j + 1, k, hk => by
    simp only [mnOf]
    by_cases e : k = j
    · subst e; omega
    · have := mnOf_le p D m S g j k (by omega); omega

theorem mnOf_le15 (p : Params) (D : List Nat) (m : Mem) (S : Addr) (g : Nat) : ∀ j, mnOf p D m S g j ≤ 15
  | 0 => by simp [mnOf]
  | j + 1 => by simp only [mnOf]; have := mnOf_le15 p D m S g j; omega

/-- The table's entry `i`, the chain at place `i` in the order of the digits. -/
abbrev pcOf (p : Params) (D : List Nat) (i : Nat) : Nat := (permL p D).getD i 0

theorem pcOf_eq {D : List Nat} (hd : ∀ i < p.len, D.getD i 0 < 16) {i : Nat} (hi : i < p.len) :
    pcOf p D i = (permL p D)[i]'(by rw [permL_length hd]; exact hi) := by
  simp only [pcOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [permL_length hd]; exact hi),
    Option.getD_some]

theorem pcOf_lt {D : List Nat} (hd : ∀ i < p.len, D.getD i 0 < 16) {i : Nat} (hi : i < p.len) :
    pcOf p D i < p.len := by
  rw [pcOf_eq hd hi]; exact permL_lt _

/-- Two places of the table hold two chains. -/
theorem pcOf_inj {D : List Nat} (hd : ∀ i < p.len, D.getD i 0 < 16) {i j : Nat} (hi : i < p.len)
    (hj : j < p.len) (h : pcOf p D i = pcOf p D j) : i = j := by
  have hn : (permL p D).Nodup := (sorted_perm fun c hc => by have := hd c hc; omega).nodup_iff.mpr List.nodup_range
  rw [pcOf_eq hd hi, pcOf_eq hd hj] at h
  exact (List.Nodup.getElem_inj hn).mp h

/-- Every chain is at a place of the table. -/
theorem pcOf_surj {D : List Nat} (hd : ∀ i < p.len, D.getD i 0 < 16) {c : Nat} (hc : c < p.len) :
    ∃ i < p.len, pcOf p D i = c := by
  obtain ⟨i, hi, e⟩ := sorted_surj (len := p.len) (dg := fun c => D.getD c 0)
    (fun c hc => by have := hd c hc; omega) hc
  exact ⟨i, hi, by rw [pcOf_eq hd hi]; exact e⟩

theorem cOf_pc {D : List Nat} {g k : Nat} : cOf p D g k = pcOf p D (iOf p g k) := rfl

/-- Before group `g`: the ends of the chains at the table's places below `4g`. -/
structure GI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (g : Nat) (t : State) :
    Prop where
  xk : XK p σ S sig pk a D t
  r22 : t.gpr .r22 = BitVec.ofNat 64 (4 * g)
  ends : ∀ i < min (4 * g) p.len, bytesAt t.mem (at' S (endAt p (pcOf p D i))) p.n =
    chainEnd p σ sig pk a D (pcOf p D i)

theorem endAt_lt (hz : Sz p) {c : Nat} (hc : c < p.len) : endAt p c + p.n ≤ Layout.laneB 0 + Layout.strideB := by
  have hn32 := hz.n32
  have hl := hz.len
  have hcn : c * p.n + p.n ≤ p.len * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hln : p.len * p.n = 2 * p.n * p.n + 3 * p.n := by rw [hl, Nat.add_mul]
  have hnn : 2 * p.n * p.n + 3 * p.n ≤ 2 * 32 * 32 + 3 * 32 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn32) hn32; omega
  simp only [endAt, Layout.laneB, Layout.oB, Layout.strideB]; omega

theorem endAt_safe (hz : Sz p) {c : Nat} (hc : c < p.len) : Safe p (endAt p c) p.n :=
  .inr (.inr ⟨0, by decide, .inr ⟨by simp only [endAt]; omega, endAt_lt hz hc⟩⟩)

theorem iOf_ge {g k : Nat} (hg : 4 * g < p.len) : 4 * g ≤ iOf p g k := by simp only [iOf]; omega

theorem endAt_disj {c c' : Nat} (h : c ≠ c') :
    endAt p c + p.n ≤ endAt p c' ∨ endAt p c' + p.n ≤ endAt p c := by
  simp only [endAt]
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left; have := Nat.mul_le_mul_right p.n (show c + 1 ≤ c' by omega); rw [Nat.succ_mul] at this; omega
  · right; have := Nat.mul_le_mul_right p.n (show c' + 1 ≤ c by omega); rw [Nat.succ_mul] at this; omega

/-- Within the ends of group `g`, after `i` lanes. -/
def EP (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (g i : Nat) (u : State) : Prop :=
  XK p σ S sig pk a D u ∧ u.gpr .r22 = BitVec.ofNat 64 (4 * g) ∧
    (∀ k < 4, bytesAt u.mem (at' S (Layout.laneA k + p.n + 32)) p.n = chainEnd p σ sig pk a D (cOf p D g k)) ∧
    (∀ c < min (4 * g) p.len, bytesAt u.mem (at' S (endAt p (pcOf p D c))) p.n =
      chainEnd p σ sig pk a D (pcOf p D c)) ∧
    ∀ k < i, bytesAt u.mem (at' S (endAt p (cOf p D g k))) p.n = chainEnd p σ sig pk a D (cOf p D g k)

/-- Lane `i`'s end, after its chain (`chainIdx`), from `u₀`. -/
theorem endLaneRest_ok (hz : Sz p) {g i : Nat} (hg : 4 * g < p.len) (hi : i < 4) {σ u u₀ : State} {S sig : Addr}
    {pk a : List Byte} {D : List Nat} (hfit : (⟨S, 65536⟩ : Region) ∈ σ.wr) (hu : EP p σ S sig pk a D g i u)
    (o₀ : Only [.r10, .r8, .r7, .r6] u u₀) (c₀ : u₀.gpr .r10 = BitVec.ofNat 64 (cOf p D g i))
    {is : List Instr} {Q : State → Prop} (K : ∀ u', EP p σ S sig pk a D g (i + 1) u' → WP isa (.block is) u' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Verify.chainDig ++ (endTail p i ++ is))) u₀ Q := by
  have hn32 := hz.n32
  have hl := hz.len
  have eA : ∀ i, Layout.laneA i = 3216 + 128 * i := fun _ => rfl
  obtain ⟨xu, u22, uA, uE, uD⟩ := hu
  have hcl : ∀ k, cOf p D g k < p.len := fun k => cOf_lt hz xu.dlt g k
  refine endRest_ok hz hi xu.r19 (by rw [xu.wr]; exact hfit) xu.tb o₀ c₀ fun u' k₁ f₁ b₁ => K u' ?_
  have hW : ∀ r ∈ [(⟨at' S (endAt p (cOf p D g i)), p.n⟩ : Region)], ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l :=
    fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, _, rfl, endAt_safe hz (hcl i)⟩
  have dj : ∀ {o l : Nat}, (o + l ≤ endAt p (cOf p D g i) ∨ endAt p (cOf p D g i) + p.n ≤ o) → o + l ≤ 65536 →
      bytesAt u'.mem (at' S o) l = bytesAt u.mem (at' S o) l := fun h₁ h₂ =>
    bytesAt_frame f₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      have := endAt_lt hz (hcl i)
      simp only [Layout.laneB, Layout.oB, Layout.strideB] at this
      exact Offset.disjoint S h₁ (by omega) (by omega)) (by omega)
  have hB : ∀ c, c < p.len → endAt p c + p.n ≤ 65536 := fun c hc => by
    have := endAt_lt hz hc; simp only [Layout.laneB, Layout.oB, Layout.strideB] at this; omega
  have eB : Layout.laneB 0 = 3728 := rfl
  have hB0 : 3728 + p.n + 32 ≤ endAt p (cOf p D g i) := by simp only [endAt]; rw [eB]; omega
  refine ⟨XK.step hz xu (by decide) k₁ f₁ hW, by rw [k₁.vg .r22, u22], fun k hk => ?_, fun c hc => ?_,
    fun k hk => ?_⟩
  · rw [dj (.inl (by rw [eA]; omega)) (by rw [eA]; omega)]
    exact uA k hk
  · have hc' : c < p.len := by omega
    rw [dj (endAt_disj (show pcOf p D c ≠ cOf p D g i from fun e => by
        have := pcOf_inj xu.dlt hc' (iOf_lt hz g i) e; have := iOf_ge (p := p) (k := i) hg; omega))
      (hB _ (pcOf_lt xu.dlt hc'))]
    exact uE c hc
  · by_cases e : cOf p D g k = cOf p D g i
    · rw [e, b₁, uA i hi]
    · have hki : k < i := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
        · exact h
        · exact absurd (h ▸ rfl) e
      rw [dj (endAt_disj e) (hB _ (hcl k))]; exact uD k hki

/-- The counter after the ends of group `g`. -/
theorem endsFin_ok (hz : Sz p) {g : Nat} (hg : 4 * g < p.len) {σ u : State} {S sig : Addr} {pk a : List Byte}
    {D : List Nat} (hu : EP p σ S sig pk a D g 4 u) {Q : State → Prop}
    (K : ∀ t', GI p σ S sig pk a D (g + 1) t' →
      t'.gpr .r9 = (BitVec.ofNat 64 (4 * g + 4) - BitVec.ofNat 64 p.len) >>> 63 → Q t') :
    WP isa (.block ([.addi .r22 .r22 4, .subi .r9 .r22 p.len, .lsr .d .r9 .r9 63] : List Instr)) u Q := by
  have hn32 := hz.n32
  have hl := hz.len
  obtain ⟨xu, u22, uA, uE, uD⟩ := hu
  refine wo_addi (by decide) (by decide) fun u₁ v₁ e₁ => wo_subi (by decide) (by omega) fun u₂ v₂ e₂ =>
    wo_lsr (by decide) fun u₃ v₃ e₃ => WP.block_nil (K u₃ ⟨XK.regs hz xu (by decide)
      ((v₁.vcat (v₂.vcat v₃)).keep) (by rw [v₃.mem, v₂.mem, v₁.mem]),
      by rw [v₃.vg .r22, v₂.vg .r22, e₁, u22, show 4 * (g + 1) = 4 * g + 4 by omega, BitVec.ofNat_add],
      fun c hc => ?_⟩ ?_)
  · rw [v₃.mem, v₂.mem, v₁.mem]
    by_cases h : c < 4 * g
    · exact uE c (by omega)
    · have hk : c - 4 * g < 4 := by omega
      have e : cOf p D g (c - 4 * g) = pcOf p D c := by rw [cOf_pc]; congr 1; simp only [iOf]; omega
      have := uD (c - 4 * g) hk
      rw [e] at this; exact this
  · rw [e₃, e₂, e₁, u22, BitVec.ofNat_add]

/-- The ends of group `g`, and its counter. -/
theorem ends_ok (hz : Sz p) {g : Nat} (hg : 4 * g < p.len) {σ t : State} {S sig : Addr} {pk a : List Byte}
    {D : List Nat} (hx : XK p σ S sig pk a D t) (h22 : t.gpr .r22 = BitVec.ofNat 64 (4 * g))
    (hA : ∀ k < 4, bytesAt t.mem (at' S (Layout.laneA k + p.n + 32)) p.n = chainEnd p σ sig pk a D (cOf p D g k))
    (hE : ∀ i < min (4 * g) p.len, bytesAt t.mem (at' S (endAt p (pcOf p D i))) p.n =
      chainEnd p σ sig pk a D (pcOf p D i))
    (hfit : (⟨S, 65536⟩ : Region) ∈ t.wr) {Q : State → Prop}
    (K : ∀ t', GI p σ S sig pk a D (g + 1) t' →
      t'.gpr .r9 = (BitVec.ofNat 64 (4 * g + 4) - BitVec.ofNat 64 p.len) >>> 63 → Q t') :
    WP isa (.block ((List.range 4).flatMap (fun k => Impl.SlhDsa.PPC64LE.Verify.chainOf k ++ endTail p k) ++
      ([.addi .r22 .r22 4, .subi .r9 .r22 p.len, .lsr .d .r9 .r9 63] : List Instr))) t Q := by
  have hf : (⟨S, 65536⟩ : Region) ∈ σ.wr := by rw [← hx.wr]; exact hfit
  refine wp_flatRange (P := EP p σ S sig pk a D g) 4
    ⟨hx, h22, hA, hE, fun k hk => absurd hk (by omega)⟩ (fun i hi u is' hu k' => ?_)
    (fun u hu => endsFin_ok hz hg hu K)
  rw [Impl.SlhDsa.PPC64LE.Verify.chainOf, List.append_assoc, List.append_assoc]
  exact chainIdx_ok hz hg hi hu.1.r19 hu.2.1 (by rw [hu.1.wr]; exact hf) hu.1.tb fun u₀ o₀ c₀ =>
    endLaneRest_ok hz hg hi hf hu o₀ c₀ k'

theorem sub15_eq : ∀ j < 16, (BitVec.ofNat 64 j - BitVec.ofNat 64 15 == 0) = decide (j = 15) := by decide

theorem sub15_ne : ∀ j < 16, (BitVec.ofNat 64 j - BitVec.ofNat 64 15 != 0) = decide (j ≠ 15) := by decide

theorem endAt_aW (hz : Sz p) {c : Nat} (hc : c < p.len) {S sp : Addr}
    (hstk : (below sp t4Stack).Disjoint ⟨S, 65536⟩) :
    ∀ r ∈ aW p S sp, Region.Disjoint ⟨at' S (endAt p c), p.n⟩ r := by
  have hn32 := hz.n32
  have h₁ := endAt_lt hz hc
  have eA : ∀ i, Layout.laneA i = 3216 + 128 * i := fun _ => rfl
  have eB : Layout.laneB 0 = 3728 := rfl
  have eS : Layout.strideB = 2208 := rfl
  have eW : workUsed = 1008 := rfl
  have h₀ : 3728 ≤ endAt p c := by simp only [endAt]; rw [eB]; omega
  rw [eB, eS] at h₁
  intro r hr
  simp only [aW, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | ⟨k, hk, rfl⟩ | rfl
  · exact Offset.disjoint_base S (by rw [eW]; omega) (by omega)
  · have e₂ : Layout.strideA = 128 := rfl
    rw [e₂]
    exact Offset.disjoint S (.inr (by rw [eA]; omega)) (by omega) (by rw [eA]; omega)
  · exact (hstk.sub_right (TreeBase.sub_scr S (by omega))).symm

theorem endAt_allW (hz : Sz p) {c : Nat} (hc : c < p.len) {S : Addr} :
    ∀ r ∈ allW p S, Region.Disjoint ⟨at' S (endAt p c), p.n⟩ r := by
  have hn32 := hz.n32
  have h₁ := endAt_lt hz hc
  have eA : ∀ i, Layout.laneA i = 3216 + 128 * i := fun _ => rfl
  have eB : Layout.laneB 0 = 3728 := rfl
  have eS : Layout.strideB = 2208 := rfl
  have h₀ : 3728 ≤ endAt p c := by simp only [endAt]; rw [eB]; omega
  rw [eB, eS] at h₁
  intro r hr
  obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp hr
  rw [List.mem_range] at hk
  simp only [laneW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  all_goals exact Offset.disjoint S (.inr (by rw [eA]; omega)) (by omega) (by rw [eA]; omega)

/-- A pass of the steps' loop, at measure `m`, from step `15 - m`. -/
theorem steps_step (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code)
    {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32) {g t₀ : Nat}
    (hg : 4 * g < p.len) {tg : State} (m : Nat) (u : State)
    (hI : 1 ≤ m ∧ m + t₀ ≤ 15 ∧ SI p σ tg S sig pk a D g t₀ (15 - m) u) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.stepBody p f) u fun u' =>
      isa.eval (.nonzero .d .r9) u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → SI p σ tg S sig pk a D g t₀ 15 u') ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧
        (1 ≤ m - 1 ∧ m - 1 + t₀ ≤ 15 ∧ SI p σ tg S sig pk a D g t₀ (15 - (m - 1)) u')) := by
  obtain ⟨h1, h2, hu⟩ := hI
  refine WP.mono (step_ok hz T ht hR hidx hg (by omega : t₀ ≤ 15 - m) (by omega : 15 - m < 15) hu)
    fun u' ⟨hs, h9⟩ => ⟨?_, fun hc => ?_, fun hc => ?_⟩
  · rw [eval_nonzero, h9, sub15_ne (15 - m + 1) (by omega)]
    exact congrArg some (decide_eq_decide.mpr (by omega))
  · have : m = 1 := by simpa using hc
    rwa [show 15 - m + 1 = 15 by omega] at hs
  · have : m ≠ 1 := by simpa using hc
    exact ⟨by omega, by omega, by omega, by rwa [show 15 - (m - 1) = 15 - m + 1 by omega]⟩

/-- The steps of group `g`, from its least digit `t₀`. -/
theorem groupIte_ok (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code)
    {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32) {g t₀ : Nat}
    (hg : 4 * g < p.len) (h15 : t₀ ≤ 15) {t₃ : State}
    (v9 : t₃.gpr .r9 = BitVec.ofNat 64 t₀ - BitVec.ofNat 64 15) (S₀ : SI p σ t₃ S sig pk a D g t₀ t₀ t₃) :
    WP isa (.ite (.zero .d .r9) (.block [])
      (.loop (Impl.SlhDsa.PPC64LE.Verify.stepBody p f) (.nonzero .d .r9))) t₃
      (SI p σ t₃ S sig pk a D g t₀ 15) := by
  refine WP.ite _ (eval_zero _ _) (fun hb => ?_) (fun hb => ?_)
  · have e : t₀ = 15 := by rw [v9, sub15_eq t₀ (by omega)] at hb; exact of_decide_eq_true hb
    subst e; exact WP.block_nil S₀
  · have e : t₀ ≠ 15 := by rw [v9, sub15_eq t₀ (by omega)] at hb; exact of_decide_eq_false hb
    exact TreeBase.wpLoop (I := fun m u => 1 ≤ m ∧ m + t₀ ≤ 15 ∧ SI p σ t₃ S sig pk a D g t₀ (15 - m) u)
      (fun m => decide (m ≠ 1)) (fun m => m - 1) (steps_step hz T ht hR hidx hg) (15 - t₀)
      ⟨by omega, by omega, by rw [show 15 - (15 - t₀) = t₀ by omega]; exact S₀⟩

/-- The least of group `g`'s first `j` digits, from the digits `D`. -/
def mnD (p : Params) (D : List Nat) (g : Nat) : Nat → Nat
  | 0 => 15
  | j + 1 => min (mnD p D g j) (D.getD (cOf p D g j) 0)

theorem mnOf_eq (hz : Sz p) {m : Mem} {S : Addr} {D : List Nat} {g : Nat}
    (hdl : ∀ i < p.len, D.getD i 0 < 16)
    (hd : ∀ i < p.len, digitAt m S i = D.getD i 0) : ∀ j, mnOf p D m S g j = mnD p D g j
  | 0 => rfl
  | j + 1 => by
    simp only [mnOf, mnD, mnOf_eq hz hdl hd j, hd _ (cOf_lt hz hdl g j)]

/-- After the lanes of group `g` and `r23 ← r24`: the steps from the least digit. -/
structure PM (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (g : Nat) (t₃ : State) :
    Prop where
  h15 : mnD p D g 4 ≤ 15
  r9 : t₃.gpr .r9 = BitVec.ofNat 64 (mnD p D g 4) - BitVec.ofNat 64 15
  si : SI p σ t₃ S sig pk a D g (mnD p D g 4) (mnD p D g 4) t₃
  le : ∀ k < 4, mnD p D g 4 ≤ D.getD (cOf p D g k) 0
  ends : ∀ i < min (4 * g) p.len, bytesAt t₃.mem (at' S (endAt p (pcOf p D i))) p.n =
    chainEnd p σ sig pk a D (pcOf p D i)

/-- `r23 ← r24` and `r9 ← r24 - 15`, after the lanes. -/
theorem lanesMid_ok (hz : Sz p) {σ t t₁ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) {g : Nat}
    (hG : GI p σ S sig pk a D g t) (c₁ : CLI p D t S sig g 4 t₁) :
    WP isa (.block [Impl.SlhDsa.PPC64LE.Thash4.mov .r23 .r24, .subi .r9 .r24 15]) t₁
      (PM p σ S sig pk a D g) := by
  have hcl : ∀ k, cOf p D g k < p.len := cOf_lt hz hG.xk.dlt g
  have et₀ := mnOf_eq (g := g) hz hG.xk.dlt hG.xk.dig 4
  have X₁ : XK p σ S sig pk a D t₁ := XK.step hz hG.xk (by decide) c₁.keep c₁.frame (allW_safe hz)
  refine wo_mov (by decide) fun t₂ o₂ e₂ => wo_subi (by decide) (by decide) fun t₃ o₃ e₃ => WP.block_nil ?_
  have O3 : Only [.r23, .r9] t₁ t₃ := (o₂.vcat o₃).mono (by decide)
  have v23 : t₃.gpr .r23 = BitVec.ofNat 64 (mnD p D g 4) := by rw [o₃.vg .r23, e₂, c₁.r24, et₀]
  have v24 : t₃.gpr .r24 = BitVec.ofNat 64 (mnD p D g 4) := by rw [O3.vg .r24, c₁.r24, et₀]
  have m3 : t₃.mem = t₁.mem := O3.mem
  have X₃ : XK p σ S sig pk a D t₃ := XK.regs hz X₁ (by decide) O3.keep m3
  refine ⟨et₀ ▸ mnOf_le15 p D t.mem S g 4, by rw [e₃, o₂.vg .r24, c₁.r24, et₀], ?_,
    fun k hk => ?_, fun c hc => ?_⟩
  · refine ⟨X₃, by rw [O3.vg .r22, c₁.keep.vg .r22, hG.r22], v23, v24, fun k hk => ?_, fun k hk => ?_,
      Frame.refl _ _⟩
    · have L := c₁.lanes k hk
      rw [hG.xk.r20] at L
      rw [m3]; exact ⟨L.ty, L.kp, L.ch⟩
    · rw [m3, (c₁.lanes k hk).msg, hG.xk.sigB hz hR (cn_le (hcl k))]
      simp only [V, Nat.sub_self, List.range_zero, List.foldl_nil]
  · have hle := mnOf_le p D t.mem S g 4 k hk
    rw [et₀, hG.xk.dig _ (hcl k)] at hle
    exact hle
  · have hc' : pcOf p D c < p.len := pcOf_lt hG.xk.dlt (by omega)
    have hb := endAt_lt hz hc'
    simp only [Layout.laneB, Layout.oB, Layout.strideB] at hb
    rw [m3, bytesAt_frame c₁.frame (endAt_allW hz hc') (by omega)]
    exact hG.ends c hc

/-- What the ends of group `g` start from, after its steps. -/
theorem groupEnd_ep (hz : Sz p) {σ t₃ u : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (ha : a.length = 16)
    (hD : ∀ i < p.len, D.getD i 0 < 16) {g : Nat} (hP : PM p σ S sig pk a D g t₃)
    (hu : SI p σ t₃ S sig pk a D g (mnD p D g 4) 15 u) : EP p σ S sig pk a D g 0 u := by
  have hcl : ∀ k, cOf p D g k < p.len := fun k => cOf_lt hz hD g k
  refine ⟨hu.xk, hu.r22, fun k hk => ?_, fun c hc => ?_, fun k hk => absurd hk (by omega)⟩
  · rw [hu.msg k hk]
    exact V_end ha (hP.le k hk) (by have := hD _ (hcl k); omega)
  · have hc' : pcOf p D c < p.len := pcOf_lt hD (by omega)
    have hb := endAt_lt hz hc'
    simp only [Layout.laneB, Layout.oB, Layout.strideB] at hb
    rw [bytesAt_frame hu.frame (endAt_aW hz hc' hu.xk.stk) (by omega)]
    exact hP.ends c hc

/-- The ends of group `g`, after its steps. -/
theorem groupEnd_ok (hz : Sz p) {σ t₃ u : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (ha : a.length = 16)
    (hD : ∀ i < p.len, D.getD i 0 < 16) {g : Nat} (hg : 4 * g < p.len) (hP : PM p σ S sig pk a D g t₃)
    (hu : SI p σ t₃ S sig pk a D g (mnD p D g 4) 15 u) :
    WP isa (.block ((List.range 4).flatMap (fun k => Impl.SlhDsa.PPC64LE.Verify.chainOf k ++ endTail p k) ++
      ([.addi .r22 .r22 4, .subi .r9 .r22 p.len, .lsr .d .r9 .r9 63] : List Instr))) u fun t' =>
      GI p σ S sig pk a D (g + 1) t' ∧
        t'.gpr .r9 = (BitVec.ofNat 64 (4 * g + 4) - BitVec.ofNat 64 p.len) >>> 63 := by
  obtain ⟨hx, h22, hA, hE, -⟩ := groupEnd_ep hz ha hD hP hu
  exact ends_ok hz hg hx h22 hA hE (by rw [hx.wr]; exact regions_scr hR) fun t' h₁ h₂ => ⟨h₁, h₂⟩

/-- Group `g` of four chains. -/
theorem chainGroup_ok (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code)
    {σ t : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32) (ha : a.length = 16)
    (hD : ∀ i < p.len, D.getD i 0 < 16) {g : Nat} (hg : 4 * g < p.len) (hG : GI p σ S sig pk a D g t) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.chainGroup p f) t fun t' => GI p σ S sig pk a D (g + 1) t' ∧
      t'.gpr .r9 = (BitVec.ofNat 64 (4 * g + 4) - BitVec.ofNat 64 p.len) >>> 63 := by
  unfold Impl.SlhDsa.PPC64LE.Verify.chainGroup
  simp only [Impl.SlhDsa.PPC64LE.Shake.layout, Layout.msgOff]
  refine WP.seq ?_
  rw [← List.append_nil (Impl.SlhDsa.PPC64LE.Verify.chainLanes p)]
  refine chainLanes_ok hz hg (hG.xk.laneIn hR hidx) hG.xk.tb hG.r22 fun t₁ c₁ => WP.block_nil ?_
  refine WP.seq (WP.mono (lanesMid_ok hz hR hG c₁) fun t₃ hP => ?_)
  exact WP.seq (WP.mono (groupIte_ok hz T ht hR hidx hg hP.h15 hP.r9 hP.si) fun u hu =>
    groupEnd_ok hz hR ha hD hg hP hu)

theorem more_tab : ∀ g < 17, ∀ l ∈ ([35, 51, 67] : List Nat),
    ((BitVec.ofNat 64 (4 * g + 4) - BitVec.ofNat 64 l) >>> 63 != 0) = decide (4 * g + 4 < l) := by decide

theorem more_eq (hz : Sz p) {g : Nat} (hg : 4 * g < p.len) :
    ((BitVec.ofNat 64 (4 * g + 4) - BitVec.ofNat 64 p.len) >>> 63 != 0) = decide (4 * g + 4 < p.len) := by
  have hl := hz.len
  have hg' : g < 17 := by have := hz.n32; omega
  exact more_tab g hg' _ (by rw [hl]; rcases hz.nv with e | e | e <;> rw [e] <;> decide)

/-- The number of groups. -/
abbrev nG (p : Params) : Nat := (p.len + 3) / 4

/-- A pass of the groups' loop, at measure `m`, from group `nG - m`. -/
theorem groups_step (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code)
    {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32) (ha : a.length = 16)
    (hD : ∀ i < p.len, D.getD i 0 < 16) (m : Nat) (u : State)
    (hI : 1 ≤ m ∧ m ≤ nG p ∧ GI p σ S sig pk a D (nG p - m) u) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.chainGroup p f) u fun u' =>
      isa.eval (.nonzero .d .r9) u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → XK p σ S sig pk a D u' ∧
        ∀ c < p.len, bytesAt u'.mem (at' S (endAt p c)) p.n = chainEnd p σ sig pk a D c) ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ (1 ≤ m - 1 ∧ m - 1 ≤ nG p ∧ GI p σ S sig pk a D (nG p - (m - 1)) u')) := by
  have hl := hz.len
  have hn16 := hz.n16
  obtain ⟨h1, h2, hu⟩ := hI
  have hg : 4 * (nG p - m) < p.len := by simp only [nG]; omega
  refine WP.mono (chainGroup_ok hz T ht hR hidx ha hD hg hu) fun u' ⟨hs, h9⟩ => ⟨?_, fun hc => ?_, fun hc => ?_⟩
  · rw [eval_nonzero, h9, more_eq hz hg]
    exact congrArg some (decide_eq_decide.mpr (by simp only [nG]; omega))
  · have : m = 1 := by simpa using hc
    subst this
    rw [show nG p - 1 + 1 = nG p by omega] at hs
    refine ⟨hs.xk, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := pcOf_surj hD hc
    exact hs.ends i (by simp only [nG]; omega)
  · have : m ≠ 1 := by simpa using hc
    exact ⟨by omega, by omega, by omega, by rwa [show nG p - (m - 1) = nG p - m + 1 by omega]⟩

/-- The loop over the groups: every chain's end in lane 0 of `B`. -/
theorem chains_ok (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht : f.t4 = T.code)
    {σ t : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32) (ha : a.length = 16)
    (hD : ∀ i < p.len, D.getD i 0 < 16) (hx : XK p σ S sig pk a D t) (h22 : t.gpr .r22 = BitVec.ofNat 64 0) :
    WP isa (.loop (Impl.SlhDsa.PPC64LE.Verify.chainGroup p f) (.nonzero .d .r9)) t fun u =>
      XK p σ S sig pk a D u ∧ ∀ c < p.len, bytesAt u.mem (at' S (endAt p c)) p.n = chainEnd p σ sig pk a D c := by
  have hl := hz.len
  have hn16 := hz.n16
  exact TreeBase.wpLoop _ _ (groups_step hz T ht hR hidx ha hD) (nG p)
    ⟨by simp only [nG]; omega, Nat.le_refl _, by rw [Nat.sub_self]; exact ⟨hx, h22, fun c hc => absurd hc (by omega)⟩⟩

end VG.Proof.SlhDsa.PPC64LE.XmssPk
