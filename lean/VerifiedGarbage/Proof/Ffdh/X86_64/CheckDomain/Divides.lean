module

public import VerifiedGarbage.Impl.Ffdh.X86_64.CheckDomain
public import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Setup
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.X86_64.Bytes
import VerifiedGarbage.Proof.Bignum.X86_64.CrtChecks
import VerifiedGarbage.Proof.Ffdh.Domain
import VerifiedGarbage.Proof.Ffdh.WordPred
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Work
import VerifiedGarbage.Proof.Ffdh.X86_64.Front
import VerifiedGarbage.Proof.Ffdh.X86_64.Moves
import VerifiedGarbage.Proof.Ffdh.X86_64.R2
import VerifiedGarbage.Proof.Ffdh.X86_64.Scan
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub


/-! ### `Ffdh.X86_64.CheckDomain.Parent`, which this module and modules that import it used -/

section

/-! # FFDH domain validation on x86-64: the outer workspace -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

structure Parent (p : CdP) (s : State) : Prop where
  base : Base p s
  outer : Outer s p.B p.Z p.w
  g : word s.mem p.B (8 * sG) = off p.dp p.k
  q : word s.mem p.B (8 * sQ) = off p.dp (2 * p.k)

theorem Work.parent {p : CdP} {mi : BitVec 64} {s : State} (h : Work p mi s)
    (hd : s.gpr .rdi = p.B) : Parent p s := by
  have hk := h.base.k1
  have hk' := h.base.k2
  have ew : 8 * p.w ≤ p.k + 7 ∧ p.k ≤ 8 * p.w := by unfold CdP.w; omega_using []
  exact ⟨h.base, Outer.of_mem h.mem hd (room_k hk h.base.hZ) (by omega_using [hk, ew]) (by omega_using [hk', ew]), h.g, h.q⟩

theorem Parent.keep {p : CdP} {s t : State} {rs : List Reg} (h : Parent p s)
    (hm : t.mem = s.mem) (k : Keep rs s t) (hd : t.gpr .rdi = s.gpr .rdi) : Parent p t :=
  ⟨h.base.keep (by rw [hm]; exact InScr.refl _ _ _) k (fun _ _ => by rw [hm]),
    ⟨h.outer.scr.congr k.2.2, hd.trans h.outer.rdi, by rw [hm]; exact h.outer.hw,
      fun j hj => by rw [hm]; exact h.outer.harr j hj, h.outer.room, h.outer.w2, h.outer.w28⟩, by rw [hm]; exact h.g, by rw [hm]; exact h.q⟩

/-- Changes to outer arrays preserve its public header and the input domain. -/
theorem Parent.array {p : CdP} {s t : State} {rs : List (Nat × Nat)} {regs : List Reg}
    (h : Parent p s) (hf : Frm p.B rs s.mem t.mem)
    (hr : ∀ r ∈ rs, 256 ≤ r.1 ∧ r.1 + r.2 ≤ p.Z)
    (k : Keep regs s t) (hd : t.gpr .rdi = s.gpr .rdi) :
    Parent p t ∧ InScr p.B p.Z s.mem t.mem ∧
      (∀ i < 32, word t.mem p.B (8 * i) = word s.mem p.B (8 * i)) := by
  have hi : InScr p.B p.Z s.mem t.mem := InScr.of_frm hf (fun r he => (hr r he).2)
  have hh : ∀ i < 32, word t.mem p.B (8 * i) = word s.mem p.B (8 * i) := fun i hi =>
    hf.word_eq (fun r he => Or.inl (by have := (hr r he).1; omega_using [hi, this])) (by omega_using [hi])
  refine ⟨⟨h.base.keep hi k ?_, h.outer.of_frm hf (fun r he => by have := hr r he; omega_using [this]) k.2.2 hd, (hh _ (by decide)).trans h.g, (hh _ (by decide)).trans h.q⟩, hi, hh⟩
  intro e he
  simp only [CdP.headers, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact hh _ (by dsimp only; decide)

/-- View the outer arrays as a generic Montgomery workspace; its inverse is unused here. -/
theorem Parent.good {p : CdP} {s : State} (h : Parent p s) :
    Good s p.B p.Z p.w (word s.mem p.B (8 * sMinv)) ∧ slot p.w 8 ≤ p.Z :=
  ⟨⟨h.outer.scr, h.outer.rdi, ⟨h.outer.hw, rfl, h.outer.harr⟩⟩,
    by have := h.outer.room; unfold inner at this; omega_using [this]⟩

end VG.Proof.Ffdh.X86_64.CheckDomain

end

end

/-! ### `Ffdh.X86_64.CheckDomain.Scan`, which only this module used -/

section

/-! ### `Ffdh.X86_64.CheckDomain.Minus`, which only this module used -/

section

/-! # FFDH domain validation on x86-64: p minus one -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Rsa.X86_64.Crt (zeroArr)

theorem minus_one {p : CdP} {s : State} (h : Parent p s) (ho : p.P % 2 = 1) :
    WP isa (seqs VG.Impl.Ffdh.X86_64.Domain.CheckDomain.pMinus1) s
      (StepPost p s fun t => Parent p t ∧ wv t.mem p.B (slot p.w aX) p.w = p.P - 1 ∧
        (∀ i < 32, word t.mem p.B (8 * i) = word s.mem p.B (8 * i))) := by
  have hk := h.base.k1
  have hk' := h.base.k2
  obtain ew : 8 * p.w ≤ p.k + 7 ∧ p.k ≤ 8 * p.w := by unfold CdP.w; omega_using []
  obtain hX := slot_le (w := p.w) (show aX < 8 by decide)
  obtain hX0 := hdr_lt_slot p.w aX (show 31 < 32 by decide)
  have hZ := h.good.2
  have hn := h.outer.scr.nowrap
  obtain arrFrame : ∀ {u v : State} (hu : Parent p u),
      Outside p.B (slot p.w aX) (8 * (p.w + 2)) u.mem v.mem → Keep mmRegs u v →
      Parent p v ∧ InScr p.B p.Z u.mem v.mem ∧
        (∀ i < 32, word v.mem p.B (8 * i) = word u.mem p.B (8 * i)) := by
    intro u v hu hf k
    obtain ff : Frm p.B [(slot p.w aX, 8 * (p.w + 2))] u.mem v.mem := Frm.of_outside hf (by simp)
    exact hu.array ff (fun r he => by
      rw [List.mem_singleton.mp he]; exact ⟨by omega, by omega_using [hX, hZ]⟩) k (k.gpr (by decide))
  unfold VG.Impl.Ffdh.X86_64.Domain.CheckDomain.pMinus1
  simp only [seqs]
  refine WP.seq (WP.mono (zeroArr_ok h.good.1 hZ (by omega_using [hk, ew]) (by omega_using [hk', ew]) (show aX < 8 by decide))
    fun u₁ ⟨_, ho₁, k₁⟩ => ?_)
  obtain ⟨h₁, hi₁, hh₁⟩ := arrFrame h ho₁ k₁
  refine WP.seq (WP.mono (WP.keep [.rsi, .rcx, .rbx]
    (Q := fun u => u.gpr .rsi = p.dp ∧ u.gpr .rcx = BitVec.ofNat 64 p.k ∧
      u.gpr .rbx = off p.B (slot p.w aX) ∧ u.mem = u₁.mem)
    (by xrun [State.ea, hdr, h₁.outer.rdi, hdrOff, h₁.outer.ld (show sDom < 32 by decide),
      h₁.outer.ld (show sK < 32 by decide), h₁.outer.ld (show sArr aX < 32 by decide),
      h₁.base.hdr (sDom, p.dp) (by simp [CdP.headers]),
      h₁.base.hdr (sK, BitVec.ofNat 64 p.k) (by simp [CdP.headers]), h₁.outer.harr aX (by decide)]) rfl)
    fun u₂ ⟨⟨hsi₂, hcx₂, hbx₂, hm₂⟩, k₂⟩ => ?_)
  obtain h₂ := h₁.keep hm₂ k₂ (k₂.gpr (by decide))
  obtain hsrc := h₂.base.dom.take p.k
  refine WP.seq (WP.mono (loadBE_ok h₂.outer.scr hsi₂ hcx₂ hbx₂ h.base.plen
    (by omega_using [hk]) (by omega_using [hk']) rfl (by omega_using [ew, hX, hZ])
    (fun i hi => hsrc.rd i (by rw [h.base.plen]; exact hi))
    (fun i hi => hsrc.val i _)
    (fun i hi => Or.inr (by have := hsrc.out i (by rw [h.base.plen]; exact hi); omega_using [ew, hX, hZ, this])))
    fun u₃ ⟨hP₃, ho₃, k₃⟩ => ?_)
  obtain k₃' : Keep mmRegs u₂ u₃ := k₃.mono (by decide)
  obtain ⟨h₃, hi₃, hh₃⟩ := arrFrame h₂ (ho₃.mono (Nat.le_refl _) (by omega_using [ew])) k₃'
  obtain hbx₃ : u₃.gpr .rbx = off p.B (slot p.w aX) := (k₃.gpr (by decide)).trans hbx₂
  refine WP.mono (WP.keep [.rax]
    (Q := fun t => t.mem = u₃.mem.writeW (off p.B (slot p.w aX)) (word u₃.mem p.B (slot p.w aX) - 1))
    (by xrun [State.ea, at0, hbx₃,
      show off p.B (slot p.w aX) + BitVec.ofInt 64 0 = off p.B (slot p.w aX) from by simp,
      h₃.outer.scr.ld (show slot p.w aX + 8 ≤ p.Z by omega_using [hX, hZ]),
      h₃.outer.scr.st (show slot p.w aX + 8 ≤ p.Z by omega_using [hX, hZ])]) rfl)
    fun t ⟨hm, k⟩ => ?_
  obtain hw := writeW_outside u₃.mem p.B (d := slot p.w aX) (word u₃.mem p.B (slot p.w aX) - 1) (by omega_using [hX, hZ, hn])
  rw [← hm] at hw
  obtain kk : Keep mmRegs u₃ t := k.mono (by decide)
  obtain ⟨ht, hit, hht⟩ := arrFrame h₃ (hw.mono (Nat.le_refl _) (by omega_using [])) kk
  obtain hi : InScr p.B p.Z s.mem t.mem := hi₁.trans (by rw [hm₂] at hi₃; exact hi₃.trans hit)
  obtain hh : ∀ i < 32, word t.mem p.B (8 * i) = word s.mem p.B (8 * i) := fun i hi => by
    rw [hht i hi, hh₃ i hi, hm₂, hh₁ i hi]
  refine ⟨⟨ht, ?_, hh⟩, hi, fun i hi => hh i (by omega_using [hi]),
    keep_trans (keep_trans (keep_trans (k₁.mono (by decide)) (k₂.mono (by decide)))
      (k₃'.mono (by decide))) (kk.mono (by decide))⟩
  rw [hm, wv_dec _ _ (by omega_using [hk, ew]) (by rw [hP₃]; exact ho) (by omega_using [hX, hZ, hn]), hP₃]

end VG.Proof.Ffdh.X86_64.CheckDomain

end

end

/-! # FFDH domain validation on x86-64: significant bytes of q -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

structure Scanned (p : CdP) (s : State) : Prop where
  parent : Parent p s
  ep : word s.mem p.B (8 * sX) = p.eqp
  el : word s.mem p.B (8 * sXl) = BitVec.ofNat 64 p.nq

theorem scan_order {p : CdP} {s : State} (h : Parent p s) (hq : p.dl = 3 * p.k) :
    WP isa (seqs (scan sQ sX sXl)) s (StepPost p s (Scanned p)) := by
  obtain hl := h.base.qlen hq
  have hk := h.base.k1
  have hk' := h.base.k2
  obtain hn : p.qb ≠ [] := by intro he; simp [he] at hl; omega_using [hk, hl]
  refine WP.mono (scan_ok h.outer (show sQ < 32 by decide) h.q
    (by rw [hl]; exact h.base.hdr (sK, BitVec.ofNat 64 p.k) (by simp [CdP.headers])) hn
    (by rw [hl]; omega_using [hk']) ((h.base.dom.drop (2 * p.k)).take p.k)) fun t ⟨hep, hel, _, hf, k⟩ => ?_
  have hZ := h.good.2
  obtain hE := hdr_lt_slot p.w 8 (show sXl < 32 by decide)
  obtain hi : InScr p.B p.Z s.mem t.mem := InScr.of_frm hf (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> simp only <;> unfold sX sXl sFn at * <;> omega_using [hZ, hE])
  obtain hh : ∀ i < 32, i ≠ sX → i ≠ sXl → word t.mem p.B (8 * i) = word s.mem p.B (8 * i) :=
    fun i hi h1 h2 => hf.word_eq (fun r he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp only <;> omega_arith) (by omega_using [hi])
  obtain hb : Base p t := h.base.keep hi k (by
    intro e he
    simp only [CdP.headers, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      exact hh _ (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide))
  obtain ho : Outer t p.B p.Z p.w := h.outer.of_frm hf (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> simp only <;> unfold sX sXl sFn at * <;> omega_using [hZ, hE]) k.2.2 (k.gpr (by decide))
  refine ⟨⟨⟨hb, ho, ?_, ?_⟩, hep, ?_⟩, hi, ?_, k.mono (by decide)⟩
  · rw [hh _ (by decide) (by decide) (by decide)]; exact h.g
  · rw [hh _ (by decide) (by decide) (by decide)]; exact h.q
  · simpa only [hl] using hel
  · intro i hi
    exact hh i (by omega_using [hi]) (by unfold sX sFn; omega_using [hi]) (by unfold sXl sFn; omega_using [hi])

theorem scanned_minus {p : CdP} {s : State} (h : Scanned p s) (ho : p.P % 2 = 1) :
    WP isa (seqs VG.Impl.Ffdh.X86_64.Domain.CheckDomain.pMinus1) s
      (StepPost p s fun t => Scanned p t ∧ wv t.mem p.B (slot p.w aX) p.w = p.P - 1) :=
  WP.mono (minus_one h.parent ho) fun t ⟨⟨hp, hv, hh⟩, hi, hs, k⟩ =>
    ⟨⟨⟨hp, (hh _ (by decide)).trans h.ep, (hh _ (by decide)).trans h.el⟩, hv⟩, hi, hs, k⟩

end VG.Proof.Ffdh.X86_64.CheckDomain

end

end

/-! # FFDH domain validation on x86-64: q's reduction workspace -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

structure QWork (p : CdP) (mi : BitVec 64) (s : State) : Prop where
  base : Base p s
  ctx : SubCtx s p.B p.Z (inner p.w) p.w p.wq mi
  xv : XVals s p.B (inner p.w) p.wq mi p.Q
  ep : word s.mem p.B (8 * sX) = p.eqp
  el : word s.mem p.B (8 * sXl) = BitVec.ofNat 64 p.nq
  g : word s.mem p.B (8 * sG) = off p.dp p.k
  q : word s.mem p.B (8 * sQ) = off p.dp (2 * p.k)
  x : wv s.mem p.B (slot p.w aX) p.w = p.P - 1

theorem setup_order {p : CdP} {s : State} (h : Scanned p s) (hq : p.dl = 3 * p.k)
    (ho : p.Q % 2 = 1) (hx : wv s.mem p.B (slot p.w aX) p.w = p.P - 1) :
    WP isa (seqs (wsSetup sXl ++ ([.block [enter]] : List (Prog isa)) ++ modSetup sX sXl)) s
      (StepPost p s fun t => ∃ mi, QWork p mi t) := by
  have hb := h.parent.base
  have hO := h.parent.outer
  have hk := hb.k1
  have hk' := hb.k2
  obtain ew : 8 * p.w ≤ p.k + 7 ∧ p.k ≤ 8 * p.w := by unfold CdP.w; omega_arith
  obtain hl := hb.qlen hq
  obtain hne : p.qb ≠ [] := by intro he; simp [he] at hl; omega_arith
  obtain hld : p.ld < p.k := by have := lead_lt hne; change lead p.qb < p.k; omega_arith
  obtain hnl : p.eqb.length = p.nq := by simp only [CdP.eqb, List.length_drop, hl]
  obtain heq : Spec.Rsa.os2ip p.eqb = p.Q := os2ip_drop_lead p.qb
  obtain h2 : 2 ≤ p.wq := Nat.le_max_left _ _
  obtain hwq : p.wq ≤ p.w := by unfold CdP.wq CdP.nq wsWords; have := hO.w2; omega_arith
  have hZ := hb.hZ
  obtain hInner : slot p.w 8 ≤ inner p.w := Nat.le_refl _
  obtain h256 : 256 ≤ slot p.wq 8 := by unfold slot hdrBytes; omega_arith
  have hn := hO.scr.nowrap
  have hroom := hO.room
  obtain hX := slot_le (w := p.w) (show aX < 8 by decide)
  refine wp_seqs_append (a := wsSetup sXl ++ ([.block [enter]] : List (Prog isa))) (b := modSetup sX sXl)
    (by simp [wsSetup]) (by simp [modSetup, VG.Impl.Rsa.X86_64.Crt.loadArr])
    (WP.mono (wsSetup_ok (sl := sXl) (len := p.nq) hO (by decide) (by decide) h.el
      (by unfold CdP.nq; omega_arith) (by unfold CdP.nq; omega_arith)) fun u ⟨hc, _, _, hf, k⟩ => ?_)
  change SubCtx u p.B p.Z (inner p.w) p.w p.wq _ at hc
  obtain hh : ∀ i < 32, i ≠ sWs → word u.mem p.B (8 * i) = word s.mem p.B (8 * i) :=
    fun i hi hne => hf.word_eq (fun r he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only; unfold sWs sFn at *; omega_arith
      · simp only; have : 256 ≤ inner p.w := by simp only [inner, slot, hdrBytes]; omega_arith
        omega_arith) (by omega_arith)
  obtain hi : InScr p.B p.Z s.mem u.mem := InScr.of_frm hf (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · simp only; unfold sWs sFn; omega_arith
    · simp only; have : 136 ≤ slot p.w 8 := by unfold slot hdrBytes; omega_arith
      omega_arith)
  obtain hbu : Base p u := hb.keep hi k (by
    intro e he
    simp only [CdP.headers, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact hh _ (by dsimp only; decide) (by dsimp only; decide))
  obtain hxu : wv u.mem p.B (slot p.w aX) p.w = p.P - 1 := by
    rw [hf.wv_eq (fun r he => ?_) (by omega_arith), hx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Or.inr (hdr_lt_slot p.w aX (show sWs < 32 by decide))
    · exact Or.inl (by omega_arith)
  obtain hsrc : Src u p.B p.Z p.eqp p.eqb := ((hbu.dom.drop (2 * p.k)).take p.k).drop p.ld
  refine WP.mono (modSetup_ok hc h2 hwq hO.w28 (show sX < 32 by decide) (show sXl < 32 by decide)
    ((hh _ (by decide) (by decide)).trans h.ep)
    (by rw [hnl]; exact (hh _ (by decide) (by decide)).trans h.el) hsrc
    (by rw [hnl]; unfold CdP.nq; omega_arith)
    (by rw [hnl]; exact Nat.le_max_right _ _) (by rw [heq]; exact ho)) fun t ⟨mi, hc', hv, ff, kk⟩ => ?_
  rw [heq] at hv
  obtain hr : ∀ r ∈ [(slot p.wq aN, 8 * (p.wq + 2)), (slot p.wq aOne, 8 * (p.wq + 2)), (8 * sMinv, 8)],
      r.1 + r.2 ≤ slot p.wq 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl)
    · exact slot_le (by decide)
    · exact slot_le (by decide)
    · exact hdr_lt_slot p.wq 8 (by decide)
  obtain hL : inner p.w + slot p.wq 8 ≤ p.Z := by have := hc.hi; omega_arith
  obtain ⟨hbt, hit, hht⟩ := hbu.child hc hL ff hr kk
  obtain hx' : wv t.mem p.B (slot p.w aX) p.w = p.P - 1 := by
    rw [ff.wv_below hr (by omega_arith) (by have := hc.hi; omega_arith)
      (by omega_arith), hxu]
  refine ⟨⟨mi, ⟨hbt, hc', hv, ?_, ?_, ?_, ?_, hx'⟩⟩, hi.trans hit, ?_, keep_trans k (kk.mono (by decide))⟩
  · rw [hht _ (by decide), hh _ (by decide) (by decide)]; exact h.ep
  · rw [hht _ (by decide), hh _ (by decide) (by decide)]; exact h.el
  · rw [hht _ (by decide), hh _ (by decide) (by decide)]; exact h.parent.g
  · rw [hht _ (by decide), hh _ (by decide) (by decide)]; exact h.parent.q
  · intro i hi
    rw [hht i (by omega_arith), hh i (by omega_arith) (by unfold sWs sFn; omega_arith)]

end VG.Proof.Ffdh.X86_64.CheckDomain

end

/-! ### `Ffdh.X86_64.CheckDomain.Reduce`, which this module and modules that import it used -/

section

/-! # FFDH domain validation on x86-64: shared RSA reduction -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Rsa.X86_64.Crt (redc aXc)

/-- The Montgomery residue is zero exactly when q divides p minus one. -/
def Residue (p : CdP) (s : State) : Prop := ∃ mi, QWork p mi s ∧
  (wv s.mem (off p.B (inner p.w)) (slot p.wq aXc) p.wq = 0 ↔ (p.P - 1) % p.Q = 0)

theorem reduce_order (M : Mont) {p : CdP} {mi : BitVec 64} {s : State}
    (h : QWork p mi s) (ho : p.Q % 2 = 1) (hq : 1 < p.Q) :
    WP isa (seqs (redc M.mm aX)) s (StepPost p s (Residue p)) := by
  have hk := h.base.k1
  have hk' := h.base.k2
  have ew : 8 * p.w ≤ p.k + 7 ∧ p.k ≤ 8 * p.w := by unfold CdP.w; omega_using []
  have h2 : 2 ≤ p.wq := Nat.le_max_left _ _
  have hwq : p.wq ≤ p.w := by unfold CdP.wq CdP.nq wsWords; omega_using [hk, ew]
  refine WP.mono (redc_ok M h.ctx h.xv h2 hwq (by omega_using [hk', ew]) hq (show aX < 8 by decide))
    fun t ⟨hc, hv, hlt, he, hf, k⟩ => ?_
  rw [h.x] at he
  have hr := fun r he => (redcRanges_ok p.wq r he).2
  have hL : inner p.w + slot p.wq 8 ≤ p.Z := by have := h.ctx.hi; omega_using [this]
  obtain ⟨hb, hi, hh⟩ := h.base.child h.ctx hL hf hr k
  have h256 : 256 ≤ slot p.wq 8 := by unfold slot hdrBytes; omega_using []
  have hn := h.ctx.scr.nowrap
  have hX := slot_le (w := p.w) (show aX < 8 by decide)
  have hInner : slot p.w 8 ≤ inner p.w := Nat.le_refl _
  have hx : wv t.mem p.B (slot p.w aX) p.w = p.P - 1 :=
    (hf.wv_below hr (by omega_using [hL, hn]) (by omega_using [hL, h256, hn]) (by omega_using [hX, hInner])).trans h.x
  exact ⟨⟨mi, ⟨hb, hc, hv, (hh _ (by decide)).trans h.ep, (hh _ (by decide)).trans h.el,
    (hh _ (by decide)).trans h.g, (hh _ (by decide)).trans h.q, hx⟩, redc_zero ho hlt he⟩,
    hi, fun i hi => hh i (by omega_using [hi]), k.mono (by decide)⟩

theorem QWork.keep {p : CdP} {mi : BitVec 64} {s t : State} {rs : List Reg}
    (h : QWork p mi s) (hm : t.mem = s.mem) (k : Keep rs s t) (hd : t.gpr .rdi = s.gpr .rdi) : QWork p mi t :=
  ⟨h.base.keep (by rw [hm]; exact InScr.refl _ _ _) k (fun _ _ => by rw [hm]),
    (h.ctx.toMem.congr hm k.2.2).ctx (hd.trans h.ctx.rdi),
    ⟨by rw [hm]; exact h.xv.n, by rw [hm]; exact h.xv.inv, by rw [hm]; exact h.xv.one⟩,
    by rw [hm]; exact h.ep, by rw [hm]; exact h.el, by rw [hm]; exact h.g,
    by rw [hm]; exact h.q, by rw [hm]; exact h.x⟩

theorem residue_test {p : CdP} {s : State} (h : Residue p s) :
    WP isa (seqs (isZero aXc ++ ([.block [.alu .test .rax (.reg .rax)]] : List (Prog isa)))) s
      (StepPost p s fun t => Residue p t ∧ t.zf = some (!decide ((p.P - 1) % p.Q = 0))) := by
  obtain ⟨mi, hw, hz⟩ := h
  have hk := hw.base.k1
  have hk' := hw.base.k2
  have ew : 8 * p.w ≤ p.k + 7 ∧ p.k ≤ 8 * p.w := by unfold CdP.w; omega_using []
  have h2 : 2 ≤ p.wq := Nat.le_max_left _ _
  have hwq : p.wq ≤ p.w := by unfold CdP.wq CdP.nq wsWords; omega_using [hk, ew]
  refine wp_seqs_append (a := isZero aXc) (by simp [isZero, ltArr, cmpArr]) (by simp)
    (WP.mono (ltArr_ok hw.ctx.good (Nat.le_refl _) (by omega_using [h2]) (by omega_using [hk', ew, hwq])
      (show aXc < 8 by decide) (show aOne < 8 by decide)) fun u ⟨ha, hm, k⟩ => ?_)
  rw [hw.xv.one] at ha
  have he : (wv s.mem (off p.B (inner p.w)) (slot p.wq aXc) p.wq < 1) = ((p.P - 1) % p.Q = 0) :=
    propext (by omega_using [hz])
  have ha' : u.gpr .rax = bit ((p.P - 1) % p.Q = 0) := by simpa only [bit, he] using ha
  simp only [seqs]
  refine WP.mono (test_bit_ok ha') fun t ⟨hz', hm', kk⟩ => ?_
  have hm'' := hm'.trans hm
  have kt := keep_trans k (kk.mono (by decide))
  refine ⟨⟨⟨mi, hw.keep hm'' kt (kt.gpr (by decide)), ?_⟩, hz'⟩,
    by rw [hm'']; exact InScr.refl _ _ _, (fun _ _ => by rw [hm'']), kt.mono (by decide)⟩
  rw [hm'']; exact hz

end VG.Proof.Ffdh.X86_64.CheckDomain

end

end

/-! ### `Ffdh.X86_64.CheckDomain.SubgroupRun`, which this module and modules that import it used -/

section

/-! ### `Ffdh.X86_64.CheckDomain.Subgroup`, which this module and modules that import it used -/

section

/-! # FFDH domain validation on x86-64: generator subgroup relation -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Rsa.X86_64.Crt (leave)

structure PReady (p : CdP) (mi : BitVec 64) (s : State) : Prop where
  base : Base p s
  ctx : ModCtx s p.B p.Z (inner p.w) p.w mi p.P
  ep : word s.mem p.B (8 * sX) = p.eqp
  el : word s.mem p.B (8 * sXl) = BitVec.ofNat 64 p.nq
  g : word s.mem p.B (8 * sG) = off p.dp p.k

theorem subgroup_r2 (M : Mont) (R : R2Impl M) {p : CdP} {mi : BitVec 64} {s : State}
    (h : Work p mi s) (hd : s.gpr .rdi = off p.B (inner p.w)) (hm : p.mv = true)
    (hep : word s.mem p.B (8 * sX) = p.eqp) (hel : word s.mem p.B (8 * sXl) = BitVec.ofNat 64 p.nq) :
    WP isa (.seq (.block r2Head) R.code) s (StepPost p s (PReady p mi)) := by
  have hc := h.mem.ctx hd
  refine WP.mono (r2_ctx M R hc h.xv hm h.base.k1 h.base.k2 h.base.hZ) fun t ⟨hc', hf, k⟩ => ?_
  change Frm (off p.B (inner p.w)) (r2Ranges p.w) s.mem t.mem at hf
  have hr : ∀ r ∈ r2Ranges p.w, r.1 + r.2 ≤ slot p.w 8 + tabBytes p.w 32 :=
    fun r he => by have := r2Ranges_le p.w r he; omega_using [this]
  have hwide : inner p.w + (slot p.w 8 + tabBytes p.w 32) ≤ p.Z := by
    have hw : inner p.w + slot p.w 8 + tabBytes p.w 32 ≤ p.Z := hc'.wide
    omega_using [hw]
  obtain ⟨hb, hi, hh⟩ := h.base.child (wx := p.w) (mi := mi) (rs := r2Ranges p.w) (L := slot p.w 8 + tabBytes p.w 32) hc hwide hf hr k
  exact ⟨⟨hb, hc', (hh _ (by decide)).trans hep, (hh _ (by decide)).trans hel,
    (hh _ (by decide)).trans h.g⟩, hi, fun i hi => hh i (by omega_using [hi]), k.mono (by decide)⟩

theorem subgroup_power (M : Mont) (E : CrtExpL M) {p : CdP} {mi : BitVec 64} {s : State}
    (h : PReady p mi s) (hq : p.dl = 3 * p.k) :
    WP isa (seqs (pow M.mm E.code sG sK sX sXl)) s (StepPost p s fun t =>
      PReady p mi t ∧ wv t.mem (off p.B (inner p.w)) (slot p.w aY) p.w = p.G ^ p.Q % p.P) := by
  have hb := h.base
  have hk := hb.k1
  have hk' := hb.k2
  have hl := hb.qlen hq
  have hne : p.qb ≠ [] := by intro he; simp [he] at hl; omega_using [hk, hl]
  have hld : p.ld < p.k := by have := lead_lt hne; change lead p.qb < p.k; omega_using [hl, this]
  have hnl : p.eqb.length = p.nq := by simp only [CdP.eqb, List.length_drop, hl]
  have heq : Spec.Rsa.os2ip p.eqb = p.Q := os2ip_drop_lead p.qb
  refine WP.mono (pow_ok M E h.ctx (bp := sG) (bl := sK) (ep := sX) (el := sXl)
    (pb := off p.dp p.k) (pe := p.eqp) (bb := p.gb) (eb := p.eqb)
    (by decide) (by decide) (by decide) (by decide) h.g
    (by rw [hb.glen]; exact hb.hdr (sK, BitVec.ofNat 64 p.k) (by simp [CdP.headers]))
    ((hb.dom.drop p.k).take p.k) (by rw [hb.glen]; omega_using [hk]) (by rw [hb.glen]) h.ep
    (by rw [hnl]; exact h.el) (((hb.dom.drop (2 * p.k)).take p.k).drop p.ld)
    (by rw [hnl]; unfold CdP.nq; omega_using [hld]) (by rw [hnl]; unfold CdP.nq; omega_using [hk']))
    fun t ⟨hc, hy, hf, k⟩ => ?_
  change Frm (off p.B (inner p.w)) (powRanges p.w) s.mem t.mem at hf
  have hr := fun r he => (powRanges_ok p.w r he).2
  have hwide : inner p.w + (slot p.w 8 + tabBytes p.w 32) ≤ p.Z := by
    have hw := h.ctx.wide
    omega_using [hw]
  obtain ⟨hb', hi, hh⟩ := hb.child (wx := p.w) (mi := mi) (rs := powRanges p.w) (L := slot p.w 8 + tabBytes p.w 32) h.ctx.sub hwide hf hr k
  rw [heq] at hy
  exact ⟨⟨⟨hb', hc, (hh _ (by decide)).trans h.ep, (hh _ (by decide)).trans h.el,
    (hh _ (by decide)).trans h.g⟩, hy⟩, hi, fun i hi => hh i (by omega_using [hi]), k.mono (by decide)⟩

theorem subgroup_finish {p : CdP} {mi : BitVec 64} {s : State}
    (h : PReady p mi s) (hy : wv s.mem (off p.B (inner p.w)) (slot p.w aY) p.w = p.G ^ p.Q % p.P) :
    WP isa (seqs (isOne aY ++ ([.block [leave]] : List (Prog isa)))) s (StepPost p s fun t =>
      t.gpr .rdi = p.B ∧ t.gpr .rax = bit (p.G ^ p.Q % p.P = 1)) := by
  refine wp_seqs_append (a := isOne aY) (by simp [isOne, eqArr]) (by simp)
    (WP.mono (eqArr_ok h.ctx.sub.good (Nat.le_refl _) (by have := h.ctx.w2; omega_using [this]) (by have := h.ctx.w28; omega_using [this])
      (show aY < 8 by decide) (show aOne < 8 by decide)) fun u ⟨ha, hm, k⟩ => ?_)
  rw [hy, h.ctx.xv.one] at ha
  have hc := (h.ctx.sub.toMem.congr hm k.2.2).ctx ((k.gpr (by decide)).trans h.ctx.sub.rdi)
  simp only [seqs]
  refine WP.mono (leave_ok hc) fun t ⟨hd, hm', kk⟩ => ?_
  exact ⟨⟨hd, (kk.gpr (by decide)).trans ha⟩, by rw [hm', hm]; exact InScr.refl _ _ _,
    (fun _ _ => by rw [hm', hm]), keep_trans (k.mono (by decide)) (kk.mono (by decide))⟩

end VG.Proof.Ffdh.X86_64.CheckDomain

end

end

/-! ### `Ffdh.X86_64.CheckDomain.Reset`, which only this module used -/

section

/-! # FFDH domain validation on x86-64: restore the p workspace -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

theorem reset_p {p : CdP} {s : State} (h : Parent p s) (hm : p.mv = true) :
    WP isa (seqs pSetup) s fun t => ∃ mi, Work p mi t ∧ t.gpr .rdi = off p.B (inner p.w) ∧
      InScr p.B p.Z s.mem t.mem ∧ (∀ i < 32, i ≠ sWs → word t.mem p.B (8 * i) = word s.mem p.B (8 * i)) ∧
      Keep (.rdi :: mmRegs) s t := by
  have hb := h.base
  have hk := hb.k1
  have hk' := hb.k2
  have ew : 8 * p.w ≤ p.k + 7 ∧ p.k ≤ 8 * p.w := by unfold CdP.w; omega_using []
  have hn := h.outer.scr.nowrap
  have hroom := h.outer.room
  have hZ := hb.hZ
  have h256 : 256 ≤ inner p.w := by simp only [inner, slot, hdrBytes]; omega_using []
  have h136 : 136 ≤ slot p.w 8 := by unfold slot hdrBytes; omega_using []
  have eW : wsWords p.k = p.w := wsWords_k (by omega_using [hk])
  unfold pSetup
  refine wp_seqs_append (a := wsSetup sK ++ ([.block [enter]] : List (Prog isa))) (b := modSetup sDom sK)
    (by simp [wsSetup]) (by simp [modSetup, VG.Impl.Rsa.X86_64.Crt.loadArr])
    (WP.mono (wsSetup_ok (sl := sK) (len := p.k) h.outer (by decide) (by decide)
      (hb.hdr (sK, BitVec.ofNat 64 p.k) (by simp [CdP.headers])) (by omega_using [hk]) (by omega_using [ew]))
      fun u ⟨hc, _, hWs, hf, k⟩ => ?_)
  rw [eW] at hc
  have hh : ∀ i < 32, i ≠ sWs → word u.mem p.B (8 * i) = word s.mem p.B (8 * i) :=
    fun i hi hne => hf.word_eq (fun r he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp only <;> unfold sWs sFn at * <;> omega_arith) (by omega_using [hi])
  have hi : InScr p.B p.Z s.mem u.mem := InScr.of_frm hf (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> simp only <;> unfold sWs sFn at * <;> omega_arith)
  have hbu : Base p u := hb.keep hi k (by
    intro e he
    simp only [CdP.headers, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact hh _ (by dsimp only; decide) (by dsimp only; decide))
  refine WP.mono (modSetup_ok hc (by omega_using [hk, ew]) (Nat.le_refl _) (by omega_using [hk', ew])
    (show sDom < 32 by decide) (show sK < 32 by decide)
    (hbu.hdr (sDom, p.dp) (by simp [CdP.headers]))
    (by rw [hbu.plen]; exact hbu.hdr (sK, BitVec.ofNat 64 p.k) (by simp [CdP.headers]))
    (hbu.dom.take p.k) (by rw [hbu.plen]; omega_using [hk]) (by rw [hbu.plen])
    (valid_facts hm hk).1) fun t ⟨mi, hc', hv, ff, kk⟩ => ?_
  have hr : ∀ r ∈ [(slot p.w aN, 8 * (p.w + 2)), (slot p.w aOne, 8 * (p.w + 2)), (8 * sMinv, 8)],
      r.1 + r.2 ≤ slot p.w 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl)
    · exact slot_le (by decide)
    · exact slot_le (by decide)
    · exact hdr_lt_slot p.w 8 (by decide)
  obtain ⟨hbt, hit, hht⟩ := hbu.child hc (L := slot p.w 8) (by omega_using [hroom]) ff hr kk
  refine ⟨mi, ⟨hbt, hc'.toMem, hv, ?_, ?_, ?_⟩, hc'.rdi, hi.trans hit, ?_, keep_trans k (kk.mono (by decide))⟩
  · rw [hht _ (by decide)]; exact hWs
  · rw [hht _ (by decide), hh _ (by decide) (by decide)]; exact h.g
  · rw [hht _ (by decide), hh _ (by decide) (by decide)]; exact h.q
  · intro i hi hne
    rw [hht i hi, hh i hi hne]

end VG.Proof.Ffdh.X86_64.CheckDomain

end

end

/-! # FFDH domain validation on x86-64: the complete subgroup check -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Rsa.X86_64.Crt (leave)

theorem order_leave {p : CdP} {mi : BitVec 64} {s : State} (h : QWork p mi s) :
    WP isa (.block [leave]) s (StepPost p s (Scanned p)) := by
  have hk := h.base.k1
  have hk' := h.base.k2
  have ew : 8 * p.w ≤ p.k + 7 ∧ p.k ≤ 8 * p.w := by unfold CdP.w; omega_using []
  refine WP.mono (leave_ok h.ctx) fun t ⟨hd, hm, k⟩ => ?_
  have hb := h.base.keep (by rw [hm]; exact InScr.refl _ _ _) k (fun _ _ => by rw [hm])
  have hc := h.ctx.toMem.congr hm k.2.2
  have ho := Outer.of_mem hc hd (room_k hk h.base.hZ) (by omega_using [hk, ew]) (by omega_using [hk', ew])
  exact ⟨⟨⟨hb, ho, by rw [hm]; exact h.g, by rw [hm]; exact h.q⟩,
      by rw [hm]; exact h.ep, by rw [hm]; exact h.el⟩,
    by rw [hm]; exact InScr.refl _ _ _, (fun _ _ => by rw [hm]), k.mono (by decide)⟩

theorem scanned_reset {p : CdP} {s : State} (h : Scanned p s) (hm : p.mv = true) :
    WP isa (seqs pSetup) s (StepPost p s fun t => ∃ mi, Work p mi t ∧
      t.gpr .rdi = off p.B (inner p.w) ∧ word t.mem p.B (8 * sX) = p.eqp ∧
      word t.mem p.B (8 * sXl) = BitVec.ofNat 64 p.nq) :=
  WP.mono (reset_p h.parent hm) fun t ⟨mi, hw, hd, hi, hh, k⟩ =>
    ⟨⟨mi, hw, hd, (hh _ (by decide) (by decide)).trans h.ep,
      (hh _ (by decide) (by decide)).trans h.el⟩, hi,
      (fun i hi => hh i (by omega_using [hi]) (by unfold sWs sFn; omega_using [hi])), k⟩

private theorem subgroup_eq (M : Mont) (E : CrtExpL M) (R : R2Impl M) :
    VG.Impl.Ffdh.X86_64.Domain.CheckDomain.subgroup M.mm E.code (.seq (.block r2Head) R.code) =
      .block [leave] :: (pSetup ++ (.seq (.block r2Head) R.code ::
        (pow M.mm E.code sG sK sX sXl ++ (isOne aY ++ ([.block [leave]] : List (Prog isa)))))) := by
  simp only [VG.Impl.Ffdh.X86_64.Domain.CheckDomain.subgroup, List.append_assoc, List.cons_append, List.nil_append]

theorem subgroup_ok (M : Mont) (E : CrtExpL M) (R : R2Impl M) {p : CdP} {mi : BitVec 64} {s : State}
    (h : QWork p mi s) (hm : p.mv = true) (hq : p.dl = 3 * p.k) :
    WP isa (seqs (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.subgroup M.mm E.code (.seq (.block r2Head) R.code))) s
      (StepPost p s fun t => t.gpr .rdi = p.B ∧ t.gpr .rax = bit (p.G ^ p.Q % p.P = 1)) := by
  rw [subgroup_eq]
  refine wp_seqs_cons (by simp [pSetup]) (WP.mono (order_leave h) fun u₁ S₁ => ?_)
  refine wp_seqs_append (a := pSetup) (by simp [pSetup]) (by simp)
    (WP.mono (scanned_reset S₁.1 hm) fun u₂ S₂ => ?_)
  obtain ⟨mi', hw₂, hd₂, hep₂, hel₂⟩ := S₂.1
  refine wp_seqs_cons (by simp [pow])
    (WP.mono (subgroup_r2 M R hw₂ hd₂ hm hep₂ hel₂) fun u₃ S₃ => ?_)
  refine wp_seqs_append (a := pow M.mm E.code sG sK sX sXl) (by simp [pow]) (by simp [isOne, eqArr])
    (WP.mono (subgroup_power M E S₃.1 hq) fun u₄ S₄ => ?_)
  exact WP.mono (subgroup_finish S₄.1.1 S₄.1.2) fun _ S₅ => (((S₁.trans S₂).trans S₃).trans S₄).trans S₅

end VG.Proof.Ffdh.X86_64.CheckDomain

end

end

/-! # FFDH domain validation on x86-64: divisibility and subgroup membership -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Rsa.X86_64.Crt (leave redc aXc)

theorem ret_inner {s : State} {B : Addr} {Z o w wx : Nat} {mi : BitVec 64} {r : Nat}
    (hc : SubCtx s B Z o w wx mi) (hr : r < 2 ^ 32) : WP isa (retInner r) s fun t =>
      t.gpr .rdi = B ∧ t.gpr .rax = BitVec.ofNat 64 r ∧ t.mem = s.mem ∧ Keep [.rdi, .rax] s t := by
  unfold retInner
  refine WP.seq (WP.mono (leave_ok hc) fun u ⟨hd, hm, k⟩ => ?_)
  exact WP.mono (ret_ok u hr) fun t ⟨ha, hm', kk⟩ =>
    ⟨(kk.gpr (by decide)).trans hd, ha, hm'.trans hm, (k.trans kk).mono (by decide)⟩

theorem prime_leave {p : CdP} {mi : BitVec 64} {s : State} (h : Work p mi s)
    (hd : s.gpr .rdi = off p.B (inner p.w)) :
    WP isa (.block [leave]) s (StepPost p s (Parent p)) :=
  WP.mono (leave_ok (h.mem.ctx hd)) fun t ⟨hd', hm, k⟩ =>
    ⟨(h.keep hm k).parent hd', by rw [hm]; exact InScr.refl _ _ _,
      (fun _ _ => by rw [hm]), k.mono (by decide)⟩

private theorem divides_eq (M : Mont) (E : CrtExpL M) (R : R2Impl M) :
    VG.Impl.Ffdh.X86_64.Domain.CheckDomain.divides M.mm E.code (.seq (.block r2Head) R.code) =
      .block [leave] :: (scan sQ sX sXl ++ (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.pMinus1 ++
        ((wsSetup sXl ++ ([.block [enter]] : List (Prog isa)) ++ modSetup sX sXl) ++
          (redc M.mm aX ++ ((isZero aXc ++ ([.block [.alu .test .rax (.reg .rax)]] : List (Prog isa))) ++
            ([.ite .e (retInner 0) (seqs (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.subgroup M.mm E.code (.seq (.block r2Head) R.code)))] : List (Prog isa))))))) := by
  simp only [VG.Impl.Ffdh.X86_64.Domain.CheckDomain.divides, List.append_assoc, List.cons_append, List.nil_append]

theorem divides_ok (M : Mont) (E : CrtExpL M) (R : R2Impl M) {p : CdP} {mi : BitVec 64} {s : State}
    (h : Work p mi s) (hd : s.gpr .rdi = off p.B (inner p.w)) (hm : p.mv = true)
    (hq : p.dl = 3 * p.k) (ho : p.Q % 2 = 1) (hQ : 1 < p.Q) :
    WP isa (seqs (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.divides M.mm E.code (.seq (.block r2Head) R.code))) s
      (StepPost p s fun t => t.gpr .rdi = p.B ∧
        t.gpr .rax = bit ((p.P - 1) % p.Q = 0 ∧ p.G ^ p.Q % p.P = 1)) := by
  rw [divides_eq]
  refine wp_seqs_cons (by simp [scan]) (WP.mono (prime_leave h hd) fun u₁ S₁ => ?_)
  refine wp_seqs_append (a := scan sQ sX sXl) (by simp [scan]) (by simp [VG.Impl.Ffdh.X86_64.Domain.CheckDomain.pMinus1])
    (WP.mono (scan_order S₁.1 hq) fun u₂ S₂ => ?_)
  refine wp_seqs_append (a := VG.Impl.Ffdh.X86_64.Domain.CheckDomain.pMinus1)
    (by simp [VG.Impl.Ffdh.X86_64.Domain.CheckDomain.pMinus1]) (by simp [wsSetup])
    (WP.mono (scanned_minus S₂.1 (valid_facts hm h.base.k1).1) fun u₃ S₃ => ?_)
  refine wp_seqs_append (a := wsSetup sXl ++ ([.block [enter]] : List (Prog isa)) ++ modSetup sX sXl)
    (b := redc M.mm aX ++ ((isZero aXc ++ ([.block [.alu .test .rax (.reg .rax)]] : List (Prog isa))) ++ ([.ite .e (retInner 0) (seqs (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.subgroup M.mm E.code (.seq (.block r2Head) R.code)))] : List (Prog isa))))
    (by simp [wsSetup]) (by simp [redc])
    (WP.mono (setup_order S₃.1.1 hq ho S₃.1.2) fun u₄ S₄ => ?_)
  obtain ⟨mi', hw₄⟩ := S₄.1
  refine wp_seqs_append (a := redc M.mm aX) (by simp [redc]) (by simp [isZero, ltArr, cmpArr])
    (WP.mono (reduce_order M hw₄ ho hQ) fun u₅ S₅ => ?_)
  refine wp_seqs_append (a := isZero aXc ++ ([.block [.alu .test .rax (.reg .rax)]] : List (Prog isa)))
    (b := ([.ite .e (retInner 0) (seqs (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.subgroup M.mm E.code (.seq (.block r2Head) R.code)))] : List (Prog isa)))
    (by simp [isZero, ltArr, cmpArr]) (by simp)
    (WP.mono (residue_test S₅.1) fun u₆ S₆ => ?_)
  have H := ((((S₁.trans S₂).trans S₃).trans S₄).trans S₅).trans S₆
  obtain ⟨⟨mi₆, hw₆, _⟩, hz₆⟩ := S₆.1
  simp only [seqs]
  refine WP.ite (!decide ((p.P - 1) % p.Q = 0)) (by simp [eval, hz₆]) (fun hn => ?_) (fun hy => ?_)
  · have hn' : ¬(p.P - 1) % p.Q = 0 := by simpa using hn
    refine WP.mono (ret_inner hw₆.ctx (r := 0) (by decide)) fun t ⟨hdi, ha, hmem, k⟩ => ?_
    exact ⟨⟨hdi, by simpa [bit, hn'] using ha⟩, by rw [hmem]; exact H.2.1,
      (fun i hi => by rw [hmem]; exact H.2.2.1 i hi), keep_trans H.2.2.2 (k.mono (by decide))⟩
  · have hy' : (p.P - 1) % p.Q = 0 := by simpa using hy
    exact WP.mono (subgroup_ok M E R hw₆ hm hq) fun t S₇ =>
      ⟨⟨S₇.1.1, by simpa only [hy', true_and] using S₇.1.2⟩, (H.trans S₇).2⟩

end VG.Proof.Ffdh.X86_64.CheckDomain
