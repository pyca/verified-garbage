module

public import VerifiedGarbage.Impl.Ffdh.X86_64.CheckDomain
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTDefs
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtExpL
public import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Contract
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.OptionalCT
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Safety
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Setup
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Start
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Spec.Ffdh.Contract
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.X86_64.CTMain
import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTExp
import VerifiedGarbage.Proof.Bignum.X86_64.Template
import VerifiedGarbage.Proof.Ffdh.Domain
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Divides
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Work
import VerifiedGarbage.Proof.Ffdh.X86_64.Exit
import VerifiedGarbage.Proof.Ffdh.X86_64.FrontCT
import VerifiedGarbage.Proof.Ffdh.X86_64.Moves
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.RsaKeyGen.Hdr
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Bignum.X86_64.CTMain
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTExp
meta import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
meta import VerifiedGarbage.Proof.Bignum.X86_64.Template
meta import VerifiedGarbage.Proof.Ffdh.X86_64.FrontCT
meta import VerifiedGarbage.Proof.Ffdh.X86_64.Moves
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.RsaKeyGen.Hdr
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified

/-! ### `Ffdh.X86_64.CheckDomain.Main`, which only this module used -/

section

/-! # FFDH domain validation on x86-64: the main computation -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/X86_64/CheckDomain/WithQ.lean`, which only this module imported.
section

/-! # FFDH domain validation on x86-64: the optional subgroup order -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

private theorem bit_and_left {P Q : Prop} [Decidable P] [Decidable Q] (hp : P) : bit Q = bit (P ∧ Q) := by
  by_cases hq : Q <;> simp [bit, hp, hq]

abbrev CdP.relation (p : CdP) : Prop := p.qr ∧ (p.P - 1) % p.Q = 0 ∧ p.G ^ p.Q % p.P = 1

private theorem withQ_eq (M : Mont) (E : CrtExpL M) (R : R2Impl M) :
    VG.Impl.Ffdh.X86_64.Domain.CheckDomain.withQ M.mm E.code (.seq (.block r2Head) R.code) =
      .block [enter] :: (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.qRange ++
        ([.ite .e (retInner 0) (seqs (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.divides M.mm E.code (.seq (.block r2Head) R.code)))] : List (Prog isa))) := by
  simp only [VG.Impl.Ffdh.X86_64.Domain.CheckDomain.withQ, List.cons_append, List.nil_append]

theorem withQ_ok (M : Mont) (E : CrtExpL M) (R : R2Impl M) {p : CdP} {mi : BitVec 64} {s : State}
    (h : Work p mi s) (hd : s.gpr .rdi = p.B) (hm : p.mv = true) (hq : p.dl = 3 * p.k) :
    WP isa (seqs (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.withQ M.mm E.code (.seq (.block r2Head) R.code))) s
      (StepPost p s fun t => t.gpr .rdi = p.B ∧ t.gpr .rax = bit p.relation) := by
  rw [withQ_eq]
  refine wp_seqs_cons (by simp [VG.Impl.Ffdh.X86_64.Domain.CheckDomain.qRange, VG.Impl.Rsa.X86_64.Crt.loadArr])
    (WP.mono (h.enter hd) fun u ⟨hw, hdi, hm', k⟩ => ?_)
  have S₁ : StepPost p s (fun _ => True) u := ⟨trivial, by rw [hm']; exact InScr.refl _ _ _,
    (fun _ _ => by rw [hm']), k.mono (by decide)⟩
  refine wp_seqs_append (a := VG.Impl.Ffdh.X86_64.Domain.CheckDomain.qRange)
    (by simp [VG.Impl.Ffdh.X86_64.Domain.CheckDomain.qRange, VG.Impl.Rsa.X86_64.Crt.loadArr]) (by simp)
    (WP.mono (order_range hw hdi hq) fun v S₂ => ?_)
  have H := S₁.trans S₂
  obtain ⟨hw', hd', hz⟩ := S₂.1
  simp only [seqs]
  refine WP.ite (!decide p.qr) (by simp [eval, hz]) (fun hn => ?_) (fun hy => ?_)
  · have hn' : ¬p.qr := of_decide_eq_false (by simpa only [Bool.not_eq_true'] using hn)
    refine WP.mono (ret_inner (hw'.mem.ctx hd') (r := 0) (by decide)) fun t ⟨hdi, ha, hmem, kk⟩ => ?_
    exact ⟨⟨hdi, by simpa [bit, CdP.relation, hn'] using ha⟩, by rw [hmem]; exact H.2.1,
      (fun i hi => by rw [hmem]; exact H.2.2.1 i hi), keep_trans H.2.2.2 (kk.mono (by decide))⟩
  · have hy' : p.qr := of_decide_eq_true (by simpa only [Bool.not_eq_false'] using hy)
    exact WP.mono (divides_ok M E R hw' hd' hm hq hy'.1 hy'.2.1) fun t S₃ =>
      ⟨⟨S₃.1.1, S₃.1.2.trans (bit_and_left hy')⟩, (H.trans S₃).2⟩

end VG.Proof.Ffdh.X86_64.CheckDomain
end

end

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Rsa.X86_64.Crt (leave loadArr)

private theorem bit_true {P : Prop} [Decidable P] (hp : P) : bit P = 1 := by
  simp only [bit, ite_eq_left hp]

abbrev CdP.accept (p : CdP) : Prop := p.gr ∧ (p.dl = 2 * p.k ∨ p.relation)

private theorem main_eq (M : Mont) (E : CrtExpL M) (R : R2Impl M) :
    VG.Impl.Ffdh.X86_64.Domain.CheckDomain.main M.mm E.code (.seq (.block r2Head) R.code) =
      seqs ((([.block VG.Impl.Rsa.X86_64.head] : List (Prog isa)) ++ pSetup) ++ (loadArr aXm sG sK ++
        (rangeTest aXm ++ ([.ite .e (retInner 0) (.seq (.block (leave :: qTest))
          (.ite .e (ret 1) (seqs (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.withQ M.mm E.code (.seq (.block r2Head) R.code)))))] : List (Prog isa))))) := by
  simp only [VG.Impl.Ffdh.X86_64.Domain.CheckDomain.main, List.append_assoc]

theorem main_ok (M : Mont) (E : CrtExpL M) (R : R2Impl M) {p : CdP} {s : State}
    (h : Base p s) (hd : s.gpr .rdi = p.B) (hG : word s.mem p.B (8 * sG) = off p.dp p.k)
    (hQ : word s.mem p.B (8 * sQ) = off p.dp (2 * p.k)) (hm : p.mv = true) :
    WP isa (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.main M.mm E.code (.seq (.block r2Head) R.code)) s
      (StepPost p s fun t => t.gpr .rdi = p.B ∧ t.gpr .rax = bit p.accept) := by
  rw [main_eq]
  refine wp_seqs_append (a := ([.block VG.Impl.Rsa.X86_64.head] : List (Prog isa)) ++ pSetup)
    (b := loadArr aXm sG sK ++ (rangeTest aXm ++ ([.ite .e (retInner 0) (.seq (.block (leave :: qTest))
      (.ite .e (ret 1) (seqs (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.withQ M.mm E.code (.seq (.block r2Head) R.code)))))] : List (Prog isa))))
    (by simp) (by simp [loadArr])
    (WP.mono (setup_work h hd hG hQ hm) fun u₁ S₁ => ?_)
  obtain ⟨mi, hw₁, hd₁⟩ := S₁.1
  refine wp_seqs_append (a := loadArr aXm sG sK) (by simp [loadArr]) (by simp [rangeTest])
    (WP.mono (load_generator hw₁ hd₁) fun u₂ S₂ => ?_)
  refine wp_seqs_append (a := rangeTest aXm) (by simp [rangeTest, range, gt1, ltArr, cmpArr]) (by simp)
    (WP.mono (generator_range S₂.1.1 S₂.1.2.1 S₂.1.2.2) fun u₃ S₃ => ?_)
  have H := (S₁.trans S₂).trans S₃
  obtain ⟨hw₃, hd₃, hz₃⟩ := S₃.1
  simp only [seqs]
  refine WP.ite (!decide p.gr) (by simp [eval, hz₃]) (fun hn => ?_) (fun hy => ?_)
  · have hn' : ¬p.gr := of_decide_eq_false (by simpa only [Bool.not_eq_true'] using hn)
    exact WP.mono (ret_inner (hw₃.mem.ctx hd₃) (r := 0) (by decide)) fun t ⟨hdi, ha, hmem, k⟩ =>
      ⟨⟨hdi, by simpa [bit, CdP.accept, hn'] using ha⟩, by rw [hmem]; exact H.2.1,
        (fun i hi => by rw [hmem]; exact H.2.2.1 i hi), keep_trans H.2.2.2 (k.mono (by decide))⟩
  · have hy' : p.gr := of_decide_eq_true (by simpa only [Bool.not_eq_false'] using hy)
    have hb₃ := hw₃.base
    have hk := hb₃.k1
    have hk' := hb₃.k2
    have hdl := hb₃.dl
    refine WP.seq (WP.mono (leaveQ_ok (hw₃.mem.ctx hd₃)
      (hb₃.hdr (sDomLen, BitVec.ofNat 64 p.dl) (by simp [CdP.headers]))
      (hb₃.hdr (sK, BitVec.ofNat 64 p.k) (by simp [CdP.headers]))
      (by rcases hdl with h | h <;> omega_using [h]) (by rcases hdl with h | h <;> omega_using [hk', h]))
      fun u₄ ⟨hd₄, _, hz₄, hm₄, k₄⟩ => ?_)
    have hw₄ := hw₃.keep hm₄ k₄
    have H₄ : StepPost p s (fun _ => True) u₄ := ⟨trivial,
      by rw [hm₄]; exact H.2.1, (fun i hi => by rw [hm₄]; exact H.2.2.1 i hi),
      keep_trans H.2.2.2 (k₄.mono (by decide))⟩
    refine WP.ite (decide (p.dl = 2 * p.k)) (by simp [eval, hz₄]) (fun hq => ?_) (fun hq => ?_)
    · have hq' := of_decide_eq_true hq
      exact WP.mono (ret_ok u₄ (r := 1) (by decide)) fun t ⟨ha, hm', k⟩ =>
        ⟨⟨(k.gpr (by decide)).trans hd₄, ha.trans (bit_true (show p.accept from ⟨hy', Or.inl hq'⟩)).symm⟩,
          by rw [hm']; exact H₄.2.1,
          (fun i hi => by rw [hm']; exact H₄.2.2.1 i hi), keep_trans H₄.2.2.2 (k.mono (by decide))⟩
    · have hn' := of_decide_eq_false hq
      have hq' : p.dl = 3 * p.k := by rcases hdl with h | h <;> omega_arith
      refine WP.mono (withQ_ok M E R hw₄ hd₄ hm hq') fun t S₅ => ?_
      have he : p.relation = p.accept := propext (by simp only [CdP.accept]; grind)
      exact ⟨⟨S₅.1.1, by simpa only [bit, he] using S₅.1.2⟩, (H₄.trans S₅).2⟩

end VG.Proof.Ffdh.X86_64.CheckDomain

end

end

/-! # FFDH domain validation on x86-64: complete body correctness -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/X86_64/CheckDomain/Math.lean`, which only this module imported.
section

/-! # FFDH domain validation on x86-64: relation to the specification -/

section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

theorem Base.params_none {p : CdP} {s : State} (h : Base p s)
    (hd : p.dl = 2 * p.k) : p.params.q = none := by
  change (if p.dom.length = 3 * p.k then some p.Q else none) = none
  have hk := h.k1
  rw [h.doml, hd, ite_eq_right (by omega)]

theorem Base.params_some {p : CdP} {s : State} (h : Base p s)
    (hd : p.dl = 3 * p.k) : p.params.q = some p.Q := by
  change (if p.dom.length = 3 * p.k then some p.Q else none) = some p.Q
  rw [h.doml, hd, ite_eq_left rfl]

theorem accept_valid {p : CdP} {s : State} (h : Base p s) (hm : p.mv = true) :
    p.accept ↔ Spec.Ffdh.domainValid p.k p.dom = true := by
  have ho := (valid_facts hm h.k1).1
  have hv := domainValid_iff p.k p.dom
  change Spec.Ffdh.domainValid p.k p.dom = true ↔ (p.mv = true ∧
    (1 < p.G ∧ p.G < p.P - 1) ∧ ∀ q, p.params.q = some q →
      (q % 2 = 1 ∧ 1 < q ∧ q < p.P - 1) ∧ (p.P - 1) % q = 0 ∧ p.G ^ q % p.P = 1) at hv
  rw [hv]
  simp only [hm, true_and]
  have heG := lt_pm1 ho p.G
  have heQ := lt_pm1 ho p.Q
  rcases h.dl with hd | hd
  · have hq := h.params_none hd
    simp only [CdP.accept, CdP.gr, hd, true_or, and_true, hq, reduceCtorEq, false_implies, implies_true]
    exact and_congr_right (fun _ => heG)
  · have hq := h.params_some hd
    have hk := h.k1
    have hn : ¬p.dl = 2 * p.k := by omega
    simp only [CdP.accept, hn, false_or, CdP.relation, CdP.gr, CdP.qr, hq, Option.some.injEq, forall_eq']
    rw [heG, heQ]

theorem invalid_modulus {p : CdP} (hm : p.mv = false) : Spec.Ffdh.domainValid p.k p.dom = false := by
  cases hv : Spec.Ffdh.domainValid p.k p.dom with
  | false => rfl
  | true =>
    have he : p.mv = true := domainValid_mod hv
    rw [hm] at he
    contradiction

end VG.Proof.Ffdh.X86_64.CheckDomain
end

end

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

private theorem bit_bool (b : Bool) : ((bit (b = true)).setWidth 32).toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem cd_body_ok (M : Mont) (E : CrtExpL M) (R : R2Impl M) {s : State} (c : CdCtx s) :
    WP isa (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.body M.mm E.code (.seq (.block r2Head) R.code)) s fun t =>
      cdPost s t ∧ t.gpr .rdi = (cdOf s).B ∧ InScr (cdOf s).B (cdOf s).Z s.mem t.mem ∧
      (∀ i < 6, word t.mem (cdOf s).B (8 * i) = s.gpr (saved.getD i .rax)) ∧
      Keep (.rdi :: mmRegs) s t := by
  unfold VG.Impl.Ffdh.X86_64.Domain.CheckDomain.body
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (entry_base c) fun u₁ ⟨hb₁, hd₁, hi₁, hs₁, k₁⟩ => ?_
  refine WP.mono (dom_base hb₁ hd₁) fun u₂ ⟨hb₂, hz₂, hd₂, hG, hQ, hi₂, hs₂, k₂⟩ => ?_
  have hi := hi₁.trans hi₂
  have hs : ∀ i < 6, word u₂.mem (cdOf s).B (8 * i) = s.gpr (saved.getD i .rax) :=
    fun i hi => (hs₂ i hi).trans (hs₁ i hi)
  have k := keep_trans k₁ k₂
  refine WP.ite (!(cdOf s).mv) (by simp [eval, hz₂]) (fun hn => ?_) (fun hy => ?_)
  · have hn' : (cdOf s).mv = false := by simpa only [Bool.not_eq_true'] using hn
    have hv := invalid_modulus hn'
    refine WP.mono (ret_ok u₂ (r := 0) (by decide)) fun t ⟨ha, hm, kk⟩ => ?_
    refine ⟨?_, (kk.gpr (by decide)).trans hd₂, by rw [hm]; exact hi,
      (fun i hi => by rw [hm]; exact hs i hi), keep_trans k (kk.mono (by decide))⟩
    change ((t.gpr .rax).setWidth 32).toNat = if Spec.Ffdh.domainValid (cdOf s).k (cdOf s).dom then 1 else 0
    rw [ha, hv]; rfl
  · have hy' : (cdOf s).mv = true := by simpa only [Bool.not_eq_false'] using hy
    refine WP.mono (main_ok M E R hb₂ hd₂ hG hQ hy') fun t S₃ => ?_
    refine ⟨?_, S₃.1.1, hi.trans S₃.2.1,
      (fun i hi => (S₃.2.2.1 i hi).trans (hs i hi)), keep_trans k S₃.2.2.2⟩
    change ((t.gpr .rax).setWidth 32).toNat = if Spec.Ffdh.domainValid (cdOf s).k (cdOf s).dom then 1 else 0
    have he := propext (accept_valid hb₂ hy')
    rw [S₃.1.2]
    simpa only [bit, he] using bit_bool (Spec.Ffdh.domainValid (cdOf s).k (cdOf s).dom)

end VG.Proof.Ffdh.X86_64.CheckDomain

end

/-! # FFDH domain validation on x86-64: full constant-time proof -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Rsa.X86_64.Crt (leave loadArr)

private theorem main_ct_eq (M : Mont) (E : CrtExpL M) (R : R2Impl M) :
    VG.Impl.Ffdh.X86_64.Domain.CheckDomain.main M.mm E.code (.seq (.block r2Head) R.code) =
      seqs (((([.block VG.Impl.Rsa.X86_64.head] : List (Prog isa)) ++ pSetup) ++
        (loadArr aXm sG sK ++ rangeTest aXm)) ++
        ([.ite .e (retInner 0) (.seq (.block (leave :: qTest))
          (.ite .e (ret 1) (seqs (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.withQ M.mm E.code (.seq (.block r2Head) R.code)))))] : List (Prog isa))) := by
  simp only [VG.Impl.Ffdh.X86_64.Domain.CheckDomain.main, List.append_assoc]

private theorem checked_leave (p : CdP) (s : State)
    (h : GeneratorChecked p s ∧ isa.eval .e s = some false) :
    WP isa (.block [leave]) s fun t => t.gpr .rdi = p.B ∧ WP isa (.block qTest) t (Optional p) := by
  obtain ⟨mi, hw, hd, _⟩ := h.1.1
  exact WP.and (WP.mono (leave_ok (hw.mem.ctx hd)) fun _ ⟨hdi, _⟩ => hdi)
    (WP.block_append_iff.mp (checked_optional p s h))

private theorem checked_optional_ct :
    RelCT isa (Two fun p s => GeneratorChecked p s ∧ isa.eval .e s = some false)
      (.block (leave :: qTest)) (Two Optional) := by
  simpa only [List.singleton_append] using RelCT.block_append (RelCT.seq
    (two_piece [.rdi] (pins_rdiB (fun p => off p.B (inner p.w))
      fun _ _ h => h.1.1.choose_spec.2.1) (by taint_decide) checked_leave)
    (two_piece [.rdi] (pins_rdiB CdP.B fun _ _ h => h.1) (by taint_decide) fun _ _ h => h.2))

theorem main_ct (M : Mont) (E : CrtExpL M) (R : R2Impl M) (hE : ExpCTL E sX sXl) :
    RelCT isa (Two fun p s => CE p s ∧ isa.eval .ne s = some false)
      (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.main M.mm E.code (.seq (.block r2Head) R.code))
      fun _ _ => True := by
  rw [main_ct_eq]
  refine RelCT.seqs_append (by simp [pSetup, loadArr]) (by simp)
    (RelCT.seq (R := Two GeneratorChecked) front_ct ?_)
  simp only [seqs]
  refine two_ite (fun p s₁ s₂ h₁ h₂ => by simp only [eval, h₁.2, h₂.2])
    (two_taint [.rdi] (pins_rdiB (fun p => off p.B (inner p.w))
      fun _ _ h => h.1.1.choose_spec.2.1) (by taint_decide)) ?_
  refine RelCT.seq (R := Two Optional) checked_optional_ct ?_
  exact two_ite (fun p s₁ s₂ h₁ h₂ => by
    obtain ⟨_, _, _, _, hz₁⟩ := h₁
    obtain ⟨_, _, _, _, hz₂⟩ := h₂
    simp only [eval, hz₁, hz₂])
    (two_taint [] (pins_nil _) (by taint_decide)) (optional_ct M E R hE)

theorem body_ct (M : Mont) (E : CrtExpL M) (R : R2Impl M) (hE : ExpCTL E sX sXl) :
    RelCT isa (Two CR) (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.body M.mm E.code (.seq (.block r2Head) R.code))
      fun _ _ => True := by
  unfold VG.Impl.Ffdh.X86_64.Domain.CheckDomain.body
  refine RelCT.seq (R := Two CE) (RelCT.block_append (RelCT.seq entry_ct
    (two_post (two_map CdP.d e1_dhp domHead_ct) e1_ce))) ?_
  exact two_ite (fun p s₁ s₂ h₁ h₂ => by simp only [eval, h₁.2.1, h₂.2.1])
    (two_taint [] (pins_nil _) (by taint_decide)) (main_ct M E R hE)

theorem code_ct (M : Mont) (E : CrtExpL M) (R : R2Impl M) (hE : ExpCTL E sX sXl) :
    RelCT isa (Two CR) (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code))
      fun _ _ => True := by
  unfold VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code
  refine RelCT.seq (R := Two fun (p : CdP) s => s.gpr .rdi = p.B)
    (two_post (body_ct M E R hE) fun p s h =>
      WP.mono (cd_body_ok M E R (cdCtx_of h.1)) fun _ ⟨_, hd, _⟩ => by rw [h.2] at hd; exact hd)
    (two_taint [.rdi] (pins_rdiB CdP.B fun _ _ h => h) (by taint_decide))

theorem cd_constantTime (M : Mont) (E : CrtExpL M) (R : R2Impl M) (hE : ExpCTL E sX sXl) :
    ConstantTime isa cdContract.pre cdContract.pub
      (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code)) := by
  refine RelCT.constantTime ((code_ct M E R hE).mono
    (fun s₁ s₂ ⟨h₁, h₂, hp⟩ => ⟨cdOf s₁, ⟨h₁, rfl⟩, h₂, ?_⟩) fun _ _ h => h)
  obtain ⟨hsp, hl, r0, r1, r2, r3, r4⟩ := hp
  have hdom := ((List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hl)
  simp only [cdOf, r0, r1, r2, r3, r4, hsp, hdom]

end VG.Proof.Ffdh.X86_64.CheckDomain

end

/-! ### `Ffdh.X86_64.CheckDomain.Correct`, which only this module used -/

section

/-! # FFDH domain validation on x86-64: full correctness and ABI -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Impl.Bignum.X86_64
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

theorem cd_correct (M : Mont) (E : CrtExpL M) (R : R2Impl M)
    (hmx : ctlOk (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code)) = true) (s : State) (h : cdContract.pre s) :
    ∃ tr t, Exec isa (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code)) s tr t ∧
      abiPreserved s t ∧ cdContract.post s t := by
  have c := cdCtx_of h
  obtain ⟨_, _, _, _, _, _, hRetScr, _⟩ := h
  suffices hw : WP isa (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code)) s
      fun t => gprPreserved s t ∧ cdContract.post s t by
    obtain ⟨tr, t, he, hg, hp⟩ := hw
    exact ⟨tr, t, he, abiPreserved_of_ctl hmx he hg, hp⟩
  unfold VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code
  refine WP.seq (WP.mono (cd_body_ok M E R c) fun u ⟨hp, hdi, hf, hsaved, k₁⟩ => ?_)
  have hZ := c.hZ
  have hk := c.k1
  refine WP.mono (exit_ok (c.scr.congr k₁.2.2) hdi (by omega_using [hZ]) hsaved)
    fun t ⟨hRestore, hm, k₂⟩ => ⟨⟨?_, ?_⟩, ?_⟩
  · intro r hr
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hRestore _ (by decide)
    · exact hRestore _ (by decide)
    · exact (k₂.gpr (by decide)).trans (k₁.gpr (by decide))
    · exact hRestore _ (by decide)
    · exact hRestore _ (by decide)
    · exact hRestore _ (by decide)
    · exact hRestore _ (by decide)
  · rw [hm]
    apply Mem.readW_congr
    intro i hi
    exact hf _ (out_scr hRetScr (contains_byte (s.gpr .rsp) hi (by decide)))
  · change cdPost s t
    unfold cdPost
    rw [k₂.gpr (show .rax ∉ saved by decide)]
    exact hp

end VG.Proof.Ffdh.X86_64.CheckDomain

end

end

/-! # FFDH domain validation on x86-64: verified -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Impl.Ffdh.X86_64.Domain

theorem cd_verified (M : Mont) (E : CrtExpL M) (R : R2Impl M) (hE : ExpCTL E sX sXl)
    (hmx : ctlOk (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code)) = true) :
    Verified target (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code))
      (Spec.Ffdh.checkDomainContract abi) := by
  exact Verified.of_correct (cd_correct M E R hmx) (cd_constantTime M E R hE) cd_implies

end VG.Proof.Ffdh.X86_64.CheckDomain

end

/-! # Verify FFDH domain validation for every Montgomery backend -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckDomain

open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Proof.MillerRabin.X86_64 VG.Proof.Ffdh.X86_64

theorem domainInline_verified (v : RoundImpl) (e : ExpImpl) : Verified target (domainInline v e)
    (Spec.Ffdh.checkDomainContract abi) := by
  have h := cd_verified v.mont (e.E v.mont) (R2Impl.words v.mont) (e.ctX v.mont)
  rw [e.code_eq] at h
  exact h (domainInline_ctl v e)

theorem cdSatisfiable8 : ∃ s, (Spec.Ffdh.checkDomainContract abi 8).pre s := by
  sig_implies_sat [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi, argRegs, List.append_eq,
    Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid] [cdSat] using cdSat

/-- With calls of `v.mm`, which need 8 bytes of stack for the return address. -/
theorem domainCode_verified (v : RoundImpl) (e : ExpImpl) : Verified target (domainCode v e)
    (Spec.Ffdh.checkDomainContract abi 8) := by
  have hv := domainInline_verified v e
  rw [← domainCode_inline v e] at hv
  refine Verified.of_inline_verified (domainCode_inlineOk v e) hv
    ((Contract.Implies.refl hv.2.2).stack8_abi cdSatisfiable8) (fun _ h => Sig.clear_of_pre h)
    (fun s b hv u _ hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  sig_post [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi, argRegs, List.append_eq] at hp ⊢
  exact hp

end VG.Proof.Ffdh.X86_64.CheckDomain
