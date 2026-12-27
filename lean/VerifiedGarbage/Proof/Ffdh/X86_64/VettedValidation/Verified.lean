module

public import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
public import VerifiedGarbage.Impl.Ffdh.X86_64.CheckDomain
public import VerifiedGarbage.Impl.Ffdh.X86_64.VettedValidation
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTDefs
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtExpL
public import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
public import VerifiedGarbage.Proof.Bignum.X86_64.Words
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Contract
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.OptionalCT
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Safety
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Setup
public import VerifiedGarbage.Proof.Ffdh.X86_64.VettedValidation.Scan
public import VerifiedGarbage.Proof.Ffdh.X86_64.VettedValidation.State
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratchConsts
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Spec.Ffdh.Contract
public import VerifiedGarbage.Spec.Rsa.Contract
import Batteries.Logic
import VerifiedGarbage.Proof.Framework.X86_64.CallRecut
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.X86_64.CTMain
import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTExp
import VerifiedGarbage.Proof.Bignum.X86_64.Template
import VerifiedGarbage.Proof.Ffdh.Domain
import VerifiedGarbage.Proof.Ffdh.VettedTableFacts
import VerifiedGarbage.Proof.Ffdh.VettedValidation.Facts
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Divides
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Work
import VerifiedGarbage.Proof.Ffdh.X86_64.Exit
import VerifiedGarbage.Proof.Ffdh.X86_64.FrontCT
import VerifiedGarbage.Proof.Ffdh.X86_64.Moves
import VerifiedGarbage.Proof.Ffdh.X86_64.VettedValidation.ScanTiming
import VerifiedGarbage.Proof.Ffdh.X86_64.VettedValidation.Table
import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Rsa.BytesFrame
import VerifiedGarbage.Proof.RsaKeyGen.Hdr
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Impl.Ffdh.X86_64.VettedValidation
meta import VerifiedGarbage.Proof.Bignum.X86_64.CTMain
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTExp
meta import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
meta import VerifiedGarbage.Proof.Bignum.X86_64.Template
meta import VerifiedGarbage.Proof.Ffdh.X86_64.FrontCT
meta import VerifiedGarbage.Proof.Ffdh.X86_64.Moves
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.RsaKeyGen.Hdr
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Spec.Ffdh.Contract
meta import VerifiedGarbage.TCB.X86_64.Target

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
    (hmx : ctlOk (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code)) = true) (hfp : noFp (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code)) = true) (s : State) (h : cdContract.pre s) :
    ∃ tr t, Exec isa (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code)) s tr t ∧
      abiPreserved s t ∧ cdContract.post s t := by
  have c := cdCtx_of h
  obtain ⟨_, _, _, _, _, _, hRetScr, _⟩ := h
  suffices hw : WP isa (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code)) s
      fun t => gprPreservedButFp s t ∧ cdContract.post s t by
    obtain ⟨tr, t, he, hg, hp⟩ := hw
    exact ⟨tr, t, he, abiPreserved_of_ctl hmx he (hg.of_fp (Exec.fp hfp he)), hp⟩
  unfold VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code
  refine WP.seq (WP.mono (cd_body_ok M E R c) fun u ⟨hp, hdi, hf, hsaved, k₁⟩ => ?_)
  have hZ := c.hZ
  have hk := c.k1
  refine WP.mono (exit_ok (c.scr.congr k₁.2.2) hdi (by omega_using [hZ]) hsaved)
    fun t ⟨hRestore, hm, k₂⟩ => ⟨⟨?_, ?_⟩, ?_⟩
  · intro r hr hne
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hRestore _ (by decide) (by decide)
    · exact absurd rfl hne
    · exact (k₂.gpr (by decide)).trans (k₁.gpr (by decide))
    · exact hRestore _ (by decide) (by decide)
    · exact hRestore _ (by decide) (by decide)
    · exact hRestore _ (by decide) (by decide)
    · exact hRestore _ (by decide) (by decide)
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
    (hmx : ctlOk (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code)) = true) (hfp : noFp (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code)) = true) :
    Verified target (VG.Impl.Ffdh.X86_64.Domain.CheckDomain.code M.mm E.code (.seq (.block r2Head) R.code))
      (Spec.Ffdh.checkDomainContract abi) := by
  exact Verified.of_correct (cd_correct M E R hmx hfp) (cd_constantTime M E R hE) cd_implies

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
  exact h (domainInline_ctl v e) (domainInline_fp v e)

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

end

/-! The existing parameter contract supplies the same buffers and two spare header words. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.Bignum.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation

def contract := Spec.Ffdh.checkDomainContract (abi.withConsts tableConsts) 8
def plain (s : State) := stripConsts tableConsts s

theorem pre_plain {s : State} (h : contract.pre s) :
    (Spec.Ffdh.checkDomainContract abi 8).pre (plain s) ∧ ConstsOk tableConsts 8 s :=
  pre_consts.mp h

theorem cd_pre {s : State} (h : contract.pre s) : CheckDomain.cdPre (plain s) := by
  have old := (pre_plain h).1
  sig_pre [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi,
    argRegs, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid] at old
  sig_split old
  sig_reduce [CheckDomain.cdPre, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
  sig_and_intros
  sig_close
  all_goals first | with_reducible assumption | with_reducible exact Region.Disjoint.symm ‹_›

structure Geometry (s : State) : Prop where
  scratch : Scr s (s.gpr .rcx) ((s.gpr .r8).toNat * 8)
  writable : (⟨s.gpr .rcx, (s.gpr .r8).toNat * 8⟩ : Region) ∈ s.wr
  room : 144 ≤ (s.gpr .r8).toNat * 8
  read : InRegions (s.rd ++ s.wr) (s.gpr .rdi) (s.gpr .rsi).toNat
  shape : (s.gpr .rsi).toNat = 2 * (s.gpr .rdx).toNat ∨
    (s.gpr .rsi).toNat = 3 * (s.gpr .rdx).toNat
  lower : 64 ≤ (s.gpr .rdx).toNat
  upper : (s.gpr .rdx).toNat ≤ 1024
  separate : (⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩ : Region).Disjoint
    ⟨s.gpr .rcx, (s.gpr .r8).toNat * 8⟩
  returnSeparate : (⟨s.gpr .rsp, 8⟩ : Region).Disjoint ⟨s.gpr .rcx, (s.gpr .r8).toNat * 8⟩
  consts : ConstsOk tableConsts 8 s

theorem geometry {s : State} (h : contract.pre s) : Geometry s := by
  have cd := cd_pre h
  obtain ⟨rd, wr, sep, dfits, sfits, retDom, retScr, sizes, shape, space⟩ := cd
  refine ⟨Scr.of_mem ?_ sfits, ?_, ?_, ?_, shape, sizes.1, sizes.2, sep, retScr, (pre_plain h).2⟩
  · change (⟨(plain s).gpr .rcx, ((plain s).gpr .r8).toNat * 8⟩ : Region) ∈ (plain s).wr
    rw [wr]
    exact List.mem_cons_self
  · change (⟨(plain s).gpr .rcx, ((plain s).gpr .r8).toNat * 8⟩ : Region) ∈ (plain s).wr
    rw [wr]
    exact List.mem_cons_self
  · change Spec.Ffdh.pLenValid (s.gpr .rdx).toNat at sizes
    have low := sizes.1
    change Spec.Rsa.scratchWords (s.gpr .rdx).toNat ≤ (s.gpr .r8).toNat at space
    simp only [Spec.Rsa.scratchWords] at space
    omega_using [space]
  · obtain ⟨r, member, contains⟩ := (show InRegions ((plain s).rd ++ (plain s).wr)
        ((plain s).gpr .rdi) ((plain s).gpr .rsi).toNat from
      ⟨_, List.mem_append_left _ (by rw [rd]; exact List.mem_cons_self), Region.contains_self _ _⟩)
    refine ⟨r, ?_, contains⟩
    rcases List.mem_append.mp member with hr | hw
    · exact List.mem_append_left _ (List.mem_of_mem_take hr)
    · exact List.mem_append_right _ hw

end VG.Proof.Ffdh.X86_64.VettedValidation

end

/-! ### `Ffdh.X86_64.VettedValidation.Recognize`, which this module and modules that import it used -/

section

/-! ### `Ffdh.X86_64.VettedValidation.Entry`, which this module and modules that import it used -/

section

/-! Saving public arguments writes only the existing scratch buffer. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MlKem.X86_64 VG.Proof.Bignum.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation

def entryMem (s : State) : Mem :=
  (s.mem.writeW (s.gpr .rcx + BitVec.ofNat 64 128) (s.gpr .rsi)).writeW
    (s.gpr .rcx + BitVec.ofNat 64 136) (s.gpr .rdx)

theorem entry_ok {s : State} (g : Geometry s) :
    WP isa (.block entry) s fun t =>
      t.gpr .r9 = s.gpr .rcx ∧ t.mem = entryMem s ∧ Keep [.r9] s t := by
  have first : InRegions s.wr (s.gpr .rcx + BitVec.ofNat 64 128) 8 :=
    g.scratch.region (by have := g.room; omega_using [this]) (by decide)
  have second : InRegions s.wr (s.gpr .rcx + BitVec.ofNat 64 136) 8 :=
    g.scratch.region (by have := g.room; omega_using [this]) (by decide)
  refine WP.mono (WP.keep [.r9] (Q := fun t =>
    t.gpr .r9 = s.gpr .rcx ∧ t.mem = entryMem s) ?_ rfl) ?_
  · xrun [entry, entryMem, first, second]
  · rintro t ⟨⟨base, mem⟩, rest⟩
    exact ⟨base, mem, rest⟩

theorem entryMem_frame {s : State} (g : Geometry s) :
    Frame [⟨s.gpr .rcx, (s.gpr .r8).toNat * 8⟩] s.mem (entryMem s) := by
  unfold entryMem
  exact ((Frame.refl _ _).writeW List.mem_cons_self (s.gpr .rsi)
    (Offset.contains_base _ (by have := g.room; omega_using [this]) (by decide))).writeW
      List.mem_cons_self (s.gpr .rdx)
        (Offset.contains_base _ (by have := g.room; omega_using [this]) (by decide))

theorem entryMem_saved (s : State) :
    (entryMem s).readW (s.gpr .rcx + BitVec.ofNat 64 128) 64 = s.gpr .rsi ∧
    (entryMem s).readW (s.gpr .rcx + BitVec.ofNat 64 136) 64 = s.gpr .rdx := by
  constructor
  · rw [entryMem, Mem.readW_writeW_sep
      (Offset.sep _ (d := 128) (n := 8) (e := 136) (k := 8)
        (by decide) (by decide) (by decide)) (by decide), Mem.readW_writeW_self64]
  · exact Mem.readW_writeW_self64 _ _ _

theorem entry_context {s t : State} (g : Geometry s)
    (base : t.gpr .r9 = s.gpr .rcx) (mem : t.mem = entryMem s) (rest : Keep [.r9] s t) :
    Context (s.gpr .rcx) (s.gpr .rdi) (s.gpr .rdx).toNat (CheckDomain.cdDom s) t := by
  have length : (CheckDomain.cdDom s).length = (s.gpr .rsi).toNat := by
    simp only [CheckDomain.cdDom, Spec.Rsa.bytesAt, List.length_map, List.length_range]
  have frame := entryMem_frame g
  have same := entryMem_saved s
  have read (d : Nat) (fit : d + 8 ≤ (s.gpr .r8).toNat * 8) :
      InRegions (t.rd ++ t.wr) (s.gpr .rcx + BitVec.ofNat 64 d) 8 := by
    rw [rest.2.1, rest.2.2]
    obtain ⟨r, member, contains⟩ := g.scratch.region fit (by decide)
    exact ⟨r, List.mem_append_right _ member, contains⟩
  refine ⟨base, rest.gpr (by decide), ?_, ?_, read 128 (by have := g.room; omega_using [this]),
    read 136 (by have := g.room; omega_using [this]), ?_, ?_, by rw [length]; exact g.shape, g.lower, g.upper⟩
  · rw [mem, same.1, length, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [mem, same.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [rest.2.1, rest.2.2, length]
    exact g.read
  · rw [mem, length, VG.Proof.Rsa.rsa_bytes_frame frame
      (by have := (s.gpr .rsi).isLt; omega_using [])
      (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact g.separate)]

end VG.Proof.Ffdh.X86_64.VettedValidation

end

end

/-! Complete read-only recognition after saving the two public arguments. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation
open VG.Impl.Ffdh.VettedGroups

def recognizeCode : Prog isa := .seq (.block entry) (scan groups 0)
def allClobbers : List Reg := .r9 :: clobbers

structure Result (s t : State) : Prop where
  value : t.gpr .rax = BitVec.ofNat 64
    (recognizeList groups (s.gpr .rdx).toNat (CheckDomain.cdDom s))
  context : Context (s.gpr .rcx) (s.gpr .rdi) (s.gpr .rdx).toNat (CheckDomain.cdDom s) t
  mem : t.mem = entryMem s
  keep : Keep allClobbers s t
  mxcsr : t.mxcsr = s.mxcsr

theorem recognize_ok {s : State} (g : Geometry s) : WP isa recognizeCode s (Result s) := by
  have core : WP isa recognizeCode s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (recognizeList groups (s.gpr .rdx).toNat (CheckDomain.cdDom s)) ∧
      Context (s.gpr .rcx) (s.gpr .rdi) (s.gpr .rdx).toNat (CheckDomain.cdDom s) t ∧
      t.mem = entryMem s ∧ Keep allClobbers s t := by
    rw [recognizeCode, WP.seq_iff]
    refine WP.mono_syms (entry_ok g) ?_
    rintro u ⟨base, memU, restU⟩ symU
    have contextU := entry_context g base memU restU
    have frame : Frame [⟨s.gpr .rcx, (s.gpr .r8).toNat * 8⟩] s.mem u.mem := by
      rw [memU]; exact entryMem_frame g
    have tableU := consts_table_after g.consts frame restU g.writable
    rw [← symU] at tableU
    have ptr : u.syms tableSym + BitVec.ofNat 64 0 = u.syms tableSym := BitVec.add_zero _
    rw [← ptr] at tableU
    refine WP.mono (scan_ok groups 0 u contextU rfl tableU
      (by simpa only [Nat.zero_add, tableBytes] using
        (Nat.le_of_eq VG.Proof.Ffdh.VettedTableFacts.tableBytes_length))) ?_
    rintro t ⟨value, memT, restT⟩
    refine ⟨value, contextU.after memT restT, memT.trans memU,
      (restU.trans restT).mono ?_⟩
    intro r hr
    simp only [allClobbers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    exact hr
  refine WP.mono_mx (c := recognizeCode) (by decide +kernel) core ?_
  rintro t ⟨value, context, mem, rest⟩ mxcsr
  exact ⟨value, context, mem, rest, mxcsr⟩

end VG.Proof.Ffdh.X86_64.VettedValidation

end

end

/-! A miss restores all original general-validator arguments without changing memory. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation

structure Restored (s t : State) : Prop where
  args : t.gpr .rdi = s.gpr .rdi ∧ t.gpr .rsi = s.gpr .rsi ∧
    t.gpr .rdx = s.gpr .rdx ∧ t.gpr .rcx = s.gpr .rcx ∧ t.gpr .r8 = s.gpr .r8
  mem : t.mem = entryMem s
  keep : Keep allClobbers s t
  mxcsr : t.mxcsr = s.mxcsr

theorem restore_ok {s t : State} (h : Result s t) :
    WP isa (.block restore) t (Restored s) := by
  have length : t.mem.readW (s.gpr .rcx + BitVec.ofNat 64 128) 64 = s.gpr .rsi := by
    rw [h.mem, (entryMem_saved s).1]
  have width : t.mem.readW (s.gpr .rcx + BitVec.ofNat 64 136) 64 = s.gpr .rdx := by
    rw [h.mem, (entryMem_saved s).2]
  refine WP.mono_mx (by decide +kernel)
    (WP.keep [.rsi, .rdx, .rcx] (Q := fun u =>
      (u.gpr .rsi = s.gpr .rsi ∧ u.gpr .rdx = s.gpr .rdx ∧
        u.gpr .rcx = s.gpr .rcx) ∧ u.mem = t.mem) ?_ rfl) ?_
  · xrun [restore, h.context.baseReg, h.context.readLength, h.context.readWidth, length, width]
  · rintro u ⟨⟨⟨len, key, base⟩, mem⟩, rest⟩ mxcsr
    have total : Keep allClobbers s u := (h.keep.trans rest).mono (by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> decide)
    exact ⟨⟨total.gpr (by decide), len, key, base, total.gpr (by decide)⟩,
      mem.trans h.mem, total, mxcsr.trans h.mxcsr⟩

theorem Restored.pre {s t : State} (h : Restored s t) (hs : contract.pre s) :
    (Spec.Ffdh.checkDomainContract abi 8).pre (plain t) := by
  have old := (pre_plain hs).1
  sig_pre [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi,
    argRegs, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid] at old ⊢
  simpa only [plain, stripConsts, State.withRegions, h.args.1, h.args.2.1,
    h.args.2.2.1, h.args.2.2.2.1, h.args.2.2.2.2, h.keep.2.1, h.keep.2.2,
    h.keep.gpr (r := .rsp) (by decide)] using old

theorem Restored.domain {s t : State} (h : Restored s t) (g : Geometry s) :
    CheckDomain.cdDom t = CheckDomain.cdDom s := by
  unfold CheckDomain.cdDom
  rw [h.args.1, h.args.2.1, h.mem]
  exact VG.Proof.Rsa.rsa_bytes_frame (entryMem_frame g)
    (by have := (s.gpr .rsi).isLt; omega_using [])
    (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact g.separate)

theorem Restored.abi {s t : State} (h : Restored s t) (g : Geometry s) : abiPreserved s t := by
  refine ⟨fun r hr => h.keep.gpr (by revert r; decide), ?_, ?_⟩
  · rw [h.mem]
    exact (entryMem_frame g).readW (Region.contains_self _ _)
      (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact g.returnSeparate) (by decide)
  · rw [h.mxcsr]

end VG.Proof.Ffdh.X86_64.VettedValidation

end

/-! Recognition success is certified; every miss retains the complete selected validator. -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/X86_64/VettedValidation/Fallback.lean`, which only this module imported.
section

/-! Read-only recognition constants do not alter the selected general validator. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MillerRabin.X86_64

theorem plain_covers (s : State) : Covers ((plain s).rd ++ (plain s).wr) (s.rd ++ s.wr) :=
  (Covers.of_mem (fun _ h => List.mem_of_mem_take h)).append (Covers.refl _)

theorem fallback_run (v : RoundImpl) (e : ExpImpl) {s : State}
    (h : (Spec.Ffdh.checkDomainContract abi 8).pre (plain s)) :
    ∃ trace t, Exec isa (CheckDomain.domainCode v e) s trace t ∧
      abiPreserved s t ∧ (Spec.Ffdh.checkDomainContract abi 8).post s t := by
  obtain ⟨trace, t, run, preserved, post⟩ := (CheckDomain.domainCode_verified v e).1 (plain s) h
  have wide := VG.X86_64.Exec.widen run (rd := s.rd) (wr := s.wr)
    (plain_covers s) (Covers.refl _)
  refine ⟨trace, t.withRegions s.rd s.wr, ?_, preserved, post⟩
  simpa only [plain, stripConsts, State.withRegions_withRegions, State.withRegions_self] using wide

theorem fallback_ct (v : RoundImpl) (e : ExpImpl) :
    RelCT isa (fun s t =>
      (Spec.Ffdh.checkDomainContract abi 8).pre (plain s) ∧
      (Spec.Ffdh.checkDomainContract abi 8).pre (plain t) ∧
      (Spec.Ffdh.checkDomainContract abi 8).pub s t)
      (CheckDomain.domainCode v e) (fun _ _ => True) := by
  intro s t ts tt u w ⟨hs, ht, hp⟩ es et
  obtain ⟨ts', u', eu, _, _⟩ := (CheckDomain.domainCode_verified v e).1 (plain s) hs
  obtain ⟨tt', w', ew, _, _⟩ := (CheckDomain.domainCode_verified v e).1 (plain t) ht
  have eus : Exec isa (CheckDomain.domainCode v e) s ts' (u'.withRegions s.rd s.wr) := by
    simpa only [plain, stripConsts, State.withRegions_withRegions, State.withRegions_self] using
      (VG.X86_64.Exec.widen eu (rd := s.rd) (wr := s.wr) (plain_covers s) (Covers.refl _))
  have ewt : Exec isa (CheckDomain.domainCode v e) t tt' (w'.withRegions t.rd t.wr) := by
    simpa only [plain, stripConsts, State.withRegions_withRegions, State.withRegions_self] using
      (VG.X86_64.Exec.widen ew (rd := t.rd) (wr := t.wr) (plain_covers t) (Covers.refl _))
  have sameS := (Exec.det es eus).1
  have sameT := (Exec.det et ewt).1
  refine ⟨?_, True.intro⟩
  rw [sameS, sameT]
  exact (CheckDomain.domainCode_verified v e).2.1 _ _ _ _ _ _ hs ht hp eu ew

end VG.Proof.Ffdh.X86_64.VettedValidation
end

end

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation
open VG.Impl.Ffdh.VettedGroups

def emittedCode (v : RoundImpl) (e : ExpImpl) : Prog isa := code (CheckDomain.domainCode v e)
def recognized (s : State) : BitVec 64 :=
  BitVec.ofNat 64 (recognizeList groups (s.gpr .rdx).toNat (CheckDomain.cdDom s))

theorem test_result {s t : State} (h : Result s t) :
    WP isa (.block [.alu .test .rax (.reg .rax)]) t fun u =>
      Result s u ∧ u.zf = some (recognized s == 0) := by
  refine WP.mono_mx (by decide +kernel)
    (WP.keep [.rax] (Q := fun u => u.gpr .rax = t.gpr .rax ∧
      u.zf = some (t.gpr .rax == 0) ∧ u.mem = t.mem)
      (by xrun [BitVec.and_self]) rfl) ?_
  rintro u ⟨⟨value, zero, mem⟩, rest⟩ mxcsr
  have total : Keep allClobbers s u := (h.keep.trans rest).mono (by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hr
    · have same : r = .rax := by simpa using hr
      subst r
      decide)
  refine ⟨⟨value.trans h.value, h.context.after mem (rest.mono (by decide)),
    mem.trans h.mem, total, mxcsr.trans h.mxcsr⟩, ?_⟩
  rw [zero, h.value]
  rfl

private theorem post_shared {s t : State} (h : CheckDomain.cdPost s t) : contract.post s t := by
  change (Spec.Ffdh.checkDomainContract abi 8).post s t
  sig_post [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi, argRegs, List.append_eq]
  exact h

private theorem post_native {s t : State} (h : (Spec.Ffdh.checkDomainContract abi 8).post s t) :
    CheckDomain.cdPost s t := by
  sig_post [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi, argRegs, List.append_eq] at h
  exact h

private theorem abi_trans {s t u : State} (a : abiPreserved s t) (b : abiPreserved t u) :
    abiPreserved s u := by
  have ret := b.2.1
  rw [a.1 .rsp (by decide)] at ret
  exact ⟨fun r hr => (b.1 r hr).trans (a.1 r hr), ret.trans a.2.1, b.2.2.trans a.2.2⟩

theorem correct (v : RoundImpl) (e : ExpImpl) (s : State) (hs : contract.pre s) :
    WP isa (emittedCode v e) s fun t => abiPreserved s t ∧ contract.post s t := by
  have g := geometry hs
  rw [emittedCode, code, WP.seq_iff]
  refine WP.mono (recognize_ok g) ?_
  intro t result
  rw [WP.seq_iff]
  refine WP.mono (test_result result) ?_
  rintro u ⟨tested, zero⟩
  refine WP.ite (!(recognized s == 0)) (by simp only [eval, zero, Option.map_some]) ?_ ?_
  · intro hit
    have nonzero : recognized s ≠ 0 := by simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using hit
    have raw : recognizeList groups (s.gpr .rdx).toNat (CheckDomain.cdDom s) ≠ 0 := by
      intro bad
      exact nonzero (by unfold recognized; rw [bad]; rfl)
    have shape : (CheckDomain.cdDom s).length = 2 * (s.gpr .rdx).toNat ∨
        (CheckDomain.cdDom s).length = 3 * (s.gpr .rdx).toNat := by
      simpa only [CheckDomain.cdDom, Spec.Rsa.bytesAt, List.length_map, List.length_range] using g.shape
    have valid := VG.Proof.Ffdh.VettedValidation.recognized_domain_valid groups (fun _ hg => hg) shape raw
    refine WP.mono_mx (by decide +kernel) (return_ok u 1 (by decide)) ?_
    rintro w ⟨value, mem, rest⟩ mxcsr
    have total : Keep allClobbers s w := (tested.keep.trans rest).mono (by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hr
      · exact List.mem_cons_of_mem _ hr)
    refine ⟨⟨fun r hr => total.gpr (by revert r; decide), ?_, ?_⟩, post_shared ?_⟩
    · rw [mem, tested.mem]
      exact (entryMem_frame g).readW (Region.contains_self _ _)
        (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact g.returnSeparate) (by decide)
    · rw [mxcsr, tested.mxcsr]
    · unfold CheckDomain.cdPost
      rw [value, valid]
      rfl
  · intro _
    rw [WP.seq_iff]
    refine WP.mono (restore_ok tested) ?_
    intro w restored
    obtain ⟨trace, x, run, preserved, post⟩ := fallback_run v e (restored.pre hs)
    have native := post_native post
    unfold CheckDomain.cdPost at native
    rw [restored.args.2.2.1, restored.domain g] at native
    exact ⟨trace, x, run, abi_trans (restored.abi g) preserved, post_shared native⟩

end VG.Proof.Ffdh.X86_64.VettedValidation

end

/-! ### `Ffdh.X86_64.VettedValidation.Timing`, which only this module used -/

section

/-! ### `Ffdh.X86_64.VettedValidation.PrefixTiming`, which only this module used -/

section

/-! ### `Ffdh.X86_64.VettedValidation.PublicState`, which this module and modules that import it used -/

section

/-! Shared public anchors for two imports with unrelated scratch contents. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation

def publicRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]

structure Start (a s : State) : Prop where
  pre : contract.pre s
  regs : ∀ r ∈ publicRegs, s.gpr r = a.gpr r
  domain : CheckDomain.cdDom s = CheckDomain.cdDom a
  symbol : s.syms tableSym = a.syms tableSym
  mx : s.mxcsr = a.mxcsr

private theorem singleton_sym {name : String} {words : List (BitVec 64)} {s t : State}
    (h : ∀ c ∈ [(name, words)], s.syms c.1 = t.syms c.1) :
    s.syms name = t.syms name := h (name, words) List.mem_cons_self

theorem start_of_pub {a s : State} (hs : contract.pre s)
    (hp : contract.pub a s) : Start a s := by
  have relation : (Spec.Ffdh.checkDomainContract abi 8).pub a s ∧
      ∀ c ∈ tableConsts, a.syms c.1 = s.syms c.1 := pub_consts.mp hp
  have symbols := singleton_sym (name := tableSym) (words := VG.Impl.Ffdh.VettedGroups.tableWords) relation.2
  have pubBase := relation.1
  sig_pub_keep [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi, argRegs, List.append_eq] at pubBase
  obtain ⟨rsp, mx, bytes, rdi, rsi, rdx, rcx, r8⟩ := pubBase
  refine ⟨hs, ?_, ?_, symbols.symm, mx.symm⟩
  · intro r hr
    simp only [publicRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rdi.symm
    · exact rsi.symm
    · exact rdx.symm
    · exact rcx.symm
    · exact r8.symm
    · exact rsp.symm
  · have byteEq := congrArg (List.map (BitVec.ofNat 8)) bytes
    simp only [List.map_map, Function.comp_def, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, List.map_id'] at byteEq
    exact byteEq.symm

def After (a t : State) : Prop := ∃ s, Start a s ∧ Result s t

def Ready (a t : State) : Prop := ∃ s, Start a s ∧ Restored s t

theorem Ready.pre {a t : State} (h : Ready a t) :
    (Spec.Ffdh.checkDomainContract abi 8).pre (plain t) := by
  obtain ⟨s, start, restored⟩ := h
  exact restored.pre start.pre

theorem Ready.public {a s t : State} (hs : Ready a s) (ht : Ready a t) :
    (Spec.Ffdh.checkDomainContract abi 8).pub s t := by
  obtain ⟨s0, startS, restoredS⟩ := hs
  obtain ⟨t0, startT, restoredT⟩ := ht
  have domainS := (restoredS.domain (geometry startS.pre)).trans startS.domain
  have domainT := (restoredT.domain (geometry startT.pre)).trans startT.domain
  have spS := (restoredS.keep.gpr (r := .rsp) (by decide)).trans (startS.regs .rsp (by decide))
  have spT := (restoredT.keep.gpr (r := .rsp) (by decide)).trans (startT.regs .rsp (by decide))
  sig_pub [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi, argRegs, List.append_eq]
  refine ⟨spS.trans spT.symm, (restoredS.mxcsr.trans startS.mx).trans (restoredT.mxcsr.trans startT.mx).symm,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (CheckDomain.cdDom s).map (·.toNat) = (CheckDomain.cdDom t).map (·.toNat)
    rw [domainS, domainT]
  · exact (restoredS.args.1.trans (startS.regs .rdi (by decide))).trans
      (restoredT.args.1.trans (startT.regs .rdi (by decide))).symm
  · exact (restoredS.args.2.1.trans (startS.regs .rsi (by decide))).trans
      (restoredT.args.2.1.trans (startT.regs .rsi (by decide))).symm
  · exact (restoredS.args.2.2.1.trans (startS.regs .rdx (by decide))).trans
      (restoredT.args.2.2.1.trans (startT.regs .rdx (by decide))).symm
  · exact (restoredS.args.2.2.2.1.trans (startS.regs .rcx (by decide))).trans
      (restoredT.args.2.2.2.1.trans (startT.regs .rcx (by decide))).symm
  · exact (restoredS.args.2.2.2.2.trans (startS.regs .r8 (by decide))).trans
      (restoredT.args.2.2.2.2.trans (startT.regs .r8 (by decide))).symm

end VG.Proof.Ffdh.X86_64.VettedValidation

end

end

/-! Saving arguments and scanning the table depends only on the original public domain. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation
open VG.Impl.Ffdh.VettedGroups

theorem recognize_ct (a : State) :
    RelCT isa (fun s t => Start a s ∧ Start a t) recognizeCode (fun _ _ => True) := by
  let Q := fun s : State => Context (a.gpr .rcx) (a.gpr .rdi) (a.gpr .rdx).toNat
    (CheckDomain.cdDom a) s ∧ s.syms tableSym = a.syms tableSym ∧ TableAt (a.syms tableSym) groups s
  have entryCT : RelCT isa (fun s t => Start a s ∧ Start a t) (.block entry) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (Taint.ofRegs [.rcx]) _ (by taint_decide)
    intro s t h
    apply Taint.agree_ofRegs
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact (h.1.regs .rcx (by decide)).trans (h.2.regs .rcx (by decide)).symm
  have entryWP (s : State) (h : Start a s) : WP isa (.block entry) s Q := by
    have g := geometry h.pre
    refine WP.mono_syms (entry_ok g) ?_
    rintro t ⟨base, mem, rest⟩ sym
    have context := entry_context g base mem rest
    rw [h.regs .rcx (by decide), h.regs .rdi (by decide), h.regs .rdx (by decide), h.domain] at context
    have frame : Frame [⟨s.gpr .rcx, (s.gpr .r8).toNat * 8⟩] s.mem t.mem := by
      rw [mem]; exact entryMem_frame g
    have table := consts_table_after g.consts frame rest g.writable
    rw [h.symbol] at table
    exact ⟨context, (congrFun sym tableSym).trans h.symbol, table⟩
  have fit : 0 + (groups.flatMap Group.bytes).length ≤ 17744 := by
    simpa only [Nat.zero_add, tableBytes] using
      (Nat.le_of_eq VG.Proof.Ffdh.VettedTableFacts.tableBytes_length)
  have valid : ∀ g ∈ groups, g.len < 2 ^ 31 := by
    intro g hg
    simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have scanning := (scan_ct (base := a.gpr .rcx) (src := a.gpr .rdi) (table := a.syms tableSym)
    (k := (a.gpr .rdx).toNat) (dom := CheckDomain.cdDom a) groups 0 fit valid).mono
    (P' := fun s t => Q s ∧ Q t)
    (fun _ _ h => by simpa only [BitVec.add_zero] using h) (fun _ _ h => h)
  unfold recognizeCode
  exact ((entryCT.wp (fun s t h => ⟨entryWP s h.1, entryWP t h.2⟩)).mono
    (fun _ _ h => h) (fun _ _ h => ⟨h.2.1, h.2.2⟩)).seq scanning

end VG.Proof.Ffdh.X86_64.VettedValidation

end

end

/-! The fast path and the selected general fallback preserve the API's timing policy. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MlKem.X86_64 VG.Proof.MillerRabin.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation

theorem Start.recognized_eq {a s : State} (h : Start a s) : recognized s = recognized a := by
  unfold recognized
  rw [h.regs .rdx (by decide), h.domain]

theorem After.base {a s : State} (h : After a s) : s.gpr .r9 = a.gpr .rcx := by
  obtain ⟨u, start, result⟩ := h
  exact result.context.baseReg.trans (start.regs .rcx (by decide))

theorem anchored_ct (v : RoundImpl) (e : ExpImpl) (a : State) :
    RelCT isa (fun s t => Start a s ∧ Start a t) (emittedCode v e) (fun _ _ => True) := by
  let R := fun s : State => After a s ∧ s.zf = some (recognized a == 0)
  have scanWP (s : State) (h : Start a s) : WP isa recognizeCode s (After a) :=
    WP.mono (recognize_ok (geometry h.pre)) (fun t result => ⟨s, h, result⟩)
  have scanStage : RelCT isa (fun s t => Start a s ∧ Start a t) recognizeCode
      (fun s t => After a s ∧ After a t) := ((recognize_ct a).wp (fun s t h => ⟨scanWP s h.1, scanWP t h.2⟩)).mono
    (fun _ _ h => h) (fun _ _ h => ⟨h.2.1, h.2.2⟩)
  have testCT : RelCT isa (fun s t => After a s ∧ After a t)
      (.block [.alu .test .rax (.reg .rax)]) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (Taint.ofRegs []) _ (by taint_decide)
    intro _ _ _
    exact Taint.agree_ofRegs (by simp)
  have testWP (s : State) (h : After a s) :
      WP isa (.block [.alu .test .rax (.reg .rax)]) s R := by
    obtain ⟨u, start, result⟩ := h
    refine WP.mono (test_result result) ?_
    rintro t ⟨resultT, zero⟩
    rw [start.recognized_eq] at zero
    exact ⟨⟨u, start, resultT⟩, zero⟩
  have testStage : RelCT isa (fun s t => After a s ∧ After a t)
      (.block [.alu .test .rax (.reg .rax)]) (fun s t => R s ∧ R t) := (testCT.wp (fun s t h => ⟨testWP s h.1, testWP t h.2⟩)).mono
    (fun _ _ h => h) (fun _ _ h => ⟨h.2.1, h.2.2⟩)
  have restoreCT : RelCT isa (fun s t => After a s ∧ After a t) (.block restore) (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (Taint.ofRegs [.r9]) _ (by taint_decide)
    intro s t h
    apply Taint.agree_ofRegs
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact h.1.base.trans h.2.base.symm
  have restoreWP (s : State) (h : After a s) : WP isa (.block restore) s (Ready a) := by
    obtain ⟨u, start, result⟩ := h
    exact WP.mono (restore_ok result) (fun t restored => ⟨u, start, restored⟩)
  have fallbackCT := (fallback_ct v e).mono (P' := fun s t => Ready a s ∧ Ready a t)
    (fun _ _ h => ⟨h.1.pre, h.2.pre, Ready.public h.1 h.2⟩) (fun _ _ h => h)
  have fallbackStage := ((restoreCT.wp (fun s t h => ⟨restoreWP s h.1, restoreWP t h.2⟩)).mono
    (fun _ _ h => h) (fun _ _ h => ⟨h.2.1, h.2.2⟩)).seq fallbackCT
  have choice : RelCT isa (fun s t => R s ∧ R t)
      (.ite .ne (.block [.mov32 .rax (.imm 1)]) (.seq (.block restore) (CheckDomain.domainCode v e)))
      (fun _ _ => True) := by
    apply RelCT.ite (fun s t h => by simp only [eval, h.1.2, h.2.2])
    · apply RelCT.taint (A := taint) (Taint.ofRegs []) _ (by taint_decide)
      intro _ _ _
      exact Taint.agree_ofRegs (by simp)
    · exact fallbackStage.mono (fun _ _ h => ⟨h.1.1.1, h.1.2.1⟩) (fun _ _ h => h)
  exact scanStage.seq (testStage.seq choice)

theorem constantTime (v : RoundImpl) (e : ExpImpl) : ConstantTime isa contract.pre contract.pub (emittedCode v e) := by
  intro s t ts tt u w hs ht hp es et
  have left : Start s s := ⟨hs, fun _ _ => rfl, rfl, rfl, rfl⟩
  exact (anchored_ct v e s s t ts tt u w ⟨left, start_of_pub ht hp⟩ es et).1

end VG.Proof.Ffdh.X86_64.VettedValidation

end

end

/-! ### `Ffdh.X86_64.VettedValidation.Sat`, which only this module used -/

section

/-! A concrete SysV caller satisfies the unchanged signature with the shared constants. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation
open VG.Impl.Ffdh.VettedGroups

private def satState (words : List (BitVec 64)) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 128 | .rdx => 64 | .rcx => 0x4000 | .r8 => 1056
    | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := constMem 0x100000 words
  rd := [⟨0x1000, 128⟩, ⟨0x100000, 17744⟩]
  wr := [⟨0x4000, 8448⟩]
  syms _ := 0x100000

private theorem satPre (words : List (BitVec 64)) {n : Nat} (hn : n = 8 ∨ n = 32) :
    (Spec.Ffdh.checkDomainContract abi n).pre (stripConsts [(tableSym, words)] (satState words)) := by
  rcases hn with rfl | rfl
  all_goals
    sig_pre [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi, argRegs,
      List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid, Spec.Rsa.scratchWords]
    repeat' apply And.intro
    all_goals first | rfl | decide | (apply Region.disjoint_of_sep; decide)

private theorem satLayout (words : List (BitVec 64)) (size : words.length = 2218) :
    (satState words).rd.drop ((satState words).rd.length - 1) =
      constRegs [(tableSym, words)] (satState words) := by
  simp only [constRegs, Abi.constRegions, satState, List.map_cons, List.map_nil, size]
  rfl

private theorem satHeld (words : List (BitVec 64)) (size : words.length = 2218) :
    Abi.constsHeld (satState words).mem (satState words).syms [(tableSym, words)] := by
  intro c hc i hi
  obtain rfl := List.mem_singleton.mp hc
  exact constMem_held 0x100000 words (by rw [size]; decide) i hi

private theorem fixedGeometry :
    (0x100000 : Addr).toNat + 17744 ≤ 2 ^ 64 ∧
    (⟨0x100000, 17744⟩ : Region).Disjoint ⟨0x4000, 8448⟩ ∧
    (⟨0x100000, 17744⟩ : Region).Disjoint ⟨0x8000, 8⟩ ∧
    (⟨0x100000, 17744⟩ : Region).Disjoint ⟨(0x8000 : Addr) - BitVec.ofNat 64 8, 8⟩ ∧
    (⟨0x100000, 17744⟩ : Region).Disjoint ⟨(0x8000 : Addr) - BitVec.ofNat 64 32, 32⟩ := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  all_goals exact Region.disjoint_of_sep (by decide)

private theorem satRegions (words : List (BitVec 64)) (size : words.length = 2218) {n : Nat} (hn : n = 8 ∨ n = 32) :
    ∀ r ∈ constRegs [(tableSym, words)] (satState words),
      r.base.toNat + r.len ≤ 2 ^ abi.ptrBits ∧
      (∀ q ∈ (satState words).wr, r.Disjoint q) ∧
      ∀ q ∈ abi.reserved n (satState words), r.Disjoint q := by
  intro r hr
  simp only [constRegs, Abi.constRegions, List.mem_map, List.mem_singleton] at hr
  obtain ⟨c, rfl, rfl⟩ := hr
  rw [size]
  refine ⟨fixedGeometry.1, ?_, ?_⟩
  · intro q hq
    change q ∈ ([⟨0x4000, 8448⟩] : List Region) at hq
    obtain rfl := List.mem_singleton.mp hq
    exact fixedGeometry.2.1
  · intro q hq
    rcases hn with rfl | rfl
    · change q ∈ ([⟨0x8000, 8⟩, ⟨(0x8000 : Addr) - BitVec.ofNat 64 8, 8⟩] : List Region) at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact fixedGeometry.2.2.1
      · obtain rfl := List.mem_singleton.mp hq
        exact fixedGeometry.2.2.2.1
    · change q ∈ ([⟨0x8000, 8⟩, ⟨(0x8000 : Addr) - BitVec.ofNat 64 32, 32⟩] : List Region) at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact fixedGeometry.2.2.1
      · obtain rfl := List.mem_singleton.mp hq
        exact fixedGeometry.2.2.2.2

private theorem satConsts (words : List (BitVec 64)) (size : words.length = 2218) {n : Nat} (hn : n = 8 ∨ n = 32) :
    ConstsOk [(tableSym, words)] n (satState words) :=
  ⟨satLayout words size, satHeld words size, satRegions words size hn, fun r hr => by
    simp only [constRegs, Abi.constRegions, List.mem_map, List.mem_singleton] at hr
    obtain ⟨c, rfl, rfl⟩ := hr
    exact (by decide : (0x100000 : BitVec 64).toNat % 64 = 0)⟩

private theorem satAux (words : List (BitVec 64)) (size : words.length = 2218) {n : Nat} (hn : n = 8 ∨ n = 32) :
    ∃ s, (Spec.Ffdh.checkDomainContract (abi.withConsts [(tableSym, words)]) n).pre s :=
  ⟨satState words, pre_consts.mpr ⟨satPre words hn, satConsts words size hn⟩⟩

theorem sat : ∃ s, contract.pre s :=
  satAux tableWords VG.Proof.Ffdh.VettedTableFacts.tableWords_length (.inl rfl)

/-- With at most 32 bytes of stack. -/
theorem sat_le {n : Nat} (hn : n ≤ 32) : ∃ s, (Spec.Ffdh.checkDomainContract (abi.withConsts tableConsts) n).pre s :=
  (satAux tableWords VG.Proof.Ffdh.VettedTableFacts.tableWords_length (.inr rfl)).imp fun _ h =>
    Sig.pre_consts_mono (sig := Spec.Ffdh.checkDomainSig) (n' := 32) (post := fun _ _ _ _ _ _ _ _ => True)
      (by decide) (by decide) hn (by decide) h

end VG.Proof.Ffdh.X86_64.VettedValidation

end

end

/-! Every selected Montgomery backend inherits the same certified standard-domain fast path. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MillerRabin.X86_64

theorem verified (v : RoundImpl) (e : ExpImpl) : Verified target (emittedCode v e) contract :=
  ⟨correct v e, constantTime v e, sat⟩

end VG.Proof.Ffdh.X86_64.VettedValidation
