module

public import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
public import VerifiedGarbage.Impl.Ffdh.X86_64.Exchange
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTDefs
public import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
public import VerifiedGarbage.Proof.Ffdh.X86_64.Exchange.Arithmetic
public import VerifiedGarbage.Proof.Ffdh.X86_64.Exchange.StagesCT
public import VerifiedGarbage.Proof.Ffdh.X86_64.ExpImpl
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Backend
public import VerifiedGarbage.Spec.Ffdh.Contract
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.X86_64.CTMain
import VerifiedGarbage.Proof.Bignum.X86_64.CallPost
import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTExp
import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTSetupLoad
import VerifiedGarbage.Proof.Bignum.X86_64.Template
import VerifiedGarbage.Proof.Ffdh.Domain
import VerifiedGarbage.Proof.Ffdh.X86_64.Exchange.Output
import VerifiedGarbage.Proof.Ffdh.X86_64.Exchange.OutputCT
import VerifiedGarbage.Proof.Ffdh.X86_64.Exit
import VerifiedGarbage.Proof.Ffdh.X86_64.FrontCT
import VerifiedGarbage.Proof.Ffdh.X86_64.Moves
import VerifiedGarbage.Proof.Ffdh.X86_64.R2
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.RsaKeyGen.Hdr
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Impl.Ffdh.X86_64.Exchange
meta import VerifiedGarbage.Proof.Bignum.Octets
meta import VerifiedGarbage.Proof.Bignum.X86_64.CTMain
meta import VerifiedGarbage.Proof.Bignum.X86_64.CallPost
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTDefs
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTExp
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTSetupLoad
meta import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
meta import VerifiedGarbage.Proof.Bignum.X86_64.Template
meta import VerifiedGarbage.Proof.Ffdh.X86_64.FrontCT
meta import VerifiedGarbage.Proof.Ffdh.X86_64.R2
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
meta import VerifiedGarbage.Proof.RsaKeyGen.Hdr
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified

/-! # FFDH exchange on x86-64: public precomputation -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

private def CH (p : ExP) (s : State) : Prop :=
  C1 p s ∧ s.gpr .r12 = BitVec.ofNat 64 p.w ∧ s.gpr .r10 = off (off p.B (inner p.w)) (slot p.w aN)

private theorem head_ok (p : ExP) (s : State) (h : C1 p s) : WP isa (.block r2Head) s (CH p) := by
  obtain ⟨⟨xb, mi, hb, hc, hv⟩, hm⟩ := h
  refine WP.mono (r2Head_ok hc.good (Nat.le_refl _)) fun t ⟨h12, h10, hmem, k⟩ => ?_
  exact ⟨⟨⟨xb, mi, hb.keep (by rw [hmem]; exact InScr.refl _ _ _) k (fun _ _ => by rw [hmem]),
    hc.of_frm (rs := []) (by rw [hmem]; exact Frm.refl _ _ _) (fun _ hr => by simp at hr) k.2.2 (k.gpr (by decide)),
    ⟨by rw [hmem]; exact hv.n, by rw [hmem]; exact hv.inv, by rw [hmem]; exact hv.one⟩⟩, hm⟩, h12, h10⟩

private theorem entered_r2 {p : ExP} {s : State} {xb : List Byte} {mi : BitVec 64}
    (hb : Base p xb s) (hc : SubCtx s p.B p.Z (inner p.w) p.w p.w mi)
    (hv : XVals s p.B (inner p.w) p.w mi p.P) (hm : p.mv = true)
    (h12 : s.gpr .r12 = BitVec.ofNat 64 p.w) (h10 : s.gpr .r10 = off (off p.B (inner p.w)) (slot p.w aN)) :
    R2Pre ⟨⟨off p.B (inner p.w), slot p.w 8, p.w, mi⟩, p.P⟩ s := by
  have ew : 8 * p.w ≤ p.k + 7 ∧ p.k ≤ 8 * p.w := by unfold ExP.w; omega_using []
  have hk := hb.k1
  have hk' := hb.k2
  obtain ⟨ho, _, hlo⟩ := valid_facts hm hk
  exact ⟨⟨hc.good, Nat.le_refl _⟩, show 2 ≤ p.w by omega_using [ew, hk], show p.w < 2 ^ 30 by omega_using [ew, hk'], hv.n, hv.inv, h12, h10, ho, hlo⟩

private theorem ch_r2 {s₁ s₂ : State} (h : Two CH s₁ s₂) : Two R2Pre s₁ s₂ := by
  refine two_bind (fun p t₁ t₂ h₁ h₂ => ?_) h
  obtain ⟨⟨⟨xb₁, mi₁, hb₁, hc₁, hv₁⟩, hm⟩, h12₁, h10₁⟩ := h₁
  obtain ⟨⟨⟨xb₂, mi₂, hb₂, hc₂, hv₂⟩, _⟩, h12₂, h10₂⟩ := h₂
  have ew : 8 * p.w ≤ p.k + 7 ∧ p.k ≤ 8 * p.w := by unfold ExP.w; omega_using []
  have hk := hb₁.k1
  have ho := (valid_facts hm hk).1
  obtain rfl := xvals_minv (show 1 ≤ p.w by omega_using [ew, hk]) ho hv₁ hv₂
  exact ⟨_, entered_r2 hb₁ hc₁ hv₁ hm h12₁ h10₁, entered_r2 hb₂ hc₂ hv₂ hm h12₂ h10₂⟩

theorem r2_ct (M : Mont) (R : R2Impl M) : RelCT isa (Two C1) (.seq (.block r2Head) R.code) (Two C2) := by
  refine two_post (RelCT.seq (R := Two CH)
    (two_piece [.rdi] (pins_rdiB (fun p => off p.B (inner p.w))
      fun _ _ h => by obtain ⟨⟨_, _, _, hc, _⟩, _⟩ := h; exact hc.rdi) (by taint_decide) head_ok)
    (R.ct.mono (fun _ _ h => ch_r2 h) fun _ _ h => h)) ?_
  intro p s h
  obtain ⟨⟨xb, hh⟩, hm⟩ := h
  exact WP.mono (entered_ready M R hh hm) fun _ ⟨hr, _⟩ => ⟨xb, hr⟩

end VG.Proof.Ffdh.X86_64.Exchange

end

/-! # Instruction safety of the x86-64 FFDH exchange -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Proof.MillerRabin.X86_64 VG.Proof.Ffdh.X86_64
open VG.Impl.Bignum.X86_64 VG.Impl.Ffdh.X86_64.Domain
open VG.Impl.Rsa.X86_64
open VG.Proof.Bignum.X86_64 (inlineOk_seqs inline_seqs inline_of_noCalls map_inline_of_noCalls allInstrs_inline)

private def codeWith (mul : Nat → Nat → Nat → Prog isa) (ex : Nat → Nat → List (Prog isa))
    (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  VG.Impl.Ffdh.X86_64.Domain.Exchange.code mul ex (.seq (.block r2Head) (R2Words.choice mul sh))

private theorem template_instrs (p : Instr → Bool) (mul : Nat → Nat → Nat → Prog isa)
    (ex : Nat → Nat → List (Prog isa))
    (hp : (codeWith (fun _ _ _ => .block []) (fun _ _ => [])).allInstrs p = true)
    (hm : ∀ o a b, (mul o a b).allInstrs p = true) (he : (ex sX sXl).all (fun c => c.allInstrs p) = true) :
    (codeWith mul ex).allInstrs p = true := by
  unfold codeWith VG.Impl.Ffdh.X86_64.Domain.Exchange.code
    VG.Impl.Ffdh.X86_64.Domain.Exchange.body VG.Impl.Ffdh.X86_64.Domain.Exchange.main
    pow R2Words.choice R2Words.fast R2Words.old VG.Impl.Bignum.X86_64.Public.R2Squares.run
    VG.Impl.Bignum.X86_64.Public.R2Squares.init VG.Impl.Bignum.X86_64.Public.R2Squares.next at hp ⊢
  repeat' first
    | rw [all_seqs] at *
    | rw [i_seq] at *
    | rw [i_ite] at *
    | rw [i_loop] at *
    | rw [List.all_append] at *
    | rw [List.all_cons] at *
  repeat' rw [hm]
  rw [he]
  repeat' rw [i_empty] at hp
  exact hp

/-- The template's calls can be inlined if `mul`'s and `ex`'s can. -/
private theorem template_inlineOk (mul : Nat → Nat → Nat → Prog isa) (ex : Nat → Nat → List (Prog isa))
    (hp : (codeWith (fun _ _ _ => .block []) (fun _ _ => []) .call).InlineOk = true)
    (hm : ∀ o a b, (mul o a b).InlineOk = true) (he : (ex sX sXl).all Code.InlineOk = true) :
    (codeWith mul ex .call).InlineOk = true := by
  unfold codeWith VG.Impl.Ffdh.X86_64.Domain.Exchange.code
    VG.Impl.Ffdh.X86_64.Domain.Exchange.body VG.Impl.Ffdh.X86_64.Domain.Exchange.main
    pow R2Words.choice R2Words.fast R2Words.old VG.Impl.Bignum.X86_64.Public.R2Squares.run
    VG.Impl.Bignum.X86_64.Public.R2Squares.init VG.Impl.Bignum.X86_64.Public.R2Squares.next at hp ⊢
  repeat' first
    | rw [inlineOk_seqs] at *
    | rw [k_seq] at *
    | rw [k_ite] at *
    | rw [k_loop] at *
    | rw [List.all_append] at *
    | rw [List.all_cons] at *
  repeat' rw [hm]
  rw [he]
  repeat' rw [k_empty] at hp
  exact hp

/-- The template's only calls of its own are of `R² mod p`'s code. -/
private theorem template_inline (mul : Nat → Nat → Nat → Prog isa) (ex ex' : Nat → Nat → List (Prog isa))
    (he : @List.map (Code Instr Cond) (Prog isa) (@Code.inline Instr Cond) (ex sX sXl) = ex' sX sXl) :
    (codeWith mul ex .call).inline = codeWith (fun o a b => (mul o a b).inline) ex' := by
  unfold codeWith VG.Impl.Ffdh.X86_64.Domain.Exchange.code
    VG.Impl.Ffdh.X86_64.Domain.Exchange.body VG.Impl.Ffdh.X86_64.Domain.Exchange.main
    pow R2Words.choice R2Words.fast R2Words.old VG.Impl.Bignum.X86_64.Public.R2Squares.run
    VG.Impl.Bignum.X86_64.Public.R2Squares.init VG.Impl.Bignum.X86_64.Public.R2Squares.next
  simp only [Code.inline, inline_seqs, List.map_append, List.map_cons, List.map_nil, he]
  simp (disch := decide) only [inline_of_noCalls, map_inline_of_noCalls]

/-- The template loads MXCSR only where `ex` restores it. -/
private theorem template_ctl (mul : Nat → Nat → Nat → Prog isa) (ex : Nat → Nat → List (Prog isa))
    (hm : ∀ o a b, (mul o a b).allInstrs (fun i => !loadsMxcsr i) = true) (he : (ex sX sXl).all ctlOk = true) :
    ctlOk (codeWith mul ex) = true := by
  unfold codeWith VG.Impl.Ffdh.X86_64.Domain.Exchange.code
    VG.Impl.Ffdh.X86_64.Domain.Exchange.body VG.Impl.Ffdh.X86_64.Domain.Exchange.main
    pow R2Words.choice R2Words.fast R2Words.old VG.Impl.Bignum.X86_64.Public.R2Squares.run
    VG.Impl.Bignum.X86_64.Public.R2Squares.init VG.Impl.Bignum.X86_64.Public.R2Squares.next
  -- `ctl_tac hm he`, with the multiplication's lemma tried reducibly: elsewhere it fails only
  -- after unfolding the node's code.
  repeat' first
    | with_reducible exact he
    | with_reducible exact ctlOk_of_noLoad (hm _ _ _)
    | decide +kernel
    | (with_reducible apply ctlOk_seqs_of
       simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
       try and_intros)
    | apply ctlOk_seq_of
    | apply ctlOk_ite_of
    | apply ctlOk_loop_of

/-- The function as proven: `mont.mm` inline. -/
def exchangeInline (v : RoundImpl) (e : ExpImpl) : Prog isa :=
  VG.Impl.Ffdh.X86_64.Domain.Exchange.code v.mont.mm (e.codeI v.mont.mm)
    (.seq (.block r2Head) (R2Words.choice v.mont.mm))

/-- The function as emitted: `mm`, which inlines to `exchangeInline`. -/
def exchangeCode (v : RoundImpl) (e : ExpImpl) : Prog isa :=
  VG.Impl.Ffdh.X86_64.Domain.Exchange.code v.mm (e.code v.mm) (.seq (.block r2Head) (R2Words.choice v.mm .call))

theorem exchangeCode_inline (v : RoundImpl) (e : ExpImpl) : (exchangeCode v e).inline = exchangeInline v e := by
  have h := template_inline v.mm (e.code v.mm) (e.codeI fun o a b => (v.mm o a b).inline)
    (e.inline v.mm _ _ ⟨rfl, rfl⟩)
  simp only [v.mmInline] at h
  exact h

theorem exchangeCode_inlineOk (v : RoundImpl) (e : ExpImpl) : (exchangeCode v e).InlineOk = true :=
  template_inlineOk v.mm _ (by decide +kernel) v.mmOk (e.inlineOk v.mm v.mmOk _ _ ⟨rfl, rfl⟩)

theorem exchangeInline_ctl (v : RoundImpl) (e : ExpImpl) : ctlOk (exchangeInline v e) = true :=
  template_ctl _ _ (mul_and_left v.arithSafe) (e.ctl _ (mul_and_left v.arithSafe) _ _ ⟨rfl, rfl⟩)

theorem exchangeCode_sp (v : RoundImpl) (e : ExpImpl) :
    (exchangeCode v e).all (fun i => !isa.writesSp i) = true := by
  apply Code.all_of_allInstrs
  rw [← allInstrs_inline, exchangeCode_inline]
  exact template_instrs _ _ _ (by decide +kernel) (mul_and_right v.arithSafe)
    (e.spSafe _ (mul_and_right v.arithSafe) _ _ ⟨rfl, rfl⟩)

/-- It never writes `rbp`. -/
theorem exchangeInline_fp (v : RoundImpl) (e : ExpImpl) : noFp (exchangeInline v e) = true :=
  Code.all_of_allInstrs (template_instrs _ _ _ (by decide +kernel) v.montFp (e.fp _ v.montFp _ _ ⟨rfl, rfl⟩))

end VG.Proof.Ffdh.X86_64.Exchange

end

/-! # FFDH exchange on x86-64: correctness and ABI -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/X86_64/Exchange/Main.lean`, which only this module imported.
section

/-! # FFDH exchange on x86-64: compose the arithmetic and output -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Rsa.X86_64.Crt (leave)

theorem StepPost.trans {p : ExP} {s u t : State} {P Q : State → Prop}
    (h : StepPost p s P u) (h' : StepPost p u Q t) : StepPost p s Q t :=
  ⟨h'.1, h.2.1.trans h'.2.1, fun i hi => (h'.2.2.1 i hi).trans (h.2.2.1 i hi),
    keep_trans h.2.2.2 h'.2.2.2⟩

def RunFrame (p : ExP) (m m' : Mem) : Prop :=
  ∀ x, p.Z ≤ ofs p.B x → (∀ i < p.k, x ≠ p.op + BitVec.ofNat 64 i) → m' x = m x

def MainPost (p : ExP) (xb : List Byte) (s t : State) : Prop :=
  Spec.Rsa.bytesAt t.mem p.op p.k = Spec.Rsa.i2osp (if p.fl xb then p.z xb else 0) p.k ∧
    t.gpr .rax = bit (p.fl xb) ∧ t.gpr .rdi = p.B ∧ RunFrame p s.mem t.mem ∧
    (∀ i < 6, word t.mem p.B (8 * i) = word s.mem p.B (8 * i)) ∧
    Keep (.rdi :: mmRegs) s t

private theorem main_eq (M : Mont) (E : CrtExpL M) (R : R2Impl M) :
    VG.Impl.Ffdh.X86_64.Domain.Exchange.main M.mm E.code (.seq (.block r2Head) R.code) =
      seqs ((([.block VG.Impl.Rsa.X86_64.head] : List (Prog isa)) ++ pSetup) ++
        (([.seq (.block r2Head) R.code] : List (Prog isa)) ++
          (pow M.mm E.code sY sK sX sXl ++ (range aY ++
            ([.block VG.Impl.Ffdh.X86_64.Domain.Exchange.finBlk, storeBE,
              .block [.mov .rax (.mem (hdr sF)), leave]] : List (Prog isa)))))) := by
  simp only [VG.Impl.Ffdh.X86_64.Domain.Exchange.main, List.append_assoc]

theorem main_ok (M : Mont) (E : CrtExpL M) (R : R2Impl M) {p : ExP} {xb : List Byte} {s : State}
    (hb : Base p xb s) (hdi : s.gpr .rdi = p.B) (hm : p.mv = true) :
    WP isa (VG.Impl.Ffdh.X86_64.Domain.Exchange.main M.mm E.code (.seq (.block r2Head) R.code)) s
      (MainPost p xb s) := by
  rw [main_eq]
  refine wp_seqs_append (by simp [pSetup]) (by simp) (WP.mono (setup_entered hb hdi hm) fun u₁ h₁ => ?_)
  refine wp_seqs_cons (by simp [pow]) (WP.mono (entered_ready M R h₁.1 hm) fun u₂ h₂ => ?_)
  refine wp_seqs_append (a := pow M.mm E.code sY sK sX sXl) (by simp [pow]) (by simp [range, gt1, ltArr, cmpArr])
    (WP.mono (ready_value M E h₂.1) fun u₃ h₃ => ?_)
  refine wp_seqs_append (a := range aY) (by simp [range, gt1, ltArr, cmpArr]) (by simp)
    (WP.mono (value_checked h₃.1) fun u₄ h₄ => ?_)
  have H := ((h₁.trans h₂).trans h₃).trans h₄
  exact WP.mono (output_ok h₄.1) fun t ⟨hb, ha, hd, hf, hs, k⟩ =>
    ⟨hb, ha, hd, fun x hx hi => (hf x hi).trans (H.2.1 x hx),
      fun i hi => (hs i hi).trans (H.2.2.1 i hi), keep_trans H.2.2.2 k⟩

end VG.Proof.Ffdh.X86_64.Exchange
end

end

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Spec.Ffdh

/-- Convert the arithmetic's range flag and encoding to the shared operation. -/
theorem main_post {s u t : State} (c : ExCtx s) (hb : Base (exOf s) (exX s) u)
    (hm : (exOf s).mv = true) (h : MainPost (exOf s) (exX s) u t) : exPost s t := by
  intro hd hpv
  have hpk : (domainOf (exOf s).k (exOf s).dom).p = (exOf s).P :=
    rfl
  have hp1 := valid_facts hm hb.k1
  have hlo : 256 ^ ((exOf s).k - 1) ≤ (exOf s).P := by
    have := hm
    unfold ExP.mv Spec.Rsa.modulusValid at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hhi : (exOf s).P < 256 ^ (exOf s).k := by
    have := os2ip_lt (exOf s).pb
    rw [hb.plen] at this
    exact this
  have hk := octets_bitLength (by have := hb.k1; omega_using [this]) hlo hhi
  have hfl : (exOf s).fl (exX s) ↔ (1 < (exOf s).z (exX s) ∧ (exOf s).z (exX s) < (exOf s).P - 1) := by
    unfold ExP.fl
    rw [lt_pm1 hp1.1]
  change Spec.Rsa.written t.mem (exOf s).op (s.gpr .rsi).toNat ((t.gpr .rax).setWidth 32)
    (exchangeOp (domainOf (exOf s).k (exOf s).dom) (Spec.Rsa.os2ip (exX s)) (Spec.Rsa.os2ip (exOf s).yb))
  change publicValid ⟨domainOf (exOf s).k (exOf s).dom, Spec.Rsa.os2ip (exOf s).yb⟩ = true at hpv
  rw [c.ol]
  change Spec.Rsa.written t.mem (exOf s).op (exOf s).k ((t.gpr .rax).setWidth 32)
    (exchangeOp (domainOf (exOf s).k (exOf s).dom) (Spec.Rsa.os2ip (exX s)) (Spec.Rsa.os2ip (exOf s).yb))
  rw [exchangeOp_eq (k := (exOf s).k) hpv (by rw [hpk]; have := hp1.2.1; omega_using [hp1])
    (by rw [hpk]; exact hk), h.2.1]
  rw [hpk]
  by_cases hf : 1 < (exOf s).z (exX s) ∧ (exOf s).z (exX s) < (exOf s).P - 1
  · rw [ite_eq_left hf]
    exact ⟨by unfold bit; rw [ite_eq_left (hfl.mpr hf)]; rfl,
      by rw [h.1, ite_eq_left (hfl.mpr hf)]⟩
  · rw [ite_eq_right hf]
    exact ⟨by unfold bit; rw [ite_eq_right (mt hfl.mp hf)]; rfl,
      by rw [h.1, ite_eq_right (mt hfl.mp hf), i2osp_zero']⟩

/-- The body has not yet restored the six ABI registers. -/
theorem body_ok (M : Mont) (E : CrtExpL M) (R : R2Impl M) {s : State} (hpre : exPre s) :
    WP isa (VG.Impl.Ffdh.X86_64.Domain.Exchange.body M.mm E.code (.seq (.block r2Head) R.code)) s fun t =>
      exPost s t ∧ t.gpr .rdi = (exOf s).B ∧ RunFrame (exOf s) s.mem t.mem ∧
      (∀ i < 6, word t.mem (exOf s).B (8 * i) = s.gpr (saved.getD i .rax)) ∧ Keep (.rdi :: mmRegs) s t := by
  have c := exCtx_of hpre
  unfold VG.Impl.Ffdh.X86_64.Domain.Exchange.body
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (entry_base c) fun u ⟨hb, hdi, hi, hs, k⟩ => ?_
  refine WP.mono (dom_base hb hdi) fun v ⟨hb', hz, hd, hi', hs', k'⟩ => ?_
  have H := hi.trans hi'
  have K := keep_trans k k'
  have hS : ∀ i < 6, word v.mem (exOf s).B (8 * i) = s.gpr (saved.getD i .rax) :=
    fun i hi => (hs' i hi).trans (hs i hi)
  refine WP.ite (!(exOf s).mv) (by simp [eval, hz]) (fun hf => ?_) (fun hf => ?_)
  · have hm : (exOf s).mv = false := by simpa only [Bool.not_eq_true'] using hf
    refine WP.mono (ret_ok v (r := 0) (by decide)) fun t ⟨_, hmem, kk⟩ =>
      ⟨?_, (kk.gpr (by decide)).trans hd, (fun x hx _ => by rw [hmem]; exact H x hx),
        (fun i hi => by rw [hmem]; exact hS i hi), keep_trans K (kk.mono (by decide))⟩
    intro hv _
    have hm' := domainValid_mod hv
    have hp : (domainOf (exOf s).k (exOf s).dom).p = (exOf s).P := rfl
    change Spec.Rsa.modulusValid (domainOf (exOf s).k (exOf s).dom).p (exOf s).k = true at hm'
    rw [hp] at hm'
    change (exOf s).mv = true at hm'
    rw [hm] at hm'
    contradiction
  · have hm : (exOf s).mv = true := by simpa only [Bool.not_eq_false'] using hf
    exact WP.mono (main_ok M E R hb' hd hm) fun t hh =>
      ⟨main_post c hb' hm hh, hh.2.2.1, (fun x hx ho => (hh.2.2.2.1 x hx ho).trans (H x hx)),
        (fun i hi => (hh.2.2.2.2.1 i hi).trans (hS i hi)), keep_trans K hh.2.2.2.2.2⟩

/-- The full operation, including return-address protection and MXCSR. -/
theorem ex_correct (M : Mont) (E : CrtExpL M) (R : R2Impl M)
    (hmx : ctlOk (VG.Impl.Ffdh.X86_64.Domain.Exchange.code M.mm E.code (.seq (.block r2Head) R.code)) = true) (hfp : noFp (VG.Impl.Ffdh.X86_64.Domain.Exchange.code M.mm E.code (.seq (.block r2Head) R.code)) = true) (s : State) (h : exContract.pre s) :
    ∃ tr t, Exec isa (VG.Impl.Ffdh.X86_64.Domain.Exchange.code M.mm E.code (.seq (.block r2Head) R.code)) s tr t ∧
      abiPreserved s t ∧ exContract.post s t := by
  have hpre := h
  have c := exCtx_of h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRetOut, _, _, _, hRetScr, _⟩ := h
  suffices hw : WP isa (VG.Impl.Ffdh.X86_64.Domain.Exchange.code M.mm E.code (.seq (.block r2Head) R.code)) s
      fun t => gprPreservedButFp s t ∧ exContract.post s t by
    obtain ⟨tr, t, he, hg, hp⟩ := hw
    exact ⟨tr, t, he, abiPreserved_of_ctl hmx he (hg.of_fp (Exec.fp hfp he)), hp⟩
  unfold VG.Impl.Ffdh.X86_64.Domain.Exchange.code
  refine WP.seq (WP.mono (body_ok M E R hpre) fun u ⟨hp, hd, hf, hs, k⟩ => ?_)
  have hZ := c.hZ
  have hk := c.k1
  refine WP.mono (exit_ok (c.hs.congr k.2.2) hd (by omega_using [hZ]) hs)
    fun t ⟨hRestore, hm, kk⟩ => ⟨⟨?_, ?_⟩, ?_⟩
  · intro r hr hne
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hRestore _ (by decide) (by decide)
    · exact absurd rfl hne
    · exact (kk.gpr (by decide)).trans (k.gpr (by decide))
    · exact hRestore _ (by decide) (by decide)
    · exact hRestore _ (by decide) (by decide)
    · exact hRestore _ (by decide) (by decide)
    · exact hRestore _ (by decide) (by decide)
  · rw [hm]
    apply Mem.readW_congr
    intro i hi
    refine hf _ (out_scr hRetScr (contains_byte (s.gpr .rsp) hi (by decide))) ?_
    intro j hj he
    have hx := out_scr hRetOut (contains_byte (s.gpr .rsp) hi (by decide))
    rw [he] at hx
    change (s.gpr .rsi).toNat ≤ ofs (s.gpr .rdi) (s.gpr .rdi + BitVec.ofNat 64 j) at hx
    have hj64 : j < 2 ^ 64 := by
      have hk2 := c.k2
      change j < (s.gpr .r8).toNat at hj
      omega_using [hj]
    have ho : ofs (s.gpr .rdi) (s.gpr .rdi + BitVec.ofNat 64 j) = j := by
      change (s.gpr .rdi + BitVec.ofNat 64 j - s.gpr .rdi).toNat = j
      exact Mem.sub_ofNat_toNat _ hj64
    rw [ho] at hx
    have := c.ol
    dsimp only [exOf] at hj
    omega_arith
  · intro hv hy
    change Spec.Rsa.written t.mem _ _ _ _
    rw [hm, kk.gpr (show .rax ∉ saved by decide)]
    exact hp hv hy

end VG.Proof.Ffdh.X86_64.Exchange

end

/-! ### `Ffdh.X86_64.Exchange.Verified`, which only this module used -/

section

/-! ### `Ffdh.X86_64.Exchange.CT`, which only this module used -/

section

/-! # FFDH exchange on x86-64: constant time -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Rsa.X86_64.Crt (leave)

theorem main_ct (M : Mont) (E : CrtExpL M) (R : R2Impl M) (hE : ExpCTL E sX sXl) :
    RelCT isa (Two fun p s => CE p s ∧ isa.eval .ne s = some false)
      (VG.Impl.Ffdh.X86_64.Domain.Exchange.main M.mm E.code (.seq (.block r2Head) R.code)) fun _ _ => True := by
  rw [main_eq]
  refine RelCT.seqs_append (by simp [pSetup]) (by simp) (RelCT.seq (R := Two C1)
    (two_post (two_map ExP.d ce_setup setup_ct) ce_c1) ?_)
  refine seqs_cons_ct (by simp [pow]) (RelCT.seq (r2_ct M R) ?_)
  refine RelCT.seqs_append (a := pow M.mm E.code sY sK sX sXl) (by simp [pow]) (by simp [range, gt1, ltArr, cmpArr])
    (RelCT.seq (R := Two C3)
      (two_post (two_map ExP.pw c2_ps0 (pow_ct M E (loadArr_ct (by decide) (by taint_decide) (by taint_decide))
        hE (by taint_decide) (by taint_decide) (by taint_decide))) (c2_c3 M E)) ?_)
  exact RelCT.seqs_append (by simp [range, gt1, ltArr, cmpArr]) (by simp) (RelCT.seq
    (two_post (two_map ExP.ws c3_good (range_ct (by decide) (by decide) (by taint_decide) (by taint_decide)
      (by taint_decide))) c3_c4) output_ct)

theorem body_ct (M : Mont) (E : CrtExpL M) (R : R2Impl M) (hE : ExpCTL E sX sXl) :
    RelCT isa (Two CR) (VG.Impl.Ffdh.X86_64.Domain.Exchange.body M.mm E.code (.seq (.block r2Head) R.code))
      fun _ _ => True := by
  unfold VG.Impl.Ffdh.X86_64.Domain.Exchange.body
  refine RelCT.seq (R := Two CE) (RelCT.block_append (RelCT.seq entry_ct
    (two_post (two_map ExP.d e1_dhp domHead_ct) e1_ce))) ?_
  exact two_ite (fun _ _ _ h₁ h₂ => by rw [ce_eval h₁, ce_eval h₂])
    (two_taint [] (fun _ _ _ _ _ _ h => absurd h List.not_mem_nil) (by taint_decide)) (main_ct M E R hE)

theorem code_ct (M : Mont) (E : CrtExpL M) (R : R2Impl M) (hE : ExpCTL E sX sXl) :
    RelCT isa (Two CR) (VG.Impl.Ffdh.X86_64.Domain.Exchange.code M.mm E.code (.seq (.block r2Head) R.code))
      fun _ _ => True := by
  unfold VG.Impl.Ffdh.X86_64.Domain.Exchange.code
  refine RelCT.seq (R := Two fun (p : ExP) s => s.gpr .rdi = p.B)
    (two_post (body_ct M E R hE) fun p s h =>
      WP.mono (body_ok M E R h.1) fun t ⟨_, hd, _⟩ => by rw [h.2] at hd; exact hd)
    (two_taint [.rdi] (pins_rdiB ExP.B fun _ _ h => h) (by taint_decide))

theorem ex_constantTime (M : Mont) (E : CrtExpL M) (R : R2Impl M) (hE : ExpCTL E sX sXl) :
    ConstantTime isa exContract.pre exContract.pub
      (VG.Impl.Ffdh.X86_64.Domain.Exchange.code M.mm E.code (.seq (.block r2Head) R.code)) := by
  refine RelCT.constantTime ((code_ct M E R hE).mono (fun s₁ s₂ ⟨h₁, h₂, hp⟩ => ⟨exOf s₁, ⟨h₁, rfl⟩, h₂, ?_⟩)
    fun _ _ h => h)
  obtain ⟨hsp, hl, r0, r1, r2, r3, r4, r5, a0, a1, a2, a3, a4⟩ := hp
  unfold exLeak at hl
  obtain ⟨hdy, _⟩ := List.append_inj hl (by simp [exDom, exY, Spec.Rsa.bytesAt, r3, a2])
  obtain ⟨hd, hy⟩ := List.append_inj hdy (by simp [exDom, Spec.Rsa.bytesAt, r3])
  have hdom := ((List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hd)
  have hyb := ((List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hy)
  simp only [exOf, r0, r2, r3, r4, r5, a0, a1, a3, a4, hsp, hdom, hyb]

end VG.Proof.Ffdh.X86_64.Exchange

end

end

/-! # FFDH exchange on x86-64: verified -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Impl.Ffdh.X86_64.Domain

theorem ex_verified (M : Mont) (E : CrtExpL M) (R : R2Impl M) (hE : ExpCTL E sX sXl)
    (hmx : ctlOk (VG.Impl.Ffdh.X86_64.Domain.Exchange.code M.mm E.code (.seq (.block r2Head) R.code)) = true) (hfp : noFp (VG.Impl.Ffdh.X86_64.Domain.Exchange.code M.mm E.code (.seq (.block r2Head) R.code)) = true) :
    Verified target (VG.Impl.Ffdh.X86_64.Domain.Exchange.code M.mm E.code (.seq (.block r2Head) R.code))
      (Spec.Ffdh.exchangeContract abi) := by
  exact Verified.of_correct (ex_correct M E R hmx hfp) (ex_constantTime M E R hE) ex_implies

end VG.Proof.Ffdh.X86_64.Exchange

end

end

/-! # Verify FFDH exchange for every Montgomery backend -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Proof.MillerRabin.X86_64 VG.Proof.Ffdh.X86_64

theorem exchangeInline_verified (v : RoundImpl) (e : ExpImpl) : Verified target (exchangeInline v e)
    (Spec.Ffdh.exchangeContract abi) := by
  have h := ex_verified v.mont (e.E v.mont) (R2Impl.words v.mont) (e.ctX v.mont)
  rw [e.code_eq] at h
  exact h (exchangeInline_ctl v e) (exchangeInline_fp v e)

theorem exSatisfiable8 : ∃ s, (Spec.Ffdh.exchangeContract abi 8).pre s := by
  sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, stackArgs_five, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [exSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using exSat

/-- With calls of `v.mm`, which need 8 bytes of stack for the return address. -/
theorem verifyCode {c : Prog isa} (hOk : c.InlineOk = true)
    (hv : Verified target c.inline (Spec.Ffdh.exchangeContract abi)) :
    Verified target c (Spec.Ffdh.exchangeContract abi 8) := by
  refine Verified.of_inline_verified hOk hv
    ((Contract.Implies.refl hv.2.2).stack8_abi exSatisfiable8) (fun _ h => Sig.clear_of_pre h)
    (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  have hw : s.wr = _ := (ex_implies.pre s (Sig.pre_stack0_abi hs)).2.2.1
  have hb := Clear.wr_bytes (Sig.clear_of_pre hs) (p := s.gpr .rdi) (n := (s.gpr .rsi).toNat)
    (by rw [hw]; simp) (Nat.le_of_lt (s.gpr .rsi).isLt)
  sig_post [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, stackArgs_five, List.append_eq] at hp ⊢
  intro h₁ h₂
  rw [written_overlay hb]
  exact hp h₁ h₂

theorem exchangeCode_verified (v : RoundImpl) (e : ExpImpl) : Verified target (exchangeCode v e)
    (Spec.Ffdh.exchangeContract abi 8) :=
  verifyCode (exchangeCode_inlineOk v e)
    (by rw [exchangeCode_inline]; exact exchangeInline_verified v e)

end VG.Proof.Ffdh.X86_64.Exchange
