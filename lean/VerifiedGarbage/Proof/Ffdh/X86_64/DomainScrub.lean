module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedFns
public import VerifiedGarbage.Impl.Ffdh.X86_64.Domain
public import VerifiedGarbage.Impl.Ffdh.X86_64.Fn
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckPrivate.Backend
public import VerifiedGarbage.Proof.Ffdh.X86_64.DerivePublic.Backend
public import VerifiedGarbage.Proof.Ffdh.X86_64.Exchange.Backend
public import VerifiedGarbage.Proof.Ffdh.X86_64.ExpImpl
public import VerifiedGarbage.Proof.Ffdh.X86_64.Scrub
public import VerifiedGarbage.Proof.Ffdh.X86_64.VettedValidation.Verified
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFillG
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedArgs
import VerifiedGarbage.Proof.Ffdh.X86_64.SaveArgsFacts
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Backend
public import VerifiedGarbage.Spec.Ffdh.Contract
import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTExp
import VerifiedGarbage.Proof.Bignum.X86_64.Template
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Safety
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckPublic.Verified
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.RsaKeyGen.Hdr
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Impl.Ffdh.X86_64.Domain
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTExp
meta import VerifiedGarbage.Proof.Bignum.X86_64.Template
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ExpImpl
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.RsaKeyGen.Hdr
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified

/-! ### `Ffdh.X86_64.CheckPublic.Safety`, which only this module used -/

section

/-! # Instruction safety of the x86-64 FFDH public-key validator -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckPublic

open VG VG.X86_64 VG.Proof.MillerRabin.X86_64 VG.Proof.Ffdh.X86_64
open VG.Impl.Bignum.X86_64 VG.Impl.Ffdh.X86_64.Domain
open VG.Impl.Rsa.X86_64
open VG.Proof.Bignum.X86_64 (inlineOk_seqs inline_seqs inline_of_noCalls map_inline_of_noCalls allInstrs_inline)

private def codeWith (mul : Nat → Nat → Nat → Prog isa) (ex : Nat → Nat → List (Prog isa))
    (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa :=
  VG.Impl.Ffdh.X86_64.Domain.CheckPublic.code mul ex (.seq (.block r2Head) (R2Words.choice mul sh))

private theorem template_instrs (p : Instr → Bool) (mul : Nat → Nat → Nat → Prog isa)
    (ex : Nat → Nat → List (Prog isa))
    (hp : (codeWith (fun _ _ _ => .block []) (fun _ _ => [])).allInstrs p = true)
    (hm : ∀ o a b, (mul o a b).allInstrs p = true) (he : (ex sX sXl).all (fun c => c.allInstrs p) = true) :
    (codeWith mul ex).allInstrs p = true := by
  unfold codeWith VG.Impl.Ffdh.X86_64.Domain.CheckPublic.code
    VG.Impl.Ffdh.X86_64.Domain.CheckPublic.body VG.Impl.Ffdh.X86_64.Domain.CheckPublic.main
    VG.Impl.Ffdh.X86_64.Domain.CheckPublic.subgroup pow R2Words.choice R2Words.fast R2Words.old VG.Impl.Bignum.X86_64.Public.R2Squares.run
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
  unfold codeWith VG.Impl.Ffdh.X86_64.Domain.CheckPublic.code
    VG.Impl.Ffdh.X86_64.Domain.CheckPublic.body VG.Impl.Ffdh.X86_64.Domain.CheckPublic.main
    VG.Impl.Ffdh.X86_64.Domain.CheckPublic.subgroup pow R2Words.choice R2Words.fast R2Words.old VG.Impl.Bignum.X86_64.Public.R2Squares.run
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
  unfold codeWith VG.Impl.Ffdh.X86_64.Domain.CheckPublic.code
    VG.Impl.Ffdh.X86_64.Domain.CheckPublic.body VG.Impl.Ffdh.X86_64.Domain.CheckPublic.main
    VG.Impl.Ffdh.X86_64.Domain.CheckPublic.subgroup pow R2Words.choice R2Words.fast R2Words.old VG.Impl.Bignum.X86_64.Public.R2Squares.run
    VG.Impl.Bignum.X86_64.Public.R2Squares.init VG.Impl.Bignum.X86_64.Public.R2Squares.next
  simp only [Code.inline, inline_seqs, List.map_append, List.map_cons, List.map_nil, he]
  simp (disch := decide) only [inline_of_noCalls, map_inline_of_noCalls]

/-- The template loads MXCSR only where `ex` restores it. -/
private theorem template_ctl (mul : Nat → Nat → Nat → Prog isa) (ex : Nat → Nat → List (Prog isa))
    (hm : ∀ o a b, (mul o a b).allInstrs (fun i => !loadsMxcsr i) = true) (he : (ex sX sXl).all ctlOk = true) :
    ctlOk (codeWith mul ex) = true := by
  unfold codeWith VG.Impl.Ffdh.X86_64.Domain.CheckPublic.code
    VG.Impl.Ffdh.X86_64.Domain.CheckPublic.body VG.Impl.Ffdh.X86_64.Domain.CheckPublic.main
    VG.Impl.Ffdh.X86_64.Domain.CheckPublic.subgroup pow R2Words.choice R2Words.fast R2Words.old VG.Impl.Bignum.X86_64.Public.R2Squares.run
    VG.Impl.Bignum.X86_64.Public.R2Squares.init VG.Impl.Bignum.X86_64.Public.R2Squares.next
  ctl_tac hm he

/-- The function as proven: `mont.mm` inline. -/
def publicInline (v : RoundImpl) (e : ExpImpl) : Prog isa :=
  VG.Impl.Ffdh.X86_64.Domain.CheckPublic.code v.mont.mm (e.codeI v.mont.mm)
    (.seq (.block r2Head) (R2Words.choice v.mont.mm))

/-- The function as emitted: `mm`, which inlines to `publicInline`. -/
def publicCode (v : RoundImpl) (e : ExpImpl) : Prog isa :=
  VG.Impl.Ffdh.X86_64.Domain.CheckPublic.code v.mm (e.code v.mm) (.seq (.block r2Head) (R2Words.choice v.mm .call))

theorem publicCode_inline (v : RoundImpl) (e : ExpImpl) : (publicCode v e).inline = publicInline v e := by
  have h := template_inline v.mm (e.code v.mm) (e.codeI fun o a b => (v.mm o a b).inline)
    (e.inline v.mm _ _ ⟨rfl, rfl⟩)
  simp only [v.mmInline] at h
  exact h

theorem publicCode_inlineOk (v : RoundImpl) (e : ExpImpl) : (publicCode v e).InlineOk = true :=
  template_inlineOk v.mm _ (by decide +kernel) v.mmOk (e.inlineOk v.mm v.mmOk _ _ ⟨rfl, rfl⟩)

theorem publicInline_ctl (v : RoundImpl) (e : ExpImpl) : ctlOk (publicInline v e) = true :=
  template_ctl _ _ (mul_and_left v.arithSafe) (e.ctl _ (mul_and_left v.arithSafe) _ _ ⟨rfl, rfl⟩)

theorem publicCode_sp (v : RoundImpl) (e : ExpImpl) :
    (publicCode v e).all (fun i => !isa.writesSp i) = true := by
  apply Code.all_of_allInstrs
  rw [← allInstrs_inline, publicCode_inline]
  exact template_instrs _ _ _ (by decide +kernel) (mul_and_right v.arithSafe)
    (e.spSafe _ (mul_and_right v.arithSafe) _ _ ⟨rfl, rfl⟩)

end VG.Proof.Ffdh.X86_64.CheckPublic

end

end

/-! # Verify FFDH public-key validation for every Montgomery backend -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.CheckPublic

open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Proof.MillerRabin.X86_64 VG.Proof.Ffdh.X86_64

theorem publicInline_verified (v : RoundImpl) (e : ExpImpl) : Verified target (publicInline v e)
    (Spec.Ffdh.checkPublicContract abi) := by
  have h := cp_verified v.mont (e.E v.mont) (R2Impl.words v.mont) (e.ctX v.mont)
  rw [e.code_eq] at h
  exact h (publicInline_ctl v e)

theorem cpSatisfiable8 : ∃ s, (Spec.Ffdh.checkPublicContract abi 8).pre s := by
  sig_implies_sat [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, stackArgs_one, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [cpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using cpSat

/-- With calls of `v.mm`, which need 8 bytes of stack for the return address. -/
theorem verifyCode {c : Prog isa} (hOk : c.InlineOk = true)
    (hv : Verified target c.inline (Spec.Ffdh.checkPublicContract abi)) :
    Verified target c (Spec.Ffdh.checkPublicContract abi 8) := by
  refine Verified.of_inline_verified hOk hv
    ((Contract.Implies.refl hv.2.2).stack8_abi cpSatisfiable8) (fun _ h => Sig.clear_of_pre h)
    (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  sig_post [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, stackArgs_one, List.append_eq] at hp ⊢
  exact hp

theorem publicCode_verified (v : RoundImpl) (e : ExpImpl) : Verified target (publicCode v e)
    (Spec.Ffdh.checkPublicContract abi 8) :=
  verifyCode (publicCode_inlineOk v e)
    (by rw [publicCode_inline]; exact publicInline_verified v e)

end VG.Proof.Ffdh.X86_64.CheckPublic

end

/-! Recognition uses baseline integer instructions without writing the stack pointer. -/

@[expose] public section
namespace VG.Proof.Ffdh.X86_64.VettedValidation
open VG VG.X86_64 VG.Proof.MillerRabin.X86_64
open VG.Impl.Ffdh.X86_64.VettedValidation

theorem sp_safe (v : RoundImpl) (e : ExpImpl) : (emittedCode v e).all (fun i => !isa.writesSp i) = true := by
  have safePrefix : (recognizeCode.all (fun i => !isa.writesSp i)) = true := by
    apply Code.all_of_allInstrs
    decide +kernel
  have restoreSafe : (Code.block restore : Prog isa).all (fun i => !isa.writesSp i) = true := by
    apply Code.all_of_allInstrs
    decide +kernel
  change (recognizeCode.all (fun i => !isa.writesSp i) &&
    (true && (true && ((Code.block restore : Prog isa).all (fun i => !isa.writesSp i) &&
      (CheckDomain.domainCode v e).all (fun i => !isa.writesSp i))))) = true
  rw [safePrefix, restoreSafe, CheckDomain.domainCode_sp v e]
  rfl

end VG.Proof.Ffdh.X86_64.VettedValidation

end

/-!
# FFDH's domain operations on x86-64, without secret residue

Each of `vg_ffdh_check_public`, `vg_ffdh_exchange`, `vg_ffdh_check_private`,
`vg_ffdh_derive_public` and `vg_ffdh_check_domain` as emitted
(`Impl.Ffdh.X86_64.Fn`), over any implementation of the arithmetic
(`RoundImpl`) and of the exponentiation (`ExpImpl`), with its whole stack
wiped by its cleanup at the higher of their levels. Its code is its code over
stubs of the multiplication and of the exponentiation, with the
implementations' code where it runs them (`FillG`, `fill_gen`, the
exponentiation's code spliced into its sequences, `FillG.seqs_append`): the
kernel evaluates what the cleanup needs of the stub once, and the
implementations what they need of theirs where they are defined
(`RoundImpl.mmSide`, `ExpImpl.side`).
-/

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.DomainScrub

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64
open VG.Proof.MillerRabin.X86_64 (RoundImpl)

/-- A stub of the Montgomery multiplication. -/
abbrev stubMM : Nat → Nat → Nat → Prog isa := fun _ _ _ => .call "mm" (.block [])

/-- A stub of the exponentiation. -/
abbrev stubEx : Nat → Nat → List (Prog isa) := fun _ _ => [.call "exp" (.block [])]

/-- The stub's `R² mod p`. -/
abbrev stubR2 : Prog isa := Impl.Ffdh.X86_64.Fn.r2 stubMM .call

/-- The level of the cleanup over `v` and `e`. -/
def level (v : RoundImpl) (e : ExpImpl) : VecLevel := v.level.join e.level

theorem mm_side (v : RoundImpl) (e : ExpImpl) : ∀ o a b, calleeSide (v.mm o a b) (level v e).level 8 = true :=
  fun o a b => calleeSide_mono (level_join_left _ _) (Nat.le_refl _) (v.mmSide o a b)

theorem ex_side (v : RoundImpl) (e : ExpImpl) {sp sl : Nat} (hs : ExpSlots sp sl) :
    ∀ c ∈ e.code v.mm sp sl, calleeSide c (level v e).level 8 = true :=
  e.side v.mm _ (level_join_right _ _) (mm_side v e) sp sl hs

/-- The stack the multiplication and the exponentiation need. -/
def stubStack : String → Nat := fun _ => 8

/-- `verifiedScrubbedAllFillG` in a frame that saves `rbp` and copies the
stack arguments. -/
private theorem verifiedScrubbedAllFillGAP {lm : Nat} {api : Api} (r : Unscrubbed api target) (v : VecLevel) {a : Prog isa}
    {ks k : Nat} {n : String → Nat} {stack rb b m : Nat}
    (hpost : ∀ n, PostOut (api.contract abi n) (retBitsOf r)) (hf : FillG k n a r.code)
    (hks : ks ≤ k) (hk : k ≤ v.level) (hsf : SaveArgsFactsP api r.stack b)
    (hn : r.stack = stack := by rfl) (hb : retBitsOf r = rb := by rfl)
    (hcs : r.consts = [] := by rfl) (htb : r.tables = [] := by rfl)
    (ha : stubSideG a ks n stack [] = true := by lit_decide)
    (hl : litSide stack rb = true := by decide)
    (hm : nStack api.sig = m := by rfl)
    {kc : Contract isa}
    (hkc : api.contract abi (r.stack + b + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs b m (scrubAll v rb stack r.code lm)) kc rb := by
  subst hkc hm
  have hA : (abi.withConsts r.consts).withTables api.sig r.tables = abi := by rw [hcs, htb]; rfl
  have hpr : PostOut r.contract (retBitsOf r) := by rw [r.ofApi, hA]; exact hpost _
  have h := verifiedScrubbedAllFillG (lm := lm) r v hpr hf hks hk [] hn hb htb ha hl
  subst hn hb
  have ha' := ha
  simp only [stubSideG, ble_depthGK, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha'
  obtain ⟨⟨hd, -⟩, ht⟩ := ha'
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  have hic : tablesCall r.code r.tables = true := by rw [tablesCall, hf.inames_eq, htb]; exact ht
  exact Unscrubbed.savedArgsP r h (scrubKs_spSafe r.spSafe)
    (scrubKs_depth_of (Nat.le_trans hf.depth_le hd) hl'.1.1.2) (scrubKs_inames_eq ..) hic hpost hcs htb hsf

theorem public_stub : stubSideG (Impl.Ffdh.X86_64.Domain.CheckPublic.code stubMM stubEx stubR2) VecLevel.sse.level stubStack 8 [] = true := by lit_decide

theorem public_fill (v : RoundImpl) (e : ExpImpl) :
    FillG (level v e).level stubStack (Impl.Ffdh.X86_64.Domain.CheckPublic.code stubMM stubEx stubR2) (CheckPublic.publicCode v e) := by
  have hm := mm_side v e
  have hx := ex_side v e ⟨rfl, rfl⟩
  unfold CheckPublic.publicCode
  simp only [Impl.Ffdh.X86_64.Domain.CheckPublic.code, Impl.Ffdh.X86_64.Domain.CheckPublic.body, Impl.Ffdh.X86_64.Domain.CheckPublic.main, Impl.Ffdh.X86_64.Domain.CheckPublic.subgroup, Impl.Ffdh.X86_64.Domain.pow, List.append_assoc, List.cons_append, List.nil_append]
  fill_gen

/-- `Spec.Ffdh.checkPublicApi`'s function as emitted over `v` and `e` meets its contract in
constant time and returns without secret residue. -/
theorem public_scrubbed (v : RoundImpl) (e : ExpImpl) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkPublic (level v e) v.mm (e.code v.mm))
      (Spec.Ffdh.checkPublicApi.contract X86_64.abi 40) 32 :=
  verifiedScrubbedAllFillGAP (api := Spec.Ffdh.checkPublicApi)
    { code := CheckPublic.publicCode v e
      verified := CheckPublic.publicCode_verified v e
      spSafe := CheckPublic.publicCode_sp v e } _ (fun n => Proof.Ffdh.X86_64.Scrub.checkPublicOut n)
    (public_fill v e) (Nat.zero_le _) (Nat.le_refl _) (SaveArgsFacts.public_saveFacts (by show 8 ≤ 16; decide)) (ha := public_stub)

theorem public_spSafe (v : RoundImpl) (e : ExpImpl) :
    (Impl.Ffdh.X86_64.Fn.checkPublic (level v e) v.mm (e.code v.mm)).all (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe <| scrubKs_spSafe (CheckPublic.publicCode_sp v e)

theorem exchange_stub : stubSideG (Impl.Ffdh.X86_64.Domain.Exchange.code stubMM stubEx stubR2) VecLevel.sse.level stubStack 8 [] = true := by lit_decide

theorem exchange_fill (v : RoundImpl) (e : ExpImpl) :
    FillG (level v e).level stubStack (Impl.Ffdh.X86_64.Domain.Exchange.code stubMM stubEx stubR2) (Exchange.exchangeCode v e) := by
  have hm := mm_side v e
  have hx := ex_side v e ⟨rfl, rfl⟩
  unfold Exchange.exchangeCode
  simp only [Impl.Ffdh.X86_64.Domain.Exchange.code, Impl.Ffdh.X86_64.Domain.Exchange.body, Impl.Ffdh.X86_64.Domain.Exchange.main, Impl.Ffdh.X86_64.Domain.pow, List.append_assoc, List.cons_append, List.nil_append]
  fill_gen

/-- `Spec.Ffdh.exchangeApi`'s function as emitted over `v` and `e` meets its contract in
constant time and returns without secret residue. -/
theorem exchange_scrubbed (v : RoundImpl) (e : ExpImpl) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.exchange (level v e) v.mm (e.code v.mm))
      (Spec.Ffdh.exchangeApi.contract X86_64.abi 72) 32 :=
  verifiedScrubbedAllFillGAP (api := Spec.Ffdh.exchangeApi)
    { code := Exchange.exchangeCode v e
      verified := Exchange.exchangeCode_verified v e
      spSafe := Exchange.exchangeCode_sp v e } _ (fun n => Proof.Ffdh.X86_64.Scrub.exchangeOut n)
    (exchange_fill v e) (Nat.zero_le _) (Nat.le_refl _) (SaveArgsFacts.exchange_saveFacts (by show 8 ≤ 16; decide)) (ha := exchange_stub)

theorem exchange_spSafe (v : RoundImpl) (e : ExpImpl) :
    (Impl.Ffdh.X86_64.Fn.exchange (level v e) v.mm (e.code v.mm)).all (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe <| scrubKs_spSafe (Exchange.exchangeCode_sp v e)

theorem private_stub : stubSideG (Impl.Ffdh.X86_64.Domain.CheckPrivate.code stubMM stubEx stubR2) VecLevel.sse.level stubStack 8 [] = true := by lit_decide

theorem private_fill (v : RoundImpl) (e : ExpImpl) :
    FillG (level v e).level stubStack (Impl.Ffdh.X86_64.Domain.CheckPrivate.code stubMM stubEx stubR2) (CheckPrivate.privateCode v e) := by
  have hm := mm_side v e
  have hx := ex_side v e ⟨rfl, rfl⟩
  unfold CheckPrivate.privateCode
  simp only [Impl.Ffdh.X86_64.Domain.CheckPrivate.code, Impl.Ffdh.X86_64.Domain.CheckPrivate.body, Impl.Ffdh.X86_64.Domain.CheckPrivate.main, Impl.Ffdh.X86_64.Domain.CheckPrivate.tail, Impl.Ffdh.X86_64.Domain.pow, List.append_assoc, List.cons_append, List.nil_append]
  fill_gen

/-- `Spec.Ffdh.checkPrivateApi`'s function as emitted over `v` and `e` meets its contract in
constant time and returns without secret residue. -/
theorem private_scrubbed (v : RoundImpl) (e : ExpImpl) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkPrivate (level v e) v.mm (e.code v.mm))
      (Spec.Ffdh.checkPrivateApi.contract X86_64.abi 56) 32 :=
  verifiedScrubbedAllFillGAP (api := Spec.Ffdh.checkPrivateApi)
    { code := CheckPrivate.privateCode v e
      verified := CheckPrivate.privateCode_verified v e
      spSafe := CheckPrivate.privateCode_sp v e } _ (fun n => Proof.Ffdh.X86_64.Scrub.checkPrivateOut n)
    (private_fill v e) (Nat.zero_le _) (Nat.le_refl _) (SaveArgsFacts.private_saveFacts (by show 8 ≤ 16; decide)) (ha := private_stub)

theorem private_spSafe (v : RoundImpl) (e : ExpImpl) :
    (Impl.Ffdh.X86_64.Fn.checkPrivate (level v e) v.mm (e.code v.mm)).all (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe <| scrubKs_spSafe (CheckPrivate.privateCode_sp v e)

theorem derive_stub : stubSideG (Impl.Ffdh.X86_64.Domain.DerivePublic.code stubMM stubEx stubR2) VecLevel.sse.level stubStack 8 [] = true := by lit_decide

theorem derive_fill (v : RoundImpl) (e : ExpImpl) :
    FillG (level v e).level stubStack (Impl.Ffdh.X86_64.Domain.DerivePublic.code stubMM stubEx stubR2) (DerivePublic.deriveCode v e) := by
  have hm := mm_side v e
  have hx := ex_side v e ⟨rfl, rfl⟩
  unfold DerivePublic.deriveCode
  simp only [Impl.Ffdh.X86_64.Domain.DerivePublic.code, Impl.Ffdh.X86_64.Domain.DerivePublic.body, Impl.Ffdh.X86_64.Domain.DerivePublic.main, Impl.Ffdh.X86_64.Domain.DerivePublic.tail, Impl.Ffdh.X86_64.Domain.pow, List.append_assoc, List.cons_append, List.nil_append]
  fill_gen

/-- `Spec.Ffdh.derivePublicApi`'s function as emitted over `v` and `e` meets its contract in
constant time and returns without secret residue. -/
theorem derive_scrubbed (v : RoundImpl) (e : ExpImpl) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.derivePublic (level v e) v.mm (e.code v.mm))
      (Spec.Ffdh.derivePublicApi.contract X86_64.abi 56) 32 :=
  verifiedScrubbedAllFillGAP (api := Spec.Ffdh.derivePublicApi)
    { code := DerivePublic.deriveCode v e
      verified := DerivePublic.deriveCode_verified v e
      spSafe := DerivePublic.deriveCode_sp v e } _ (fun n => Proof.Ffdh.X86_64.Scrub.derivePublicOut n)
    (derive_fill v e) (Nat.zero_le _) (Nat.le_refl _) (SaveArgsFacts.derive_saveFacts (by show 8 ≤ 16; decide)) (ha := derive_stub)

theorem derive_spSafe (v : RoundImpl) (e : ExpImpl) :
    (Impl.Ffdh.X86_64.Fn.derivePublic (level v e) v.mm (e.code v.mm)).all (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe <| scrubKs_spSafe (DerivePublic.deriveCode_sp v e)

theorem domain_stub : stubSideG (Impl.Ffdh.X86_64.VettedValidation.code (Impl.Ffdh.X86_64.Domain.CheckDomain.code stubMM stubEx stubR2)) VecLevel.sse.level stubStack 8 [] = true := by lit_decide

theorem domain_fill (v : RoundImpl) (e : ExpImpl) :
    FillG (level v e).level stubStack (Impl.Ffdh.X86_64.VettedValidation.code (Impl.Ffdh.X86_64.Domain.CheckDomain.code stubMM stubEx stubR2)) (VettedValidation.emittedCode v e) := by
  have hm := mm_side v e
  have hx := ex_side v e ⟨rfl, rfl⟩
  unfold VettedValidation.emittedCode CheckDomain.domainCode
  simp only [Impl.Ffdh.X86_64.VettedValidation.code, Impl.Ffdh.X86_64.Domain.CheckDomain.code, Impl.Ffdh.X86_64.Domain.CheckDomain.body, Impl.Ffdh.X86_64.Domain.CheckDomain.main, Impl.Ffdh.X86_64.Domain.CheckDomain.subgroup, Impl.Ffdh.X86_64.Domain.CheckDomain.divides, Impl.Ffdh.X86_64.Domain.CheckDomain.withQ, Impl.Ffdh.X86_64.Domain.pow, List.append_assoc, List.cons_append, List.nil_append]
  fill_gen

/-- `Spec.Ffdh.checkDomainApi`'s function as emitted over `v` and `e` meets its contract in
constant time and returns without secret residue. -/
theorem domain_scrubbed (v : RoundImpl) (e : ExpImpl) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkDomain (level v e) v.mm (e.code v.mm))
      (Spec.Ffdh.checkDomainApi.contract (X86_64.abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 16) 32 :=
  verifiedScrubbedAllFillGS (api := Spec.Ffdh.checkDomainApi)
    (hsf := by exact (SaveFacts.of_sat rfl (by rw [artAbi_ptrBits]; decide) (by dsimp only; decide)
      VettedValidation.sat16))
    { code := VettedValidation.emittedCode v e
      verified := VettedValidation.verified v e
      spSafe := VettedValidation.sp_safe v e } _ (Proof.Ffdh.X86_64.Scrub.checkDomainOut 8 Impl.Ffdh.X86_64.VettedValidation.tableConsts)
    (domain_fill v e) (Nat.zero_le _) (Nat.le_refl _) (ha := domain_stub)

theorem domain_spSafe (v : RoundImpl) (e : ExpImpl) :
    (Impl.Ffdh.X86_64.Fn.checkDomain (level v e) v.mm (e.code v.mm)).all (fun i => !isa.writesSp i) = true :=
  withSave_spSafe [.rbp] (scrubKs_spSafe (VettedValidation.sp_safe v e))

end VG.Proof.Ffdh.X86_64.DomainScrub
