module

public import VerifiedGarbage.Impl.Ffdh.X86_64.IfmaShared
public import VerifiedGarbage.Proof.Ffdh.X86_64.DomainScrub
public import VerifiedGarbage.Proof.Variants.MillerRabin.X86_64
public import VerifiedGarbage.Proof.Variants.FfdhExp.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.Framework.X86_64.CallRecut
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckPublic.Verified
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Bignum.X86_64.CallPost
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
meta import VerifiedGarbage.Impl.Ffdh.X86_64.IfmaShared
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
meta import VerifiedGarbage.Proof.Variants.MillerRabin.X86_64
meta import VerifiedGarbage.Proof.Variants.FfdhExp.X86_64

/-! # FFDH's domain operations with one IFMA exponentiation

The proofs of the operations with the exponentiation in place, all their
calls inlined, carry over (`Verified.recutContract`).
-/

-- separate module: the concrete cleanup certificates take longer than the registration to check

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.IfmaShared

open VG VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64 VG.Proof.Bignum.X86_64

abbrev arith := Variants.MillerRabin.X86_64.Adx.variant
abbrev ifma := Variants.FfdhExp.X86_64.ifma

-- The unrolled exponentiation, whose call the codes below contain, evaluated once: the body, since the literals
-- of the codes refer to that of what they call.
materialize_code expX := Impl.Bignum.X86_64.seqs (Impl.Ffdh.X86_64.Ifma.codeC arith.mm Impl.Ffdh.X86_64.Domain.sX Impl.Ffdh.X86_64.Domain.sXl)
materialize_code exchangeL := Impl.Ffdh.X86_64.IfmaShared.exchangeCode arith.mm
materialize_code privateL := Impl.Ffdh.X86_64.IfmaShared.privateCode arith.mm
materialize_code deriveL := Impl.Ffdh.X86_64.IfmaShared.deriveCode arith.mm
materialize_code publicL := Impl.Ffdh.X86_64.IfmaShared.publicCode arith.mm
materialize_code domainL := Impl.Ffdh.X86_64.IfmaShared.domainCode arith.mm
-- `VettedValidation.emittedCode arith ifma`, with the exponentiation as `expX`'s literal names it.
materialize_code domainF := Impl.Ffdh.X86_64.VettedValidation.code (Impl.Ffdh.X86_64.Domain.CheckDomain.code arith.mm
  (fun _ _ => [Impl.Bignum.X86_64.seqs (Impl.Ffdh.X86_64.Ifma.codeC arith.mm Impl.Ffdh.X86_64.Domain.sX Impl.Ffdh.X86_64.Domain.sXl)])
  (Impl.Ffdh.X86_64.Fn.r2 arith.mm .call))

/-- The inlined form of code whose calls can be inlined can be too. -/
private theorem okN_inlineAll {c : Prog isa} {d n : Nat} {inner : Bool} (h : c.OkN [] d inner = true) :
    c.inlineAll.InlineOkN n = true := by
  induction c generalizing d inner with
  | block l =>
    simp only [Code.inlineAll, Code.InlineOkN, Code.OkN, KList.all_eq, List.all_eq_true]
    intro i hi
    have := (Code.rsp_inlineAll h i (by simpa only [Code.inlineAll, instrs] using hi)).2
    simp only [Bool.false_eq_true, ite_false, this, Bool.not_false]
  | seq a b iha ihb =>
    simp only [Code.OkN, Bool.and_eq_true] at h
    simp only [Code.inlineAll, Code.InlineOkN, Code.OkN, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩
  | ite _ t e iht ihe =>
    simp only [Code.OkN, Bool.and_eq_true] at h
    simp only [Code.inlineAll, Code.InlineOkN, Code.OkN, Bool.and_eq_true]
    exact ⟨iht h.1, ihe h.2⟩
  | loop b _ ih =>
    simp only [Code.OkN] at h
    simp only [Code.inlineAll, Code.InlineOkN, Code.OkN]
    exact ih h
  | call _ b ih =>
    cases d with
    | zero => simp only [Code.OkN, Bool.false_eq_true] at h
    | succ d => exact ih h
  | frame => cases d <;> simp only [Code.OkN, Bool.false_eq_true] at h
  | icall _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hm, _⟩ := Code.OkN_icall h
    exact absurd hm List.not_mem_nil

/-- Code whose calls can be inlined, with no slots, calls nothing indirectly. -/
private theorem inames_of_okN {c : Prog isa} {d : Nat} {inner : Bool} (h : c.OkN [] d inner = true) :
    UpperLock.inames c = [] := by
  induction c generalizing d inner with
  | block => rfl
  | seq a b iha ihb =>
    simp only [Code.OkN, Bool.and_eq_true] at h
    simp only [UpperLock.inames, iha h.1, ihb h.2, List.append_nil]
  | ite _ t e iht ihe =>
    simp only [Code.OkN, Bool.and_eq_true] at h
    simp only [UpperLock.inames, iht h.1, ihe h.2, List.append_nil]
  | loop b _ ih =>
    simp only [Code.OkN] at h
    exact ih h
  | call _ b ih =>
    cases d with
    | zero => simp only [Code.OkN, Bool.false_eq_true] at h
    | succ d => exact ih h
  | frame => cases d <;> simp only [Code.OkN, Bool.false_eq_true] at h
  | icall _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hm, _⟩ := Code.OkN_icall h
    exact absurd hm List.not_mem_nil

/-- Inlining twice is inlining once. -/
private theorem inlineAll_inlineAll {c : Prog isa} {d : Nat} {inner : Bool} (h : c.OkN [] d inner = true) :
    c.inlineAll.inlineAll = c.inlineAll := by
  induction c generalizing d inner with
  | block => rfl
  | seq a b iha ihb =>
    simp only [Code.OkN, Bool.and_eq_true] at h
    simp only [Code.inlineAll, iha h.1, ihb h.2]
  | ite _ t e iht ihe =>
    simp only [Code.OkN, Bool.and_eq_true] at h
    simp only [Code.inlineAll, iht h.1, ihe h.2]
  | loop b _ ih =>
    simp only [Code.OkN] at h
    simp only [Code.inlineAll, ih h]
  | call _ b ih =>
    cases d with
    | zero => simp only [Code.OkN, Bool.false_eq_true] at h
    | succ d => exact ih h
  | frame => cases d <;> simp only [Code.OkN, Bool.false_eq_true] at h
  | icall _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hm, _⟩ := Code.OkN_icall h
    exact absurd hm List.not_mem_nil

/-- The exponentiation, inlined: the only long evaluation of the equations below, whose codes contain it. -/
private theorem exp_inlineAll : (Impl.Ffdh.X86_64.IfmaShared.expCall arith.mm Impl.Ffdh.X86_64.Domain.sX
    Impl.Ffdh.X86_64.Domain.sXl).inlineAll =
      Impl.Bignum.X86_64.seqs (ifma.codeI arith.mont.mm Impl.Ffdh.X86_64.Domain.sX Impl.Ffdh.X86_64.Domain.sXl) := by
  kernel_rfl

private theorem r2_inlineAll : (Impl.Ffdh.X86_64.Fn.r2 arith.mm .call).inlineAll =
    .seq (.block Impl.Ffdh.X86_64.Domain.r2Head) (Impl.Bignum.X86_64.R2Words.choice arith.mont.mm) := by
  kernel_rfl

/-- The inlined form of code `T` with the exponentiation `E` and the computation of `R² mod p` `R` in it, from
that for any `E` and `R`, so that no code's equation evaluates them again. -/
private theorem inlineAll_of {T T' : Prog isa → Prog isa → Prog isa} {i : Prog isa}
    (h : ∀ E R, (T E R).inlineAll = T' E.inlineAll R.inlineAll)
    (hi : T' (Impl.Bignum.X86_64.seqs (ifma.codeI arith.mont.mm Impl.Ffdh.X86_64.Domain.sX Impl.Ffdh.X86_64.Domain.sXl))
      (.seq (.block Impl.Ffdh.X86_64.Domain.r2Head) (Impl.Bignum.X86_64.R2Words.choice arith.mont.mm)) = i) :
    (T (Impl.Ffdh.X86_64.IfmaShared.expCall arith.mm Impl.Ffdh.X86_64.Domain.sX Impl.Ffdh.X86_64.Domain.sXl)
      (Impl.Ffdh.X86_64.Fn.r2 arith.mm .call)).inlineAll = i := by
  rw [h, exp_inlineAll, r2_inlineAll, hi]

/-- That the calls of the codes below can be inlined, in one declaration: the kernel evaluates the
exponentiation they all contain once. -/
private theorem inlineOk :
    (Impl.Ffdh.X86_64.IfmaShared.exchangeCode arith.mm).InlineOkN 2 = true ∧
    (Impl.Ffdh.X86_64.IfmaShared.privateCode arith.mm).InlineOkN 2 = true ∧
    (Impl.Ffdh.X86_64.IfmaShared.deriveCode arith.mm).InlineOkN 2 = true ∧
    (Impl.Ffdh.X86_64.IfmaShared.publicCode arith.mm).InlineOkN 2 = true ∧
    (Impl.Ffdh.X86_64.IfmaShared.domainCode arith.mm).InlineOkN 2 = true ∧
    (Impl.Ffdh.X86_64.VettedValidation.code (Impl.Ffdh.X86_64.Domain.CheckDomain.code arith.mm
      (fun _ _ => [Impl.Bignum.X86_64.seqs (Impl.Ffdh.X86_64.Ifma.codeC arith.mm Impl.Ffdh.X86_64.Domain.sX Impl.Ffdh.X86_64.Domain.sXl)])
      (Impl.Ffdh.X86_64.Fn.r2 arith.mm .call))).InlineOkN 2 = true := by
  lit_decide

theorem exchange_verified : Verified target (Impl.Ffdh.X86_64.IfmaShared.exchangeCode arith.mm)
    (Spec.Ffdh.exchangeContract abi 16) := by
  have hv := Exchange.exchangeInline_verified arith ifma
  have hc := inlineOk.1
  have he : (Impl.Ffdh.X86_64.IfmaShared.exchangeCode arith.mm).inlineAll = Exchange.exchangeInline arith ifma :=
    inlineAll_of (T := fun E R => Impl.Ffdh.X86_64.Domain.Exchange.code arith.mm (fun _ _ => [E]) R)
      (T' := fun E R => Impl.Ffdh.X86_64.Domain.Exchange.code arith.mont.mm (fun _ _ => [E]) R)
      (fun _ _ => by kernel_rfl) (by kernel_rfl)
  refine Verified.recutContract (d := 2) (he ▸ okN_inlineAll hc) hc
    (he.trans (by rw [← he, inlineAll_inlineAll hc])) (by decide) hv
    ((Contract.Implies.refl hv.2.2).stack16_abi (by
      sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, stackArgs_five, List.append_eq,
        Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
        [Exchange.exSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Exchange.exSat))
    (fun _ h => Sig.clearN_of_pre h) (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  have hw : s.wr = _ := (Exchange.ex_implies.pre s (Sig.pre_stack0_16_abi hs)).2.2.1
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := (s.gpr .rsi).toNat)
    (by rw [hw]; simp) (Nat.le_of_lt (s.gpr .rsi).isLt)
  sig_post [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, stackArgs_five, List.append_eq] at hp ⊢
  intro h₁ h₂
  rw [written_overlay hb]
  exact hp h₁ h₂

theorem private_verified : Verified target (Impl.Ffdh.X86_64.IfmaShared.privateCode arith.mm)
    (Spec.Ffdh.checkPrivateContract abi 16) := by
  have hv := CheckPrivate.privateInline_verified arith ifma
  have hc := inlineOk.2.1
  have he : (Impl.Ffdh.X86_64.IfmaShared.privateCode arith.mm).inlineAll = CheckPrivate.privateInline arith ifma :=
    inlineAll_of (T := fun E R => Impl.Ffdh.X86_64.Domain.CheckPrivate.code arith.mm (fun _ _ => [E]) R)
      (T' := fun E R => Impl.Ffdh.X86_64.Domain.CheckPrivate.code arith.mont.mm (fun _ _ => [E]) R)
      (fun _ _ => by kernel_rfl) (by kernel_rfl)
  refine Verified.recutContract (d := 2) (he ▸ okN_inlineAll hc) hc
    (he.trans (by rw [← he, inlineAll_inlineAll hc])) (by decide) hv
    ((Contract.Implies.refl hv.2.2).stack16_abi (by
      sig_implies_sat [Spec.Ffdh.checkPrivateContract, Spec.Ffdh.checkPrivateSig, abi, argRegs, stackArgs_three,
        List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
        [CheckPrivate.kpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using CheckPrivate.kpSat))
    (fun _ h => Sig.clearN_of_pre h) (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  sig_post [Spec.Ffdh.checkPrivateContract, Spec.Ffdh.checkPrivateSig, abi, argRegs, stackArgs_three,
    List.append_eq] at hp ⊢
  exact hp

theorem derive_verified : Verified target (Impl.Ffdh.X86_64.IfmaShared.deriveCode arith.mm)
    (Spec.Ffdh.derivePublicContract abi 16) := by
  have hv := DerivePublic.deriveInline_verified arith ifma
  have hc := inlineOk.2.2.1
  have he : (Impl.Ffdh.X86_64.IfmaShared.deriveCode arith.mm).inlineAll = DerivePublic.deriveInline arith ifma :=
    inlineAll_of (T := fun E R => Impl.Ffdh.X86_64.Domain.DerivePublic.code arith.mm (fun _ _ => [E]) R)
      (T' := fun E R => Impl.Ffdh.X86_64.Domain.DerivePublic.code arith.mont.mm (fun _ _ => [E]) R)
      (fun _ _ => by kernel_rfl) (by kernel_rfl)
  refine Verified.recutContract (d := 2) (he ▸ okN_inlineAll hc) hc
    (he.trans (by rw [← he, inlineAll_inlineAll hc])) (by decide) hv
    ((Contract.Implies.refl hv.2.2).stack16_abi (by
      sig_implies_sat [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, stackArgs_three,
        List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
        [DerivePublic.dvSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using DerivePublic.dvSat))
    (fun _ h => Sig.clearN_of_pre h) (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  obtain ⟨-, -, hw, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hyl, -, -, -⟩ :=
    DerivePublic.dv_implies.pre s (Sig.pre_stack0_16_abi hs)
  have hy := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := (s.gpr .rsi).toNat)
    (by rw [hw]; simp) (Nat.le_of_lt (s.gpr .rsi).isLt)
  rw [hyl] at hy
  sig_post [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, stackArgs_three,
    List.append_eq, List.range, List.range.loop] at hp ⊢
  rw [bytesAt_overlay hy]
  exact hp

theorem public_verified : Verified target (Impl.Ffdh.X86_64.IfmaShared.publicCode arith.mm)
    (Spec.Ffdh.checkPublicContract abi 16) := by
  have hv := CheckPublic.publicInline_verified arith ifma
  have hc := inlineOk.2.2.2.1
  have he : (Impl.Ffdh.X86_64.IfmaShared.publicCode arith.mm).inlineAll = CheckPublic.publicInline arith ifma :=
    inlineAll_of (T := fun E R => Impl.Ffdh.X86_64.Domain.CheckPublic.code arith.mm (fun _ _ => [E]) R)
      (T' := fun E R => Impl.Ffdh.X86_64.Domain.CheckPublic.code arith.mont.mm (fun _ _ => [E]) R)
      (fun _ _ => by kernel_rfl) (by kernel_rfl)
  refine Verified.recutContract (d := 2) (he ▸ okN_inlineAll hc) hc
    (he.trans (by rw [← he, inlineAll_inlineAll hc])) (by decide) hv
    ((Contract.Implies.refl hv.2.2).stack16_abi (by
      sig_implies_sat [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, stackArgs_one,
        List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
        [CheckPublic.cpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using CheckPublic.cpSat))
    (fun _ h => Sig.clearN_of_pre h) (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  sig_post [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, stackArgs_one, List.append_eq] at hp ⊢
  exact hp

/-- The call of the exponentiation is inlined as the exponentiation is. -/
private theorem domain_inline_exp (E R : Prog isa) :
    (Impl.Ffdh.X86_64.VettedValidation.code (Impl.Ffdh.X86_64.Domain.CheckDomain.code arith.mm
      (fun _ _ => [.call "vg_ffdh_exp_ifma" E]) R)).inlineAll =
    (Impl.Ffdh.X86_64.VettedValidation.code (Impl.Ffdh.X86_64.Domain.CheckDomain.code arith.mm (fun _ _ => [E]) R)).inlineAll := by
  kernel_rfl

private theorem domain_inlineAll : (Impl.Ffdh.X86_64.IfmaShared.domainCode arith.mm).inlineAll =
    (VettedValidation.emittedCode arith ifma).inlineAll :=
  domain_inline_exp (Impl.Bignum.X86_64.seqs (Impl.Ffdh.X86_64.Ifma.codeC arith.mm Impl.Ffdh.X86_64.Domain.sX
    Impl.Ffdh.X86_64.Domain.sXl)) (Impl.Ffdh.X86_64.Fn.r2 arith.mm .call)

private theorem emitted_inlineOk : (VettedValidation.emittedCode arith ifma).InlineOkN 2 = true :=
  inlineOk.2.2.2.2.2

theorem domain_verified : Verified target (Impl.Ffdh.X86_64.IfmaShared.domainCode arith.mm)
    (Spec.Ffdh.checkDomainContract (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 16) := by
  have hv := VettedValidation.verified arith ifma
  refine Verified.recutContract (d := 2) emitted_inlineOk inlineOk.2.2.2.2.1 domain_inlineAll (by decide) hv
    ⟨fun _ h => Sig.pre_consts_mono (sig := Spec.Ffdh.checkDomainSig) (n := 8) (n' := 16)
      (post := fun _ _ _ _ _ _ _ _ => True) (by decide) (by decide)
      (by decide) (by decide) h, fun _ _ _ h => h,
      fun _ _ _ _ h => h, VettedValidation.sat_le (by decide)⟩
    (fun _ h => Sig.clearN_of_pre_consts (d := 1) h) (fun s b hv u hs hp => ?_)
    (fun _ _ _ _ h => Sig.rsp_of_pub (pub_consts.mp h).1)
  have hp : (Spec.Ffdh.checkDomainContract (abi.withConsts
      [(Impl.Ffdh.X86_64.VettedValidation.tableSym, Impl.Ffdh.VettedGroups.tableWords)]) 8).post s b := hp
  replace hp := post_consts.mp hp
  change (Spec.Ffdh.checkDomainContract (abi.withConsts
      [(Impl.Ffdh.X86_64.VettedValidation.tableSym, Impl.Ffdh.VettedGroups.tableWords)]) 16).post s _
  refine post_consts.mpr ?_
  sig_post [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi, argRegs, List.append_eq] at hp ⊢
  exact hp

/-- What the cleanup of `n` bytes of stack asks of `c`. -/
private noncomputable abbrev side (c : Prog isa) (n : Nat) : Bool :=
  scrubSideG c n 32 .evex true (wipeKs (chunksA n)) (chunksA n) (gsAll (wipeKs (chunksA n))) []

/-- `side`, of the forwarding call of `c`, the internal function `vg_ffdh_<name>_body_mr_adx_exp_ifma`, with
`n` stack arguments. -/
private noncomputable abbrev fwdSide (name : String) (c : Prog isa) (n : Nat) : Bool :=
  side (Impl.ForwardCall.X86_64.forwardG (8 * n) 16 n name c) (16 + 8 * n + 8)

/-- What the cleanups below ask of the codes, in one declaration, as `inlineOk`. -/
private theorem cleanup :
    ((Impl.Ffdh.X86_64.IfmaShared.exchangeCode arith.mm).allInstrs Taint.keepsSp = true ∧
      (Impl.Ffdh.X86_64.IfmaShared.privateCode arith.mm).allInstrs Taint.keepsSp = true ∧
      (Impl.Ffdh.X86_64.IfmaShared.deriveCode arith.mm).allInstrs Taint.keepsSp = true ∧
      (Impl.Ffdh.X86_64.IfmaShared.publicCode arith.mm).allInstrs Taint.keepsSp = true ∧
      (Impl.Ffdh.X86_64.IfmaShared.domainCode arith.mm).allInstrs Taint.keepsSp = true) ∧
    ((Impl.Ffdh.X86_64.IfmaShared.exchangeCode arith.mm).x86_64Depth ≤ 16 ∧
      (Impl.Ffdh.X86_64.IfmaShared.privateCode arith.mm).x86_64Depth ≤ 16 ∧
      (Impl.Ffdh.X86_64.IfmaShared.deriveCode arith.mm).x86_64Depth ≤ 16 ∧
      (Impl.Ffdh.X86_64.IfmaShared.publicCode arith.mm).x86_64Depth ≤ 16) ∧
    fwdSide "vg_ffdh_exchange_body_mr_adx_exp_ifma" (Impl.Ffdh.X86_64.IfmaShared.exchangeCode arith.mm) 5 = true ∧
    fwdSide "vg_ffdh_check_private_body_mr_adx_exp_ifma" (Impl.Ffdh.X86_64.IfmaShared.privateCode arith.mm) 3 = true ∧
    fwdSide "vg_ffdh_derive_public_body_mr_adx_exp_ifma" (Impl.Ffdh.X86_64.IfmaShared.deriveCode arith.mm) 3 = true ∧
    fwdSide "vg_ffdh_check_public_body_mr_adx_exp_ifma" (Impl.Ffdh.X86_64.IfmaShared.publicCode arith.mm) 1 = true ∧
    side (Impl.Ffdh.X86_64.IfmaShared.domainCode arith.mm) 16 = true := by
  lit_decide

private theorem exchange_sp : (Impl.Ffdh.X86_64.IfmaShared.exchangeCode arith.mm).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_spTest cleanup.1.1
private theorem private_sp : (Impl.Ffdh.X86_64.IfmaShared.privateCode arith.mm).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_spTest cleanup.1.2.1
private theorem derive_sp : (Impl.Ffdh.X86_64.IfmaShared.deriveCode arith.mm).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_spTest cleanup.1.2.2.1
private theorem public_sp : (Impl.Ffdh.X86_64.IfmaShared.publicCode arith.mm).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_spTest cleanup.1.2.2.2.1
private theorem domain_sp : (Impl.Ffdh.X86_64.IfmaShared.domainCode arith.mm).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_spTest cleanup.1.2.2.2.2
private theorem exchange_depth : (Impl.Ffdh.X86_64.IfmaShared.exchangeCode arith.mm).x86_64Depth ≤ 16 :=
  cleanup.2.1.1
private theorem private_depth : (Impl.Ffdh.X86_64.IfmaShared.privateCode arith.mm).x86_64Depth ≤ 16 :=
  cleanup.2.1.2.1
private theorem derive_depth : (Impl.Ffdh.X86_64.IfmaShared.deriveCode arith.mm).x86_64Depth ≤ 16 :=
  cleanup.2.1.2.2.1
private theorem public_depth : (Impl.Ffdh.X86_64.IfmaShared.publicCode arith.mm).x86_64Depth ≤ 16 :=
  cleanup.2.1.2.2.2

/-- `exchangeIfma` as emitted: its code called through a forwarding call inside a
frame record in Go's shape, then its cleanup (`goVerifiedScrubbedForwardSideK`). -/
public theorem exchange_scrubbed : VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.exchangeIfma arith.mm)
    (Spec.Ffdh.exchangeContract abi 80) 32 :=
  goVerifiedScrubbedForwardSideK (stack := 16) (bytes := 40) .evex DomainScrub.exchange_fwd exchange_verified
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ exchange_sp
    exchange_depth
    DomainScrub.exchange_sat80 (by exact cleanup.2.2.1)

/-- `checkPrivateIfma` as emitted: its code called through a forwarding call inside a
frame record in Go's shape, then its cleanup (`goVerifiedScrubbedForwardSideK`). -/
public theorem private_scrubbed : VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkPrivateIfma arith.mm)
    (Spec.Ffdh.checkPrivateContract abi 64) 32 :=
  goVerifiedScrubbedForwardSideK (stack := 16) (bytes := 24) .evex DomainScrub.checkPrivate_fwd private_verified
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ private_sp
    private_depth
    DomainScrub.private_sat64 (by exact cleanup.2.2.2.1)

/-- `derivePublicIfma` as emitted: its code called through a forwarding call inside a
frame record in Go's shape, then its cleanup (`goVerifiedScrubbedForwardSideK`). -/
public theorem derive_scrubbed : VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.derivePublicIfma arith.mm)
    (Spec.Ffdh.derivePublicContract abi 64) 32 :=
  goVerifiedScrubbedForwardSideK (stack := 16) (bytes := 24) .evex DomainScrub.derivePublic_fwd derive_verified
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ derive_sp
    derive_depth
    DomainScrub.derive_sat64 (by exact cleanup.2.2.2.2.1)

/-- `checkPublicIfma` as emitted: its code called through a forwarding call inside a
frame record in Go's shape, then its cleanup (`goVerifiedScrubbedForwardSideK`). -/
public theorem public_scrubbed : VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkPublicIfma arith.mm)
    (Spec.Ffdh.checkPublicContract abi 48) 32 :=
  goVerifiedScrubbedForwardSideK (stack := 16) (bytes := 8) .evex DomainScrub.checkPublic_fwd public_verified
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ public_sp
    public_depth
    DomainScrub.public_sat48 (by exact cleanup.2.2.2.2.2.1)

public theorem domain_scrubbed.body : VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkDomainIfma.body arith.mm)
    (Spec.Ffdh.checkDomainApi.contract (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 16) 32 :=
  verifiedScrubbedAll (api := Spec.Ffdh.checkDomainApi)
    { code := Impl.Ffdh.X86_64.IfmaShared.domainCode arith.mm
      verified := domain_verified } .evex
    (Proof.Ffdh.X86_64.Scrub.checkDomainOut 16 Impl.Ffdh.X86_64.VettedValidation.tableConsts)
    (hs := by exact cleanup.2.2.2.2.2.2)

public theorem domain_scrubbed : VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkDomainIfma arith.mm)
    (Spec.Ffdh.checkDomainApi.contract (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) (16 + 16)) 32 := by
  unfold Impl.Ffdh.X86_64.Fn.checkDomainIfma
  exact framed_scrubKs (c := Impl.Ffdh.X86_64.IfmaShared.domainCode arith.mm) (n := 16) domain_scrubbed.body
    (Proof.Ffdh.X86_64.Scrub.checkDomainOut 16 Impl.Ffdh.X86_64.VettedValidation.tableConsts)
    domain_sp (by lit_decide) (Nat.le_refl _) (List.isEmpty_iff.mpr (inames_of_okN inlineOk.2.2.2.2.1))
    (hsat := VettedValidation.sat_le (by decide))

end VG.Proof.Ffdh.X86_64.IfmaShared
