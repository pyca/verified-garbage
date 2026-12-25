module

public import VerifiedGarbage.Proof.Framework.X86_64.KeepFp
public import VerifiedGarbage.Impl.Ffdh.X86_64.Domain
public import VerifiedGarbage.Impl.Ffdh.X86_64.Fn
public import VerifiedGarbage.Proof.Ffdh.X86_64.CheckPrivate.Backend
public import VerifiedGarbage.Proof.Ffdh.X86_64.DerivePublic.Backend
public import VerifiedGarbage.Proof.Ffdh.X86_64.Exchange.Backend
public import VerifiedGarbage.Proof.Ffdh.X86_64.ExpImpl
public import VerifiedGarbage.Proof.Ffdh.X86_64.Scrub
public import VerifiedGarbage.Proof.Ffdh.X86_64.VettedValidation.Verified
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFillG
public import VerifiedGarbage.Proof.MillerRabin.X86_64.Backend
public import VerifiedGarbage.Spec.Ffdh.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.GoScratch
import VerifiedGarbage.Proof.Bignum.X86_64.CrtCTExp
import VerifiedGarbage.Proof.Bignum.X86_64.Template
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckDomain.Safety
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckPublic.Verified
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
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

/-- It never writes `rbp`. -/
theorem publicInline_fp (v : RoundImpl) (e : ExpImpl) : noFp (publicInline v e) = true :=
  Code.all_of_allInstrs (template_instrs _ _ _ (by decide +kernel) v.montFp (e.fp _ v.montFp _ _ ⟨rfl, rfl⟩))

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
  exact h (publicInline_ctl v e) (publicInline_fp v e)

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
open VG.X86_64.GoFramed
open VG.Proof.Ffdh.X86_64.Scrub (bytesAt_of written_of)

theorem toNat_swA (x : BitVec 64) : (x.setWidth X86_64.abi.ptrBits).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt x.isLt

/-- `Spec.Ffdh.checkPublicContract`'s pre- and postcondition and leak read the memory only
within the buffers, as a forwarding call needs. -/
theorem checkPublic_fwd : LocalContract X86_64.abi Spec.Ffdh.checkPublicSig (fun n => Spec.Ffdh.checkPublicContract X86_64.abi n) :=
  ⟨_, _, _, _, fun _ => rfl,
   EntryLocal.ofBufs (hpre := by
      intro vs _ _ hlen _ h
      match vs, hlen with
      | [d, dl, pl, y, yl, sc, scl], _ => exact h
     ) (hpost := by
      intro vs m₁ m₂ m' r hlen hb h
      match vs, hlen with
      | [d, dl, pl, y, yl, sc, scl], _ =>
        simp only [Spec.Ffdh.checkPublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ m₁ m' r at h
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ m₂ m' r
        dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
        simp only [toNat_swA] at h ⊢
        rw [bytesAt_of hb.1, bytesAt_of hb.2.1]
        exact h
     ) (hexit := by
      intro vs m m₁ m₂ r hlen _ _ h
      match vs, hlen with
      | [d, dl, pl, y, yl, sc, scl], _ => exact h
     ) (hleak := by
      dsimp only [Sig.LeakLocal]
      intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [d, dl, pl, y, yl, sc, scl], _ =>
        simp only [Spec.Ffdh.checkPublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _] _ _ m₁ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _] _ _ m₂
        dsimp only [Curry.apply, ArgWord.ofRaw]
        simp only [toNat_swA]
        rw [bytesAt_of hb.1, bytesAt_of hb.2.1])⟩

/-- `Spec.Ffdh.exchangeContract`'s pre- and postcondition and leak read the memory only
within the buffers, as a forwarding call needs. -/
theorem exchange_fwd : LocalContract X86_64.abi Spec.Ffdh.exchangeSig (fun n => Spec.Ffdh.exchangeContract X86_64.abi n) :=
  ⟨_, _, _, _, fun _ => rfl,
   EntryLocal.ofBufs (hpre := by
      intro vs _ _ hlen _ h
      match vs, hlen with
      | [o, ol, d, dl, pl, x, xl, pe, pel, sc, scl], _ => exact h
     ) (hpost := by
      intro vs m₁ m₂ m' r hlen hb h
      match vs, hlen with
      | [o, ol, d, dl, pl, x, xl, pe, pel, sc, scl], _ =>
        simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ m₁ m' r at h
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ m₂ m' r
        dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
        simp only [toNat_swA] at h ⊢
        rw [bytesAt_of hb.2.1, bytesAt_of hb.2.2.1, bytesAt_of hb.2.2.2.1]
        exact h
     ) (hexit := by
      intro vs m m₁ m₂ r hlen hp hb h
      match vs, hlen with
      | [o, ol, d, dl, pl, x, xl, pe, pel, sc, scl], _ =>
          simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
          change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
          change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
          change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
          dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
          simp only [toNat_swA] at hp h ⊢
          exact fun hd hq => written_of (bytesAt_of hb.1) (h hd hq)
     ) (hleak := by
      dsimp only [Sig.LeakLocal]
      intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [o, ol, d, dl, pl, x, xl, pe, pel, sc, scl], _ =>
        simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _, _, _] _ _ m₁ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _, _, _] _ _ m₂
        dsimp only [Curry.apply, ArgWord.ofRaw]
        simp only [toNat_swA]
        rw [bytesAt_of hb.2.1, bytesAt_of hb.2.2.1, bytesAt_of hb.2.2.2.1])⟩

/-- `Spec.Ffdh.checkPrivateContract`'s pre- and postcondition and leak read the memory only
within the buffers, as a forwarding call needs. -/
theorem checkPrivate_fwd : LocalContract X86_64.abi Spec.Ffdh.checkPrivateSig (fun n => Spec.Ffdh.checkPrivateContract X86_64.abi n) :=
  ⟨_, _, _, _, fun _ => rfl,
   EntryLocal.ofBufs (hpre := by
      intro vs _ _ hlen _ h
      match vs, hlen with
      | [d, dl, pl, y, yl, x, xl, sc, scl], _ => exact h
     ) (hpost := by
      intro vs m₁ m₂ m' r hlen hb h
      match vs, hlen with
      | [d, dl, pl, y, yl, x, xl, sc, scl], _ =>
        simp only [Spec.Ffdh.checkPrivateSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ m₁ m' r at h
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ m₂ m' r
        dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
        simp only [toNat_swA] at h ⊢
        rw [bytesAt_of hb.1, bytesAt_of hb.2.1, bytesAt_of hb.2.2.1]
        exact h
     ) (hexit := by
      intro vs m m₁ m₂ r hlen _ _ h
      match vs, hlen with
      | [d, dl, pl, y, yl, x, xl, sc, scl], _ => exact h
     ) (hleak := by
      dsimp only [Sig.LeakLocal]
      intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [d, dl, pl, y, yl, x, xl, sc, scl], _ =>
        simp only [Spec.Ffdh.checkPrivateSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ m₁ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ m₂
        dsimp only [Curry.apply, ArgWord.ofRaw]
        simp only [toNat_swA]
        rw [bytesAt_of hb.1, bytesAt_of hb.2.1, bytesAt_of hb.2.2.1])⟩

/-- `Spec.Ffdh.derivePublicContract`'s pre- and postcondition and leak read the memory only
within the buffers, as a forwarding call needs. -/
theorem derivePublic_fwd : LocalContract X86_64.abi Spec.Ffdh.derivePublicSig (fun n => Spec.Ffdh.derivePublicContract X86_64.abi n) :=
  ⟨_, _, _, _, fun _ => rfl,
   EntryLocal.ofBufs (hpre := by
      intro vs _ _ hlen _ h
      match vs, hlen with
      | [y, yl, d, dl, pl, x, xl, sc, scl], _ => exact h
     ) (hpost := by
      intro vs m₁ m₂ m' r hlen hb h
      match vs, hlen with
      | [y, yl, d, dl, pl, x, xl, sc, scl], _ =>
        simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ m₁ m' r at h
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ m₂ m' r
        dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
        simp only [toNat_swA] at h ⊢
        rw [bytesAt_of hb.2.1, bytesAt_of hb.2.2.1]
        exact h
     ) (hexit := by
      intro vs m m₁ m₂ r hlen hp hb h
      match vs, hlen with
      | [y, yl, d, dl, pl, x, xl, sc, scl], _ =>
          simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
          change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _] _ _ m at hp
          change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
          change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ _ m₂ r
          dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
          simp only [toNat_swA] at hp h ⊢
          have e : ∀ X, X = yl.toNat → Spec.Rsa.bytesAt m₂ y X = Spec.Rsa.bytesAt m₁ y X :=
            fun X hX => hX ▸ bytesAt_of hb.1
          rw [e _ hp.2.2.1.symm]
          exact h
     ) (hleak := by
      dsimp only [Sig.LeakLocal]
      intro vs m₁ m₂ hlen hb
      match vs, hlen with
      | [y, yl, d, dl, pl, x, xl, sc, scl], _ =>
        simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ m₁ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ m₂
        dsimp only [Curry.apply, ArgWord.ofRaw]
        simp only [toNat_swA]
        rw [bytesAt_of hb.2.1, bytesAt_of hb.2.2.1])⟩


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

theorem public_stub : stubSideG (Impl.Ffdh.X86_64.Domain.CheckPublic.code stubMM stubEx stubR2) VecLevel.sse.level stubStack 8 [] = true := by lit_decide

theorem public_fill (v : RoundImpl) (e : ExpImpl) :
    FillG (level v e).level stubStack (Impl.Ffdh.X86_64.Domain.CheckPublic.code stubMM stubEx stubR2) (CheckPublic.publicCode v e) := by
  have hm := mm_side v e
  have hx := ex_side v e ⟨rfl, rfl⟩
  unfold CheckPublic.publicCode
  simp only [Impl.Ffdh.X86_64.Domain.CheckPublic.code, Impl.Ffdh.X86_64.Domain.CheckPublic.body, Impl.Ffdh.X86_64.Domain.CheckPublic.main, Impl.Ffdh.X86_64.Domain.CheckPublic.subgroup, Impl.Ffdh.X86_64.Domain.pow, List.append_assoc, List.cons_append, List.nil_append]
  fill_gen

theorem public_sat48 : ∃ s, (Spec.Ffdh.checkPublicContract X86_64.abi 48).pre s := by
  sig_implies_sat [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, Proof.Ffdh.X86_64.CheckPublic.stackArgs_one, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [Proof.Ffdh.X86_64.CheckPublic.cpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Proof.Ffdh.X86_64.CheckPublic.cpSat

theorem exchange_sat80 : ∃ s, (Spec.Ffdh.exchangeContract X86_64.abi 80).pre s := by
  sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, Proof.Ffdh.X86_64.Exchange.stackArgs_five, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [Proof.Ffdh.X86_64.Exchange.exSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Proof.Ffdh.X86_64.Exchange.exSat

theorem private_sat64 : ∃ s, (Spec.Ffdh.checkPrivateContract X86_64.abi 64).pre s := by
  sig_implies_sat [Spec.Ffdh.checkPrivateContract, Spec.Ffdh.checkPrivateSig, abi, argRegs, Proof.Ffdh.X86_64.CheckPrivate.stackArgs_three, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [Proof.Ffdh.X86_64.CheckPrivate.kpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Proof.Ffdh.X86_64.CheckPrivate.kpSat

theorem derive_sat64 : ∃ s, (Spec.Ffdh.derivePublicContract X86_64.abi 64).pre s := by
  sig_implies_sat [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, Proof.Ffdh.X86_64.DerivePublic.stackArgs_three, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [Proof.Ffdh.X86_64.DerivePublic.dvSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Proof.Ffdh.X86_64.DerivePublic.dvSat

theorem public_sat40 : ∃ s, (Spec.Ffdh.checkPublicContract X86_64.abi 40).pre s := by
  sig_implies_sat [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, Proof.Ffdh.X86_64.CheckPublic.stackArgs_one, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [Proof.Ffdh.X86_64.CheckPublic.cpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Proof.Ffdh.X86_64.CheckPublic.cpSat

/-- `Spec.Ffdh.checkPublicApi`'s function as emitted over `v` and `e`: its code called
through a forwarding call inside a frame record in Go's shape, then its cleanup
(`goVerifiedScrubbedForwardFillG`). It meets its contract in constant time and returns
without secret residue. -/
theorem public_scrubbed (v : RoundImpl) (e : ExpImpl) (name : String) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkPublic (level v e) name v.mm (e.code v.mm))
      (Spec.Ffdh.checkPublicContract X86_64.abi 40) 32 :=
  goVerifiedScrubbedForwardFillK (lm := loopMin) (stack := 8) (bytes := 8) _ checkPublic_fwd (CheckPublic.publicCode_verified v e)
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (CheckPublic.publicCode_sp v e) (public_fill v e)
    (Nat.zero_le _) (Nat.le_refl _) public_sat40 (ha := public_stub)

theorem public_spSafe (v : RoundImpl) (e : ExpImpl) (name : String) :
    (Impl.Ffdh.X86_64.Fn.checkPublic (level v e) name v.mm (e.code v.mm)).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG (CheckPublic.publicCode_sp v e)))

theorem exchange_stub : stubSideG (Impl.Ffdh.X86_64.Domain.Exchange.code stubMM stubEx stubR2) VecLevel.sse.level stubStack 8 [] = true := by lit_decide

theorem exchange_fill (v : RoundImpl) (e : ExpImpl) :
    FillG (level v e).level stubStack (Impl.Ffdh.X86_64.Domain.Exchange.code stubMM stubEx stubR2) (Exchange.exchangeCode v e) := by
  have hm := mm_side v e
  have hx := ex_side v e ⟨rfl, rfl⟩
  unfold Exchange.exchangeCode
  simp only [Impl.Ffdh.X86_64.Domain.Exchange.code, Impl.Ffdh.X86_64.Domain.Exchange.body, Impl.Ffdh.X86_64.Domain.Exchange.main, Impl.Ffdh.X86_64.Domain.pow, List.append_assoc, List.cons_append, List.nil_append]
  fill_gen

theorem exchange_sat72 : ∃ s, (Spec.Ffdh.exchangeContract X86_64.abi 72).pre s := by
  sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, Proof.Ffdh.X86_64.Exchange.stackArgs_five, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [Proof.Ffdh.X86_64.Exchange.exSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Proof.Ffdh.X86_64.Exchange.exSat

/-- `Spec.Ffdh.exchangeApi`'s function as emitted over `v` and `e`: its code called
through a forwarding call inside a frame record in Go's shape, then its cleanup
(`goVerifiedScrubbedForwardFillG`). It meets its contract in constant time and returns
without secret residue. -/
theorem exchange_scrubbed (v : RoundImpl) (e : ExpImpl) (name : String) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.exchange (level v e) name v.mm (e.code v.mm))
      (Spec.Ffdh.exchangeContract X86_64.abi 72) 32 :=
  goVerifiedScrubbedForwardFillK (lm := loopMin) (stack := 8) (bytes := 40) _ exchange_fwd (Exchange.exchangeCode_verified v e)
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (Exchange.exchangeCode_sp v e) (exchange_fill v e)
    (Nat.zero_le _) (Nat.le_refl _) exchange_sat72 (ha := exchange_stub)

theorem exchange_spSafe (v : RoundImpl) (e : ExpImpl) (name : String) :
    (Impl.Ffdh.X86_64.Fn.exchange (level v e) name v.mm (e.code v.mm)).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG (Exchange.exchangeCode_sp v e)))

theorem private_stub : stubSideG (Impl.Ffdh.X86_64.Domain.CheckPrivate.code stubMM stubEx stubR2) VecLevel.sse.level stubStack 8 [] = true := by lit_decide

theorem private_fill (v : RoundImpl) (e : ExpImpl) :
    FillG (level v e).level stubStack (Impl.Ffdh.X86_64.Domain.CheckPrivate.code stubMM stubEx stubR2) (CheckPrivate.privateCode v e) := by
  have hm := mm_side v e
  have hx := ex_side v e ⟨rfl, rfl⟩
  unfold CheckPrivate.privateCode
  simp only [Impl.Ffdh.X86_64.Domain.CheckPrivate.code, Impl.Ffdh.X86_64.Domain.CheckPrivate.body, Impl.Ffdh.X86_64.Domain.CheckPrivate.main, Impl.Ffdh.X86_64.Domain.CheckPrivate.tail, Impl.Ffdh.X86_64.Domain.pow, List.append_assoc, List.cons_append, List.nil_append]
  fill_gen

theorem private_sat56 : ∃ s, (Spec.Ffdh.checkPrivateContract X86_64.abi 56).pre s := by
  sig_implies_sat [Spec.Ffdh.checkPrivateContract, Spec.Ffdh.checkPrivateSig, abi, argRegs, Proof.Ffdh.X86_64.CheckPrivate.stackArgs_three, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [Proof.Ffdh.X86_64.CheckPrivate.kpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Proof.Ffdh.X86_64.CheckPrivate.kpSat

/-- `Spec.Ffdh.checkPrivateApi`'s function as emitted over `v` and `e`: its code called
through a forwarding call inside a frame record in Go's shape, then its cleanup
(`goVerifiedScrubbedForwardFillG`). It meets its contract in constant time and returns
without secret residue. -/
theorem private_scrubbed (v : RoundImpl) (e : ExpImpl) (name : String) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkPrivate (level v e) name v.mm (e.code v.mm))
      (Spec.Ffdh.checkPrivateContract X86_64.abi 56) 32 :=
  goVerifiedScrubbedForwardFillK (lm := loopMin) (stack := 8) (bytes := 24) _ checkPrivate_fwd (CheckPrivate.privateCode_verified v e)
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (CheckPrivate.privateCode_sp v e) (private_fill v e)
    (Nat.zero_le _) (Nat.le_refl _) private_sat56 (ha := private_stub)

theorem private_spSafe (v : RoundImpl) (e : ExpImpl) (name : String) :
    (Impl.Ffdh.X86_64.Fn.checkPrivate (level v e) name v.mm (e.code v.mm)).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG (CheckPrivate.privateCode_sp v e)))

theorem derive_stub : stubSideG (Impl.Ffdh.X86_64.Domain.DerivePublic.code stubMM stubEx stubR2) VecLevel.sse.level stubStack 8 [] = true := by lit_decide

theorem derive_fill (v : RoundImpl) (e : ExpImpl) :
    FillG (level v e).level stubStack (Impl.Ffdh.X86_64.Domain.DerivePublic.code stubMM stubEx stubR2) (DerivePublic.deriveCode v e) := by
  have hm := mm_side v e
  have hx := ex_side v e ⟨rfl, rfl⟩
  unfold DerivePublic.deriveCode
  simp only [Impl.Ffdh.X86_64.Domain.DerivePublic.code, Impl.Ffdh.X86_64.Domain.DerivePublic.body, Impl.Ffdh.X86_64.Domain.DerivePublic.main, Impl.Ffdh.X86_64.Domain.DerivePublic.tail, Impl.Ffdh.X86_64.Domain.pow, List.append_assoc, List.cons_append, List.nil_append]
  fill_gen

theorem derive_sat56 : ∃ s, (Spec.Ffdh.derivePublicContract X86_64.abi 56).pre s := by
  sig_implies_sat [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, Proof.Ffdh.X86_64.DerivePublic.stackArgs_three, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [Proof.Ffdh.X86_64.DerivePublic.dvSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Proof.Ffdh.X86_64.DerivePublic.dvSat

/-- `Spec.Ffdh.derivePublicApi`'s function as emitted over `v` and `e`: its code called
through a forwarding call inside a frame record in Go's shape, then its cleanup
(`goVerifiedScrubbedForwardFillG`). It meets its contract in constant time and returns
without secret residue. -/
theorem derive_scrubbed (v : RoundImpl) (e : ExpImpl) (name : String) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.derivePublic (level v e) name v.mm (e.code v.mm))
      (Spec.Ffdh.derivePublicContract X86_64.abi 56) 32 :=
  goVerifiedScrubbedForwardFillK (lm := loopMin) (stack := 8) (bytes := 24) _ derivePublic_fwd (DerivePublic.deriveCode_verified v e)
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (DerivePublic.deriveCode_sp v e) (derive_fill v e)
    (Nat.zero_le _) (Nat.le_refl _) derive_sat56 (ha := derive_stub)

theorem derive_spSafe (v : RoundImpl) (e : ExpImpl) (name : String) :
    (Impl.Ffdh.X86_64.Fn.derivePublic (level v e) name v.mm (e.code v.mm)).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (forward_spSafeG (DerivePublic.deriveCode_sp v e)))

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
theorem domain_scrubbed.body (v : RoundImpl) (e : ExpImpl) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkDomain.body (level v e) v.mm (e.code v.mm))
      (Spec.Ffdh.checkDomainApi.contract (X86_64.abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 8) 32 :=
  verifiedScrubbedAllFillG (api := Spec.Ffdh.checkDomainApi)
    { code := VettedValidation.emittedCode v e
      verified := VettedValidation.verified v e
      spSafe := VettedValidation.sp_safe v e } _ (Proof.Ffdh.X86_64.Scrub.checkDomainOut 8 Impl.Ffdh.X86_64.VettedValidation.tableConsts)
    (domain_fill v e) (Nat.zero_le _) (Nat.le_refl _) (ha := domain_stub)

/-- The depth and indirect calls of code filled from a stub, from the stub's
side check. -/
theorem fillG_facts {k ks : Nat} {n : String → Nat} {a b : Prog isa} {stack : Nat} (hf : FillG k n a b)
    (ha : stubSideG a ks n stack [] = true) :
    b.x86_64Depth ≤ stack ∧ (UpperLock.inames b).isEmpty = true := by
  simp only [stubSideG, ble_depthGK, lvAll_eq, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨hd, -⟩, ht⟩ := ha
  refine ⟨Nat.le_trans hf.depth_le hd, ?_⟩
  rw [hf.inames_eq]
  unfold tablesCall at ht
  cases h : UpperLock.inames a with
  | nil => rfl
  | cons f fs =>
    rw [h] at ht
    simp [tableFns] at ht

theorem domain_scrubbed (v : RoundImpl) (e : ExpImpl) :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkDomain (level v e) v.mm (e.code v.mm))
      (Spec.Ffdh.checkDomainApi.contract (X86_64.abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) (8 + 16)) 32 := by
  have hf := fillG_facts (domain_fill v e) domain_stub
  unfold Impl.Ffdh.X86_64.Fn.checkDomain
  exact X86_64.Scrub.framed_scrubKs (c := VettedValidation.emittedCode v e) (n := 8) (domain_scrubbed.body v e)
    (Proof.Ffdh.X86_64.Scrub.checkDomainOut 8 Impl.Ffdh.X86_64.VettedValidation.tableConsts)
    (VettedValidation.sp_safe v e) hf.1 (Nat.le_refl _) hf.2
    (hsat := by exact VG.X86_64.sat_constsOf [0, 128, 64, 0, 1056] (by decide) (by decide) (by decide +kernel)
                    (by decide +kernel) (by decide +kernel) (by exact ⟨⟨(by decide), (by decide)⟩, (Or.inl (by decide)), (by decide)⟩))

theorem domain_spSafe (v : RoundImpl) (e : ExpImpl) :
    (Impl.Ffdh.X86_64.Fn.checkDomain (level v e) v.mm (e.code v.mm)).all (fun i => !isa.writesSp i) = true := by
  unfold Impl.Ffdh.X86_64.Fn.checkDomain
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.Ffdh.X86_64.Fn.checkDomain.body
  exact scrubKs_spSafe (VettedValidation.sp_safe v e)

end VG.Proof.Ffdh.X86_64.DomainScrub
