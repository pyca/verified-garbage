module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedArgs
public import VerifiedGarbage.Spec.Ffdh.Contract
public import VerifiedGarbage.Spec.Ffdh.DerivePublicContract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Ffdh.X86_64.Scrub
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckPublic.Verified
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckPrivate.Start
import VerifiedGarbage.Proof.Ffdh.X86_64.DerivePublic.Backend
import VerifiedGarbage.Proof.Ffdh.X86_64.Exchange.StagesCT

/-! # FFDH on x86-64: the domain operations in the frame that copies their stack arguments

Each domain operation's contract for the stack of that frame, and its pre-
and postcondition and leakage read the memory on entry only within its
buffers (`SaveArgsFactsP`), for every variant's stack (at most 16 bytes). -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.SaveArgsFacts

open VG VG.X86_64 VG.X86_64.Scrub

private theorem toNat_sw0 (x : BitVec 64) : (x.setWidth abi.ptrBits).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, ScrubAbi.plain.ptrBits]
  exact Nat.mod_eq_of_lt x.isLt

theorem cpSat48 : ∃ s, (Spec.Ffdh.checkPublicContract abi 48).pre s := by
  sig_implies_sat [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, CheckPublic.stackArgs_one, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [CheckPublic.cpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using CheckPublic.cpSat

theorem kpSat64 : ∃ s, (Spec.Ffdh.checkPrivateContract abi 64).pre s := by
  sig_implies_sat [Spec.Ffdh.checkPrivateContract, Spec.Ffdh.checkPrivateSig, abi, argRegs, CheckPrivate.stackArgs_three, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [CheckPrivate.kpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using CheckPrivate.kpSat

theorem dvSat64 : ∃ s, (Spec.Ffdh.derivePublicContract abi 64).pre s := by
  sig_implies_sat [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, DerivePublic.stackArgs_three, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [DerivePublic.dvSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using DerivePublic.dvSat

theorem exSat80 : ∃ s, (Spec.Ffdh.exchangeContract abi 80).pre s := by
  sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, Exchange.stackArgs_five, List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
    [Exchange.exSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Exchange.exSat

theorem public_saveFacts {stack : Nat} (hs : stack ≤ 16) : SaveArgsFactsP Spec.Ffdh.checkPublicApi stack 24 where
  uniform := by
    refine ⟨_, _, _, fun n => (rfl : Spec.Ffdh.checkPublicContract abi n = _), ?_, ?_, ?_⟩
    · show PreLocalA Spec.Ffdh.checkPublicSig _
      intro vs m₁ m₂ hl _ _ h
      match vs, hl with
      | [_, _, _, _, _, _, _], _ => exact h
    · show PostLocalP Spec.Ffdh.checkPublicSig _ _
      intro vs m₁ m₂ m' r hl _ hb _ h
      match vs, hl with
      | [_, _, _, _, _, _, _], _ =>
        simp only [Spec.Ffdh.checkPublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ m₁ m' r at h
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _] _ _ m₂ m' r
        dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
        simpa only [toNat_sw0, Scrub.bytesAt_of hb.1, Scrub.bytesAt_of hb.2.1] using h
    · refine Sig.LeakLocalL.toP ?_
      show Sig.Local abi.ptrBits Spec.Ffdh.checkPublicSig _
      intro vs m₁ m₂ hl hb _
      match vs, hl with
      | [_, _, _, _, _, _, _], _ =>
        simp only [Spec.Ffdh.checkPublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _] _ _ m₁ =
          @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _] _ _ m₂
        dsimp only [Curry.apply, ArgWord.ofRaw]
        simp only [toNat_sw0, Scrub.bytesAt_of hb.1, Scrub.bytesAt_of hb.2.1]
  args := by decide
  frame := by decide
  sat := sat_anti (by omega) cpSat48

theorem private_saveFacts {stack : Nat} (hs : stack ≤ 16) : SaveArgsFactsP Spec.Ffdh.checkPrivateApi stack 40 where
  uniform := by
    refine ⟨_, _, _, fun n => (rfl : Spec.Ffdh.checkPrivateContract abi n = _), ?_, ?_, ?_⟩
    · show PreLocalA Spec.Ffdh.checkPrivateSig _
      intro vs m₁ m₂ hl _ _ h
      match vs, hl with
      | [_, _, _, _, _, _, _, _, _], _ => exact h
    · show PostLocalP Spec.Ffdh.checkPrivateSig _ _
      intro vs m₁ m₂ m' r hl _ hb _ h
      match vs, hl with
      | [_, _, _, _, _, _, _, _, _], _ =>
        simp only [Spec.Ffdh.checkPrivateSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ m₁ m' r at h
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ m₂ m' r
        dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
        simpa only [toNat_sw0, Scrub.bytesAt_of hb.1, Scrub.bytesAt_of hb.2.1, Scrub.bytesAt_of hb.2.2.1] using h
    · refine Sig.LeakLocalL.toP ?_
      show Sig.Local abi.ptrBits Spec.Ffdh.checkPrivateSig _
      intro vs m₁ m₂ hl hb _
      match vs, hl with
      | [_, _, _, _, _, _, _, _, _], _ =>
        simp only [Spec.Ffdh.checkPrivateSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ m₁ =
          @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ m₂
        dsimp only [Curry.apply, ArgWord.ofRaw]
        simp only [toNat_sw0, Scrub.bytesAt_of hb.1, Scrub.bytesAt_of hb.2.1, Scrub.bytesAt_of hb.2.2.1]
  args := by decide
  frame := by decide
  sat := sat_anti (by omega) kpSat64

theorem derive_saveFacts {stack : Nat} (hs : stack ≤ 16) : SaveArgsFactsP Spec.Ffdh.derivePublicApi stack 40 where
  uniform := by
    refine ⟨_, _, _, fun n => (rfl : Spec.Ffdh.derivePublicContract abi n = _), ?_, ?_, ?_⟩
    · show PreLocalA Spec.Ffdh.derivePublicSig _
      intro vs m₁ m₂ hl _ _ h
      match vs, hl with
      | [_, _, _, _, _, _, _, _, _], _ => exact h
    · show PostLocalP Spec.Ffdh.derivePublicSig _ _
      intro vs m₁ m₂ m' r hl _ hb _ h
      match vs, hl with
      | [_, _, _, _, _, _, _, _, _], _ =>
        simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ m₁ m' r at h
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _] _ _ m₂ m' r
        dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
        simpa only [toNat_sw0, Scrub.bytesAt_of hb.2.1, Scrub.bytesAt_of hb.2.2.1] using h
    · refine Sig.LeakLocalL.toP ?_
      show Sig.Local abi.ptrBits Spec.Ffdh.derivePublicSig _
      intro vs m₁ m₂ hl hb _
      match vs, hl with
      | [_, _, _, _, _, _, _, _, _], _ =>
        simp only [Spec.Ffdh.derivePublicSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ m₁ =
          @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _] _ _ m₂
        dsimp only [Curry.apply, ArgWord.ofRaw]
        simp only [toNat_sw0, Scrub.bytesAt_of hb.2.1, Scrub.bytesAt_of hb.2.2.1]
  args := by decide
  frame := by decide
  sat := sat_anti (by omega) dvSat64

theorem exchange_saveFacts {stack : Nat} (hs : stack ≤ 16) : SaveArgsFactsP Spec.Ffdh.exchangeApi stack 56 where
  uniform := by
    refine ⟨_, _, _, fun n => (rfl : Spec.Ffdh.exchangeContract abi n = _), ?_, ?_, ?_⟩
    · show PreLocalA Spec.Ffdh.exchangeSig _
      intro vs m₁ m₂ hl _ _ h
      match vs, hl with
      | [_, _, _, _, _, _, _, _, _, _, _], _ => exact h
    · show PostLocalP Spec.Ffdh.exchangeSig _ _
      intro vs m₁ m₂ m' r hl _ hb _ h
      match vs, hl with
      | [_, _, _, _, _, _, _, _, _, _, _], _ =>
        simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ m₁ m' r at h
        change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _] _ _ m₂ m' r
        dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
        simpa only [toNat_sw0, Scrub.bytesAt_of hb.2.1, Scrub.bytesAt_of hb.2.2.1, Scrub.bytesAt_of hb.2.2.2.1] using h
    · refine Sig.LeakLocalL.toP ?_
      show Sig.Local abi.ptrBits Spec.Ffdh.exchangeSig _
      intro vs m₁ m₂ hl hb _
      match vs, hl with
      | [_, _, _, _, _, _, _, _, _, _, _], _ =>
        simp only [Spec.Ffdh.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size] at hb
        change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _, _, _] _ _ m₁ =
          @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _, _, _] _ _ m₂
        dsimp only [Curry.apply, ArgWord.ofRaw]
        simp only [toNat_sw0, Scrub.bytesAt_of hb.2.1, Scrub.bytesAt_of hb.2.2.1, Scrub.bytesAt_of hb.2.2.2.1]
  args := by decide
  frame := by decide
  sat := sat_anti (by omega) exSat80

end VG.Proof.Ffdh.X86_64.SaveArgsFacts
