module

public import VerifiedGarbage.Impl.RsaOaep.X86_64
public import VerifiedGarbage.Impl.RsaOaep.X86_64.Fn
public import VerifiedGarbage.Impl.RsaOaep.X86_64.Precomputed
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.HashTable.X86_64
public import VerifiedGarbage.Proof.MdHashTable.X86_64.Up
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Core
public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Variant
public import VerifiedGarbage.Proof.Rsa.PreKey
public import VerifiedGarbage.Proof.Rsa.X86_64.PrivScrub
public import VerifiedGarbage.Proof.Rsa.X86_64.PublicImpl
public import VerifiedGarbage.Proof.Rsa.X86_64.Scrub
public import VerifiedGarbage.Proof.RsaOaep.X86_64.DecCorrect
public import VerifiedGarbage.Proof.RsaOaep.X86_64.DecMain
public import VerifiedGarbage.Proof.RsaOaep.X86_64.DecPCall
public import VerifiedGarbage.Proof.RsaOaep.X86_64.EncCT
public import VerifiedGarbage.Proof.RsaOaep.X86_64.EncMain
public import VerifiedGarbage.Proof.RsaOaep.X86_64.LabelCT
public import VerifiedGarbage.Proof.RsaOaep.X86_64.Mgf
public import VerifiedGarbage.Proof.RsaOaep.X86_64.PcCT
public import VerifiedGarbage.Proof.RsaOaep.X86_64.Stack
public import VerifiedGarbage.Proof.RsaPkcs1Enc.X86_64.DecContract
public import VerifiedGarbage.Proof.Framework.X86_64.SaveArgsTables
public import VerifiedGarbage.Spec.RsaOaep.MdTables
import VerifiedGarbage.Proof.Rsa.X86_64.SaveArgsLocal
public import VerifiedGarbage.Proof.Variants.MdHash.X86_64
import VerifiedGarbage.Proof.Bignum.X86_64.CrtExp
import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
import VerifiedGarbage.Proof.Bignum.X86_64.PubVerified
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Rsa.PreWords
import VerifiedGarbage.Proof.Rsa.X86_64.PrivCT
import VerifiedGarbage.Proof.Rsa.X86_64.PrivImpl
import VerifiedGarbage.Proof.RsaOaep.X86_64.EncCall
import VerifiedGarbage.Proof.RsaOaep.X86_64.EncEm
import VerifiedGarbage.Proof.RsaOaep.X86_64.Good
import VerifiedGarbage.Proof.RsaOaep.X86_64.Hash
import VerifiedGarbage.Spec.RsaPkcs1Sig
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtExp
meta import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.RsaOaep.X86_64.DecCorrect
meta import VerifiedGarbage.Proof.RsaOaep.X86_64.DecMain
meta import VerifiedGarbage.Proof.RsaOaep.X86_64.EncCT
meta import VerifiedGarbage.Proof.RsaOaep.X86_64.EncEm
meta import VerifiedGarbage.Proof.RsaOaep.X86_64.EncMain
meta import VerifiedGarbage.Proof.RsaOaep.X86_64.Good
meta import VerifiedGarbage.Proof.RsaOaep.X86_64.Hash
meta import VerifiedGarbage.Proof.RsaOaep.X86_64.LabelCT
meta import VerifiedGarbage.Proof.RsaOaep.X86_64.Mgf
meta import VerifiedGarbage.Spec.RsaPkcs1Sig

/-! ### `RsaOaep.X86_64.DecSteps`, which only this module used -/

section

/-!
# RSAES-OAEP decryption on x86-64: the points between the pieces

What the constant-time proof needs to know of one run between the pieces of
`decMain`: in the frame, with the argument slots as the prologue stored them
(`DW`), and MGF1's slots too before MGF1 (`DWM`). Each piece's step is its
correctness lemma, of which only this is kept.
-/

@[expose] public section

/-! ## RSAES-OAEP with tables on x86-64: the contracts in the frame that copies the stack arguments

The pre- and postcondition and leakage of each function read the memory on
entry only within its buffers and tables (`SaveArgsFactsT`). -/

namespace VG.Proof.RsaOaep.X86_64.SaveArgsFacts

open VG VG.X86_64 VG.X86_64.Scrub VG.Proof.Rsa.X86_64.SaveArgsLocal

theorem enc_uniform (T : List FnTable) : ∃ (pre : Curry (Spec.RsaOaep.encryptMdTablesSig.words abi.ptrBits) (Mem → Prop))
      (post : Spec.RsaOaep.encryptMdTablesSig.Post abi.ptrBits)
      (leak : Option (Curry (Spec.RsaOaep.encryptMdTablesSig.words abi.ptrBits) (Mem → List Nat))),
      (∀ n, Spec.RsaOaep.encryptMdTablesApi.contract (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]) n =
      Spec.RsaOaep.encryptMdTablesSig.contract (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]) pre post
        Spec.RsaOaep.encryptMdTablesApi.writeArgs n leak) ∧
    PreLocalA Spec.RsaOaep.encryptMdTablesSig pre ∧ PostLocalP Spec.RsaOaep.encryptMdTablesSig pre post ∧
      Sig.LeakLocalLP abi.ptrBits Spec.RsaOaep.encryptMdTablesSig pre leak := by
  refine ⟨_, _, _, fun n => (rfl : Spec.RsaOaep.encryptMdTablesContract
    (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]) n = _), ?_, ?_, ?_⟩
  · intro vs m₁ m₂ hl hb hlst h
    match vs, hl with
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
      simp only [Spec.RsaOaep.encryptMdTablesSig, Spec.MdHashTable.param, Sig.lists, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlst
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m₁ at h
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have hpb : (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits = 64 := rfl
      simpa only [Spec.RsaOaep.seedLenMdOk, hashAt_of hpb hlst.1] using h
  · intro vs m₁ m₂ m' r hl hp hb hlst h
    match vs, hl with
    | [_, _, n, _, e, _, label, _, msg, _, seed, seedLen, _, _, pre, _, hash, mgf1], _ =>
      simp only [Spec.RsaOaep.encryptMdTablesSig, Spec.MdHashTable.param, Sig.lists, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlst
      simp only [Spec.RsaOaep.encryptMdTablesSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₂ at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [.addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₁ m' r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [.addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₂ m' r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h hp ⊢
      have hpb : (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits = 64 := rfl
      intro H G hH hG hP
      have hs : (seedLen.setWidth (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits).toNat = H.len := hp.2.2.2.2.2.2 H hH
      rw [toNat_swT] at hs
      rw [hashAt_of hpb hlst.1] at hH
      rw [hashAt_of hpb hlst.2] at hG
      rw [← hs]
      simp only [toNat_swT, bytesAt_of hb.2.1, bytesAt_of hb.2.2.1, bytesAt_of hb.2.2.2.1, bytesAt_of hb.2.2.2.2.1,
        bytesAt_of hb.2.2.2.2.2.1, wordsAt_of hb.2.2.2.2.2.2.2] at hP ⊢
      rw [hs]
      exact h H G hH hG hP
  · refine Sig.LeakLocalL.toP ?_
    intro vs m₁ m₂ hl hb _
    match vs, hl with
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ =>
      simp only [Spec.RsaOaep.encryptMdTablesSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → List Nat)
        [.addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₁ = @Curry.apply (Mem → List Nat)
        [.addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      simp only [toNat_swT, bytesAt_of hb.2.1, bytesAt_of hb.2.2.1, wordsAt_of hb.2.2.2.2.2.2.2]

theorem dec_uniform (T : List FnTable) : ∃ (pre : Curry (Spec.RsaOaep.decryptPrecomputedMdTablesSig.words abi.ptrBits) (Mem → Prop))
      (post : Spec.RsaOaep.decryptPrecomputedMdTablesSig.Post abi.ptrBits)
      (leak : Option (Curry (Spec.RsaOaep.decryptPrecomputedMdTablesSig.words abi.ptrBits) (Mem → List Nat))),
      (∀ n, Spec.RsaOaep.decryptPrecomputedMdTablesApi.contract
          (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]) n =
        Spec.RsaOaep.decryptPrecomputedMdTablesSig.contract
          (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]) pre post
          Spec.RsaOaep.decryptPrecomputedMdTablesApi.writeArgs n leak) ∧
    PreLocalA Spec.RsaOaep.decryptPrecomputedMdTablesSig pre ∧
      PostLocalP Spec.RsaOaep.decryptPrecomputedMdTablesSig pre post ∧
      Sig.LeakLocalLP abi.ptrBits Spec.RsaOaep.decryptPrecomputedMdTablesSig pre leak := by
  refine ⟨_, _, _, fun n => (rfl : Spec.RsaOaep.decryptPrecomputedMdTablesContract
    (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]) n = _), ?_, ?_, ?_⟩
  · intro vs m₁ m₂ hl hb _ h
    match vs, hl with
    | [out, outLen, msgLen, n, nLen, e, eLen, p, pLen, q, qLen, dp, dpLen, dq, dqLen, qinv, qinvLen, label, labelLen, ct, ctLen, scr, scrLen, hash, mgf1, pre, preLen], _ =>
      simp only [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, Spec.MdHashTable.param,
        Sig.bufs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₁ at h
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      simp only [toNat_swT] at h ⊢
      simpa only [bytesAt_of hb.2.2.1, bytesAt_of hb.2.2.2.2.1, bytesAt_of hb.2.2.2.2.2.1, wordsAt_of hb.2.2.2.2.2.2.2.2.2.2.2.2] using h
  · intro vs m₁ m₂ m' r hl hp hb hlst h
    match vs, hl with
    | [out, outLen, msgLen, n, nLen, e, eLen, p, pLen, q, qLen, dp, dpLen, dq, dqLen, qinv, qinvLen, label, labelLen, ct, ctLen, scr, scrLen, hash, mgf1, pre, preLen], _ =>
      simp only [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, Spec.MdHashTable.param,
        Sig.lists, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hlst
      simp only [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, Spec.MdHashTable.param,
        Sig.bufs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₂ at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [.addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₁ m' r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [.addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₂ m' r
      dsimp only [Curry.apply, ArgWord.ofRaw] at h hp ⊢
      simp only [toNat_swT] at h hp ⊢
      have hpb : (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits = 64 := rfl
      obtain ⟨-, -, e1, -, -, -, -, -, -, e2, e3, e4, -⟩ := hp
      rw [e1, e2, e3, e4] at hb
      intro H G hH hG
      rw [hashAt_of hpb hlst.1] at hH
      rw [hashAt_of hpb hlst.2] at hG
      simp only [bytesAt_of hb.2.2.1, bytesAt_of hb.2.2.2.1, bytesAt_of hb.2.2.2.2.1, bytesAt_of hb.2.2.2.2.2.1, bytesAt_of hb.2.2.2.2.2.2.1,
        bytesAt_of hb.2.2.2.2.2.2.2.1, bytesAt_of hb.2.2.2.2.2.2.2.2.1, bytesAt_of hb.2.2.2.2.2.2.2.2.2.1, bytesAt_of hb.2.2.2.2.2.2.2.2.2.2.1]
      exact h H G hH hG
  · intro vs m₁ m₂ hl hp hb _
    match vs, hl with
    | [out, outLen, msgLen, n, nLen, e, eLen, p, pLen, q, qLen, dp, dpLen, dq, dqLen, qinv, qinvLen, label, labelLen, ct, ctLen, scr, scrLen, hash, mgf1, pre, preLen], _ =>
      simp only [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, Spec.MdHashTable.param,
        Sig.bufs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₁ at hp
      change @Curry.apply (Mem → List Nat)
        [.addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₁ = @Curry.apply (Mem → List Nat)
        [.addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits,
        .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp ⊢
      simp only [toNat_swT] at hp ⊢
      have hk : Spec.Rsa.precomputedWords nLen.toNat ≤ preLen.toNat := by
        rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; unfold Spec.Rsa.privatePrecomputedWords; omega
      simp only [bytesAt_of hb.2.2.1, bytesAt_of hb.2.2.2.1, leak_of hk hb.2.2.2.2.2.2.2.2.2.2.2.2]

end VG.Proof.RsaOaep.X86_64.SaveArgsFacts


namespace VG.Proof.RsaOaep.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Impl.RsaOaep.X86_64
open VG.Impl.Mgf1.X86_64 (sp seqs mgfXor)
open VG.Proof.MlKem.X86_64 (Keep ifp ifn)
open VG.Impl.Pbkdf2.Md.X86_64 (Hash Stream)
open VG.Proof.Pbkdf2.Md.X86_64 (HashOK Callees MgfLink)

/-- In the frame, with the argument slots as the prologue stored them, and
the digest length `D` in its slot. -/
structure DW (D : Nat) (s t : State) : Prop where
  he : EnvD s t
  L : Lay t (fb s) (stackArg s 15)
  rep : ∃ V W, Rep t.mem (fb s) (stackArg s 15) V W ∧ ArgsD s W ∧ W 13 = BitVec.ofNat 64 D

/-- Before MGF1, with its slots set. -/
structure DWM (D : Nat) (s t : State) (src srcLen dst dstLen : Nat) : Prop where
  he : EnvD s t
  L : Lay t (fb s) (stackArg s 15)
  rep : ∃ V W, Rep t.mem (fb s) (stackArg s 15) V W ∧ ArgsD s W ∧
    W 13 = BitVec.ofNat 64 D ∧ MArgs W (stackArg s 15) src srcLen dst dstLen

theorem decKs_lt : ∀ k ∈ decKs, k < nW := by decide

section
variable {D : Nat} {s t : State} (hp : DPre s)
include hp

/-- The frame and the other writable regions. -/
theorem EnvD.frv (he : EnvD s t) : FrV 3 (fb s) [outR s, mlR s, scrD s] t where
  rsp := he.rsp
  wr := he.wr
  two := rfl
  pw := by
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hp.dKO.sub_left (frame_subD s)
      · exact hp.dKM.sub_left (frame_subD s)
      · exact hp.dKs.sub_left (frame_subD s)
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hp.dOM
      · exact hp.dOs
    · intro r hr
      rw [List.mem_singleton.mp hr]
      exact hp.dMs
  len r hr := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact Nat.le_of_lt (BitVec.isLt _)
    · show 8 ≤ 2 ^ 64; decide
    · have := hp.wS; simp only [scrD]; omega_using [this]

omit hp in
theorem DW.len (h : DW D s t) : word t.mem (fb s) (8 * 13) = BitVec.ofNat 64 D := by
  obtain ⟨V, W, R, -, h13⟩ := h.rep
  rw [R.fr 13 (by decide), h13]

omit hp in
theorem DW.words (h : DW D s t) : ∀ k ∈ decKs, word t.mem (fb s) (8 * k) = decW s k := by
  obtain ⟨V, W, R, hW, -⟩ := h.rep
  intro k hk
  rw [R.fr k (decKs_lt k hk)]
  exact hW k hk

/-- The label, where `hashLabel` finds it. -/
theorem DW.lab (h : DW D s t) {W : Nat → BitVec 64} (hW : ArgsD s W) :
    LabAt t (fb s) (stackArg s 15) W (stackArg s 11) (stackArg s 12).toNat := by
  obtain ⟨-, -, -, -, -, -, -, w27, w28, -⟩ := hW.w
  have hsl := hp.hsl
  have sS : Region.Sub ⟨stackArg s 15, oRsa⟩ (scrD s) := Region.sub_prefix (by unfold oRsa; omega_using [hsl])
  exact ⟨w27, by rw [w28, BitVec.ofNat_toNat, BitVec.setWidth_eq], (stackArg s 12).isLt,
    Covers.left (Covers.of_mem fun r hr => by rw [List.mem_singleton.mp hr, h.he.rd]; exact hp.hrd _ (by simp)),
    hp.dlbs.sub_right sS, hp.dKlb.sub_left (ret_subD s)⟩

end

/-! ## The steps -/

section
variable {s : State} (hp : DPre s)
include hp

theorem dw_hashLabelT {Hm : Hash} (hH : HashOK Hm) (mH : MgfLink Hm hH) {f : Impl.Mgf1.X86_64.Table.Fns}
    (hgi : Table.FnsGood f.init) (hgu : Table.FnsGood f.upd) (hgf : Table.FnsGood f.fin) {t : State}
    (h : DW Hm.D s t) (h35 : word t.mem (fb s) (8 * 35) = stackArg s 17)
    (T : Table.Tab Hm.stream f (fb s) (stackArg s 17) (frameBytes + 8 + 8 * 17) t) :
    WP isa (hashLabelT f oLh) t (DW Hm.D s) := by
  obtain ⟨V, W, R, hW, h13⟩ := h.rep
  exact WP.mono (wp_good (hashLabelT_good hgi hgu hgf oLh)
    (hashLabelT_ok hH.stream hgi hgu (Hs := mH.G) mH.hash T (Table.TJ.refl t _) rfl rfl h.L R
      ((R.fr 35 (by decide)).symm.trans h35) (h.lab hp hW) (Or.inr rfl)))
    fun t3 ⟨⟨L3, rd3, wr3, cs3, V3, R3, _, _⟩, sp3, mx3, f3⟩ =>
      ⟨h.he.step rd3 wr3 sp3 (fun r hr _ => cs3 r hr) mx3 f3, L3, V3, W, R3, hW, h13⟩

omit hp in
theorem dw_seedArgs {Hm : Stream} (hkD : Hm.D + 1 ≤ (s.gpr .r8).toNat) {t : State}
    (h : DW Hm.D s t) : WP isa (.block seedArgs) t fun t' =>
      DWM Hm.D s t' (oEm + 1 + Hm.D) ((s.gpr .r8).toNat - (Hm.D + 1)) (oEm + 1) Hm.D := by
  obtain ⟨V, W, R, hW, h13⟩ := h.rep
  obtain ⟨-, -, -, w23, -⟩ := hW.w
  exact WP.mono (wp_good (seedArgs_good) (seedArgs_ok (H := Hm) h.L R
    (by rw [w23, BitVec.ofNat_toNat, BitVec.setWidth_eq]) h13 hkD))
    fun t1 ⟨⟨L1, k1, R1⟩, sp1, mx1, f1⟩ =>
      ⟨h.he.step k1.2.1 k1.2.2 sp1 (keep_cs3 k1 (by decide)) mx1 f1, L1, _, _, R1,
        fun k hk => (mW_other (by have := decKs_iff hk; omega_using [this])).trans (hW k hk),
        (mW_other (by omega_using [])).trans h13, mW_args _ _ _ _ _ _⟩

omit hp in
theorem dw_dbArgs {Hm : Stream} (hkD : Hm.D + 1 ≤ (s.gpr .r8).toNat) {t : State}
    (h : DW Hm.D s t) : WP isa (.block dbArgs) t fun t' =>
      DWM Hm.D s t' (oEm + 1) Hm.D (oEm + 1 + Hm.D) ((s.gpr .r8).toNat - (Hm.D + 1)) := by
  obtain ⟨V, W, R, hW, h13⟩ := h.rep
  obtain ⟨-, -, -, w23, -⟩ := hW.w
  exact WP.mono (wp_good (dbArgs_good) (dbArgs_ok (H := Hm) h.L R
    (by rw [w23, BitVec.ofNat_toNat, BitVec.setWidth_eq]) h13 hkD))
    fun t1 ⟨⟨L1, k1, R1⟩, sp1, mx1, f1⟩ =>
      ⟨h.he.step k1.2.1 k1.2.2 sp1 (keep_cs3 k1 (by decide)) mx1 f1, L1, _, _, R1,
        fun k hk => (mW_other (by have := decKs_iff hk; omega_using [this])).trans (hW k hk),
        (mW_other (by omega_using [])).trans h13, mW_args _ _ _ _ _ _⟩

omit hp in
theorem dw_mgfT {Gm : Hash} (hG : HashOK Gm) (mG : MgfLink Gm hG) {f : Impl.Mgf1.X86_64.Table.Fns}
    (hgi : Table.FnsGood f.init) (hgu : Table.FnsGood f.upd) (hgf : Table.FnsGood f.fin)
    {D src srcLen dst dstLen : Nat} (hf : MFit src srcLen dst dstLen) {t : State}
    (h : DWM D s t src srcLen dst dstLen)
    (T : Table.Tab Gm.stream f (fb s) (stackArg s 18) (frameBytes + 8 + 8 * 18) t) :
    WP isa (mgfT f 18) t (DW D s) := by
  obtain ⟨V, W, R, hW, h13, A⟩ := h.rep
  exact WP.mono (wp_good (Table.mgfT_good hgi hgu hgf _) (Table.mgfXorT_ok hG.stream hgi hgu hgf mG.hash mG.len
    (valid_of_link hG mG) T h.L R hf A))
    fun t1 ⟨⟨L1, rd1, wr1, cs1, V1, W1, R1, hW1, _⟩, sp1, mx1, f1⟩ =>
      ⟨h.he.step rd1 wr1 sp1 (fun r hr _ => cs1 r hr) mx1 f1, L1, V1, W1, R1, fun k hk => by
        have := decKs_iff hk
        rw [hW1 k (decKs_lt k hk) (by omega_using [this]) (by omega_using [this]) (by omega_using [this]) (by omega_using [this])]
        exact hW k hk,
        (hW1 13 (by decide) (by omega_using []) (by omega_using []) (by omega_using []) (by omega_using [])).trans h13⟩

/-- `lHash'`'s check, the scan, and `T` shifted into the buffer. -/
def tail1 : Prog isa := .seq (.seq (.seq (.seq accLh scan) clearBuf) copyT) shift

theorem dw_tail1 {Hm : Stream} (hD : 0 < Hm.D) (hD64 : Hm.D ≤ 64) (hkD : 2 * Hm.D + 2 ≤ (s.gpr .r8).toNat)
    {t : State} (h : DW Hm.D s t) : WP isa tail1 t (DW Hm.D s) := by
  have hk2 := hp.lv.2
  obtain ⟨V5, W5, R5, hW, h13⟩ := h.rep
  obtain ⟨-, -, -, w23, -⟩ := hW.w
  have w5k : W5 23 = BitVec.ofNat 64 (s.gpr .r8).toNat := by rw [w23, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold tail1
  refine WP.seq (WP.seq (WP.seq (WP.seq ?_)))
  refine WP.mono (wp_good (accLh_good) (accLh_ok (Hm := Hm) h.L R5 h13 hD hD64))
    fun t6 ⟨⟨L6, k6, R6⟩, sp6, mx6, f6⟩ => ?_
  have he6 : EnvD s t6 := h.he.step k6.2.1 k6.2.2 sp6 (keep_cs3 k6 (by decide)) mx6 f6
  refine WP.mono (wp_good (scan_good) (scan_ok (Hm := Hm) L6 R6
    (by simp only [upd]; rw [ifn (by decide)]; exact w5k)
    (by simp only [upd]; rw [ifn (by decide)]; exact h13) hkD hk2 hD64))
    fun t7 ⟨⟨L7, k7, R7⟩, sp7, mx7, f7⟩ => ?_
  have he7 : EnvD s t7 := he6.step k7.2.1 k7.2.2 sp7 (keep_cs3 k7 (by decide)) mx7 f7
  generalize hW7 : upd (upd (upd W5 31 (accL V5 Hm.D Hm.D)) 31 _) 32 _ = W7 at R7
  have w7 : ∀ j, j ≠ 31 → j ≠ 32 → W7 j = W5 j := fun j h1 h2 => by
    rw [← hW7]; simp only [upd, ifn h1, ifn h2]
  obtain ⟨idx, hidx, hidx'⟩ := scan_idx (tF V5 Hm.D) (upd W5 31 (accL V5 Hm.D Hm.D) 31)
    ((s.gpr .r8).toNat - (2 * Hm.D + 1))
  have h32 : W7 32 = BitVec.ofNat 64 idx := by rw [← hW7]; simp only [upd]; exact hidx
  refine WP.mono (wp_good (clearBuf_good) (clearBuf_ok (Hm := Hm) L7 R7 (k := (s.gpr .r8).toNat)
    (by rw [w7 23 (by decide) (by decide)]; exact w5k)
    (by rw [w7 13 (by decide) (by decide)]; exact h13) hkD hD64))
    fun t8 ⟨⟨L8, k8, hsi8, h108, hcx8, R8⟩, sp8, mx8, f8⟩ => ?_
  have he8 : EnvD s t8 := he7.step k8.2.1 k8.2.2 sp8 (keep_cs3 k8 (by decide)) mx8 f8
  refine WP.mono (wp_good copyT_good (copyT_ok (Hm := Hm) L8 R8 hsi8 h108 hcx8 hkD hk2 hD64))
    fun t9 ⟨⟨L9, k9, hcx9, R9⟩, sp9, mx9, f9⟩ => ?_
  have he9 : EnvD s t9 := he8.step k9.2.1 k9.2.2 sp9 (keep_cs3 k9 (by decide)) mx9 f9
  refine WP.mono (wp_good shift_good (shift_ok L9 R9 hcx9 (idx := idx) h32 (by omega_using [hk2, hidx']) (fun x h1 h2 => by
      simp only [cpV, clrV]
      rw [ifn (by omega_using [hk2, h1]), ifp (by omega_using [h2])])))
    fun t10 ⟨⟨L10, k10, V10, W10, R10, hW10, _, _⟩, sp10, mx10, f10⟩ => ?_
  refine ⟨he9.step k10.2.1 k10.2.2 sp10 (keep_cs3 k10 (by decide)) mx10 f10, L10, V10, W10, R10,
    hW.of fun j hj => ?_, by
      rw [hW10 13 (by decide) (by omega_using []) (by omega_using []) (by omega_using []), w7 13 (by omega_using []) (by omega_using [])]
      exact h13⟩
  have := decKs_iff hj
  rw [hW10 j (decKs_lt j hj) (by omega_using [this]) (by omega_using [this]) (by omega_using [this]), w7 j (by omega_using [this]) (by omega_using [this])]

/-- `ok` and the buffer to `out`. -/
theorem dw_tail2 {D : Nat} {t : State} (h : DW D s t) : WP isa (.seq (.block okMask) outLoop) t (DW D s) := by
  have hk1 := hp.lv.1; have hk2 := hp.lv.2; have hsl := hp.hsl
  obtain ⟨V, W, R, hW, h13⟩ := h.rep
  refine WP.seq (WP.mono (wp_good (block_good _ rfl) (okMask_ok h.L R))
    fun t11 ⟨⟨L11, k11, _, R11⟩, sp11, mx11, f11⟩ => ?_)
  have he11 : EnvD s t11 := h.he.step k11.2.1 k11.2.2 sp11 (keep_cs3 k11 (by decide)) mx11 f11
  have hW11 : ArgsD s (upd W 33 (okW W)) := hW.of fun j hj => by
    have := decKs_iff hj; simp only [upd]; rw [ifn (by omega_using [this])]
  obtain ⟨-, x21, -, x23, -⟩ := hW11.w
  have sS : Region.Sub ⟨stackArg s 15, oRsa⟩ (scrD s) := Region.sub_prefix (by unfold oRsa; omega_using [hsl])
  have hout : (⟨s.gpr .rdi, (s.gpr .r8).toNat⟩ : Region) = outR s := by simp [outR, hp.hsi]
  have aO : Apart (fb s) (stackArg s 15) ⟨s.gpr .rdi, (s.gpr .r8).toNat⟩ := by
    rw [hout]; exact ⟨hp.dKO.sub_left (frame_subD s), hp.dOs.symm.sub_left sS, hp.dKO.sub_left (ret_subD s)⟩
  exact WP.mono (wp_good outLoop_good (outLoop_ok L11 R11 x21
    (by rw [x23, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by omega_using [hk1]) hk2 (by rw [he11.wr, hout]; simp)
    (by have := hp.wO; rw [hp.hsi] at this; exact this) aO))
    fun t12 ⟨⟨L12, k12, R12, _, _⟩, sp12, mx12, f12⟩ =>
      ⟨he11.step k12.2.1 k12.2.2 sp12 (keep_cs3 k12 (by decide)) mx12 f12, L12, _, _, R12, hW11,
        by simp only [upd]; rw [ifn (by decide)]; exact h13⟩

end

end VG.Proof.RsaOaep.X86_64

end

end

/-!
# RSAES-OAEP decryption on x86-64: constant time

As for encryption (`EncCT.lean`), each point of the code is described, in
each run, by what correctness says of it from that run's entry state, which
has the same public data as an anchor (`DAt`). The pieces between the calls
are checked by the taint analysis from the frame's public slots
(`d_taintF`); the one branch is on `k`, which is public; MGF1 and the label's
hash are constant time for the same public data in both runs; and the call
of `vg_rsa_private_checked` is constant time for its contract, whose public
data (its registers, its stack arguments, `n` and `e`) are the same in both
runs. The private operation's result, the decoding's checks and the
message's length are secret: the code after the call computes masks from
them and never branches on them, which the taint analysis checks.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Impl.RsaOaep.X86_64
open VG.Impl.Mgf1.X86_64 (sp seqs mgfXor)
open VG.Proof.MlKem.X86_64 (Keep ifn)
open VG.Impl.Pbkdf2.Md.X86_64 (Hash Stream)
open VG.Proof.Pbkdf2.Md.X86_64 (HashOK Callees MgfLink)
open VG.Proof.RsaPkcs1Enc.X86_64 (privK privStack)
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Impl.Mgf1.X86_64.Table (Fns)
open VG.Proof.HashTable.X86_64 (tableOf tables fnsOf names Coh tabOK_of held_tableOf hashAt_tableOf fnsGood_of
  mem_names)

/-! ## The taint checks -/

/-- `decBodyP`'s head: `decBody`'s, then `pre` and `pre_len` to the frame. -/
theorem dHeadP_taint : ∃ hc, (taint.check (Taint.ofRegs [.rsp])
    (.block (decPrologue ++ privArgs ++ argSlot 19 sScr ++ argSlot 20 sSrc)) hc).isSome = true :=
  ⟨_, by taint_decide⟩

/-- After `decBodyP`'s call: `scratch` back to `sScr`, then the table slot. -/
theorem dRestore_taint : ∃ hc, (taint.check (frT [] [] 3) (.block (scrSlot ++ tabSlot 17)) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem resK_taint : ∃ hc, (taint.check (frT [] [23, 13] 3) (.block (([.mov32 .rax (.reg .rax), .store (sp sR) .rax] : List Instr) ++ chkK)) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem dSeedArgs_taint : ∃ hc, (taint.check (frT [] [] 3) (.block seedArgs) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem dDbArgs_taint : ∃ hc, (taint.check (frT [] [] 3) (.block dbArgs) hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem tail1_taint : ∃ hc, (taint.check (frT [] [14, 23, 13] 3) tail1 hc).isSome = true :=
  ⟨_, by taint_decide⟩

theorem decRet_taint : ∃ hc, (taint.check (frT [] [23, 29, 13] 3) (.block decRet) hc).isSome = true :=
  ⟨_, by taint_decide⟩

/-! ## Entry states and the anchor -/

section
variable (ts : List FnTable) (Xs : State → State → Prop)

/-- An entry state with the public data of the anchor `a`, and what `Xs`
says of the two. -/
def DSib (a s : State) : Prop := (DPreT ts s ∧ Xs a s) ∧ (decK ts).pub a s

/-- What `J` says of a run from an entry state with the anchor's public data. -/
def DAt (J : State → State → Prop) (a t : State) : Prop := ∃ s, DSib ts Xs a s ∧ J s t

theorem decPub_refl (s : State) : (decK ts).pub s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end

/-- MGF1's table `T` at the entry state's stack argument 18, and the entry
state's addresses of statics. -/
def HS (T : FnTable) (s t : State) : Prop :=
  Abi.tableHeld 64 s.mem (stackArg s 18) (FnTable.words isa s T) ∧ t.syms = s.syms

/-- The table `T` of the label's hash function at the entry state's stack
argument 17. -/
def HL (T : FnTable) (s : State) : Prop := Abi.tableHeld 64 s.mem (stackArg s 17) (FnTable.words isa s T)

variable {ts : List FnTable} {Xs : State → State → Prop}

theorem DSib.gpr {a s : State} (h : DSib ts Xs a s) {r : Reg}
    (hr : r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp]) : s.gpr r = a.gpr r := (h.2.1 r hr).symm

theorem DSib.arg {a s : State} (h : DSib ts Xs a s) {i : Nat} (hi : i < 19) : stackArg s i = stackArg a i :=
  ((List.map_inj_left.mp h.2.2.1) i (List.mem_range.mpr hi)).symm

theorem DSib.syms {a s : State} (h : DSib ts Xs a s) {n : String} (hn : n ∈ tabFns ts) : s.syms n = a.syms n :=
  (h.2.2.2.2.2.1 n hn).symm

theorem DSib.fb {a s : State} (h : DSib ts Xs a s) : fb s = fb a := by
  show s.gpr .rsp - _ = a.gpr .rsp - _; rw [h.gpr (r := .rsp) (by decide)]

theorem DSib.out_eq {a s : State} (h : DSib ts Xs a s) : outR s = outR a := by
  unfold outR; rw [h.gpr (r := .rdi) (by decide), h.gpr (r := .rsi) (by decide)]

theorem DSib.ml_eq {a s : State} (h : DSib ts Xs a s) : mlR s = mlR a := by
  unfold mlR; rw [h.gpr (r := .rdx) (by decide)]

theorem DSib.scr_eq {a s : State} (h : DSib ts Xs a s) : scrD s = scrD a := by
  unfold scrD; rw [h.arg (i := 15) (by decide), h.arg (i := 16) (by decide)]

theorem DSib.k {a s : State} (h : DSib ts Xs a s) : (s.gpr .r8).toNat = (a.gpr .r8).toNat := by
  rw [h.gpr (r := .r8) (by decide)]

theorem DSib.w_eq {a s : State} (h : DSib ts Xs a s) {k : Nat} (hk : k ∈ decKs) : decW s k = decW a k := by
  simp only [decKs, List.mem_cons, List.not_mem_nil, or_false] at hk
  have hW : ∀ x : State, ArgsD x (decW x) := fun _ _ _ => rfl
  obtain ⟨a14, a21, a22, a23, a24, a25, a26, a27, a28, a29⟩ := (hW a).w
  obtain ⟨s14, s21, s22, s23, s24, s25, s26, s27, s28, s29⟩ := (hW s).w
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [s14, a14, h.arg (by decide)]
  · rw [s21, a21, h.gpr (by decide)]
  · rw [s22, a22, h.gpr (by decide)]
  · rw [s23, a23, h.gpr (by decide)]
  · rw [s24, a24, h.gpr (by decide)]
  · rw [s25, a25, h.arg (by decide)]
  · rw [s26, a26, h.arg (by decide)]
  · rw [s27, a27, h.arg (by decide)]
  · rw [s28, a28, h.arg (by decide)]
  · rw [s29, a29, h.gpr (by decide)]

/-! ## The pieces -/

/-- Code the taint analysis checks from the slots `ks` of the frame, the
arguments' and the digest length's. -/
theorem d_taintF {D : Nat} {J : State → State → Prop} (hJ : ∀ s t, DPreT ts s → J s t → DW D s t)
    (rs : List Reg) (ks : List Nat) (hks : ∀ k ∈ ks, k ∈ decKs ∨ k = 13) (hpin : Pins (DAt ts Xs J) rs) {c : Prog isa}
    (h : ∃ hc, (taint.check (frT rs ks 3) c hc).isSome = true) :
    RelCT isa (Two (DAt ts Xs J)) c fun _ _ => True :=
  two_taintF rs ks fb (fun a => [outR a, mlR a, scrD a]) (fun a => upd (decW a) 13 (BitVec.ofNat 64 D))
    (fun a t ⟨s, S, j⟩ => by
      have e := hJ s t S.1.1 j
      rw [← S.fb, ← S.out_eq, ← S.ml_eq, ← S.scr_eq]
      refine ⟨e.he.frv (S.1.1.1), fun k hk => ?_⟩
      rcases hks k hk with h | rfl
      · have := decKs_iff h
        simp only [upd]; rw [ifn (by omega_using [this])]
        exact (e.words k h).trans (S.w_eq h)
      · simp only [upd, ite_true]; exact e.len)
    hpin (fun k hk => by rcases hks k hk with h | rfl <;> [exact decKs_lt k h; decide]) h

/-- What correctness says after a piece. -/
theorem d_post {J J' : State → State → Prop} {c : Prog isa} (hct : RelCT isa (Two (DAt ts Xs J)) c fun _ _ => True)
    (hw : ∀ s t, DPreT ts s → J s t → WP isa c t (J' s)) :
    RelCT isa (Two (DAt ts Xs J)) c (Two (DAt ts Xs J')) :=
  two_post hct fun _ t ⟨s, S, j⟩ => WP.mono (hw s t S.1.1 j) fun _ j' => ⟨s, S, j'⟩

theorem d_pins_rsp {J : State → State → Prop} (hJ : ∀ s t, DPreT ts s → J s t → t.gpr .rsp = fb s) :
    Pins (DAt ts Xs J) [.rsp] :=
  fun _ _ _ ⟨_, S₁, j₁⟩ ⟨_, S₂, j₂⟩ r hr => by
    rw [List.mem_singleton.mp hr, hJ _ _ S₁.1.1 j₁, hJ _ _ S₂.1.1 j₂, S₁.fb, S₂.fb]

/-- A branch on a condition that the entry state's public data fixes. -/
theorem d_ite {J : State → State → Prop} {cond : isa.Cond} {th el : Prog isa} {Q : State → State → Prop}
    (f : State → Option Bool) (hf : ∀ s t, J s t → isa.eval cond t = f s) (hs : ∀ a s, DSib ts Xs a s → f s = f a)
    (ht : RelCT isa (Two fun a t => DAt ts Xs J a t ∧ isa.eval cond t = some true) th Q)
    (he : RelCT isa (Two fun a t => DAt ts Xs J a t ∧ isa.eval cond t = some false) el Q) :
    RelCT isa (Two (DAt ts Xs J)) (.ite cond th el) Q :=
  two_ite (fun _ _ _ ⟨_, S₁, j₁⟩ ⟨_, S₂, j₂⟩ => by rw [hf _ _ j₁, hf _ _ j₂, hs _ _ S₁, hs _ _ S₂]) ht he

/-- In a branch, what its condition says of the entry state. -/
theorem d_branch {J J' : State → State → Prop} {cond : isa.Cond} {b : Bool} {c : Prog isa}
    {Q : State → State → Prop} (h : ∀ s t, DPreT ts s → J s t → isa.eval cond t = some b → J' s t)
    (hct : RelCT isa (Two (DAt ts Xs J')) c Q) :
    RelCT isa (Two fun a t => DAt ts Xs J a t ∧ isa.eval cond t = some b) c Q :=
  hct.mono (fun _ _ ⟨a, ⟨⟨s₁, S₁, j₁⟩, e₁⟩, ⟨⟨s₂, S₂, j₂⟩, e₂⟩⟩ =>
    ⟨a, ⟨s₁, S₁, h _ _ S₁.1.1 j₁ e₁⟩, ⟨s₂, S₂, h _ _ S₂.1.1 j₂ e₂⟩⟩) fun _ _ h => h

/-! ## The call -/

/-- The private operation's stack arguments, by entry state. -/
theorem privW_eq (x : State) {i : Nat} (hi : i < 14) :
    privW x i = [stackArg x 13, x.gpr .r8, stackArg x 1, stackArg x 2, stackArg x 3, stackArg x 4,
      stackArg x 5, stackArg x 6, stackArg x 7, stackArg x 8, stackArg x 9, stackArg x 10,
      off (stackArg x 15) oRsa, stackArg x 16 - 1024].getD i 0 := by
  match i, hi with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl
  | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl

theorem privW_sib {a s : State} (S : DSib ts Xs a s) {i : Nat} (hi : i < 14) : privW s i = privW a i := by
  rw [privW_eq s hi, privW_eq a hi, S.gpr (r := .r8) (by decide), S.arg (i := 1) (by decide),
    S.arg (i := 2) (by decide), S.arg (i := 3) (by decide), S.arg (i := 4) (by decide),
    S.arg (i := 5) (by decide), S.arg (i := 6) (by decide), S.arg (i := 7) (by decide),
    S.arg (i := 8) (by decide), S.arg (i := 9) (by decide), S.arg (i := 10) (by decide),
    S.arg (i := 13) (by decide), S.arg (i := 15) (by decide), S.arg (i := 16) (by decide)]

/-- What `vg_rsa_private_checked`'s contract makes public, from the anchor. -/
theorem privD_view {a s t : State} {W : Nat → BitVec 64} (S : DSib ts Xs a s) (h : DCall s W t) :
    [Reg.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp].map (t.callEntry.withRegions (privRdD s) (privWrD s)).gpr =
      [off (stackArg a 15) oEm, a.gpr .r8, a.gpr .rcx, a.gpr .r8, a.gpr .r9, stackArg a 0, fb a - 8] ∧
    (List.range 14).map (stackArg (t.callEntry.withRegions (privRdD s) (privWrD s))) =
      (List.range 14).map (privW a) ∧
    Spec.Rsa.bytesAt (t.callEntry.withRegions (privRdD s) (privWrD s)).mem
      ((t.callEntry.withRegions (privRdD s) (privWrD s)).gpr .rdx)
      ((t.callEntry.withRegions (privRdD s) (privWrD s)).gpr .rcx).toNat =
      Spec.Rsa.bytesAt a.mem (a.gpr .rcx) (a.gpr .r8).toNat ∧
    Spec.Rsa.bytesAt (t.callEntry.withRegions (privRdD s) (privWrD s)).mem
      ((t.callEntry.withRegions (privRdD s) (privWrD s)).gpr .r8)
      ((t.callEntry.withRegions (privRdD s) (privWrD s)).gpr .r9).toNat =
      Spec.Rsa.bytesAt a.mem (a.gpr .r9) (stackArg a 0).toNat := by
  have hp := S.1.1.1
  have hfe : Frame [below (fb s) 16] t.mem t.callEntry.mem := by
    rw [State.callEntry_mem, h.he.rsp]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (below_call _ (by decide) (by decide))
  have hfE : FrD s t.callEntry.mem :=
    h.he.fr.trans (hfe.sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_self .., below_subD s (by decide)⟩)
  have g : ∀ {r : Reg}, r ≠ .rsp → (t.callEntry.withRegions (privRdD s) (privWrD s)).gpr r = t.gpr r :=
    fun hr => by rw [State.withRegions_gpr, State.callEntry_gpr _ hr]
  refine ⟨?_, List.map_congr_left fun i hi => ?_, ?_, ?_⟩
  · rw [e_entry_regs, h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r9, h.he.rsp, S.fb, S.arg (i := 15) (by decide),
      S.arg (i := 0) (by decide), S.gpr (r := .rcx) (by decide), S.gpr (r := .r8) (by decide),
      S.gpr (r := .r9) (by decide)]
  · have hi' := List.mem_range.mp hi
    rw [privD_args hp h _ _ hi', privW_sib S hi']
  · rw [g (by decide), g (by decide), h.rdx, h.rcx, State.withRegions_mem,
      FrD.bytes hfE hp.dKn hp.dOn hp.dMn hp.dns.symm (by have := hp.wN; omega_using [])]
    exact S.2.2.2.1.symm
  · rw [g (by decide), g (by decide), h.r8, h.r9, State.withRegions_mem,
      FrD.bytes hfE hp.dKe hp.dOe hp.dMe hp.des.symm (by have := hp.wE; omega_using [])]
    exact S.2.2.2.2.1.symm

/-! ## `decMain` -/

section
variable {vs : List MdHash} (hc : Coh vs)

/-- In the frame, after the check of `k`. -/
def DK (D : Nat) (s t : State) : Prop := DW D s t ∧ 2 * D + 2 ≤ (s.gpr .r8).toNat

/-- The label's hash's public data. -/
def lqD (a : State) : LQ :=
  ⟨fb a, stackArg a 15, [outR a, mlR a, scrD a], stackArg a 11, (stackArg a 12).toNat⟩

/-- The label's hash's public data with its table, that of `w₁`. -/
def lqtD (w₁ : MdHash) (a : State) : LQT :=
  ⟨lqD a, stackArg a 17, a.syms w₁.H.initN, a.syms w₁.H.updN, a.syms w₁.H.finN⟩

theorem lqtD_sib {w₁ : MdHash} (hw₁ : w₁ ∈ vs) {a s : State} (S : DSib (tables vs) Xs a s) :
    lqtD w₁ s = lqtD w₁ a := by
  have hn := mem_names hw₁
  simp only [lqtD, lqD]
  rw [S.fb, S.out_eq, S.ml_eq, S.scr_eq, S.arg (i := 15) (by decide), S.arg (i := 11) (by decide),
    S.arg (i := 12) (by decide), S.arg (i := 17) (by decide), S.syms hn.1, S.syms hn.2.1, S.syms hn.2.2]

/-- Where MGF1 starts, for the anchor's public data. -/
theorem dme_of {D : Nat} {src srcLen dst dstLen : Nat → Nat} {a s t : State} (S : DSib ts Xs a s)
    (h : DWM D s t (src (s.gpr .r8).toNat) (srcLen (s.gpr .r8).toNat) (dst (s.gpr .r8).toNat)
      (dstLen (s.gpr .r8).toNat))
    (hf : MFit (src (s.gpr .r8).toNat) (srcLen (s.gpr .r8).toNat) (dst (s.gpr .r8).toNat)
      (dstLen (s.gpr .r8).toNat)) :
    ME 3 ⟨fb a, stackArg a 15, [outR a, mlR a, scrD a], src (a.gpr .r8).toNat, srcLen (a.gpr .r8).toNat,
      dst (a.gpr .r8).toNat, dstLen (a.gpr .r8).toNat⟩ t := by
  have hp := S.1.1.1
  obtain ⟨V, W, R, _, _, A⟩ := h.rep
  have := (⟨h.he.frv hp, h.L, hf, V, W, R, A⟩ : ME 3 ⟨fb s, stackArg s 15, [outR s, mlR s, scrD s],
    src (s.gpr .r8).toNat, srcLen (s.gpr .r8).toNat, dst (s.gpr .r8).toNat, dstLen (s.gpr .r8).toNat⟩ t)
  rwa [S.fb, S.out_eq, S.ml_eq, S.scr_eq, S.arg (i := 15) (by decide), S.k] at this

theorem dfit_seed {D k : Nat} (hk : 2 * D + 2 ≤ k) (hk1 : k ≤ 1024) (hD : 0 < D) :
    MFit (oEm + 1 + D) (k - (D + 1)) (oEm + 1) D :=
  ⟨by unfold oEm oSt; omega_using [hk, hk1], by unfold oEm oSt; omega_using [hk, hk1], by omega_using [], by omega_using [hD], by omega_using [hk, hk1]⟩

theorem dfit_db {D k : Nat} (hk : 2 * D + 2 ≤ k) (hk1 : k ≤ 1024) :
    MFit (oEm + 1) D (oEm + 1 + D) (k - (D + 1)) :=
  ⟨by unfold oEm oSt; omega_using [hk, hk1], by unfold oEm oSt; omega_using [hk, hk1], by omega_using [], by omega_using [hk], by omega_using [hk1]⟩

/-- MGF1's public data from the anchor's: its `MQ`, the table, and the
addresses of `w`'s functions. -/
def mqtD (w : MdHash) (q : MQ) (a : State) : Table.MQT :=
  ⟨q, stackArg a 18, a.syms w.H.initN, a.syms w.H.updN, a.syms w.H.finN⟩

include hc in
/-- Where MGF1 starts, with its table, for the anchor's public data. -/
theorem dmet_of {w : MdHash} (hw : w ∈ vs) {D : Nat} {src srcLen dst dstLen : Nat → Nat} {a s t : State}
    (S : DSib (tables vs) Xs a s) (hs : HS (tableOf w) s t)
    (h : DWM D s t (src (s.gpr .r8).toNat) (srcLen (s.gpr .r8).toNat) (dst (s.gpr .r8).toNat)
      (dstLen (s.gpr .r8).toNat))
    (hf : MFit (src (s.gpr .r8).toNat) (srcLen (s.gpr .r8).toNat) (dst (s.gpr .r8).toNat)
      (dstLen (s.gpr .r8).toNat)) :
    Table.MET w.H.stream (fnsOf vs) 3 (frameBytes + 8 + 8 * 18)
      (mqtD w ⟨fb a, stackArg a 15, [outR a, mlR a, scrD a], src (a.gpr .r8).toNat, srcLen (a.gpr .r8).toNat,
        dst (a.gpr .r8).toNat, dstLen (a.gpr .r8).toNat⟩ a) t := by
  have hp := S.1.1.1
  obtain ⟨-, -, hd⟩ := S.1.1.2
  obtain ⟨hm, -, hDm⟩ := held_tableOf hs.1
  have T := dtab hp h.he hs.2 (tabOK_of hc hd hw) hm hDm
  have hn := mem_names hw
  refine ⟨dme_of S h hf, ?_, ?_, ?_, ?_⟩
  · simp only [mqtD]; rw [← S.fb, ← S.arg (i := 18) (by decide)]; exact T
  · simp only [mqtD]; rw [hs.2]; exact S.syms hn.1
  · simp only [mqtD]; rw [hs.2]; exact S.syms hn.2.1
  · simp only [mqtD]; rw [hs.2]; exact S.syms hn.2.2

theorem dtabArg_taint : ∃ hc, (taint.check (frT [] [] 3)
    (.block (Impl.Mgf1.X86_64.Table.tabArg (frameBytes + 8 + 8 * 18) sTab)) hc).isSome = true :=
  ⟨_, by taint_decide⟩

include hc in
theorem decMain_ct {w₁ w : MdHash} (hw₁ : w₁ ∈ vs) (hw : w ∈ vs) :
    RelCT isa (Two (DAt (tables vs) Xs fun s t => (DK w₁.H.D s t ∧ HS (tableOf w) s t) ∧ HL (tableOf w₁) s ∧
        word t.mem (fb s) (8 * 35) = stackArg s 17))
      (decMain (fnsOf vs)) fun _ _ => True := by
  have hz := sizes w₁.ok.stream
  have hsD : w₁.H.stream.D = w₁.H.D := rfl
  have hD0 := w₁.ok.hD0
  obtain ⟨hgi, hgu, hgf⟩ := fnsGood_of vs
  have hk2 : ∀ {s : State}, DPreT (tables vs) s → (s.gpr .r8).toNat ≤ 1024 := fun hs =>
    hs.1.lv.2
  unfold decMain seqs seqs seqs seqs seqs seqs seqs seqs seqs seqs seqs seqs
  -- `lHash`.
  refine RelCT.seq (d_post (J' := fun s t => DK w₁.H.D s t ∧ HS (tableOf w) s t) (two_map (lqtD w₁)
      (fun a t ⟨s, S, ⟨⟨e, _⟩, hs⟩, hl, h35⟩ => by
        have hp := S.1.1.1
        obtain ⟨V, W, R, hW, -⟩ := e.rep
        obtain ⟨-, -, hd⟩ := S.1.1.2
        obtain ⟨hmL, -, hDmL⟩ := held_tableOf hl
        have T := dtabL hp e.he hs.2 (tabOK_of hc hd hw₁) hmL hDmL
        have := (⟨⟨e.he.frv hp, e.L, V, W, R, e.lab hp hW⟩, h35, ⟨t, _, T, Table.TJ.refl t _, rfl, rfl⟩,
          by rw [hs.2]; rfl, by rw [hs.2]; rfl, by rw [hs.2]; rfl⟩ : LWT w₁.H.stream (fnsOf vs) 3 (lqtD w₁ s) t)
        rwa [lqtD_sib hw₁ S] at this)
      (hashLabelT_ct w₁.ok.stream hgi hgu (.inr rfl) (Or.inr rfl)))
    fun s t hs h => by
      have hp := hs.1
      obtain ⟨-, -, hd⟩ := hs.2
      obtain ⟨hmL, -, hDmL⟩ := held_tableOf h.2.1
      exact WP.mono_syms (dw_hashLabelT hp w₁.ok w₁.mgf hgi hgu hgf h.1.1.1 h.2.2
        (dtabL hp h.1.1.1.he h.1.2.2 (tabOK_of hc hd hw₁) hmL hDmL))
        fun _ e sy => ⟨⟨e, h.1.1.2⟩, h.1.2.1, sy.trans h.1.2.2⟩) ?_
  -- The seed unmasked.
  refine RelCT.seq (d_post (J' := fun s t => (DWM w₁.H.D s t (oEm + 1 + w₁.H.D) ((s.gpr .r8).toNat - (w₁.H.D + 1)) (oEm + 1)
      w₁.H.D ∧ 2 * w₁.H.D + 2 ≤ (s.gpr .r8).toNat) ∧ HS (tableOf w) s t)
    (d_taintF (fun _ _ _ h => h.1.1) [] [] (by decide) nopin dSeedArgs_taint)
    fun s t hs h => WP.mono_syms (dw_seedArgs (Hm := w₁.H.stream) (by have := h.1.2; omega_using [hsD, this]) h.1.1)
      fun _ e sy => ⟨⟨e, h.1.2⟩, h.2.1, sy.trans h.2.2⟩) ?_
  refine RelCT.seq (d_post (J' := fun s t => DK w₁.H.D s t ∧ HS (tableOf w) s t)
      (two_map (fun a => mqtD w ⟨fb a, stackArg a 15, [outR a, mlR a, scrD a],
      oEm + 1 + w₁.H.D, (a.gpr .r8).toNat - (w₁.H.D + 1), oEm + 1, w₁.H.D⟩ a)
      (fun a t ⟨s, S, ⟨e, hk⟩, hs⟩ => dmet_of hc hw (src := fun _ => oEm + 1 + w₁.H.D)
        (srcLen := fun k => k - (w₁.H.D + 1)) (dst := fun _ => oEm + 1) (dstLen := fun _ => w₁.H.D) S hs e
        (dfit_seed hk (hk2 S.1.1) hD0))
      (Table.mgfT_ct w.ok.stream hgi hgu hgf w.mgf.hash w.mgf.len (valid_of_link w.ok w.mgf) (.inr rfl)
        dtabArg_taint))
    fun s t hs h => by
      have hp := hs.1
      obtain ⟨-, -, hd⟩ := hs.2
      obtain ⟨hm, -, hDm⟩ := held_tableOf h.2.1
      exact WP.mono_syms (dw_mgfT w.ok w.mgf hgi hgu hgf (dfit_seed h.1.2 (hk2 hs) hD0) h.1.1
        (dtab hp h.1.1.he h.2.2 (tabOK_of hc hd hw) hm hDm)) fun _ e sy => ⟨⟨e, h.1.2⟩, h.2.1, sy.trans h.2.2⟩) ?_
  -- `DB` unmasked.
  refine RelCT.seq (d_post (J' := fun s t => (DWM w₁.H.D s t (oEm + 1) w₁.H.D (oEm + 1 + w₁.H.D)
      ((s.gpr .r8).toNat - (w₁.H.D + 1)) ∧ 2 * w₁.H.D + 2 ≤ (s.gpr .r8).toNat) ∧ HS (tableOf w) s t)
    (d_taintF (fun _ _ _ h => h.1.1) [] [] (by decide) nopin dDbArgs_taint)
    fun s t hs h => WP.mono_syms (dw_dbArgs (Hm := w₁.H.stream) (by have := h.1.2; omega_using [hsD, this]) h.1.1)
      fun _ e sy => ⟨⟨e, h.1.2⟩, h.2.1, sy.trans h.2.2⟩) ?_
  refine RelCT.seq (d_post (J' := DK w₁.H.D) (two_map (fun a => mqtD w ⟨fb a, stackArg a 15,
      [outR a, mlR a, scrD a], oEm + 1, w₁.H.D, oEm + 1 + w₁.H.D, (a.gpr .r8).toNat - (w₁.H.D + 1)⟩ a)
      (fun a t ⟨s, S, ⟨e, hk⟩, hs⟩ => dmet_of hc hw (src := fun _ => oEm + 1) (srcLen := fun _ => w₁.H.D)
        (dst := fun _ => oEm + 1 + w₁.H.D) (dstLen := fun k => k - (w₁.H.D + 1)) S hs e (dfit_db hk (hk2 S.1.1)))
      (Table.mgfT_ct w.ok.stream hgi hgu hgf w.mgf.hash w.mgf.len (valid_of_link w.ok w.mgf) (.inr rfl)
        dtabArg_taint))
    fun s t hs h => by
      have hp := hs.1
      obtain ⟨-, -, hd⟩ := hs.2
      obtain ⟨hm, -, hDm⟩ := held_tableOf h.2.1
      exact WP.mono (dw_mgfT w.ok w.mgf hgi hgu hgf (dfit_db h.1.2 (hk2 hs)) h.1.1
        (dtab hp h.1.1.he h.2.2 (tabOK_of hc hd hw) hm hDm)) fun _ e => ⟨e, h.1.2⟩) ?_
  -- The checks, and `T` shifted into the buffer.
  refine RelCT.assoc ?_
  refine RelCT.assoc ?_
  refine RelCT.assoc ?_
  refine RelCT.assoc ?_
  refine RelCT.seq (d_post (J' := DW w₁.H.D) (c := tail1)
    (d_taintF (fun _ _ _ h => h.1) [] [14, 23, 13] (by decide) nopin tail1_taint)
    fun s t hs h => dw_tail1 (hs.1) (Hm := w₁.H.stream) hD0 (by omega_using [hz]) h.2 h.1) ?_
  -- `ok`, `out` and `*msg_len`.
  refine RelCT.assoc ?_
  refine RelCT.seq (d_post (J' := DW w₁.H.D)
    (d_taintF (fun _ _ _ h => h) [] [14, 21, 23] (by decide) nopin ⟨_, by taint_decide⟩)
    fun s t hs h => dw_tail2 (hs.1) h) ?_
  exact d_taintF (fun _ _ _ h => h) [] [23, 29, 13] (by decide) nopin decRet_taint

omit hc in
theorem decFail_ct {D : Nat} : RelCT isa (Two (DAt ts Xs (DW D))) decFail fun _ _ => True :=
  d_taintF (fun _ _ _ h => h) [] [21, 23, 29] (by decide) nopin ⟨_, by taint_decide⟩

/-- After the address of the table of the label's hash function to its slot,
with frame words `W` that hold the arguments. -/
def JS (s t : State) : Prop :=
  EnvD s t ∧ Lay t (fb s) (stackArg s 15) ∧
    ∃ V W, ArgsD s W ∧ Rep t.mem (fb s) (stackArg s 15) V (upd W 35 (stackArg s 17))

/-- After the check of `k`. -/
def JK (D : Nat) (s t : State) : Prop := DW D s t ∧ t.cf = some (decide ((s.gpr .r8).toNat < 2 * D + 2))

/-- After its digest length to its slot too. -/
def JH (D : Nat) (s t : State) : Prop := DW D s t ∧ word t.mem (fb s) (8 * 35) = stackArg s 17

theorem dlenSlot_taint : ∃ hc, (taint.check (frT [] [35] 3) (.block lenSlot) hc).isSome = true :=
  ⟨_, by taint_decide⟩

include hc in
/-- After the table of the label's hash function to its slot: the rest of
`decBody`. -/
theorem decAfterTab_ct {w₁ w : MdHash} (hw₁ : w₁ ∈ vs) (hw : w ∈ vs) :
    RelCT isa (Two (DAt (tables vs) Xs fun s t => (JS s t ∧ HS (tableOf w) s t) ∧ HL (tableOf w₁) s))
      (seqs [.block lenSlot, decTail (fnsOf vs)]) fun _ _ => True := by
  have hz := sizes w₁.ok.stream
  have hsD : w₁.H.stream.D = w₁.H.D := rfl
  unfold seqs
  -- Its digest length to its slot.
  refine RelCT.seq (d_post (J' := fun s t => (JH w₁.H.D s t ∧ HS (tableOf w) s t) ∧ HL (tableOf w₁) s)
    (two_taintF [] [35] fb (fun a => [outR a, mlR a, scrD a]) (fun a _ => stackArg a 17)
      (fun a t ⟨s, S, ⟨⟨⟨he, L, V, W, hA, R⟩, _⟩, _⟩⟩ => by
        rw [← S.fb, ← S.out_eq, ← S.ml_eq, ← S.scr_eq, ← S.arg (i := 17) (by decide)]
        refine ⟨he.frv (S.1.1.1), fun k hk => ?_⟩
        simp only [List.mem_singleton] at hk; subst hk
        rw [R.fr 35 (by decide)]; simp [upd])
      nopin (by decide) dlenSlot_taint)
    fun s t hs h => ?_) ?_
  · obtain ⟨⟨⟨he, L, V, W, hA, R⟩, hs'⟩, hl⟩ := h
    have hp := hs.1
    obtain ⟨-, -, hd⟩ := hs.2
    obtain ⟨hmL, -, hDmL⟩ := held_tableOf hl
    have T := dtabL hp he hs'.2 (tabOK_of hc hd hw₁) hmL hDmL
    exact WP.mono_syms (wp_good (block_good _ rfl) (lenSlot_ok L R (by simp [upd]) T.rdD
        (T.mem _ (Frame.refl _ _)).2.1))
      fun t' ⟨⟨k, L', R', _⟩, sp, mx, f⟩ sy => ⟨⟨⟨⟨he.step k.2.1 k.2.2 sp (keep_cs3 k (by decide)) mx f, L', V, _, R',
        hA.of fun j hj => by
          have := decKs_iff hj; simp only [upd]; rw [ifn (by omega_using [this]), ifn (by omega_using [this])],
        by simp only [upd, ite_true]; rfl⟩, by rw [R'.fr 35 (by decide)]; simp [upd]⟩, hs'.1, sy.trans hs'.2⟩, hl⟩
  unfold decTail seqs
  refine RelCT.seq (d_post (J' := fun s t => ((JK w₁.H.D s t ∧ word t.mem (fb s) (8 * 35) = stackArg s 17) ∧
      HS (tableOf w) s t) ∧ HL (tableOf w₁) s)
    (d_taintF (fun _ _ _ h => h.1.1.1) [] [23, 13] (by decide) nopin resK_taint)
    fun s t hs h => ?_) ?_
  · obtain ⟨⟨⟨e, h35⟩, hs'⟩, hl⟩ := h
    obtain ⟨V, W, R, hA, h13⟩ := e.rep
    have hp := hs.1
    have hk1 := hp.lv.1; have hk2 := hp.lv.2
    obtain ⟨-, -, -, w23, -⟩ := hA.w
    have e35 : W 35 = stackArg s 17 := (R.fr 35 (by decide)).symm.trans h35
    exact WP.mono_syms (wp_good (block_good _ rfl) (resK_ok (Hm := w₁.H.stream) e.L R (k := (s.gpr .r8).toNat)
      (by rw [w23, BitVec.ofNat_toNat, BitVec.setWidth_eq]) h13 (by omega_using [hk2]) (by omega_using [hz])))
      fun t2 ⟨⟨k2, L2, R2, hcf2⟩, sp2, mx2, f2⟩ sy => ⟨⟨⟨⟨⟨e.he.step k2.2.1 k2.2.2 sp2 (keep_cs3 k2 (by decide)) mx2 f2,
        L2, _, _, R2, hA.of fun j hj => by
          simp only [upd]; rw [ifn (by have := decKs_iff hj; omega_using [this])],
        by simp only [upd]; exact h13⟩, by rw [hcf2, hsD]⟩,
        by rw [R2.fr 35 (by decide)]; simp only [upd]; exact e35⟩, hs'.1, sy.trans hs'.2⟩, hl⟩
  refine d_ite (fun s => some (decide ((s.gpr .r8).toNat < 2 * w₁.H.D + 2))) (fun s t h => h.1.1.1.2)
    (fun a s S => by rw [S.k]) (d_branch (J' := DW w₁.H.D) (fun _ _ _ h _ => h.1.1.1.1) decFail_ct)
    (d_branch (J' := fun s t => (DK w₁.H.D s t ∧ HS (tableOf w) s t) ∧ HL (tableOf w₁) s ∧
        word t.mem (fb s) (8 * 35) = stackArg s 17)
      (fun s t _ h e => ⟨⟨⟨h.1.1.1.1, by have := cf_false h.1.1.1.2 e; omega_using [this]⟩, h.1.2⟩, h.2, h.1.1.2⟩)
      (decMain_ct hc hw₁ hw))

end

end VG.Proof.RsaOaep.X86_64

end

/-!
# RSAES-OAEP on x86-64: `rsp` written only by the frames

`Artifact.spSafe` of both functions: every piece but the RSA operation's
call is `Good`, which never writes `rsp`; the RSA operation's
implementation writes it only in its frames; and so do the frames.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86_64

open VG VG.X86_64 VG.Impl.RsaOaep.X86_64
open VG.Impl.Mgf1.X86_64 (seqs)
open VG.Impl.Pbkdf2.Md.X86_64 (Hash)
open VG.Proof.Pbkdf2.Md.X86_64 (HashOK Callees)
open VG.Proof.RsaPkcs1Sig.X86_64 (pubChecked)

theorem Good.all {c : Prog isa} (h : Good c) : c.all (fun i => !isa.writesSp i) = true :=
  Code.all_of_allInstrs (by
    rw [Code.allInstrs_eq]
    exact List.all_eq_true.mpr fun i hi => by rw [SpSafe.of_noSp h.noSp i hi]; rfl)

end VG.Proof.RsaOaep.X86_64

end

/-!
# RSAES-OAEP on x86-64 with both hash functions as tables: the instances

The contracts with tables are satisfiable (`dec_sat`, `enc_sat`): by a
state with the table of a variant `w` of `vs` at `0x300000`, the value of
both table arguments, and its functions at distinct addresses (`symsOf`).
So for the variants `vs` of `MdHash` that pass the checks the registrations
make (`OK`: their functions of the same name have the same code, there are
some, and not too many names), decryption and encryption with a
precomputed key, taking the tables of `vs` for both hash functions, meet
their contracts (`dec_ok`, `enc_ok`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86_64

open VG VG.X86_64
open VG.Impl.Pbkdf2.Md.X86_64 (Hash)
open VG.Proof.Pbkdf2.Md.X86_64 (HashOK Callees MgfLink MdHash)
open VG.Proof.Rsa.X86_64 (PublicImpl)
open VG.Proof.HashTable.X86_64 (tables fnsOf names Coh tableOf held_tableOf hashAt_tableOf)
open VG.Proof.HashTable (symsOf symsOf_distinct symsOf_distinct2 putWs putWs_out putWs_held)
open VG.Proof.Bignum VG.Proof.Bignum.X86_64
open VG.Proof.RsaPkcs1Enc.X86_64 (privStack)

/-- The words of `w`'s table, its functions at the addresses `symsOf` gives
`vs`' functions. -/
def tw (vs : List MdHash) (w : MdHash) : List (BitVec 64) :=
  (tableOf w).fns.map (symsOf (names vs)) ++ (tableOf w).data

/-- The words of `w`'s table, one by one: a list whose cells unfold without
evaluating the words (`tw_eq`). -/
def twL (vs : List MdHash) (w : MdHash) : List (BitVec 64) :=
  [(tw vs w).getD 0 0, (tw vs w).getD 1 0, (tw vs w).getD 2 0, (tw vs w).getD 3 0, (tw vs w).getD 4 0,
    (tw vs w).getD 5 0, (tw vs w).getD 6 0, (tw vs w).getD 7 0, (tw vs w).getD 8 0, (tw vs w).getD 9 0,
    (tw vs w).getD 10 0]

theorem tw_eq (vs : List MdHash) (w : MdHash) : twL vs w = tw vs w := rfl

theorem twL_room (vs : List MdHash) (w : MdHash) :
    (0x300000 : Addr).toNat + 8 * (twL vs w).length < 2 ^ 64 := by
  simp only [twL, List.length_cons, List.length_nil]; decide

/-- A state with `s`'s registers and regions, `w`'s table at `0x300000`,
and `vs`' functions at distinct addresses. -/
def withTable (s : State) (vs : List MdHash) (w : MdHash) : State :=
  { s with mem := putWs s.mem 0x300000 (twL vs w), syms := symsOf (names vs) }

theorem withTable_addr (s : State) (vs : List MdHash) (w : MdHash) (j : Nat) :
    stackArgAddr (withTable s vs w) j = stackArgAddr s j := rfl

theorem withTable_arg (s : State) (vs : List MdHash) (w : MdHash) {j : Nat}
    (hj : (stackArgAddr s j).toNat + 8 ≤ 0x300000) : stackArg (withTable s vs w) j = stackArg s j :=
  putWs_out (m := s.mem) (a := stackArgAddr s j) (ws := twL vs w) (.inl (by simpa using hj)) (twL_room vs w)
    (by omega_using [hj])

/-- `w`'s table at `0x300000`, in any memory `putWs` writes it to, with
`vs`' functions at the addresses `symsOf` gives them: a statement about the
memory as the contracts unfold it, which `exact` matches without unfolding
`putWs`. -/
theorem held_twL (m : Mem) (vs : List MdHash) (w : MdHash) {st : State} (hs : st.syms = symsOf (names vs)) :
    Abi.tableHeld 64 (putWs m 0x300000 (twL vs w)) 0x300000 (FnTable.words isa st (tableOf w)) := by
  have h := putWs_held (m := m) (p := 0x300000) (ws := twL vs w) (twL_room vs w)
  rw [tw_eq] at h
  have e : FnTable.words isa st (tableOf w) = tw vs w := by
    simp only [FnTable.words, tw]; rw [hs]
  rwa [e]

/-- The table of `w`, at `0x300000`. -/
theorem withTable_held (s : State) (vs : List MdHash) (w : MdHash) :
    Abi.tableHeld 64 (withTable s vs w).mem 0x300000 (FnTable.words isa (withTable s vs w) (tableOf w)) :=
  held_twL _ _ _ rfl

/-! ## Decryption -/

/-! ## Encryption with a precomputed key -/

/-- A state meeting the encryption's precondition but for the tables: a
512-bit modulus, one-byte `e`, an empty label and message, a seed of
`H.len` bytes at `0x4600`, 16 words of `pre` at `0x5000`, the stack
arguments at `0x10008`, and both tables' address `0x300000`. -/
def encSatBase (H : Spec.Mgf1.Hash) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rdx => 0x2000 | .rcx => 64 | .r8 => 0x3000 | .r9 => 1
    | .rsp => 0x10000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x10030 then BitVec.ofNat 8 H.len
    else if a = 0x10009 then 0x41 else if a = 0x10019 then 0x42 else if a = 0x10029 then 0x46
    else if a = 0x1003A then 0x02 else if a = 0x10040 then 0x20 else if a = 0x10041 then 0x08
    else if a = 0x10049 then 0x50 else if a = 0x10050 then 16 else if a = 0x1005A then 0x30
    else if a = 0x10062 then 0x30 else 0
  rd := [⟨0x2000, 64⟩, ⟨0x3000, 1⟩, ⟨0x4100, 0⟩, ⟨0x4200, 0⟩, ⟨0x4600, H.len⟩, ⟨0x5000, 128⟩,
    ⟨0x300000, 88⟩, ⟨0x300000, 88⟩, ⟨0x10008, 96⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x20000, 2080 * 8⟩]

/-- Encryption's precondition, with the tables of `w`. -/
theorem enc_sat112 {vs : List MdHash} {w : MdHash} (hw : w ∈ vs) (hl : (names vs).length < 2 ^ 32) :
    ∃ s, (Spec.RsaOaep.encryptMdTablesContract
      (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", tables vs), ("mgf1", tables vs)])
      (encStack + 104 + 8)).pre s := by
  have hha : ∀ s : State, Spec.MdHashTable.hashAt 64 (withTable s vs w).mem 0x300000 = some w.mgf.G := fun s =>
    hashAt_tableOf (held_tableOf (withTable_held s vs w)).2.1
  have hH := w.mgf.mem
  generalize w.mgf.G = H at hha hH
  refine ⟨withTable (encSatBase H) vs w, ?_⟩
  have hB : ∀ j < 12, ((0x10000 : Addr) + BitVec.ofNat 64 (8 * (j + 1))).toNat + 8 ≤ 0x300000 := by decide
  have hA : ∀ (G : Spec.Mgf1.Hash), ∀ j < 12, (stackArgAddr (encSatBase G) j).toNat + 8 ≤ 0x300000 :=
    fun _ j hj => hB j hj
  have hha' := hha (encSatBase H)
  have args := (show ∀ H ∈ Pbkdf2.Md.X86_64.mdHashes,
      stackArg (encSatBase H) 0 = 0x4100 ∧ stackArg (encSatBase H) 1 = 0 ∧ stackArg (encSatBase H) 2 = 0x4200 ∧
      stackArg (encSatBase H) 3 = 0 ∧ stackArg (encSatBase H) 4 = 0x4600 ∧
      stackArg (encSatBase H) 5 = BitVec.ofNat 64 H.len ∧ stackArg (encSatBase H) 6 = 0x20000 ∧
      stackArg (encSatBase H) 7 = 2080 ∧ stackArg (encSatBase H) 8 = 0x5000 ∧ stackArg (encSatBase H) 9 = 16 ∧
      stackArg (encSatBase H) 10 = 0x300000 ∧ stackArg (encSatBase H) 11 = 0x300000 by decide) H hH
  sig_pre [Spec.RsaOaep.encryptMdTablesContract, Spec.RsaOaep.encryptMdTablesSig, Spec.RsaOaep.seedLenMdOk,
    Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns, Spec.MdHashTable.dataWords, Abi.withTables, Sig.wordIndex, abi,
    argRegs, encStack, Pc.stackArgs_twelve, List.append_eq, List.range, List.range.loop]
  simp only [withTable_arg _ vs w (hA _ 0 (by decide)), withTable_arg _ vs w (hA _ 1 (by decide)), withTable_arg _ vs w (hA _ 2 (by decide)), withTable_arg _ vs w (hA _ 3 (by decide)), withTable_arg _ vs w (hA _ 4 (by decide)), withTable_arg _ vs w (hA _ 5 (by decide)), withTable_arg _ vs w (hA _ 6 (by decide)), withTable_arg _ vs w (hA _ 7 (by decide)), withTable_arg _ vs w (hA _ 8 (by decide)), withTable_arg _ vs w (hA _ 9 (by decide)), withTable_arg _ vs w (hA _ 10 (by decide)), withTable_arg _ vs w (hA _ 11 (by decide))]
  simp only [String.reduceEq, ↓reduceIte, Option.map_some, Nat.reduceAdd, List.getD_cons_succ,
    List.getD_cons_zero, Option.some.injEq, exists_eq_left', withTable_addr, args]
  sig_pre [Spec.RsaOaep.encryptMdTablesContract, Spec.RsaOaep.encryptMdTablesSig, Spec.RsaOaep.seedLenMdOk,
    Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns, Spec.MdHashTable.dataWords, Abi.withTables, Sig.wordIndex, abi,
    argRegs, encStack, Pc.stackArgs_twelve, List.append_eq, List.range, List.range.loop]
  sig_and_intros
  all_goals first
    | exact ⟨tableOf w, List.mem_map_of_mem hw, held_twL _ _ _ rfl⟩
    | exact rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | exact symsOf_distinct2 hl
    | (simp only [Spec.Rsa.lenValid]; decide)
    -- What mentions the seed's length, for each hash.
    | (simp only [Pbkdf2.Md.X86_64.mdHashes, List.mem_cons, List.not_mem_nil, or_false] at hH
       rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
         | exact rfl
         | decide
         | exact Region.disjoint_of_sep (by decide)
         | (intro H' hH'
            obtain rfl := Option.some.inj (hha'.symm.trans hH')
            decide))

/-- Encryption's precondition, with the tables of `w`, for the stack its
code uses. -/
theorem enc_sat {vs : List MdHash} {w : MdHash} (hw : w ∈ vs) (hl : (names vs).length < 2 ^ 32) :
    ∃ s, (Pc.encC (tables vs)).pre s :=
  VG.X86_64.Scrub.sat_antiT (by decide) (k' := encStack + 104 + 8) (by omega) (enc_sat112 hw hl)

/-! ## The instances -/

/-- What the registrations check of the variants whose tables a function
takes. -/
def OK (vs : List MdHash) : Prop := Coh vs ∧ (names vs).length < 2 ^ 32 ∧ vs ≠ []

instance (vs : List MdHash) : Decidable (OK vs) := by unfold OK; infer_instance

theorem OK.mem {vs : List MdHash} (h : OK vs) : ∃ w, w ∈ vs := List.exists_mem_of_ne_nil _ h.2.2

/-- `vg_rsa_oaep_encrypt_precomputed`, with the tables of `vs`. -/
theorem enc_ok (vs : List MdHash) (h : OK vs) (v : PublicImpl) :
    Verified target (Impl.RsaOaep.X86_64.Precomputed.encrypt (fnsOf vs) v.name v.code) (Pc.encC (tables vs)) :=
  Pc.code_verified h.1 v (let ⟨_, hw⟩ := h.mem; enc_sat hw h.2.1)

end VG.Proof.RsaOaep.X86_64

end

/-!
# `vg_rsa_oaep_decrypt_precomputed` on x86-64

`decryptP` calls `vg_rsa_private_checked_precomputed` with the key's
precomputed values `pre` (`DecPCall.lean`). It is constant time but for its
public data, which are `vg_rsa_oaep_decrypt`'s, and `pre`'s address and
length and the modulus' values in it (`pdecK`): the pieces of `DecCT.lean`,
with entry states that also agree on those (`XD`), and the call's
(`callP_ct`). With a state that meets the contract (`preSat`: that of
`Verified.lean`, with a real key, `Proof/Rsa/PreKey.lean`), it meets
`vg_rsa_oaep_decrypt_precomputed`'s contract (`decPrecomputed_ok`); and what
its registration's scrub needs of the contract (`decPrecomputed_postOut`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86_64

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Impl.RsaOaep.X86_64
open VG.Proof.Rsa.X86_64 (CrtImpl chkContract chkContractP)
open VG.Proof.RsaPkcs1Enc.X86_64 (privStack privK privNameP privCodeP privCodeP_ok privCodeP_ct privCodeP_spSafe
  privCodeP_depth)
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HashTable.X86_64 (tables fnsOf names Coh tableOf tabOK_of held_tableOf)
open VG.Proof.HashTable (symsOf_distinct2 putWs add8_toNat)
open VG.Proof.Rsa.PreKey (keyIn keyMem key_pre_of)

/-! ## The contract -/

/-- `vg_rsa_oaep_decrypt_precomputed`'s contract on the registers: its
precondition, `decK`'s postcondition, and `decK`'s public data with `pre`,
`pre_len` and the modulus' values in `pre`. -/
def pdecK (ts : List FnTable) : Contract isa where
  pre := (pdspec ts).pre
  post := (decK ts).post
  pub s₁ s₂ := (decK ts).pub s₁ s₂ ∧ stackArg s₁ 19 = stackArg s₂ 19 ∧ stackArg s₁ 20 = stackArg s₂ 20 ∧
    Spec.Rsa.privatePrecomputedLeak s₁.mem (stackArg s₁ 19) (s₁.gpr .r8).toNat =
      Spec.Rsa.privatePrecomputedLeak s₂.mem (stackArg s₂ 19) (s₂.gpr .r8).toNat

/-- What entry states agree on with `a` besides `decK`'s public data. -/
def XD (a s : State) : Prop :=
  PreP s ∧ stackArg s 19 = stackArg a 19 ∧ stackArg s 20 = stackArg a 20 ∧
    Spec.Rsa.privatePrecomputedLeak s.mem (stackArg s 19) (s.gpr .r8).toNat =
      Spec.Rsa.privatePrecomputedLeak a.mem (stackArg a 19) (a.gpr .r8).toNat

variable {vs : List MdHash} (hc : Coh vs)

/-! ## The call -/

/-- The modulus' values in `pre`, at the call. -/
theorem leak_entry {s t : State} (hq : PreP s) (he : EnvD s t) (rd wr : List Region) :
    Spec.Rsa.privatePrecomputedLeak (t.callEntry.withRegions rd wr).mem (stackArg s 19) (s.gpr .r8).toNat =
      Spec.Rsa.privatePrecomputedLeak s.mem (stackArg s 19) (s.gpr .r8).toNat := by
  have hle : Spec.Rsa.precomputedWords (s.gpr .r8).toNat ≤ (stackArg s 20).toNat := by
    rw [hq.hpl]; unfold Spec.Rsa.privatePrecomputedWords; omega_using []
  simp only [Spec.Rsa.privatePrecomputedLeak, State.withRegions_mem]
  rw [← VG.Proof.Rsa.wordsAt_take _ _ hle, ← VG.Proof.Rsa.wordsAt_take _ _ hle,
    wordsP_of_frame hq (frD_entry he)]

/-- At the call, with the tables and `PreP`. -/
def JPC (w₁ w : MdHash) (s t : State) : Prop :=
  ((DCall s (privWP s) t ∧ HS (tableOf w) s t) ∧ HL (tableOf w₁) s) ∧ PreP s

/-- After the call. -/
def JPR (w₁ w : MdHash) (s t : State) : Prop :=
  ((EnvD s t ∧ ∃ V, Rep t.mem (fb s) (stackArg s 15) V (privWP s)) ∧ HS (tableOf w) s t) ∧ HL (tableOf w₁) s

theorem callP_ct (c : CrtImpl) {w₁ w : MdHash} :
    RelCT isa (Two (DAt (tables vs) XD (JPC w₁ w))) (.call (privNameP c) (privCodeP c))
      (Two (DAt (tables vs) XD (JPR w₁ w))) := by
  refine two_post (RelCT.callEx (k := chkContractP) (privCodeP_ok c) (privCodeP_ct c)
    fun t₁ t₂ ⟨a, ⟨s₁, S₁, j₁⟩, ⟨s₂, S₂, j₂⟩⟩ => ?_) fun a t ⟨s, S, j⟩ => ?_
  · obtain ⟨⟨⟨h₁, -⟩, -⟩, q₁⟩ := j₁
    obtain ⟨⟨⟨h₂, -⟩, -⟩, q₂⟩ := j₂
    have hp₁ := S₁.1.1.1
    have hp₂ := S₂.1.1.1
    obtain ⟨r₁, g₁, n₁, e₁⟩ := privD_view S₁ h₁
    obtain ⟨r₂, g₂, n₂, e₂⟩ := privD_view S₂ h₂
    obtain ⟨c₁, w₁'⟩ := privDP_covers hp₁ q₁ h₁
    obtain ⟨c₂, w₂'⟩ := privDP_covers hp₂ q₂ h₂
    have e : ∀ {s t : State}, DPre s → DCall s (privWP s) t → ∀ i, i < 16 → 14 ≤ i →
        stackArg (t.callEntry.withRegions (privRdDP s) (privWrD s)) i = stackArg s (i + 5) := fun hp h i hi hi' => by
      rw [privDP_args hp h _ _ hi]
      rcases (show i = 14 ∨ i = 15 by omega_using [hi, hi']) with rfl | rfl <;> simp [privWP, upd]
    have kx : ∀ {s t : State}, DCall s (privWP s) t →
        (t.callEntry.withRegions (privRdDP s) (privWrD s)).gpr .rcx = s.gpr .r8 := fun h => by
      rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), h.rcx]
    exact ⟨privRdDP s₁, privWrD s₁, privRdDP s₂, privWrD s₂, privDP_pre hp₁ q₁ h₁, privDP_pre hp₂ q₂ h₂,
      ⟨⟨List.map_inj_left.mp (r₁.trans r₂.symm), g₁.trans g₂.symm, n₁.trans n₂.symm, e₁.trans e₂.symm⟩,
        by rw [e hp₁ h₁ 14 (by decide) (by decide), e hp₂ h₂ 14 (by decide) (by decide), S₁.1.2.2.1, S₂.1.2.2.1],
        by rw [e hp₁ h₁ 15 (by decide) (by decide), e hp₂ h₂ 15 (by decide) (by decide), S₁.1.2.2.2.1,
          S₂.1.2.2.2.1],
        by rw [e hp₁ h₁ 14 (by decide) (by decide), e hp₂ h₂ 14 (by decide) (by decide), kx h₁, kx h₂,
          leak_entry q₁ h₁.he, leak_entry q₂ h₂.he, S₁.1.2.2.2.2, S₂.1.2.2.2.2]⟩,
      c₁, w₁', c₂, w₂', by rw [h₁.he.rsp, h₂.he.rsp, S₁.fb, S₂.fb]⟩
  · obtain ⟨⟨⟨h, hs⟩, hl⟩, q⟩ := j
    exact X86_64.WP.mono_syms (privDP_call c S.1.1.1 q h) fun u ⟨he, R, _⟩ sy =>
      ⟨s, S, ⟨⟨he, _, R⟩, hs.1, sy.trans hs.2⟩, hl⟩

/-! ## The function -/

include hc in
theorem decBodyP_ct (c : CrtImpl) {w₁ w : MdHash} (hw₁ : w₁ ∈ vs) (hw : w ∈ vs) :
    RelCT isa (Two (DAt (tables vs) XD fun s t => ((JA s t ∧ HS (tableOf w) s t) ∧ HL (tableOf w₁) s) ∧ PreP s))
      (decBodyP (fnsOf vs) (privNameP c) (privCodeP c)) fun _ _ => True := by
  unfold decBodyP Impl.Mgf1.X86_64.seqs Impl.Mgf1.X86_64.seqs Impl.Mgf1.X86_64.seqs
  obtain ⟨_, hH⟩ := dHeadP_taint
  refine RelCT.seq (d_post (J' := JPC w₁ w)
    (two_taint [.rsp] (d_pins_rsp fun s t _ h => by rw [h.1.1.1]; rfl) hH)
    fun s t hs h => by
      obtain ⟨⟨⟨rfl, hs'⟩, hl⟩, q⟩ := h
      exact X86_64.WP.mono_syms (decHeadP_ok hs.1 q) fun _ e sy => ⟨⟨⟨e, hs'.1, sy.trans hs'.2⟩, hl⟩, q⟩) ?_
  refine RelCT.seq (callP_ct c) ?_
  -- `scratch` back to `sScr`, and the table of the label's hash function to its slot.
  refine RelCT.seq (d_post (J' := fun s t => (JS s t ∧ HS (tableOf w) s t) ∧ HL (tableOf w₁) s)
    (two_taintF [] [] fb (fun a => [outR a, mlR a, scrD a]) (fun _ _ => 0)
      (fun a t ⟨s, S, ⟨⟨he, _⟩, _⟩, _⟩ => by
        rw [← S.fb, ← S.out_eq, ← S.ml_eq, ← S.scr_eq]
        exact ⟨he.frv S.1.1.1, fun k hk => by cases hk⟩)
      nopin (by decide) dRestore_taint)
    fun s t hs h => ?_) (decAfterTab_ct hc hw₁ hw)
  obtain ⟨⟨⟨he, V, R⟩, hs'⟩, hl⟩ := h
  have hp := hs.1
  obtain ⟨-, -, hd⟩ := hs.2
  obtain ⟨hmL, -, hDmL⟩ := held_tableOf hl
  exact WP.mono (restoreTab_ok hp he hs'.2 R (tabOK_of hc hd hw₁) hmL hDmL)
    fun t' ⟨he', L', R', sy', _⟩ => ⟨⟨⟨he', L', V, _, ArgsD_privWP s, R'⟩, hs'.1, sy'⟩, hl⟩

include hc in
theorem decP_constantTime (c : CrtImpl) :
    ConstantTime isa (pdecK (tables vs)).pre (pdecK (tables vs)).pub
      (decryptP (fnsOf vs) (privNameP c) (privCodeP c)) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  obtain ⟨p₁, q₁⟩ := preDP_of h₁
  obtain ⟨p₂, q₂⟩ := preDP_of h₂
  obtain ⟨⟨T₁, hT₁, hheld₁⟩, ⟨T, hT, hheld⟩, -⟩ := p₁.2
  obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hT₁
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hT
  obtain ⟨hpub, h19, h20, hl⟩ := hpub
  have key := relCT_alloc (P := fun x y => (DPreT (tables vs) x ∧ PreP x) ∧ (DPreT (tables vs) y ∧ PreP y) ∧
      ((decK (tables vs)).pub x y ∧ stackArg x 19 = stackArg y 19 ∧ stackArg x 20 = stackArg y 20 ∧
        Spec.Rsa.privatePrecomputedLeak x.mem (stackArg x 19) (x.gpr .r8).toNat =
          Spec.Rsa.privatePrecomputedLeak y.mem (stackArg y 19) (y.gpr .r8).toNat) ∧
      Abi.tableHeld 64 x.mem (stackArg x 17) (FnTable.words isa x (tableOf w₁)) ∧
      Abi.tableHeld 64 x.mem (stackArg x 18) (FnTable.words isa x (tableOf w)))
    ((decBodyP_ct hc c hw₁ hw).mono (fun _ _ ⟨x, y, ⟨⟨hx, qx⟩, ⟨hy, qy⟩, ⟨hxy, x19, x20, xl⟩, hh₁, hh⟩, ex, ey⟩ =>
      ⟨x, ⟨x, ⟨⟨hx, qx, rfl, rfl, rfl⟩, decPub_refl _ x⟩, ⟨⟨ex, hh, by rw [ex]; rfl⟩, hh₁⟩, qx⟩,
        ⟨y, ⟨⟨hy, qy, x19.symm, x20.symm, xl.symm⟩, hxy⟩, ⟨⟨ey, (hxy.2.2.2.2.2.2 _ (List.mem_map_of_mem hw)).mp hh,
          by rw [ey]; rfl⟩, (hxy.2.2.2.2.2.1 _ (List.mem_map_of_mem hw₁)).mp hh₁⟩, qy⟩⟩) fun _ _ h => h)
  exact (key _ _ _ _ _ _ ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩, ⟨hpub, h19, h20, hl⟩, hheld₁, hheld⟩ e₁ e₂).1

/-! ## A state that meets the contract -/

theorem putWs_byte {a : Addr} : ∀ {ws : List (BitVec 64)} {m : Mem} {p : Addr},
    a.toNat < p.toNat → p.toNat + 8 * ws.length < 2 ^ 64 → putWs m p ws a = m a
  | [], _, _, _, _ => rfl
  | w :: ws, m, p, ha, hp => by
    simp only [List.length_cons] at hp
    have e := add8_toNat (p := p) (by omega_using [hp])
    simp only [putWs]
    rw [putWs_byte (by rw [e]; omega_using [ha]) (by rw [e]; omega_using [hp])]
    simp only [Mem.writeW, Mem.write]
    split
    · rename_i hh
      rw [BitVec.toNat_sub] at hh
      omega
    · rfl

/-- The stack arguments of `preState`; the key (`keyMem`) has `n` at
`0x2000`, `p` at `0x4200`, `q` at `0x4300` and `pre` at `0x4800`. -/
def preArgs : List Nat :=
  [1, 0x4200, 32, 0x4300, 32, 0x4400, 32, 0x4500, 32, 0x4600, 32, 0x4700, 0, 0x4100, 64, 0x20000, 0x820, 0x300000,
    0x300000, 0x4800, 24]

/-- The memory of `preState`: the stack arguments from `0x10008`, and the
key. -/
def preMem (a : Addr) : Byte :=
  let i := a.toNat
  bif Nat.ble 0x10008 i && Nat.blt i 0x100B0 then
    BitVec.ofNat 8 (preArgs.getD ((i - 0x10008) / 8) 0 / 256 ^ ((i - 0x10008) % 8))
  else bif keyIn i then keyMem a else 0

/-- `decSatBase` with the key and its precomputed values. -/
def preState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rdx => 0x1800 | .rcx => 0x2000 | .r8 => 64 | .r9 => 0x3000
    | .rsp => 0x10000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := preMem
  rd := [⟨0x2000, 64⟩, ⟨0x3000, 1⟩, ⟨0x4200, 32⟩, ⟨0x4300, 32⟩, ⟨0x4400, 32⟩, ⟨0x4500, 32⟩, ⟨0x4600, 32⟩,
    ⟨0x4700, 0⟩, ⟨0x4100, 64⟩, ⟨0x4800, 192⟩, ⟨0x300000, 88⟩, ⟨0x300000, 88⟩, ⟨0x10008, 168⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x1800, 8⟩, ⟨0x20000, 2080 * 8⟩]

theorem preState_key (vs : List MdHash) (w : MdHash) :
    Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt (withTable preState vs w).mem 0x2000 64)
      (Spec.Rsa.bytesAt (withTable preState vs w).mem 0x4200 32)
      (Spec.Rsa.bytesAt (withTable preState vs w).mem 0x4300 32) =
        some (Spec.Rsa.wordsAt (withTable preState vs w).mem 0x4800 24) := by
  refine key_pre_of fun a ha => ?_
  have hlt : a.toNat < 0x10000 := by
    simp only [keyIn, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ha; omega
  have hs : (Nat.ble 0x10008 a.toNat && Nat.blt a.toNat 0x100B0) = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    omega
  show putWs preMem 0x300000 (twL vs w) a = _
  rw [putWs_byte (by simp; omega_using [hlt]) (twL_room vs w)]
  show (bif _ then _ else _) = _
  rw [hs, Bool.cond_false, ha, Bool.cond_true]

theorem pre_args : ∀ j < 21, stackArg preState j = BitVec.ofNat 64 (preArgs.getD j 0) := by decide

/-- The precondition, from the facts of a state. -/
theorem dec_pre_of {ts : List FnTable} {s : State} (hg : s.gpr = preState.gpr)
    (ha : ∀ j < 21, stackArg s j = BitVec.ofNat 64 (preArgs.getD j 0))
    (hrd : s.rd = preState.rd) (hwr : s.wr = preState.wr)
    (hH : ∃ T ∈ ts, Abi.tableHeld 64 s.mem 0x300000 (FnTable.words isa s T))
    (hsy : ((ts.map (·.fns)).flatten ++ (ts.map (·.fns)).flatten).Pairwise fun f g => f ≠ g → s.syms f ≠ s.syms g)
    (hK : Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt s.mem 0x2000 64) (Spec.Rsa.bytesAt s.mem 0x4200 32)
      (Spec.Rsa.bytesAt s.mem 0x4300 32) = some (Spec.Rsa.wordsAt s.mem 0x4800 24)) :
    (Spec.RsaOaep.decryptPrecomputedMdTablesContract
      (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", ts), ("mgf1", ts)])
      (decStack + 184 + 8)).pre s := by
  have hsp : s.gpr .rsp = 0x10000 := by rw [hg]; rfl
  have hA : ∀ j, stackArgAddr s j = 0x10000 + BitVec.ofNat 64 (8 * (j + 1)) := fun j => by
    simp only [stackArgAddr, hsp]
  sig_pre [Spec.RsaOaep.decryptPrecomputedMdTablesContract, Spec.RsaOaep.decryptPrecomputedMdTablesSig,
    Spec.RsaOaep.decryptSig, Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns,
    Spec.MdHashTable.dataWords, Abi.withTables, Sig.wordIndex, abi, argRegs, decStack, RsaPkcs1Enc.X86_64.privStack,
    Impl.RsaOaep.X86_64.frameBytes, List.append_eq, List.range, List.range.loop]
  simp only [ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
    ha 5 (by decide), ha 6 (by decide), ha 7 (by decide), ha 8 (by decide), ha 9 (by decide), ha 10 (by decide),
    ha 11 (by decide), ha 12 (by decide), ha 13 (by decide), ha 14 (by decide), ha 15 (by decide),
    ha 16 (by decide), ha 17 (by decide), ha 18 (by decide), ha 19 (by decide), ha 20 (by decide), preArgs,
    List.getD_cons_succ, List.getD_cons_zero, hg, hrd, hwr, hA]
  simp only [String.reduceEq, ↓reduceIte, Option.map_some, Nat.reduceAdd, List.getD_cons_succ,
    List.getD_cons_zero, Option.some.injEq, exists_eq_left']
  sig_pre [Spec.RsaOaep.decryptPrecomputedMdTablesContract, Spec.RsaOaep.decryptPrecomputedMdTablesSig,
    Spec.RsaOaep.decryptSig, Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns,
    Spec.MdHashTable.dataWords, Abi.withTables, Sig.wordIndex, abi, argRegs, decStack, RsaPkcs1Enc.X86_64.privStack,
    Impl.RsaOaep.X86_64.frameBytes, List.append_eq, List.range, List.range.loop]
  sig_and_intros
  -- `hK` after `decide`: on another equation, `exact hK` evaluates the precomputation before it fails.
  all_goals first
    | exact hH
    | exact hsy
    | exact Region.disjoint_of_sep (by decide)
    | (simp only [Spec.Rsa.lenValid]; decide)
    | decide
    | exact hK
    | rfl

theorem preSat192 {vs : List MdHash} {w : MdHash} (hw : w ∈ vs) (hl : (names vs).length < 2 ^ 32) :
    ∃ s, (Spec.RsaOaep.decryptPrecomputedMdTablesContract
      (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", tables vs), ("mgf1", tables vs)])
      (decStack + 184 + 8)).pre s := by
  have hA : ∀ j < 21, (stackArgAddr preState j).toNat + 8 ≤ 0x300000 := fun j hj => by
    have c0 : (0x10000 : Addr).toNat = 65536 := rfl
    simp only [stackArgAddr, preState, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨withTable preState vs w, dec_pre_of rfl
    (fun j hj => (withTable_arg _ vs w (hA j hj)).trans (pre_args j hj)) rfl rfl
    ⟨tableOf w, List.mem_map_of_mem hw, withTable_held _ vs w⟩ (symsOf_distinct2 hl) (preState_key vs w)⟩

theorem preSat {vs : List MdHash} {w : MdHash} (hw : w ∈ vs) (hl : (names vs).length < 2 ^ 32) :
    ∃ s, (pdspec (tables vs)).pre s :=
  VG.X86_64.Scrub.sat_antiT (by decide) (k' := decStack + 184 + 8) (by omega) (preSat192 hw hl)

theorem pdec_implies (ts : List FnTable) (hsat : ∃ s, (pdspec ts).pre s) : (pdecK ts).Implies (pdspec ts) where
  pre := fun _ h => h
  post := by sig_implies_post [Spec.RsaOaep.decryptPrecomputedMdTablesContract,
      Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, Spec.MdHashTable.param,
      Spec.MdHashTable.wordCount, Spec.MdHashTable.fns, Spec.MdHashTable.dataWords, Abi.withTables, Sig.wordIndex,
      abi, argRegs, pdecK, decK, decStack, privStack, Impl.RsaOaep.X86_64.frameBytes, stackArgs_twentyone,
      List.append_eq, tabL, tabR, tabFns]
  pub := by
    rintro s₁ s₂ - - h
    sig_pub [Spec.RsaOaep.decryptPrecomputedMdTablesContract, Spec.RsaOaep.decryptPrecomputedMdTablesSig,
      Spec.RsaOaep.decryptSig, Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns,
      Spec.MdHashTable.dataWords, Abi.withTables, Sig.wordIndex, abi, argRegs, decStack, privStack,
      Impl.RsaOaep.X86_64.frameBytes, stackArgs_twentyone, List.append_eq, tabL, tabR, tabFns] at h
    simp only [String.reduceEq, ↓reduceIte, Option.map_some, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero,
      Option.some.injEq] at h
    obtain ⟨hsp, hsy, htab, htab', hl, hdi, hsi, hdx, hcx, h8, h9, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, -⟩ := h
    obtain ⟨hne, hlk⟩ := List.append_inj hl (by
      simp only [List.length_map, List.length_append, Proof.Rsa.bytesAt_length', h8, a0])
    obtain ⟨hn, he⟩ := leak_eq (by simp [Spec.Rsa.bytesAt, h8]) hne
    refine ⟨⟨?_, by simp only [stackArgs_nineteen, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
      a15, a16, a17, a18], hn, he, fun f hf => hsy f (List.mem_append_left _ hf),
      fun T hT => htab _ _ rfl rfl T hT, fun T hT => htab' _ _ rfl rfl T hT⟩, a19, a20, hlk⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hdi, hsi, hdx, hcx, h8, h9, hsp⟩
  sat := hsat

/-- It writes `rsp` only in its frame's push and pop, and its callees in
theirs. -/
theorem decP_spSafe (vs : List MdHash) (c : CrtImpl) :
    (decryptP (fnsOf vs) (privNameP c) (privCodeP c)).all (fun i => !isa.writesSp i) = true := by
  obtain ⟨hgi, hgu, hgf⟩ := Proof.HashTable.X86_64.fnsGood_of vs
  simp only [decryptP, decBodyP, decTail, decMain, mgfT, Impl.Mgf1.X86_64.seqs, Code.all,
    decFail_good.all, (hashLabelT_good hgi hgu hgf oLh).all, (Table.mgfT_good hgi hgu hgf _).all,
    accLh_good.all, scan_good.all, clearBuf_good.all, copyT_good.all, shift_good.all,
    outLoop_good.all, privCodeP_spSafe c]
  rfl

/-- `vg_rsa_oaep_decrypt_precomputed`, with the tables of `vs`, calling
`vg_rsa_private_checked_precomputed` for the implementation `c` of the
CRT. -/
theorem decPrecomputed_ok (vs : List MdHash) (h : OK vs) (c : CrtImpl) :
    Verified target (decryptP (fnsOf vs) (privNameP c) (privCodeP c)) (pdspec (tables vs)) :=
  Verified.of_correct (k := pdecK (tables vs)) (decP_correct h.1 c) (decP_constantTime h.1 c)
    (pdec_implies _ (let ⟨_, hw⟩ := h.mem; preSat hw h.2.1))

/-! ## Without secret residue -/

/-- `vg_rsa_oaep_decrypt_precomputed`'s postcondition reads the memory on
return only in `out` and `msg_len`. -/
theorem decPrecomputed_postOut (ts : List FnTable) (k : Nat) :
    VG.X86_64.Scrub.PostOut (Spec.RsaOaep.decryptPrecomputedMdTablesContract
      (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", ts), ("mgf1", ts)]) k)
      (Spec.RsaOaep.decryptPrecomputedMdTablesSig.retBits 64) :=
  VG.X86_64.Scrub.postOut_of_local_pre (leak := some _) (VG.X86_64.Scrub.ScrubAbi.plain.tables _ _)
    fun vs m m₁ m₂ r hlen hpre hb h => by
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 26) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨outLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨msgLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨n, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨nLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨e, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨eLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨p, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨pLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨q, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨qLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dp, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dpLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dq, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dqLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨qinv, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨qinvLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨label, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨labelLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ct, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ctLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨scratch, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨scratchLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨hash, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨mgf1, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨pre, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨preLen, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, List.cons_append,
      List.nil_append, Sig.bufs, List.mem_cons, forall_eq_or_imp] at hb
    have hol : outLen.toNat = nLen.toNat := hpre.2.1
    have hby : Spec.Rsa.bytesAt m₂ out nLen.toNat = Spec.Rsa.bytesAt m₁ out nLen.toNat :=
      VG.Proof.Rsa.X86_64.bytesAt_agree (by simp only [Elem.size]; omega_using [hol])
        (by have := outLen.isLt; simp only [Elem.size]; omega_using []) hb.1
    have hw : m₂.readW msgLen 64 = m₁.readW msgLen 64 := VG.Proof.Rsa.X86_64.readW_agree (by decide) (by decide) hb.2.1
    intro H G hH hG
    have h' : Spec.RsaOaep.writtenDecrypt m₁ out msgLen nLen.toNat r _ := h H G hH hG
    show Spec.RsaOaep.writtenDecrypt m₂ out msgLen nLen.toNat r _
    revert h'
    generalize Spec.RsaOaep.decrypt _ _ _ _ _ _ _ _ _ _ _ = o
    cases o <;> simp only [Spec.RsaOaep.writtenDecrypt, hby, hw] <;> exact id

end VG.Proof.RsaOaep.X86_64

end

/-! # RSAES-OAEP encryption with a precomputed public key on x86-64: the stack pointer -/

@[expose] public section

namespace VG.Proof.RsaOaep.X86_64.Pc

open VG VG.X86_64 VG.Impl.RsaOaep.X86_64
open VG.Impl.Mgf1.X86_64 (seqs)
open VG.Impl.Pbkdf2.Md.X86_64 (Hash)
open VG.Proof.Pbkdf2.Md.X86_64 (HashOK Callees)
open VG.Proof.Rsa.X86_64 (PublicImpl)

/-- It writes `rsp` only in its frame's push and pop. -/
theorem code_spSafe (vs : List Proof.Pbkdf2.Md.X86_64.MdHash) (v : PublicImpl) :
    (Impl.RsaOaep.X86_64.Precomputed.encrypt (Proof.HashTable.X86_64.fnsOf vs) v.name v.code).all
      (fun i => !isa.writesSp i) = true := by
  obtain ⟨hgi, hgu, hgf⟩ := Proof.HashTable.X86_64.fnsGood_of vs
  simp only [Impl.RsaOaep.X86_64.Precomputed.encrypt, encBodyWith, encChecks,
    Impl.RsaOaep.X86_64.Precomputed.encMain, encEm, encFail, mgfT, seqs, Code.all, zeroOut_good.all,
    clearEm_good.all, copySeed_good.all, (hashLabelT_good hgi hgu hgf oDig).all, copyLh_good.all,
    putMsg_good.all, (Table.mgfT_good hgi hgu hgf _).all, v.spSafe, Bool.and_true]
  rfl

end VG.Proof.RsaOaep.X86_64.Pc

end

/-!
# RSAES-OAEP on x86-64, without secret residue

Each function as emitted (`Impl.RsaOaep.X86_64.Fn`), over the hash
functions of the interface `MdHash` (as tables) and any implementation of the
private CRT operation (`CrtImpl`), or of the public operation (`PublicImpl`),
its whole stack wiped by its cleanup. Its code is its code over a stub, with
the implementation's code where it calls it (`fillCallsG`): the kernel
evaluates what the cleanup needs of the stub once (with stubs of the hash
functions too, `MdHashTable/X86_64/Up.lean`), and each implementation
proves what it needs of its own code where it is defined. At the level `sse`
(an implementation without vector instructions) the cleanup clears only the
SSE registers, since the hash functions the tables hold leave the upper
halves of the vector registers clear (`verifiedScrubbedOrUpFill`).
-/

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

@[expose] public section

namespace VG.Proof.RsaOaep.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64 VG.Proof.Rsa.X86_64
open VG.Proof.Rsa.X86_64.PrivScrub (callSigma callStack callSigma_up callSigma_side)
open VG.Proof.Rsa.X86_64.PubScrub (pubSigma pubStack pubSigma_up pubSigma_side)
open VG.Proof.MdHashTable.X86_64 (tables)
open VG.Proof.HashTable.X86_64 (fnsOf names stubFns fns_up mem_tableFns)
open VG.Proof.MdHashTable.X86_64 (MdUp variants_mdUp)
open VG.Proof.RsaPkcs1Enc.X86_64 (privNameP privCodeP)

/-- The hash functions the registrations take. -/
abbrev vs : List Proof.Pbkdf2.Md.X86_64.MdHash := VG.Proof.Variants.MdHash.X86_64.variants

/-- The tables the functions take. -/
abbrev ts : List (String × List FnTable) := [("hash", tables vs), ("mgf1", tables vs)]

/-- Decryption's code over stubs of the tables' functions and of the checked
private operation. -/
def decStub : Prog isa := Impl.RsaOaep.X86_64.decryptP stubFns "priv" (.block [])

theorem dec_eq (c : CrtImpl) :
    Impl.RsaOaep.X86_64.decryptP stubFns (privNameP c) (privCodeP c) = fillCallsG (callSigma c) decStub := by
  unfold decStub; kernel_rfl

theorem dec_tfill {vs : List Proof.Pbkdf2.Md.X86_64.MdHash} (hv : ∀ w ∈ vs, MdUp w) (c : CrtImpl) :
    TFill 8 (names vs) (fillCallsG (callSigma c) decStub)
      (Impl.RsaOaep.X86_64.decryptP (fnsOf vs) (privNameP c) (privCodeP c)) := by
  rw [← dec_eq]
  obtain ⟨h1, h2, h3⟩ := fns_up hv
  have hc := sigma_inames (fun hl => callSigma_up c hl) (fun hl => callSigma_side c hl) "priv" _ _ rfl
  unfold Impl.RsaOaep.X86_64.decryptP
  tfill_calls

/-- Decryption over `c`, before its cleanup. -/
def decPlain (h : OK vs) (c : CrtImpl) : Unscrubbed Spec.RsaOaep.decryptPrecomputedMdTablesApi target where
  tables := ts
  code := Impl.RsaOaep.X86_64.decryptP (fnsOf vs) (privNameP c) (privCodeP c)
  verified := decPrecomputed_ok vs h c
  spSafe := decP_spSafe vs c

/-- `Spec.RsaOaep.decryptPrecomputedMdTablesApi`'s function as emitted over
`c` meets its contract in constant time and returns without secret residue. -/
theorem dec_scrubbed (h : OK vs) (c : CrtImpl) :
    VerifiedScrubbed target
      (Impl.RsaOaep.X86_64.Fn.decryptPrecomputed (PrivScrub.level c) (fnsOf vs) (privNameP c) (privCodeP c))
      (Spec.RsaOaep.decryptPrecomputedMdTablesContract
        (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", tables vs), ("mgf1", tables vs)])
        (decStack + 184 + 8)) 32 :=
  verifiedScrubbedOrUpFillAT (decPlain h c) (PrivScrub.level c) (decPrecomputed_postOut _ _)
    (decPrecomputed_postOut _ _) (dec_tfill variants_mdUp c)
    (fun _ h => mem_tableFns h) (fun hl => callSigma_up c hl) (fun hl => callSigma_side c hl)
    { uniform := SaveArgsFacts.dec_uniform _
      args := by decide
      frame := by decide
      fit := Proof.Rsa.X86_64.SaveArgsLocal.mdTablesFit Spec.RsaOaep.decryptPrecomputedMdTablesSig rfl rfl fun X hX => by
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp hX
        exact Nat.le_of_eq rfl
      sat := let ⟨_, hw⟩ := h.mem; preSat192 hw h.2.1 }

theorem dec_spSafe (c : CrtImpl) :
    (Impl.RsaOaep.X86_64.Fn.decryptPrecomputed (PrivScrub.level c) (fnsOf vs) (privNameP c)
      (privCodeP c)).all (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (decP_spSafe vs c))

/-- Encryption's code over stubs of the tables' functions and of the public
operation. -/
def encStub : Prog isa := Impl.RsaOaep.X86_64.Precomputed.encrypt stubFns "pub" (.block [])

theorem enc_eq (c : PublicImpl) :
    Impl.RsaOaep.X86_64.Precomputed.encrypt stubFns c.name c.code = fillCallsG (pubSigma c) encStub := by
  unfold encStub; kernel_rfl

theorem enc_tfill {vs : List Proof.Pbkdf2.Md.X86_64.MdHash} (hv : ∀ w ∈ vs, MdUp w) (c : PublicImpl) :
    TFill 8 (names vs) (fillCallsG (pubSigma c) encStub)
      (Impl.RsaOaep.X86_64.Precomputed.encrypt (fnsOf vs) c.name c.code) := by
  rw [← enc_eq]
  obtain ⟨h1, h2, h3⟩ := fns_up hv
  have hc := sigma_inames (fun hl => pubSigma_up c hl) (fun hl => pubSigma_side c hl) "pub" _ _ rfl
  unfold Impl.RsaOaep.X86_64.Precomputed.encrypt
  tfill_calls

/-- Encryption over `c`, before its cleanup. -/
def encPlain (h : OK vs) (c : PublicImpl) : Unscrubbed Spec.RsaOaep.encryptMdTablesApi target where
  tables := ts
  code := Impl.RsaOaep.X86_64.Precomputed.encrypt (fnsOf vs) c.name c.code
  verified := enc_ok vs h c
  spSafe := Pc.code_spSafe vs c

/-- `Spec.RsaOaep.encryptMdTablesApi`'s function as emitted over `c` meets
its contract in constant time and returns without secret residue. -/
theorem enc_scrubbed (h : OK vs) (c : PublicImpl) :
    VerifiedScrubbed target (Impl.RsaOaep.X86_64.Fn.encrypt c.level (fnsOf vs) c.name c.code)
      (Spec.RsaOaep.encryptMdTablesContract
        (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", tables vs), ("mgf1", tables vs)])
        (encStack + 104 + 8)) 32 :=
  verifiedScrubbedOrUpFillAT (encPlain h c) c.level (Proof.Rsa.X86_64.Scrub.oaepEncryptOut _ _)
    (Proof.Rsa.X86_64.Scrub.oaepEncryptOut _ _) (enc_tfill variants_mdUp c)
    (fun _ h => mem_tableFns h) (fun hl => pubSigma_up c hl) (fun hl => pubSigma_side c hl)
    { uniform := SaveArgsFacts.enc_uniform _
      args := by decide
      frame := by decide
      fit := Proof.Rsa.X86_64.SaveArgsLocal.mdTablesFit Spec.RsaOaep.encryptMdTablesSig rfl rfl fun X hX => by
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp hX
        exact Nat.le_of_eq rfl
      sat := let ⟨_, hw⟩ := h.mem; enc_sat112 hw h.2.1 }

theorem enc_spSafe (c : PublicImpl) :
    (Impl.RsaOaep.X86_64.Fn.encrypt c.level (fnsOf vs) c.name c.code).all (fun i => !isa.writesSp i) = true :=
  withSaveArgs_spSafe (scrubKs_spSafe (Pc.code_spSafe vs c))

end VG.Proof.RsaOaep.X86_64.Scrub
