module

public import VerifiedGarbage.Proof.Framework.X86_64.SaveArgsTables
public import VerifiedGarbage.Spec.RsaOaep.MdTables
import VerifiedGarbage.Proof.Rsa.X86_64.SaveArgsLocal

/-! # RSAES-OAEP with tables on x86-64: the contracts in the frame that copies the stack arguments

The pre- and postcondition and leakage of each function read the memory on
entry only within its buffers and tables (`SaveArgsFactsT`). -/

@[expose] public section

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
