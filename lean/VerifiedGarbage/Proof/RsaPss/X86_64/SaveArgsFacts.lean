module

public import VerifiedGarbage.Proof.Framework.X86_64.SaveArgsTables
public import VerifiedGarbage.Spec.RsaPss.MdTable
import VerifiedGarbage.Proof.Rsa.X86_64.SaveArgsLocal

/-! # RSASSA-PSS with tables on x86-64: the contracts in the frame that copies the stack arguments

The pre- and postcondition and leakage of each function read the memory on
entry only within its buffers and tables (`SaveArgsFactsT`). -/

@[expose] public section

namespace VG.Proof.RsaPss.X86_64.SaveArgsFacts

open VG VG.X86_64 VG.X86_64.Scrub VG.Proof.Rsa.X86_64.SaveArgsLocal

theorem verify_uniform (T : List FnTable) : ∃ (pre : Curry (Spec.RsaPss.verifyPrecomputedMdTableSig.words abi.ptrBits) (Mem → Prop))
      (post : Spec.RsaPss.verifyPrecomputedMdTableSig.Post abi.ptrBits)
      (leak : Option (Curry (Spec.RsaPss.verifyPrecomputedMdTableSig.words abi.ptrBits) (Mem → List Nat))),
      (∀ n, Spec.RsaPss.verifyPrecomputedMdTableApi.contract (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]) n =
        Spec.RsaPss.verifyPrecomputedMdTableSig.contract (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]) pre post
          Spec.RsaPss.verifyPrecomputedMdTableApi.writeArgs n leak) ∧
    PreLocalA Spec.RsaPss.verifyPrecomputedMdTableSig pre ∧ PostLocalP Spec.RsaPss.verifyPrecomputedMdTableSig pre post ∧ Sig.LeakLocalLP abi.ptrBits Spec.RsaPss.verifyPrecomputedMdTableSig pre leak := by
  refine ⟨_, _, _, fun n => (rfl : Spec.RsaPss.verifyPrecomputedMdTableContract
    (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]) n = _), ?_, ?_, ?_⟩
  · intro vs m₁ m₂ hl hb hlst h
    match vs, hl with
    | [n, nLen, e, eLen, digest, digestLen, sg, sigLen, saltLen, anySaltLen, scr, scrLen, pre, preLen, hash, mgf1], _ =>
      simp only [Spec.RsaPss.verifyPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.lists, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hlst
      simp only [Spec.RsaPss.verifyPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .int _, .int _, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₁ at h
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .int _, .int _, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have hpb : (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits = 64 := rfl
      simpa only [Spec.RsaPss.digestLenOk, hashAt_of hpb hlst.1] using h
  · intro vs m₁ m₂ m' r hl hp hb hlst h
    match vs, hl with
    | [n, nLen, e, eLen, digest, digestLen, sg, sigLen, saltLen, anySaltLen, scr, scrLen, pre, preLen, hash, mgf1], _ =>
      simp only [Spec.RsaPss.verifyPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.lists, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hlst
      simp only [Spec.RsaPss.verifyPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .int _, .int _, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₂ at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [.addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .int _, .int _, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₁ m' r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [.addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .int _, .int _, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₂ m' r
      dsimp only [Curry.apply, ArgWord.ofRaw, Spec.RsaPss.digestLenOk] at h hp ⊢
      simp only [toNat_swT] at h hp ⊢
      have hpb : (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits = 64 := rfl
      obtain ⟨H, G, hH, hG, hr⟩ := h
      have hH2 : Spec.MdHashTable.hashAt (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits m₂ hash = some H := by rw [hashAt_of hpb hlst.1]; exact hH
      have hG2 : Spec.MdHashTable.hashAt (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits m₂ mgf1 = some G := by rw [hashAt_of hpb hlst.2]; exact hG
      obtain ⟨-, -, -, e1, -, -, hd⟩ := hp
      rw [e1, hd H hH2] at hb
      refine ⟨H, G, hH2, hG2, ?_⟩
      simp only [bytesAt_of hb.1, bytesAt_of hb.2.1, bytesAt_of hb.2.2.1, bytesAt_of hb.2.2.2.1, wordsAt_of hb.2.2.2.2.2]
      exact hr
  · refine Sig.LeakLocalL.toP ?_
    intro vs m₁ m₂ hl hb _
    match vs, hl with
    | [n, nLen, e, eLen, digest, digestLen, sg, sigLen, saltLen, anySaltLen, scr, scrLen, pre, preLen, hash, mgf1], _ =>
      simp only [Spec.RsaPss.verifyPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → List Nat)
        [.addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .int _, .int _, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₁ = @Curry.apply (Mem → List Nat)
        [.addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .int _, .int _, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      simp only [toNat_swT]
      simp only [bytesAt_of hb.1, bytesAt_of hb.2.1, wordsAt_of hb.2.2.2.2.2]

theorem sign_uniform (T : List FnTable) : ∃ (pre : Curry (Spec.RsaPss.signPrecomputedMdTableSig.words abi.ptrBits) (Mem → Prop))
      (post : Spec.RsaPss.signPrecomputedMdTableSig.Post abi.ptrBits)
      (leak : Option (Curry (Spec.RsaPss.signPrecomputedMdTableSig.words abi.ptrBits) (Mem → List Nat))),
      (∀ n, Spec.RsaPss.signPrecomputedMdTableApi.contract (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]) n =
        Spec.RsaPss.signPrecomputedMdTableSig.contract (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]) pre post
          Spec.RsaPss.signPrecomputedMdTableApi.writeArgs n leak) ∧
    PreLocalA Spec.RsaPss.signPrecomputedMdTableSig pre ∧ PostLocalP Spec.RsaPss.signPrecomputedMdTableSig pre post ∧ Sig.LeakLocalLP abi.ptrBits Spec.RsaPss.signPrecomputedMdTableSig pre leak := by
  refine ⟨_, _, _, fun n => (rfl : Spec.RsaPss.signPrecomputedMdTableContract
    (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]) n = _), ?_, ?_, ?_⟩
  · intro vs m₁ m₂ hl hb hlst h
    match vs, hl with
    | [out, outLen, n, nLen, e, eLen, p, pLen, q, qLen, dp, dpLen, dq, dqLen, qinv, qinvLen, digest, digestLen, salt, saltLen, scr, scrLen, hash, mgf1, pre, preLen], _ =>
      simp only [Spec.RsaPss.signPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.lists, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hlst
      simp only [Spec.RsaPss.signPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₁ at h
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      have hpb : (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits = 64 := rfl
      simpa only [Spec.RsaPss.digestLenOk, toNat_swT, hashAt_of hpb hlst.1, bytesAt_of hb.2.1, bytesAt_of hb.2.2.2.1,
        bytesAt_of hb.2.2.2.2.1, wordsAt_of hb.2.2.2.2.2.2.2.2.2.2.2] using h
  · intro vs m₁ m₂ m' r hl hp hb hlst h
    match vs, hl with
    | [out, outLen, n, nLen, e, eLen, p, pLen, q, qLen, dp, dpLen, dq, dqLen, qinv, qinvLen, digest, digestLen, salt, saltLen, scr, scrLen, hash, mgf1, pre, preLen], _ =>
      simp only [Spec.RsaPss.signPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.lists, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hlst
      simp only [Spec.RsaPss.signPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₂ at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [.addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₁ m' r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [.addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₂ m' r
      dsimp only [Curry.apply, ArgWord.ofRaw, Spec.RsaPss.digestLenOk] at h hp ⊢
      simp only [toNat_swT] at h hp ⊢
      have hpb : (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits = 64 := rfl
      obtain ⟨H, G, hH, hG, hr⟩ := h
      have hH2 : Spec.MdHashTable.hashAt (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits m₂ hash = some H := by rw [hashAt_of hpb hlst.1]; exact hH
      have hG2 : Spec.MdHashTable.hashAt (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits m₂ mgf1 = some G := by rw [hashAt_of hpb hlst.2]; exact hG
      obtain ⟨-, -, -, -, -, -, -, -, e1, e2, e3, -, -, -, hd⟩ := hp
      rw [e1, e2, e3, hd H hH2] at hb
      refine ⟨H, G, hH2, hG2, ?_⟩
      simp only [bytesAt_of hb.2.1, bytesAt_of hb.2.2.1, bytesAt_of hb.2.2.2.1, bytesAt_of hb.2.2.2.2.1, bytesAt_of hb.2.2.2.2.2.1,
        bytesAt_of hb.2.2.2.2.2.2.1, bytesAt_of hb.2.2.2.2.2.2.2.1, bytesAt_of hb.2.2.2.2.2.2.2.2.1, bytesAt_of hb.2.2.2.2.2.2.2.2.2.1]
      exact hr
  · intro vs m₁ m₂ hl hp hb _
    match vs, hl with
    | [out, outLen, n, nLen, e, eLen, p, pLen, q, qLen, dp, dpLen, dq, dqLen, qinv, qinvLen, digest, digestLen, salt, saltLen, scr, scrLen, hash, mgf1, pre, preLen], _ =>
      simp only [Spec.RsaPss.signPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      change @Curry.apply (Mem → Prop)
        [.addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₁ at hp
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp
      simp only [toNat_swT] at hp
      change @Curry.apply (Mem → List Nat)
        [.addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₁ = @Curry.apply (Mem → List Nat)
        [.addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits, .addr, .addr, .addr, .int (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", T), ("mgf1", T)]).ptrBits] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      simp only [toNat_swT]
      have hk : Spec.Rsa.precomputedWords nLen.toNat ≤ preLen.toNat := by
        rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.1]; unfold Spec.Rsa.privatePrecomputedWords; omega
      simp only [bytesAt_of hb.2.1, bytesAt_of hb.2.2.1, leak_of hk hb.2.2.2.2.2.2.2.2.2.2.2]

end VG.Proof.RsaPss.X86_64.SaveArgsFacts
