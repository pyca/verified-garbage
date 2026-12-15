module

public import VerifiedGarbage.Proof.Framework.X86_64.SaveArgsTables
public import VerifiedGarbage.Spec.RsaOaep.MdTables
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem

/-! # RSAES-OAEP with tables on x86-64: the contracts in the frame that copies the stack arguments

The pre- and postcondition and leakage of each function read the memory on
entry only within its buffers and tables (`SaveArgsFactsT`). -/

@[expose] public section

namespace VG.Proof.RsaOaep.X86_64.SaveArgsFacts

open VG VG.X86_64 VG.X86_64.Scrub

theorem toNat_sw0 (x : BitVec 64) : (x.setWidth abi.ptrBits).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, ScrubAbi.plain.ptrBits]
  exact Nat.mod_eq_of_lt x.isLt

theorem containsR {o : Addr} {k N : Nat} (hk : k < N) : Region.Contains ⟨o, N⟩ (o + BitVec.ofNat 64 k) 1 := by
  simp only [Region.Contains]
  rw [BitVec.add_comm o, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  have := Nat.mod_le k (2 ^ 64)
  omega

/-- The `n` octets at `o` read the memory only within `⟨o, n * 1⟩`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n : Nat}
    (h : ∀ a, Region.Contains ⟨o, n * 1⟩ a 1 → m₁ a = m₂ a) :
    Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (containsR (by omega))).symm

/-- The `n` words at `o` read the memory only within `⟨o, n * 8⟩`. -/
theorem wordsAt_of {m₁ m₂ : Mem} {o : Addr} {n : Nat}
    (h : ∀ a, Region.Contains ⟨o, n * 8⟩ a 1 → m₁ a = m₂ a) :
    Spec.Rsa.wordsAt m₂ o n = Spec.Rsa.wordsAt m₁ o n :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have := List.mem_range.mp hi
    rw [Offset.add_add]
    exact (h _ (containsR (by omega))).symm

/-- The hash function a table names reads the memory only within the table. -/
theorem hashAt_of {pb : Nat} {m₁ m₂ : Mem} {p : Addr} (hpb : pb = 64)
    (h : ∀ a, (Sig.tableRegion abi.ptrBits p Spec.MdHashTable.wordCount).Contains a 1 → m₁ a = m₂ a) :
    Spec.MdHashTable.hashAt pb m₂ p = Spec.MdHashTable.hashAt pb m₁ p := by
  subst hpb
  unfold Spec.MdHashTable.hashAt
  rw [Mem.readW_congr (m := m₂) (m' := m₁) fun j hj => (h _ (contains_tab (by decide) (by omega))).symm]

/-- Tables of the hash functions fit the parameters `hash` and `mgf1`. -/
theorem mdTablesFit (sig : Sig) (h1 : sig.params.lookup "hash" = some Spec.MdHashTable.param)
    (h2 : sig.params.lookup "mgf1" = some Spec.MdHashTable.param) {T : List FnTable}
    (hT : ∀ X ∈ T, X.fns.length + X.data.length ≤ Spec.MdHashTable.wordCount) :
    tablesFit sig [("hash", T), ("mgf1", T)] = true := by
  have hall : T.all (fun X => decide (X.fns.length + X.data.length ≤ Spec.MdHashTable.wordCount)) = true :=
    List.all_eq_true.mpr fun X hX => decide_eq_true (hT X hX)
  simp only [tablesFit, List.all_cons, List.all_nil, h1, h2, Spec.MdHashTable.param, hall, Bool.and_self]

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

/-- `PrivatePrecomputedLeak` reads the memory only within `pre`'s words. -/
theorem leak_of {m₁ m₂ : Mem} {o : Addr} {nLen k : Nat} (hk : Spec.Rsa.precomputedWords nLen ≤ k)
    (h : ∀ a, Region.Contains ⟨o, k * 8⟩ a 1 → m₁ a = m₂ a) :
    Spec.Rsa.privatePrecomputedLeak m₂ o nLen = Spec.Rsa.privatePrecomputedLeak m₁ o nLen := by
  unfold Spec.Rsa.privatePrecomputedLeak
  rw [wordsAt_of (n := Spec.Rsa.precomputedWords nLen) fun a ha => h a (by
    simp only [Region.Contains] at ha ⊢; omega)]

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
