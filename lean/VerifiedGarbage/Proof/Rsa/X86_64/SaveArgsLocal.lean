module

public import VerifiedGarbage.Proof.Framework.X86_64.SaveArgsTables
public import VerifiedGarbage.Spec.MdHashTable
public import VerifiedGarbage.Spec.Rsa.PrivatePrecompute
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem

/-! # RSA with tables on x86-64: what reads the memory where

The octets, words and hash functions the contracts of the RSA functions with
tables of hash functions read, and where in memory they read it: the
lemmas their `SaveArgsFactsT` are proven with. -/

@[expose] public section

namespace VG.Proof.Rsa.X86_64.SaveArgsLocal

open VG VG.X86_64 VG.X86_64.Scrub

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

/-- `PrivatePrecomputedLeak` reads the memory only within `pre`'s words. -/
theorem leak_of {m₁ m₂ : Mem} {o : Addr} {nLen k : Nat} (hk : Spec.Rsa.precomputedWords nLen ≤ k)
    (h : ∀ a, Region.Contains ⟨o, k * 8⟩ a 1 → m₁ a = m₂ a) :
    Spec.Rsa.privatePrecomputedLeak m₂ o nLen = Spec.Rsa.privatePrecomputedLeak m₁ o nLen := by
  unfold Spec.Rsa.privatePrecomputedLeak
  rw [wordsAt_of (n := Spec.Rsa.precomputedWords nLen) fun a ha => h a (by
    simp only [Region.Contains] at ha ⊢; omega)]

end VG.Proof.Rsa.X86_64.SaveArgsLocal
