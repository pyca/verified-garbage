module

public import VerifiedGarbage.Spec.RsaOaep.MdTables
public import VerifiedGarbage.Proof.Framework.AArch64.SideFillT
public import VerifiedGarbage.Impl.RsaOaep.AArch64.Fn
public import VerifiedGarbage.Proof.RsaPkcs1Sig.AArch64.Callees
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.RsaOaep.Local
public import VerifiedGarbage.Proof.RsaOaep.AArch64.Inst
public import VerifiedGarbage.Proof.HashTable.AArch64
public import VerifiedGarbage.Proof.Variants.RsaPrivateCrt.AArch64
public import VerifiedGarbage.Proof.Variants.RsaPublicPrecomputed.AArch64
public import VerifiedGarbage.Proof.Variants.MdHash.AArch64
public import VerifiedGarbage.Proof.MdHashTable.AArch64.Up
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MdHashTable.AArch64.Tables
import VerifiedGarbage.Proof.Ffdh.AArch64.Scrub
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.HashTable.First

/-!
# RSAES-OAEP on AArch64, without secret residue

The postconditions of `vg_rsa_oaep_encrypt_precomputed` and
`vg_rsa_oaep_decrypt_precomputed` read the memory on return only within
`out` (and decryption's `msg_len`), given that `out` holds `n_len` bytes
(`Scrub.ScrubAllOk`, as x86-64's `Proof/RsaOaep/X86_64/Scrub.lean` proves
them). Each function as emitted (`Impl.RsaOaep.AArch64.Fn`), with the tables
of the hash functions, which it calls indirectly, and any implementation of
the RSA operation, returns with every register it may write cleared and its
whole stack zeroed (`decryptP_scrubbed`, `encrypt_scrubbed`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.AArch64.Scrub

open VG.AArch64 VG.AArch64.Scrub VG.Proof.Ffdh.AArch64.Scrub
open VG.Proof.Pbkdf2.Md.AArch64 (MdHash)
open VG.Proof.MdHashTable.AArch64 (tables)

theorem writtenDecrypt_of {m₁ m₂ : Mem} {o l : Addr} {n : Nat} {r : BitVec 32} {v : Spec.Rsa.Outcome}
    (e : Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n) (el : m₂.readW l 64 = m₁.readW l 64)
    (h : Spec.RsaOaep.writtenDecrypt m₁ o l n r v) : Spec.RsaOaep.writtenDecrypt m₂ o l n r v := by
  cases v <;> simpa only [Spec.RsaOaep.writtenDecrypt, e, el] using h

theorem encryptOk (vs : List MdHash) (stack : Nat) :
    ScrubAllOk (Spec.RsaOaep.encryptMdTablesContract
        (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", tables vs), ("mgf1", tables vs)]) stack)
      stack (Spec.RsaOaep.encryptMdTablesSig.retBits abi.ptrBits) :=
  scrubAllOk_tables (scrubAllOk_args_pre_any (sig := Spec.RsaOaep.encryptMdTablesSig) fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 18) ?_
      intro out outLen _ nLen _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hb h
      simp only [Spec.RsaOaep.encryptMdTablesSig, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec (Spec.RsaOaep.encryptMdTablesSig.retBits abi.ptrBits) → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.RsaOaep.encryptMdTablesSig.retBits abi.ptrBits) → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      have hol : (outLen.setWidth 64).toNat = (nLen.setWidth 64).toNat := hp.2.1
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at hol
      have e' : Spec.Rsa.bytesAt m₂ out (nLen.setWidth 64).toNat = Spec.Rsa.bytesAt m₁ out (nLen.setWidth 64).toNat :=
        e _ (by rw [BitVec.setWidth_eq]; exact hol.symm)
      exact fun H G h1 h2 h3 => written_of e' (h H G h1 h2 h3))

theorem decryptOk (vs : List MdHash) (stack : Nat) :
    ScrubAllOk (Spec.RsaOaep.decryptPrecomputedMdTablesContract
        (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", tables vs), ("mgf1", tables vs)]) stack)
      stack (Spec.RsaOaep.decryptPrecomputedMdTablesSig.retBits abi.ptrBits) :=
  scrubAllOk_tables (scrubAllOk_args_pre_any (sig := Spec.RsaOaep.decryptPrecomputedMdTablesSig) fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 27) ?_
      intro out outLen ml _ nLen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hb h
      simp only [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, List.cons_append,
        List.nil_append, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec (Spec.RsaOaep.decryptPrecomputedMdTablesSig.retBits abi.ptrBits) → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec (Spec.RsaOaep.decryptPrecomputedMdTablesSig.retBits abi.ptrBits) → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      have hol : (outLen.setWidth 64).toNat = (nLen.setWidth 64).toNat := hp.2.1
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at hol
      have e' : Spec.Rsa.bytesAt m₂ out (nLen.setWidth 64).toNat = Spec.Rsa.bytesAt m₁ out (nLen.setWidth 64).toNat :=
        e _ (by rw [BitVec.setWidth_eq]; exact hol.symm)
      have el : m₂.readW ml 64 = m₁.readW ml 64 := Mem.readW_congr fun t ht => by
        have := hb.2.1 (ml + BitVec.ofNat 64 t) (contains_of (by simp only [Nat.reduceDiv] at ht; omega))
        exact this.symm
      exact fun H G h1 h2 => writtenDecrypt_of e' el (h H G h1 h2))

/-! ## The functions, as emitted

`vg_rsa_oaep_decrypt_precomputed` and `vg_rsa_oaep_encrypt_precomputed` with
their cleanup (`Impl.RsaOaep.AArch64.Fn`), with the tables of every hash
function and any implementation of the RSA operation they call. What the
cleanup needs of the code is evaluated once, with nothing in the place of
the RSA operation, and the implementation's is its record's. -/

open VG.Proof.Variants.MdHash.AArch64 (variants hashes)
open VG.Proof.RsaPkcs1Sig.AArch64 (privP_side privP_depth)

/-- The registrations' hash functions of the same name have the same code. -/
theorem variants_coh : HashTable.AArch64.Coh variants := fun w hw w' hw' =>
  ⟨Proof.HashTable.coh_of_first variants (·.H.initN) (·.H.initC) (by kernel_rfl) w hw w' hw',
    Proof.HashTable.coh_of_first variants (·.H.updN) (·.H.updC) (by kernel_rfl) w hw w' hw',
    Proof.HashTable.coh_of_first variants (·.H.finN) (·.H.finC) (by kernel_rfl) w hw w' hw'⟩

/-- The hash functions the registrations give meet what the functions need
of them. -/
theorem variants_ok : OK variants := ⟨variants_coh, of_decide_eq_true (by kernel_rfl)⟩

theorem fnsOf_hashes : Proof.HashTable.AArch64.fnsOf variants = Impl.RsaOaep.AArch64.Fn.fnsOf hashes := by
  kernel_rfl

open Proof.MdHashTable.AArch64 (names MdUp variants_mdUp)
open Proof.HashTable.AArch64 (stubFns fns_up mem_tableFns)

/-- Decryption's code is its code over stubs, with the tables' functions and
the RSA operation's code in their places. -/
theorem decrypt_tfill {vs : List MdHash} (hv : ∀ w ∈ vs, MdUp w) (c : Proof.Rsa.AArch64.CrtImpl) :
    TFill 1 (names vs) (Code.fill2 (.call c.privPName c.privP) (.block [])
        (Impl.RsaOaep.AArch64.decryptP stubFns "" (.block [])))
      (Impl.RsaOaep.AArch64.decryptP (Proof.HashTable.AArch64.fnsOf vs) c.privPName c.privP) := by
  rw [show Code.fill2 (.call c.privPName c.privP) (.block []) (Impl.RsaOaep.AArch64.decryptP stubFns "" (.block [])) =
    Impl.RsaOaep.AArch64.decryptP stubFns c.privPName c.privP from by kernel_rfl]
  obtain ⟨h1, h2, h3⟩ := fns_up hv
  have hc : inames c.privP = [] := inames_of_noIcall (noIcall_of_sideAll (privP_side c))
  unfold Impl.RsaOaep.AArch64.decryptP
  tfill_calls

theorem encrypt_tfill {vs : List MdHash} (hv : ∀ w ∈ vs, MdUp w) (c : Proof.Rsa.AArch64.PublicImpl) :
    TFill 1 (names vs) (Code.fill2 (.call c.name c.code) (.block [])
        (Impl.RsaOaep.AArch64.Precomputed.encrypt stubFns "" (.block [])))
      (Impl.RsaOaep.AArch64.Precomputed.encrypt (Proof.HashTable.AArch64.fnsOf vs) c.name c.code) := by
  rw [show Code.fill2 (.call c.name c.code) (.block [])
      (Impl.RsaOaep.AArch64.Precomputed.encrypt stubFns "" (.block [])) =
    Impl.RsaOaep.AArch64.Precomputed.encrypt stubFns c.name c.code from by kernel_rfl]
  obtain ⟨h1, h2, h3⟩ := fns_up hv
  have hc : inames c.code = [] := inames_of_noIcall (noIcall_of_sideAll c.side)
  unfold Impl.RsaOaep.AArch64.Precomputed.encrypt
  tfill_calls

/-- `vg_rsa_oaep_decrypt_precomputed` as emitted, cleanup included. -/
theorem decryptP_scrubbed (c : Proof.Rsa.AArch64.CrtImpl) :
    VerifiedScrubbed target (Impl.RsaOaep.AArch64.Fn.decryptP hashes c.toCrt)
      (Spec.RsaOaep.decryptPrecomputedMdTablesContract
        (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", tables variants), ("mgf1", tables variants)])
        (3536 + 16 * 3)) 32 := by
  have hf := decrypt_tfill variants_mdUp c
  rw [fnsOf_hashes] at hf
  obtain ⟨hdit, ht, hd⟩ := table_depth_of_tfill (d := 221) hf (fun _ h => mem_tableFns h) (privP_side c) (privP_depth c)
    (by kernel_rfl) (Nat.le_of_ble_eq_true (by kernel_rfl))
  have hv := decP_ok variants variants_ok c
  rw [fnsOf_hashes] at hv
  replace hd := Nat.le_trans (Nat.mul_le_mul_left 16 hd) (by decide : 16 * _ ≤ 3536)
  exact recordedT (d := 3) .abi (Proof.RsaOaep.decryptPrecomputedMdTables_local _) (verifiedScrubbedOfTC (W := 3536) hv (decryptOk _ _) (by decide)
    hd hdit (fun _ _ h => contract_pub h) ht (.inr (.inl rfl)))
    (recordable_scrubOfTC hd hdit ht) (by kernel_rfl) (let ⟨_, hw⟩ := variants_ok.mem; decP_sat hw variants_ok.2.1)

/-- `vg_rsa_oaep_encrypt_precomputed` as emitted, cleanup included. -/
theorem encrypt_scrubbed (c : Proof.Rsa.AArch64.PublicImpl) :
    VerifiedScrubbed target (Impl.RsaOaep.AArch64.Fn.encrypt hashes c.name c.code)
      (Spec.RsaOaep.encryptMdTablesContract
        (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", tables variants), ("mgf1", tables variants)])
        (304 + 16 * 1)) 32 := by
  have hf := encrypt_tfill variants_mdUp c
  rw [fnsOf_hashes] at hf
  obtain ⟨hdit, ht, hd⟩ := table_depth_of_tfill (a := .call c.name c.code) (da := 0) (d := 19) hf
    (fun _ h => mem_tableFns h) c.side (Nat.le_of_eq c.depth) (by kernel_rfl) (Nat.le_of_ble_eq_true (by kernel_rfl))
  have hv := enc_ok variants variants_ok c
  rw [fnsOf_hashes] at hv
  replace hd := Nat.le_trans (Nat.mul_le_mul_left 16 hd) (by decide : 16 * _ ≤ 304)
  exact recordedT (d := 1) .abi (Proof.RsaOaep.encryptMdTables_local _) (verifiedScrubbedOfTC (W := 304) hv (encryptOk _ _) (by decide)
    hd hdit (fun _ _ h => contract_pub h) ht (.inr (.inl rfl)))
    (recordable_scrubOfTC hd hdit ht) (by kernel_rfl) (let ⟨_, hw⟩ := variants_ok.mem; enc_sat hw variants_ok.2.1)

end VG.Proof.RsaOaep.AArch64.Scrub
