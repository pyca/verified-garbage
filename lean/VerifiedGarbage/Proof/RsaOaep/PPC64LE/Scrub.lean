module

public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Impl.RsaOaep.PPC64LE.Fn
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgs
import VerifiedGarbage.Proof.RsaOaep.Local
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Rsa.PPC64LE.Scrub
public import VerifiedGarbage.Spec.RsaOaep.MdTables
public import VerifiedGarbage.Proof.RsaOaep.PPC64LE.Inst
public import VerifiedGarbage.Proof.RsaPss.PPC64LE.Verified
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.HashTable.First

/-!
# RSAES-OAEP on PPC64LE, without secret residue

`vg_rsa_oaep_encrypt_precomputed` and `vg_rsa_oaep_decrypt_precomputed`,
each as emitted (`Impl/RsaOaep/PPC64LE/Fn.lean`), followed by its cleanup
(`Impl.Scrub.PPC64LE.scrubAll`, `PPC64LE.Scrub.verifiedScrubbedAll`), which clears
the volatile registers each may write and zeroes the stack their frames used. Each is generic over the hash functions its tables hold,
which it calls indirectly: those are the tables' functions, whose addresses
two runs agree on (`PPC64LE.Scrub.tablesCall`). Their postconditions read
the memory on return only within `out` (and decryption's `msg_len`), given
that `out` holds `n_len` bytes, as on AArch64
(`Proof/RsaOaep/AArch64/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub VG.Proof.Rsa.PPC64LE.Scrub
open VG.Proof.MdHashTable.PPC64LE (mvars tables fns3)
open VG.Proof.RsaOaep.PPC64LE (OK enc_ok decP_ok)

/-! ## Postconditions -/

theorem writtenDecrypt_of {m₁ m₂ : Mem} {o l : Addr} {n : Nat} {r : BitVec 32} {v : Spec.Rsa.Outcome}
    (e : Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n) (el : m₂.readW l 64 = m₁.readW l 64)
    (h : Spec.RsaOaep.writtenDecrypt m₁ o l n r v) : Spec.RsaOaep.writtenDecrypt m₂ o l n r v := by
  cases v <;> simpa only [Spec.RsaOaep.writtenDecrypt, e, el] using h

theorem encryptOut (ts : List FnTable) (stack : Nat) :
    PostOut (Spec.RsaOaep.encryptMdTablesContract
        (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", ts), ("mgf1", ts)]) stack)
      (Spec.RsaOaep.encryptMdTablesSig.retBits 64) :=
  postOut_of_local_pre (leak := some _) (ScrubAbi.plain.tables _ _) fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 18) ?_
      intro out outLen _ nLen _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hb h
      simp only [Spec.RsaOaep.encryptMdTablesSig, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      have hol : (outLen.setWidth 64).toNat = (nLen.setWidth 64).toNat := hp.2.1
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at hol
      have e' : Spec.Rsa.bytesAt m₂ out (nLen.setWidth 64).toNat =
          Spec.Rsa.bytesAt m₁ out (nLen.setWidth 64).toNat :=
        e _ (by rw [BitVec.setWidth_eq]; exact hol.symm)
      exact fun H G h1 h2 h3 => written_of e' (h H G h1 h2 h3)

theorem decryptOut (ts : List FnTable) (stack : Nat) :
    PostOut (Spec.RsaOaep.decryptPrecomputedMdTablesContract
        (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", ts), ("mgf1", ts)]) stack)
      (Spec.RsaOaep.decryptPrecomputedMdTablesSig.retBits 64) :=
  postOut_of_local_pre (leak := some _) (ScrubAbi.plain.tables _ _) fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 27) ?_
      intro out outLen ml _ nLen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hb h
      simp only [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, List.cons_append,
        List.nil_append, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size] at hb
      change @Curry.apply (Mem → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      have e : ∀ X, X = outLen.toNat → Spec.Rsa.bytesAt m₂ out X = Spec.Rsa.bytesAt m₁ out X :=
        fun X hX => hX ▸ bytesAt_of hb.1
      have hol : (outLen.setWidth 64).toNat = (nLen.setWidth 64).toNat := hp.2.1
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq] at hol
      have e' : Spec.Rsa.bytesAt m₂ out (nLen.setWidth 64).toNat =
          Spec.Rsa.bytesAt m₁ out (nLen.setWidth 64).toNat :=
        e _ (by rw [BitVec.setWidth_eq]; exact hol.symm)
      have el : m₂.readW ml 64 = m₁.readW ml 64 := Mem.readW_congr fun t ht => by
        have := hb.2.1 (ml + BitVec.ofNat 64 t) (contains_of (by simp only [Nat.reduceDiv] at ht; omega))
        exact this.symm
      exact fun H G h1 h2 => writtenDecrypt_of e' el (h H G h1 h2)

/-! ## The functions as emitted -/

/-- The hash functions' functions of the same name have the same code. -/
theorem mvars_coh : MdHashTable.PPC64LE.Coh mvars := fun w hw w' hw' =>
  ⟨Proof.HashTable.coh_of_first mvars (·.H.initN) (·.H.initC) (by kernel_rfl) w hw w' hw',
    Proof.HashTable.coh_of_first mvars (·.H.updN) (·.H.updC) (by kernel_rfl) w hw w' hw',
    Proof.HashTable.coh_of_first mvars (·.H.finN) (·.H.finC) (by kernel_rfl) w hw w' hw',
    Proof.HashTable.coh_of_first mvars (·.F.cn) (·.F.cc) (by kernel_rfl) w hw w' hw',
    Proof.HashTable.coh_of_first mvars MdHashTable.PPC64LE.digName
      (Impl.MdHashTable.PPC64LE.digest ·.F.P) (by kernel_rfl) w hw w' hw'⟩

/-- The hash functions whose tables the functions take are coherent: their
functions of the same name have the same code, there is one, and not too many
names. -/
theorem mvars_ok : OK mvars := ⟨mvars_coh, of_decide_eq_true (by kernel_rfl)⟩

/-- A state meeting decryption's contract with the stack of the function in its frame (`framedArgs`). -/
theorem decP_sat_framed {vs : List Proof.MdHashTable.PPC64LE.MVar} {w : Proof.MdHashTable.PPC64LE.MVar} (hw : w ∈ vs)
    (hl : (Proof.MdHashTable.PPC64LE.names vs).length < 2 ^ 32) :
    ∃ s, (Spec.RsaOaep.decryptPrecomputedMdTablesContract
      (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", tables vs), ("mgf1", tables vs)])
        4104).pre s :=
  ⟨_, pre_stack_grow (Proof.RsaOaep.PPC64LE.Dec.decP_pre hw hl) ⟨by decide, show 4104 ≤ Proof.RsaOaep.PPC64LE.Dec.decSatStateP.sp.toNat by decide⟩
    (show (Proof.RsaOaep.PPC64LE.Dec.decSatStateP.rd ++ Proof.RsaOaep.PPC64LE.Dec.decSatStateP.wr).all
      (Region.sep ⟨Proof.RsaOaep.PPC64LE.Dec.decSatStateP.sp - BitVec.ofNat 64 4104, 4104⟩) = true by decide)
    (show (Proof.RsaOaep.PPC64LE.Dec.decSatStateP.rd ++ Proof.RsaOaep.PPC64LE.Dec.decSatStateP.wr).all
      (Region.sep ⟨Proof.RsaOaep.PPC64LE.Dec.decSatStateP.sp + 16, 8⟩) = true by decide)⟩

/-- Encryption's witness's regions lie apart from the 536 bytes below its stack pointer and from
the doubleword 16 bytes above it. -/
theorem encSat_sep : ∀ D ∈ Impl.RsaOaep.PPC64LE.lens,
    ((Proof.RsaOaep.PPC64LE.encSatState D).rd ++ (Proof.RsaOaep.PPC64LE.encSatState D).wr).all
        (Region.sep ⟨(Proof.RsaOaep.PPC64LE.encSatState D).sp - BitVec.ofNat 64 536, 536⟩) = true ∧
      ((Proof.RsaOaep.PPC64LE.encSatState D).rd ++ (Proof.RsaOaep.PPC64LE.encSatState D).wr).all
        (Region.sep ⟨(Proof.RsaOaep.PPC64LE.encSatState D).sp + 16, 8⟩) = true := by
  decide

/-- A state meeting encryption's contract with the stack of the function in its frame (`framedArgs`). -/
theorem enc_sat_framed {vs : List Proof.MdHashTable.PPC64LE.MVar} {w : Proof.MdHashTable.PPC64LE.MVar} (hw : w ∈ vs)
    (hl : (Proof.MdHashTable.PPC64LE.names vs).length < 2 ^ 32) :
    ∃ s, (Spec.RsaOaep.encryptMdTablesContract
      (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", tables vs), ("mgf1", tables vs)]) 536).pre s :=
  ⟨_, pre_stack_grow (Proof.RsaOaep.PPC64LE.enc_pre hw hl) ⟨by decide, show 536 ≤ (0x10000 : BitVec 64).toNat by decide⟩
    (encSat_sep _ (w.l.len ▸ w.l.lens_mem)).1 (encSat_sep _ (w.l.len ▸ w.l.lens_mem)).2⟩

/-- `vg_rsa_oaep_decrypt_precomputed` as emitted (`Impl.RsaOaep.PPC64LE.Fn.decryptP`),
with the tables of every hash function, meets its contract in constant time
and returns without secret residue. -/
theorem decryptP_scrubbed :
    VerifiedScrubbed PPC64LE.target (Impl.RsaOaep.PPC64LE.Fn.decryptP (fns3 mvars))
      (Spec.RsaOaep.decryptPrecomputedMdTablesContract
        (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", tables mvars), ("mgf1", tables mvars)])
        4104) 32 :=
  (fun hs => framedArgsScrubbedAll (Proof.RsaOaep.decryptPrecomputedMdTables_local _)
    (verifiedScrubbedAll (api := Spec.RsaOaep.decryptPrecomputedMdTablesApi) {
        tables := [("hash", tables mvars), ("mgf1", tables mvars)]
        code := Impl.RsaOaep.PPC64LE.Dec.decryptP (fns3 mvars)
        verified := decP_ok mvars mvars_ok }
      3792 .all
      (decryptOut _ _) hs)
    hs (let ⟨_, hw⟩ := mvars_ok.mem; decP_sat_framed hw mvars_ok.2.1) (ht := by lit_decide))
    (by dsimp only; lit_decide)

/-- `vg_rsa_oaep_encrypt_precomputed` as emitted (`Impl.RsaOaep.PPC64LE.Fn.encrypt`),
with the tables of every hash function, meets its contract in constant time
and returns without secret residue. -/
theorem encrypt_scrubbed :
    VerifiedScrubbed PPC64LE.target (Impl.RsaOaep.PPC64LE.Fn.encrypt (fns3 mvars))
      (Spec.RsaOaep.encryptMdTablesContract
        (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", tables mvars), ("mgf1", tables mvars)]) 536) 32 :=
  (fun hs => framedArgsScrubbedAll (Proof.RsaOaep.encryptMdTables_local _)
    (verifiedScrubbedAll (api := Spec.RsaOaep.encryptMdTablesApi) {
        tables := [("hash", tables mvars), ("mgf1", tables mvars)]
        code := Impl.RsaOaep.PPC64LE.encrypt (fns3 mvars)
        verified := enc_ok mvars mvars_ok }
      304 .all
      (encryptOut _ _) hs)
    hs (let ⟨_, hw⟩ := mvars_ok.mem; enc_sat_framed hw mvars_ok.2.1) (ht := by lit_decide))
    (by dsimp only; lit_decide)

end VG.Proof.RsaOaep.PPC64LE.Scrub
