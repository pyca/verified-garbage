module

public import VerifiedGarbage.Impl.RsaOaep.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.SigWrap
public import VerifiedGarbage.Proof.Framework.Arm.StackRoom
public import VerifiedGarbage.Proof.Rsa.Arm.PublicOfCrt
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubCode
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubOut
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubSlot
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubTab
public import VerifiedGarbage.Proof.RsaOaep.Arm.Inst
public import VerifiedGarbage.Proof.RsaOaep.Local
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.RsaPkcs1Sig.Arm.Slot
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# RSAES-OAEP on ARMv7, as emitted

`Impl.RsaOaep.Arm.Fn` has each function with its cleanup; `Fn` below has
the theorem of each, for any implementation of the private CRT's interface
and the hash functions of any tables (`vs`) of which `OK` holds: it meets
its contract in constant time and returns without secret residue
(`VerifiedScrubbed`), which is what its registration binds
(`Arm.Scrub.verifiedScrubbedAll`).

Each calls the hash functions of its tables indirectly, which the cleanup
accepts (`scrubSideF`'s `tablesCall`). What it needs of the code
(`CodeOkT`, `Proof/Rsa/Arm/ScrubTab.lean`: its frames within the stack it
zeroes, its indirect calls only of the tables' functions) is proven once,
for code whose hash functions and RSA operation are variables
(`code_okT`), from what each hash function states of its own code
(`PssHash.scrub`, `HashTable.Arm.fnsOf_scrub`) and each CRT implementation
of its own (`CrtImpl.pdOk`, `privCodeP_ok`): no hash function's code is
evaluated. Each is a wrapper around a body shared by every RSA operation,
which it calls by its address (`CodeOkT.sigWrap`, the call by
`CodeOkT.callSlot`), so its contract makes that address public
(`Arm.Scrub.verifiedScrubbedAllFns`); the wrapper's correctness needs its
contract to read memory only within its buffers and tables (`eLocal_ok`,
`local_ok`).
Their postconditions read the memory on return only within `out` and
decryption's `msg_len`, as on PPC64LE (`Proof/RsaOaep/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.Arm.Scrub

open VG.Arm VG.Arm.Scrub VG.Proof.Rsa.Arm.Scrub
open VG.Proof.Rsa.Arm (CrtImpl privNameP privCodeP pdOfCrt)
open VG.Proof.HashTable.Arm (TVar tables names fnsOf fnsOf_scrub)

/-! ## Postconditions -/

theorem writtenDecrypt_of {m₁ m₂ : Mem} {o l : Addr} {n : Nat} {r : BitVec 32} {v : Spec.Rsa.Outcome}
    (e : Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n) (el : m₂.readW l 64 = m₁.readW l 64)
    (h : Spec.RsaOaep.writtenDecrypt m₁ o l n r v) : Spec.RsaOaep.writtenDecrypt m₂ o l n r v := by
  cases v <;> simpa only [Spec.RsaOaep.writtenDecrypt, e, el] using h

theorem encryptOut (n : String) (ts : List FnTable) (stack : Nat) :
    PostOut (Spec.RsaOaep.encryptMdTablesContract
        ((abi.withFns [n]).withTables Spec.RsaOaep.encryptMdTablesSig [("hash", ts), ("mgf1", ts)]) stack)
      (Spec.RsaOaep.encryptMdTablesSig.retBits 32) :=
  postOut_of_local_pre (leak := some _) ((ScrubAbi.plain.withFns [n]).tables _ _) fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 18) ?_
      intro out outLen _ nLen _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hb h
      simp only [Spec.RsaOaep.encryptMdTablesSig, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size] at hb
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      have e' := bytesAt_of (n := (nLen.setWidth _).toNat) hb.1
        (by rw [← hp.2.1]; exact toNat_sw_le _ ((ScrubAbi.plain.withFns [n]).tables _ _) outLen)
      exact fun H G h1 h2 h3 => written_of e' (h H G h1 h2 h3)

theorem decryptOut (n : String) (ts : List FnTable) (stack : Nat) :
    PostOut (Spec.RsaOaep.decryptPrecomputedMdTablesContract
        ((abi.withFns [n]).withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", ts), ("mgf1", ts)]) stack)
      (Spec.RsaOaep.decryptPrecomputedMdTablesSig.retBits 32) :=
  postOut_of_local_pre (leak := some _) ((ScrubAbi.plain.withFns [n]).tables _ _) fun vs m m₁ m₂ r hl => by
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
      have e' := bytesAt_of (n := (nLen.setWidth _).toNat) hb.1
        (by rw [← hp.2.1]; exact toNat_sw_le _ ((ScrubAbi.plain.withFns [n]).tables _ _) outLen)
      have el : m₂.readW ml 64 = m₁.readW ml 64 := Mem.readW_congr fun t ht => by
        have := hb.2.1 (ml + BitVec.ofNat 64 t) (contains_of (by simp only [Nat.reduceDiv] at ht; omega))
        exact this.symm
      exact fun H G h1 h2 => writtenDecrypt_of e' el (h H G h1 h2)

/-! ## Decryption's witness, at the wrapper's stack -/

open VG.Proof.RsaOaep.Arm.Dec in
open VG.Proof.HashTable.Arm (withTable held_twL withTable_below tableOf) in
open VG.Proof.HashTable (symsOf32_distinct2) in
theorem decryptSat {vs : List TVar} {w : TVar} (hw : w ∈ vs) (hl : (names vs).length < 2 ^ 24) :
    ∃ s, (Spec.RsaOaep.decryptPrecomputedMdTablesContract
      (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", tables vs), ("mgf1", tables vs)])
      3776).pre s ∧ VG.Arm.Rec.Room 8192 s := by
  refine ⟨withTable satStateP vs w, ?_, show VG.Arm.Rec.Room 8192 satStateP by decide⟩
  obtain hA : ∀ j < 23, (stackArgAddr satStateP j).toNat + 4 ≤ 0x300000 := by decide
  obtain hb : ∀ j < 23, stackArg (withTable satStateP vs w) j = BitVec.ofNat 32 (satArgsP.getD j 0) :=
    fun j hj => (withTable_below _ _ _ (hA j hj)).trans (satP_args j hj)
  obtain e : stackArgAddr (withTable satStateP vs w) 0 = 0x8000 := show stackArgAddr satStateP 0 = _ by decide
  sig_pre [Spec.RsaOaep.decryptPrecomputedMdTablesContract, Spec.RsaOaep.decryptPrecomputedMdTablesSig,
    Spec.RsaOaep.decryptSig, Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns,
    Abi.withTables, Sig.wordIndex, abi, argRegs, reduceClassify, Loc.val]
  simp only [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
    hb 5 (by decide), hb 6 (by decide), hb 7 (by decide), hb 8 (by decide), hb 9 (by decide), hb 10 (by decide),
    hb 11 (by decide), hb 12 (by decide), hb 13 (by decide), hb 14 (by decide), hb 15 (by decide),
    hb 16 (by decide), hb 17 (by decide), hb 18 (by decide), hb 19 (by decide), hb 20 (by decide),
    hb 21 (by decide), hb 22 (by decide), e, satArgsP]
  simp only [String.reduceEq, ↓reduceIte, Option.map_some, Nat.reduceAdd, List.getD_cons_succ,
    List.getD_cons_zero, Option.some.injEq, exists_eq_left']
  sig_pre [Spec.RsaOaep.decryptPrecomputedMdTablesContract, Spec.RsaOaep.decryptPrecomputedMdTablesSig,
    Spec.RsaOaep.decryptSig, Spec.MdHashTable.param, Spec.MdHashTable.wordCount, Spec.MdHashTable.fns,
    Abi.withTables, Sig.wordIndex, abi, argRegs, reduceClassify, Loc.val]
  sig_and_intros
  all_goals first
    | (show Spec.Rsa.privatePrecompute _ _ _ = _; exact satP_key vs w)
    | exact ⟨tableOf w, List.mem_map_of_mem hw, held_twL _ _ _ rfl⟩
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (rw [List.append_eq, List.append_eq, List.append_nil]; exact symsOf32_distinct2 hl)
    | (simp only [Spec.Rsa.lenValid]; decide)

/-! ## What the cleanup needs of the code -/

/-- The functions of the tables of `vs` are named among those of
`[("hash", tables vs), ("mgf1", tables vs)]`. -/
theorem names_tableFns (vs : List TVar) :
    ∀ f ∈ names vs, f ∈ tableFns [("hash", tables vs), ("mgf1", tables vs)] := fun f hf => by
  simp only [tableFns, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
  exact .inl (by simpa only [names, List.flatMap, List.mem_flatten, List.mem_map] using hf)

/-- Encryption's body, for any functions of the tables and public
operation, which it calls by its address. -/
theorem encrypt_okT {f : Impl.RsaOaep.Arm.Fns} {T : List String} {N : String} {C : Prog isa}
    (hi : ∀ p ∈ f.init, CodeOk p.2 0 ∧ p.1 ∈ T) (hu : ∀ p ∈ f.upd, CodeOk p.2 0 ∧ p.1 ∈ T)
    (hf : ∀ p ∈ f.fin, CodeOk p.2 0 ∧ p.1 ∈ T) (hc : CodeOk C 104) (hn : N ∈ T) :
    CodeOkT (Impl.RsaOaep.Arm.encryptPrecomputed f N C) 288 T := by
  code_okT

/-- Decryption's body, for any functions of the tables and private
operation, which it calls by its address. -/
theorem decrypt_okT {f : Impl.RsaOaep.Arm.Fns} {T : List String} {N : String} {C : Prog isa}
    (hi : ∀ p ∈ f.init, CodeOk p.2 0 ∧ p.1 ∈ T) (hu : ∀ p ∈ f.upd, CodeOk p.2 0 ∧ p.1 ∈ T)
    (hf : ∀ p ∈ f.fin, CodeOk p.2 0 ∧ p.1 ∈ T) (hc : CodeOk C 3488) (hn : N ∈ T) :
    CodeOkT (Impl.RsaOaep.Arm.decryptP f N C) 3672 T := by
  code_okT

theorem frameOk_3776 : FrameOk 3776 := by decide

theorem frameOk_352 : FrameOk 352 := by decide

/-! ## Decryption's wrapper -/

open VG.Proof.RsaPkcs1Sig.Arm (agree_bytes agree_words hashAt_agree)
open VG.Proof.HashTable.Arm (Coh)

/-- The shared contract's precondition, postcondition and leakage. -/
def dPre (pb : Nat) : Curry (Spec.RsaOaep.decryptPrecomputedMdTablesSig.words pb) (Mem → Prop) :=
  fun _out outLen _msgLen n nLen _e eLen p pLen q qLen _dp dpLen _dq dqLen _qinv
      qinvLen _label _labelLen _ct ctLen _scratch scratchLen _hash _mgf1 pre preLen m =>
    Spec.Rsa.lenValid nLen.toNat ∧ outLen.toNat = nLen.toNat ∧ ctLen.toNat = nLen.toNat ∧
      1 ≤ eLen.toNat ∧ eLen.toNat ≤ nLen.toNat ∧
      1 ≤ pLen.toNat ∧ pLen.toNat < nLen.toNat ∧ 1 ≤ qLen.toNat ∧ qLen.toNat < nLen.toNat ∧
      dpLen.toNat = pLen.toNat ∧ qinvLen.toNat = pLen.toNat ∧ dqLen.toNat = qLen.toNat ∧
      Spec.RsaPss.scratchWords nLen.toNat ≤ scratchLen.toNat ∧
      preLen.toNat = Spec.Rsa.privatePrecomputedWords nLen.toNat pLen.toNat qLen.toNat ∧
      Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt m n nLen.toNat) (Spec.Rsa.bytesAt m p pLen.toNat)
        (Spec.Rsa.bytesAt m q qLen.toNat) = some (Spec.Rsa.wordsAt m pre preLen.toNat)

def dPost (pb : Nat) : Spec.RsaOaep.decryptPrecomputedMdTablesSig.Post pb :=
  fun out _outLen msgLen n nLen e eLen p pLen q qLen dp _dpLen dq _dqLen qinv
      _qinvLen label labelLen ct _ctLen _scratch _scratchLen hash mgf1 _pre _preLen m m' r =>
    ∀ H G, Spec.MdHashTable.hashAt pb m hash = some H →
      Spec.MdHashTable.hashAt pb m mgf1 = some G →
      Spec.RsaOaep.writtenDecrypt m' out msgLen nLen.toNat r
        (Spec.RsaOaep.decrypt H G (Spec.Rsa.bytesAt m n nLen.toNat) (Spec.Rsa.bytesAt m e eLen.toNat)
          (Spec.Rsa.bytesAt m p pLen.toNat) (Spec.Rsa.bytesAt m q qLen.toNat) (Spec.Rsa.bytesAt m dp pLen.toNat)
          (Spec.Rsa.bytesAt m dq qLen.toNat) (Spec.Rsa.bytesAt m qinv pLen.toNat)
          (Spec.Rsa.bytesAt m label labelLen.toNat) (Spec.Rsa.bytesAt m ct nLen.toNat))

def dLeak (pb : Nat) : Curry (Spec.RsaOaep.decryptPrecomputedMdTablesSig.words pb) (Mem → List Nat) :=
  fun _out _outLen _msgLen n nLen e eLen _p _pLen _q _qLen _dp _dpLen _dq
      _dqLen _qinv _qinvLen _label _labelLen _ct _ctLen _scratch _scratchLen _hash _mgf1
      pre _preLen m =>
    (Spec.Rsa.bytesAt m n nLen.toNat ++ Spec.Rsa.bytesAt m e eLen.toNat).map (·.toNat) ++
      Spec.Rsa.privatePrecomputedLeak m pre nLen.toNat

theorem contract_eq (n : String) (ts : List FnTable) (stack : Nat) :
    Spec.RsaOaep.decryptPrecomputedMdTablesContract
        ((abi.withFns [n]).withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", ts), ("mgf1", ts)]) stack =
      Spec.RsaOaep.decryptPrecomputedMdTablesSig.contract
        ((abi.withFns [n]).withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", ts), ("mgf1", ts)])
        (dPre 32) (dPost 32) true stack (some (dLeak 32)) := rfl

private theorem sw_le (x : BitVec 64) : (x.setWidth 32).toNat ≤ x.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _

/-- What the contract reads of memory, it reads in the buffers and tables,
given its precondition. -/
theorem local_ok : Proof.Arm.SigWrap.SigLocal 32 Spec.RsaOaep.decryptPrecomputedMdTablesSig (dPre 32) (dPost 32)
    (some (dLeak 32)) where
  lists m m' vs := Proof.Arm.SigWrap.lists_indep _ _ _ _ _ rfl
  descs vs := Proof.Arm.SigWrap.descs_nil' _ _ _ rfl
  preIn
    | [o, oL, ml, n, nL, e, eL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, lb, lbL, c, cL, sc, scL, hT, gT, pr, prL],
        m, m', _, ha, h => by
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, Spec.MdHashTable.param,
        List.cons_append, List.nil_append, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size] at hb
      obtain ⟨-, -, bN, -, bP, bQ, -, -, -, -, -, -, bPre⟩ := hb
      change @Curry.apply (Mem → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at h
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, dPre] at h ⊢
      simp only [agree_bytes bN, agree_bytes bP, agree_bytes bQ, agree_words bPre]
      exact h
  postIn
    | [o, oL, ml, n, nL, e, eL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, lb, lbL, c, cL, sc, scL, hT, gT, pr, prL],
        m, m', _, _, _, ha, hp, h => by
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, Spec.MdHashTable.param,
        List.cons_append, List.nil_append, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size] at hb
      obtain ⟨-, -, bN, bE, bP, bQ, bDP, bDQ, bQI, bL, bC, -, -⟩ := hb
      have hl : ∀ r ∈ Sig.lists 32 m Spec.RsaOaep.decryptPrecomputedMdTablesSig.params
          [o, oL, ml, n, nL, e, eL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, lb, lbL, c, cL, sc, scL, hT, gT, pr, prL],
          ∀ a, r.Contains a 1 → m a = m' a :=
        fun r hr => ha r (List.mem_append_right _ hr)
      simp only [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, Spec.MdHashTable.param,
        List.cons_append, List.nil_append, Sig.lists, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hl
      change @Curry.apply (Mem → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ _ _ at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, dPre, dPost] at hp h ⊢
      obtain ⟨-, -, hct, -, -, -, -, -, -, hdp, hqi, hdq, -⟩ := hp
      have eDP := bytesAt_of (n := (pL.setWidth 32).toNat) bDP (by rw [← hdp]; exact sw_le dpL)
      have eDQ := bytesAt_of (n := (qL.setWidth 32).toNat) bDQ (by rw [← hdq]; exact sw_le dqL)
      have eQI := bytesAt_of (n := (pL.setWidth 32).toNat) bQI (by rw [← hqi]; exact sw_le qiL)
      have eC := bytesAt_of (n := (nL.setWidth 32).toNat) bC (by rw [← hct]; exact sw_le cL)
      simp only [hashAt_agree hl.1, hashAt_agree hl.2, agree_bytes bN, agree_bytes bE, agree_bytes bP,
        agree_bytes bQ, agree_bytes bL, eDP, eDQ, eQI, eC]
      exact h
  postOut
    | [o, oL, ml, n, nL, e, eL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, lb, lbL, c, cL, sc, scL, hT, gT, pr, prL],
        m, m₁, m₂, r, _, hp, hb, h => by
      have bO : ∀ a, Region.Contains ⟨o, oL.toNat * 1⟩ a 1 → m₁ a = m₂ a :=
        hb _ (by simp [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, Sig.bufs, Elem.size])
      have bM : ∀ a, Region.Contains ⟨ml, 1 * 8⟩ a 1 → m₁ a = m₂ a :=
        hb _ (by simp [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, Sig.bufs, Elem.size])
      change @Curry.apply (Mem → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw, dPre, dPost] at hp h ⊢
      have e' := bytesAt_of (n := (nL.setWidth 32).toNat) bO (by rw [← hp.2.1]; exact sw_le oL)
      have el : m₂.readW ml 64 = m₁.readW ml 64 := Mem.readW_congr fun t ht => by
        have := bM (ml + BitVec.ofNat 64 t) (contains_of (by simp only [Nat.reduceDiv] at ht; omega))
        exact this.symm
      exact fun H G h1 h2 => writtenDecrypt_of e' el (h H G h1 h2)
  leak f hf
    | [o, oL, ml, n, nL, e, eL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, lb, lbL, c, cL, sc, scL, hT, gT, pr, prL],
        m, m', _, ha, hp => by
      cases hf
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.RsaOaep.decryptSig, Spec.MdHashTable.param,
        List.cons_append, List.nil_append, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size] at hb
      obtain ⟨-, -, bN, bE, -, -, -, -, -, -, -, -, bPre⟩ := hb
      change @Curry.apply (Mem → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at hp
      change @Curry.apply (Mem → List Nat)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ = _
      change _ = @Curry.apply (Mem → List Nat)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, dPre, dLeak, Spec.Rsa.privatePrecomputedLeak] at hp ⊢
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hpl, -⟩ := hp
      have hw := sw_le prL
      have ePre := wordsAt_of (n := Spec.Rsa.precomputedWords (nL.setWidth 32).toNat) bPre
        (by simp only [Spec.Rsa.privatePrecomputedWords] at hpl; omega)
      simp only [agree_bytes bN, agree_bytes bE, ePre]

/-! ## Encryption's wrapper -/

def ePre (pb : Nat) : Curry (Spec.RsaOaep.encryptMdTablesSig.words pb) (Mem → Prop) :=
  fun _out outLen _n nLen _e eLen _label _labelLen _msg _msgLen _seed seedLen _scratch
      scratchLen _pre preLen hash _mgf1 m =>
    Spec.Rsa.lenValid nLen.toNat ∧ outLen.toNat = nLen.toNat ∧ 1 ≤ eLen.toNat ∧
      eLen.toNat ≤ nLen.toNat ∧ Spec.RsaPss.publicScratchWords nLen.toNat ≤ scratchLen.toNat ∧
      preLen.toNat = Spec.Rsa.precomputedWords nLen.toNat ∧ Spec.RsaOaep.seedLenMdOk pb m hash seedLen

def ePost (pb : Nat) : Spec.RsaOaep.encryptMdTablesSig.Post pb :=
  fun out _outLen n nLen e eLen label labelLen msg msgLen seed _seedLen _scratch
      _scratchLen pre preLen hash mgf1 m m' r =>
    ∀ H G, Spec.MdHashTable.hashAt pb m hash = some H →
      Spec.MdHashTable.hashAt pb m mgf1 = some G →
      Spec.Rsa.publicPrecompute (Spec.Rsa.bytesAt m n nLen.toNat) = some (Spec.Rsa.wordsAt m pre preLen.toNat) →
        Spec.Rsa.written m' out nLen.toNat r
          (Spec.RsaOaep.encrypt H G (Spec.Rsa.bytesAt m n nLen.toNat) (Spec.Rsa.bytesAt m e eLen.toNat)
            (Spec.Rsa.bytesAt m label labelLen.toNat) (Spec.Rsa.bytesAt m msg msgLen.toNat)
            (Spec.Rsa.bytesAt m seed H.len))

def eLeak (pb : Nat) : Curry (Spec.RsaOaep.encryptMdTablesSig.words pb) (Mem → List Nat) :=
  fun _out _outLen n nLen e eLen _label _labelLen _msg _msgLen _seed _seedLen
      _scratch _scratchLen pre preLen _hash _mgf1 m =>
    (Spec.Rsa.bytesAt m n nLen.toNat ++ Spec.Rsa.bytesAt m e eLen.toNat).map (·.toNat) ++
      (Spec.Rsa.wordsAt m pre preLen.toNat).map (·.toNat)

theorem eContract_eq (n : String) (ts : List FnTable) (stack : Nat) :
    Spec.RsaOaep.encryptMdTablesContract
        ((abi.withFns [n]).withTables Spec.RsaOaep.encryptMdTablesSig [("hash", ts), ("mgf1", ts)]) stack =
      Spec.RsaOaep.encryptMdTablesSig.contract
        ((abi.withFns [n]).withTables Spec.RsaOaep.encryptMdTablesSig [("hash", ts), ("mgf1", ts)])
        (ePre 32) (ePost 32) true stack (some (eLeak 32)) := rfl

/-- What encryption's contract reads of memory, it reads in the buffers and
tables. -/
theorem eLocal_ok : Proof.Arm.SigWrap.SigLocal 32 Spec.RsaOaep.encryptMdTablesSig (ePre 32) (ePost 32)
    (some (eLeak 32)) where
  lists m m' vs := Proof.Arm.SigWrap.lists_indep _ _ _ _ _ rfl
  descs vs := Proof.Arm.SigWrap.descs_nil' _ _ _ rfl
  preIn
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, gT], m, m', _, ha, h => by
      have hl : ∀ r ∈ Sig.lists 32 m Spec.RsaOaep.encryptMdTablesSig.params
          [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, gT], ∀ a, r.Contains a 1 → m a = m' a :=
        fun r hr => ha r (List.mem_append_right _ hr)
      simp only [Spec.RsaOaep.encryptMdTablesSig, Spec.MdHashTable.param, Sig.lists, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at h
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m'
      dsimp only [Curry.apply, ArgWord.ofRaw, ePre] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun H hH =>
        h.2.2.2.2.2.2 H (by rw [← hashAt_agree hl.1]; exact hH)⟩
  postIn
    | [o, oL, n, nL, e, eL, lb, lbL, ms, msL, sd, sdL, sc, scL, pr, prL, hT, gT], m, m', _, _, _, ha, hp, h => by
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.RsaOaep.encryptMdTablesSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, bN, bE, bL, bM, bS, -, bP⟩ := hb
      have hl : ∀ r ∈ Sig.lists 32 m Spec.RsaOaep.encryptMdTablesSig.params
          [o, oL, n, nL, e, eL, lb, lbL, ms, msL, sd, sdL, sc, scL, pr, prL, hT, gT],
          ∀ a, r.Contains a 1 → m a = m' a :=
        fun r hr => ha r (List.mem_append_right _ hr)
      simp only [Spec.RsaOaep.encryptMdTablesSig, Spec.MdHashTable.param, Sig.lists, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m' at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
        _ _ _ _ _ at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
        _ _ _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, ePre, ePost] at hp h ⊢
      have eH := hashAt_agree hl.1
      have eG := hashAt_agree hl.2
      intro H G hH hG hk
      have hlen := hp.2.2.2.2.2.2 H hH
      have bs := agree_bytes bS
      rw [hlen] at bs
      rw [eH] at hH
      rw [eG] at hG
      simp only [agree_bytes bN, agree_words bP] at hk
      have r := h H G hH hG hk
      simp only [agree_bytes bN, agree_bytes bE, agree_bytes bL, agree_bytes bM, bs]
      exact r
  postOut
    | [o, oL, n, nL, e, eL, lb, lbL, ms, msL, sd, sdL, sc, scL, pr, prL, hT, gT], m, m₁, m₂, r, _, hp, hb, h => by
      have bO : ∀ a, Region.Contains ⟨o, oL.toNat * 1⟩ a 1 → m₁ a = m₂ a :=
        hb _ (by simp [Spec.RsaOaep.encryptMdTablesSig, Sig.bufs, Elem.size])
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
        _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
        _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw, ePre, ePost] at hp h ⊢
      have e' := bytesAt_of (n := (nL.setWidth 32).toNat) bO (by rw [← hp.2.1]; exact sw_le oL)
      exact fun H G h1 h2 h3 => written_of e' (h H G h1 h2 h3)
  leak f hf
    | [o, oL, n, nL, e, eL, lb, lbL, ms, msL, sd, sdL, sc, scL, pr, prL, hT, gT], m, m', _, ha, _ => by
      cases hf
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.RsaOaep.encryptMdTablesSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, bN, bE, -, -, -, -, bP⟩ := hb
      change @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ = _
      change _ = @Curry.apply (Mem → List Nat) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, eLeak]
      simp only [agree_bytes bN, agree_bytes bE, agree_words bP]

/-- Encryption's tables' words fit their parameters'. -/
theorem eTablesFit (vs : List TVar) :
    Proof.Arm.SigWrap.TablesFit Spec.RsaOaep.encryptMdTablesSig [("hash", tables vs), ("mgf1", tables vs)] := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · refine ⟨_, rfl, fun T hT => ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hT
    exact Nat.le_of_eq rfl
  · refine ⟨_, rfl, fun T hT => ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hT
    exact Nat.le_of_eq rfl

theorem eWrapOk (vs : List TVar) (n : String) :
    Proof.Arm.SigWrap.WrapOk
      ((abi.withFns [n]).withTables Spec.RsaOaep.encryptMdTablesSig [("hash", tables vs), ("mgf1", tables vs)])
      Spec.RsaOaep.encryptMdTablesSig n (ePre 32) (ePost 32) (some (eLeak 32)) 14
      Proof.RsaOaep.Arm.Enc.stackBytes where
  abi := (Proof.Arm.SigWrap.WrapAbi.withFns (List.mem_singleton_self _) _).withTables (eTablesFit vs)
  loc := eLocal_ok
  all := by
    show (Proof.Arm.SigWrap.widthsOf 32 Spec.RsaOaep.encryptMdTablesSig).all (fun w => w = 32 ∨ w = 64) = true
    decide
  tk := by
    show Proof.Arm.SigWrap.total (Proof.Arm.SigWrap.widthsOf 32 Spec.RsaOaep.encryptMdTablesSig) = 4 * 14
    decide
  k0 := by decide
  kb := by decide
  enc := by decide
  st0 := by decide

/-- `vg_rsa_oaep_encrypt_precomputed`, calling `c`, with both hash functions
any of the tables of `vs`: the body shared by every `c`, called with `c`'s
address, meets the shared contract with that address public. -/
theorem eWrapped_verified {vs : List TVar} (hok : OK vs) (c : RsaPkcs1Sig.Arm.PdImpl)
    (hst : FrameStack.armStack (Proof.RsaOaep.Arm.Enc.encryptCode vs c) ≤ Proof.RsaOaep.Arm.Enc.stackBytes) :
    Verified target (Impl.Arm.sigWrap 14 c.name Impl.RsaOaep.Arm.encBodyName (Proof.RsaOaep.Arm.Enc.encryptCode vs c))
      (Spec.RsaOaep.encryptMdTablesContract
        ((abi.withFns [c.name]).withTables Spec.RsaOaep.encryptMdTablesSig
          [("hash", tables vs), ("mgf1", tables vs)])
        (Proof.RsaOaep.Arm.Enc.stackBytes + (8 + Impl.Arm.wrapBytes 14))) :=
  Proof.Arm.SigWrap.sigWrap_verified (eWrapOk vs c.name)
    (fun _ h => let ⟨t, s', he, hq⟩ := Proof.RsaOaep.Arm.Enc.code_ok hok.1 c h; ⟨t, s', he, hq.1, hq.2⟩)
    (Proof.RsaOaep.Arm.Enc.code_ct hok.1 c) hst
    (let ⟨_, hw⟩ := hok.mem; let ⟨s, h⟩ := Proof.RsaOaep.Arm.Enc.encrypt_sat hw hok.2.1; ⟨s, h.1⟩)

/-! ## Decryption's tables -/

/-- The tables' words fit their parameters'. -/
theorem tablesFit (vs : List TVar) :
    Proof.Arm.SigWrap.TablesFit Spec.RsaOaep.decryptPrecomputedMdTablesSig
      [("hash", tables vs), ("mgf1", tables vs)] := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · refine ⟨_, rfl, fun T hT => ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hT
    exact Nat.le_of_eq rfl
  · refine ⟨_, rfl, fun T hT => ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hT
    exact Nat.le_of_eq rfl

theorem wrapOk (vs : List TVar) (n : String) :
    Proof.Arm.SigWrap.WrapOk
      ((abi.withFns [n]).withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig
        [("hash", tables vs), ("mgf1", tables vs)])
      Spec.RsaOaep.decryptPrecomputedMdTablesSig n (dPre 32) (dPost 32) (some (dLeak 32)) 23 Proof.RsaOaep.Arm.Dec.stackBytes where
  abi := (Proof.Arm.SigWrap.WrapAbi.withFns (List.mem_singleton_self _) _).withTables (tablesFit vs)
  loc := local_ok
  all := by
    show (Proof.Arm.SigWrap.widthsOf 32 Spec.RsaOaep.decryptPrecomputedMdTablesSig).all
      (fun w => w = 32 ∨ w = 64) = true
    decide
  tk := by
    show Proof.Arm.SigWrap.total (Proof.Arm.SigWrap.widthsOf 32 Spec.RsaOaep.decryptPrecomputedMdTablesSig) = 4 * 23
    decide
  k0 := by decide
  kb := by decide
  enc := by decide
  st0 := by decide

/-- `vg_rsa_oaep_decrypt_precomputed`, calling
`vg_rsa_private_checked_precomputed` over `v`, with both hash functions any
of the tables of `vs`: the body shared by every `v`, called with the private
operation's address, meets the shared contract with that address public. -/
theorem wrapped_verified {vs : List TVar} (hok : OK vs) (v : CrtImpl)
    (hst : FrameStack.armStack (Proof.RsaOaep.Arm.Dec.decCodeP vs v) ≤ Proof.RsaOaep.Arm.Dec.stackBytes) :
    Verified target (Impl.Arm.sigWrap 23 (privNameP v) Impl.RsaOaep.Arm.decBodyName
        (Proof.RsaOaep.Arm.Dec.decCodeP vs v))
      (Spec.RsaOaep.decryptPrecomputedMdTablesContract
        ((abi.withFns [privNameP v]).withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig
          [("hash", tables vs), ("mgf1", tables vs)])
        (Proof.RsaOaep.Arm.Dec.stackBytes + (8 + Impl.Arm.wrapBytes 23))) :=
  Proof.Arm.SigWrap.sigWrap_verified (wrapOk vs (privNameP v))
    (fun _ h => let ⟨t, s', he, hq⟩ := Proof.RsaOaep.Arm.Dec.code_okP hok.1 v h; ⟨t, s', he, hq.1, hq.2⟩)
    (Proof.RsaOaep.Arm.Dec.code_ctP hok.1 v) hst
    (let ⟨_, hw⟩ := hok.mem; let ⟨s, h⟩ := decryptSat hw hok.2.1; ⟨s, h.1⟩)

end VG.Proof.RsaOaep.Arm.Scrub

namespace VG.Proof.RsaOaep.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec VG.Proof.Rsa.Arm.Scrub VG.Proof.RsaOaep.Arm.Scrub
open VG.Proof.Rsa.Arm (CrtImpl privNameP privCodeP pdOfCrt)
open VG.Proof.HashTable.Arm (TVar tables fnsOf fnsOf_scrub)

/-- `vg_rsa_oaep_decrypt_precomputed`, with both hash functions any of the
tables of `vs`, calling `vg_rsa_private_checked_precomputed` over `v`. -/
theorem decryptPrecomputed (vs : List TVar) (hok : OK vs) (v : CrtImpl) :
    VerifiedScrubbed target (Impl.RsaOaep.Arm.Fn.decryptPrecomputed (fnsOf vs) (privNameP v) (privCodeP v))
      (Spec.RsaOaep.decryptPrecomputedMdTablesContract
        ((abi.withFns [privNameP v]).withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig
          [("hash", tables vs), ("mgf1", tables vs)])
        (3776 + 104)) 32 :=
  have hs := fnsOf_scrub (names_tableFns vs)
  have hb := decrypt_okT (T := [privNameP v] ++ tableFns [("hash", tables vs), ("mgf1", tables vs)])
    (fns_right hs.1) (fns_right hs.2.1) (fns_right hs.2.2) (privCodeP_ok v)
    (List.mem_append_left _ (List.mem_singleton_self _))
  framedOf
    (K := fun n => Spec.RsaOaep.decryptPrecomputedMdTablesContract
      ((abi.withFns [privNameP v]).withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig
        [("hash", tables vs), ("mgf1", tables vs)]) n)
    (Proof.RsaOaep.decryptPrecomputedMdTables_local _)
    (by
      obtain ⟨_, hw⟩ := hok.mem
      obtain ⟨s, h⟩ := sat_grow (K := fun n => Spec.RsaOaep.decryptPrecomputedMdTablesContract
          (abi.withTables Spec.RsaOaep.decryptPrecomputedMdTablesSig [("hash", tables vs), ("mgf1", tables vs)]) n)
        (N := 3776 + 104)
        (.tables .plain _ _) (decryptSat hw hok.2.1)
      exact ⟨s, h⟩)
    (hA := Proof.Rsa.Arm.Scrub.fnsTables_abi _ (by decide) _ _ _ (fits_of (Proof.RsaOaep.Arm.Scrub.tablesFit vs)))
    (hc := by exact .of_fnsCall (CodeOkT.sigWrap (k := 23) hb).1 (fnsCall_of (CodeOkT.sigWrap hb)) _) <|
    verifiedScrubbedAllFns (A := abi) (fns := [privNameP v]) (ts := [("hash", tables vs), ("mgf1", tables vs)])
      (sig := Spec.RsaOaep.decryptPrecomputedMdTablesSig) ScrubAbi.plain (wrapped_verified hok v hb.1)
      (decryptOut _ _ _) (CodeOkT.sigWrap (k := 23) hb).1 frameOk_3776 (fnsCall_of (CodeOkT.sigWrap hb))
      (CodeOkT.sigWrap hb).2.2 rfl

/-- `vg_rsa_oaep_encrypt_precomputed`, with both hash functions any of the
tables of `vs`, calling `v`'s public operation. -/
theorem encryptPrecomputed (vs : List TVar) (hok : OK vs) (v : CrtImpl) :
    VerifiedScrubbed target
      (Impl.RsaOaep.Arm.Fn.encryptPrecomputed (fnsOf vs) (pdOfCrt v).name (pdOfCrt v).code)
      (Spec.RsaOaep.encryptMdTablesContract
        ((abi.withFns [(pdOfCrt v).name]).withTables Spec.RsaOaep.encryptMdTablesSig
          [("hash", tables vs), ("mgf1", tables vs)]) (352 + 64)) 32 :=
  have hs := fnsOf_scrub (names_tableFns vs)
  have hb := encrypt_okT (T := [(pdOfCrt v).name] ++ tableFns [("hash", tables vs), ("mgf1", tables vs)])
    (fns_right hs.1) (fns_right hs.2.1) (fns_right hs.2.2) v.pdOk
    (List.mem_append_left _ (List.mem_singleton_self _))
  framedOf (K := fun n => Spec.RsaOaep.encryptMdTablesContract ((abi.withFns [(pdOfCrt v).name]).withTables Spec.RsaOaep.encryptMdTablesSig [("hash", tables vs), ("mgf1", tables vs)]) n)
    (Proof.RsaOaep.encryptMdTables_local _)
    (by
      obtain ⟨_, hw⟩ := hok.mem
      obtain ⟨s, h⟩ := sat_grow (K := fun n => Spec.RsaOaep.encryptMdTablesContract
          (abi.withTables Spec.RsaOaep.encryptMdTablesSig [("hash", tables vs), ("mgf1", tables vs)]) n)
        (N := 352 + 64)
        (.tables .plain _ _) (Proof.RsaOaep.Arm.Enc.encrypt_sat hw hok.2.1)
      exact ⟨s, h⟩)
    (hA := Proof.Rsa.Arm.Scrub.fnsTables_abi _ (by decide) _ _ _ (fits_of (eTablesFit vs)))
    (hc := by exact .of_fnsCall (CodeOkT.sigWrap (k := 14) hb).1 (fnsCall_of (CodeOkT.sigWrap hb)) _) <|
    verifiedScrubbedAllFns (A := abi) (fns := [(pdOfCrt v).name]) (ts := [("hash", tables vs), ("mgf1", tables vs)])
      (sig := Spec.RsaOaep.encryptMdTablesSig) ScrubAbi.plain (eWrapped_verified hok (pdOfCrt v) hb.1)
      (encryptOut _ _ _) (CodeOkT.sigWrap (k := 14) hb).1 frameOk_352 (fnsCall_of (CodeOkT.sigWrap hb))
      (CodeOkT.sigWrap hb).2.2 rfl

end VG.Proof.RsaOaep.Arm.Fn
