module

public import VerifiedGarbage.Impl.RsaPss.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.StackRoom
public import VerifiedGarbage.Proof.Rsa.Arm.PublicOfCrt
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubCode
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubOut
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubSlot
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubTab
public import VerifiedGarbage.Proof.RsaPss.Arm.Inst
public import VerifiedGarbage.Proof.RsaPss.Local
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.ForallLength
import VerifiedGarbage.Proof.Framework.Lit
import all Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.Framework.Arm.FramedFlat
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub

/-!
# RSASSA-PSS on ARMv7, as emitted

`Impl.RsaPss.Arm.Fn` has each function with its cleanup; `Fn` below has the
theorem of each, for any implementation of the private CRT's interface and
the hash functions of any tables (`mvs`, the hash function's, and `vs`,
MGF1's) of which `OK` holds: it meets its contract in constant time and
returns without secret residue (`VerifiedScrubbed`), which is what its
registration binds (`Arm.Scrub.verifiedScrubbedAllFns`). Each is a wrapper
around a body shared by every RSA operation, which it calls by its address
(`CodeOkT.sigWrap`, the call by `CodeOkT.callSlot`), so its contract makes
that address public; the wrapper's correctness needs its contract to read
memory only within its buffers and tables (`Sg.local_ok`, `Vf.local_ok`).

As RSA-OAEP's (`Proof/RsaOaep/Arm/Fn.lean`): what the cleanup needs of the
code (`CodeOkT`) is proven once, for code whose hash functions and RSA
operation are variables (`code_okT`), from what each hash function states of
its own code (`PssHash.scrub`, `MdHashTable.Arm.fnsOf_scrub`,
`HashTable.Arm.fnsOf_scrub`) and each CRT implementation of its own; no hash
function's code is evaluated. Their postconditions read the memory on return only within `out`, as on PPC64LE
(`Proof/RsaPss/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.RsaPss.Arm.Scrub

open VG.Arm VG.Arm.Scrub VG.Proof.Rsa.Arm.Scrub
open VG.Proof.Rsa.Arm (CrtImpl privNameP privCodeP pdOfCrt)
open VG.Proof.HashTable.Arm (TVar)
open VG.Proof.MdHashTable.Arm (MVar)

/-! ## Postconditions -/

theorem writtenOutcome_of {m₁ m₂ : Mem} {o : Addr} {n : Nat} {r : BitVec 32} {v : Spec.Rsa.Outcome}
    (e : Spec.Rsa.bytesAt m₂ o n = Spec.Rsa.bytesAt m₁ o n) (h : Spec.Rsa.writtenOutcome m₁ o n r v) :
    Spec.Rsa.writtenOutcome m₂ o n r v := by
  cases v <;> simpa only [Spec.Rsa.writtenOutcome, e] using h

theorem signOut (n : String) (tsH tsG : List FnTable) (stack : Nat) :
    PostOut (Spec.RsaPss.signPrecomputedMdTableContract
        ((abi.withFns [n]).withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", tsH), ("mgf1", tsG)]) stack)
      (Spec.RsaPss.signPrecomputedMdTableSig.retBits 32) :=
  postOut_of_local_pre (leak := some _) ((ScrubAbi.plain.withFns [n]).tables _ _) fun vs m m₁ m₂ r hl => by
      revert vs; refine forall_length (n := 26) ?_
      intro out outLen _ nLen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hb h
      simp only [Spec.RsaPss.signPrecomputedMdTableSig, Sig.bufs, List.mem_cons, forall_eq_or_imp,
        Elem.size] at hb
      change @Curry.apply (Mem → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ m at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw] at hp h ⊢
      have e' := bytesAt_of (n := (nLen.setWidth _).toNat) hb.1
        (by rw [← hp.2.1]; exact toNat_sw_le _ ((ScrubAbi.plain.withFns [n]).tables _ _) outLen)
      obtain ⟨H, G, hH, hG, outcome⟩ := h
      exact ⟨H, G, hH, hG, writtenOutcome_of e' outcome⟩

theorem verifyOut (n : String) (tsH tsG : List FnTable) (stack : Nat) :
    PostOut (Spec.RsaPss.verifyPrecomputedMdTableContract
        ((abi.withFns [n]).withTables Spec.RsaPss.verifyPrecomputedMdTableSig [("hash", tsH), ("mgf1", tsG)]) stack)
      (Spec.RsaPss.verifyPrecomputedMdTableSig.retBits 32) :=
  postOut_of_local (leak := some _) ((ScrubAbi.plain.withFns [n]).tables _ _) fun vs _ _ _ _ hl => by
      revert vs; refine forall_length (n := 16) ?_
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact h

end VG.Proof.RsaPss.Arm.Scrub

/-! ## Signing's wrapper -/

namespace VG.Proof.RsaPss.Arm.Sg

open VG VG.Arm
open VG.Proof.HashTable.Arm (TVar)
open VG.Proof.MdHashTable.Arm (MVar)
open VG.Proof.RsaPkcs1Sig.Arm (agree_bytes agree_words hashAt_agree)
open VG.Proof.Rsa.Arm.Scrub (bytesAt_of wordsAt_of)

/-- The shared contract's precondition, postcondition and leakage. -/
def sPre (pb : Nat) : Curry (Spec.RsaPss.signPrecomputedMdTableSig.words pb) (Mem → Prop) :=
  fun _out outLen n nLen _e eLen p pLen q qLen _dp dpLen _dq dqLen _qinv qinvLen
      _digest digestLen _salt _saltLen _scratch scratchLen hash _mgf1 pre preLen m =>
    Spec.Rsa.lenValid nLen.toNat ∧ outLen.toNat = nLen.toNat ∧
      1 ≤ eLen.toNat ∧ eLen.toNat ≤ nLen.toNat ∧
      1 ≤ pLen.toNat ∧ pLen.toNat < nLen.toNat ∧ 1 ≤ qLen.toNat ∧ qLen.toNat < nLen.toNat ∧
      dpLen.toNat = pLen.toNat ∧ qinvLen.toNat = pLen.toNat ∧ dqLen.toNat = qLen.toNat ∧
      Spec.RsaPss.scratchWords nLen.toNat ≤ scratchLen.toNat ∧
      preLen.toNat = Spec.Rsa.privatePrecomputedWords nLen.toNat pLen.toNat qLen.toNat ∧
      Spec.Rsa.privatePrecompute (Spec.Rsa.bytesAt m n nLen.toNat) (Spec.Rsa.bytesAt m p pLen.toNat)
        (Spec.Rsa.bytesAt m q qLen.toNat) = some (Spec.Rsa.wordsAt m pre preLen.toNat) ∧
      Spec.RsaPss.digestLenOk pb m hash digestLen

def sPost (pb : Nat) : Spec.RsaPss.signPrecomputedMdTableSig.Post pb :=
  fun out _outLen n nLen e eLen p pLen q qLen dp _dpLen dq _dqLen qinv _qinvLen
      digest _digestLen salt saltLen _scratch _scratchLen hash mgf1 _pre _preLen m m' r =>
    ∃ H G, Spec.MdHashTable.hashAt pb m hash = some H ∧
      Spec.MdHashTable.hashAt pb m mgf1 = some G ∧
      Spec.Rsa.writtenOutcome m' out nLen.toNat r
        (Spec.RsaPss.sign H G (Spec.Rsa.bytesAt m n nLen.toNat) (Spec.Rsa.bytesAt m e eLen.toNat)
          (Spec.Rsa.bytesAt m p pLen.toNat) (Spec.Rsa.bytesAt m q qLen.toNat) (Spec.Rsa.bytesAt m dp pLen.toNat)
          (Spec.Rsa.bytesAt m dq qLen.toNat) (Spec.Rsa.bytesAt m qinv pLen.toNat) (Spec.Rsa.bytesAt m digest H.len)
          (Spec.Rsa.bytesAt m salt saltLen.toNat))

def sLeak (pb : Nat) : Curry (Spec.RsaPss.signPrecomputedMdTableSig.words pb) (Mem → List Nat) :=
  fun _out _outLen n nLen e eLen _p _pLen _q _qLen _dp _dpLen _dq _dqLen _qinv
      _qinvLen _digest _digestLen _salt _saltLen _scratch _scratchLen _hash _mgf1 pre _preLen m =>
    (Spec.Rsa.bytesAt m n nLen.toNat ++ Spec.Rsa.bytesAt m e eLen.toNat).map (·.toNat) ++
      Spec.Rsa.privatePrecomputedLeak m pre nLen.toNat

theorem contract_eq (n : String) (hs ts : List FnTable) (stack : Nat) :
    Spec.RsaPss.signPrecomputedMdTableContract
        ((abi.withFns [n]).withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", hs), ("mgf1", ts)]) stack =
      Spec.RsaPss.signPrecomputedMdTableSig.contract
        ((abi.withFns [n]).withTables Spec.RsaPss.signPrecomputedMdTableSig [("hash", hs), ("mgf1", ts)])
        (sPre 32) (sPost 32) true stack (some (sLeak 32)) := rfl

private theorem sw_le (x : BitVec 64) : (x.setWidth 32).toNat ≤ x.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _

/-- What the contract reads of memory, it reads in the buffers and tables,
given its precondition. -/
theorem local_ok : Proof.Arm.SigWrap.SigLocal 32 Spec.RsaPss.signPrecomputedMdTableSig (sPre 32) (sPost 32)
    (some (sLeak 32)) where
  lists m m' vs := Proof.Arm.SigWrap.lists_indep _ _ _ _ _ rfl
  descs vs := Proof.Arm.SigWrap.descs_nil' _ _ _ rfl
  preIn
    | [o, oL, n, nL, e, eL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, d, dL, sl, slL, sc, scL, hT, gT, pr, prL],
        m, m', _, ha, h => by
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.RsaPss.signPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, bN, -, bP, bQ, -, -, -, -, -, -, bPre⟩ := hb
      have hl : ∀ r ∈ Sig.lists 32 m Spec.RsaPss.signPrecomputedMdTableSig.params
          [o, oL, n, nL, e, eL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, d, dL, sl, slL, sc, scL, hT, gT, pr, prL],
          ∀ a, r.Contains a 1 → m a = m' a :=
        fun r hr => ha r (List.mem_append_right _ hr)
      simp only [Spec.RsaPss.signPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.lists, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
      change @Curry.apply (Mem → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at h
      change @Curry.apply (Mem → Prop) [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, sPre, Spec.RsaPss.digestLenOk] at h ⊢
      simp only [agree_bytes bN, agree_bytes bP, agree_bytes bQ, agree_words bPre, hashAt_agree hl.1]
      exact h
  postIn
    | [o, oL, n, nL, e, eL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, d, dL, sl, slL, sc, scL, hT, gT, pr, prL],
        m, m', _, _, _, ha, hp, h => by
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.RsaPss.signPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, bN, bE, bP, bQ, bDP, bDQ, bQI, bD, bS, -, -⟩ := hb
      have hl : ∀ r ∈ Sig.lists 32 m Spec.RsaPss.signPrecomputedMdTableSig.params
          [o, oL, n, nL, e, eL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, d, dL, sl, slL, sc, scL, hT, gT, pr, prL],
          ∀ a, r.Contains a 1 → m a = m' a :=
        fun r hr => ha r (List.mem_append_right _ hr)
      simp only [Spec.RsaPss.signPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.lists, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
      change @Curry.apply (Mem → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ _ _ at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, sPre, sPost] at hp h ⊢
      obtain ⟨-, -, -, -, -, -, -, -, hdp, hqi, hdq, -, -, -, hdl⟩ := hp
      obtain ⟨H, G, hH, hG, hr⟩ := h
      have eH := hashAt_agree hl.1
      have eG := hashAt_agree hl.2
      have hlen := hdl H (by rw [eH]; exact hH)
      have bd := agree_bytes bD
      rw [hlen] at bd
      have eDP := bytesAt_of (n := (pL.setWidth 32).toNat) bDP (by rw [← hdp]; exact sw_le dpL)
      have eDQ := bytesAt_of (n := (qL.setWidth 32).toNat) bDQ (by rw [← hdq]; exact sw_le dqL)
      have eQI := bytesAt_of (n := (pL.setWidth 32).toNat) bQI (by rw [← hqi]; exact sw_le qiL)
      refine ⟨H, G, by rw [eH]; exact hH, by rw [eG]; exact hG, ?_⟩
      simp only [agree_bytes bN, agree_bytes bE, agree_bytes bP, agree_bytes bQ, eDP, eDQ, eQI, bd,
        agree_bytes bS]
      exact hr
  postOut
    | [o, oL, n, nL, e, eL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, d, dL, sl, slL, sc, scL, hT, gT, pr, prL],
        m, m₁, m₂, r, _, hp, hb, h => by
      have bO : ∀ a, Region.Contains ⟨o, oL.toNat * 1⟩ a 1 → m₁ a = m₂ a :=
        hb _ (by simp [Spec.RsaPss.signPrecomputedMdTableSig, Sig.bufs, Elem.size])
      change @Curry.apply (Mem → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at hp
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₁ r at h
      change @Curry.apply (Mem → Mem → BitVec _ → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ m₂ r
      dsimp only [Curry.apply, ArgWord.ofRaw, sPre, sPost] at hp h ⊢
      have e' := bytesAt_of (n := (nL.setWidth 32).toNat) bO (by rw [← hp.2.1]; exact sw_le oL)
      obtain ⟨H, G, hH, hG, outcome⟩ := h
      exact ⟨H, G, hH, hG, Proof.RsaPss.Arm.Scrub.writtenOutcome_of e' outcome⟩
  leak f hf
    | [o, oL, n, nL, e, eL, p, pL, q, qL, dp, dpL, dq, dqL, qi, qiL, d, dL, sl, slL, sc, scL, hT, gT, pr, prL],
        m, m', _, ha, hp => by
      cases hf
      have hb := fun b hb => Proof.Arm.SigWrap.Agree.buf ha (b := b) hb
      simp only [Spec.RsaPss.signPrecomputedMdTableSig, Spec.MdHashTable.param, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, bN, bE, -, -, -, -, -, -, -, -, bPre⟩ := hb
      change @Curry.apply (Mem → Prop)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ at hp
      change @Curry.apply (Mem → List Nat)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _ = _
      change _ = @Curry.apply (Mem → List Nat)
        [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] _ _ _
      dsimp only [Curry.apply, ArgWord.ofRaw, sPre, sLeak, Spec.Rsa.privatePrecomputedLeak] at hp ⊢
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hpl, -, -⟩ := hp
      have hw := sw_le prL
      have ePre := wordsAt_of (n := Spec.Rsa.precomputedWords (nL.setWidth 32).toNat) bPre
        (by simp only [Spec.Rsa.privatePrecomputedWords] at hpl; omega)
      simp only [agree_bytes bN, agree_bytes bE, ePre]

/-- The tables' words fit their parameters'. -/
theorem tablesFit (mvs : List MVar) (vs : List TVar) :
    Proof.Arm.SigWrap.TablesFit Spec.RsaPss.signPrecomputedMdTableSig
      [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)] := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · refine ⟨_, rfl, fun T hT => ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hT
    exact Nat.le_of_eq rfl
  · refine ⟨_, rfl, fun T hT => ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hT
    exact Nat.le_of_eq rfl

theorem wrapOk (mvs : List MVar) (vs : List TVar) (n : String) :
    Proof.Arm.SigWrap.WrapOk
      ((abi.withFns [n]).withTables Spec.RsaPss.signPrecomputedMdTableSig
        [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)])
      Spec.RsaPss.signPrecomputedMdTableSig n (sPre 32) (sPost 32) (some (sLeak 32)) 22 stackBytes where
  abi := (Proof.Arm.SigWrap.WrapAbi.withFns (List.mem_singleton_self _) _).withTables (tablesFit mvs vs)
  loc := local_ok
  all := by
    show (Proof.Arm.SigWrap.widthsOf 32 Spec.RsaPss.signPrecomputedMdTableSig).all (fun w => w = 32 ∨ w = 64) = true
    decide
  tk := by
    show Proof.Arm.SigWrap.total (Proof.Arm.SigWrap.widthsOf 32 Spec.RsaPss.signPrecomputedMdTableSig) = 4 * 22
    decide
  k0 := by decide
  kb := by decide
  enc := by decide
  st0 := by decide

/-- `vg_rsa_pss_sign_precomputed`, calling `vg_rsa_private_checked_precomputed`
over `v`, with the hash function any of the tables of `MdHash` of `mvs` and
MGF1's any of `vs`: the body shared by every `v`, called with the private
operation's address, meets the shared contract with that address public. -/
theorem wrapped_verified {mvs : List MVar} {vs : List TVar} (hok : OK mvs vs) (v : Proof.Rsa.Arm.CrtImpl)
    (hst : FrameStack.armStack (signCodeP mvs vs v) ≤ stackBytes) :
    Verified target (Impl.Arm.sigWrap 22 (Proof.Rsa.Arm.privNameP v) Impl.RsaPss.Arm.signBodyName
        (signCodeP mvs vs v))
      (Spec.RsaPss.signPrecomputedMdTableContract
        ((abi.withFns [Proof.Rsa.Arm.privNameP v]).withTables Spec.RsaPss.signPrecomputedMdTableSig
          [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)])
        (stackBytes + (8 + Impl.Arm.wrapBytes 22))) :=
  Proof.Arm.SigWrap.sigWrap_verified (wrapOk mvs vs (Proof.Rsa.Arm.privNameP v))
    (fun _ h => let ⟨t, s', he, hq⟩ := code_okP hok.1 hok.2.1 v h; ⟨t, s', he, hq.1, hq.2⟩)
    (code_ctP hok.1 hok.2.1 v) hst
    (let ⟨_, hw⟩ := List.exists_mem_of_ne_nil _ hok.2.2.2.1
      let ⟨_, hwg⟩ := List.exists_mem_of_ne_nil _ hok.2.2.2.2
      let ⟨s, h⟩ := sign_satP hw hwg hok.2.2.1
      ⟨s, Proof.Rsa.Arm.Scrub.contract_pre_stack_leT (n := stackBytes + (8 + Impl.Arm.wrapBytes 22)) (by decide) h.1⟩)

end VG.Proof.RsaPss.Arm.Sg


namespace VG.Proof.RsaPss.Arm.Scrub

open VG.Arm VG.Arm.Scrub VG.Proof.Rsa.Arm.Scrub
open VG.Proof.Rsa.Arm (CrtImpl privNameP privCodeP pdOfCrt)
open VG.Proof.HashTable.Arm (TVar)
open VG.Proof.MdHashTable.Arm (MVar)

/-! ## The stack of a contract that calls functions by their addresses -/

/-- `Verified.stack_leT`, for a contract with the address of `fn` public. -/
theorem Verified.stack_leF {sig : Sig} {t : String × List FnTable} {ts : List (String × List FnTable)}
    {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {n n' : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {c : Prog isa} {fn : String}
    (hn : n ≤ n')
    (hv : Verified target c (sig.contract ((abi.withFns [fn]).withTables sig (t :: ts)) pre post wa n leak))
    (hsat : ∃ s, (sig.contract ((abi.withFns [fn]).withTables sig (t :: ts)) pre post wa n' leak).pre s) :
    Verified target c (sig.contract ((abi.withFns [fn]).withTables sig (t :: ts)) pre post wa n' leak) :=
  ⟨fun s hs => hv.1 s (contract_pre_stack_leT (pre := pre) (post := post) (leak := leak) hn hs),
    fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp e₁ e₂ =>
      hv.2.1 s₁ s₂ t₁ t₂ u₁ u₂ (contract_pre_stack_leT (pre := pre) (post := post) (leak := leak) hn p₁)
        (contract_pre_stack_leT (pre := pre) (post := post) (leak := leak) hn p₂) hp e₁ e₂, hsat⟩

/-! ## What the cleanup needs of the code -/

/-- The functions of the tables of `mvs` and `vs` are named among those of
`[("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)]`. -/
theorem names_tableFns (mvs : List MVar) (vs : List TVar) :
    (∀ f ∈ MdHashTable.Arm.names mvs,
      f ∈ tableFns [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)]) ∧
    (∀ f ∈ HashTable.Arm.names vs,
      f ∈ tableFns [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)]) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩ <;>
    simp only [tableFns, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
  · exact .inl (by simpa only [MdHashTable.Arm.names, List.flatMap, List.mem_flatten, List.mem_map] using hf)
  · exact .inr (by simpa only [HashTable.Arm.names, List.flatMap, List.mem_flatten, List.mem_map] using hf)

/-- Signing's body, for any functions of the tables and private operation,
which it calls by its address. -/
theorem sign_okT {f : Impl.RsaPss.Arm.MdFns} {g : Impl.RsaOaep.Arm.Fns} {T : List String} {N : String}
    {C : Prog isa}
    (h1 : ∀ p ∈ f.init, CodeOk p.2 0 ∧ p.1 ∈ T) (h2 : ∀ p ∈ f.comp, CodeOk p.2 0 ∧ p.1 ∈ T)
    (h3 : ∀ p ∈ f.dig, CodeOk p.2 0 ∧ p.1 ∈ T)
    (hi : ∀ p ∈ g.init, CodeOk p.2 0 ∧ p.1 ∈ T) (hu : ∀ p ∈ g.upd, CodeOk p.2 0 ∧ p.1 ∈ T)
    (hf : ∀ p ∈ g.fin, CodeOk p.2 0 ∧ p.1 ∈ T) (hc : CodeOk C 3488) (hn : N ∈ T) :
    CodeOkT (Impl.RsaPss.Arm.signP f g N C) 3672 T := by
  code_okT

/-- Verification's body, for any functions of the tables and public
operation, which it calls by its address. -/
theorem verify_okT {f : Impl.RsaPss.Arm.MdFns} {g : Impl.RsaOaep.Arm.Fns} {T : List String} {N : String}
    {C : Prog isa}
    (h1 : ∀ p ∈ f.init, CodeOk p.2 0 ∧ p.1 ∈ T) (h2 : ∀ p ∈ f.comp, CodeOk p.2 0 ∧ p.1 ∈ T)
    (h3 : ∀ p ∈ f.dig, CodeOk p.2 0 ∧ p.1 ∈ T)
    (hi : ∀ p ∈ g.init, CodeOk p.2 0 ∧ p.1 ∈ T) (hu : ∀ p ∈ g.upd, CodeOk p.2 0 ∧ p.1 ∈ T)
    (hf : ∀ p ∈ g.fin, CodeOk p.2 0 ∧ p.1 ∈ T) (hc : CodeOk C 104) (hn : N ∈ T) :
    CodeOkT (Impl.RsaPss.Arm.verifyPrecomputed f g N C) 288 T := by
  code_okT

theorem frameOk_3776 : FrameOk 3776 := by decide

theorem frameOk_344 : FrameOk 344 := by decide

end VG.Proof.RsaPss.Arm.Scrub

namespace VG.Proof.RsaPss.Arm.Fn

open VG VG.Arm VG.Arm.Scrub VG.Arm.Rec VG.Proof.Rsa.Arm.Scrub VG.Proof.RsaPss.Arm.Scrub
open VG.Proof.Rsa.Arm (CrtImpl privNameP privCodeP pdOfCrt)
open VG.Proof.HashTable.Arm (TVar)
open VG.Proof.MdHashTable.Arm (MVar)

/-- `vg_rsa_pss_sign_precomputed`, with the hash function any of the tables
of `mvs` and MGF1's any of `vs`, calling `vg_rsa_private_checked_precomputed`
over `v`. -/
theorem signPrecomputed {mvs : List MVar} {vs : List TVar} (hok : OK mvs vs) (v : CrtImpl) :
    VerifiedScrubbed target
      (Impl.RsaPss.Arm.Fn.signPrecomputed (MdHashTable.Arm.fnsOf mvs) (HashTable.Arm.fnsOf vs) (privNameP v)
        (privCodeP v))
      (Spec.RsaPss.signPrecomputedMdTableContract
        ((abi.withFns [privNameP v]).withTables Spec.RsaPss.signPrecomputedMdTableSig
          [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)]) (3776 + 96)) 32 :=
  have hm := MdHashTable.Arm.fnsOf_scrub (names_tableFns mvs vs).1
  have hg := HashTable.Arm.fnsOf_scrub (names_tableFns mvs vs).2
  have hb := sign_okT (T := [privNameP v] ++
      tableFns [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)])
    (fns_right hm.1) (fns_right hm.2.1) (fns_right hm.2.2) (fns_right hg.1) (fns_right hg.2.1) (fns_right hg.2.2)
    (privCodeP_ok v) (List.mem_append_left _ (List.mem_singleton_self _))
  framedOf
    (K := fun n => Spec.RsaPss.signPrecomputedMdTableContract
      ((abi.withFns [privNameP v]).withTables Spec.RsaPss.signPrecomputedMdTableSig
        [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)]) n)
    (Proof.RsaPss.signPrecomputedMdTable_local _)
    (by
      obtain ⟨_, hw⟩ := List.exists_mem_of_ne_nil _ hok.2.2.2.1
      obtain ⟨_, hwg⟩ := List.exists_mem_of_ne_nil _ hok.2.2.2.2
      obtain ⟨s, h⟩ := sat_grow (K := fun n => Spec.RsaPss.signPrecomputedMdTableContract
          (abi.withTables Spec.RsaPss.signPrecomputedMdTableSig
            [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)]) n) (N := 3776 + 96)
        (.tables .plain _ _) (Proof.RsaPss.Arm.Sg.sign_satP hw hwg hok.2.2.1)
      exact ⟨s, h⟩)
    (hA := Proof.Rsa.Arm.Scrub.fnsTables_abi _ (by decide) _ _ _ (fits_of (Proof.RsaPss.Arm.Sg.tablesFit mvs vs)))
    (hc := by
      exact .of_fnsCall (Nat.le_trans (CodeOkT.sigWrap (k := 22) hb).1 (by decide)) (fnsCall_of (CodeOkT.sigWrap hb)) _) <|
    verifiedScrubbedAllFns (A := abi) (fns := [privNameP v])
      (ts := [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)])
      (sig := Spec.RsaPss.signPrecomputedMdTableSig) ScrubAbi.plain
      (Verified.stack_leF (by decide) (Proof.RsaPss.Arm.Sg.wrapped_verified hok v hb.1)
        (let ⟨_, hw⟩ := List.exists_mem_of_ne_nil _ hok.2.2.2.1
         let ⟨_, hwg⟩ := List.exists_mem_of_ne_nil _ hok.2.2.2.2
         let ⟨s, h⟩ := Proof.RsaPss.Arm.Sg.sign_satP hw hwg hok.2.2.1; ⟨s, h.1⟩))
      (signOut _ _ _ _) (Nat.le_trans (CodeOkT.sigWrap (k := 22) hb).1 (by decide)) frameOk_3776
      (fnsCall_of (CodeOkT.sigWrap hb))
      (CodeOkT.sigWrap hb).2.2 rfl

/-- `vg_rsa_pss_verify_precomputed`, with the hash function any of the
tables of `mvs` and MGF1's any of `vs`, calling `v`'s public operation: the
body shared by every `v`, called with its address. -/
theorem verifyPrecomputed {mvs : List MVar} {vs : List TVar} (hok : OK mvs vs) (v : CrtImpl) :
    VerifiedScrubbed target
      (Impl.RsaPss.Arm.Fn.verifyPrecomputed (MdHashTable.Arm.fnsOf mvs) (HashTable.Arm.fnsOf vs)
        (pdOfCrt v).name (pdOfCrt v).code)
      (Spec.RsaPss.verifyPrecomputedMdTableContract
        ((abi.withFns [(pdOfCrt v).name]).withTables Spec.RsaPss.verifyPrecomputedMdTableSig
          [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)]) (344 + 56)) 32 :=
  have hm := MdHashTable.Arm.fnsOf_scrub (names_tableFns mvs vs).1
  have hg := HashTable.Arm.fnsOf_scrub (names_tableFns mvs vs).2
  have hb := verify_okT (T := [(pdOfCrt v).name] ++
      tableFns [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)])
    (fns_right hm.1) (fns_right hm.2.1) (fns_right hm.2.2) (fns_right hg.1) (fns_right hg.2.1) (fns_right hg.2.2)
    v.pdOk (List.mem_append_left _ (List.mem_singleton_self _))
  framedOf
    (K := fun n => Spec.RsaPss.verifyPrecomputedMdTableContract
      ((abi.withFns [(pdOfCrt v).name]).withTables Spec.RsaPss.verifyPrecomputedMdTableSig
        [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)]) n)
    (Proof.RsaPss.verifyPrecomputedMdTable_local _)
    (by
      obtain ⟨_, hw⟩ := List.exists_mem_of_ne_nil _ hok.2.2.2.1
      obtain ⟨_, hwg⟩ := List.exists_mem_of_ne_nil _ hok.2.2.2.2
      obtain ⟨s, h⟩ := sat_grow (K := fun n => Spec.RsaPss.verifyPrecomputedMdTableContract
          (abi.withTables Spec.RsaPss.verifyPrecomputedMdTableSig
            [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)]) n) (N := 344 + 56)
        (.tables .plain _ _) (Proof.RsaPss.Arm.Vf.verify_sat hw hwg hok.2.2.1)
      exact ⟨s, h⟩)
    (hA := Proof.Rsa.Arm.Scrub.fnsTables_abi _ (by decide) _ _ _ (fits_of (Proof.RsaPss.Arm.Vf.tablesFit mvs vs)))
    (hc := by exact .of_fnsCall (CodeOkT.sigWrap (k := 12) hb).1 (fnsCall_of (CodeOkT.sigWrap hb)) _) <|
    verifiedScrubbedAllFns (A := abi) (fns := [(pdOfCrt v).name])
      (ts := [("hash", MdHashTable.Arm.tables mvs), ("mgf1", HashTable.Arm.tables vs)])
      (sig := Spec.RsaPss.verifyPrecomputedMdTableSig) ScrubAbi.plain
      (Proof.RsaPss.Arm.Vf.wrapped_verified hok (pdOfCrt v) hb.1)
      (verifyOut _ _ _ _) (CodeOkT.sigWrap (k := 12) hb).1 frameOk_344 (fnsCall_of (CodeOkT.sigWrap hb))
      (CodeOkT.sigWrap hb).2.2 rfl

end VG.Proof.RsaPss.Arm.Fn
