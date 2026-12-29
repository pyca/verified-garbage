module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.RsaKeyGen.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFillG
public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
public import VerifiedGarbage.Proof.Rsa.X86_64.Scrub
public import VerifiedGarbage.Proof.RsaKeyGen.KeySearchPublic
public import VerifiedGarbage.Proof.RsaKeyGen.X86_64.Generate.CT
public import VerifiedGarbage.Proof.RsaKeyGen.X86_64.Generate.Implies
import VerifiedGarbage.Proof.Ffdh.X86_64.Scrub
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.ForwardSlotsG
import VerifiedGarbage.Proof.Framework.X86_64.SlottedTac

/-! # The verified key search, for every arithmetic backend -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.X86_64.Generate

open VG VG.X86_64 VG.Proof.MillerRabin.X86_64

/-- The controller, given the key's proof (`Key.keyProof`, which the
registration file imports). -/
theorem gen_verified [Key.KeyProof] (v : RoundImpl) :
    Verified target (genCode v) (Proof.RsaKeyGen.keySearchAskedContract abi stackUse) :=
  Verified.of_correct (gen_correct v) (gen_constantTime v) gen_implies

end VG.Proof.RsaKeyGen.X86_64.Generate

end

/-!
# RSA key generation's search on x86-64, without secret residue

`vg_rsa_generate` as emitted (`Impl.RsaKeyGen.X86_64.Fn.keySearchVia`), over
any implementation of the Miller–Rabin round (`RoundImpl`), its whole stack
wiped by its cleanup at the implementation's level: it calls key generation
shared by every implementation, `vg_rsa_generate_shared`, which calls the
implementation's multiplication and round through slots (`search_slotted`).
The code it calls is key generation's code over a
stub (`stub`), with the implementation's round where it calls it and its
Montgomery multiplication where it runs it (`FillG`, `fill_gen`): the kernel
evaluates what the cleanup needs of the stub once, and the implementation
what it needs of its own code where it is defined (`RoundImpl.side`,
`RoundImpl.mmSide`).
-/

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

@[expose] public section

namespace VG.Proof.RsaKeyGen.X86_64.SearchScrub

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64
open VG.Proof.MillerRabin.X86_64 (RoundImpl)

/-- The stack the round (called) and the multiplication need. -/
def stubStack : String → Nat := fun s => if s = "r" then 128 else 8

/-- Key generation's code over stubs of the round and the multiplication. -/
def stub : Prog isa :=
  Impl.RsaKeyGen.X86_64.Generate.code
    (.call "s" (Impl.RsaKeyGen.X86_64.Search.code (.call "c" (Impl.RsaKeyGen.X86_64.Candidate.codeWith
      (fun _ _ _ => .call "mm" (.block [])) (Impl.MillerRabin.X86_64.Caller.call "r" (.block []))))))
    (.call "vg_rsa_keygen_key" Impl.RsaKeyGen.X86_64.Key.codeCall)

theorem fill (v : RoundImpl) : FillG v.level.level stubStack stub (Generate.genCode v) := by
  have hr := calleeSide_call v.side
  have hm := v.mmSide
  unfold stub Generate.genCode Generate.searchCall Search.searchCode Search.candidateCall
    sharedCandidateCode RoundImpl.name Generate.keyCall
  fill_gen

/-! ## The calls of the multiplication and the round through slots -/

theorem stub_callee : stubCalleeG stub VecLevel.sse.level stubStack 552 = true := by lit_decide

/-- The functions key generation calls through slots. -/
def fns (v : RoundImpl) : List String := [v.mmName, v.name]

/-- Key generation as emitted over `v`. -/
def searchFn (v : RoundImpl) : Prog isa :=
  Impl.RsaKeyGen.X86_64.Fn.keySearchVia v.level v.mmName v.mmBody v.name v.code

/-- The code `searchFn v` calls is key generation over `v`, its
multiplications and rounds made through the slots. -/
theorem search_slotted (v : RoundImpl) :
    Slotted (slotOffs 2 (fns v)) 0 (Generate.genCode v)
      (Impl.RsaKeyGen.X86_64.Fn.keySearchShared v.mmName v.mmBody v.name v.code) := by
  unfold Impl.RsaKeyGen.X86_64.Fn.keySearchShared Generate.genCode Generate.searchCall Search.searchCode
    Search.candidateCall sharedCandidateCode Generate.keyCall RoundImpl.name fns
  rw [v.mmEq]
  slotted

/-- The `n` octets `k` bytes into a region of at least `k + n` bytes at `o`
read the memory only within it. -/
theorem bytesAt_off_of {m₁ m₂ : Mem} {o : Addr} {k n N : Nat}
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) (hk : k + n ≤ N) :
    Spec.Rsa.bytesAt m₂ (o + BitVec.ofNat 64 k) n = Spec.Rsa.bytesAt m₁ (o + BitVec.ofNat 64 k) n := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  rw [VG.Offset.add_add]
  exact (h _ (Proof.Ffdh.X86_64.Scrub.contains_of (by omega))).symm

/-- The word `d` bytes into a region of at least `d + 8` bytes at `o` reads
the memory only within it. -/
theorem word_of {m₁ m₂ : Mem} {o : Addr} {N : Nat} (d : Nat) (hd : d + 8 ≤ N)
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) :
    m₂.readW (o + BitVec.ofNat 64 d) 64 = m₁.readW (o + BitVec.ofNat 64 d) 64 :=
  Mem.readW_congr fun t ht => by
    rw [VG.Offset.add_add]
    exact (h _ (Proof.Ffdh.X86_64.Scrub.contains_of (by simp only [Nat.reduceDiv] at ht; omega))).symm

theorem word0_of {m₁ m₂ : Mem} {o : Addr} {N : Nat} (hd : 8 ≤ N)
    (h : ∀ a, Region.Contains ⟨o, N⟩ a 1 → m₁ a = m₂ a) : m₂.readW o 64 = m₁.readW o 64 := by
  have := word_of 0 hd h
  rwa [show o + BitVec.ofNat 64 0 = o from BitVec.add_zero _] at this

/-- The progress a key search starts from reads the memory only within the
key's buffer and the state. -/
theorem progress_of {m₁ m₂ : Mem} {key state : Addr} {pLen K : Nat}
    (hk : ∀ a, Region.Contains ⟨key, K⟩ a 1 → m₁ a = m₂ a) (hK : 4 * pLen + pLen ≤ K)
    (hs : ∀ a, Region.Contains ⟨state, 7 * 8⟩ a 1 → m₁ a = m₂ a) :
    Spec.RsaKeyGen.keyProgressAt m₂ key state pLen = Spec.RsaKeyGen.keyProgressAt m₁ key state pLen := by
  have e40 : m₂.readW (state + 40) 64 = m₁.readW (state + 40) 64 := word_of 40 (by decide) hs
  have e32 : m₂.readW (state + 32) 64 = m₁.readW (state + 32) 64 := word_of 32 (by decide) hs
  unfold Spec.RsaKeyGen.keyProgressAt
  rw [e40, e32, word0_of (by decide) hs, bytesAt_off_of hk hK]

/-- `keySearchAskedContract`'s postcondition, of what it reads. -/
def KPost (pLen : Nat) (eB : List Byte) (prog : Spec.RsaKeyGen.KeyProgress) (tape keyOut : List Byte)
    (usedW stateW : List (BitVec 64)) (eBOut : List Byte) (r : BitVec 32) : Prop :=
  let result := Spec.RsaKeyGen.keySearch pLen eB prog tape
  let s := result.progress
  r.toNat = result.keyStatus ∧
  keyOut = Spec.RsaKeyGen.keySearchBytes pLen result ∧
  usedW = [BitVec.ofNat 64 result.used] ∧
  ∃ requested, stateW = [BitVec.ofNat 64 s.remaining,
    BitVec.ofNat 64 pLen, BitVec.ofNat 64 (Spec.RsaKeyGen.primeEntropy pLen), BitVec.ofNat 64 requested,
    BitVec.ofNat 64 (if s.phase = .p then 0 else 1), BitVec.ofNat 64 s.left] ∧
    eBOut = eB ∧
    Proof.RsaKeyGen.Asked pLen result requested

/-- `keySearchAskedContract`'s precondition, of what it reads. -/
def KPre (pLen : Nat) (eB : List Byte) (left : Nat) (req : BitVec 64) (phase keyLen scratchLen randLen : Nat) : Prop :=
  Spec.RsaKeyGen.primeLenValid pLen ∧ keyLen = 9 * pLen ∧
  Spec.Rsa.scratchWords (2 * pLen) ≤ scratchLen ∧
  left ≤ Spec.RsaKeyGen.primeLimit (8 * pLen) (Spec.Rsa.os2ip eB) ∧
  req = BitVec.ofNat 64 (Spec.RsaKeyGen.primeEntropy pLen) ∧
  phase ≤ 1 ∧
  randLen ≤ Spec.RsaKeyGen.primeEntropy pLen

/-- `keySearchAskedContract`'s leak, of what it reads. -/
def KLeak (stateW : List (BitVec 64)) (pLen : Nat) (eB : List Byte) (prog : Spec.RsaKeyGen.KeyProgress)
    (tape : List Byte) : List Nat :=
  let result := Spec.RsaKeyGen.keySearch pLen eB prog tape
  stateW.map (·.toNat) ++ [result.keyStatus, result.used, result.available] ++ result.trace

/-- `vg_rsa_generate` as emitted over `v` meets `keySearchAskedContract`, its
contract in constant time and returns without secret residue. -/
theorem keySearch_asked [Key.KeyProof] (v : RoundImpl) :
    VerifiedScrubbed target (searchFn v) (Proof.RsaKeyGen.keySearchAskedContract (X86_64.abi.withFns (fns v)) 616) 32 := by
  refine goVerifiedScrubbedSlottedG (sig := Spec.RsaKeyGen.keySearchSig) (stack := 552) (bytes := 40) v.level
    (Generate.gen_verified v) (search_slotted v) (Generate.genCode_sp v)
    (calleeSide_of_fillG (fill v) (Nat.zero_le _) stub_callee) (by show 6 ≤ 8; decide)
    (by simp only [List.length_cons, List.length_nil]; decide)
    (fun vs m₁ m₂ hl hb _ h => ?_) (fun vs m₁ m₂ m' r hl hp hb _ h => ?_)
    (fun vs m m₁ m₂ r hl hp hb h => ?_) Generate.gen_sat616 (fun f hf vs m₁ m₂ hl hp hb _ => ?_)
  · match_len vs, hl with
    | [key, keyLen, used, rand, randLen, scr, scrLen, state], _ =>
      simp only [Spec.RsaKeyGen.keySearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨-, -, -, -, hs⟩ := hb
      have e8 : m₂.readW (state + 8) 64 = m₁.readW (state + 8) 64 := word_of 8 (by decide) hs
      have e16 : m₂.readW (state + 16) 64 = m₁.readW (state + 16) 64 := word_of 16 (by decide) hs
      have e32 : m₂.readW (state + 32) 64 = m₁.readW (state + 32) 64 := word_of 32 (by decide) hs
      have eE : Spec.Rsa.bytesAt m₂ (state + 48) 8 = Spec.Rsa.bytesAt m₁ (state + 48) 8 :=
        bytesAt_off_of (k := 48) hs (by decide)
      have h' : KPre (m₁.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m₁ (state + 48) 8) (m₁.readW state 64).toNat
        (m₁.readW (state + 16) 64) (m₁.readW (state + 32) 64).toNat keyLen.toNat scrLen.toNat randLen.toNat := h
      show KPre (m₂.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m₂ (state + 48) 8) (m₂.readW state 64).toNat
        (m₂.readW (state + 16) 64) (m₂.readW (state + 32) 64).toNat keyLen.toNat scrLen.toNat randLen.toNat
      rw [e8, eE, word0_of (by decide) hs, e16, e32]
      exact h'
  · match_len vs, hl with
    | [key, keyLen, used, rand, randLen, scr, scrLen, state], _ =>
      simp only [Spec.RsaKeyGen.keySearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨hk, -, hr, -, hs⟩ := hb
      have e8 : m₂.readW (state + 8) 64 = m₁.readW (state + 8) 64 := word_of 8 (by decide) hs
      have eE : Spec.Rsa.bytesAt m₂ (state + 48) 8 = Spec.Rsa.bytesAt m₁ (state + 48) 8 :=
        bytesAt_off_of (k := 48) hs (by decide)
      have hkl : keyLen.toNat = 9 * (m₂.readW (state + 8) 64).toNat := hp.2.1
      rw [e8] at hkl
      have h' : KPost (m₁.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m₁ (state + 48) 8)
        (Spec.RsaKeyGen.keyProgressAt m₁ key state (m₁.readW (state + 8) 64).toNat)
        (Spec.Rsa.bytesAt m₁ rand randLen.toNat) (Spec.Rsa.bytesAt m' key (9 * (m₁.readW (state + 8) 64).toNat))
        (Spec.Rsa.wordsAt m' used 1) (Spec.Rsa.wordsAt m' state 6) (Spec.Rsa.bytesAt m' (state + 48) 8) r := h
      show KPost (m₂.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m₂ (state + 48) 8)
        (Spec.RsaKeyGen.keyProgressAt m₂ key state (m₂.readW (state + 8) 64).toNat)
        (Spec.Rsa.bytesAt m₂ rand randLen.toNat) (Spec.Rsa.bytesAt m' key (9 * (m₂.readW (state + 8) 64).toNat))
        (Spec.Rsa.wordsAt m' used 1) (Spec.Rsa.wordsAt m' state 6) (Spec.Rsa.bytesAt m' (state + 48) 8) r
      rw [e8, eE, progress_of hk (by omega) hs, Proof.Ffdh.X86_64.Scrub.bytesAt_of hr]
      exact h'
  · match_len vs, hl with
    | [key, keyLen, used, rand, randLen, scr, scrLen, state], _ =>
      simp only [Spec.RsaKeyGen.keySearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨hk, hu, -, -, hs⟩ := hb
      have hkl : keyLen.toNat = 9 * (m.readW (state + 8) 64).toNat := hp.2.1
      rw [hkl] at hk
      have eE : Spec.Rsa.bytesAt m₂ (state + 48) 8 = Spec.Rsa.bytesAt m₁ (state + 48) 8 :=
        bytesAt_off_of (k := 48) hs (by decide)
      have h' : KPost (m.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m (state + 48) 8)
        (Spec.RsaKeyGen.keyProgressAt m key state (m.readW (state + 8) 64).toNat)
        (Spec.Rsa.bytesAt m rand randLen.toNat) (Spec.Rsa.bytesAt m₁ key (9 * (m.readW (state + 8) 64).toNat))
        (Spec.Rsa.wordsAt m₁ used 1) (Spec.Rsa.wordsAt m₁ state 6) (Spec.Rsa.bytesAt m₁ (state + 48) 8) r := h
      show KPost (m.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m (state + 48) 8)
        (Spec.RsaKeyGen.keyProgressAt m key state (m.readW (state + 8) 64).toNat)
        (Spec.Rsa.bytesAt m rand randLen.toNat) (Spec.Rsa.bytesAt m₂ key (9 * (m.readW (state + 8) 64).toNat))
        (Spec.Rsa.wordsAt m₂ used 1) (Spec.Rsa.wordsAt m₂ state 6) (Spec.Rsa.bytesAt m₂ (state + 48) 8) r
      rw [Proof.Ffdh.X86_64.Scrub.bytesAt_of hk, Proof.Ffdh.X86_64.Scrub.wordsAt_of hu,
        Proof.Ffdh.X86_64.Scrub.wordsAt_of hs, eE]
      exact h'
  · obtain rfl := Option.some.inj hf
    match_len vs, hl with
    | [key, keyLen, used, rand, randLen, scr, scrLen, state], _ =>
      simp only [Spec.RsaKeyGen.keySearchSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size] at hb
      obtain ⟨hk, -, hr, -, hs⟩ := hb
      have e8 : m₂.readW (state + 8) 64 = m₁.readW (state + 8) 64 := word_of 8 (by decide) hs
      have eE : Spec.Rsa.bytesAt m₂ (state + 48) 8 = Spec.Rsa.bytesAt m₁ (state + 48) 8 :=
        bytesAt_off_of (k := 48) hs (by decide)
      have hkl : keyLen.toNat = 9 * (m₂.readW (state + 8) 64).toNat := hp.2.1
      rw [e8] at hkl
      show KLeak (Spec.Rsa.wordsAt m₁ state 7) (m₁.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m₁ (state + 48) 8)
          (Spec.RsaKeyGen.keyProgressAt m₁ key state (m₁.readW (state + 8) 64).toNat)
          (Spec.Rsa.bytesAt m₁ rand randLen.toNat) =
        KLeak (Spec.Rsa.wordsAt m₂ state 7) (m₂.readW (state + 8) 64).toNat (Spec.Rsa.bytesAt m₂ (state + 48) 8)
          (Spec.RsaKeyGen.keyProgressAt m₂ key state (m₂.readW (state + 8) 64).toNat)
          (Spec.Rsa.bytesAt m₂ rand randLen.toNat)
      rw [e8, eE, progress_of hk (by omega) hs, Proof.Ffdh.X86_64.Scrub.bytesAt_of hr,
        Proof.Ffdh.X86_64.Scrub.wordsAt_of hs]

theorem keySearch_scrubbed [Key.KeyProof] (v : RoundImpl) :
    VerifiedScrubbed target (searchFn v) (Spec.RsaKeyGen.keySearchContract (X86_64.abi.withFns (fns v)) 616) 32 :=
  keySearch_imp (keySearch_asked v) id

theorem keySearch_public [Key.KeyProof] (v : RoundImpl) :
    Spec.RsaKeyGen.keySearchOut.Of (X86_64.abi.withFns (fns v)) (searchFn v)
      (Spec.RsaKeyGen.keySearchContract (X86_64.abi.withFns (fns v)) 616) :=
  Proof.RsaKeyGen.keySearch_public (keySearch_asked v)

theorem keySearch_spSafe (v : RoundImpl) : (searchFn v).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKs_spSafe (forwardS_spSafeG ((search_slotted v).all (fun _ => rfl) (Generate.genCode_sp v)))

end VG.Proof.RsaKeyGen.X86_64.SearchScrub
