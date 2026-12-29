module

public import VerifiedGarbage.Proof.Framework.X86.StackRoom
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Impl.MlKem.X86.Wipe
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.MlKem.MatrixWiden
public import VerifiedGarbage.Proof.MlKem.X86.CallWipe
public import VerifiedGarbage.Proof.MlKem.X86.CheckEkBody
public import VerifiedGarbage.Proof.MlKem1024.X86.CheckEk
public import VerifiedGarbage.Spec.MlKem.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.WidenArg
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.X86.Leaf
import VerifiedGarbage.Proof.Sha256.X86.Lit
import VerifiedGarbage.Proof.Sha3.X86.Lit
meta import VerifiedGarbage.Impl.MlKem.X86.Wipe
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Framework.X86.WidenArg
meta import VerifiedGarbage.Proof.MlKem.MatrixWiden
meta import VerifiedGarbage.Proof.MlKem.X86.CallWipe
meta import VerifiedGarbage.Proof.MlKem.X86.Leaf
meta import VerifiedGarbage.Proof.MlKem1024.X86.CheckEk
meta import VerifiedGarbage.Proof.Sha3.X86.Lit

/-!
# ML-KEM-768 on x86 (32-bit): `vg_mlkem768_check_ek`

The key check (`CheckEkBody.lean`) of ML-KEM-768: its 384 groups of
`ek[0 : 1152]`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86.CheckEk

open VG VG.X86 VG.Impl.MlKem.X86
open VG.Proof.MlKem
open VG.Proof.MlKem.X86
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

theorem Pre.of {s₀ : State} (h : (checkEkContract X86.abi 16).pre s₀) : Pre mlKem768 s₀ := by
  sig_pre [checkEkContract, checkEkSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- All-zero memory. -/
def satMem : Mem := fun _ => 0

theorem verified : Verified X86.target Impl.MlKem.X86.checkEk (checkEkContract X86.abi 16) := by
  refine Piece.verified (((piece (p := mlKem768) (by decide) (NoSp.of_all (by decide +kernel)) (by lit_decide)).pre_mono
    (fun _ h => Pre.of h) fun s s' _ _ h => by
      sig_pub [checkEkContract, checkEkSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
      exact h).mono (fun _ _ _ h => h) fun s₀ s' _ hq => ?_) ?_
  · obtain ⟨habi, -, -, s, hinv, -, hax⟩ := hq
    refine ⟨habi, ?_⟩
    sig_post [checkEkContract, checkEkSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    rw [setWidth_append32, hax, hinv.eax]
    by_cases e : ok (K mlKem768 s₀) (128 * mlKem768.k)
    · rw [ite_eq_left e]; exact (ite_eq_left (ok_iff.mpr e)).symm
    · rw [ite_eq_right e]; exact (ite_eq_right fun h => e (ok_iff.mp h)).symm
  · let st := satState satMem [⟨0, 1184⟩, ⟨0x5004, 4⟩] []
    refine ⟨st, ?_⟩
    sig_sat_check [checkEkContract, checkEkSig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes]

end VG.Proof.MlKem.X86.CheckEk

end

/-!
# ML-KEM-768 and ML-KEM-1024 on x86, without secret residue

Key generation, encapsulation (with `H(ek)` given or not), decapsulation and
the encapsulation key check call other functions and have frames: each is
followed, as emitted (`Impl.MlKem.X86.Fn`), by the zeroing of the stack its
contract reserves below `esp` (120 bytes, 136 for encapsulation with
`H(ek)`, 16 for the key check), then by `Impl.Scrub.X86.tail`, which clears
the registers a callee may change but the result's bits, the flags and
`xmm0`–`xmm7` (`X86.Scrub.verifiedScrubbedAll`).

Their postconditions read the memory on return only within their buffers
(`X86.Scrub.PostOut`, by `postOut_of_local`): the outputs, and `scratch`,
which each leaves scrubbed. What reads them is the same for both parameter
sets, whose outputs differ only in their sizes: `outs_congr` (two outputs:
key generation and both encapsulations) and `out_congr` (one: decapsulation)
state it once. What the scrub needs of the code is one Boolean,
`X86.Scrub.scrubFSide`, proved by evaluating the code once (`lit_decide`)
when this module is built.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86.Scrub

open VG.X86 VG.X86.Scrub VG.Proof.MlKem.X86.Wipe

/-! ## Postconditions -/

/-- A postcondition on the bytes of two outputs and a wiped `scratch`
holds of any memory on return that agrees with it on the three buffers. -/
theorem outs_congr {w : Nat} {Q : List Byte × List Byte → Prop} {m m₁ m₂ : Mem} {p q s : Addr} {P R S : Nat}
    (hP : P < 2 ^ 64) (hR : R < 2 ^ 64)
    (hp : ∀ a, Region.Contains ⟨p, P⟩ a 1 → m₁ a = m₂ a)
    (hq : ∀ a, Region.Contains ⟨q, R⟩ a 1 → m₁ a = m₂ a)
    (hs : ∀ a, Region.Contains ⟨s, S⟩ a 1 → m₁ a = m₂ a)
    (h : Q (Spec.Sha3.bytesAt m₁ p P, Spec.Sha3.bytesAt m₁ q R) ∧ Scrubbed.Wiped w m m₁ s S) :
    Q (Spec.Sha3.bytesAt m₂ p P, Spec.Sha3.bytesAt m₂ q R) ∧ Scrubbed.Wiped w m m₂ s S := by
  rw [← bytesAt_agree0 hp hP (Nat.le_refl P), ← bytesAt_agree0 hq hR (Nat.le_refl R)]
  exact ⟨h.1, Scrubbed.wiped_congr hs h.2⟩

/-- `outs_congr` for one output. -/
theorem out_congr {w : Nat} {Q : List Byte → Prop} {m m₁ m₂ : Mem} {p s : Addr} {P S : Nat} (hP : P < 2 ^ 64)
    (hp : ∀ a, Region.Contains ⟨p, P⟩ a 1 → m₁ a = m₂ a)
    (hs : ∀ a, Region.Contains ⟨s, S⟩ a 1 → m₁ a = m₂ a)
    (h : Q (Spec.Sha3.bytesAt m₁ p P) ∧ Scrubbed.Wiped w m m₁ s S) :
    Q (Spec.Sha3.bytesAt m₂ p P) ∧ Scrubbed.Wiped w m m₂ s S := by
  rw [← bytesAt_agree0 hp hP (Nat.le_refl P)]
  exact ⟨h.1, Scrubbed.wiped_congr hs h.2⟩

theorem encapsOut (stack : Nat) :
    PostOut (Scrubbed.encapsContract abi stack) (Spec.MlKem.encapsSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, e, rfl⟩ := vs5 hlen
    simp only [Spec.MlKem.encapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    exact outs_congr (by decide) (by decide) hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 h

theorem encaps1024Out (stack : Nat) :
    PostOut (Scrubbed.encaps1024Contract abi stack) (Spec.MlKem1024.encapsSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, e, rfl⟩ := vs5 hlen
    simp only [Spec.MlKem1024.encapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    exact outs_congr (by decide) (by decide) hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 h

theorem encapsHOut (stack : Nat) :
    PostOut (Scrubbed.encapsHContract abi stack) (Spec.MlKem.encapsHSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, e, f, rfl⟩ := vs6 hlen
    simp only [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    exact outs_congr (by decide) (by decide) hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 h

theorem encapsH1024Out (stack : Nat) :
    PostOut (Scrubbed.encapsH1024Contract abi stack) (Spec.MlKem1024.encapsHSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, e, f, rfl⟩ := vs6 hlen
    simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    exact outs_congr (by decide) (by decide) hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 h

/-- The key check's postcondition reads only the memory on entry. -/
theorem checkEkOut (stack : Nat) :
    PostOut (Spec.MlKem.checkEkContract abi stack) (Spec.MlKem.checkEkSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ x hlen _ h => by
    obtain ⟨a, rfl⟩ : ∃ a, vs = [a] := match vs, hlen with | [a], _ => ⟨a, rfl⟩
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr] _ _ m m₁ x at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr] _ _ m m₂ x
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    exact h

/-- ML-KEM-1024's. -/
theorem checkEk1024Out (stack : Nat) :
    PostOut (Spec.MlKem1024.checkEkContract abi stack) (Spec.MlKem1024.checkEkSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ x hlen _ h => by
    obtain ⟨a, rfl⟩ : ∃ a, vs = [a] := match vs, hlen with | [a], _ => ⟨a, rfl⟩
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr] _ _ m m₁ x at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr] _ _ m m₂ x
    dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
    exact h

/-! ## What the cleanup needs of the code

Stated once for the functions whose code `keygen_matrix` and `decaps_matrix`
share. -/

theorem keyGen_spSafe : Impl.MlKem.X86.Wipe.keyGen.all (fun i => !target.isa.writesSp i) = true := by sp_safe
theorem decaps_spSafe : Impl.MlKem.X86.Wipe.decaps.all (fun i => !target.isa.writesSp i) = true := by sp_safe
theorem keyGen1024_spSafe : Impl.MlKem.X86.Wipe.keyGen1024.all (fun i => !target.isa.writesSp i) = true := by
  sp_safe
theorem decaps1024_spSafe : Impl.MlKem.X86.Wipe.decaps1024.all (fun i => !target.isa.writesSp i) = true := by
  sp_safe
theorem keyGen_side : scrubFSide Impl.MlKem.X86.Wipe.keyGen [] 120 = true := by lit_decide
theorem decaps_side : scrubFSide Impl.MlKem.X86.Wipe.decaps [] 120 = true := by lit_decide
theorem keyGen1024_side : scrubFSide Impl.MlKem.X86.Wipe.keyGen1024 [] 120 = true := by lit_decide
theorem decaps1024_side : scrubFSide Impl.MlKem.X86.Wipe.decaps1024 [] 120 = true := by lit_decide

/-! ## Keeping the matrix

`vg_mlkem768_keygen_matrix` and `vg_mlkem768_decaps_matrix` (and ML-KEM-1024's)
are the code of `keygen` and `decaps`, which neither read nor write the bytes of
`dk` after the key: their proofs moved to the longer `dk`
(`Scrubbed.keyGenMatrix_verified`, `Scrubbed.decapsMatrix_verified`), under the
same cleanup. -/

theorem keyGenMatrixOut (stack : Nat) :
    PostOut (Scrubbed.keyGenMatrixContract abi stack) (Spec.MlKem.keyGenMatrixSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    obtain ⟨⟨h1, h3⟩, h2⟩ := h
    refine ⟨⟨?_, ?_⟩, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    · exact (outs_congr (Q := Spec.MlKem.Outcome _ x) (P := 1184) (R := 2400) (by decide) (by decide) hb.2.1
        (fun a ha => hb.2.2.1 a (Nat.le_trans ha (by decide : (2400 : Nat) ≤ 7016))) hb.2.2.2 ⟨h1, h2⟩).1
    · rw [← h3]
      exact (bytesAt_agree hb.2.2.1 (by decide) (o := 2400) (n := 4616) (by decide)).symm

theorem keyGenMatrix1024Out (stack : Nat) :
    PostOut (Scrubbed.keyGenMatrix1024Contract abi stack) (Spec.MlKem1024.keyGenMatrixSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    obtain ⟨⟨h1, h3⟩, h2⟩ := h
    refine ⟨⟨?_, ?_⟩, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    · exact (outs_congr (Q := Spec.MlKem.Outcome _ x) (P := 1568) (R := 3168) (by decide) (by decide) hb.2.1
        (fun a ha => hb.2.2.1 a (Nat.le_trans ha (by decide : (3168 : Nat) ≤ 11368))) hb.2.2.2 ⟨h1, h2⟩).1
    · rw [← h3]
      exact (bytesAt_agree hb.2.2.1 (by decide) (o := 3168) (n := 8200) (by decide)).symm

theorem decapsMatrixOut (stack : Nat) :
    PostOut (Scrubbed.decapsMatrixContract abi stack) (Spec.MlKem.decapsMatrixSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    exact out_congr (by decide) hb.2.2.1 hb.2.2.2 h

theorem decapsMatrix1024Out (stack : Nat) :
    PostOut (Scrubbed.decapsMatrix1024Contract abi stack) (Spec.MlKem1024.decapsMatrixSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
    exact out_congr (by decide) hb.2.2.1 hb.2.2.2 h

/-- Key generation's memory of arguments is zero below them. -/
theorem keyGenMem_low (x : Addr) (_ : 0 ≤ x.toNat) (hx : x.toNat < 0x5000) : KeyGen.satMem x = 0 := by
  have h1 : x ≠ 0x5009 := by rintro rfl; exact absurd hx (by decide)
  have h2 : x ≠ 0x500d := by rintro rfl; exact absurd hx (by decide)
  have h3 : x ≠ 0x5012 := by rintro rfl; exact absurd hx (by decide)
  simp only [KeyGen.satMem, h1, h2, h3, ↓reduceIte]

/-- Memory with the arguments `0x20000`, `0x1000`, `0x2000` and `0x10000` at `0x5004`. -/
def decapsMatrixMem : Mem := fun a =>
  if a = 0x5006 then 2 else if a = 0x5009 then 0x10 else if a = 0x500d then 0x20 else if a = 0x5012 then 1 else 0

/-- It is zero above the arguments. -/
theorem decapsMatrixMem_high (x : Addr) (hx : 0x6000 ≤ x.toNat) (_ : x.toNat < 2 ^ 64) : decapsMatrixMem x = 0 := by
  have h0 : x ≠ 0x5006 := by rintro rfl; exact absurd hx (by decide)
  have h1 : x ≠ 0x5009 := by rintro rfl; exact absurd hx (by decide)
  have h2 : x ≠ 0x500d := by rintro rfl; exact absurd hx (by decide)
  have h3 : x ≠ 0x5012 := by rintro rfl; exact absurd hx (by decide)
  simp only [decapsMatrixMem, h0, h1, h2, h3, ↓reduceIte]

theorem keyGenMatrix_sat : ∃ s, (Scrubbed.keyGenMatrixContract abi 120).pre s ∧ Room 1024 s := by
  refine ⟨satState KeyGen.satMem [⟨0, 64⟩] [⟨0x100, 1184⟩, ⟨0x1000, 7016⟩, ⟨0x10000, 26624⟩, ⟨0x5004, 16⟩], ?_, by decide⟩
  sig_apply_check
  · decide +kernel
  · sig_reduce [Scrubbed.keyGenMatrixContract, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, X86.abi,
      X86.argSlots, X86.argVal, X86.argBytes]
    sig_and_intros
    all_goals first
      | exact Scrubbed.flagZero_range _ rfl keyGenMem_low (by decide) (by decide) (by decide)
      | trivial
      | decide +kernel

theorem keyGenMatrix1024_sat : ∃ s, (Scrubbed.keyGenMatrix1024Contract abi 120).pre s ∧ Room 1024 s := by
  refine ⟨satState KeyGen.satMem [⟨0, 64⟩] [⟨0x100, 1568⟩, ⟨0x1000, 11368⟩, ⟨0x10000, 36352⟩, ⟨0x5004, 16⟩], ?_, by decide⟩
  sig_apply_check
  · decide +kernel
  · sig_reduce [Scrubbed.keyGenMatrix1024Contract, Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf,
      X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    sig_and_intros
    all_goals first
      | exact Scrubbed.flagZero_range _ rfl keyGenMem_low (by decide) (by decide) (by decide)
      | trivial
      | decide +kernel

theorem decapsMatrix_sat : ∃ s, (Scrubbed.decapsMatrixContract abi 120).pre s ∧ Room 1024 s := by
  refine ⟨satState decapsMatrixMem [⟨0x20000, 7016⟩, ⟨0x1000, 1088⟩] [⟨0x2000, 32⟩, ⟨0x10000, 26624⟩, ⟨0x5004, 16⟩],
    ?_, by decide⟩
  sig_apply_check
  · decide +kernel
  · sig_reduce [Scrubbed.decapsMatrixContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, X86.abi,
      X86.argSlots, X86.argVal, X86.argBytes]
    sig_and_intros
    all_goals first
      | exact .inl (Scrubbed.flagZero_range _ rfl decapsMatrixMem_high (by decide) (by decide) (by decide))
      | trivial
      | decide +kernel

theorem decapsMatrix1024_sat : ∃ s, (Scrubbed.decapsMatrix1024Contract abi 120).pre s ∧ Room 1024 s := by
  refine ⟨satState decapsMatrixMem [⟨0x20000, 11368⟩, ⟨0x1000, 1568⟩] [⟨0x2000, 32⟩, ⟨0x10000, 36352⟩, ⟨0x5004, 16⟩],
    ?_, by decide⟩
  sig_apply_check
  · decide +kernel
  · sig_reduce [Scrubbed.decapsMatrix1024Contract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
      X86.abi, X86.argSlots, X86.argVal, X86.argBytes]
    sig_and_intros
    all_goals first
      | exact .inl (Scrubbed.flagZero_range _ rfl decapsMatrixMem_high (by decide) (by decide) (by decide))
      | trivial
      | decide +kernel

theorem keyGenMatrixW : Verified target Impl.MlKem.X86.Wipe.keyGen (Scrubbed.keyGenMatrixContract abi 120) :=
  Scrubbed.keyGenMatrix_verified argRegions Proof.MlKem.X86.Wipe.keyGen_scrubbed
    (fun _ h s => by rw [abi_args_length h s]; decide)
    (fun s _ _ hs he => frame_reserved (noSp_of_all keyGen_spSafe) (of_scrubFSide keyGen_side).1
      (sp_of_pre (sig := Spec.MlKem.keyGenMatrixSig) hs (by decide) : 120 ≤ (s.gpr .esp).toNat) he)
    (keyGenMatrix_sat.imp fun _ h => h.1)

theorem keyGenMatrix1024W :
    Verified target Impl.MlKem.X86.Wipe.keyGen1024 (Scrubbed.keyGenMatrix1024Contract abi 120) :=
  Scrubbed.keyGenMatrix1024_verified argRegions Proof.MlKem.X86.Wipe.keyGen1024_scrubbed
    (fun _ h s => by rw [abi_args_length h s]; decide)
    (fun s _ _ hs he => frame_reserved (noSp_of_all keyGen1024_spSafe) (of_scrubFSide keyGen1024_side).1
      (sp_of_pre (sig := Spec.MlKem1024.keyGenMatrixSig) hs (by decide) : 120 ≤ (s.gpr .esp).toNat) he)
    (keyGenMatrix1024_sat.imp fun _ h => h.1)

theorem decapsMatrixW : Verified target Impl.MlKem.X86.Wipe.decaps (Scrubbed.decapsMatrixContract abi 120) :=
  Scrubbed.decapsMatrix_verified argRegions Proof.MlKem.X86.Wipe.decaps_scrubbed
    (decapsMatrix_sat.imp fun _ h => h.1)

theorem decapsMatrix1024W :
    Verified target Impl.MlKem.X86.Wipe.decaps1024 (Scrubbed.decapsMatrix1024Contract abi 120) :=
  Scrubbed.decapsMatrix1024_verified argRegions Proof.MlKem.X86.Wipe.decaps1024_scrubbed
    (decapsMatrix1024_sat.imp fun _ h => h.1)

/-! ## The memory the contracts read on entry -/

private theorem encapsH_local :
    LocalContract abi Spec.MlKem.encapsHSig fun n => Scrubbed.encapsHContract abi n := by
  x86_entry_local [Spec.MlKem.encapsHSig]

private theorem encapsH1024_local :
    LocalContract abi Spec.MlKem1024.encapsHSig fun n => Scrubbed.encapsH1024Contract abi n := by
  x86_entry_local [Spec.MlKem1024.encapsHSig]

private theorem encaps_local :
    LocalContract abi Spec.MlKem.encapsSig fun n => Scrubbed.encapsContract abi n := by
  x86_entry_local [Spec.MlKem.encapsSig]

private theorem encaps1024_local :
    LocalContract abi Spec.MlKem1024.encapsSig fun n => Scrubbed.encaps1024Contract abi n := by
  x86_entry_local [Spec.MlKem1024.encapsSig]

private theorem keyGenMatrix_local :
    LocalContract abi Spec.MlKem.keyGenMatrixSig fun n => Scrubbed.keyGenMatrixContract abi n := by
  x86_entry_local [Spec.MlKem.keyGenMatrixSig]

private theorem keyGenMatrix1024_local :
    LocalContract abi Spec.MlKem1024.keyGenMatrixSig fun n => Scrubbed.keyGenMatrix1024Contract abi n := by
  x86_entry_local [Spec.MlKem1024.keyGenMatrixSig]

private theorem decapsMatrix_local :
    LocalContract abi Spec.MlKem.decapsMatrixSig fun n => Scrubbed.decapsMatrixContract abi n := by
  x86_entry_local [Spec.MlKem.decapsMatrixSig]

private theorem decapsMatrix1024_local :
    LocalContract abi Spec.MlKem1024.decapsMatrixSig fun n => Scrubbed.decapsMatrix1024Contract abi n := by
  x86_entry_local [Spec.MlKem1024.decapsMatrixSig]

/-! ## The functions as emitted -/

/-- `encapsH_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsHContract`). -/
theorem encapsH_wiped :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.encapsH (Scrubbed.encapsHContract X86.abi (136 + 32)) 32 :=
  framedWipedOf (K := fun n => Scrubbed.encapsHContract abi n) encapsH_local
    (sat_grow (K := fun n => Scrubbed.encapsHContract abi n) .plain Proof.MlKem.X86.Wipe.encapsH_sat (hN := by decide)) <|
    verifiedScrubbedAll (api := Scrubbed.encapsHApi)
      { code := Impl.MlKem.X86.Wipe.encapsH, verified := Proof.MlKem.X86.Wipe.encapsH_scrubbed }
      (by exact encapsHOut _)

/-- `vg_mlkem768_encaps_h`. -/
theorem encapsH_scrubbed :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.encapsH (Spec.MlKem.encapsHContract X86.abi (136 + 32)) 32 :=
  Scrubbed.encapsH_spec encapsH_wiped id

/-- What it leaves in `scratch` is public. -/
theorem encapsH_public :
    Spec.MlKem.encapsHOut.Of X86.abi Impl.MlKem.X86.Fn.encapsH
      (Spec.MlKem.encapsHContract X86.abi (136 + 32)) :=
  Scrubbed.encapsH_public encapsH_wiped

/-- `encaps_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsContract`). -/
theorem encaps_wiped :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.encaps (Scrubbed.encapsContract X86.abi (120 + 32)) 32 :=
  framedWipedOf (K := fun n => Scrubbed.encapsContract abi n) encaps_local (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Scrubbed.encapsApi)
      { code := Impl.MlKem.X86.Wipe.encaps, verified := Proof.MlKem.X86.Wipe.encaps_scrubbed }
      (by exact encapsOut _)

/-- `vg_mlkem768_encaps`. -/
theorem encaps_scrubbed :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.encaps (Spec.MlKem.encapsContract X86.abi (120 + 32)) 32 :=
  Scrubbed.encaps_spec encaps_wiped id

/-- What it leaves in `scratch` is public. -/
theorem encaps_public :
    Spec.MlKem.encapsOut.Of X86.abi Impl.MlKem.X86.Fn.encaps
      (Spec.MlKem.encapsContract X86.abi (120 + 32)) :=
  Scrubbed.encaps_public encaps_wiped

/-- `vg_mlkem768_check_ek`. -/
theorem checkEk_scrubbed :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.checkEk (Spec.MlKem.checkEkContract X86.abi 16) 32 :=
  verifiedScrubbedAll (api := Spec.MlKem.checkEkApi)
    { code := Impl.MlKem.X86.checkEk, verified := Proof.MlKem.X86.CheckEk.verified }
    (by exact checkEkOut _)

/-- `encapsH1024_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsH1024Contract`). -/
theorem encapsH1024_wiped :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.encapsH1024 (Scrubbed.encapsH1024Contract X86.abi (136 + 32)) 32 :=
  framedWipedOf (K := fun n => Scrubbed.encapsH1024Contract abi n) encapsH1024_local
    (sat_grow (K := fun n => Scrubbed.encapsH1024Contract abi n) .plain Proof.MlKem.X86.Wipe.encapsH1024_sat (hN := by decide)) <|
    verifiedScrubbedAll (api := Scrubbed.encapsH1024Api)
      { code := Impl.MlKem.X86.Wipe.encapsH1024, verified := Proof.MlKem.X86.Wipe.encapsH1024_scrubbed }
      (by exact encapsH1024Out _)

/-- `vg_mlkem1024_encaps_h`. -/
theorem encapsH1024_scrubbed :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.encapsH1024 (Spec.MlKem1024.encapsHContract X86.abi (136 + 32)) 32 :=
  Scrubbed.encapsH1024_spec encapsH1024_wiped id

/-- What it leaves in `scratch` is public. -/
theorem encapsH1024_public :
    Spec.MlKem1024.encapsHOut.Of X86.abi Impl.MlKem.X86.Fn.encapsH1024
      (Spec.MlKem1024.encapsHContract X86.abi (136 + 32)) :=
  Scrubbed.encapsH1024_public encapsH1024_wiped

/-- `encaps1024_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encaps1024Contract`). -/
theorem encaps1024_wiped :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.encaps1024 (Scrubbed.encaps1024Contract X86.abi (120 + 32)) 32 :=
  framedWipedOf (K := fun n => Scrubbed.encaps1024Contract abi n) encaps1024_local (by x86_frame_sat) <|
    verifiedScrubbedAll (api := Scrubbed.encaps1024Api)
      { code := Impl.MlKem.X86.Wipe.encaps1024, verified := Proof.MlKem.X86.Wipe.encaps1024_scrubbed }
      (by exact encaps1024Out _)

/-- `vg_mlkem1024_encaps`. -/
theorem encaps1024_scrubbed :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.encaps1024 (Spec.MlKem1024.encapsContract X86.abi (120 + 32)) 32 :=
  Scrubbed.encaps1024_spec encaps1024_wiped id

/-- What it leaves in `scratch` is public. -/
theorem encaps1024_public :
    Spec.MlKem1024.encapsOut.Of X86.abi Impl.MlKem.X86.Fn.encaps1024
      (Spec.MlKem1024.encapsContract X86.abi (120 + 32)) :=
  Scrubbed.encaps1024_public encaps1024_wiped

/-- `vg_mlkem1024_check_ek`. -/
theorem checkEk1024_scrubbed :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.checkEk1024 (Spec.MlKem1024.checkEkContract X86.abi 16) 32 :=
  verifiedScrubbedAll (api := Spec.MlKem1024.checkEkApi)
    { code := Impl.MlKem1024.X86.checkEk, verified := Proof.MlKem1024.X86.CheckEk.verified }
    (by exact checkEk1024Out _)

/-- `keyGen` with `dk` followed by the matrix, with the bytes of `scratch` it zeroes. -/
theorem keyGenMatrix_wiped :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.keyGen (Scrubbed.keyGenMatrixContract X86.abi (120 + 32)) 32 :=
  framedWipedOf (K := fun n => Scrubbed.keyGenMatrixContract abi n) keyGenMatrix_local
    (sat_grow (K := fun n => Scrubbed.keyGenMatrixContract abi n) .plain keyGenMatrix_sat (hN := by decide)) <|
    verifiedScrubbedAll (api := Scrubbed.keyGenMatrixApi)
      { code := Impl.MlKem.X86.Wipe.keyGen, verified := keyGenMatrixW, spSafe := keyGen_spSafe }
      (by exact keyGenMatrixOut _) keyGen_side

/-- `vg_mlkem768_keygen_matrix`. -/
theorem keyGenMatrix_scrubbed :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.keyGen (Spec.MlKem.keyGenMatrixContract X86.abi (120 + 32)) 32 :=
  Scrubbed.keyGenMatrix_spec keyGenMatrix_wiped id

/-- What it leaves in `scratch` is public. -/
theorem keyGenMatrix_public :
    Spec.MlKem.keyGenMatrixOut.Of X86.abi Impl.MlKem.X86.Fn.keyGen (Spec.MlKem.keyGenMatrixContract X86.abi (120 + 32)) :=
  Scrubbed.keyGenMatrix_public keyGenMatrix_wiped

/-- `decaps` with `dk` followed by the matrix, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix_wiped :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.decaps (Scrubbed.decapsMatrixContract X86.abi (120 + 32)) 32 :=
  framedWipedOf (K := fun n => Scrubbed.decapsMatrixContract abi n) decapsMatrix_local
    (sat_grow (K := fun n => Scrubbed.decapsMatrixContract abi n) .plain decapsMatrix_sat (hN := by decide)) <|
    verifiedScrubbedAll (api := Scrubbed.decapsMatrixApi)
      { code := Impl.MlKem.X86.Wipe.decaps, verified := decapsMatrixW, spSafe := decaps_spSafe }
      (by exact decapsMatrixOut _) decaps_side

/-- `vg_mlkem768_decaps_matrix`. -/
theorem decapsMatrix_scrubbed :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.decaps (Spec.MlKem.decapsMatrixContract X86.abi (120 + 32)) 32 :=
  Scrubbed.decapsMatrix_spec decapsMatrix_wiped id

/-- What it leaves in `scratch` is public. -/
theorem decapsMatrix_public :
    Spec.MlKem.decapsMatrixOut.Of X86.abi Impl.MlKem.X86.Fn.decaps (Spec.MlKem.decapsMatrixContract X86.abi (120 + 32)) :=
  Scrubbed.decapsMatrix_public decapsMatrix_wiped

/-- `keyGen1024` with `dk` followed by the matrix, with the bytes of `scratch` it zeroes. -/
theorem keyGenMatrix1024_wiped :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.keyGen1024 (Scrubbed.keyGenMatrix1024Contract X86.abi (120 + 32)) 32 :=
  framedWipedOf (K := fun n => Scrubbed.keyGenMatrix1024Contract abi n) keyGenMatrix1024_local
    (sat_grow (K := fun n => Scrubbed.keyGenMatrix1024Contract abi n) .plain keyGenMatrix1024_sat (hN := by decide)) <|
    verifiedScrubbedAll (api := Scrubbed.keyGenMatrix1024Api)
      { code := Impl.MlKem.X86.Wipe.keyGen1024, verified := keyGenMatrix1024W, spSafe := keyGen1024_spSafe }
      (by exact keyGenMatrix1024Out _) keyGen1024_side

/-- `vg_mlkem1024_keygen_matrix`. -/
theorem keyGenMatrix1024_scrubbed :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.keyGen1024 (Spec.MlKem1024.keyGenMatrixContract X86.abi (120 + 32)) 32 :=
  Scrubbed.keyGenMatrix1024_spec keyGenMatrix1024_wiped id

/-- What it leaves in `scratch` is public. -/
theorem keyGenMatrix1024_public :
    Spec.MlKem1024.keyGenMatrixOut.Of X86.abi Impl.MlKem.X86.Fn.keyGen1024 (Spec.MlKem1024.keyGenMatrixContract X86.abi (120 + 32)) :=
  Scrubbed.keyGenMatrix1024_public keyGenMatrix1024_wiped

/-- `decaps1024` with `dk` followed by the matrix, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix1024_wiped :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.decaps1024 (Scrubbed.decapsMatrix1024Contract X86.abi (120 + 32)) 32 :=
  framedWipedOf (K := fun n => Scrubbed.decapsMatrix1024Contract abi n) decapsMatrix1024_local
    (sat_grow (K := fun n => Scrubbed.decapsMatrix1024Contract abi n) .plain decapsMatrix1024_sat (hN := by decide)) <|
    verifiedScrubbedAll (api := Scrubbed.decapsMatrix1024Api)
      { code := Impl.MlKem.X86.Wipe.decaps1024, verified := decapsMatrix1024W, spSafe := decaps1024_spSafe }
      (by exact decapsMatrix1024Out _) decaps1024_side

/-- `vg_mlkem1024_decaps_matrix`. -/
theorem decapsMatrix1024_scrubbed :
    VerifiedScrubbed target Impl.MlKem.X86.Fn.decaps1024 (Spec.MlKem1024.decapsMatrixContract X86.abi (120 + 32)) 32 :=
  Scrubbed.decapsMatrix1024_spec decapsMatrix1024_wiped id

/-- What it leaves in `scratch` is public. -/
theorem decapsMatrix1024_public :
    Spec.MlKem1024.decapsMatrixOut.Of X86.abi Impl.MlKem.X86.Fn.decaps1024 (Spec.MlKem1024.decapsMatrixContract X86.abi (120 + 32)) :=
  Scrubbed.decapsMatrix1024_public decapsMatrix1024_wiped

end VG.Proof.MlKem.X86.Scrub
