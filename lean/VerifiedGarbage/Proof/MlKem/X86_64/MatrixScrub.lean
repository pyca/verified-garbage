module

public import VerifiedGarbage.Proof.MlKem.X86_64.KemScrub
public import VerifiedGarbage.Proof.MlKem.MatrixWiden
import VerifiedGarbage.Proof.MlKem.X86_64.CallWipe
import VerifiedGarbage.Proof.Framework.X86_64.WidenArg
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-KEM's key generation and decapsulation with a longer `dk`, on x86-64

`vg_mlkem*_keygen_matrix` and `vg_mlkem*_decaps_matrix` as the code of
`keygen` and `decaps` (`Impl.MlKem.X86_64.Fn`), which keeps no matrix: their
proofs before the cleanup move to the longer `dk`
(`Scrubbed.keyGenMatrix_verified`, …), and the cleanup applies to them as it
does to `keygen` and `decaps` (`KemScrub`). Key generation leaves the bytes
after the key as they were: its code never writes `rsp` and uses at most
the 56 bytes of stack its contract reserves (`keyGenW_depth`), so it writes
only its regions and that stack (`frame_reserved`).
-/

-- separate module: the registration file imports it, and its proofs need none of `KemScrub`'s evaluation

@[expose] public section

namespace VG.Proof.MlKem.X86_64.MatrixScrub

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64 VG.Impl.CallWipe.X86_64
open VG.Proof.MlKem.X86_64.KemScrub
open VG.Proof.Zeroize.X86_64 (ZeroizeImpl)
open VG.Proof.MlKem.Scrubbed (vs4 wipe4)
open VG.Spec.Sha3 (bytesAt)

/-! ## The stack the code uses -/

theorem depth_of_fill {k : Nat} {n : String → Nat} {a b : Prog isa} (hf : Fill k n a b)
    (ha : stubSide a VecLevel.sse.level n 56 [] = true) : b.x86_64Depth ≤ 56 := by
  simp only [stubSide, Bool.and_eq_true, decide_eq_true_eq] at ha
  exact Nat.le_trans hf.depth_leH ha.1.1

theorem keyGenW_depth (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.keyGenW v.callee v.suffix z.name z.code).x86_64Depth ≤ 56 :=
  depth_of_fill (by unfold Impl.MlKem.X86_64.keyGenW
                    exact callWipe_fill _ _ _ _ (body_side z v.sides.keyGen) (z_side v z)) stub_rcx

theorem keyGen1024W_depth (v : Sample4Impl) (z : ZeroizeImpl) :
    (Impl.MlKem.X86_64.keyGen1024W v.callee v.suffix z.name z.code).x86_64Depth ≤ 56 := by
  rcases wiped1024_cases v.callee with e | e
  · exact depth_of_fill (by unfold Impl.MlKem.X86_64.keyGen1024W
                            exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGen1024) (z_side v z)) stub_rcx16
  · exact depth_of_fill (by unfold Impl.MlKem.X86_64.keyGen1024W
                            exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGen1024) (z_side v z)) stub_rcx32

/-! ## States satisfying the preconditions -/

/-- A state satisfying `keygen_matrix`'s precondition, with keys of `ekLen`
and `dkLen` bytes and `scr` bytes of working space. -/
def keyGenMatrixSat (ekLen dkLen scr : Nat) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x20000 | .rcx => 0x10000 | .rsp => 0x80000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 64⟩]
  wr := [⟨0x2000, ekLen⟩, ⟨0x20000, dkLen⟩, ⟨0x10000, scr⟩]

/-- A state satisfying `decaps_matrix`'s precondition, with keys of `dkLen`
bytes, ciphertexts of `ctLen` bytes and `scr` bytes of working space. -/
def decapsMatrixSat (dkLen ctLen scr : Nat) : State where
  gpr r := match r with
    | .rdi => 0x20000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x10000 | .rsp => 0x80000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x20000, dkLen⟩, ⟨0x2000, ctLen⟩]
  wr := [⟨0x3000, 32⟩, ⟨0x10000, scr⟩]

/-! ## What the postconditions read -/

theorem keyGenMatrixOut (stack w : Nat) :
    Scrub.PostOut (Scrubbed.keyGenMatrixContract X86_64.abi stack w)
      (Spec.MlKem.keyGenMatrixSig.retBits 64) :=
  Scrub.postOut_of_local Scrub.ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.keyGenMatrixPost, Scrubbed.keyGenPost] at h ⊢
    obtain ⟨⟨h1, ht⟩, h2⟩ := h
    refine ⟨⟨?_, ?_⟩, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    · rw [← bytesAt_agree0 hb.2.1 (by decide) (n := 1184) (by decide),
        ← bytesAt_agree0 hb.2.2.1 (by decide) (n := 2400) (by decide)]
      exact h1
    · rw [← ht]
      exact (bytesAt_agree hb.2.2.1 (by decide) (o := 2400) (n := 4616) (by decide)).symm

theorem decapsMatrixOut (stack w : Nat) :
    Scrub.PostOut (Scrubbed.decapsMatrixContract X86_64.abi stack w)
      (Spec.MlKem.decapsMatrixSig.retBits 64) :=
  Scrub.postOut_of_local Scrub.ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.decapsPost] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.2.2.1 (by decide) (n := 32) (by decide)]
    exact h1

/-! ## ML-KEM-768 -/

theorem keyGenMatrixW (v : Sample4Impl) (z : ZeroizeImpl) :
    Verified X86_64.target (Impl.MlKem.X86_64.keyGenW v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrixContract X86_64.abi 56) :=
  Scrubbed.keyGenMatrix_verified argRegions (Proof.MlKem.X86_64.keyGenW_scrubbed v z)
    (fun _ h s => by rw [abi_args_length h (by decide) s]; decide)
    (fun _ _ _ _ he => frame_reserved (SpSafe.of_all (Proof.MlKem.X86_64.keyGenW_spSafe v z))
      (keyGenW_depth v z) (by decide) he)
    ⟨keyGenMatrixSat 1184 7016 32768, by
      sig_pre [Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Spec.MlKem.Params.ekLen,
        Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen,
        Spec.MlKem.mlKem768, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩

theorem decapsMatrixW (v : Sample4Impl) (z : ZeroizeImpl) :
    Verified X86_64.target (Impl.MlKem.X86_64.decapsW v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrixContract X86_64.abi 56) :=
  Scrubbed.decapsMatrix_verified argRegions (Proof.MlKem.X86_64.decapsW_scrubbed v z)
    ⟨decapsMatrixSat 7016 1088 32768, by
      sig_pre [Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Spec.MlKem.Params.ctLen,
        Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen,
        Spec.MlKem.mlKem768, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact .inl (Scrubbed.flagZero_zeros _ _ _ rfl) | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩

/-- `keyGenMatrix_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem keyGenMatrix_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrixContract X86_64.abi 56) 32 :=
  verifiedScrubbedAllFill (api := Scrubbed.keyGenMatrixApi)
    { code := Impl.MlKem.X86_64.keyGenW v.callee v.suffix z.name z.code
      verified := keyGenMatrixW v z
      spSafe := Proof.MlKem.X86_64.keyGenW_spSafe v z } _ (keyGenMatrixOut _ _)
    (by unfold Impl.MlKem.X86_64.keyGenW; exact callWipe_fill _ _ _ _ (body_side z v.sides.keyGen) (z_side v z))
    (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx)

/-- `Spec.MlKem.keyGenMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem keyGenMatrix_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.keyGenMatrixApi.contract X86_64.abi 56) 32 :=
  Scrubbed.keyGenMatrix_spec (keyGenMatrix_wiped v z) id

/-- What it leaves in `scratch` and after the key is public. -/
theorem keyGenMatrix_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem.keyGenMatrixOut.Of X86_64.abi (Impl.MlKem.X86_64.Fn.keyGen (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.keyGenMatrixApi.contract X86_64.abi 56) :=
  Scrubbed.keyGenMatrix_public (keyGenMatrix_wiped v z)

/-- `decapsMatrix_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrixContract X86_64.abi 56) 32 :=
  verifiedScrubbedAllFill (api := Scrubbed.decapsMatrixApi)
    { code := Impl.MlKem.X86_64.decapsW v.callee v.suffix z.name z.code
      verified := decapsMatrixW v z
      spSafe := Proof.MlKem.X86_64.decapsW_spSafe v z } _ (decapsMatrixOut _ _)
    (by unfold Impl.MlKem.X86_64.decapsW; exact callWipe_fill _ _ _ _ (body_side z v.sides.decaps) (z_side v z))
    (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx)

/-- `Spec.MlKem.decapsMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem decapsMatrix_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.decapsMatrixApi.contract X86_64.abi 56) 32 :=
  Scrubbed.decapsMatrix_spec (decapsMatrix_wiped v z) id

/-- What it leaves in `scratch` is public. -/
theorem decapsMatrix_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem.decapsMatrixOut.Of X86_64.abi (Impl.MlKem.X86_64.Fn.decaps (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem.decapsMatrixApi.contract X86_64.abi 56) :=
  Scrubbed.decapsMatrix_public (decapsMatrix_wiped v z)

/-! ## ML-KEM-1024 -/

theorem keyGenMatrix1024Out (stack w : Nat) :
    Scrub.PostOut (Scrubbed.keyGenMatrix1024Contract X86_64.abi stack w)
      (Spec.MlKem1024.keyGenMatrixSig.retBits 64) :=
  Scrub.postOut_of_local Scrub.ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.keyGenMatrix1024Post,
      Scrubbed.keyGen1024Post] at h ⊢
    obtain ⟨⟨h1, ht⟩, h2⟩ := h
    refine ⟨⟨?_, ?_⟩, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    · rw [← bytesAt_agree0 hb.2.1 (by decide) (n := 1568) (by decide),
        ← bytesAt_agree0 hb.2.2.1 (by decide) (n := 3168) (by decide)]
      exact h1
    · rw [← ht]
      exact (bytesAt_agree hb.2.2.1 (by decide) (o := 3168) (n := 8200) (by decide)).symm

theorem decapsMatrix1024Out (stack w : Nat) :
    Scrub.PostOut (Scrubbed.decapsMatrix1024Contract X86_64.abi stack w)
      (Spec.MlKem1024.decapsMatrixSig.retBits 64) :=
  Scrub.postOut_of_local Scrub.ScrubAbi.plain fun vs m m₁ m₂ x hlen hb h => by
    obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
    simp only [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Sig.bufs_array, Sig.bufs_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul,
      Spec.MlKem.Params.ctLen, Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen,
      Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem1024] at hb
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
    dsimp only [Curry.apply, ArgWord.ofRaw, Scrubbed.wipe4, Scrubbed.decaps1024Post] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
    rw [← bytesAt_agree0 hb.2.2.1 (by decide) (n := 32) (by decide)]
    exact h1

theorem keyGenMatrix1024W (v : Sample4Impl) (z : ZeroizeImpl) :
    Verified X86_64.target (Impl.MlKem.X86_64.keyGen1024W v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrix1024Contract X86_64.abi 56 (Impl.MlKem.X86_64.wiped1024 v.callee)) :=
  Scrubbed.keyGenMatrix1024_verified argRegions (Proof.MlKem.X86_64.keyGen1024W_scrubbed v z)
    (fun _ h s => by rw [abi_args_length h (by decide) s]; decide)
    (fun _ _ _ _ he => frame_reserved (SpSafe.of_all (Proof.MlKem.X86_64.keyGen1024W_spSafe v z))
      (keyGen1024W_depth v z) (by decide) he)
    ⟨keyGenMatrixSat 1568 11368 49152, by
      sig_pre [Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, Spec.MlKem.Params.ekLen,
        Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen,
        Spec.MlKem.mlKem1024, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact Scrubbed.flagZero_zeros _ _ _ rfl | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩

theorem decapsMatrix1024W (v : Sample4Impl) (z : ZeroizeImpl) :
    Verified X86_64.target (Impl.MlKem.X86_64.decaps1024W v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrix1024Contract X86_64.abi 56 (Impl.MlKem.X86_64.wipedEnc1024 v.callee)) :=
  Scrubbed.decapsMatrix1024_verified argRegions (Proof.MlKem.X86_64.decaps1024W_scrubbed v z)
    ⟨decapsMatrixSat 11368 1568 49152, by
      sig_pre [Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, Spec.MlKem.Params.ctLen,
        Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen,
        Spec.MlKem.mlKem1024, X86_64.abi, VG.X86_64.argRegs]
      sig_and_intros
      all_goals first | exact .inl (Scrubbed.flagZero_zeros _ _ _ rfl) | exact Region.disjoint_of_sep (by decide) | rfl | decide⟩

/-- `keyGenMatrix1024_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem keyGenMatrix1024_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen1024 (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.keyGenMatrix1024Contract X86_64.abi 56 (Impl.MlKem.X86_64.wiped1024 v.callee)) 32 := by
  rcases wiped1024_cases v.callee with e | e
  · exact verifiedScrubbedAllFill (api := Scrubbed.keyGenMatrix1024Api (Impl.MlKem.X86_64.wiped1024 v.callee))
      { code := Impl.MlKem.X86_64.keyGen1024W v.callee v.suffix z.name z.code
        verified := keyGenMatrix1024W v z
        spSafe := Proof.MlKem.X86_64.keyGen1024W_spSafe v z } _ (keyGenMatrix1024Out _ _)
      (by unfold Impl.MlKem.X86_64.keyGen1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGen1024) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx16)
  · exact verifiedScrubbedAllFill (api := Scrubbed.keyGenMatrix1024Api (Impl.MlKem.X86_64.wiped1024 v.callee))
      { code := Impl.MlKem.X86_64.keyGen1024W v.callee v.suffix z.name z.code
        verified := keyGenMatrix1024W v z
        spSafe := Proof.MlKem.X86_64.keyGen1024W_spSafe v z } _ (keyGenMatrix1024Out _ _)
      (by unfold Impl.MlKem.X86_64.keyGen1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.keyGen1024) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx32)

/-- `Spec.MlKem1024.keyGenMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem keyGenMatrix1024_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.keyGen1024 (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.keyGenMatrixApi.contract X86_64.abi 56) 32 :=
  Scrubbed.keyGenMatrix1024_spec (keyGenMatrix1024_wiped v z) id

/-- What it leaves in `scratch` and after the key is public. -/
theorem keyGenMatrix1024_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.keyGenMatrixOut.Of X86_64.abi
      (Impl.MlKem.X86_64.Fn.keyGen1024 (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.keyGenMatrixApi.contract X86_64.abi 56) :=
  Scrubbed.keyGenMatrix1024_public (keyGenMatrix1024_wiped v z)

/-- `decapsMatrix1024_scrubbed`, with the bytes of `scratch` it zeroes. -/
theorem decapsMatrix1024_wiped (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps1024 (level v z) v.callee v.suffix z.name z.code)
      (Scrubbed.decapsMatrix1024Contract X86_64.abi 56 (Impl.MlKem.X86_64.wipedEnc1024 v.callee)) 32 := by
  rcases wipedEnc1024_cases v.callee with e | e
  · exact verifiedScrubbedAllFill (api := Scrubbed.decapsMatrix1024Api (Impl.MlKem.X86_64.wipedEnc1024 v.callee))
      { code := Impl.MlKem.X86_64.decaps1024W v.callee v.suffix z.name z.code
        verified := decapsMatrix1024W v z
        spSafe := Proof.MlKem.X86_64.decaps1024W_spSafe v z } _ (decapsMatrix1024Out _ _)
      (by unfold Impl.MlKem.X86_64.decaps1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.decaps1024) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx16)
  · exact verifiedScrubbedAllFill (api := Scrubbed.decapsMatrix1024Api (Impl.MlKem.X86_64.wipedEnc1024 v.callee))
      { code := Impl.MlKem.X86_64.decaps1024W v.callee v.suffix z.name z.code
        verified := decapsMatrix1024W v z
        spSafe := Proof.MlKem.X86_64.decaps1024W_spSafe v z } _ (decapsMatrix1024Out _ _)
      (by unfold Impl.MlKem.X86_64.decaps1024W; exact callWipe_fillE _ e _ _ (body_side z v.sides.decaps1024) (z_side v z))
      (Nat.zero_le _) (Nat.le_refl _) (ha := stub_rcx32)

/-- `Spec.MlKem1024.decapsMatrixApi`'s function as emitted over `v` and `z` meets its contract in
constant time and returns without secret residue. -/
theorem decapsMatrix1024_scrubbed (v : Sample4Impl) (z : ZeroizeImpl) :
    VerifiedScrubbed target (Impl.MlKem.X86_64.Fn.decaps1024 (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.decapsMatrixApi.contract X86_64.abi 56) 32 :=
  Scrubbed.decapsMatrix1024_spec (decapsMatrix1024_wiped v z) id

/-- What it leaves in `scratch` is public. -/
theorem decapsMatrix1024_public (v : Sample4Impl) (z : ZeroizeImpl) :
    Spec.MlKem1024.decapsMatrixOut.Of X86_64.abi
      (Impl.MlKem.X86_64.Fn.decaps1024 (level v z) v.callee v.suffix z.name z.code)
      (Spec.MlKem1024.decapsMatrixApi.contract X86_64.abi 56) :=
  Scrubbed.decapsMatrix1024_public (decapsMatrix1024_wiped v z)

end VG.Proof.MlKem.X86_64.MatrixScrub
