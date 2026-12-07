module

public import VerifiedGarbage.Proof.MlKem.Scrubbed
public import VerifiedGarbage.Spec.MlKem.Matrix
public import VerifiedGarbage.Proof.Framework.WidenArg
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.MlKem.Bits

/-!
# ML-KEM's key generation and decapsulation with a longer `dk`, from theirs

`vg_mlkem*_keygen_matrix` and `vg_mlkem*_decaps_matrix`
(`Spec/MlKem/Matrix.lean`) take `dk` followed by room for the matrix `Â`
and its flag. An implementation that does not keep the matrix is the code of
`keygen` and `decaps`, which reads and writes only the key, the first
`dkLen` bytes: their proofs move to the longer `dk`
(`ArgRegions.verified_widenArg`), the code running as it does with `dk`'s
region narrowed to the key. Key generation then leaves the bytes after the
key as they were (`ArgRegions.tail_frame`, from what the code writes, which
each target states: `hframe`), which `MatrixLeft` allows; decapsulation
samples `Â` itself, as `decaps` does.

The contracts here are those of `Spec/MlKem/Matrix.lean` leaving the first
`w` bytes of `scratch` zero and the others unchanged, as `Scrubbed`'s are
those of `Spec/MlKem/` (`keyGenMatrixContract`, …), so that each target's
cleanup of the code applies to them as it does to `keygen` and `decaps`;
key generation's also says that it leaves the bytes after the key as they
were. They imply the contracts of `Spec/MlKem/Matrix.lean`
(`keyGenMatrix_spec`, …), and that what is left in `scratch` and after the
key is public (`keyGenMatrix_public`, …).
-/

@[expose] public section

namespace VG.Proof.MlKem.Scrubbed

open VG.Spec.MlKem (Outcome leakRho MatrixFlagZero MatrixGiven)
open VG.Spec.Sha3 (bytesAt)

/-! ## The bytes after the key -/

/-- Memory that agrees with `m` on the bytes of `⟨dk, k + l⟩` after the
first `k` holds the same `l` bytes at `dk + k`. -/
theorem bytesAt_tail {m m' : Mem} {dk : Addr} {k l : Nat} (hkl : k + l < 2 ^ 64)
    (h : ∀ x, (⟨dk, k + l⟩ : Region).Contains x 1 → ¬ (⟨dk, k⟩ : Region).Contains x 1 → m' x = m x) :
    bytesAt m' (dk + BitVec.ofNat 64 k) l = bytesAt m (dk + BitVec.ofNat 64 k) l := by
  unfold bytesAt
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have e : (dk + BitVec.ofNat 64 k + BitVec.ofNat 64 i - dk).toNat = k + i := by
    rw [BitVec.add_assoc, Offset.add_sub_cancel_left, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_using [hkl, hi])]
  apply h <;> simp only [Region.Contains, e] <;> omega_using [hi]

/-- `leakRho a ++ leakRho t` determines `leakRho a` among lists `t` of the same length. -/
theorem leak_left {a₁ a₂ t₁ t₂ : List Byte} (ht : t₁.length = t₂.length)
    (h : leakRho a₁ ++ leakRho t₁ = leakRho a₂ ++ leakRho t₂) : leakRho a₁ = leakRho a₂ :=
  (List.append_inj' h (by simp only [leakRho, List.length_map, ht])).1

theorem bytesAt_length (m : Mem) (p : Addr) (n : Nat) : (bytesAt m p n).length = n := by
  simp [bytesAt]

/-- Zero memory holds the flag zero after the matrix. -/
theorem flagZero_zeros (p : Spec.MlKem.Params) (a : Addr) (n : Nat) (hn : n = p.matrixLen + 8) :
    MatrixFlagZero p (bytesAt (fun _ => 0) a n) := by
  subst hn
  simp only [MatrixFlagZero, bytesAt, List.map_const', List.length_range, List.drop_replicate,
    Nat.add_sub_cancel_left]

/-- Memory zero in `[lo, hi)` holds the flag zero after a matrix there. -/
theorem flagZero_range (p : Spec.MlKem.Params) {m : Mem} {a : Addr} {n lo hi : Nat} (hn : n = p.matrixLen + 8)
    (hm : ∀ x : Addr, lo ≤ x.toNat → x.toNat < hi → m x = 0) (hl : lo ≤ a.toNat) (hh : a.toNat + n ≤ hi)
    (hw : a.toNat + n ≤ 2 ^ 64) : MatrixFlagZero p (bytesAt m a n) := by
  have : bytesAt m a n = bytesAt (fun _ => 0) a n := by
    unfold bytesAt
    refine List.map_congr_left fun i hi' => ?_
    have := List.mem_range.mp hi'
    have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega_using [this, hw]
    exact hm _ (by omega_using [e, hl]) (by omega_using [e, hh, this])
  rw [this]
  exact flagZero_zeros p a n hn

/-- The parameters before `dk` of `keygen`'s signature are arrays. -/
theorem allArrays_seed_ek (ek : Nat) :
    AllArrays [("seed", .array false .u8 64), ("ek", .array true .u8 ek)] := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨_, _, _, rfl⟩

theorem allArrays_nil : AllArrays [] := fun _ h => nomatch h

/-! ## ML-KEM-768 -/

theorem applyKM {α : Type} (pb : Nat) (F : Addr → Addr → Addr → Addr → α) (vs : List (BitVec 64)) :
    Curry.apply (Spec.MlKem.keyGenMatrixSig.words pb) F vs =
      F (vs.getD 0 0) (vs.getD 1 0) (vs.getD 2 0) (vs.getD 3 0) := apply4 F vs

/-- `keyGenPost`, and the 4616 bytes after the key in `dk` as they were. -/
def keyGenMatrixPost (pb : Nat) : Spec.MlKem.keyGenMatrixSig.Post pb := fun seed ek dk scratch m m' r =>
  keyGenPost pb seed ek dk scratch m m' r ∧ bytesAt m' (dk + 2400) 4616 = bytesAt m (dk + 2400) 4616

/-- `keyGenMatrixPost`, and the first `w` bytes of `scratch` zero on return, the others unchanged. -/
def keyGenMatrixContract {M : ISA} (A : Abi M) (stack : Nat := 0) (w : Nat := 32768) : Contract M :=
  Spec.MlKem.keyGenMatrixSig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero Spec.MlKem.mlKem768 (bytesAt m (dk + 2400) 4616))
    (post := wipe4 w 32768 (keyGenMatrixPost A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem768 (bytesAt m seed 32)) ++
        leakRho (bytesAt m (dk + 2400) 4616))

/-- `Spec.MlKem.keyGenMatrixApi` with that contract: the forms that clean up a function's code
take an `Api`. -/
def keyGenMatrixApi (w : Nat := 32768) : Api :=
  { Spec.MlKem.keyGenMatrixApi with contracts := some fun A stack => keyGenMatrixContract A stack w }

/-- `decapsPost`, of the key in the first 2400 bytes of `dk`. -/
def decapsMatrixContract {M : ISA} (A : Abi M) (stack : Nat := 0) (w : Nat := 32768) : Contract M :=
  Spec.MlKem.decapsMatrixSig.contract A
    (pre := fun dk _ct _key _scratch m =>
      MatrixGiven Spec.MlKem.mlKem768 (Spec.MlKem.dkRho Spec.MlKem.mlKem768 (bytesAt m dk 2400))
        (bytesAt m (dk + 2400) 4616))
    (post := wipe4 w 32768 (decapsPost A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun dk _ct _key _scratch m =>
      leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem768 (bytesAt m dk 2400)) ++
        leakRho (bytesAt m (dk + 2400) 4616))

/-- `Spec.MlKem.decapsMatrixApi` with that contract. -/
def decapsMatrixApi (w : Nat := 32768) : Api :=
  { Spec.MlKem.decapsMatrixApi with contracts := some fun A stack => decapsMatrixContract A stack w }

/-- `decapsPost`, of the key in the first 2400 bytes of `dk`, for the bytes
after it `P` holds of: a target's body of `decaps_matrix`, which a wipe of
`scratch` then calls (`decapsMatrixContract`), proven of `MatrixGiven`, or of
`MatrixOf` where it reads `Â`. -/
def decapsMatrixBodyContract {M : ISA} (A : Abi M) (stack : Nat := 0)
    (P : List Byte → List Byte → Prop := MatrixGiven Spec.MlKem.mlKem768) : Contract M :=
  Spec.MlKem.decapsMatrixSig.contract A
    (pre := fun dk _ct _key _scratch m =>
      P (Spec.MlKem.dkRho Spec.MlKem.mlKem768 (bytesAt m dk 2400)) (bytesAt m (dk + 2400) 4616))
    (post := decapsPost A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun dk _ct _key _scratch m =>
      leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem768 (bytesAt m dk 2400)) ++
        leakRho (bytesAt m (dk + 2400) 4616))

section
variable {T : Target} {A : Abi T.isa} (G : ArgRegions T A) {c : Prog T.isa} {stack w : Nat}

/-- `keyGenContract`'s proof, with `dk` followed by the matrix, its bytes
left as they were: the code writes only within its regions and the stack it
reserves (`hframe`). -/
theorem keyGenMatrix_verified (h : Verified T c (keyGenContract A stack w))
    (hl : ∀ vals, A.args ((Proof.MlKem.keyGenSig.words A.ptrBits).map (·.bits A.ptrBits)) = some vals →
      ∀ s, 2 < (vals s).length)
    (hframe : ∀ s t s₁, (keyGenMatrixContract A stack w).pre s →
      Exec T.isa c (G.narrowArg Proof.MlKem.keyGenSig true s) t s₁ →
      Frame (G.R.wr (G.narrowArg Proof.MlKem.keyGenSig true s) ++ A.reserved stack s) (A.mem s) (A.mem s₁))
    (hsat : ∃ s, (keyGenMatrixContract A stack w).pre s) :
    Verified T c (keyGenMatrixContract A stack w) := by
  refine G.verified_widenArg (ps₁ := [("seed", .array false .u8 64), ("ek", .array true .u8 1184)])
    (nm := "dk") (w := true) (e := .u8) (n := 2400) (n' := 7016)
    (ps₂ := [("scratch", .array true .u64 4096)]) (ret := some .u32) (by decide)
    (allArrays_seed_ek 1184) h (fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial) ?_ ?_ hsat
  · intro vs₁ vs₂ m₁ m₂ hf
    change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₁ m₁ =
      Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₂ m₂ at hf ⊢
    rw [apply4, apply4] at hf ⊢
    exact leak_left (by rw [bytesAt_length, bytesAt_length]) hf
  · intro s t s₁ hs he hq
    refine G.post_narrowArg hs (fun vals hv hp => ?_) hq
    have ht := bytesAt_tail (m := A.mem s) (m' := A.mem s₁) (dk := (vals s).getD 2 0)
      (k := 2400) (l := 4616) (by decide) fun x hx hxn =>
        G.tail_frame (allArrays_seed_ek 1184) hs (hframe s t s₁ hs he) hv (hl vals hv s) hx hxn
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s) _ _ _ at hp
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s) _ _ _
    rw [apply4] at hp ⊢
    dsimp only [wipe4, keyGenMatrixPost] at hp ⊢
    exact ⟨⟨hp.1, ht⟩, hp.2⟩

include G in
/-- `decapsContract`'s proof, with `dk` followed by the matrix, which it
does not read. -/
theorem decapsMatrix_verified (h : Verified T c (decapsContract A stack w))
    (hsat : ∃ s, (decapsMatrixContract A stack w).pre s) :
    Verified T c (decapsMatrixContract A stack w) := by
  refine G.verified_widenArg (ps₁ := []) (nm := "dk") (w := false) (e := .u8) (n := 2400) (n' := 7016)
    (ps₂ := [("ct", .array false .u8 1088), ("key", .array true .u8 32), ("scratch", .array true .u64 4096)])
    (ret := some .u32) (by decide) allArrays_nil h (fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial)
    ?_ ?_ hsat
  · intro vs₁ vs₂ m₁ m₂ hf
    change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₁ m₁ =
      Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₂ m₂ at hf ⊢
    rw [apply4, apply4] at hf ⊢
    exact leak_left (by rw [bytesAt_length, bytesAt_length]) hf
  · intro s t s₁ hs _ hq
    exact G.post_narrowArg (ps₁ := []) (n := 2400) (n' := 7016) hs (fun _ _ hp => hp) hq

include G in
/-- `decapsBodyContract`'s proof, with `dk` followed by the matrix, which it
does not read. -/
theorem decapsMatrixBody_verified (h : Verified T c (decapsBodyContract A stack))
    (hsat : ∃ s, (decapsMatrixBodyContract A stack).pre s) :
    Verified T c (decapsMatrixBodyContract A stack) := by
  refine G.verified_widenArg (ps₁ := []) (nm := "dk") (w := false) (e := .u8) (n := 2400) (n' := 7016)
    (ps₂ := [("ct", .array false .u8 1088), ("key", .array true .u8 32), ("scratch", .array true .u64 4096)])
    (ret := some .u32) (by decide) allArrays_nil h (fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial)
    ?_ ?_ hsat
  · intro vs₁ vs₂ m₁ m₂ hf
    change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₁ m₁ =
      Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₂ m₂ at hf ⊢
    rw [apply4, apply4] at hf ⊢
    exact leak_left (by rw [bytesAt_length, bytesAt_length]) hf
  · intro s t s₁ hs _ hq
    exact G.post_narrowArg (ps₁ := []) (n := 2400) (n' := 7016) hs (fun _ _ hp => hp) hq

end

/-- `keyGenMatrixContract` implies `Spec.MlKem.keyGenMatrixContract`. -/
theorem keyGenMatrix_spec {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    (h : VerifiedScrubbed T c (keyGenMatrixContract A stack w) rb)
    (hR : (T.noResidue.elim False fun R => R c (keyGenMatrixContract A stack w) rb) →
      T.noResidue.elim False fun R => R c (Spec.MlKem.keyGenMatrixContract A stack) rb) :
    VerifiedScrubbed T c (Spec.MlKem.keyGenMatrixContract A stack) rb :=
  h.post_mono hR fun _ _ _ _ _ _ _ h => ⟨h.1.1, h.2.scrubbed, fun _ => .inl h.1.2⟩

/-- What is left in `scratch` and after the key in `dk` is public. -/
theorem keyGenMatrix_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    (h : VerifiedScrubbed T c (keyGenMatrixContract A stack w) rb) :
    Spec.MlKem.keyGenMatrixOut.Of A c (Spec.MlKem.keyGenMatrixContract A stack) := by
  refine PublicOut.of_post h.verified fun vals _ s₁ s₂ s₁' s₂' _ _ _ hg h₁ h₂ => ?_
  unfold Spec.MlKem.keyGenMatrixOut at hg ⊢
  dsimp only at hg ⊢
  rw [applyKM, applyKM] at hg
  rw [applyKM, applyKM]
  change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s₁) _ _ _ at h₁
  change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s₂) _ _ _ at h₂
  rw [apply4] at h₁ h₂
  dsimp only [wipe4, keyGenMatrixPost] at h₁ h₂
  obtain ⟨hs, ht⟩ := List.append_inj hg (by simp [Spec.Zeroize.left, Spec.Zeroize.bytesAt])
  obtain ⟨⟨-, h₁t⟩, h₁w⟩ := h₁
  obtain ⟨⟨-, h₂t⟩, h₂w⟩ := h₂
  have htail : Spec.Zeroize.left (A.mem s₁') ((vals s₁).getD 2 0 + 2400) 4616 =
      Spec.Zeroize.left (A.mem s₂') ((vals s₂).getD 2 0 + 2400) 4616 := by
    unfold Spec.Zeroize.left at ht ⊢
    rw [show Spec.Zeroize.bytesAt = bytesAt from rfl] at ht ⊢
    rw [h₁t, h₂t]
    exact ht
  rw [h₁w.left h₂w hs, htail]

/-! ## ML-KEM-768's key generation writing the matrix -/

open VG.Spec.MlKem (MatrixLeft keyGenRho) in
/-- `keyGenPost`, with the 4616 bytes after the key in `dk` `F ρ B` on
return, of the seed `ρ` and the bytes `B` there on entry, which `MatrixLeft`
allows on success: an implementation that writes `Â` there states which
bytes it leaves as a function of what is public. -/
def keyGenMatrixWritePost (F : List Byte → List Byte → List Byte) (pb : Nat) :
    Spec.MlKem.keyGenMatrixSig.Post pb := fun seed ek dk scratch m m' r =>
  keyGenPost pb seed ek dk scratch m m' r ∧
    bytesAt m' (dk + 2400) 4616 =
      F (keyGenRho Spec.MlKem.mlKem768 (bytesAt m seed 32)) (bytesAt m (dk + 2400) 4616) ∧
    (r = 1 → MatrixLeft Spec.MlKem.mlKem768 (keyGenRho Spec.MlKem.mlKem768 (bytesAt m seed 32))
      (bytesAt m (dk + 2400) 4616) (bytesAt m' (dk + 2400) 4616))

/-- `keyGenMatrixWritePost`: the body of a target's `keygen_matrix` that
writes the matrix, before a wipe of `scratch`. -/
def keyGenMatrixWriteBodyContract {M : ISA} (A : Abi M) (stack : Nat) (F : List Byte → List Byte → List Byte) :
    Contract M :=
  Spec.MlKem.keyGenMatrixSig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero Spec.MlKem.mlKem768 (bytesAt m (dk + 2400) 4616))
    (post := keyGenMatrixWritePost F A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem768 (bytesAt m seed 32)) ++
        leakRho (bytesAt m (dk + 2400) 4616))

section
variable {T : Target} {A : Abi T.isa} (G : ArgRegions T A) {c : Prog T.isa} {stack : Nat}

/-- `keyGenBodyContract`'s proof, with `dk` followed by the matrix, its bytes
left as they were (`F` the second projection): the code writes only within
its regions and the stack it reserves (`hframe`). -/
theorem keyGenMatrixWriteBody_verified (h : Verified T c (keyGenBodyContract A stack))
    (hl : ∀ vals, A.args ((Proof.MlKem.keyGenSig.words A.ptrBits).map (·.bits A.ptrBits)) = some vals →
      ∀ s, 2 < (vals s).length)
    (hframe : ∀ s t s₁, (keyGenMatrixWriteBodyContract A stack fun _ B => B).pre s →
      Exec T.isa c (G.narrowArg Proof.MlKem.keyGenSig true s) t s₁ →
      Frame (G.R.wr (G.narrowArg Proof.MlKem.keyGenSig true s) ++ A.reserved stack s) (A.mem s) (A.mem s₁))
    (hsat : ∃ s, (keyGenMatrixWriteBodyContract A stack fun _ B => B).pre s) :
    Verified T c (keyGenMatrixWriteBodyContract A stack fun _ B => B) := by
  refine G.verified_widenArg (ps₁ := [("seed", .array false .u8 64), ("ek", .array true .u8 1184)])
    (nm := "dk") (w := true) (e := .u8) (n := 2400) (n' := 7016)
    (ps₂ := [("scratch", .array true .u64 4096)]) (ret := some .u32) (by decide)
    (allArrays_seed_ek 1184) h (fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial) ?_ ?_ hsat
  · intro vs₁ vs₂ m₁ m₂ hf
    change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₁ m₁ =
      Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₂ m₂ at hf ⊢
    rw [apply4, apply4] at hf ⊢
    exact leak_left (by rw [bytesAt_length, bytesAt_length]) hf
  · intro s t s₁ hs he hq
    refine G.post_narrowArg hs (fun vals hv hp => ?_) hq
    have ht := bytesAt_tail (m := A.mem s) (m' := A.mem s₁) (dk := (vals s).getD 2 0)
      (k := 2400) (l := 4616) (by decide) fun x hx hxn =>
        G.tail_frame (allArrays_seed_ek 1184) hs (hframe s t s₁ hs he) hv (hl vals hv s) hx hxn
    change Curry.apply (α := Mem → Mem → BitVec (Proof.MlKem.keyGenSig.retBits A.ptrBits) → Prop)
      [.addr, .addr, .addr, .addr] _ (vals s) _ _ _ at hp
    rw [apply4] at hp
    refine (congrFun (congrFun (congrFun (applyKM A.ptrBits (keyGenMatrixWritePost (fun _ B => B) A.ptrBits)
      (vals s)) _) _) _).mpr ?_
    exact ⟨hp, ht, fun _ => .inl ht⟩

end

/-- `keyGenMatrixWritePost`, and the first `w` bytes of `scratch` zero on return, the others unchanged. -/
def keyGenMatrixWriteContract {M : ISA} (A : Abi M) (stack w : Nat) (F : List Byte → List Byte → List Byte) :
    Contract M :=
  Spec.MlKem.keyGenMatrixSig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero Spec.MlKem.mlKem768 (bytesAt m (dk + 2400) 4616))
    (post := wipe4 w 32768 (keyGenMatrixWritePost F A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem768 (bytesAt m seed 32)) ++
        leakRho (bytesAt m (dk + 2400) 4616))

/-- `Spec.MlKem.keyGenMatrixApi` with that contract. -/
def keyGenMatrixWriteApi (w : Nat) (F : List Byte → List Byte → List Byte) : Api :=
  { Spec.MlKem.keyGenMatrixApi with contracts := some fun A stack => keyGenMatrixWriteContract A stack w F }

theorem keyGenMatrixWrite_wiped (F : List Byte → List Byte → List Byte) (pb : Nat) :
    ∀ vs m m' x, vs.length = (Spec.MlKem.keyGenMatrixSig.words pb).length →
    Curry.apply (Spec.MlKem.keyGenMatrixSig.words pb) (keyGenMatrixWritePost F pb) vs m m' x →
    Spec.Zeroize.bytesAt m' (vs.getD 3 0) 32768 = Spec.Zeroize.zeros 32768 →
      Curry.apply (Spec.MlKem.keyGenMatrixSig.words pb) (wipe4 32768 32768 (keyGenMatrixWritePost F pb)) vs m m' x :=
  wiped4 32768 (keyGenMatrixWritePost F pb)

/-- `keyGenMatrixWriteContract` implies `Spec.MlKem.keyGenMatrixContract`. -/
theorem keyGenMatrixWrite_spec {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    {F : List Byte → List Byte → List Byte}
    (h : VerifiedScrubbed T c (keyGenMatrixWriteContract A stack w F) rb)
    (hR : (T.noResidue.elim False fun R => R c (keyGenMatrixWriteContract A stack w F) rb) →
      T.noResidue.elim False fun R => R c (Spec.MlKem.keyGenMatrixContract A stack) rb) :
    VerifiedScrubbed T c (Spec.MlKem.keyGenMatrixContract A stack) rb :=
  h.post_mono hR fun _ _ _ _ _ _ _ h => ⟨h.1.1, h.2.scrubbed, h.1.2.2⟩

/-- What is left in `scratch` and after the key in `dk` is public: the
latter is `F` of the seed `ρ`, which the contract leaks, and of the bytes
there on entry. -/
theorem keyGenMatrixWrite_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    {F : List Byte → List Byte → List Byte}
    (h : VerifiedScrubbed T c (keyGenMatrixWriteContract A stack w F) rb) :
    Spec.MlKem.keyGenMatrixOut.Of A c (Spec.MlKem.keyGenMatrixContract A stack) := by
  refine PublicOut.of_post h.verified fun vals hv s₁ s₂ s₁' s₂' _ _ hp hg h₁ h₂ => ?_
  unfold Spec.MlKem.keyGenMatrixOut at hg ⊢
  dsimp only at hg ⊢
  rw [applyKM, applyKM] at hg
  rw [applyKM, applyKM]
  dsimp only [Sig.contract] at hp
  rw [hv] at hp
  obtain hl := hp.1.2
  change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ (vals s₁) _ =
    Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ (vals s₂) _ at hl
  rw [apply4, apply4] at hl
  obtain ⟨hρ, -⟩ := List.append_inj' hl (by simp only [leakRho, List.length_map, bytesAt_length])
  change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s₁) _ _ _ at h₁
  change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s₂) _ _ _ at h₂
  rw [apply4] at h₁ h₂
  dsimp only [wipe4, keyGenMatrixWritePost] at h₁ h₂
  obtain ⟨hs, ht⟩ := List.append_inj hg (by simp [Spec.Zeroize.left, Spec.Zeroize.bytesAt])
  obtain ⟨⟨-, h₁t, -⟩, h₁w⟩ := h₁
  obtain ⟨⟨-, h₂t, -⟩, h₂w⟩ := h₂
  have htail : Spec.Zeroize.left (A.mem s₁') ((vals s₁).getD 2 0 + 2400) 4616 =
      Spec.Zeroize.left (A.mem s₂') ((vals s₂).getD 2 0 + 2400) 4616 := by
    unfold Spec.Zeroize.left at ht ⊢
    rw [show Spec.Zeroize.bytesAt = bytesAt from rfl] at ht ⊢
    rw [h₁t, h₂t, map_toNat_inj ht, map_toNat_inj hρ]
  rw [h₁w.left h₂w hs, htail]

/-- `decapsMatrixContract` implies `Spec.MlKem.decapsMatrixContract`. -/
theorem decapsMatrix_spec {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    (h : VerifiedScrubbed T c (decapsMatrixContract A stack w) rb)
    (hR : (T.noResidue.elim False fun R => R c (decapsMatrixContract A stack w) rb) →
      T.noResidue.elim False fun R => R c (Spec.MlKem.decapsMatrixContract A stack) rb) :
    VerifiedScrubbed T c (Spec.MlKem.decapsMatrixContract A stack) rb :=
  h.post_mono hR fun _ _ _ _ _ _ _ h => ⟨h.1, h.2.scrubbed⟩

/-- What is left in `scratch` is public. -/
theorem decapsMatrix_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    (h : VerifiedScrubbed T c (decapsMatrixContract A stack w) rb) :
    Spec.MlKem.decapsMatrixOut.Of A c (Spec.MlKem.decapsMatrixContract A stack) := by
  unfold Spec.MlKem.decapsMatrixOut
  refine publicOut_of_wiped w 32768 (fun vs => vs.getD 3 0) h.verified ?_ ?_ ?_
  · dsimp only; exact given4 32768
  · dsimp only; exact out4 32768
  · exact fun vs m m' r h => ((congrFun (congrFun (congrFun (apply4 _ vs) m) m') r).mp h).2

/-! ## ML-KEM-1024 -/

theorem applyKM1024 {α : Type} (pb : Nat) (F : Addr → Addr → Addr → Addr → α) (vs : List (BitVec 64)) :
    Curry.apply (Spec.MlKem1024.keyGenMatrixSig.words pb) F vs =
      F (vs.getD 0 0) (vs.getD 1 0) (vs.getD 2 0) (vs.getD 3 0) := apply4 F vs

/-- `keyGen1024Post`, and the 8200 bytes after the key in `dk` as they were. -/
def keyGenMatrix1024Post (pb : Nat) : Spec.MlKem1024.keyGenMatrixSig.Post pb := fun seed ek dk scratch m m' r =>
  keyGen1024Post pb seed ek dk scratch m m' r ∧ bytesAt m' (dk + 3168) 8200 = bytesAt m (dk + 3168) 8200

/-- `keyGenMatrix1024Post`, and the first `w` bytes of `scratch` zero on return, the others unchanged. -/
def keyGenMatrix1024Contract {M : ISA} (A : Abi M) (stack : Nat := 0) (w : Nat := 49152) : Contract M :=
  Spec.MlKem1024.keyGenMatrixSig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero Spec.MlKem.mlKem1024 (bytesAt m (dk + 3168) 8200))
    (post := wipe4 w 49152 (keyGenMatrix1024Post A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem1024 (bytesAt m seed 32)) ++
        leakRho (bytesAt m (dk + 3168) 8200))

/-- `Spec.MlKem1024.keyGenMatrixApi` with that contract: the forms that clean up a function's code
take an `Api`. -/
def keyGenMatrix1024Api (w : Nat := 49152) : Api :=
  { Spec.MlKem1024.keyGenMatrixApi with contracts := some fun A stack => keyGenMatrix1024Contract A stack w }

/-- `decaps1024Post`, of the key in the first 3168 bytes of `dk`. -/
def decapsMatrix1024Contract {M : ISA} (A : Abi M) (stack : Nat := 0) (w : Nat := 49152) : Contract M :=
  Spec.MlKem1024.decapsMatrixSig.contract A
    (pre := fun dk _ct _key _scratch m =>
      MatrixGiven Spec.MlKem.mlKem1024 (Spec.MlKem.dkRho Spec.MlKem.mlKem1024 (bytesAt m dk 3168))
        (bytesAt m (dk + 3168) 8200))
    (post := wipe4 w 49152 (decaps1024Post A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun dk _ct _key _scratch m =>
      leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem1024 (bytesAt m dk 3168)) ++
        leakRho (bytesAt m (dk + 3168) 8200))

/-- `Spec.MlKem1024.decapsMatrixApi` with that contract. -/
def decapsMatrix1024Api (w : Nat := 49152) : Api :=
  { Spec.MlKem1024.decapsMatrixApi with contracts := some fun A stack => decapsMatrix1024Contract A stack w }

section
variable {T : Target} {A : Abi T.isa} (G : ArgRegions T A) {c : Prog T.isa} {stack w : Nat}

/-- `keyGen1024Contract`'s proof, with `dk` followed by the matrix, its bytes
left as they were: the code writes only within its regions and the stack it
reserves (`hframe`). -/
theorem keyGenMatrix1024_verified (h : Verified T c (keyGen1024Contract A stack w))
    (hl : ∀ vals, A.args ((Proof.MlKem1024.keyGenSig.words A.ptrBits).map (·.bits A.ptrBits)) = some vals →
      ∀ s, 2 < (vals s).length)
    (hframe : ∀ s t s₁, (keyGenMatrix1024Contract A stack w).pre s →
      Exec T.isa c (G.narrowArg Proof.MlKem1024.keyGenSig true s) t s₁ →
      Frame (G.R.wr (G.narrowArg Proof.MlKem1024.keyGenSig true s) ++ A.reserved stack s) (A.mem s) (A.mem s₁))
    (hsat : ∃ s, (keyGenMatrix1024Contract A stack w).pre s) :
    Verified T c (keyGenMatrix1024Contract A stack w) := by
  refine G.verified_widenArg (ps₁ := [("seed", .array false .u8 64), ("ek", .array true .u8 1568)])
    (nm := "dk") (w := true) (e := .u8) (n := 3168) (n' := 11368)
    (ps₂ := [("scratch", .array true .u64 6144)]) (ret := some .u32) (by decide)
    (allArrays_seed_ek 1568) h (fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial) ?_ ?_ hsat
  · intro vs₁ vs₂ m₁ m₂ hf
    change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₁ m₁ =
      Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₂ m₂ at hf ⊢
    rw [apply4, apply4] at hf ⊢
    exact leak_left (by rw [bytesAt_length, bytesAt_length]) hf
  · intro s t s₁ hs he hq
    refine G.post_narrowArg hs (fun vals hv hp => ?_) hq
    have ht := bytesAt_tail (m := A.mem s) (m' := A.mem s₁) (dk := (vals s).getD 2 0)
      (k := 3168) (l := 8200) (by decide) fun x hx hxn =>
        G.tail_frame (allArrays_seed_ek 1568) hs (hframe s t s₁ hs he) hv (hl vals hv s) hx hxn
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s) _ _ _ at hp
    change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s) _ _ _
    rw [apply4] at hp ⊢
    dsimp only [wipe4, keyGenMatrix1024Post] at hp ⊢
    exact ⟨⟨hp.1, ht⟩, hp.2⟩

include G in
/-- `decaps1024Contract`'s proof, with `dk` followed by the matrix, which it
does not read. -/
theorem decapsMatrix1024_verified (h : Verified T c (decaps1024Contract A stack w))
    (hsat : ∃ s, (decapsMatrix1024Contract A stack w).pre s) :
    Verified T c (decapsMatrix1024Contract A stack w) := by
  refine G.verified_widenArg (ps₁ := []) (nm := "dk") (w := false) (e := .u8) (n := 3168) (n' := 11368)
    (ps₂ := [("ct", .array false .u8 1568), ("key", .array true .u8 32), ("scratch", .array true .u64 6144)])
    (ret := some .u32) (by decide) allArrays_nil h (fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial)
    ?_ ?_ hsat
  · intro vs₁ vs₂ m₁ m₂ hf
    change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₁ m₁ =
      Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₂ m₂ at hf ⊢
    rw [apply4, apply4] at hf ⊢
    exact leak_left (by rw [bytesAt_length, bytesAt_length]) hf
  · intro s t s₁ hs _ hq
    exact G.post_narrowArg (ps₁ := []) (n := 3168) (n' := 11368) hs (fun _ _ hp => hp) hq

end

/-- `keyGenMatrix1024Contract` implies `Spec.MlKem1024.keyGenMatrixContract`. -/
theorem keyGenMatrix1024_spec {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    (h : VerifiedScrubbed T c (keyGenMatrix1024Contract A stack w) rb)
    (hR : (T.noResidue.elim False fun R => R c (keyGenMatrix1024Contract A stack w) rb) →
      T.noResidue.elim False fun R => R c (Spec.MlKem1024.keyGenMatrixContract A stack) rb) :
    VerifiedScrubbed T c (Spec.MlKem1024.keyGenMatrixContract A stack) rb :=
  h.post_mono hR fun _ _ _ _ _ _ _ h => ⟨h.1.1, h.2.scrubbed, fun _ => .inl h.1.2⟩

/-- What is left in `scratch` and after the key in `dk` is public. -/
theorem keyGenMatrix1024_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    (h : VerifiedScrubbed T c (keyGenMatrix1024Contract A stack w) rb) :
    Spec.MlKem1024.keyGenMatrixOut.Of A c (Spec.MlKem1024.keyGenMatrixContract A stack) := by
  refine PublicOut.of_post h.verified fun vals _ s₁ s₂ s₁' s₂' _ _ _ hg h₁ h₂ => ?_
  unfold Spec.MlKem1024.keyGenMatrixOut at hg ⊢
  dsimp only at hg ⊢
  rw [applyKM1024, applyKM1024] at hg
  rw [applyKM1024, applyKM1024]
  change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s₁) _ _ _ at h₁
  change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s₂) _ _ _ at h₂
  rw [apply4] at h₁ h₂
  dsimp only [wipe4, keyGenMatrix1024Post] at h₁ h₂
  obtain ⟨hs, ht⟩ := List.append_inj hg (by simp [Spec.Zeroize.left, Spec.Zeroize.bytesAt])
  obtain ⟨⟨-, h₁t⟩, h₁w⟩ := h₁
  obtain ⟨⟨-, h₂t⟩, h₂w⟩ := h₂
  have htail : Spec.Zeroize.left (A.mem s₁') ((vals s₁).getD 2 0 + 3168) 8200 =
      Spec.Zeroize.left (A.mem s₂') ((vals s₂).getD 2 0 + 3168) 8200 := by
    unfold Spec.Zeroize.left at ht ⊢
    rw [show Spec.Zeroize.bytesAt = bytesAt from rfl] at ht ⊢
    rw [h₁t, h₂t]
    exact ht
  rw [h₁w.left h₂w hs, htail]

/-- `decapsMatrix1024Contract` implies `Spec.MlKem1024.decapsMatrixContract`. -/
theorem decapsMatrix1024_spec {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    (h : VerifiedScrubbed T c (decapsMatrix1024Contract A stack w) rb)
    (hR : (T.noResidue.elim False fun R => R c (decapsMatrix1024Contract A stack w) rb) →
      T.noResidue.elim False fun R => R c (Spec.MlKem1024.decapsMatrixContract A stack) rb) :
    VerifiedScrubbed T c (Spec.MlKem1024.decapsMatrixContract A stack) rb :=
  h.post_mono hR fun _ _ _ _ _ _ _ h => ⟨h.1, h.2.scrubbed⟩

/-- What is left in `scratch` is public. -/
theorem decapsMatrix1024_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    (h : VerifiedScrubbed T c (decapsMatrix1024Contract A stack w) rb) :
    Spec.MlKem1024.decapsMatrixOut.Of A c (Spec.MlKem1024.decapsMatrixContract A stack) := by
  unfold Spec.MlKem1024.decapsMatrixOut
  refine publicOut_of_wiped w 49152 (fun vs => vs.getD 3 0) h.verified ?_ ?_ ?_
  · dsimp only; exact given4 49152
  · dsimp only; exact out4 49152
  · exact fun vs m m' r h => ((congrFun (congrFun (congrFun (apply4 _ vs) m) m') r).mp h).2

/-! ## ML-KEM-1024's decapsulation reading the matrix -/

/-- `decaps1024Post`, of the key in the first 3168 bytes of `dk`, for the bytes
after it `P` holds of: a target's body of `decaps_matrix`, which a wipe of
`scratch` then calls (`decapsMatrixContract`), proven of `MatrixGiven`, or of
`MatrixOf` where it reads `Â`. -/
def decapsMatrix1024BodyContract {M : ISA} (A : Abi M) (stack : Nat := 0)
    (P : List Byte → List Byte → Prop := MatrixGiven Spec.MlKem.mlKem1024) : Contract M :=
  Spec.MlKem1024.decapsMatrixSig.contract A
    (pre := fun dk _ct _key _scratch m =>
      P (Spec.MlKem.dkRho Spec.MlKem.mlKem1024 (bytesAt m dk 3168)) (bytesAt m (dk + 3168) 8200))
    (post := decaps1024Post A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun dk _ct _key _scratch m =>
      leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem1024 (bytesAt m dk 3168)) ++
        leakRho (bytesAt m (dk + 3168) 8200))

section
variable {T : Target} {A : Abi T.isa} (G : ArgRegions T A) {c : Prog T.isa} {stack w : Nat}

include G in
/-- `decaps1024BodyContract`'s proof, with `dk` followed by the matrix, which it
does not read. -/
theorem decapsMatrix1024Body_verified (h : Verified T c (decaps1024BodyContract A stack))
    (hsat : ∃ s, (decapsMatrix1024BodyContract A stack).pre s) :
    Verified T c (decapsMatrix1024BodyContract A stack) := by
  refine G.verified_widenArg (ps₁ := []) (nm := "dk") (w := false) (e := .u8) (n := 3168) (n' := 11368)
    (ps₂ := [("ct", .array false .u8 1568), ("key", .array true .u8 32), ("scratch", .array true .u64 6144)])
    (ret := some .u32) (by decide) allArrays_nil h (fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial)
    ?_ ?_ hsat
  · intro vs₁ vs₂ m₁ m₂ hf
    change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₁ m₁ =
      Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₂ m₂ at hf ⊢
    rw [apply4, apply4] at hf ⊢
    exact leak_left (by rw [bytesAt_length, bytesAt_length]) hf
  · intro s t s₁ hs _ hq
    exact G.post_narrowArg (ps₁ := []) (n := 3168) (n' := 11368) hs (fun _ _ hp => hp) hq

end

/-! ## ML-KEM-1024's key generation writing the matrix -/

open VG.Spec.MlKem (MatrixLeft keyGenRho) in
/-- `keyGen1024Post`, with the 8200 bytes after the key in `dk` `F ρ B` on
return, of the seed `ρ` and the bytes `B` there on entry, which `MatrixLeft`
allows on success: an implementation that writes `Â` there states which
bytes it leaves as a function of what is public. -/
def keyGenMatrix1024WritePost (F : List Byte → List Byte → List Byte) (pb : Nat) :
    Spec.MlKem1024.keyGenMatrixSig.Post pb := fun seed ek dk scratch m m' r =>
  keyGen1024Post pb seed ek dk scratch m m' r ∧
    bytesAt m' (dk + 3168) 8200 =
      F (keyGenRho Spec.MlKem.mlKem1024 (bytesAt m seed 32)) (bytesAt m (dk + 3168) 8200) ∧
    (r = 1 → MatrixLeft Spec.MlKem.mlKem1024 (keyGenRho Spec.MlKem.mlKem1024 (bytesAt m seed 32))
      (bytesAt m (dk + 3168) 8200) (bytesAt m' (dk + 3168) 8200))

/-- `keyGenMatrix1024WritePost`: the body of a target's `keygen_matrix` that
writes the matrix, before a wipe of `scratch`. -/
def keyGenMatrix1024WriteBodyContract {M : ISA} (A : Abi M) (stack : Nat) (F : List Byte → List Byte → List Byte) :
    Contract M :=
  Spec.MlKem1024.keyGenMatrixSig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero Spec.MlKem.mlKem1024 (bytesAt m (dk + 3168) 8200))
    (post := keyGenMatrix1024WritePost F A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem1024 (bytesAt m seed 32)) ++
        leakRho (bytesAt m (dk + 3168) 8200))

section
variable {T : Target} {A : Abi T.isa} (G : ArgRegions T A) {c : Prog T.isa} {stack : Nat}

/-- `keyGen1024BodyContract`'s proof, with `dk` followed by the matrix, its bytes
left as they were (`F` the second projection): the code writes only within
its regions and the stack it reserves (`hframe`). -/
theorem keyGenMatrix1024WriteBody_verified (h : Verified T c (keyGen1024BodyContract A stack))
    (hl : ∀ vals, A.args ((Proof.MlKem1024.keyGenSig.words A.ptrBits).map (·.bits A.ptrBits)) = some vals →
      ∀ s, 2 < (vals s).length)
    (hframe : ∀ s t s₁, (keyGenMatrix1024WriteBodyContract A stack fun _ B => B).pre s →
      Exec T.isa c (G.narrowArg Proof.MlKem1024.keyGenSig true s) t s₁ →
      Frame (G.R.wr (G.narrowArg Proof.MlKem1024.keyGenSig true s) ++ A.reserved stack s) (A.mem s) (A.mem s₁))
    (hsat : ∃ s, (keyGenMatrix1024WriteBodyContract A stack fun _ B => B).pre s) :
    Verified T c (keyGenMatrix1024WriteBodyContract A stack fun _ B => B) := by
  refine G.verified_widenArg (ps₁ := [("seed", .array false .u8 64), ("ek", .array true .u8 1568)])
    (nm := "dk") (w := true) (e := .u8) (n := 3168) (n' := 11368)
    (ps₂ := [("scratch", .array true .u64 6144)]) (ret := some .u32) (by decide)
    (allArrays_seed_ek 1568) h (fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial) ?_ ?_ hsat
  · intro vs₁ vs₂ m₁ m₂ hf
    change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₁ m₁ =
      Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ vs₂ m₂ at hf ⊢
    rw [apply4, apply4] at hf ⊢
    exact leak_left (by rw [bytesAt_length, bytesAt_length]) hf
  · intro s t s₁ hs he hq
    refine G.post_narrowArg hs (fun vals hv hp => ?_) hq
    have ht := bytesAt_tail (m := A.mem s) (m' := A.mem s₁) (dk := (vals s).getD 2 0)
      (k := 3168) (l := 8200) (by decide) fun x hx hxn =>
        G.tail_frame (allArrays_seed_ek 1568) hs (hframe s t s₁ hs he) hv (hl vals hv s) hx hxn
    change Curry.apply (α := Mem → Mem → BitVec (Proof.MlKem1024.keyGenSig.retBits A.ptrBits) → Prop)
      [.addr, .addr, .addr, .addr] _ (vals s) _ _ _ at hp
    rw [apply4] at hp
    refine (congrFun (congrFun (congrFun (applyKM1024 A.ptrBits (keyGenMatrix1024WritePost (fun _ B => B) A.ptrBits)
      (vals s)) _) _) _).mpr ?_
    exact ⟨hp, ht, fun _ => .inl ht⟩

end

/-- `keyGenMatrix1024WritePost`, and the first `w` bytes of `scratch` zero on return, the others unchanged. -/
def keyGenMatrix1024WriteContract {M : ISA} (A : Abi M) (stack w : Nat) (F : List Byte → List Byte → List Byte) :
    Contract M :=
  Spec.MlKem1024.keyGenMatrixSig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero Spec.MlKem.mlKem1024 (bytesAt m (dk + 3168) 8200))
    (post := wipe4 w 49152 (keyGenMatrix1024WritePost F A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem1024 (bytesAt m seed 32)) ++
        leakRho (bytesAt m (dk + 3168) 8200))

/-- `Spec.MlKem1024.keyGenMatrixApi` with that contract. -/
def keyGenMatrix1024WriteApi (w : Nat) (F : List Byte → List Byte → List Byte) : Api :=
  { Spec.MlKem1024.keyGenMatrixApi with contracts := some fun A stack => keyGenMatrix1024WriteContract A stack w F }

theorem keyGenMatrix1024Write_wiped (F : List Byte → List Byte → List Byte) (pb : Nat) :
    ∀ vs m m' x, vs.length = (Spec.MlKem1024.keyGenMatrixSig.words pb).length →
    Curry.apply (Spec.MlKem1024.keyGenMatrixSig.words pb) (keyGenMatrix1024WritePost F pb) vs m m' x →
    Spec.Zeroize.bytesAt m' (vs.getD 3 0) 49152 = Spec.Zeroize.zeros 49152 →
      Curry.apply (Spec.MlKem1024.keyGenMatrixSig.words pb) (wipe4 49152 49152 (keyGenMatrix1024WritePost F pb)) vs m m' x :=
  wiped4 49152 (keyGenMatrix1024WritePost F pb)

/-- `keyGenMatrix1024WriteContract` implies `Spec.MlKem1024.keyGenMatrixContract`. -/
theorem keyGenMatrix1024Write_spec {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    {F : List Byte → List Byte → List Byte}
    (h : VerifiedScrubbed T c (keyGenMatrix1024WriteContract A stack w F) rb)
    (hR : (T.noResidue.elim False fun R => R c (keyGenMatrix1024WriteContract A stack w F) rb) →
      T.noResidue.elim False fun R => R c (Spec.MlKem1024.keyGenMatrixContract A stack) rb) :
    VerifiedScrubbed T c (Spec.MlKem1024.keyGenMatrixContract A stack) rb :=
  h.post_mono hR fun _ _ _ _ _ _ _ h => ⟨h.1.1, h.2.scrubbed, h.1.2.2⟩

/-- What is left in `scratch` and after the key in `dk` is public: the
latter is `F` of the seed `ρ`, which the contract leaks, and of the bytes
there on entry. -/
theorem keyGenMatrix1024Write_public {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack w rb : Nat}
    {F : List Byte → List Byte → List Byte}
    (h : VerifiedScrubbed T c (keyGenMatrix1024WriteContract A stack w F) rb) :
    Spec.MlKem1024.keyGenMatrixOut.Of A c (Spec.MlKem1024.keyGenMatrixContract A stack) := by
  refine PublicOut.of_post h.verified fun vals hv s₁ s₂ s₁' s₂' _ _ hp hg h₁ h₂ => ?_
  unfold Spec.MlKem1024.keyGenMatrixOut at hg ⊢
  dsimp only at hg ⊢
  rw [applyKM1024, applyKM1024] at hg
  rw [applyKM1024, applyKM1024]
  dsimp only [Sig.contract] at hp
  rw [hv] at hp
  obtain hl := hp.1.2
  change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ (vals s₁) _ =
    Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ (vals s₂) _ at hl
  rw [apply4, apply4] at hl
  obtain ⟨hρ, -⟩ := List.append_inj' hl (by simp only [leakRho, List.length_map, bytesAt_length])
  change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s₁) _ _ _ at h₁
  change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ (vals s₂) _ _ _ at h₂
  rw [apply4] at h₁ h₂
  dsimp only [wipe4, keyGenMatrix1024WritePost] at h₁ h₂
  obtain ⟨hs, ht⟩ := List.append_inj hg (by simp [Spec.Zeroize.left, Spec.Zeroize.bytesAt])
  obtain ⟨⟨-, h₁t, -⟩, h₁w⟩ := h₁
  obtain ⟨⟨-, h₂t, -⟩, h₂w⟩ := h₂
  have htail : Spec.Zeroize.left (A.mem s₁') ((vals s₁).getD 2 0 + 3168) 8200 =
      Spec.Zeroize.left (A.mem s₂') ((vals s₂).getD 2 0 + 3168) 8200 := by
    unfold Spec.Zeroize.left at ht ⊢
    rw [show Spec.Zeroize.bytesAt = bytesAt from rfl] at ht ⊢
    rw [h₁t, h₂t, map_toNat_inj ht, map_toNat_inj hρ]
  rw [h₁w.left h₂w hs, htail]

end VG.Proof.MlKem.Scrubbed
