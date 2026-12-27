module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Impl
public import VerifiedGarbage.Proof.Sha3.AArch64.X2Variant
import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Correct
import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4CT
import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

-- separate module: the variant list (`Proof/Variants/SlhDsaThash4/AArch64.lean`) only names the implementations; their records and the facts they are built from are the algorithm's proofs.

/-!
# SLH-DSA on AArch64: the implementations of `thash4`

`Thash4.thash4 n sha3` meets `thash4Contract shakeFam n` for `n` 16, 24 and 32
(`thash4_verified`): its correctness (`Thash4.correct`), its constant time
(`Thash4.ct`) and a state its precondition holds in. An implementation for
each two-way Keccak-f[1600] (`X2Permutation`, `Proof/Variants/KeccakX2/AArch64.lean`)
is `ofX2`, named with the permutation's suffix.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64

open VG VG.AArch64

/-- A state `thash4`'s precondition holds in, for outputs of `n` bytes. -/
def thash4Sat (n : Nat) : State where
  gpr r := match r with
    | .x0 => 0x10000 | .x1 => 128 | .x2 => 8 | .x3 => BitVec.ofNat 64 (0x10000 + n + 32) | .x4 => 0x20000
    | _ => 0
  sp := 0x40000
  mem _ := 0
  rd := []
  wr := [⟨0x10000, 512⟩, ⟨0x20000, 1024⟩]

theorem thash4Sat_pre (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) : Thash4Pre shakeFam n (thash4Sat n) := by
  rcases hn with rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, Region.disjoint_of_sep (by decide), by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), trivial,
      by decide⟩

/-- `thash4` for outputs of `n` bytes, over the two-way permutation with
FEAT_SHA3 (`sha3`) or in general registers, meets its contract. -/
theorem thash4_verified (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple : Bool) :
    Verified AArch64.target (Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple) (thash4Contract shakeFam n) :=
  ⟨fun _ hs => (Thash4.correct false hs (by rcases hn with rfl | rfl | rfl <;> decide)
      (by rcases hn with rfl | rfl | rfl <;> decide) sha3 apple).imp fun _ ⟨s', e, a, ho, hf⟩ =>
      ⟨s', e, a, fun _ k hk => ho k hk (.inl rfl), hf⟩,
    Thash4.ct n hn sha3 apple false, ⟨_, thash4Sat_pre n hn⟩⟩

theorem thash2_verified (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple : Bool) :
    Verified AArch64.target (Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple true) (thash4Contract shakeFam n 2) :=
  ⟨fun _ hs => (Thash4.correct true hs (by rcases hn with rfl | rfl | rfl <;> decide)
      (by rcases hn with rfl | rfl | rfl <;> decide) sha3 apple).imp fun _ ⟨s', e, a, ho, hf⟩ =>
      ⟨s', e, a, fun _ k hk => ho k (Nat.lt_trans hk (by decide)) (.inr hk), hf⟩,
    Thash4.ct n hn sha3 apple true, ⟨_, thash4Sat_pre n hn⟩⟩

/-- A check of code that is the check of its parts holds of `thash4` for any output size when it holds of
the one for 16 bytes, which differs only in the block that writes the outputs, and of that block. -/
theorem thash4_of_16 {f : Prog isa → Bool} (hf : ∀ a b, f (.seq a b) = (f a && f b)) {n : Nat}
    {sha3 apple two : Bool} (h : f (Impl.SlhDsa.AArch64.Thash4.thash4 16 sha3 apple two) = true)
    (hb : f (.block (Impl.SlhDsa.AArch64.Thash4.extract (Impl.SlhDsa.AArch64.Thash4.hybrid sha3 apple two) n ++
      Impl.SlhDsa.AArch64.Thash4.restore)) = true) :
    f (Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple two) = true := by
  unfold Impl.SlhDsa.AArch64.Thash4.thash4 at h ⊢
  rw [hf, hf, hf, hf, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hb⟩

theorem thash4_side (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple two : Bool) :
    Scrub.sideAll (fun i => !i.writesDit) (Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple two) = true := by
  refine thash4_of_16 (f := Scrub.sideAll fun i => !i.writesDit) (fun _ _ => rfl) ?_ ?_
  · cases apple <;> cases sha3 <;> cases two <;> lit_decide
  · generalize Impl.SlhDsa.AArch64.Thash4.hybrid sha3 apple two = hy
    rcases hn with rfl | rfl | rfl <;> cases hy <;> lit_decide

theorem thash4_depth (n : Nat) (_ : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple two : Bool) :
    (Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple two).aarch64Depth ≤ 3 := by
  refine of_decide_eq_true (thash4_of_16 (f := fun c => decide (c.aarch64Depth ≤ 3)) (fun a b => ?_) ?_ rfl)
  · rw [← Bool.decide_and]; exact decide_eq_decide.mpr Nat.max_le
  · cases apple <;> cases sha3 <;> cases two <;> lit_decide

theorem thash4_plain (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple two : Bool) :
    Impl.Frame.AArch64.plain (Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple two) .rust true = true := by
  refine thash4_of_16 (f := fun c => Impl.Frame.AArch64.plain c .rust true) (fun _ _ => rfl) ?_ ?_
  · cases apple <;> cases sha3 <;> cases two <;> lit_decide
  · generalize Impl.SlhDsa.AArch64.Thash4.hybrid sha3 apple two = hy
    rcases hn with rfl | rfl | rfl <;> cases hy <;> lit_decide

theorem thash4_framed (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple two : Bool) :
    CallsFramed.Recordable (Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple two) true 0 := by
  refine CallsFramed.recordable_of_plain (CallsFramed.rec_zero.trans ?_) ?_ (thash4_plain n hn sha3 apple two)
  · refine thash4_of_16 (f := CallsFramed.B true) (fun _ _ => rfl) ?_ rfl
    cases apple <;> cases sha3 <;> cases two <;> lit_decide
  · cases apple <;> cases sha3 <;> cases two <;> rfl

/-- `thash4`'s calls of the permutation are plain, for each output size, so that `calls_framed`
finds it by instance in code generic over the variant rather than evaluating it. -/
instance (sha3 apple two : Bool) :
    CallsFramed.Plain (Impl.SlhDsa.AArch64.Thash4.thash4 16 sha3 apple two) .rust true :=
  ⟨thash4_plain 16 (by decide) sha3 apple two⟩
instance (sha3 apple two : Bool) :
    CallsFramed.Plain (Impl.SlhDsa.AArch64.Thash4.thash4 24 sha3 apple two) .rust true :=
  ⟨thash4_plain 24 (by decide) sha3 apple two⟩
instance (sha3 apple two : Bool) :
    CallsFramed.Plain (Impl.SlhDsa.AArch64.Thash4.thash4 32 sha3 apple two) .rust true :=
  ⟨thash4_plain 32 (by decide) sha3 apple two⟩

/-- `thash4` for outputs of `n` bytes over the two-way permutation `v`,
named with its suffix. -/
def Thash4Impl.ofX2 (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32) (v : Proof.Sha3.AArch64.X2Permutation)
    (apple : Bool := false) :
    Thash4Impl .shake n where
  sfx := if apple then "_sha3_apple" else v.suffix
  apple := apple
  sha3 := v.sha3 == .simd
  code := Impl.SlhDsa.AArch64.Thash4.thash4 n (v.sha3 == .simd) apple
  code_eq _ := rfl
  verified := thash4_verified n hn (v.sha3 == .simd) apple
  side := thash4_side n hn (v.sha3 == .simd) apple false
  depth := thash4_depth n hn (v.sha3 == .simd) apple false
  plain := thash4_plain n hn (v.sha3 == .simd) apple false
  t1 := Impl.SlhDsa.AArch64.Thash4.thash4 n (v.sha3 == .simd) apple true
  t1_eq _ := rfl
  pair_verified := verifiedAt (thash2_verified n hn (v.sha3 == .simd) apple) _
  t1_verified := by
    have h := thash2_verified n hn (v.sha3 == .simd) apple
    exact ⟨fun s hs => (h.1 s hs).imp fun _ ⟨s', e, a, ho, hf⟩ =>
      ⟨s', e, a, fun ht => ho ht 0 (by decide), hf⟩, h.2.1, h.2.2⟩
  t1_side := thash4_side n hn (v.sha3 == .simd) apple true
  t1_depth := thash4_depth n hn (v.sha3 == .simd) apple true
  t1_plain := thash4_plain n hn (v.sha3 == .simd) apple true
  codeF := thash4_framed n hn (v.sha3 == .simd) apple false
  t1F := thash4_framed n hn (v.sha3 == .simd) apple true

end VG.Proof.SlhDsa.AArch64
