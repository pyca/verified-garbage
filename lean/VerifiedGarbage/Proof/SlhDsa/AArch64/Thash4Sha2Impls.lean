module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Impl
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Sha2Neon
public import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
public import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller
import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Sha2Lit
import VerifiedGarbage.Proof.Sha256.AArch64.Lit
import VerifiedGarbage.Proof.Sha256.AArch64.Sha2.Lit
public import VerifiedGarbage.Proof.Sha256.AArch64.Sha2Backend
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Sha2Lit
meta import VerifiedGarbage.Proof.Sha256.AArch64.Lit
meta import VerifiedGarbage.Proof.Sha256.AArch64.Sha2.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneCaller

-- separate module: the variant list (`Proof/Variants/SlhDsaSha2/AArch64.lean`) only names the implementations; their records and the facts they are built from are the algorithm's proofs.

/-!
# SLH-DSA on AArch64: the implementations of SHA2's `thash4`

`Thash4Sha2.thash4 C.name C.code` meets `thash4Contract sha2Fam 16` for each
SHA-256 compression function `C` (`Proof/Variants/Sha256Compress/AArch64.lean`):
its correctness (`Thash4Sha2.correct`), its constant time (the taint
analysis of the vector registers, with the compression function's code in
it, from the pointers, `stride` and `len`), and a state its precondition
holds in. Each is a `Thash4Impl .sha2 16`, named with the compression
function's suffix. The SHA-2 variant selects the paired short-block path
by public length (`Sha2Pair.dispatch_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Thash4Sha2

open VG VG.AArch64
open VG.Proof.SlhDsa.AArch64 (sha2Fam Thash4Pre thash4Contract thash1Contract Thash4Impl Thash4Fam)

/-- A state `thash4`'s precondition holds in, for SHA2. -/
def sat : State where
  gpr r := match r with
    | .x0 => 0x10000 | .x1 => 128 | .x2 => 64 | .x3 => BitVec.ofNat 64 (0x10000 + 48) | .x4 => 0x20000
    | _ => 0
  sp := 0x40000
  mem _ := 0
  rd := [⟨0x20000 + BitVec.ofNat 64 3072, 32⟩]
  wr := [⟨0x10000, 512⟩, ⟨0x20000, 1024⟩]

theorem sat_pre : Thash4Pre sha2Fam 16 sat :=
  ⟨rfl, rfl, Region.disjoint_of_sep (by decide), by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    ⟨by decide, by decide⟩, by decide⟩

theorem agree {s₁ s₂ : State} (h : (thash4Contract sha2Fam 16).pub s₁ s₂) :
    VectorTaint.Agree (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4]) s₁ s₂ :=
  ⟨⟨h.2.2.2.2.2, fun r hr => by
    simp only [VectorTaint.ofRegs, Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1⟩, fun v hv => by simp [VectorTaint.ofRegs] at hv⟩

theorem agreeL {s₁ s₂ : State} (h : (thash4Contract sha2Fam 16).pub s₁ s₂) :
    VG.AArch64.Taint.Agree (VG.AArch64.Taint.ofRegs [.x0, .x1, .x2, .x3, .x4]) s₁ s₂ := by
  obtain ⟨p1, p2, p3, p4, p5, hsp⟩ := h
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

/-- The scalar compression function keeps the pointers in lanes of vector
registers, so the analysis is the one that follows the lanes (`LaneTaint`). -/
theorem ct_scalar : ConstantTime isa (thash4Contract sha2Fam 16).pre (thash4Contract sha2Fam 16).pub
    (Impl.SlhDsa.AArch64.Sha2Neon.dispatch (Impl.SlhDsa.AArch64.Thash4Sha2.thash4 "vg_sha256_compress" Impl.Sha256.AArch64.compress)) :=
  LaneTaint.constantTime (VG.AArch64.Taint.ofRegs [.x0, .x1, .x2, .x3, .x4]) (fun _ _ _ _ h => agreeL h)
    (hc := _) (by taint_decide)

theorem ct_sha2 : ConstantTime isa (thash4Contract sha2Fam 16).pre (thash4Contract sha2Fam 16).pub
    (Impl.SlhDsa.AArch64.Sha2Pair.dispatch (Impl.SlhDsa.AArch64.Thash4Sha2.thash4 "vg_sha256_compress_sha2" Impl.Sha256.AArch64.Sha2.compress)) :=
  Taint.constantTime_of_exists (A := VectorTaint.taint) (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4])
    (fun _ _ _ _ h => agree h) ⟨_, by taint_decide⟩

theorem ct_scalar1 : ConstantTime isa (thash1Contract sha2Fam 16).pre (thash1Contract sha2Fam 16).pub
    (Impl.SlhDsa.AArch64.Thash4Sha2.narrow "vg_sha256_compress" Impl.Sha256.AArch64.compress) :=
  LaneTaint.constantTime (VG.AArch64.Taint.ofRegs [.x0, .x1, .x2, .x3, .x4]) (fun _ _ _ _ h => agreeL h)
    (hc := _) (by taint_decide)

theorem ct_sha2_1 : ConstantTime isa (thash1Contract sha2Fam 16).pre (thash1Contract sha2Fam 16).pub
    (Impl.SlhDsa.AArch64.Sha2Pair.narrow (Impl.SlhDsa.AArch64.Thash4Sha2.thash1 "vg_sha256_compress_sha2" Impl.Sha256.AArch64.Sha2.compress)) :=
  Taint.constantTime_of_exists (A := VectorTaint.taint) (VectorTaint.ofRegs [.x0, .x1, .x2, .x3, .x4])
    (fun _ _ _ _ h => agree h) ⟨_, by taint_decide⟩

/-- SHA2's `thash4` over the compression function with the SHA-2
instructions (FEAT_SHA256). -/
def sha2_16 : Thash4Impl .sha2 16 where
  sfx := Proof.Sha256.AArch64.Sha2.backend.suffix
  sha3 := false
  code := Impl.SlhDsa.AArch64.Sha2Pair.dispatch (Impl.SlhDsa.AArch64.Thash4Sha2.thash4 "vg_sha256_compress_sha2" Impl.Sha256.AArch64.Sha2.compress)
  code_eq h := nomatch h
  verified := ⟨fun _ hs => by
      obtain ⟨t, s', he, h1, h2⟩ := Sha2Pair.dispatch_ok Proof.Sha256.AArch64.Sha2.backend hs
      exact ⟨t, s', he, h1, h2⟩, ct_sha2, ⟨_, sat_pre⟩⟩
  side := by lit_decide
  depth := by lit_decide
  plain := by lit_decide
  t1 := Impl.SlhDsa.AArch64.Sha2Pair.narrow (Impl.SlhDsa.AArch64.Thash4Sha2.thash1 "vg_sha256_compress_sha2" Impl.Sha256.AArch64.Sha2.compress)
  t1_eq h := nomatch h
  pair_verified := ⟨fun _ hs => by
      obtain ⟨t, s', he, h1, h2⟩ := Sha2Pair.narrow_ok Proof.Sha256.AArch64.Sha2.backend hs
      exact ⟨t, s', he, h1, h2.2⟩, ct_sha2_1, ⟨_, sat_pre⟩⟩
  t1_verified := ⟨fun _ hs => by
      obtain ⟨t, s', he, h1, h2⟩ := Sha2Pair.narrow_ok Proof.Sha256.AArch64.Sha2.backend hs
      exact ⟨t, s', he, h1, h2.1⟩, ct_sha2_1, ⟨_, sat_pre⟩⟩
  t1_side := by lit_decide
  t1_depth := by lit_decide
  t1_plain := by lit_decide

/-- SHA2's `thash4` over the compression function in general registers. -/
def scalar16 : Thash4Impl .sha2 16 where
  sfx := Proof.Sha256.AArch64.Scalar.backend.suffix
  sha3 := false
  code := Impl.SlhDsa.AArch64.Sha2Neon.dispatch (Impl.SlhDsa.AArch64.Thash4Sha2.thash4 "vg_sha256_compress" Impl.Sha256.AArch64.compress)
  code_eq h := nomatch h
  verified := ⟨fun _ hs => by
      obtain ⟨t, s', he, h1, h2⟩ := Sha2Neon.dispatch_ok Proof.Sha256.AArch64.Scalar.backend hs
      exact ⟨t, s', he, h1, h2⟩, ct_scalar, ⟨_, sat_pre⟩⟩
  side := by lit_decide
  depth := by lit_decide
  plain := by lit_decide
  t1 := Impl.SlhDsa.AArch64.Thash4Sha2.narrow "vg_sha256_compress" Impl.Sha256.AArch64.compress
  t1_eq h := nomatch h
  pair_verified := ⟨fun _ hs => by
      obtain ⟨t, s', he, h1, h2⟩ := narrow_ok Proof.Sha256.AArch64.Scalar.backend hs
      exact ⟨t, s', he, h1, h2.2⟩, ct_scalar1, ⟨_, sat_pre⟩⟩
  t1_verified := ⟨fun _ hs => by
      obtain ⟨t, s', he, h1, h2⟩ := narrow_ok Proof.Sha256.AArch64.Scalar.backend hs
      exact ⟨t, s', he, h1, h2.1⟩, ct_scalar1, ⟨_, sat_pre⟩⟩
  t1_side := by lit_decide
  t1_depth := by lit_decide
  t1_plain := by lit_decide

end VG.Proof.SlhDsa.AArch64.Thash4Sha2
