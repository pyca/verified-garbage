module

public import VerifiedGarbage.Proof.MlDsa.Contract
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.AddrArith

/-! # ML-DSA on x86-64: the contract of `vg_mldsa_rej_ntt_poly8` -/

@[expose] public section

namespace VG.Proof.MlDsa

open VG
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- `vg_mldsa_rej_ntt_poly8(seeds: *const [u8; 272], a: *mut [u32; 2048], scratch: *mut [u64; 1152]) -> u32`. -/
def rejNTT8Sig : Sig where
  params := [("seeds", .array false .u8 272), ("a", .array true .u32 2048),
    ("scratch", .array true .u64 1152)]
  ret := some .u32

/-- `RejNTTPoly` eight times, as `rejNTT3Contract` does it three times: with
the 34-byte seeds `ρ₀, …, ρ₇` at `seeds` (`seed4`), writes `RejNTTPoly(ρₖ)`
to the polynomial at `a + 1024 k` (`poly4`), reduced, for each `k`, and
returns 1; or returns 0 if one does not finish within the least bound, and
`a` is unspecified. May leak the seeds. -/
def rejNTT8Contract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  rejNTT8Sig.contract A
    (post := fun seeds a _scratch m m' r =>
      (r = 1 → ∀ k < 8, Reduced m' (poly4 a k)) ∧
        ((r = 1 ∧ ∀ k < 8, ∃ b : Bounds,
            rejNTTPoly b.rejNTT (seed4 m seeds k) = some (polyAt m' (poly4 a k))) ∨
          (r = 0 ∧ ∃ k < 8, rejNTTPoly minBounds.rejNTT (seed4 m seeds k) = none)))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun seeds _a _scratch m => leakBytes (bytesAt m seeds 272))

/-- The 272 bytes of the seeds, from each seed. -/
theorem bytes272 {m m' : Mem} {a a' : Addr} (h : ∀ k < 8, seed4 m a k = seed4 m' a' k) :
    bytesAt m a 272 = bytesAt m' a' 272 := by
  refine List.ext_getElem (by rw [Proof.MlKem.bytesAt_length, Proof.MlKem.bytesAt_length]) fun i hi _ => ?_
  rw [Proof.MlKem.bytesAt_length] at hi
  have e := congrArg (List.getD · (i % 34) 0) (h (i / 34) (by omega))
  simp only [seed4] at e
  rw [Proof.MlKem.bytesAt_getD _ _ (Nat.mod_lt _ (by decide)), Proof.MlKem.bytesAt_getD _ _ (Nat.mod_lt _ (by decide)),
    BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at e
  rw [Proof.MlKem.bytesAt_getElem, Proof.MlKem.bytesAt_getElem]
  exact e

end VG.Proof.MlDsa
