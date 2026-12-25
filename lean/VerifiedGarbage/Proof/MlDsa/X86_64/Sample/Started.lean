module

public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.MlDsa.Sample.Hash
public import VerifiedGarbage.Proof.Sha3.Stream
import VerifiedGarbage.Proof.MlKem.Mem

/-!
# ML-DSA on x86-64: samplers whose working space holds the start of their SHAKE output

The contracts of x86-64's `vg_mldsa_rej_bounded_poly`, which takes whether its
working space is `Started`, and of `vg_mldsa_bounded_streams`, which starts
four or eight. Only key generation calls them.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample

open VG.Spec VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt stateAt shakeSuffix)
open VG.Proof.MlDsa
open VG.Proof.MlDsa.Sample (padded)
open VG.Proof.Sha3 (iterF)

/-- The working space at `w` holds the first 272 bytes of `H(B)` (2 blocks), and the Keccak state
after them. -/
structure Started (m : Mem) (w : Addr) (B : List Byte) : Prop where
  out : bytesAt m (w + BitVec.ofNat 64 840) 272 = H B 272
  st : stateAt m w = iterF 1 (padded 136 shakeSuffix B)

theorem Started.frame {m m' : Mem} {w : Addr} {B : List Byte} (h : Started m w B) {rs : List Region} (hf : Frame rs m m')
    (h1 : ∀ r ∈ rs, Region.Disjoint ⟨w, 200⟩ r) (h2 : ∀ r ∈ rs, Region.Disjoint ⟨w + BitVec.ofNat 64 840, 272⟩ r) : Started m' w B :=
  ⟨(MlKem.bytesAt_frame hf h2 (by decide)).trans h.out,
    (Proof.Sha3.stateAt_congr fun _ hj => hf.bytes h1 (by show (200 : Nat) ≤ 2 ^ 64; decide) hj).trans h.st⟩

theorem Started.congr {m m' : Mem} {w : Addr} {B : List Byte} (h : Started m w B)
    (he : ∀ k < 1112, m' (w + BitVec.ofNat 64 k) = m (w + BitVec.ofNat 64 k)) : Started m' w B :=
  ⟨(MlKem.bytesAt_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact he _ (by omega)).trans h.out,
    (Proof.Sha3.stateAt_congr fun j hj => he j (by omega)).trans h.st⟩

/-- `vg_mldsa_rej_bounded_poly(seed, eta, a, scratch, ready: u32) -> u32`. -/
def rejBoundedSig : Sig where
  params := [("seed", .array false .u8 66), ("eta", .int .u32 true), ("a", .array true .u32 256),
    ("scratch", .array true .u64 256), ("ready", .int .u32 true)]
  ret := some .u32

/-- `Proof.MlDsa.rejBoundedContract`, for a `scratch` that is `Started` unless `ready` is 0. -/
def rejBoundedContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  rejBoundedSig.contract A
    (pre := fun seed eta _a scratch ready m => (eta.toNat = 2 ∨ eta.toNat = 4) ∧
      (ready = 0 ∨ Started m scratch (bytesAt m seed 66)))
    (post := fun seed eta a _scratch _ready m m' r =>
      (r = 1 → Reduced m' a) ∧
        Outcome (fun b => (rejBoundedPoly eta.toNat b.rejBounded (bytesAt m seed 66)).map toRq) r
          (polyAt m' a))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun seed eta _a _scratch _ready m => rejBoundedLeak eta.toNat (bytesAt m seed 66))

/-- `vg_mldsa_bounded_streams(seed: *const [u8; 64], r: u32, out: *mut [u64; 1364], n: u32) -> u32`. -/
def streamsSig : Sig where
  params := [("seed", .array false .u8 64), ("r", .int .u32 true), ("out", .array true .u64 1364), ("n", .int .u32 true)]
  ret := some .u32

/-- The seed `ρ′ ‖ r ‖ 0` of entry `r` of `s₁ ‖ s₂`. -/
def seedR (ρ : List Byte) (r : Nat) : List Byte := ρ ++ [BitVec.ofNat 8 r, 0]

/-- Returns 1, with the `4 n` working spaces 1152 bytes apart from `out` `Started` for the seeds of entries
`r`, `r - 1`, …, if `v`; and 0 otherwise. -/
def streamsContract (v : Bool) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  streamsSig.contract A
    (pre := fun _seed r _out n _m => r.toNat < 256 ∧ (n.toNat = 1 ∨ n.toNat = 2) ∧ 4 * n.toNat ≤ r.toNat + 1)
    (post := fun seed r out n m m' ret => ret = (if v then 1 else 0) ∧ (v = true → ∀ k < 4 * n.toNat,
      Started m' (out + BitVec.ofNat 64 (1152 * k)) (seedR (bytesAt m seed 64) (r.toNat - k))))
    (writeArgs := true)
    (stack := stack)

end VG.Proof.MlDsa.X86_64.Sample
