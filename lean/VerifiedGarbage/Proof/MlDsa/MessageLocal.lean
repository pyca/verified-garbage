module

public import VerifiedGarbage.Spec.MlDsa.Contract
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-DSA's message signing: where its contract reads the memory

The contracts of the hedged message signing (`signMessageContract`,
`preparedSignMessageContract`) read the memory on entry only within the
buffers, and on return only within the signature: a wrapper that calls it
from a frame of its own, whose bytes the callee's contract reads on entry
and the wrapper's pop loses, meets the same contract (`post_entry`,
`post_out`, `leak_local`), on every target. The lengths are those the
calling convention gives (`len_le` on a target with 64-bit pointers).
-/

@[expose] public section

namespace VG.Proof.MlDsa.MessageLocal

open VG VG.Spec.MlDsa

/-- The hedged postcondition, read from the memory on entry `m` within the
buffers: `m₂` agreeing with `m` there gives the same. -/
theorem post_entry (p : Params) {sk msg ctx rnd sig : BitVec 64} {ml cl : Nat} {m m₂ m' : Mem} {r : BitVec 32}
    (e1 : Spec.Sha3.bytesAt m₂ sk p.skLen = Spec.Sha3.bytesAt m sk p.skLen)
    (e2 : Spec.Sha3.bytesAt m₂ msg ml = Spec.Sha3.bytesAt m msg ml)
    (e3 : Spec.Sha3.bytesAt m₂ ctx cl = Spec.Sha3.bytesAt m ctx cl)
    (e4 : Spec.Sha3.bytesAt m₂ rnd 32 = Spec.Sha3.bytesAt m rnd 32)
    (e5 : Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen)
    (h : match formatMessage (Spec.Sha3.bytesAt m ctx cl) (Spec.Sha3.bytesAt m msg ml) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
      | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
          (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m' sig p.sigLen)) :
    match formatMessage (Spec.Sha3.bytesAt m₂ ctx cl) (Spec.Sha3.bytesAt m₂ msg ml) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m' sig p.sigLen = Spec.Sha3.bytesAt m₂ sig p.sigLen
      | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m₂ sk p.skLen) M'
          (Spec.Sha3.bytesAt m₂ rnd 32)) r (Spec.Sha3.bytesAt m' sig p.sigLen) := by
  rw [e1, e2, e3, e4, e5]
  exact h

/-- The hedged postcondition, read from the memory on return `m₁` within the
signature. -/
theorem post_out (p : Params) {sk msg ctx rnd sig : BitVec 64} {ml cl : Nat} {m m₁ m₂ : Mem} {r : BitVec 32}
    (e : Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m₁ sig p.sigLen)
    (h : match formatMessage (Spec.Sha3.bytesAt m ctx cl) (Spec.Sha3.bytesAt m msg ml) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m₁ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
      | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
          (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₁ sig p.sigLen)) :
    match formatMessage (Spec.Sha3.bytesAt m ctx cl) (Spec.Sha3.bytesAt m msg ml) with
      | none => r = 2 ∧ Spec.Sha3.bytesAt m₂ sig p.sigLen = Spec.Sha3.bytesAt m sig p.sigLen
      | some M' => Outcome (fun b => signInternal p b (Spec.Sha3.bytesAt m sk p.skLen) M'
          (Spec.Sha3.bytesAt m rnd 32)) r (Spec.Sha3.bytesAt m₂ sig p.sigLen) := by
  rw [e]
  exact h

/-- The hedged leak reads the memory only within the buffers. -/
theorem leak_local (p : Params) {sk msg ctx rnd : BitVec 64} {ml cl : Nat} {m₁ m₂ : Mem}
    (e1 : Spec.Sha3.bytesAt m₂ sk p.skLen = Spec.Sha3.bytesAt m₁ sk p.skLen)
    (e2 : Spec.Sha3.bytesAt m₂ msg ml = Spec.Sha3.bytesAt m₁ msg ml)
    (e3 : Spec.Sha3.bytesAt m₂ ctx cl = Spec.Sha3.bytesAt m₁ ctx cl)
    (e4 : Spec.Sha3.bytesAt m₂ rnd 32 = Spec.Sha3.bytesAt m₁ rnd 32) :
    signMessageLeak p (Spec.Sha3.bytesAt m₁ sk p.skLen) (Spec.Sha3.bytesAt m₁ msg ml)
        (Spec.Sha3.bytesAt m₁ ctx cl) (Spec.Sha3.bytesAt m₁ rnd 32) =
      signMessageLeak p (Spec.Sha3.bytesAt m₂ sk p.skLen) (Spec.Sha3.bytesAt m₂ msg ml)
        (Spec.Sha3.bytesAt m₂ ctx cl) (Spec.Sha3.bytesAt m₂ rnd 32) := by
  rw [e1, e2, e3, e4]

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_in {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [hn, hi]

theorem len_le (x : BitVec 64) : (x.setWidth 64).toNat ≤ x.toNat := Nat.le_of_eq (by rw [BitVec.setWidth_eq])

end VG.Proof.MlDsa.MessageLocal
