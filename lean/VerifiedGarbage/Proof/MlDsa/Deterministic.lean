module

public import VerifiedGarbage.TCB.Sig
public import VerifiedGarbage.Spec.MlDsa.Deterministic
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ML-DSA's deterministic message signing: what every target shares

The deterministic functions (`Spec/MlDsa/Deterministic.lean`) call the code
of the hedged ones (`sign_message`, `sign_message_prepared`) with the
address of 32 zero bytes as `rnd`. `hedSig` is the hedged functions'
signature, `detSig` the deterministic ones', which has no `rnd`; `ins vs z`
is the hedged functions' arguments for the deterministic ones' `vs`, with `z`
as `rnd`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Det

open VG

/-- A key as a signature has it: an array of `n` elements. -/
structure KeyArr where
  elem : Elem
  n : Nat

/-- The hedged functions' signature, with the private key `k`, the
signature of `L` and the working space of `W` words. -/
def hedSig (k : KeyArr) (L W : Nat) : Sig where
  params := [("sk", .array false k.elem k.n), ("msg", .slice false .u8 "msg_len"),
    ("ctx", .slice false .u8 "ctx_len"), ("rnd", .array false .u8 32),
    ("sig", .array true .u8 L), ("scratch", .array true .u64 W)]
  ret := some .u32

/-- The deterministic functions' signature: `hedSig` without `rnd`. -/
def detSig (k : KeyArr) (L W : Nat) : Sig where
  params := [("sk", .array false k.elem k.n), ("msg", .slice false .u8 "msg_len"),
    ("ctx", .slice false .u8 "ctx_len"), ("sig", .array true .u8 L),
    ("scratch", .array true .u64 W)]
  ret := some .u32

/-- The arguments `vs` of `detSig` with `z` inserted as `rnd`. -/
def ins (vs : List (BitVec 64)) (z : BitVec 64) : List (BitVec 64) := vs.take 5 ++ z :: vs.drop 5

/-- The table of four zero words whose address the deterministic functions
pass as `rnd`, where a target has tables of constants. -/
def zeroRnd : String × List (BitVec 64) := ("VG_MLDSA_ZERO_RND", [0, 0, 0, 0])

/-- 32 zero bytes are `deterministicRnd`. -/
theorem bytesAt_zero {m : Mem} {z : Addr} (h : ∀ i < 32, m (z + BitVec.ofNat 64 i) = 0) :
    Spec.Sha3.bytesAt m z 32 = Spec.MlDsa.deterministicRnd := by
  simp only [Spec.Sha3.bytesAt, Spec.MlDsa.deterministicRnd]
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi)]
  rfl

/-- Four zero words are 32 zero bytes. -/
theorem zero_of_words {m : Mem} {a : Addr}
    (h : ∀ i < 4, m.readW (a + BitVec.ofNat 64 (8 * i)) 64 = 0) :
    ∀ i < 32, m (a + BitVec.ofNat 64 i) = 0 := by
  intro i hi
  have e : a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 (i % 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod]
  rw [e, ← Mem.extractLsb'_read m _ (n := 8) (Nat.mod_lt _ (by decide))]
  have hw := h (i / 8) (by omega)
  have hw' : m.read (a + BitVec.ofNat 64 (8 * (i / 8))) 8 = 0 := hw
  rw [hw']
  simp

/-- `m` with the 32 bytes at `z` zeroed. -/
def zeroed (m : Mem) (z : Addr) : Mem := fun a => if (a - z).toNat < 32 then 0 else m a

theorem zeroed_out {m : Mem} {z a : Addr} {R : Region} (hR : R.Disjoint ⟨z, 32⟩) (ha : R.Contains a 1) :
    zeroed m z a = m a := by
  simp only [zeroed]
  exact ite_eq_right_iff.mpr fun h => absurd h (hR a ha)

theorem zeroed_readW (m : Mem) (z : Addr) {i : Nat} (hi : i < 4) :
    (zeroed m z).readW (z + BitVec.ofNat 64 (8 * i)) 64 = 0 := by
  have h : ∀ j < 64 / 8, zeroed m z (z + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) =
      (fun _ => (0 : Byte)) (z + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
    intro j hj
    simp only [zeroed]
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Offset.add_sub_cancel_left, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    simp only [show 8 * i + j < 32 by omega, ↓reduceIte]
  rw [Mem.readW_congr (w := 64) (m' := fun _ => (0 : Byte)) h]
  simp only [Mem.readW, Mem.read]
  decide

end VG.Proof.MlDsa.Det
