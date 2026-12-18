module

public import VerifiedGarbage.Proof.SlhDsa.X86.Contracts
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on x86 (32-bit): the table of `thash4` in a witness's memory

The contracts of the internal functions ask for the table that `thash4`
reads at `work + 1600` (`Env.rc`, `Thash4Fam.Tab`): nothing for SHAKE, for
SHA2 the hash value of SHA-256 after `PK.seed`'s block (`MidTable`). The
states that show their preconditions satisfiable (`wsat`, `lsat`, …) hold,
over their memory, the table of the key of 16 zero bytes at `w + 1600`
(`withTab w m`), which leaves every other byte of `m` as it was
(`withTab_off`, `bytesAt_withTab`): so the table of every family the proofs
cover holds there for the key of `n` zero bytes (`withTab_tab`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86

open VG VG.X86
open VG.Spec.Sha3 (bytesAt)

/-- The hash value after the block of the key of 16 zero bytes. -/
def witMid : Spec.Sha256.HashValue :=
  Proof.Sha256.md.compressList Spec.Sha256.H0
    (List.replicate 16 0 ++ Spec.SlhDsa.toByte 0 (64 - (List.replicate 16 (0 : Byte)).length)) 1

/-- Byte `i` of `witMid` in memory (little-endian words). -/
def witMidByte (i : Nat) : Byte := (witMid.toList.getD (i / 4) 0).extractLsb' (8 * (i % 4)) 8

/-- `m` with `witMid` at `w + 1600`. -/
def withTab (w : Addr) (m : Mem) : Mem := fun x =>
  if 1600 ≤ (x - w).toNat ∧ (x - w).toNat < 1632 then witMidByte ((x - w).toNat - 1600) else m x

theorem withTab_at (w : Addr) (m : Mem) {q : Nat} (hq : q < 2 ^ 64) :
    withTab w m (w + BitVec.ofNat 64 q) =
      if 1600 ≤ q ∧ q < 1632 then witMidByte (q - 1600) else m (w + BitVec.ofNat 64 q) := by
  simp only [withTab, Mem.sub_ofNat_toNat w hq]

/-- A byte apart from the table. -/
theorem withTab_off (w : Addr) (m : Mem) {q : Nat} (h : q < 1600 ∨ 1632 ≤ q) (hq : q < 2 ^ 64) :
    withTab w m (w + BitVec.ofNat 64 q) = m (w + BitVec.ofNat 64 q) := by
  rw [withTab_at w m hq, ite_eq_right (by omega_using [h])]

/-- Bytes apart from the table. -/
theorem bytesAt_withTab (w : Addr) (m : Mem) {o l : Nat} (h : o + l ≤ 1600 ∨ 1632 ≤ o) (hl : o + l < 2 ^ 64) :
    bytesAt (withTab w m) (w + BitVec.ofNat 64 o) l = bytesAt m (w + BitVec.ofNat 64 o) l :=
  Proof.MlKem.bytesAt_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, withTab_off w m (by omega_using [h, hi]) (by omega_using [hl, hi])]

theorem withTab_mid (w : Addr) (m : Mem) : MidTable (List.replicate 16 0) (withTab w m) w := by
  show Spec.Sha256.stateAt _ _ = witMid
  apply Vector.ext
  intro j hj
  simp only [Spec.Sha256.stateAt, Vector.getElem_ofFn, Mem.readW, Nat.reduceDiv]
  refine (congrArg (BitVec.setWidth 32) (Mem.read_eq_of_bytes (v := witMid[j]) fun i hi => ?_)).trans
    (BitVec.setWidth_eq _)
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    withTab_at w m (by omega_using [hj, hi]), ite_eq_left ⟨by omega_using [], by omega_using [hj, hi]⟩]
  simp only [witMidByte]
  rw [show (1600 + (4 * j + i) - 1600) / 4 = j by omega_using [hi],
    show (1600 + (4 * j + i) - 1600) % 4 = i by omega_using [hi]]
  simp [List.getD_eq_getElem?_getD, hj]

/-- The table of the family of SLH-DSA-SHA2-128s or a SHAKE parameter set,
for the key of `n` zero bytes. -/
theorem withTab_tab {p : Spec.SlhDsa.Params} (hp : Proof.SlhDsa.Fam7 p) (w : Addr) (m : Mem) :
    (famOf p).Tab (List.replicate p.n 0) (withTab w m) w := by
  rcases hp with hf | rfl
  · rw [famOf_shake hf]; trivial
  · rw [famOf_sha2 rfl]; exact withTab_mid w m

end VG.Proof.SlhDsa.X86
