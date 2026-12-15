module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.PHash
public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.PShape
public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.SeedAdd
public import VerifiedGarbage.Proof.Bignum.AArch64.Called
public import VerifiedGarbage.Proof.Bignum.Words
public import VerifiedGarbage.Proof.Dsa.AArch64.Generation.HashPlan
public import VerifiedGarbage.Proof.Dsa.Generation.PCandidate
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
public import VerifiedGarbage.Proof.RsaOaep.AArch64.Basic
public import VerifiedGarbage.Spec.Dsa
public import VerifiedGarbage.Spec.Rsa.Contract
import VerifiedGarbage.Impl.Bignum.AArch64.Core
import VerifiedGarbage.Proof.Bignum.AArch64.Run
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Dsa.AArch64.Run
import VerifiedGarbage.Proof.Dsa.Digest
import VerifiedGarbage.Proof.Dsa.Encoding
import VerifiedGarbage.Proof.Dsa.Generation.Memory
import VerifiedGarbage.Proof.Dsa.Generation.SeedAdd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.ListSnoc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.WriteBytes


/-! ### `Dsa.AArch64.Generation.SeedAdd`, which the modules that import this one used -/

section

/-! # Wrapped addition across an entire seed -/

-- Formerly `VerifiedGarbage/Proof/Dsa/AArch64/Generation/SeedByte.lean`, which only this module imported.
section

/-! # Carry propagation for one wrapped-seed byte -/

section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64

private theorem byte_add (c : Nat) (b : Byte) :
    BitVec.ofNat 64 c + b.setWidth 64 = BitVec.ofNat 64 (b.toNat + c) := by
  have hb := b.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem seedAddByte_ok {s : State} {rp op : Addr} {i carry : Nat} {b : Byte}
    (hi : i < 4096) (hc : carry < 2 ^ 32) (hrp : s.gpr .x1 = rp) (hop : s.gpr .x2 = op)
    (hcarry : s.gpr .x0 = BitVec.ofNat 64 carry)
    (hrd : InRegions (s.rd ++ s.wr) (off rp i) 1)
    (hwr : InRegions s.wr (off op i) 1) (hb : s.mem (off rp i) = b) :
    WP isa (.block (Impl.Dsa.AArch64.Generation.seedAddByte i)) s fun t =>
      t.gpr .x0 = BitVec.ofNat 64 ((b.toNat + carry) / 256) ∧
      t.mem = s.mem.writeW (off op i) (BitVec.ofNat 8 (b.toNat + carry)) ∧ Keep [.x0, .x3] s t := by
  refine WP.mono (WP.keep [.x0, .x3] (Q := fun t =>
      t.gpr .x0 = BitVec.ofNat 64 ((b.toNat + carry) / 256) ∧
      t.mem = s.mem.writeW (off op i) (BitVec.ofNat 8 (b.toNat + carry))) ?_ rfl rfl rfl)
    fun _ ⟨⟨hv, hm⟩, hk⟩ => ⟨hv, hm, hk⟩
  simp only [off] at hrd hwr hb
  unfold Impl.Dsa.AArch64.Generation.seedAddByte
  brun [hrp, hop, hcarry, hrd, hwr, hb, read_one, hi,
    BitVec.setWidth_setWidth (x := b) (v := 32) (w := 64) (by decide), byte_add carry b]
  constructor
  · apply BitVec.eq_of_toNat_eq
    have hb := b.isLt
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    omega
  · congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

end VG.Proof.Dsa.AArch64.Generation
end

end

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Proof.Dsa.Generation

theorem seedAdd20_inl : (linked .v30 (.call s!"vg_dsa_seed_add_{20}" (Impl.Dsa.AArch64.Generation.seedAdd 20)) 1).inl.nrm = (Impl.Dsa.AArch64.Generation.seedAdd 20).nrm := by kernel_rfl
theorem seedAdd20_ok : Dirty.okK lanes (linked .v30 (.call s!"vg_dsa_seed_add_{20}" (Impl.Dsa.AArch64.Generation.seedAdd 20)) 1) = true := by kernel_rfl

theorem seedAdd32_inl : (linked .v30 (.call s!"vg_dsa_seed_add_{32}" (Impl.Dsa.AArch64.Generation.seedAdd 32)) 1).inl.nrm = (Impl.Dsa.AArch64.Generation.seedAdd 32).nrm := by kernel_rfl
theorem seedAdd32_ok : Dirty.okK lanes (linked .v30 (.call s!"vg_dsa_seed_add_{32}" (Impl.Dsa.AArch64.Generation.seedAdd 32)) 1) = true := by kernel_rfl

theorem seedAdd_ok (bs : List Byte) {s : State} {rp op : Addr} {carry : Nat}
    (hlen : bs.length < 4096) (hc : carry < 2 ^ 32)
    (hrp : s.gpr .x1 = rp) (hop : s.gpr .x2 = op)
    (hcarry : s.gpr .x0 = BitVec.ofNat 64 carry)
    (hrd : ∀ i < bs.length, InRegions (s.rd ++ s.wr) (off rp i) 1)
    (hwr : ∀ i < bs.length, InRegions s.wr (off op i) 1)
    (hbytes : ∀ i < bs.length, s.mem (off rp i) = bs.getD i 0)
    (hsep : ∀ i < bs.length, ∀ j < bs.length, off rp i ≠ off op j) :
    WP isa (Impl.Dsa.AArch64.Generation.seedAdd bs.length) s fun t =>
      Spec.Rsa.bytesAt t.mem op bs.length =
        Spec.Dsa.encodeBE bs.length (Spec.Dsa.decodeBE bs + carry) ∧
      (∀ a, (∀ i < bs.length, a ≠ off op i) → t.mem a = s.mem a) ∧ Keep [.x0, .x3] s t := by
  induction bs using VG.List.reverseRecOn generalizing s carry with
  | nil =>
    refine WP.mono (WP.keep [.x0, .x3] (Q := fun t => t = s) (by brun) rfl rfl rfl) fun t ⟨rfl, hk⟩ => ?_
    exact ⟨rfl, fun _ _ => rfl, hk⟩
  | append_singleton bs b ih =>
    simp only [List.length_append, List.length_singleton] at hlen hrd hwr hbytes hsep ⊢
    have hb : s.mem (off rp bs.length) = b := by
      simpa using hbytes bs.length (by omega_using [])
    refine WP.seq (WP.mono (seedAddByte_ok (by omega_using [hlen]) hc hrp hop hcarry (hrd _ (by omega_using [])) (hwr _ (by omega_using [])) hb)
      fun u ⟨hcu, hmu, ku⟩ => ?_)
    have hru : ∀ i < bs.length, InRegions (u.rd ++ u.wr) (off rp i) 1 := by
      intro i hi
      rw [ku.rd, ku.wr]
      exact hrd i (by omega_using [hi])
    have hwu : ∀ i < bs.length, InRegions u.wr (off op i) 1 := by
      intro i hi
      rw [ku.wr]
      exact hwr i (by omega_using [hi])
    have hbu : ∀ i < bs.length, u.mem (off rp i) = bs.getD i 0 := by
      intro i hi
      rw [hmu, WriteBytes.writeW8_apply, ite_eq_right (hsep i (by omega_using [hi]) bs.length (by omega_using [])), hbytes i (by omega_using [hi])]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append, hi]
    have hcp : (b.toNat + carry) / 256 < 2 ^ 32 := by
      have := b.isLt
      omega_using [hc]
    refine WP.mono (ih (by omega_using [hlen]) hcp ((ku.gpr _ (by decide)).trans hrp)
      ((ku.gpr _ (by decide)).trans hop) hcu hru hwu hbu
      (fun i hi j hj => hsep i (by omega_using [hi]) j (by omega_using [hj]))) fun t ⟨hout, hf, kt⟩ => ?_
    refine ⟨?_, ?_, (ku.trans kt).mono (by decide)⟩
    · rw [seedAdd_snoc]
      have hl : t.mem (off op bs.length) = BitVec.ofNat 8 (b.toNat + carry) := by
        rw [hf _ (fun i hi => Offset.add_ofNat_ne op (by omega_using [hlen]) (by omega_using [hlen, hi]) (by omega_using [hi])),
          hmu, WriteBytes.writeW8_apply, ite_eq_left rfl]
      apply List.ext_getElem
      · simp [bytesAt_length, encodeBE_length]
      · intro i hi hi'
        have hil : i < bs.length + 1 := by simpa only [bytesAt_length] using hi
        by_cases hib : i < bs.length
        · have he := congrArg (fun xs : List Byte => xs[i]?) hout
          simpa [Spec.Rsa.bytesAt, off, hib, List.getElem?_append, encodeBE_length] using he
        · have hie : i = bs.length := by omega_using [hil, hib]
          subst i
          simpa [Spec.Rsa.bytesAt, off, List.getElem_append, encodeBE_length] using hl
    · intro a ha
      rw [hf a (fun i hi => ha i (by omega_using [hi])), hmu, WriteBytes.writeW8_apply,
        ite_eq_right (ha bs.length (by omega_using []))]

theorem seedAddCall_ok (bs : List Byte) {s : State} {rp op : Addr} {carry : Nat}
    (hlen : bs.length < 4096) (hc : carry < 2 ^ 32)
    (hrp : s.gpr .x1 = rp) (hop : s.gpr .x2 = op)
    (hcarry : s.gpr .x0 = BitVec.ofNat 64 carry)
    (hrd : ∀ i < bs.length, InRegions (s.rd ++ s.wr) (off rp i) 1)
    (hwr : ∀ i < bs.length, InRegions s.wr (off op i) 1)
    (hbytes : ∀ i < bs.length, s.mem (off rp i) = bs.getD i 0)
    (hsep : ∀ i < bs.length, ∀ j < bs.length, off rp i ≠ off op j) :
    WP isa (Impl.Dsa.AArch64.Generation.seedAddCall bs.length) s fun t =>
      Spec.Rsa.bytesAt t.mem op bs.length =
        Spec.Dsa.encodeBE bs.length (Spec.Dsa.decodeBE bs + carry) ∧
      (∀ a, (∀ i < bs.length, a ≠ off op i) → t.mem a = s.mem a) ∧ Keep [.x16, .x17, .x0, .x3] s t := by
  have h := seedAdd_ok bs hlen hc hrp hop hcarry hrd hwr hbytes hsep
  have h' := WP.mono h fun _ ⟨h1, h2, h3⟩ => And.intro (And.intro h1 h2) h3
  unfold Impl.Dsa.AArch64.Generation.seedAddCall
  split
  · rename_i hl
    refine WP.mono (wp_call (P := fun m => Spec.Rsa.bytesAt m op bs.length =
        Spec.Dsa.encodeBE bs.length (Spec.Dsa.decodeBE bs + carry) ∧
      ∀ a, (∀ i < bs.length, a ≠ off op i) → m a = s.mem a) ?_ ?_ h') fun _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
    · rcases hl with h | h <;> rw [h]
      · exact seedAdd20_inl
      · exact seedAdd32_inl
    · rcases hl with h | h <;> rw [h]
      · exact seedAdd20_ok
      · exact seedAdd32_ok
  · exact WP.mono h fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.mono (by simp)⟩

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! Prepare the wrapped seed, offset and digest-copy arguments. -/
@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.RsaOaep.AArch64 VG.Proof.RsaOaep.AArch64

theorem seedInputArgs_ok {s : State} {F S rp op : Addr} {offset j : Nat}
    (h19 : s.gpr .x19 = BitVec.ofNat 64 j) (L : Lay s F S) {V : Nat → Byte} {W : Nat → BitVec 64}
    (R : Rep s.mem F S V W) (hrp : W 1 = rp) (hop : W 3 = op)
    (hoff : W 2 = BitVec.ofNat 64 offset) :
    WP isa (.block Impl.Dsa.AArch64.Generation.seedInputArgs) s fun t =>
      t.gpr .x1 = rp ∧ t.gpr .x2 = op ∧ t.gpr .x0 = BitVec.ofNat 64 (offset + j) ∧
      t.mem = s.mem ∧ Keep [.x1, .x2, .x0] s t := by
  refine WP.mono (WP.keep [.x1, .x2, .x0] (Q := fun t =>
    t.gpr .x1 = rp ∧ t.gpr .x2 = op ∧ t.gpr .x0 = BitVec.ofNat 64 (offset + j) ∧ t.mem = s.mem)
    ?_ rfl rfl rfl) fun _ ⟨⟨a, b, c, d⟩, hk⟩ => ⟨a, b, c, d, hk⟩
  have h1 : s.mem.readW (F + BitVec.ofNat 64 8) 64 = rp := (R.fr 1 (by decide)).trans hrp
  have h3 : s.mem.readW (F + BitVec.ofNat 64 24) 64 = op := (R.fr 3 (by decide)).trans hop
  have h2 : s.mem.readW (F + BitVec.ofNat 64 16) 64 = BitVec.ofNat 64 offset :=
    (R.fr 2 (by decide)).trans hoff
  unfold Impl.Dsa.AArch64.Generation.seedInputArgs
  brun [exec_ldrSp (off := 8) (by decide), exec_ldrSp (off := 24) (by decide),
    exec_ldrSp (off := 16) (by decide), L.sp, L.ld (d := 8) (n := 8) (by decide),
    L.ld (d := 24) (n := 8) (by decide), L.ld (d := 16) (n := 8) (by decide),
    h1, h2, h3, h19, BitVec.ofNat_add]

/-- The place of the contribution `j`, as `hashCopyArgs` computes it. -/
private theorem dest_word {len : Nat} (hlen : len = 20 ∨ len = 32) : ∀ count < 12, ∀ j < 12, j ≤ count →
    (((BitVec.ofNat 16 count).setWidth 64 - BitVec.ofNat 64 j) * (BitVec.ofNat 16 len).setWidth 64 : BitVec 64) =
      BitVec.ofNat 64 ((count - j) * len) := by
  rcases hlen with rfl | rfl <;> decide

theorem hashCopyArgs_ok {s : State} {F S op : Addr} {len count j : Nat}
    (hlen : len = 20 ∨ len = 32) (hcount : count ≤ 11) (hj : j ≤ count)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 j)
    (L : Lay s F S) {V : Nat → Byte} {W : Nat → BitVec 64}
    (R : Rep s.mem F S V W) (hop : W 4 = op) :
    WP isa (.block (Impl.Dsa.AArch64.Generation.hashCopyArgs len count)) s fun t =>
      t.gpr .x12 = off S oDig ∧ t.gpr .x2 = off op ((count - j) * len) ∧
      t.gpr .x9 = BitVec.ofNat 64 len ∧ t.mem = s.mem ∧ Keep [.x12, .x2, .x9, .x10] s t := by
  have h4 : s.mem.readW (F + BitVec.ofNat 64 32) 64 = op := (R.fr 4 (by decide)).trans hop
  have hs : s.mem.readW (F + BitVec.ofNat 64 sScr) 64 = S := L.slot
  refine WP.mono (WP.keep [.x12, .x2, .x9, .x10] (Q := fun t =>
    t.gpr .x12 = off S oDig ∧ t.gpr .x2 = off op ((count - j) * len) ∧
    t.gpr .x9 = BitVec.ofNat 64 len ∧ t.mem = s.mem) ?_ rfl rfl rfl)
    fun _ ⟨⟨a, b, c, d⟩, hk⟩ => ⟨a, b, c, d, hk⟩
  unfold Impl.Dsa.AArch64.Generation.hashCopyArgs
  brun [exec_ldrSp (off := sScr) (by decide), exec_ldrSp (off := 32) (by decide),
    L.sp, L.ld (d := sScr) (n := 8) (by decide), L.ld (d := 32) (n := 8) (by decide),
    hs, h4, h19, off, dest_word hlen count (by omega_using [hcount]) j (by omega_using [hcount, hj]) hj]
  rcases hlen with rfl | rfl <;> rfl

end VG.Proof.Dsa.AArch64.Generation

end

/-! ### `Dsa.AArch64.Generation.PShapeArgs`, which the modules that import this one used -/

section

/-! Prepare the hash suffix and full-width candidate buffer. -/
@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Proof.Bignum.AArch64 VG.Proof.MlKem.AArch64
open VG.Impl.RsaOaep.AArch64 VG.Proof.RsaOaep.AArch64

theorem pShapeArgs_ok {s : State} {F S op hp : Addr} {len count plen : Nat}
    (L : Lay s F S) {V : Nat → Byte} {W : Nat → BitVec 64} (R : Rep s.mem F S V W)
    (hop : W 0 = op) (hhp : W 4 = hp) (hn : (count + 1) * len < 4096) (hl : plen ≤ 1024) :
    WP isa (.block (Impl.Dsa.AArch64.Generation.pShapeArgs len count plen)) s fun t =>
      t.gpr .x2 = op ∧ t.gpr .x12 = off hp ((count + 1) * len - plen) ∧
      t.gpr .x9 = BitVec.ofNat 64 plen ∧ t.mem = s.mem ∧ Keep [.x2, .x12, .x9] s t := by
  have h0 : s.mem.readW F 64 = op := by
    have h := (R.fr 0 (by decide)).trans hop
    change s.mem.readW (F + 0#64) 64 = op at h
    simpa only [BitVec.add_zero] using h
  have h4 : s.mem.readW (F + BitVec.ofNat 64 32) 64 = hp := (R.fr 4 (by decide)).trans hhp
  have hperm : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 0) 8 := by
    rw [L.sp]
    exact L.ld (d := 0) (n := 8) (by decide)
  have hload := exec_ldrSp (t := .x2) (off := 0) (by decide) hperm
  have hoff : (count + 1) * len - plen < 4096 := by omega_using [hn]
  refine WP.mono (WP.keep [.x2, .x12, .x9] (Q := fun t =>
    t.gpr .x2 = op ∧ t.gpr .x12 = off hp ((count + 1) * len - plen) ∧
    t.gpr .x9 = BitVec.ofNat 64 plen ∧ t.mem = s.mem) ?_ rfl rfl rfl)
    fun _ ⟨⟨a, b, c, d⟩, hk⟩ => ⟨a, b, c, d, hk⟩
  unfold Impl.Dsa.AArch64.Generation.pShapeArgs
  brun [hload, exec_ldrSp (off := 32) (by decide), L.sp,
    L.ld (d := 32) (n := 8) (by decide), h0, h4, exec_addImm_x' hoff, off]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega_using [hl] : plen < 2 ^ 16), Nat.mod_eq_of_lt (by omega_using [hl] : plen < 2 ^ 64)]

end VG.Proof.Dsa.AArch64.Generation

end

end

/-! # The stored hash suffix determines exactly the specified p candidate -/

-- Formerly `VerifiedGarbage/Proof/Dsa/AArch64/Generation/HashValue.lean`, which only this module imported.
section

/-! # Decode the stored p hashes as their radix contribution sum -/

section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.Proof.Bignum VG.Proof.Dsa.Generation

theorem hash_prefix_value {p : HashPlan} {H : Spec.Mgf1.Hash} {s : AArch64.State}
    (hs : HashState p H (p.count + 1) s) (k : Nat) (hk : k ≤ p.count + 1) :
    Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (off p.output ((p.count + 1 - k) * p.len)) (k * p.len)) =
      contributions (8 * p.len) (fun j => Spec.Dsa.decodeBE (p.digest H j)) k := by
  induction k with
  | zero => simp [Spec.Rsa.bytesAt, Spec.Dsa.decodeBE, contributions]
  | succ k ih =>
    have hkcount : k ≤ p.count := by omega
    have hoff : off (p.dest k) p.len = off p.output ((p.count + 1 - k) * p.len) := by
      rw [HashPlan.dest, off_off]
      congr 1
      rw [show p.count + 1 - k = p.count - k + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hp : 256 ^ (k * p.len) = 2 ^ (k * (8 * p.len)) := by
      rw [pow256_eq, Nat.mul_left_comm 8 k p.len]
    rw [show (p.count + 1 - (k + 1)) * p.len = (p.count - k) * p.len by congr 1; omega,
      show (k + 1) * p.len = p.len + k * p.len by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm], bytesAt_append]
    change Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem (p.dest k) p.len ++
      Spec.Rsa.bytesAt s.mem (off (p.dest k) p.len) (k * p.len)) = _
    rw [hs.hashes k (by omega), VG.Proof.Dsa.decodeBE_append, bytesAt_length, hoff, ih (by omega), hp,
      contributions_succ, Nat.add_comm]

end VG.Proof.Dsa.AArch64.Generation
end

end

@[expose] public section
namespace VG.Proof.Dsa.AArch64.Generation
open VG VG.Proof.Bignum VG.Proof.Dsa.Generation

theorem hash_complete_value {p : HashPlan} {H : Spec.Mgf1.Hash} {s : AArch64.State}
    (hs : HashState p H (p.count + 1) s) :
    Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem p.output ((p.count + 1) * p.len)) =
      contributions (8 * p.len) (fun j => Spec.Dsa.decodeBE (p.digest H j)) (p.count + 1) := by
  simpa [off] using
    hash_prefix_value hs (p.count + 1) (Nat.le_refl _)

theorem hash_shaped_candidate {p : HashPlan} {H : Spec.Mgf1.Hash} {s : AArch64.State}
    (hs : HashState p H (p.count + 1) s) {l plen : Nat}
    (hl : 2 ≤ l) (hlp : l = 8 * plen) (hroom : plen ≤ (p.count + 1) * p.len)
    (hcount : p.count = (l - 1) / (8 * p.len))
    (hhash : ∀ bs, H.hash bs = Spec.Dsa.seedHash (8 * p.len) bs)
    (hsize : ∀ bs, 8 * (Spec.Dsa.seedHash (8 * p.len) bs).length = 8 * p.len) (q : Nat) :
    let x := Spec.Ffdh.candidateOf l (Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem
      (off p.output ((p.count + 1) * p.len - plen)) plen))
    x + 1 - x % (2 * q) = Spec.Dsa.pCandidate l (8 * p.len) q p.seed p.offset := by
  have hsuf := bytesAt_suffix_value s.mem p.output ((p.count + 1) * p.len - plen) plen
  rw [Nat.sub_add_cancel hroom, hash_complete_value hs, pow256_eq, ← hlp] at hsuf
  have hdig : (fun j => Spec.Dsa.decodeBE (p.digest H j)) = pDigest (8 * p.len) p.seed p.offset := by
    funext j
    simp only [HashPlan.digest, pDigest, p.seed_len, hhash, Nat.add_assoc]
  dsimp only
  rw [← hsuf, candidateOf_mod_width (by omega_using [hl]) (Nat.le_refl _), hdig,
    pCandidate_shaped hl hsize, hcount]

end VG.Proof.Dsa.AArch64.Generation
