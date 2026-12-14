module

import VerifiedGarbage.Proof.Framework.AArch64.InterleavePairs
public import VerifiedGarbage.Proof.Sha3.Seed34
public import VerifiedGarbage.Impl.MlDsa.AArch64.Sample.RejNtt4
public import VerifiedGarbage.Proof.MlKem.AArch64.Wp
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Sha3.Spec
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.Pair
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Sha3.AArch64.Permute
public import VerifiedGarbage.Proof.MlDsa.Contract
import VerifiedGarbage.Proof.Framework.TaintSumGeneric
import VerifiedGarbage.Proof.Sha3.AArch64.Sums
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.InstancePriority
import Std.Data.DTreeMap.Internal.Operations
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.Sponge
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Call

/-! # What ML-DSA's samplers of several polynomials on AArch64 share

How they absorb their seeds, and save and restore the registers they keep. -/

@[expose] public section


namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Only wp_ldrb wp_lsl wp_add)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (seedLast)

def lastWord (m : Mem) (p : Addr) : BitVec 64 :=
  (m (p+32)).setWidth 64 + ((m (p+33)).setWidth 64 <<< 8)

/-- Read exactly the final two seed bytes into the low 16 bits of a scalar word. -/
theorem seedLast_ok {s : State} {r n : Reg} {a : Addr} (hr8 : r ≠ .x8)
    (hnr : n ≠ r) (ha : s.gpr n = a)
    (hin32 : InRegions (s.rd++s.wr) (a+32) 1)
    (hin33 : InRegions (s.rd++s.wr) (a+33) 1) :
    WP isa (.block (seedLast r n)) s fun t => Only [r,.x8] s t ∧ t.gpr r = lastWord s.mem a := by
  unfold seedLast
  refine wp_ldrb (a := a+32) (by decide) (by rw [ha]; rfl) hin32 fun s1 h1 e1 => ?_
  refine wp_ldrb (a := a+33) (by decide) (by rw [h1.get n (by simpa using hnr),ha]; rfl)
    (by rw [h1.rd,h1.wr]; exact hin33) fun s2 h2 e2 => ?_
  refine wp_lsl (by decide) fun s3 h3 e3 => wp_add fun t h4 e4 => WP.block_nil_iff.mpr ⟨?_,?_⟩
  · exact (((h1.trans h2).trans h3).trans h4).mono (by simp)
  · rw [e4,e3,h3.get r (by simpa using hr8),h2.get r (by simpa using hr8),e1,e2,h1.mem]
    rfl
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (toNat_lsl_n toNat_add_n)

def tailWord (m : Mem) (p : Addr) : BitVec 64 := lastWord m p + 0x1f0000

theorem toNat_append_add {n k : Nat} (a : BitVec n) (b : BitVec k) :
    (a++b).toNat = a.toNat * 2^k + b.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt b.isLt,Nat.shiftLeft_eq]

theorem tailWord_eq (m : Mem) (p : Addr) :
    tailWord m p = (((0#40 ++ 0x1f#8) ++ m (p+33)) ++ m (p+32)) := by
  have h0 := (m (p+32)).isLt
  have h1 := (m (p+33)).isLt
  have hs : (((m (p+33)).setWidth 64) <<< 8).toNat = (m (p+33)).toNat * 256 := by
    rw [toNat_lsl_n (by rw [BitVec.toNat_setWidth]; omega_using []),BitVec.toNat_setWidth]
    omega_using []
  apply BitVec.eq_of_toNat_eq
  unfold tailWord lastWord
  rw [toNat_add_n (by rw [BitVec.toNat_add,BitVec.toNat_setWidth,hs]; change (_ % _ + 2031616 < _); omega_using []),
    toNat_add_n (by rw [BitVec.toNat_setWidth,hs]; omega_using []),BitVec.toNat_setWidth,hs]
  simp only [toNat_append_add,BitVec.toNat_ofNat]
  rw [show (0x1f0000 : BitVec 64).toNat = 2031616 from rfl]
  simp only [Nat.reducePow,Nat.zero_mod,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd]
  omega_using []

theorem tailWord_byte (m : Mem) (p : Addr) {k : Nat} (hk : k < 8) :
    (tailWord m p).extractLsb' (8*k) 8 =
      if k = 0 then m (p+32) else if k = 1 then m (p+33) else if k = 2 then 0x1f else 0 := by
  rw [tailWord_eq]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega_using []) with h | h | h | h
  · subst k
    simp only [Nat.mul_zero,BitVec.extractLsb'_append_eq_right,ite_true]
  · subst k
    rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    simp only [Nat.reduceMul,Nat.reduceSub,BitVec.extractLsb'_append_eq_right,
      ite_eq_right (by decide : ¬ (1:Nat) = 0),ite_true]
  · subst k
    rw [BitVec.extractLsb'_append_eq_of_le (by decide),BitVec.extractLsb'_append_eq_of_le (by decide)]
    simp only [Nat.reduceMul,Nat.reduceSub,BitVec.extractLsb'_append_eq_right,
      ite_eq_right (by decide : ¬ (2:Nat) = 0),ite_eq_right (by decide : ¬ (2:Nat) = 1),ite_true]
    rfl
  · rw [BitVec.extractLsb'_append_eq_of_le (by omega_using [h]),BitVec.extractLsb'_append_eq_of_le (by omega_using [h]),
      BitVec.extractLsb'_append_eq_of_le (by omega_using [h])]
    simp only [ite_eq_right (by omega_using [h] : ¬ k = 0),ite_eq_right (by omega_using [h] : ¬ k = 1),
      ite_eq_right (by omega_using [h] : ¬ k = 2)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp

/-- The initial state obtained by absorbing a 34-byte seed and SHAKE padding. -/
def seedState (m : Mem) (p : Addr) : Spec.Sha3.State := Vector.ofFn fun i : Fin 25 =>
  if i.val < 4 then m.readW (p+BitVec.ofNat 64 (8*i.val)) 64
  else if i.val = 4 then tailWord m p
  else if i.val = 20 then 0x8000000000000000 else 0

theorem pad_byte : ∀ k < 8, (0x8000000000000000 : BitVec 64).extractLsb' (8*k) 8 =
    if k = 7 then 0x80 else 0 := by decide

theorem seedState_get (m : Mem) (p : Addr) {i : Nat} (hi : i < 25) :
    (seedState m p)[i]! = if i < 4 then m.readW (p+BitVec.ofNat 64 (8*i)) 64
      else if i = 4 then tailWord m p else if i = 20 then 0x8000000000000000 else 0 := by
  rw [Proof.Sha3.getElem!_eq _ hi]
  unfold seedState
  rw [Vector.getElem_ofFn]

theorem seedState_eq (m : Mem) (p : Addr) :
    seedState m p = Proof.Sha3.Seed34.A0 (Spec.Sha3.bytesAt m p 34) := by
  apply Proof.Sha3.ext_bytes
  intro j hj
  rw [Proof.Sha3.Seed34.byteOf_A0 (Proof.Sha3.bytesAt_length _ _ _) hj]
  unfold Proof.Sha3.byteOf
  rw [seedState_get m p (by omega_using [hj])]
  by_cases h32 : j < 32
  · rw [ite_eq_left (by omega_using [h32] : j/8 < 4),ite_eq_left (by omega_using [h32] : j < 34),
      Proof.MlKem.bytesAt_getD m p (by omega_using [h32])]
    change (m.read (p+BitVec.ofNat 64 (8*(j/8))) 8).extractLsb' (8*(j%8)) 8 = _
    rw [Mem.extractLsb'_read m _ (by omega_using []),BitVec.add_assoc,← BitVec.ofNat_add,
      show 8*(j/8)+j%8 = j by omega_using []]
  · rw [ite_eq_right (by omega_using [h32] : ¬ j/8 < 4)]
    by_cases h40 : j < 40
    · rw [ite_eq_left (by omega_using [h32, h40] : j/8 = 4),tailWord_byte m p (by omega_using [])]
      rcases (show j = 32 ∨ j = 33 ∨ j = 34 ∨ 35 ≤ j by omega_using [h32]) with h | h | h | h
      · subst j
        simp only [Nat.reduceMod,ite_true]
        rw [Proof.MlKem.bytesAt_getD m p (by decide)]
        rfl
      · subst j
        simp only [Nat.reduceMod,ite_eq_right (by decide : ¬ (1:Nat) = 0),ite_true]
        rw [Proof.MlKem.bytesAt_getD m p (by decide)]
        rfl
      · subst j
        simp
      · simp (disch := omega_arith) only [ite_eq_right]
    · rw [ite_eq_right (by omega_using [h40] : ¬ j/8 = 4)]
      by_cases h20 : j/8 = 20
      · rw [ite_eq_left h20,pad_byte (j%8) (by omega_using [])]
        by_cases he : j = 167 <;> simp (disch := omega_arith) only [ite_eq_left,ite_eq_right]
      · rw [ite_eq_right h20]
        simp (disch := omega_arith) only [ite_eq_right]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3.AArch64 (wp_ldr)
open VG.Proof.MlKem.AArch64 (wp_vop wp_strq)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (seedWord)

/-- Load one complete word from each seed and pack the independent streams. -/
theorem seedWord_ok {s : State} {p a b : Addr} {j : Nat} (hj : j < 4)
    (hp : s.gpr .x2 = p) (ha : s.gpr .x3 = a) (hb : s.gpr .x4 = b)
    (hina : InRegions (s.rd++s.wr) (a+BitVec.ofNat 64 (8*j)) 8)
    (hinb : InRegions (s.rd++s.wr) (b+BitVec.ofNat 64 (8*j)) 8)
    (hw : InRegions s.wr (wordAddr p j) 16) :
    WP isa (.block (seedWord j)) s fun t => RegKeep [.x6,.x7] s t ∧
      t.mem = s.mem.write (wordAddr p j) 16 (ofVDwords
        (s.mem.readW (a+BitVec.ofNat 64 (8*j)) 64) (s.mem.readW (b+BitVec.ofNat 64 (8*j)) 64)) := by
  unfold seedWord
  refine wp_ldr ⟨by omega_using [],by omega_using [hj]⟩ (by rw [ha]) hina fun s1 h1 => ?_
  refine wp_ldr ⟨by omega_using [],by omega_using [hj]⟩ (by rw [h1.other .x4 (by decide),hb])
    (by rw [h1.rd,h1.wr]; exact hinb) fun s2 h2 => ?_
  refine wp_vop (d := .v0) rfl fun s3 h3 => wp_vop (d := .v0) rfl fun s4 h4 => ?_
  refine wp_strq (a := wordAddr p j) (by omega_using [hj])
    (by rw [h4.gpr,h3.gpr,h2.other .x2 (by decide),h1.other .x2 (by decide),hp]; rfl)
    (by rw [h4.wr,h3.wr,h2.wr,h1.wr]; exact hw) fun t h5 => WP.block_nil_iff.mpr ⟨?_,?_⟩
  · exact ((((RegKeep.upd h1).trans (RegKeep.upd h2)).trans (RegKeep.vupd h3)).trans
      (RegKeep.vupd h4)).trans (RegKeep.vmem h5) |>.mono (by simp)
  · rw [h5.mem,h4.v,h3.v,h3.gpr,h2.gpr,h2.other .x6 (by decide),h1.gpr,
      h4.mem,h3.mem,h2.mem,h1.mem,setLane_pair_hi]
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (seedWord)

def seedR (p : Addr) : Region := ⟨p,34⟩
def seedAddr (p : Addr) (j : Nat) : Addr := p+BitVec.ofNat 64 (8*j)

def PartAt (m : Mem) (p : Addr) (src : Mem) (a b : Addr) (n : Nat) : Prop :=
  ∀ i < 25, m.read (wordAddr p i) 16 =
    if i < n then ofVDwords (src.readW (seedAddr a i) 64) (src.readW (seedAddr b i) 64) else 0

theorem seed_contains (p : Addr) {j : Nat} (hj : j < 4) :
    (seedR p).Contains (seedAddr p j) 8 := Offset.contains_base p (by omega_using [hj]) (by omega_using [hj])

/-- Absorb the first 32 bytes of both seeds into corresponding packed lanes. -/
theorem seedWords_ok {s : State} {p a b : Addr}
    (hp : s.gpr .x2 = p) (ha : s.gpr .x3 = a) (hb : s.gpr .x4 = b)
    (hina : ∀ j < 4, InRegions (s.rd++s.wr) (seedAddr a j) 8)
    (hinb : ∀ j < 4, InRegions (s.rd++s.wr) (seedAddr b j) 8)
    (hw : ∀ j < 4, InRegions s.wr (wordAddr p j) 16)
    (hda : (seedR a).Disjoint (pairR p)) (hdb : (seedR b).Disjoint (pairR p))
    (hz : ∀ i < 25, s.mem.read (wordAddr p i) 16 = 0) :
    WP isa (.block ((List.range 4).flatMap seedWord)) s fun t =>
      RegKeep [.x6,.x7] s t ∧ Frame [pairR p] s.mem t.mem ∧ PartAt t.mem p s.mem a b 4 := by
  refine wp_range_flatMap (M := isa)
    (fun k t => RegKeep [.x6,.x7] s t ∧ Frame [pairR p] s.mem t.mem ∧ PartAt t.mem p s.mem a b k)
    (fun k t hk ⟨ht,hf,hvals⟩ => ?_) 4 (Nat.le_refl _) s
    ⟨RegKeep.refl _ _,Frame.refl _ _,fun i hi => by rw [ite_eq_right (Nat.not_lt_zero _)]; exact hz i hi⟩
  refine WP.mono (seedWord_ok hk
    ((ht.gpr .x2 (by decide)).trans hp) ((ht.gpr .x3 (by decide)).trans ha)
    ((ht.gpr .x4 (by decide)).trans hb)
    (by rw [ht.rd,ht.wr]; exact hina k hk) (by rw [ht.rd,ht.wr]; exact hinb k hk)
    (by rw [ht.wr]; exact hw k hk)) fun u ⟨hu,hm⟩ => ?_
  have hra : t.mem.readW (seedAddr a k) 64 = s.mem.readW (seedAddr a k) 64 :=
    hf.readW (seed_contains a hk) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hda) (by decide)
  have hrb : t.mem.readW (seedAddr b k) 64 = s.mem.readW (seedAddr b k) 64 :=
    hf.readW (seed_contains b hk) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hdb) (by decide)
  change u.mem = t.mem.write (wordAddr p k) 16 (ofVDwords
    (t.mem.readW (seedAddr a k) 64) (t.mem.readW (seedAddr b k) 64)) at hm
  rw [hra,hrb] at hm
  refine ⟨(ht.trans hu).mono (by simp),?_,?_⟩
  · rw [hm]; exact hf.write (List.mem_singleton_self _) _ (pair_contains p (by omega_using [hk]))
  · intro i hi
    rw [hm]
    by_cases he : i = k
    · subst i
      rw [read_write16,ite_eq_left (by omega_using [])]
    · have hs : Mem.Sep (wordAddr p i) 16 (wordAddr p k) 16 :=
        Offset.sep p (d := 16*i) (e := 16*k) (n := 16) (k := 16) (by omega_using [he]) (by omega_using [hi]) (by omega_using [hk])
      rw [Mem.read_write_sep hs (by decide),hvals i hi]
      by_cases hl : i < k
      · rw [ite_eq_left hl,ite_eq_left (by omega_using [hl])]
      · rw [ite_eq_right hl,ite_eq_right (by omega_using [he, hl])]
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon

/-- Padding changes only the two padding words of each packed state. -/
theorem part_pad {m src : Mem} {p a b : Addr} (h : PartAt m p src a b 4) :
    PairAt ((m.write (wordAddr p 4) 16 (ofVDwords (tailWord src a) (tailWord src b))).write
      (wordAddr p 20) 16 (ofVDwords 0x8000000000000000 0x8000000000000000)) p
      (seedState src a) (seedState src b) := by
  intro i hi
  rw [seedState_get src a hi,seedState_get src b hi]
  by_cases h20 : i = 20
  · subst i
    rw [read_write16]
    simp (disch := omega) only [ite_true,ite_eq_right]
  · have hs20 : Mem.Sep (wordAddr p i) 16 (wordAddr p 20) 16 :=
      Offset.sep p (d := 16*i) (e := 16*20) (n := 16) (k := 16) (by omega_using [h20]) (by omega_using [hi]) (by omega_using [])
    rw [Mem.read_write_sep hs20 (by decide)]
    by_cases h4 : i = 4
    · subst i
      rw [read_write16]
      simp (disch := omega) only [ite_true,ite_eq_right]
    · have hs4 : Mem.Sep (wordAddr p i) 16 (wordAddr p 4) 16 :=
        Offset.sep p (d := 16*i) (e := 16*4) (n := 16) (k := 16) (by omega_using [h4]) (by omega_using [hi]) (by omega_using [])
      rw [Mem.read_write_sep hs4 (by decide),h i hi]
      by_cases hl : i < 4
      · simp only [ite_eq_left hl]
        rfl
      · simp only [ite_eq_right hl,ite_eq_right h4,ite_eq_right h20]
        rfl

theorem seed_byte_frame {m m' : Mem} {p a : Addr} (hf : Frame [pairR p] m m')
    (hd : (seedR a).Disjoint (pairR p)) {j : Nat} (hj : j < 34) :
    m' (a+BitVec.ofNat 64 j) = m (a+BitVec.ofNat 64 j) :=
  hf _ (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd _ (Offset.contains_base a (by omega_using [hj]) (by omega_using [hj])))

theorem tailWord_frame {m m' : Mem} {p a : Addr} (hf : Frame [pairR p] m m')
    (hd : (seedR a).Disjoint (pairR p)) : tailWord m' a = tailWord m a := by
  unfold tailWord lastWord
  rw [show a+32 = a+BitVec.ofNat 64 32 from rfl,show a+33 = a+BitVec.ofNat 64 33 from rfl,
    seed_byte_frame hf hd (by decide : 32 < 34),seed_byte_frame hf hd (by decide : 33 < 34)]
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.MlKem.AArch64 (wp_vop wp_strq only_write)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (tailStore)

theorem tailStore_ok {s : State} {p : Addr} (hp : s.gpr .x2 = p)
    (hw4 : InRegions s.wr (wordAddr p 4) 16) (hw20 : InRegions s.wr (wordAddr p 20) 16) :
    WP isa (.block tailStore) s fun t => RegKeep [.x9] s t ∧
      t.mem = (s.mem.write (wordAddr p 4) 16 (ofVDwords (s.gpr .x6) (s.gpr .x7))).write
        (wordAddr p 20) 16 (ofVDwords 0x8000000000000000 0x8000000000000000) := by
  unfold tailStore
  refine wp_vop (d := .v0) rfl fun s1 h1 => wp_vop (d := .v0) rfl fun s2 h2 => ?_
  refine wp_strq (a := wordAddr p 4) (by decide)
    (by rw [h2.gpr,h1.gpr,hp]; rfl) (by rw [h2.wr,h1.wr]; exact hw4) fun s3 h3 => ?_
  let s4 := s3.write .x .x9 (0x8000000000000000 : BitVec 64)
  refine VG.Proof.Sha3.AArch64.WP.cons (s' := s4) rfl ?_
  have h4 := only_write s3 .x .x9 (0x8000000000000000 : BitVec 64)
  refine wp_vop (d := .v0) rfl fun s5 h5 => ?_
  refine wp_strq (a := wordAddr p 20) (by decide)
    (by rw [h5.gpr,h4.get .x2,h3.gpr,h2.gpr,h1.gpr,hp]; rfl)
    (by rw [h5.wr,h4.wr,h3.wr,h2.wr,h1.wr]; exact hw20) fun t h6 => WP.block_nil_iff.mpr ⟨?_,?_⟩
  · exact (((((RegKeep.vupd h1).trans (RegKeep.vupd h2)).trans (RegKeep.vmem h3)).trans
      (RegKeep.only h4)).trans (RegKeep.vupd h5)).trans (RegKeep.vmem h6) |>.mono (by simp)
  · rw [h6.mem,h5.v,VG.AArch64.RegUpd.gpr_write_self,h5.mem,h4.mem,h3.mem,h2.v,h1.v,
      h1.gpr,h2.mem,h1.mem,setLane_pair_hi]
    rfl
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Only only_write wp_add)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (tailAdd)

theorem tailAdd_ok (s : State) :
    WP isa (.block tailAdd) s fun t => Only [.x6,.x7,.x9] s t ∧
      t.gpr .x6 = s.gpr .x6 + 0x1f0000 ∧ t.gpr .x7 = s.gpr .x7 + 0x1f0000 := by
  unfold tailAdd
  refine VG.Proof.Sha3.AArch64.WP.cons (s' := s.write .x .x9 0x1f0000) rfl ?_
  have h1 := only_write s .x .x9 0x1f0000
  refine wp_add fun s2 h2 e2 => wp_add fun s3 h3 e3 => WP.block_nil_iff.mpr ⟨?_,?_,?_⟩
  · exact ((h1.trans h2).trans h3).mono (by simp)
  · rw [h3.get .x6,e2,h1.get .x6,VG.AArch64.RegUpd.gpr_write_self]
    rfl
  · rw [e3,h2.get .x7,h1.get .x7,h2.get .x9,VG.AArch64.RegUpd.gpr_write_self]
    rfl
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (seedTail tailPack)

theorem seedTail_ok {s : State} {p a b : Addr}
    (hp : s.gpr .x2 = p) (ha : s.gpr .x3 = a) (hb : s.gpr .x4 = b)
    (ha32 : InRegions (s.rd++s.wr) (a+32) 1) (ha33 : InRegions (s.rd++s.wr) (a+33) 1)
    (hb32 : InRegions (s.rd++s.wr) (b+32) 1) (hb33 : InRegions (s.rd++s.wr) (b+33) 1)
    (hw4 : InRegions s.wr (wordAddr p 4) 16) (hw20 : InRegions s.wr (wordAddr p 20) 16) :
    WP isa (.block seedTail) s fun t => RegKeep [.x6,.x7,.x8,.x9] s t ∧
      t.mem = (s.mem.write (wordAddr p 4) 16 (ofVDwords (tailWord s.mem a) (tailWord s.mem b))).write
        (wordAddr p 20) 16 (ofVDwords 0x8000000000000000 0x8000000000000000) ∧
      Frame [pairR p] s.mem t.mem := by
  unfold seedTail
  rw [List.append_assoc,WP.block_append_iff]
  refine WP.mono (seedLast_ok (by decide) (by decide) ha ha32 ha33) fun s1 ⟨h1,e1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (seedLast_ok (by decide) (by decide) ((h1.get .x4).trans hb)
    (by rw [h1.rd,h1.wr]; exact hb32) (by rw [h1.rd,h1.wr]; exact hb33)) fun s2 ⟨h2,e2⟩ => ?_
  unfold tailPack
  rw [WP.block_append_iff]
  refine WP.mono (tailAdd_ok s2) fun s3 ⟨h3,e3,e4⟩ => ?_
  refine WP.mono (tailStore_ok ((h3.get .x2).trans ((h2.get .x2).trans ((h1.get .x2).trans hp)))
    (by rw [h3.wr,h2.wr,h1.wr]; exact hw4)
    (by rw [h3.wr,h2.wr,h1.wr]; exact hw20)) fun t ⟨h4,hm⟩ => ?_
  have e6 : s3.gpr .x6 = tailWord s.mem a := by rw [e3,h2.get .x6,e1]; rfl
  have e7 : s3.gpr .x7 = tailWord s.mem b := by rw [e4,e2,h1.mem]; rfl
  rw [e6,e7,h3.mem,h2.mem,h1.mem] at hm
  refine ⟨(((RegKeep.only h1).trans (RegKeep.only h2)).trans (RegKeep.only h3)).trans h4 |>.mono (by simp),hm,?_⟩
  rw [hm]
  exact ((Frame.refl _ _).write (List.mem_singleton_self _) _ (pair_contains p (by decide))).write
    (List.mem_singleton_self _) _ (pair_contains p (by decide))
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (absorbBody)

theorem absorbBody_ok {s : State} {p a b : Addr}
    (hp : s.gpr .x2 = p) (ha : s.gpr .x3 = a) (hb : s.gpr .x4 = b)
    (hina : ∀ j < 4, InRegions (s.rd++s.wr) (seedAddr a j) 8)
    (hinb : ∀ j < 4, InRegions (s.rd++s.wr) (seedAddr b j) 8)
    (ha32 : InRegions (s.rd++s.wr) (a+32) 1) (ha33 : InRegions (s.rd++s.wr) (a+33) 1)
    (hb32 : InRegions (s.rd++s.wr) (b+32) 1) (hb33 : InRegions (s.rd++s.wr) (b+33) 1)
    (hw : ∀ j < 25, InRegions s.wr (wordAddr p j) 16)
    (hda : (seedR a).Disjoint (pairR p)) (hdb : (seedR b).Disjoint (pairR p))
    (hz : ∀ i < 25, s.mem.read (wordAddr p i) 16 = 0) :
    WP isa (.block absorbBody) s fun t => RegKeep [.x6,.x7,.x8,.x9] s t ∧
      Frame [pairR p] s.mem t.mem ∧ PairAt t.mem p (seedState s.mem a) (seedState s.mem b) := by
  unfold absorbBody
  rw [WP.block_append_iff]
  refine WP.mono (seedWords_ok hp ha hb hina hinb (fun j hj => hw j (by omega_using [hj])) hda hdb hz)
    fun s1 ⟨h1,hf1,hpart⟩ => ?_
  refine WP.mono (seedTail_ok ((h1.gpr .x2 (by decide)).trans hp) ((h1.gpr .x3 (by decide)).trans ha)
    ((h1.gpr .x4 (by decide)).trans hb)
    (by rw [h1.rd,h1.wr]; exact ha32) (by rw [h1.rd,h1.wr]; exact ha33)
    (by rw [h1.rd,h1.wr]; exact hb32) (by rw [h1.rd,h1.wr]; exact hb33)
    (by rw [h1.wr]; exact hw 4 (by decide)) (by rw [h1.wr]; exact hw 20 (by decide)))
    fun t ⟨h2,hm,hf2⟩ => ?_
  refine ⟨(h1.trans h2).mono (by simp),hf1.trans hf2,?_⟩
  rw [hm,tailWord_frame hf1 hda,tailWord_frame hf1 hdb]
  exact part_pad hpart
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (oBuf oSave saved)
open VG.Proof.Sha3 (iterF)

def seedP (s : State) : Addr := s.gpr .x0
def aP (s : State) : Addr := s.gpr .x1
def scr (s : State) : Addr := s.gpr .x2
def at' (s : State) (o : Nat) : Addr := scr s + BitVec.ofNat 64 o

def scrR (s : State) : Region := ⟨scr s,8192⟩
def lowR (s : State) : Region := ⟨scr s,oSave⟩
def saveR (s : State) : Region := ⟨at' s oSave,144⟩

abbrev B (s : State) (k : Nat) : List Byte := Proof.MlDsa.seed4 s.mem (seedP s) k
abbrev A0 (s : State) (k : Nat) : Spec.Sha3.State := Proof.Sha3.Seed34.A0 (B s k)
def stateP (s : State) (pair : Nat) : Addr := at' s (400*pair)
def bufP (s : State) (k : Nat) : Addr := at' s (oBuf+1008*k)

theorem low_save (σ : State) : (saveR σ).Disjoint (lowR σ) :=
  Offset.disjoint_base (scr σ) (d := oSave) (n := 144) (k := oSave) (by decide) (by decide)

theorem B_length (σ : State) (k : Nat) : (B σ k).length = 34 := Proof.Sha3.bytesAt_length _ _ _
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.MlKem.AArch64 (wp_vop wp_strq VMem)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (zeroStates)

def statesR (p : Addr) : Region := ⟨p,800⟩

theorem zeros_ok {s : State} {p : Addr} (hp : s.gpr .x19 = p)
    (hw : ∀ i < 50, InRegions s.wr (wordAddr p i) 16) :
    WP isa (.block zeroStates) s fun t => RegKeep [] s t ∧
      Frame [statesR p] s.mem t.mem ∧ ∀ i < 50, t.mem.read (wordAddr p i) 16 = 0 := by
  refine Interleave.WP.of_expand (is := ([.vop (.movi0 .v0)] : List Instr) ++ Impl.Sha3.AArch64.zeroQ .v0 .x19 0 50) ?_
  rw [show (([.vop (.movi0 .v0)] : List Instr) ++ Impl.Sha3.AArch64.zeroQ .v0 .x19 0 50).flatMap Interleave.expand =
    ([.vop (.movi0 .v0)] : List Instr) ++ (List.range 50).map (fun i => .strq .v0 .x19 (16*i)) from rfl]
  rw [List.cons_append,WP.block_cons_iff]
  refine ⟨s.setV .v0 0,rfl,?_⟩
  have hz := VG.Proof.MlKem.AArch64.vupd_setV s .v0 0
  rw [List.nil_append,List.map_eq_flatMap]
  refine WP.mono (wp_range_flatMap (M := isa)
    (fun k t => RegKeep [] s t ∧ t.v .v0 = 0 ∧ Frame [statesR p] s.mem t.mem ∧
      ∀ i < k, t.mem.read (wordAddr p i) 16 = 0)
    (fun k t hk ⟨ht,hv,hf,hvals⟩ => ?_) 50 (Nat.le_refl _) (s.setV .v0 0)
    ⟨RegKeep.vupd hz,hz.v,by rw [hz.mem]; exact Frame.refl _ _,
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩)
    fun t ⟨ht,_,hf,hvals⟩ => ⟨ht,hf,hvals⟩
  refine wp_strq (a := wordAddr p k) (by omega_using [hk])
    (by rw [ht.gpr .x19 (by simp),hp]; rfl)
    (by rw [ht.wr]; exact hw k hk) fun u hu => WP.block_nil_iff.mpr ⟨?_,?_,?_,?_⟩
  · exact (ht.trans (RegKeep.vmem hu)).mono (by simp)
  · rw [hu.v]; exact hv
  · rw [hu.mem]
    exact hf.write (List.mem_singleton_self _) _ (Offset.contains_base p (by omega_using [hk]) (by omega_using [hk]))
  · intro i hi
    rw [hu.mem,hv]
    by_cases he : i = k
    · subst i; rw [read_write16]
    · have hsep : Mem.Sep (wordAddr p i) 16 (wordAddr p k) 16 :=
        Offset.sep p (d := 16*i) (e := 16*k) (n := 16) (k := 16) (by omega_using [he]) (by omega_using [hk, hi]) (by omega_using [hk])
      rw [Mem.read_write_sep hsep (by decide)]
      exact hvals i (by omega_using [hi, he])
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.MlKem.AArch64 (Only wp_addImm)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (absorbArgs)

theorem absorbArgs_ok {s : State} {p : Nat} (hp : p < 2) :
    WP isa (.block (absorbArgs p)) s fun t => Only [.x2,.x3,.x4] s t ∧
      t.gpr .x2 = s.gpr .x19+BitVec.ofNat 64 (400*p) ∧
      t.gpr .x3 = s.gpr .x20+BitVec.ofNat 64 (68*p) ∧
      t.gpr .x4 = s.gpr .x20+BitVec.ofNat 64 (68*p+34) := by
  unfold absorbArgs
  refine wp_addImm (by omega_using [hp]) fun s1 h1 e1 => wp_addImm (by omega_using [hp]) fun s2 h2 e2 =>
    wp_addImm (by decide) fun t h3 e3 => WP.block_nil_iff.mpr ⟨?_,?_,?_,?_⟩
  · exact ((h1.trans h2).trans h3).mono (by simp)
  · rw [h3.get .x2,h2.get .x2,e1]
  · rw [h3.get .x3,e2,h1.get .x20]
  · rw [e3,e2,h1.get .x20,Offset.add_add]

end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (absorbPair oSave)

theorem pair_sub {σ : State} {p : Nat} (hp : p < 2) : Region.Sub (pairR (stateP σ p)) (lowR σ) :=
  Offset.sub_base (scr σ) (by dsimp only [oSave]; omega_using [hp])

end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Only wp_mov)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (proArgs)

theorem proArgs_ok (s : State) :
    WP isa (.block proArgs) s fun t => Only [.x19,.x20,.x21] s t ∧
      t.gpr .x19 = s.gpr .x2 ∧ t.gpr .x20 = s.gpr .x0 ∧ t.gpr .x21 = s.gpr .x1 := by
  unfold proArgs
  refine wp_mov fun s1 h1 e1 => wp_mov fun s2 h2 e2 => wp_mov fun t h3 e3 => WP.block_nil_iff.mpr ⟨?_,?_,?_,?_⟩
  · exact ((h1.trans h2).trans h3).mono (by simp)
  · rw [h3.get .x19,h2.get .x19,e1]
  · rw [h3.get .x20,e2,h1.get .x0]
  · rw [e3,h2.get .x1,h1.get .x1]
end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (Only wp_ldrx)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (restoreG oSave saved)

theorem saved_inj : ∀ i < 9, ∀ j < 9, saved[i]! = saved[j]! ↔ i = j := by decide

theorem saved_ne19 : ∀ i < 8, saved[i+1]! ≠ Reg.x19 := by decide

end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3.AArch64 (wp_ldr)
open VG.Proof.MlKem.AArch64 (wp_vop)
open VG.Impl.Sha3.AArch64.Sha3.Vector (vreg)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (restoreV oSave)

theorem low_setLane (v : BitVec 128) (a : BitVec 64) : vdword (setLane v 64 0 a) 0 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vdword,setLane,BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,
    BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes]
  simp (disch := omega_arith) [hi,decide_eq_true]

theorem restoreV_step {s : State} {p : Addr} {i : Nat} (hi : i < 8) (hp : s.gpr .x19 = p)
    (hin : InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 (oSave+80+8*i)) 8) :
    WP isa (.block ([.ldr .x .x8 .x19 (oSave+80+8*i),.vop (.ins .d2 (vreg (8+i)) 0 .x8)] : List Instr)) s
      fun t => RegKeep [.x8] s t ∧ t.mem = s.mem ∧
        vdword (t.v (vreg (8+i))) 0 = s.mem.readW (p+BitVec.ofNat 64 (oSave+80+8*i)) 64 ∧
        ∀ r, r ≠ vreg (8+i) → t.v r = s.v r := by
  refine wp_ldr ⟨by dsimp only [oSave]; omega_using [],by dsimp only [oSave]; omega_using [hi]⟩
    (by rw [hp]) hin fun u h1 => ?_
  refine wp_vop (d := vreg (8+i)) rfl fun t h2 => WP.block_nil_iff.mpr ⟨?_,?_,?_,?_⟩
  · exact ((RegKeep.upd h1).trans (RegKeep.vupd h2)).mono (by simp)
  · exact h2.mem.trans h1.mem
  · rw [h2.v,low_setLane,h1.gpr]
  · intro r hr
    rw [h2.other r hr,h1.vec]

end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3.AArch64 (Upd wp_str WP.cons)
open VG.Impl.Sha3.AArch64.Sha3.Vector (vreg)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (saveV oSave)

def vSaveR (σ : State) : Region := ⟨at' σ (oSave+80),64⟩

theorem saveV_step {s : State} {p : Addr} {i : Nat} (hi : i < 8) (hp : s.gpr .x2 = p)
    (hw : InRegions s.wr (p+BitVec.ofNat 64 (oSave+80+8*i)) 8) :
    WP isa (.block ([.umov .x .x8 (vreg (8+i)) 0,.str .x .x8 .x2 (oSave+80+8*i)] : List Instr)) s
      fun t => RegKeep [.x8] s t ∧ t.v = s.v ∧
        t.mem = s.mem.writeW (p+BitVec.ofNat 64 (oSave+80+8*i)) (vdword (s.v (vreg (8+i))) 0) := by
  refine WP.cons (s' := s.write .x .x8 (vdword (s.v (vreg (8+i))) 0)) rfl ?_
  have h1 := Upd.write64 s .x8 (vdword (s.v (vreg (8+i))) 0)
  refine wp_str ⟨by dsimp only [oSave]; omega_using [],by dsimp only [oSave]; omega_using [hi]⟩
    (by rw [h1.other .x2 (by decide),hp]) (by rw [h1.wr]; exact hw)
    fun t h2 => WP.block_nil_iff.mpr ⟨?_,?_,?_⟩
  · exact (RegKeep.upd h1).trans (RegKeep.mupd h2) |>.mono (by simp)
  · exact h2.vec.trans h1.vec
  · rw [h2.mem,h1.mem,h1.gpr]

end VG.Proof.MlDsa.AArch64.Sample.Rej4

namespace VG.Proof.MlDsa.AArch64.Sample.Rej4
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon
open VG.Proof.Sha3 (iterF byteOf)
open VG.Impl.MlDsa.AArch64.Sample.Rej4 (oBuf)

def F (σ : State) (k j : Nat) : Byte := (Spec.MlDsa.G (B σ k) 1008).getD j 0

theorem F_block (σ : State) (k : Nat) {n j : Nat} (hn : n < 6) (hj : j < 168) :
    F σ k (168*n+j) = byteOf (iterF (n+1) (A0 σ k)) j := by
  unfold F
  change (Spec.MlKem.xof (B σ k) 1008).getD (168*n+j) 0 = _
  rw [Proof.MlKem.xof_getD (B σ k) (by omega_using [hn, hj]),Proof.Sha3.Seed34.xofByte_A0 (B_length σ k) hj]

end VG.Proof.MlDsa.AArch64.Sample.Rej4
