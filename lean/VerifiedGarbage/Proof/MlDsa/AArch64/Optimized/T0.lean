module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.T0
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Small
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentParse
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseHintVec
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseVec
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Butterfly
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseVec
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFinish
import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlDsa.Pack.Mem
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.MlKem.AArch64.Coeff16
import VerifiedGarbage.Proof.MlKem.AArch64.Cbd16.Lanes
import VerifiedGarbage.Proof.MlKem.AArch64.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.RelSplit
import VerifiedGarbage.Proof.MlDsa.Round.Mem
meta import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.T0
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Small
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentParse
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseHintVec
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseVec
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Butterfly
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseVec
meta import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseFinish
meta import VerifiedGarbage.Proof.MlDsa.Pack.Bits
meta import VerifiedGarbage.Proof.MlDsa.Pack.Mem
meta import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
meta import VerifiedGarbage.Proof.MlKem.AArch64.Coeff16
meta import VerifiedGarbage.Proof.MlKem.AArch64.Cbd16.Lanes
meta import VerifiedGarbage.Proof.MlKem.AArch64.Wp
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.Simd
meta import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
meta import VerifiedGarbage.Proof.Framework.AArch64.Reduce
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.RelSplit

/-!
# ML-DSA on AArch64: the hints, with `c t₀` as a sum of windows

`vg_mldsa_hint_t0`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.T0

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Optimized.T0
open VG.Impl.MlDsa.AArch64.Optimized.ResidentMask
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.AArch64.Arith (pR wp_countdown)
open VG.Proof.MlDsa.AArch64.Optimized.ResidentMask
open VG.Proof.MlDsa.AArch64.Optimized.Small (Gp Gv chgGv wp_ldpq vbyte_read vhalf_zero cases2 cases4 eval_cnt sub1_ok cnt_ok mov8_ok halves_ok contains_in)
open VG.Proof.MlKem.AArch64 (VChg VMem wp_vop wp_ldrq wp_strq WP.cons)
open VG.Proof.MlKem.AArch64.Ntt16 (vhalf_map2 vhalf_perm_h8 vhalf_vword vword_halves)
open VG.Proof.MlDsa (coeffAt sumNat halfAt)

/-! ## The fields -/

/-- The table of group `g` gathers the bytes of its fields. -/
theorem idx_byte : ∀ g < 2, ∀ i < 16, i % 4 < 3 → 13 * (4 * g + i / 4) / 8 + i % 4 < 13 →
    (vbyte (bytesValue (idx g)) i).toNat < 16 ∧ (vbyte (bytesValue (idx g)) i).toNat = 13 * (4 * g + i / 4) / 8 + i % 4 + 3 := by
  decide +kernel

theorem fac_word : ∀ g < 2, ∀ e < 4, vword (vectorValue (Unpack.fac 13 g)) e =
    BitVec.ofNat 32 (2 ^ (32 - 13 - 13 * (4 * g + e) % 8)) := by
  decide +kernel

/-- Bit `b` of field `e` of a group, in the word gathered for it. -/
theorem gather_bit {m : Mem} {A : Addr} {g e b : Nat} (hg : g < 2) (he : e < 4) (hb : b < 13) :
    (vword (gather (m.read A 16) (bytesValue (idx g))) e).getLsbD (13 * (4 * g + e) % 8 + b) =
      (m (A + BitVec.ofNat 64 ((13 * (4 * g + e) + b) / 8 + 3))).getLsbD ((13 * (4 * g + e) + b) % 8) := by
  have hp : 13 * (4 * g + e) % 8 + b < 24 := by omega_using [hb, he]
  have ho : (13 * (4 * g + e) + b) / 8 < 13 := by omega_using [hb, he, hg]
  generalize hc : 13 * (4 * g + e) = c at *
  have hi := idx_byte g hg (4 * e + (c % 8 + b) / 8) (by omega_using [he, hp])
  rw [show (4 * e + (c % 8 + b) / 8) / 4 = e by omega_using [hp], show (4 * e + (c % 8 + b) / 8) % 4 = (c % 8 + b) / 8 by omega_using [hp],
    hc, show c / 8 + (c % 8 + b) / 8 = (c + b) / 8 by omega_using []] at hi
  have hi := hi (by omega_using [hp]) ho
  simp only [vword, BitVec.getLsbD_extractLsb', gather]
  rw [decide_eq_true (by omega_using [hp]), Bool.true_and,
    show 32 * e + (c % 8 + b) = 8 * (4 * e + (c % 8 + b) / 8) + (c + b) % 8 by omega_using [],
    getLsbD_ofVBytes _ (by omega_using [he, hp]) (by omega_using []), ite_eq_left hi.1, vbyte,
    Mem.extractLsb'_read m _ hi.1, hi.2]

/-- Field `i` of the polynomial whose bytes start 3 after `a`. -/
abbrev fld (m : Mem) (a : Addr) (i : Nat) : Nat := fieldValue m (a + BitVec.ofNat 64 3) 13 i

theorem fld_lt (m : Mem) (a : Addr) (i : Nat) : fld m a i < 8192 := Nat.mod_lt _ (by decide)

/-- Halfword `j` of the table. -/
def tV (m : Mem) (a : Addr) (j : Nat) : Nat := if j / 256 = 1 then 8192 - fld m a (j % 256) else fld m a (j % 256)

theorem tV_le (m : Mem) (a : Addr) (j : Nat) : tV m a j ≤ 8192 := by
  have := fld_lt m a (j % 256)
  unfold tV
  split <;> omega_using [this]

/-- What the shift leaves of a word. -/
theorem word_fld {m : Mem} {P : Addr} {j g e : Nat} (hj : j < 32) (hg : g < 2) (he : e < 4) :
    ((vword (gather (m.read (P + BitVec.ofNat 64 (13 * j)) 16) (bytesValue (idx g))) e * vword (vectorValue (Unpack.fac 13 g)) e) >>> 19).toNat =
      fld m P (8 * j + (4 * g + e)) := by
  have hm : 13 * (4 * g + e) % 8 = 13 * (8 * j + (4 * g + e)) % 8 := by omega_using []
  rw [fac_word g hg e he, hm]
  refine field_word (.inl rfl) (by omega_using [hj, hg, he]) fun b hb => ?_
  rw [← hm, gather_bit hg he hb, Offset.add_add, Offset.add_add,
    show 3 + (13 * (8 * j + (4 * g + e)) + b) / 8 = 13 * j + ((13 * (4 * g + e) + b) / 8 + 3) by omega_using [],
    show (13 * (8 * j + (4 * g + e)) + b) % 8 = (13 * (4 * g + e) + b) % 8 by omega_using []]

/-! ## Halfwords in memory -/

theorem halfAt_toNat (m : Mem) (p : Addr) (i : Nat) :
    (halfAt m p i).toNat = (m (p + BitVec.ofNat 64 (2 * i))).toNat + 256 * (m (p + BitVec.ofNat 64 (2 * i + 1))).toNat :=
  VG.Proof.MlKem.coeffAtW16_toNat m p i

theorem byte_write (m : Mem) (p : Addr) {t j : Nat} (ht : t < 2 ^ 32) (hj : j < 2 ^ 32) (x : BitVec 128) :
    m.write (p + BitVec.ofNat 64 (2 * t)) 16 x (p + BitVec.ofNat 64 j) =
      if 2 * t ≤ j ∧ j < 2 * t + 16 then vbyte x (j - 2 * t) else m (p + BitVec.ofNat 64 j) := by
  rw [Mem.write, Offset.sub_toNat' p (by omega_using [ht]) (by omega_using [hj])]
  by_cases c : 2 * t ≤ j
  · rw [ite_eq_left c]
    by_cases c' : j - 2 * t < 16
    · rw [ite_eq_left c', ite_eq_left ⟨c, by omega_using [c']⟩]; rfl
    · rw [ite_eq_right c', ite_eq_right (by omega_using [c'])]
  · rw [ite_eq_right c, ite_eq_right (by omega_using [ht]), ite_eq_right (by omega_using [c])]

theorem halfAt_write (m : Mem) (p : Addr) {t i : Nat} (ht : t < 2 ^ 16) (hi : i < 2 ^ 16) (x : BitVec 128) :
    halfAt (m.write (p + BitVec.ofNat 64 (2 * t)) 16 x) p i = if t ≤ i ∧ i < t + 8 then vhalf x (i - t) else halfAt m p i := by
  apply BitVec.eq_of_toNat_eq
  rw [halfAt_toNat, byte_write m p (by omega_using [ht]) (by omega_using [hi]), byte_write m p (by omega_using [ht]) (by omega_using [hi])]
  by_cases c : t ≤ i ∧ i < t + 8
  · rw [ite_eq_left ⟨by omega_using [c], by omega_using [c]⟩, ite_eq_left ⟨by omega_using [c], by omega_using [c]⟩, ite_eq_left c,
      VG.Proof.MlKem.AArch64.Cbd16.half_bytes, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _),
      Nat.shiftLeft_eq, show 2 * i - 2 * t = 2 * (i - t) by omega_using [],
      show 2 * i + 1 - 2 * t = 2 * (i - t) + 1 by omega_using [c]]
    omega_using []
  · rw [ite_eq_right (by omega_using [c]), ite_eq_right (by omega_using [c]), ite_eq_right c, halfAt_toNat]

/-! ## The table -/

/-- What the table is made with. -/
structure TabC (s : State) : Prop where
  v24 : s.v .v24 = bytesValue (idx 0)
  v25 : s.v .v25 = bytesValue (idx 1)
  v26 : s.v .v26 = vectorValue (Unpack.fac 13 0)
  v27 : s.v .v27 = vectorValue (Unpack.fac 13 1)
  v28 : ∀ e < 8, (vhalf (s.v .v28) e).toNat = 8192

/-- After `j` steps from `σ`. -/
structure Tb (σ : State) (j : Nat) (s : State) : Prop where
  c : TabC s
  tab : ∀ l < 3, ∀ i < 8 * j, (halfAt s.mem (σ.gpr .x2) (256 * l + i)).toNat = tV σ.mem (σ.gpr .x0) (256 * l + i)
  x0 : s.gpr .x0 = σ.gpr .x0 + BitVec.ofNat 64 (13 * j)
  x2 : s.gpr .x2 = σ.gpr .x2 + BitVec.ofNat 64 (16 * j)
  gpr : ∀ r, r ∉ [Reg.x0, .x2, .x9, .x10] → s.gpr r = σ.gpr r
  fr : Frame [⟨σ.gpr .x2, 1536⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp

theorem tail_ok (s : State) : WP isa (.block [.addImm .x .x0 .x0 13, .addImm .x .x2 .x2 16, .subImm .x .x10 .x10 1]) s fun s' =>
    Gp [.x0, .x2, .x10] s s' ∧ s'.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 13 ∧ s'.gpr .x2 = s.gpr .x2 + BitVec.ofNat 64 16 ∧
    s'.gpr .x10 = s.gpr .x10 - BitVec.ofNat 64 1 := by
  arun
  gpd

theorem tableBody_ok {σ : State} (hr : InRegions (σ.rd ++ σ.wr) (σ.gpr .x0) 419) (hw : InRegions σ.wr (σ.gpr .x2) 1536)
    (hd : (⟨σ.gpr .x0, 419⟩ : Region).Disjoint ⟨σ.gpr .x2, 1536⟩) {j : Nat} (hj : j < 32) {s : State} (h : Tb σ j s) :
    WP isa (.block tableBody) s fun s' => Tb σ (j + 1) s' ∧ s'.gpr .x10 = s.gpr .x10 - BitVec.ofNat 64 1 := by
  have hc : (⟨σ.gpr .x0, 419⟩ : Region).Contains (σ.gpr .x0 + BitVec.ofNat 64 (13 * j)) 16 :=
    Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])
  have hrd := h.fr.read hc (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) (by decide)
  refine wp_ldrq (by decide) (a := σ.gpr .x0 + BitVec.ofNat 64 (13 * j)) (by rw [h.x0]; exact BitVec.add_zero _)
    (by rw [h.rd, h.wr]; exact CallLay.inRegions_sub hr (by omega_using [hj]) (by decide)) fun s1 h1 => ?_
  refine wp_vop (d := .v1) (x := gather (s1.v .v0) (s1.v .v24)) rfl fun s2 h2 => wp_vop (d := .v2) (x := gather (s2.v .v0) (s2.v .v25)) rfl fun s3 h3 =>
    wp_vop rfl fun s4 h4 => wp_vop rfl fun s5 h5 => wp_vop rfl fun s6 h6 => wp_vop rfl fun s7 h7 => wp_vop rfl fun s8 h8 => wp_vop rfl fun s9 h9 => ?_
  have g9 : VChg [.v0, .v1, .v2] s s9 := ((((((((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).trans h5.chg).trans h6.chg).trans h7.chg).trans h8.chg).trans h9.chg).mono
  have a1 : ∀ e < 4, vword (s7.v .v1) e = BitVec.ofNat 32 (fld σ.mem (σ.gpr .x0) (8 * j + e)) := fun e he => by
    rw [h7.get .v1, h6.v, MlKem.AArch64.vword_map2 _ _ _ he, h5.get .v1, h4.v, MlKem.AArch64.vword_map2 _ _ _ he, h3.get .v1, h2.v, h3.get .v26, h2.get .v26,
      h1.get .v26, h1.get .v24, h1.v, h.c.v24, h.c.v26, hrd]
    apply BitVec.eq_of_toNat_eq
    refine (word_fld (g := 0) hj (by decide) he).trans ?_
    rw [Nat.mul_zero, Nat.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (fld_lt ..) (by decide))]
  have a2 : ∀ e < 4, vword (s7.v .v2) e = BitVec.ofNat 32 (fld σ.mem (σ.gpr .x0) (8 * j + (4 + e))) := fun e he => by
    rw [h7.v, MlKem.AArch64.vword_map2 _ _ _ he, h6.get .v2, h5.v, MlKem.AArch64.vword_map2 _ _ _ he, h4.get .v2, h3.v, h4.get .v27, h3.get .v27, h2.get .v27,
      h1.get .v27, h2.get .v25, h1.get .v25, h2.get .v0, h1.v, h.c.v25, h.c.v27, hrd]
    apply BitVec.eq_of_toNat_eq
    refine (word_fld (g := 1) hj (by decide) he).trans ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (fld_lt ..) (by decide))]
  have b1 : ∀ e < 8, (vhalf (s9.v .v1) e).toNat = fld σ.mem (σ.gpr .x0) (8 * j + e) := fun e he => by
    have hf := fld_lt σ.mem (σ.gpr .x0) (8 * j + e)
    rw [h9.get .v1, h8.v, halves_ok (c := fun e => BitVec.ofNat 32 (fld σ.mem (σ.gpr .x0) (8 * j + e))) a1 a2 he, BitVec.extractLsb'_toNat,
      BitVec.toNat_ofNat, Nat.shiftRight_zero]
    omega_using [hf]
  have b2 : ∀ e < 8, (vhalf (s9.v .v2) e).toNat = 8192 - fld σ.mem (σ.gpr .x0) (8 * j + e) := fun e he => by
    have hf := fld_lt σ.mem (σ.gpr .x0) (8 * j + e)
    have h28 : (vhalf (s8.v .v28) e).toNat = 8192 := by
      rw [h8.get .v28, h7.get .v28, h6.get .v28, h5.get .v28, h4.get .v28, h3.get .v28, h2.get .v28, h1.get .v28]; exact h.c.v28 e he
    have h1' := b1 e he
    rw [h9.get .v1] at h1'
    rw [h9.v, vhalf_map2 _ _ _ he, BitVec.toNat_sub, h28, h1']
    omega_using [hf]
  have ad (l : Nat) : s9.gpr .x2 + BitVec.ofNat 64 (512 * l) = σ.gpr .x2 + BitVec.ofNat 64 (2 * (256 * l + 8 * j)) := by
    rw [g9.gpr, h.x2, Offset.add_add]; exact congrArg (σ.gpr .x2 + BitVec.ofNat 64 ·) (by omega_using [])
  have co {l : Nat} (hl : l < 3) : (⟨σ.gpr .x2, 1536⟩ : Region).Contains (σ.gpr .x2 + BitVec.ofNat 64 (2 * (256 * l + 8 * j))) 16 :=
    Offset.contains_base _ (by omega_using [hj, hl]) (by omega_using [hj, hl])
  have wi {l : Nat} (hl : l < 3) : InRegions σ.wr (σ.gpr .x2 + BitVec.ofNat 64 (2 * (256 * l + 8 * j))) 16 :=
    CallLay.inRegions_sub hw (by omega_using [hj, hl]) (by decide)
  have w9 : s9.wr = σ.wr := g9.wr.trans h.wr
  refine wp_strq (by decide) (a := σ.gpr .x2 + BitVec.ofNat 64 (2 * (256 * 0 + 8 * j))) (ad 0) (by rw [w9]; exact wi (by decide)) fun s10 h10 => ?_
  refine wp_strq (by decide) (a := σ.gpr .x2 + BitVec.ofNat 64 (2 * (256 * 1 + 8 * j))) (by rw [h10.gpr]; exact ad 1) (by rw [h10.wr, w9]; exact wi (by decide)) fun s11 h11 => ?_
  refine wp_strq (by decide) (a := σ.gpr .x2 + BitVec.ofNat 64 (2 * (256 * 2 + 8 * j))) (by rw [h11.gpr, h10.gpr]; exact ad 2) (by rw [h11.wr, h10.wr, w9]; exact wi (by decide)) fun s12 h12 => ?_
  refine WP.mono (tail_ok s12) fun s13 ⟨g13, r0, r2, r10⟩ => ?_
  have m12 : s13.mem = ((s.mem.write (σ.gpr .x2 + BitVec.ofNat 64 (2 * (256 * 0 + 8 * j))) 16 (s9.v .v1)).write
      (σ.gpr .x2 + BitVec.ofNat 64 (2 * (256 * 1 + 8 * j))) 16 (s9.v .v2)).write (σ.gpr .x2 + BitVec.ofNat 64 (2 * (256 * 2 + 8 * j))) 16 (s9.v .v1) := by
    rw [g13.mem, h12.mem, h11.mem, h10.mem, h11.v, h10.v, g9.mem]
  have g : ∀ r, s12.gpr r = s.gpr r := fun r => by rw [h12.gpr, h11.gpr, h10.gpr, g9.gpr]
  have v (r : VReg) (hr : r ∉ [VReg.v0, .v1, .v2]) : s13.v r = s.v r := by rw [g13.v, h12.v, h11.v, h10.v, g9.v r hr]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun l hl i hi => ?_, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [v _ (by decide)]; exact h.c.v24
  · rw [v _ (by decide)]; exact h.c.v25
  · rw [v _ (by decide)]; exact h.c.v26
  · rw [v _ (by decide)]; exact h.c.v27
  · rw [v _ (by decide)]; exact h.c.v28
  · have hi' : 256 * l + i < 2 ^ 16 := by omega_using [hl, hi, hj]
    rw [m12, halfAt_write _ _ (by omega_using [hj]) hi', halfAt_write _ _ (by omega_using [hj]) hi', halfAt_write _ _ (by omega_using [hj]) hi']
    by_cases e : i < 8 * j
    · rw [ite_eq_right (by omega_using [e, hj, hl]), ite_eq_right (by omega_using [e, hj, hl]), ite_eq_right (by omega_using [e, hj, hl])]
      exact h.tab l hl i e
    · have hq : (256 * l + i) / 256 = l ∧ (256 * l + i) % 256 = i := by omega_using [hi, hj]
      rw [tV, hq.1, hq.2]
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega_using [hl]) with rfl | rfl | rfl
      · rw [ite_eq_right (by omega_using [hi, hj]), ite_eq_right (by omega_using [hi, hj]), ite_eq_left (by omega_using [hi, e]), ite_eq_right (by decide),
          b1 _ (by omega_using [hi, e])]
        exact congrArg _ (by omega_using [e])
      · rw [ite_eq_right (by omega_using [hi, hj]), ite_eq_left (by omega_using [hi, e]), ite_eq_left rfl, b2 _ (by omega_using [hi, e])]
        exact congrArg (8192 - fld σ.mem (σ.gpr .x0) ·) (by omega_using [e])
      · rw [ite_eq_left (by omega_using [hi, e]), ite_eq_right (by decide), b1 _ (by omega_using [hi, e])]
        exact congrArg _ (by omega_using [e])
  · rw [r0, g, h.x0, Offset.add_add, Nat.mul_succ]
  · rw [r2, g, h.x2, Offset.add_add, Nat.mul_succ]
  · rw [g13.gpr r (fun k => hr ((by decide : ∀ r ∈ [Reg.x0, .x2, .x10], r ∈ [Reg.x0, .x2, .x9, .x10]) r k)), g, h.gpr r hr]
  · rw [m12]
    exact ((h.fr.write (List.mem_singleton_self _) _ (co (by decide))).write (List.mem_singleton_self _) _ (co (by decide))).write
      (List.mem_singleton_self _) _ (co (by decide))
  · rw [g13.rd, h12.rd, h11.rd, h10.rd, g9.rd, h.rd]
  · rw [g13.wr, h12.wr, h11.wr, h10.wr, w9]
  · rw [g13.sp, h12.sp, h11.sp, h10.sp, g9.sp, h.sp]
  · rw [r10, g]

theorem mv8192 (s : State) : WP isa (.block [.movz .x .x9 8192 0]) s fun s' => Gp [.x9] s s' ∧ s'.gpr .x9 = BitVec.ofNat 64 8192 := by
  arun
  gpd

theorem mv32 (s : State) : WP isa (.block [.movz .x .x10 32 0]) s fun s' => Gp [.x10] s s' ∧ s'.gpr .x10 = BitVec.ofNat 64 32 := by
  arun
  gpd

theorem tableConsts_ok (s : State) : WP isa (.block tableConsts) s fun s' => Tb s 0 s' ∧ s'.gpr .x10 = BitVec.ofNat 64 32 := by
  unfold tableConsts
  rw [WP.block_append_iff]
  refine WP.mono (byteIndices_ok _ _ _) fun s1 ⟨k1, v1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (byteIndices_ok _ _ _) fun s2 ⟨k2, v2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (vectorConst_ok _ _ _) fun s3 ⟨k3, v3⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (vectorConst_ok _ _ _) fun s4 ⟨k4, v4⟩ => ?_
  rw [show ([.movz .x .x9 8192 0, .vop (.dup .h8 .v28 .x9), .movz .x .x10 32 0] : List Instr) = [.movz .x .x9 8192 0] ++ [.vop (.dup .h8 .v28 .x9), .movz .x .x10 32 0] from rfl,
    WP.block_append_iff]
  refine WP.mono (mv8192 s4) fun s5 ⟨g5, r5⟩ => wp_vop rfl fun s6 h6 => WP.mono (mv32 s6) fun s7 ⟨g7, r7⟩ => ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun l _ i hi => absurd hi (Nat.not_lt_zero _),
    ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩, r7⟩
  · rw [g7.v, h6.get .v24, g5.v, k4.vec _ (by decide), k3.vec _ (by decide), k2.vec _ (by decide), v1]
  · rw [g7.v, h6.get .v25, g5.v, k4.vec _ (by decide), k3.vec _ (by decide), v2]
  · rw [g7.v, h6.get .v26, g5.v, k4.vec _ (by decide), v3]
  · rw [g7.v, h6.get .v27, g5.v, v4]
  · intro e he
    rw [g7.v, h6.v, VG.Proof.MlKem.AArch64.Ntt16.vhalf_ofVHalves _ he, r5]; rfl
  · rw [g7.get .x0, h6.gpr, g5.get .x0, k4.gpr _ (by decide), k3.gpr _ (by decide), k2.gpr _ (by decide), k1.gpr _ (by decide)]; exact (BitVec.add_zero _).symm
  · rw [g7.get .x2, h6.gpr, g5.get .x2, k4.gpr _ (by decide), k3.gpr _ (by decide), k2.gpr _ (by decide), k1.gpr _ (by decide)]; exact (BitVec.add_zero _).symm
  · have h9 : r ≠ .x9 := fun k => hr (by rw [k]; decide)
    have h10 : r ≠ .x10 := fun k => hr (by rw [k]; decide)
    rw [g7.gpr r (by simpa using h10), h6.gpr, g5.gpr r (by simpa using h9), k4.gpr _ h9, k3.gpr _ h9, k2.gpr _ h9, k1.gpr _ h9]
  · rw [g7.mem, h6.mem, g5.mem, k4.mem, k3.mem, k2.mem, k1.mem]; exact Frame.refl _ _
  · rw [g7.rd, h6.rd, g5.rd, k4.rd, k3.rd, k2.rd, k1.rd]
  · rw [g7.wr, h6.wr, g5.wr, k4.wr, k3.wr, k2.wr, k1.wr]
  · rw [g7.sp, h6.sp, g5.sp, k4.sp, k3.sp, k2.sp, k1.sp]

/-- The table. -/
theorem table_ok {σ : State} (hr : InRegions (σ.rd ++ σ.wr) (σ.gpr .x0) 419) (hw : InRegions σ.wr (σ.gpr .x2) 1536)
    (hd : (⟨σ.gpr .x0, 419⟩ : Region).Disjoint ⟨σ.gpr .x2, 1536⟩) : WP isa table σ (Tb σ 32) :=
  WP.seq (WP.mono (tableConsts_ok σ) fun _ ⟨h, r⟩ => wp_countdown (cnt := .x10) (by decide) (by decide) (fun j u => Tb σ j u)
    (fun _ hj _ hu _ => tableBody_ok hr hw hd hj hu) h r)

/-! ## What the code computes -/

section
variable (σ : State)
abbrev pA : Addr := σ.gpr .x0
abbrev wA : Addr := σ.gpr .x1
abbrev eA : Addr := σ.gpr .x2
abbrev lA : Addr := σ.gpr .x5
abbrev hA : Addr := σ.gpr .x6
abbrev tau : Nat := (σ.gpr .x3).toNat
abbrev gam : Nat := (σ.gpr .x4).toNat
/-- The offset of window `k`, and halfword `j` of it. -/
abbrev off (k : Nat) : Nat := (coeffAt σ.mem (wA σ) k).toNat
@[inherit_doc off] abbrev T (j k : Nat) : Nat := tV σ.mem (pA σ) (off σ k + j)
/-- The sums of the first `n` windows, and of `m` from the `n`th. -/
abbrev S (n j : Nat) : Nat := sumNat (T σ j) n
@[inherit_doc S] abbrev D (n m j : Nat) : Nat := sumNat (fun r => T σ j (n + r)) m
/-- Coefficient `j` of `c t₀`. -/
def ct (j : Nat) : Int := (S σ (tau σ) j : Int) - 4096 * tau σ
/-- Whether coefficient `j` has a hint. -/
abbrev Hp (j : Nat) : Prop := Response.hintPredicate (gam σ) ((coeffAt σ.mem (lA σ) j).toInt + ct σ j) (coeffAt σ.mem (hA σ) j).toInt
/-- Hint `j`. -/
def hN (j : Nat) : Nat := if Hp σ j then 1 else 0
/-- Whether coefficient `j` of `c t₀` is in range. -/
abbrev Ok (j : Nat) : Prop := -(gam σ : Int) < ct σ j ∧ ct σ j < gam σ
/-- What the sums are off by, as a word. -/
abbrev bW : BitVec 32 := BitVec.ofNat 32 (4096 * tau σ)

/-- What does not change after the table. -/
structure Con (s : State) : Prop where
  x3 : s.gpr .x3 = σ.gpr .x3
  x4 : s.gpr .x4 = BitVec.ofNat 64 7
  c24 : ∀ e < 4, vword (s.v .v24) e = bW σ + BitVec.ofNat 32 (gam σ)
  c26 : ∀ e < 4, vword (s.v .v26) e = bW σ - BitVec.ofNat 32 (gam σ)
  c27 : ∀ e < 4, vword (s.v .v27) e = BitVec.ofNat 32 (gam σ - 1) - bW σ
  c28 : ∀ e < 4, vword (s.v .v28) e = BitVec.ofNat 32 (2 * gam σ - 1)
  c25 : s.v .v25 = 0
  tab : ∀ i < 768, (halfAt s.mem (eA σ) i).toNat = tV σ.mem (pA σ) i
  fr : Frame [⟨eA σ, 1536⟩, ⟨lA σ, 1024⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp

/-- `n` vectors of hints made. -/
structure Dn (n : Nat) (s : State) : Prop where
  lo : ∀ j < 256, coeffAt s.mem (lA σ) j = if j < 4 * n then BitVec.ofNat 32 (hN σ j) else coeffAt σ.mem (lA σ) j
  cn : ∀ e < 4, vword (s.v .v29) e = BitVec.ofNat 32 (sumNat (fun i => hN σ (4 * i + e)) n)
  fl : ∀ e < 4, vword (s.v .v30) e = if ∀ i < n, Ok σ (4 * i + e) then 0 else -1

/-- What holds in pass `t` with `n` vectors of hints, and `v` in `x10`. -/
structure Env (t : Nat) (v : BitVec 64) (n : Nat) (s : State) : Prop where
  con : Con σ s
  dn : Dn σ n s
  x2 : s.gpr .x2 = eA σ + BitVec.ofNat 64 (64 * t)
  x5 : s.gpr .x5 = coeffAddr (lA σ) (32 * t)
  x6 : s.gpr .x6 = coeffAddr (hA σ) (32 * t)
  x10 : s.gpr .x10 = v

end

/-- The sums `G` in halfwords, in `rV k`. -/
def Vs (G : Nat → Nat) (c0 k : Nat) (s : State) : Prop := ∀ w < 8, (vhalf (s.v (rV k)) w).toNat = G (c0 + (8 * k + w))

/-- The sums `X`, in `rA k` and `rO k`. -/
def Ac (X : Nat → Nat) (c0 k : Nat) (s : State) : Prop := ∀ e < 4,
  (vword (s.v (rA k)) e).toNat = (X (c0 + (8 * k + 2 * e)) + 65536 * X (c0 + (8 * k + (2 * e + 1)))) % 2 ^ 32 ∧
  (vword (s.v (rO k)) e).toNat = X (c0 + (8 * k + (2 * e + 1)))

/-- The sums `X` in words, in `rD j`. -/
def Wd (X : Nat → Nat) (c0 j : Nat) (s : State) : Prop := ∀ e < 4, (vword (s.v (rD j)) e).toNat = X (c0 + (4 * j + e))

theorem Vs.keep {G : Nat → Nat} {c0 k : Nat} {s s' : State} (h : Vs G c0 k s) (hv : s'.v (rV k) = s.v (rV k)) : Vs G c0 k s' :=
  fun w hw => by rw [hv]; exact h w hw

theorem Ac.keep {X : Nat → Nat} {c0 k : Nat} {s s' : State} (h : Ac X c0 k s) (hv : s'.v (rA k) = s.v (rA k) ∧ s'.v (rO k) = s.v (rO k)) :
    Ac X c0 k s' := fun e he => by rw [hv.1, hv.2]; exact h e he

theorem Wd.keep {X : Nat → Nat} {c0 j : Nat} {s s' : State} (h : Wd X c0 j s) (hv : s'.v (rD j) = s.v (rD j)) : Wd X c0 j s' :=
  fun e he => by rw [hv]; exact h e he

/-- After the first `n` windows. -/
structure Gr (σ : State) (t : Nat) (v : BitVec 64) (n : Nat) (s : State) : Prop where
  env : Env σ t v (8 * t) s
  x8 : s.gpr .x8 = BitVec.ofNat 64 (tau σ - n)
  x1 : s.gpr .x1 = coeffAddr (wA σ) n
  acc : ∀ k < 4, Ac (S σ n) (32 * t) k s

/-- After `m` windows of the group of `g` from the `n`th. -/
structure Wi (σ : State) (t : Nat) (v : BitVec 64) (n g m : Nat) (s : State) : Prop where
  env : Env σ t v (8 * t) s
  x8 : s.gpr .x8 = BitVec.ofNat 64 (tau σ - (n + g))
  x1 : s.gpr .x1 = coeffAddr (wA σ) (n + m)
  acc : ∀ k < 4, Ac (S σ n) (32 * t) k s
  sums : ∀ k < 4, Vs (D σ n m) (32 * t) k s

/-- What the function needs. -/
structure Pre (σ : State) : Prop where
  rd : σ.rd = [⟨pA σ, 419⟩, ⟨wA σ, 244⟩, ⟨hA σ, 1024⟩]
  wr : σ.wr = [⟨eA σ, 1536⟩, ⟨lA σ, 1024⟩]
  pe : (⟨pA σ, 419⟩ : Region).Disjoint ⟨eA σ, 1536⟩
  we : (⟨wA σ, 244⟩ : Region).Disjoint ⟨eA σ, 1536⟩
  wl : (⟨wA σ, 244⟩ : Region).Disjoint ⟨lA σ, 1024⟩
  el : (⟨eA σ, 1536⟩ : Region).Disjoint ⟨lA σ, 1024⟩
  eh : (⟨eA σ, 1536⟩ : Region).Disjoint ⟨hA σ, 1024⟩
  lh : (⟨lA σ, 1024⟩ : Region).Disjoint ⟨hA σ, 1024⟩
  tau0 : 0 < tau σ
  tau61 : tau σ ≤ 61
  gam1 : 1 ≤ gam σ
  gam2 : gam σ ≤ 524288
  off : ∀ k < tau σ, off σ k ≤ 512
  low : ∀ j < 256, -524288 ≤ (coeffAt σ.mem (lA σ) j).toInt ∧ (coeffAt σ.mem (lA σ) j).toInt ≤ 524288

variable {σ : State}

theorem Con.gv {rs : List Reg} {vs : List VReg} {s s' : State} (g : Gv rs vs s s') (h : Con σ s) (hr : ∀ r ∈ [Reg.x3, .x4], r ∉ rs := by decide)
    (hv : ∀ r ∈ [VReg.v24, .v25, .v26, .v27, .v28], r ∉ vs := by decide) : Con σ s' :=
  ⟨by rw [g.gpr _ (hr _ (by decide)), h.x3], by rw [g.gpr _ (hr _ (by decide)), h.x4], by rw [g.v _ (hv _ (by decide))]; exact h.c24,
    by rw [g.v _ (hv _ (by decide))]; exact h.c26, by rw [g.v _ (hv _ (by decide))]; exact h.c27, by rw [g.v _ (hv _ (by decide))]; exact h.c28,
    by rw [g.v _ (hv _ (by decide))]; exact h.c25, by rw [g.mem]; exact h.tab, by rw [g.mem]; exact h.fr, g.rd.trans h.rd, g.wr.trans h.wr, g.sp.trans h.sp⟩

theorem Env.gv {t n : Nat} {v : BitVec 64} {rs : List Reg} {vs : List VReg} {s s' : State} (g : Gv rs vs s s') (h : Env σ t v n s)
    (hr : ∀ r ∈ [Reg.x2, .x3, .x4, .x5, .x6, .x10], r ∉ rs := by decide)
    (hv : ∀ r ∈ [VReg.v24, .v25, .v26, .v27, .v28, .v29, .v30], r ∉ vs := by decide) : Env σ t v n s' :=
  ⟨h.con.gv g (fun r k => hr r (by revert r; decide)) (fun r k => hv r (by revert r; decide)),
    ⟨by rw [g.mem]; exact h.dn.lo, by rw [g.v _ (hv _ (by decide))]; exact h.dn.cn, by rw [g.v _ (hv _ (by decide))]; exact h.dn.fl⟩,
    by rw [g.gpr _ (hr _ (by decide)), h.x2], by rw [g.gpr _ (hr _ (by decide)), h.x5], by rw [g.gpr _ (hr _ (by decide)), h.x6],
    by rw [g.gpr _ (hr _ (by decide)), h.x10]⟩

theorem S_add (n m j : Nat) : S σ n j + D σ n m j = S σ (n + m) j := (Proof.MlDsa.sumNat_add ..).symm

theorem D_le (n j : Nat) : ∀ m, D σ n m j ≤ m * 8192
  | 0 => Nat.zero_le _
  | m + 1 => by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (D_le n j m) (tV_le ..)

theorem S_le (n j : Nat) : S σ n j ≤ n * 8192 := by
  have := S_add (σ := σ) 0 n j
  have h0 : S σ 0 j = 0 := rfl
  have := D_le (σ := σ) 0 j n
  rw [Nat.zero_add] at *
  omega

/-! ## A window -/

section
variable (hp : Pre σ) {t : Nat} (ht : t < 8) {v : BitVec 64}
include hp

theorem off_eq {n : Nat} {s : State} (h : Env σ t v n s) {k : Nat} (hk : k < tau σ) : s.mem.readW (coeffAddr (wA σ) k) 32 = coeffAt σ.mem (wA σ) k := by
  have h61 := hp.tau61
  rw [coeffAt_eq]
  refine h.con.fr.readW (Offset.contains_base (wA σ) (d := 4 * k) (n := 4) (k := 244) (by omega_using [hk, h61]) (by omega_using [hk, h61]))
    (fun r hr => ?_) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hp.we
  · exact hp.wl

/-- The load of an offset. -/
theorem winA_ok {n k : Nat} (hk : k < tau σ) {s : State} (h : Env σ t v n s) (hs : s.gpr .x1 = coeffAddr (wA σ) k) :
    WP isa (.block winA) s fun s' =>
      s'.gpr .x9 = eA σ + BitVec.ofNat 64 (2 * (32 * t + off σ k)) ∧ s'.gpr .x1 = coeffAddr (wA σ) (k + 1) ∧ Gp [.x9, .x1] s s' := by
  have h61 := hp.tau61
  have hr : InRegions (s.rd ++ s.wr) (coeffAddr (wA σ) k) 4 := ⟨⟨wA σ, 244⟩, by rw [h.con.rd, hp.rd]; simp,
    Offset.contains_base (wA σ) (d := 4 * k) (n := 4) (k := 244) (by omega_using [hk, h61]) (by omega_using [hk, h61])⟩
  have e4 : coeffAddr (wA σ) k + BitVec.ofNat 64 4 = coeffAddr (wA σ) (k + 1) := coeffAddr_add (wA σ) k 1
  have e : BitVec.setWidth 64 (coeffAt σ.mem (wA σ) k) + BitVec.setWidth 64 (coeffAt σ.mem (wA σ) k) + (eA σ + BitVec.ofNat 64 (64 * t)) =
      eA σ + BitVec.ofNat 64 (2 * (32 * t + off σ k)) := by
    rw [BitVec.add_comm, show BitVec.setWidth 64 (coeffAt σ.mem (wA σ) k) = BitVec.ofNat 64 (off σ k) from (BitVec.ofNat_toNat ..).symm,
      ← BitVec.ofNat_add, Offset.add_add]
    exact congrArg (eA σ + BitVec.ofNat 64 ·) (by omega_using [])
  unfold winA
  arun [hs, hr]
  refine ⟨by rw [off_eq hp h hk, h.x2, e], e4, ?_⟩
  gpd

include ht in
/-- 16 bytes of a window, in memory. -/
theorem win_rd {n k l : Nat} (hk : k < tau σ) (hl : l < 4) {s : State} (h : Env σ t v n s) {a : Addr}
    (ha : a = eA σ + BitVec.ofNat 64 (2 * (32 * t + off σ k + 8 * l))) : InRegions (s.rd ++ s.wr) a 16 ∧
    ∀ e < 8, (vhalf (s.mem.read a 16) e).toNat = T σ (32 * t + (8 * l + e)) k := by
  have ho := hp.off k hk
  subst ha
  refine ⟨⟨⟨eA σ, 1536⟩, by rw [h.con.rd, h.con.wr, hp.rd, hp.wr]; simp, Offset.contains_base (eA σ) (by omega_using [ht, ho, hl]) (by omega_using [ht, ho, hl])⟩, fun e he => ?_⟩
  rw [MlKem.AArch64.vhalf_read_coeff _ _ _ he]
  refine (h.con.tab _ (by omega_using [ht, ho, hl, he])).trans ?_
  exact congrArg (tV σ.mem (pA σ)) (by omega_using [])

omit hp in
/-- Eight halfwords at a time added. -/
theorem adds_ok {X Y : Nat → Nat} {c0 : Nat} {s : State} (hb : ∀ j, X j + Y j < 65536) (hx : ∀ k < 4, Vs X c0 k s)
    (hy : ∀ k < 4, ∀ w < 8, (vhalf (s.v (rL k)) w).toNat = Y (c0 + (8 * k + w))) :
    WP isa (.block ((List.range 4).map fun k => .vop (.add .h8 (rV k) (rV k) (rL k)))) s fun s' =>
      (∀ k < 4, Vs (fun j => X j + Y j) c0 k s') ∧ VChg [.v0, .v1, .v2, .v3] s s' := by
  have key : ∀ k < 4, ∀ {s' : State}, s'.v (rV k) = VArr.h8.map2 (fun _ a b => a + b) (s.v (rV k)) (s.v (rL k)) → Vs (fun j => X j + Y j) c0 k s' :=
    fun k hk s' h w hw => by
      have := hb (c0 + (8 * k + w))
      rw [h, vhalf_map2 _ _ _ hw, BitVec.toNat_add, hx k hk w hw, hy k hk w hw]
      exact Nat.mod_eq_of_lt this
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => WP.block_nil ⟨fun k hk => key k hk ?_, ?_⟩
  · have v1 : s1.v .v0 = _ := h1.v
    have v2 : s2.v .v1 = _ := h2.v
    have v3 : s3.v .v2 = _ := h3.v
    have v4 : s4.v .v3 = _ := h4.v
    rcases cases4 hk with rfl | rfl | rfl | rfl
    · show s4.v .v0 = _
      rw [h4.get .v0, h3.get .v0, h2.get .v0, v1]
    · show s4.v .v1 = _
      rw [h4.get .v1, h3.get .v1, v2, h1.get (rV 1), h1.get (rL 1)]
    · show s4.v .v2 = _
      rw [h4.get .v2, v3, h2.get (rV 2), h2.get (rL 2), h1.get (rV 2), h1.get (rL 2)]
    · show s4.v .v3 = _
      rw [v4, h3.get (rV 3), h3.get (rL 3), h2.get (rV 3), h2.get (rL 3), h1.get (rV 3), h1.get (rL 3)]
  · exact (((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).mono

omit hp in
theorem regs_k : ∀ k < 4, (rV k ∉ [VReg.v4, .v5, .v6, .v7]) ∧ (rA k ∉ [VReg.v4, .v5, .v6, .v7, .v0, .v1, .v2, .v3]) ∧
    rO k ∉ [VReg.v4, .v5, .v6, .v7, .v0, .v1, .v2, .v3] := by decide

include ht in
/-- A window added. -/
theorem win_ok {n g m : Nat} (hm : m < g) (hn : n + g ≤ tau σ) (hg : g ≤ 7) {s : State} (h : Wi σ t v n g m s) :
    WP isa (.block win) s fun s' => Wi σ t v n g (m + 1) s' ∧ s'.gpr .x7 = s.gpr .x7 - BitVec.ofNat 64 1 := by
  have hi : n + m < tau σ := by omega_using [hm, hn]
  rw [win, WP.block_append_iff]
  refine WP.mono (winA_ok hp hi h.env h.x1) fun s1 ⟨a1, b1, g1⟩ => ?_
  have e1 := h.env.gv g1.gv
  have ad (l : Nat) : s1.gpr .x9 + BitVec.ofNat 64 (16 * l) = eA σ + BitVec.ofNat 64 (2 * (32 * t + off σ (n + m) + 8 * l)) := by
    rw [a1, Offset.add_add]; exact congrArg (eA σ + BitVec.ofNat 64 ·) (by omega_using [])
  have ad' (l : Nat) : eA σ + BitVec.ofNat 64 (2 * (32 * t + off σ (n + m) + 8 * l)) + BitVec.ofNat 64 16 =
      eA σ + BitVec.ofNat 64 (2 * (32 * t + off σ (n + m) + 8 * (l + 1))) := by
    rw [Offset.add_add]; exact congrArg (eA σ + BitVec.ofNat 64 ·) (by omega_using [])
  obtain ⟨i0, r0⟩ := win_rd hp ht hi (l := 0) (by decide) e1 rfl
  obtain ⟨i1, r1⟩ := win_rd hp ht hi (l := 1) (by decide) e1 (ad' 0)
  refine wp_ldpq (a := eA σ + BitVec.ofNat 64 (2 * (32 * t + off σ (n + m) + 8 * 0))) ⟨by decide, by decide, by decide⟩ (ad 0) i0 i1 fun s2 h2 l0 l1 => ?_
  have e2 := e1.gv (chgGv h2)
  obtain ⟨i2, r2⟩ := win_rd hp ht hi (l := 2) (by decide) e2 rfl
  obtain ⟨i3, r3⟩ := win_rd hp ht hi (l := 3) (by decide) e2 (ad' 2)
  refine wp_ldpq (a := eA σ + BitVec.ofNat 64 (2 * (32 * t + off σ (n + m) + 8 * 2))) ⟨by decide, by decide, by decide⟩ (by rw [h2.gpr]; exact ad 2) i2 i3 fun s3 h3 l2 l3 => ?_
  have g3 := (g1.gv.trans (chgGv h2)).trans (chgGv h3)
  show WP isa (.block ((List.range 4).map (fun k => .vop (.add .h8 (rV k) (rV k) (rL k))) ++ ([.subImm .x .x7 .x7 1] : List Instr))) s3 _
  rw [WP.block_append_iff]
  refine WP.mono (adds_ok (X := D σ n m) (Y := fun j => T σ j (n + m)) (c0 := 32 * t) (fun j => ?_) (fun k hk => (h.sums k hk).keep (g3.v _ (regs_k k hk).1)) (fun k hk => ?_))
    fun s4 ⟨h4, o4⟩ => ?_
  · have := D_le (σ := σ) n j (m + 1)
    have e : D σ n (m + 1) j = D σ n m j + T σ j (n + m) := rfl
    omega_using [this, e, hm, hg]
  · rcases cases4 hk with rfl | rfl | rfl | rfl
    · show ∀ w < 8, (vhalf (s3.v .v4) w).toNat = _
      rw [h3.v .v4 (by decide), l0]; exact r0
    · show ∀ w < 8, (vhalf (s3.v .v5) w).toNat = _
      rw [h3.v .v5 (by decide), l1]; exact r1
    · show ∀ w < 8, (vhalf (s3.v .v6) w).toNat = _
      rw [l2]; exact r2
    · show ∀ w < 8, (vhalf (s3.v .v7) w).toNat = _
      rw [l3]; exact r3
  · refine WP.mono (sub1_ok .x7 s4) fun s5 ⟨g5, r5⟩ => ?_
    have gg := (g3.trans (chgGv o4)).trans g5.gv
    refine ⟨⟨h.env.gv gg, (gg.get .x8).trans h.x8, ?_, fun k hk => (h.acc k hk).keep ⟨gg.v _ ?_, gg.v _ ?_⟩, fun k hk => (h4 k hk).keep (by rw [g5.v])⟩, ?_⟩
    · rw [g5.get .x1, o4.gpr, h3.gpr, h2.gpr, b1]; rfl
    · exact (by decide : ∀ k < 4, rA k ∉ _) k hk
    · exact (by decide : ∀ k < 4, rO k ∉ _) k hk
    · rw [r5, o4.gpr, h3.gpr, h2.gpr, g1.get .x7]

/-! ## A group of windows -/

omit hp in
variable (σ) in
/-- The windows of the group from the `n`th. -/
abbrev gs (n : Nat) : Nat := min 7 (tau σ - n)

omit hp in
theorem gs_ok {n : Nat} (hn : n < tau σ) : 0 < gs σ n ∧ n + gs σ n ≤ tau σ ∧ gs σ n ≤ 7 := by
  unfold gs
  omega_using [hn]

theorem count_ok {n : Nat} (hn : n < tau σ) {s : State} (h : Gr σ t v n s) :
    WP isa (.block Impl.MlDsa.AArch64.Optimized.Small.count) s fun s' => Wi σ t v n (gs σ n) 0 s' ∧ s'.gpr .x7 = BitVec.ofNat 64 (gs σ n) := by
  have h61 := hp.tau61
  have hgs := gs_ok hn
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => ?_
  have g4 : VChg [.v0, .v1, .v2, .v3] s s4 := (((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).mono
  have z : ∀ k < 4, s4.v (rV k) = 0 := fun k hk => by
    rcases cases4 hk with rfl | rfl | rfl | rfl
    · exact (h4.get .v0).trans ((h3.get .v0).trans ((h2.get .v0).trans h1.v))
    · exact (h4.get .v1).trans ((h3.get .v1).trans h2.v)
    · exact (h4.get .v2).trans h3.v
    · exact h4.v
  have e8 : (s4.gpr .x8).toNat = tau σ - n := by rw [g4.gpr, h.x8, BitVec.toNat_ofNat]; omega_using [h61]
  refine WP.mono (cnt_ok s4) fun s5 ⟨g5, r7, r8⟩ => ?_
  have r7 : s5.gpr .x7 = BitVec.ofNat 64 (gs σ n) := by rw [r7, e8, g4.gpr, h.env.con.x4]; rfl
  have g := (chgGv g4).trans g5.gv
  refine ⟨⟨h.env.gv g, ?_, (g.get .x1).trans h.x1, fun k hk => (h.acc k hk).keep ⟨g.v _ ?_, g.v _ ?_⟩, fun k hk w hw => ?_⟩, r7⟩
  · apply BitVec.eq_of_toNat_eq
    rw [r8, r7, BitVec.toNat_sub, e8, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [h61, hgs]
  · exact (by decide : ∀ k < 4, rA k ∉ _) k hk
  · exact (by decide : ∀ k < 4, rO k ∉ _) k hk
  · rw [g5.v, z k hk, vhalf_zero]; rfl

omit hp in
/-- The registers `flush k` changes. -/
abbrev flV : List VReg := [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23]

omit hp in
theorem regs_a : ∀ k < 4, rA k ∈ flV ∧ rO k ∈ flV ∧ rV k ∉ flV ∧ ∀ l < 4, rA k ≠ rO l ∧ (k ≠ l → rA k ≠ rA l ∧ rO k ≠ rO l) := by decide

omit hp in
theorem word_two (x : BitVec 128) (e : Nat) : (vword x e).toNat = (vhalf x (2 * e)).toNat + 65536 * (vhalf x (2 * e + 1)).toNat := by
  rw [vword_halves, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq]
  omega_using []

omit hp in
theorem flush_one {X G : Nat → Nat} {c0 k : Nat} (hk : k < 4) (hb : ∀ j, X j + G j < 2 ^ 20) {s : State} (hx : Ac X c0 k s) (hg : Vs G c0 k s) :
    WP isa (.block (flush k)) s fun s' => Ac (fun j => X j + G j) c0 k s' ∧ VChg [rA k, rO k] s s' := by
  obtain ⟨_, _, _, hr⟩ := regs_a k hk
  have nV : rV k ≠ rA k := (by decide : ∀ k < 4, rV k ≠ rA k) k hk
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => WP.block_nil ⟨fun e he => ?_, (h1.chg.trans h2.chg).mono (by simp)⟩
  obtain ⟨x1, x2⟩ := hx e he
  have b1 := hb (c0 + (8 * k + (2 * e + 1)))
  have w := word_two (s.v (rV k)) e
  rw [hg _ (by omega_using [he]), hg _ (by omega_using [he])] at w
  constructor
  · rw [h2.other _ (hr k hk).1, h1.v, MlKem.AArch64.vword_map2 _ _ _ he, BitVec.toNat_add, x1, w]
    dsimp only
    omega_using []
  · have g1 : ∀ x : Nat, x < 65536 → (x + 65536 * G (c0 + (8 * k + (2 * e + 1)))) / 2 ^ 16 = G (c0 + (8 * k + (2 * e + 1))) := fun x hx => by omega_using [hx]
    have gl : G (c0 + (8 * k + 2 * e)) < 65536 := by rw [← hg _ (by omega_using [he])]; exact BitVec.isLt _
    rw [h2.v, MlKem.AArch64.vword_map2 _ _ _ he]
    show (vword (s1.v (rO k)) e + vword (s1.v (rV k)) e >>> 16).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1.other _ (hr k hk).1.symm, h1.other _ nV, x2, w, g1 _ gl]
    exact Nat.mod_eq_of_lt (Nat.lt_trans b1 (by decide))

omit hp in
theorem flushes_ok {X G : Nat → Nat} {c0 : Nat} (hb : ∀ j, X j + G j < 2 ^ 20) {s : State} (hx : ∀ k < 4, Ac X c0 k s) (hg : ∀ k < 4, Vs G c0 k s) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap flush)) s fun s' =>
      (∀ k < m, Ac (fun j => X j + G j) c0 k s') ∧ (∀ k < 4, m ≤ k → Ac X c0 k s') ∧ VChg flV s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun k hk _ => hx k hk, VChg.refl _ _⟩
  | m + 1, hm => by
    have hm4 : m < 4 := hm
    obtain ⟨mA, mO, _, _⟩ := regs_a m hm4
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (flushes_ok hb hx hg m (Nat.le_of_lt hm)) fun s1 ⟨a1, b1, c1⟩ => ?_
    refine WP.mono (flush_one hm4 hb (b1 m hm4 (Nat.le_refl m)) ((hg m hm4).keep (c1.v _ (regs_a m hm4).2.2.1))) fun s2 ⟨a2, c2⟩ => ?_
    have kp {Y : Nat → Nat} {k : Nat} (hk : k < 4) (hne : k ≠ m) (h : Ac Y c0 k s1) : Ac Y c0 k s2 := by
      have hr := (regs_a k hk).2.2.2 m hm4
      have hr' := (regs_a m hm4).2.2.2 k hk
      refine h.keep ⟨c2.v _ ?_, c2.v _ ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      · exact ⟨(hr.2 hne).1, hr.1⟩
      · exact ⟨hr'.1.symm, (hr.2 hne).2⟩
    refine ⟨fun k hk => ?_, fun k hk hmk => kp hk (by omega_using [hmk]) (b1 k hk (by omega_using [hmk])), (c1.trans c2).mono fun r hr => ?_⟩
    · by_cases e : k = m
      · rw [e]; exact a2
      · exact kp (by omega_using [hk, hm]) e (a1 k (by omega_using [hk, e]))
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | rfl | rfl
      · simpa using hr
      · exact mA
      · exact mO

omit hp in
theorem SD_lt (n g : Nat) (hn : n + g ≤ 61) (j : Nat) : S σ n j + D σ n g j < 2 ^ 20 := by
  rw [S_add]
  have := S_le (σ := σ) (n + g) j
  omega_using [this, hn]

theorem flush_ok {n g : Nat} (hng : n + g ≤ tau σ) {s : State} (h : Wi σ t v n g g s) :
    WP isa (.block ((List.range 4).flatMap flush)) s (Gr σ t v (n + g)) := by
  refine WP.mono (flushes_ok (SD_lt n g (Nat.le_trans hng hp.tau61)) h.acc h.sums 4 (Nat.le_refl 4)) fun s6 ⟨a6, _, o6⟩ =>
    ⟨h.env.gv (chgGv o6), by rw [o6.gpr, h.x8], by rw [o6.gpr, h.x1], fun k hk => ?_⟩
  have := a6 k hk
  rwa [show (fun j => S σ n j + D σ n g j) = S σ (n + g) from funext (S_add n g)] at this

include ht in
/-- A group of windows added. -/
theorem group_ok {n : Nat} (hn : n < tau σ) {s : State} (h : Gr σ t v n s) : WP isa group s (Gr σ t v (n + gs σ n)) := by
  have h61 := hp.tau61
  obtain ⟨hg, hng, hgg⟩ := gs_ok hn
  exact WP.seq (WP.mono (count_ok hp hn h) fun s1 ⟨h1, r1⟩ => WP.seq (WP.mono (wp_countdown (cnt := .x7) (by omega_using [h61, hng]) hg
    (fun m s => Wi σ t v n (gs σ n) m s) (fun m hm s h _ => win_ok hp ht hm hng hgg h) h1 r1) fun s2 h2 => flush_ok hp hng h2))

include ht in
/-- All the windows added. -/
theorem groups_ok {s : State} (h : Gr σ t v 0 s) : WP isa (.loop group (.nonzero .x .x8)) s (Gr σ t v (tau σ)) := by
  have h61 := hp.tau61
  refine WP.loop (M := isa) (fun k s => ∃ n, k = tau σ - n ∧ n < tau σ ∧ Gr σ t v n s) ?_ (tau σ) s ⟨0, rfl, hp.tau0, h⟩
  rintro k s ⟨n, rfl, hn, hs⟩
  refine WP.mono (group_ok hp ht hn hs) fun s' h' => ?_
  obtain ⟨hg, hng, _⟩ := gs_ok hn
  generalize gs σ n = g at h' hg hng
  have hev := eval_cnt (show tau σ - (n + g) < 2 ^ 64 by omega_using [h61]) h'.x8
  by_cases he : n + g = tau σ
  · exact .inl ⟨by rw [hev, he, Nat.sub_self]; rfl, he ▸ h'⟩
  · exact .inr ⟨by rw [hev, decide_eq_false (by omega_using [hng, he])]; rfl, tau σ - (n + g), by omega_using [hg, hn], n + g, rfl, by omega_using [hng, he], h'⟩

omit hp in
theorem start_ok {s : State} (h : Env σ t v (8 * t) s) (hs : s.gpr .x1 = wA σ) : WP isa (.block start) s (Gr σ t v 0) := by
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 =>
    wp_vop rfl fun s5 h5 => wp_vop rfl fun s6 h6 => wp_vop rfl fun s7 h7 => wp_vop rfl fun s8 h8 => WP.mono (mov8_ok s8) fun s9 ⟨g9, r9⟩ => ?_
  have c1 : VChg flV s s8 := (((((((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).trans h5.chg).trans h6.chg).trans h7.chg).trans h8.chg).mono
  have g := (chgGv c1).trans g9.gv
  have z : ∀ k < 4, s9.v (rA k) = 0 ∧ s9.v (rO k) = 0 := fun k hk => by
    rw [g9.v]
    rcases cases4 hk with rfl | rfl | rfl | rfl
    · exact ⟨(h8.get (rA 0)).trans ((h7.get (rA 0)).trans ((h6.get (rA 0)).trans ((h5.get (rA 0)).trans ((h4.get (rA 0)).trans ((h3.get (rA 0)).trans ((h2.get (rA 0)).trans h1.v)))))),
        (h8.get (rO 0)).trans ((h7.get (rO 0)).trans ((h6.get (rO 0)).trans ((h5.get (rO 0)).trans ((h4.get (rO 0)).trans ((h3.get (rO 0)).trans h2.v)))))⟩
    · exact ⟨(h8.get (rA 1)).trans ((h7.get (rA 1)).trans ((h6.get (rA 1)).trans ((h5.get (rA 1)).trans ((h4.get (rA 1)).trans h3.v)))),
        (h8.get (rO 1)).trans ((h7.get (rO 1)).trans ((h6.get (rO 1)).trans ((h5.get (rO 1)).trans h4.v)))⟩
    · exact ⟨(h8.get (rA 2)).trans ((h7.get (rA 2)).trans ((h6.get (rA 2)).trans h5.v)), (h8.get (rO 2)).trans ((h7.get (rO 2)).trans h6.v)⟩
    · exact ⟨(h8.get (rA 3)).trans h7.v, h8.v⟩
  refine ⟨h.gv g, ?_, ?_, fun k hk e he => ?_⟩
  · rw [r9, c1.gpr, h.con.x3, Nat.sub_zero, tau, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [g.get .x1, hs]; exact (BitVec.add_zero _).symm
  · rw [(z k hk).1, (z k hk).2, show vword (0 : BitVec 128) e = 0 by simp [vword]]; exact ⟨rfl, rfl⟩

/-! ## The sums in words -/

omit hp in
theorem split_one {X : Nat → Nat} {c0 k : Nat} (hk : k < 4) (hb : ∀ j, X j < 2 ^ 20) {s : State} (hx : Ac X c0 k s) :
    WP isa (.block (split k)) s fun s' => Wd X c0 (2 * k) s' ∧ Wd X c0 (2 * k + 1) s' ∧ VChg [.v0, rA k, rO k] s s' := by
  have hr := ((regs_a k hk).2.2.2 k hk).1
  have n0 : rA k ≠ .v0 ∧ rO k ≠ .v0 := (by decide : ∀ k < 4, rA k ≠ .v0 ∧ rO k ≠ .v0) k hk
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => wp_vop rfl fun s4 h4 => WP.block_nil ?_
  have w0 : ∀ e < 4, (vword (s2.v .v0) e).toNat = X (c0 + (8 * k + 2 * e)) := fun e he => by
    obtain ⟨x1, x2⟩ := hx e he
    have b := hb (c0 + (8 * k + 2 * e))
    rw [h2.v, MlKem.AArch64.vword_map2 _ _ _ he, h1.v, MlKem.AArch64.vword_map2 _ _ _ he, h1.other _ n0.1]
    show (vword (s.v (rA k)) e - vword (s.v (rO k)) e <<< 16).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, x1, x2]
    omega_using [b]
  have wO : ∀ e < 4, (vword (s2.v (rO k)) e).toNat = X (c0 + (8 * k + (2 * e + 1))) := fun e he => by
    rw [h2.other _ n0.2, h1.other _ n0.2]; exact (hx e he).2
  have d0 : rD (2 * k) = rA k := by
    unfold rD; rw [ite_eq_left (Nat.mul_mod_right 2 k), Nat.mul_div_cancel_left k (by decide)]
  have d1 : rD (2 * k + 1) = rO k := by
    unfold rD; rw [ite_eq_right (by omega_using []), show (2 * k + 1) / 2 = k by omega_using []]
  refine ⟨fun e he => ?_, fun e he => ?_, (((h1.chg.trans h2.chg).trans h3.chg).trans h4.chg).mono (by simp)⟩
  · rw [d0, h4.other _ hr, h3.v, MlKem.AArch64.vword_zip1_s4' _ _ he]
    split
    · rw [w0 _ (by omega_using [he])]; exact congrArg (fun j => X (c0 + j)) (by omega)
    · rw [wO _ (by omega_using [he])]; exact congrArg (fun j => X (c0 + j)) (by omega)
  · rw [d1, h4.v, MlKem.AArch64.vword_zip2_s4 _ _ he, h3.other _ n0.1.symm, h3.other _ hr.symm]
    split
    · rw [w0 _ (by omega_using [he])]; exact congrArg (fun j => X (c0 + j)) (by omega)
    · rw [wO _ (by omega_using [he])]; exact congrArg (fun j => X (c0 + j)) (by omega)

omit hp in
theorem regs_d : ∀ j < 8, ∀ k < 4, j / 2 ≠ k → rD j ≠ rA k ∧ rD j ≠ rO k ∧ rD j ≠ .v0 := by decide

omit hp in
theorem splits_ok {X : Nat → Nat} {c0 : Nat} (hb : ∀ j, X j < 2 ^ 20) {s : State} (hx : ∀ k < 4, Ac X c0 k s) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap split)) s fun s' =>
      (∀ j < 2 * m, Wd X c0 j s') ∧ (∀ k < 4, m ≤ k → Ac X c0 k s') ∧ VChg (.v0 :: flV) s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun k hk _ => hx k hk, VChg.refl _ _⟩
  | m + 1, hm => by
    have hm4 : m < 4 := hm
    obtain ⟨mA, mO, _, _⟩ := regs_a m hm4
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (splits_ok hb hx m (Nat.le_of_lt hm)) fun s1 ⟨a1, b1, c1⟩ => ?_
    refine WP.mono (split_one hm4 hb (b1 m hm4 (Nat.le_refl m))) fun s2 ⟨a2, a2', c2⟩ => ⟨fun j hj => ?_, fun k hk hmk => ?_, (c1.trans c2).mono fun r hr => ?_⟩
    · by_cases e : j < 2 * m
      · obtain ⟨n1, n2, n3⟩ := regs_d j (by omega_using [e, hm4]) m hm4 (by omega_using [e])
        exact (a1 j e).keep (c2.v _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨n3, n1, n2⟩))
      · rcases (show j = 2 * m ∨ j = 2 * m + 1 by omega_using [e, hj]) with rfl | rfl
        · exact a2
        · exact a2'
    · have hne : k ≠ m := by omega_using [hmk]
      have hr := (regs_a k hk).2.2.2 m hm4
      have hr' := (regs_a m hm4).2.2.2 k hk
      have n0 : rA k ≠ .v0 ∧ rO k ≠ .v0 := (by decide : ∀ k < 4, rA k ≠ .v0 ∧ rO k ≠ .v0) k hk
      refine (b1 k hk (by omega_using [hmk])).keep ⟨c2.v _ ?_, c2.v _ ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      · exact ⟨n0.1, (hr.2 hne).1, hr.1⟩
      · exact ⟨n0.2, hr'.1.symm, (hr.2 hne).2⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | rfl | rfl | rfl
      · simpa using hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ mA
      · exact List.mem_cons_of_mem _ mO

/-! ## The hints -/

omit hp in
theorem norm_lane (d a b w : BitVec 32) : (if VCmpOp.hs.test (d + (a - b)) w then BitVec.allOnes 32 else 0) = Response.normMask (d - b) a w := by
  rw [show d + (a - b) = d - b + a by grind]
  simp only [VCmpOp.test, decide_eq_true_eq]
  rfl

omit hp in
theorem hint_lane (d l h b g : BitVec 32) :
    (((b + g - (d + l)) ||| (d + l - (b - g))).sshiftRight 31 ||| ((if d + l = b - g then BitVec.allOnes 32 else 0) &&& ~~~(if h = 0 then BitVec.allOnes 32 else 0))) >>> 31 =
      Response.hintWord g (d - b + l) h := by
  have e : (if d + l = b - g then BitVec.allOnes 32 else 0) = if d - b + l = -g then BitVec.allOnes 32 else 0 :=
    ite_congr (propext ⟨fun h => by grind, fun h => by grind⟩) (fun _ => rfl) fun _ => rfl
  rw [show b + g - (d + l) = g - (d - b + l) by grind, show d + l - (b - g) = d - b + l - -g by grind, e]
  rfl

theorem ct_word {j : Nat} {d : BitVec 32} (hd : d.toNat = S σ (tau σ) j) : (d - bW σ).toInt = ct σ j := by
  have h1 := S_le (σ := σ) (tau σ) j
  have h2 := hp.tau61
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, hd, BitVec.toNat_ofNat, ct]
  generalize S σ (tau σ) j = x at *
  generalize tau σ = y at *
  split <;> omega_arith

omit hp in
/-- The registers `check` changes. -/
abbrev ckV : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v29, .v30]

theorem ct_bound (j : Nat) : -524288 < ct σ j ∧ ct σ j < 524288 := by
  have h1 := S_le (σ := σ) (tau σ) j
  have h2 := hp.tau61
  unfold ct
  omega_using [h1, h2]

omit hp in
theorem all_succ {P : Nat → Prop} {n : Nat} : (∀ i < n + 1, P i) ↔ (∀ i < n, P i) ∧ P n :=
  ⟨fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩, fun h i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h.1 i hi
    · exact h.2⟩

omit hp in
theorem mask_or {P Q : Prop} [Decidable P] [Decidable Q] :
    (if P then (0 : BitVec 32) else -1) ||| (if Q then 0 else -1) = if P ∧ Q then 0 else -1 := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]

include ht in
/-- Four hints. -/
theorem check_ok {j : Nat} (hj : j < 8) {s : State} (h : Env σ t v (8 * t + j) s) (hs : Wd (S σ (tau σ)) (32 * t) j s) :
    WP isa (.block (check j)) s fun s' => Env σ t v (8 * t + j + 1) s' ∧ s'.gpr = s.gpr ∧ ∀ r, r ∉ ckV → s'.v r = s.v r := by
  have nD : rD j ≠ .v0 ∧ rD j ≠ .v1 ∧ rD j ≠ .v2 ∧ rD j ≠ .v3 ∧ rD j ≠ .v30 :=
    (by decide : ∀ j < 8, rD j ≠ .v0 ∧ rD j ≠ .v1 ∧ rD j ≠ .v2 ∧ rD j ≠ .v3 ∧ rD j ≠ .v30) j hj
  have hin : InRegions (σ.rd ++ σ.wr) (coeffAddr (lA σ) (32 * t + 4 * j)) 16 := ⟨⟨lA σ, 1024⟩, by rw [hp.rd, hp.wr]; simp,
    Offset.contains_base _ (by omega_using [ht, hj]) (by omega_using [ht, hj])⟩
  have hiw : InRegions σ.wr (coeffAddr (lA σ) (32 * t + 4 * j)) 16 := ⟨⟨lA σ, 1024⟩, by rw [hp.wr]; simp,
    Offset.contains_base _ (by omega_using [ht, hj]) (by omega_using [ht, hj])⟩
  have hih : InRegions (σ.rd ++ σ.wr) (coeffAddr (hA σ) (32 * t + 4 * j)) 16 := ⟨⟨hA σ, 1024⟩, by rw [hp.rd]; simp,
    Offset.contains_base _ (by omega_using [ht, hj]) (by omega_using [ht, hj])⟩
  have al : coeffAddr (lA σ) (32 * t) + BitVec.ofNat 64 (16 * j) = coeffAddr (lA σ) (32 * t + 4 * j) := by
    rw [show 16 * j = 4 * (4 * j) by omega_using [], coeffAddr_add]
  have ah : coeffAddr (hA σ) (32 * t) + BitVec.ofNat 64 (16 * j) = coeffAddr (hA σ) (32 * t + 4 * j) := by
    rw [show 16 * j = 4 * (4 * j) by omega_using [], coeffAddr_add]
  have of1 : 16 * j % 16 = 0 ∧ 16 * j < 4096 * 16 := by omega_using [hj]
  refine wp_vop rfl fun s1 h1 => wp_vop rfl fun s2 h2 => wp_vop rfl fun s3 h3 => ?_
  have c3 : VChg [.v0, .v30] s s3 := ((h1.chg.trans h2.chg).trans h3.chg).mono
  refine wp_ldrq of1 (a := coeffAddr (lA σ) (32 * t + 4 * j)) (by rw [c3.gpr, h.x5, al]) (by rw [c3.rd, c3.wr, h.con.rd, h.con.wr]; exact hin) fun s4 h4 => ?_
  refine wp_ldrq of1 (a := coeffAddr (hA σ) (32 * t + 4 * j)) (by rw [h4.gpr, c3.gpr, h.x6, ah]) (by rw [h4.rd, h4.wr, c3.rd, c3.wr, h.con.rd, h.con.wr]; exact hih) fun s5 h5 => ?_
  have c5 : VChg [.v0, .v1, .v2, .v30] s s5 := ((c3.trans h4.chg).trans h5.chg).mono
  refine wp_vop rfl fun s6 h6 => wp_vop rfl fun s7 h7 => wp_vop rfl fun s8 h8 => wp_vop rfl fun s9 h9 => wp_vop rfl fun s10 h10 =>
    wp_vop rfl fun s11 h11 => wp_vop rfl fun s12 h12 => wp_vop rfl fun s13 h13 => wp_vop rfl fun s14 h14 => wp_vop rfl fun s15 h15 => ?_
  have c15 : VChg [.v2, .v3, .v4, .v5] s5 s15 := (((((((((h6.chg.trans h7.chg).trans h8.chg).trans h9.chg).trans h10.chg).trans h11.chg).trans h12.chg).trans h13.chg).trans
    h14.chg).trans h15.chg).mono
  refine wp_strq of1 (a := coeffAddr (lA σ) (32 * t + 4 * j)) (by rw [c15.gpr, c5.gpr, h.x5, al]) (by rw [c15.wr, c5.wr, h.con.wr]; exact hiw) fun s16 h16 =>
    wp_vop rfl fun s17 h17 => WP.block_nil ?_
  have jj {e : Nat} (he : e < 4) : 4 * (8 * t + j) + e < 256 ∧ 32 * t + (4 * j + e) = 4 * (8 * t + j) + e := by omega_using [ht, hj, he]
  -- the words
  have wd : ∀ e < 4, (vword (s.v (rD j)) e).toNat = S σ (tau σ) (4 * (8 * t + j) + e) := fun e he => by rw [hs e he, (jj he).2]
  have wl : ∀ e < 4, vword (s5.v .v1) e = coeffAt σ.mem (lA σ) (4 * (8 * t + j) + e) := fun e he => by
    rw [h5.get .v1, h4.v, Arith.Neon.vword_read16 _ _ he, coeffAddr_add, ← coeffAt_eq, c3.mem, show 32 * t + 4 * j + e = 4 * (8 * t + j) + e by omega_using [],
      h.dn.lo _ (jj he).1, ite_eq_right (by omega_using [])]
  have wh : ∀ e < 4, vword (s5.v .v2) e = coeffAt σ.mem (hA σ) (4 * (8 * t + j) + e) := fun e he => by
    rw [h5.v, Arith.Neon.vword_read16 _ _ he, coeffAddr_add, ← coeffAt_eq, h4.mem, c3.mem, show 32 * t + 4 * j + e = 4 * (8 * t + j) + e by omega_using []]
    refine coeffAt_frame h.con.fr (fun r hr => ?_) (jj he).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.eh.symm
    · exact hp.lh.symm
  have n3 : ∀ e < 4, vword (s3.v .v30) e = if ∀ i < 8 * t + j + 1, Ok σ (4 * i + e) then 0 else -1 := fun e he => by
    have hb := ct_bound hp (4 * (8 * t + j) + e)
    rw [h3.v, Response.word_or, h2.get .v30, h1.get .v30, h.dn.fl e he, h2.v, MlKem.AArch64.vword_map2 _ _ _ he, h1.get .v28, h.con.c28 e he, h1.v,
      MlKem.AArch64.vword_map2 _ _ _ he, h.con.c27 e he]
    refine (congrArg _ (norm_lane ..)).trans ?_
    rw [Response.normMask_value hp.gam1 hp.gam2 (by rw [ct_word hp (wd e he)]; omega_using [hb]) (by rw [ct_word hp (wd e he)]; omega_using [hb]),
      ct_word hp (wd e he), mask_or]
    exact ite_congr (propext all_succ.symm) (fun _ => rfl) fun _ => rfl
  have w15 : ∀ e < 4, vword (s15.v .v4) e = BitVec.ofNat 32 (hN σ (4 * (8 * t + j) + e)) := fun e he => by
    have hb := ct_bound hp (4 * (8 * t + j) + e)
    have hl := hp.low _ (jj he).1
    have k6 (r : VReg) (hr : r ∉ [VReg.v0, .v1, .v2, .v30]) : s5.v r = s.v r := c5.v r hr
    have v6 : vword (s6.v .v3) e = vword (s.v (rD j)) e + coeffAt σ.mem (lA σ) (4 * (8 * t + j) + e) := by
      rw [h6.v, MlKem.AArch64.vword_map2 _ _ _ he, wl e he, k6 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨nD.1, nD.2.1, nD.2.2.1, nD.2.2.2.2⟩)]
    have hw : vword (s15.v .v4) e = Response.hintWord (BitVec.ofNat 32 (gam σ)) (vword (s.v (rD j)) e - bW σ + coeffAt σ.mem (lA σ) (4 * (8 * t + j) + e))
        (coeffAt σ.mem (hA σ) (4 * (8 * t + j) + e)) := by
      rw [← hint_lane, h15.v, MlKem.AArch64.vword_map2 _ _ _ he, h14.v, Response.word_or, h13.get .v4, h12.get .v4, h11.get .v4, h10.v, MlKem.AArch64.vword_map2 _ _ _ he,
        h9.v, Response.word_or, h8.get .v4, h7.v, MlKem.AArch64.vword_map2 _ _ _ he, h8.v, MlKem.AArch64.vword_map2 _ _ _ he, h7.get .v3, h7.get .v26,
        h6.get .v24, h6.get .v26, v6, k6 _ (by decide), k6 _ (by decide), h.con.c24 e he, h.con.c26 e he,
        h13.v, Inverse.word_and, Response.word_not _ he, h12.get .v5, h11.v, MlKem.AArch64.vword_map2 _ _ _ he, h10.get .v3, h9.get .v3, h8.get .v3, h7.get .v3, v6,
        h10.get .v26, h9.get .v26, h8.get .v26, h7.get .v26, h6.get .v26, k6 _ (by decide), h.con.c26 e he,
        h12.v, MlKem.AArch64.vword_map2 _ _ _ he, h11.get .v2, h10.get .v2, h9.get .v2, h8.get .v2, h7.get .v2, h6.get .v2, wh e he,
        h11.get .v25, h10.get .v25, h9.get .v25, h8.get .v25, h7.get .v25, h6.get .v25, k6 _ (by decide), h.con.c25, show vword (0 : BitVec 128) e = 0 by simp [vword]]
      rfl
    have hi : (vword (s.v (rD j)) e - bW σ + coeffAt σ.mem (lA σ) (4 * (8 * t + j) + e)).toInt =
        (coeffAt σ.mem (lA σ) (4 * (8 * t + j) + e)).toInt + ct σ (4 * (8 * t + j) + e) := by
      rw [addWord_int _ _ (by rw [ct_word hp (wd e he)]; omega_using [hb, hl]) (by rw [ct_word hp (wd e he)]; omega_using [hb, hl]), ct_word hp (wd e he), Int.add_comm]
    rw [hw, Response.hintWord_value hp.gam1 hp.gam2 _ _ (by rw [hi]; omega_using [hb, hl]) (by rw [hi]; omega_using [hb, hl]), hi, hN]
    split <;> rfl
  have m17 : s17.mem = s.mem.write (coeffAddr (lA σ) (32 * t + 4 * j)) 16 (s15.v .v4) := by rw [h17.mem, h16.mem, c15.mem, c5.mem]
  have k17 (r : VReg) (hr : r ∉ ckV) : s17.v r = s.v r := by
    have hr' := hr
    simp only [ckV, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h17.other r hr.2.2.2.2.2.2.1, h16.v, c15.v r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1⟩),
      c5.v r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2.2.2.2⟩)]
  have g17 : s17.gpr = s.gpr := by rw [h17.gpr, h16.gpr, c15.gpr, c5.gpr]
  have hc : (⟨lA σ, 1024⟩ : Region).Contains (coeffAddr (lA σ) (32 * t + 4 * j)) 16 :=
    Offset.contains_base _ (by omega_using [ht, hj]) (by omega_using [ht, hj])
  have f17 : Frame [⟨lA σ, 1024⟩] s.mem s17.mem := by rw [m17]; exact (Frame.refl _ _).write (List.mem_singleton_self _) _ hc
  refine ⟨⟨⟨by rw [g17, h.con.x3], by rw [g17, h.con.x4], by rw [k17 _ (by decide)]; exact h.con.c24, by rw [k17 _ (by decide)]; exact h.con.c26,
    by rw [k17 _ (by decide)]; exact h.con.c27, by rw [k17 _ (by decide)]; exact h.con.c28, by rw [k17 _ (by decide)]; exact h.con.c25, fun i hi => ?_,
    h.con.fr.trans (f17.mono (by simp)), ?_, ?_, ?_⟩, ⟨fun i hi => ?_, fun e he => ?_, fun e he => ?_⟩, by rw [g17, h.x2], by rw [g17, h.x5], by rw [g17, h.x6],
    by rw [g17, h.x10]⟩, g17, k17⟩
  · rw [← h.con.tab i hi]
    exact congrArg BitVec.toNat (f17.readW (Offset.contains_base (eA σ) (k := 1536) (by omega_using [hi]) (by omega_using [hi]))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.el) (by decide))
  · rw [h17.rd, h16.rd, c15.rd, c5.rd, h.con.rd]
  · rw [h17.wr, h16.wr, c15.wr, c5.wr, h.con.wr]
  · rw [h17.sp, h16.sp, c15.sp, c5.sp, h.con.sp]
  · rw [m17, Arith.Neon.coeffAt_write16 _ _ (by omega_using [ht, hj]) _ hi]
    by_cases e : 32 * t + 4 * j ≤ i ∧ i < 32 * t + 4 * j + 4
    · rw [ite_eq_left e, ite_eq_left (by omega_using [e]), w15 _ (by omega_using [e])]
      exact congrArg (fun i => BitVec.ofNat 32 (hN σ i)) (by omega_using [e])
    · rw [ite_eq_right e, h.dn.lo i hi]
      exact ite_congr (propext (by omega_using [e])) (fun _ => rfl) fun _ => rfl
  · rw [h17.v, MlKem.AArch64.vword_map2 _ _ _ he, h16.v, w15 e he, c15.v _ (by decide), c5.v _ (by decide), h.dn.cn e he]
    exact (BitVec.ofNat_add ..).symm
  · rw [h17.get .v30, h16.v, c15.v _ (by decide), h5.get .v30, h4.get .v30]
    exact n3 e he

omit hp in
theorem regs_ck : ∀ j < 8, rD j ∉ ckV := by decide

include ht in
/-- The hints of a pass. -/
theorem checks_ok {s : State} (h : Env σ t v (8 * t) s) (hs : ∀ j < 8, Wd (S σ (tau σ)) (32 * t) j s) : ∀ m ≤ 8,
    WP isa (.block ((List.range m).flatMap check)) s fun s' => Env σ t v (8 * t + m) s' ∧ s'.gpr = s.gpr ∧ ∀ r, r ∉ ckV → s'.v r = s.v r
  | 0, _ => WP.block_nil ⟨h, rfl, fun _ _ => rfl⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (checks_ok h hs m (Nat.le_of_lt hm)) fun s1 ⟨h1, g1, k1⟩ => ?_
    exact WP.mono (check_ok hp ht hm h1 ((hs m hm).keep (k1 _ (regs_ck m hm)))) fun s2 ⟨h2, g2, k2⟩ => ⟨h2, g2.trans g1, fun r hr => (k2 r hr).trans (k1 r hr)⟩

/-! ## A pass -/

omit hp in
theorem next_ok (s : State) : WP isa (.block next) s fun s' => Gp [.x5, .x6, .x9, .x1, .x2, .x10] s s' ∧
    s'.gpr .x5 = s.gpr .x5 + BitVec.ofNat 64 128 ∧ s'.gpr .x6 = s.gpr .x6 + BitVec.ofNat 64 128 ∧ s'.gpr .x1 = s.gpr .x1 - s.gpr .x3 <<< 2 ∧
    s'.gpr .x2 = s.gpr .x2 + BitVec.ofNat 64 64 ∧ s'.gpr .x10 = s.gpr .x10 - BitVec.ofNat 64 1 := by
  unfold next
  arun
  gpd

include ht in
theorem store_ok {s : State} (h : Gr σ t v (tau σ) s) :
    WP isa (.block ((List.range 4).flatMap split ++ ((List.range 8).flatMap check ++ next))) s fun s' =>
      Env σ (t + 1) (v - BitVec.ofNat 64 1) (8 * (t + 1)) s' ∧ s'.gpr .x1 = wA σ := by
  have h61 := hp.tau61
  rw [WP.block_append_iff]
  refine WP.mono (splits_ok (fun j => Nat.lt_of_le_of_lt (S_le ..) (by omega_using [h61])) h.acc 4 (Nat.le_refl 4)) fun s1 ⟨a1, _, c1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (checks_ok hp ht (h.env.gv (chgGv c1)) a1 8 (Nat.le_refl 8)) fun s2 ⟨e2, g2, _⟩ => ?_
  refine WP.mono (next_ok s2) fun s3 ⟨g3, r5, r6, r1, r2, r10⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact e2.con.gv g3.gv
  · exact ⟨by rw [g3.mem]; exact e2.dn.lo, by rw [g3.v]; exact e2.dn.cn, by rw [g3.v]; exact e2.dn.fl⟩
  · rw [r2, e2.x2, Offset.add_add, Nat.mul_succ]
  · rw [r5, e2.x5]; exact coeffAddr_add _ (32 * t) 32
  · rw [r6, e2.x6]; exact coeffAddr_add _ (32 * t) 32
  · rw [r10, e2.x10]
  · rw [r1, g2, c1.gpr, h.x1, h.env.con.x3, coeffAddr]
    have : σ.gpr .x3 <<< 2 = BitVec.ofNat 64 (4 * tau σ) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [this, BitVec.add_sub_cancel]

include ht in
theorem pass_ok {s : State} (h : Env σ t v (8 * t) s) (hs : s.gpr .x1 = wA σ) :
    WP isa pass s fun s' => Env σ (t + 1) (v - BitVec.ofNat 64 1) (8 * (t + 1)) s' ∧ s'.gpr .x1 = wA σ :=
  WP.seq (WP.mono (start_ok h hs) fun _ h2 => WP.seq (WP.mono (groups_ok hp ht h2) fun _ h3 => store_ok hp ht h3))

/-! ## The constants -/

omit hp in
theorem k1_ok (s : State) : WP isa (.block [.subImm .x .x2 .x2 512, .lsl .x .x9 .x3 12, .add .x .x7 .x9 .x4]) s fun s' => Gp [.x2, .x9, .x7] s s' ∧
    s'.gpr .x2 = s.gpr .x2 - BitVec.ofNat 64 512 ∧ s'.gpr .x9 = s.gpr .x3 <<< 12 ∧ s'.gpr .x7 = s.gpr .x3 <<< 12 + s.gpr .x4 := by
  arun
  gpd

omit hp in
theorem k2_ok (s : State) : WP isa (.block [.sub .x .x7 .x9 .x4]) s fun s' => Gp [.x7] s s' ∧ s'.gpr .x7 = s.gpr .x9 - s.gpr .x4 := by
  arun
  gpd

omit hp in
theorem k3_ok (s : State) : WP isa (.block [.sub .x .x7 .x4 .x9, .subImm .x .x7 .x7 1]) s fun s' => Gp [.x7] s s' ∧
    s'.gpr .x7 = s.gpr .x4 - s.gpr .x9 - BitVec.ofNat 64 1 := by
  arun
  gpd

omit hp in
theorem k4_ok (s : State) : WP isa (.block [.add .x .x7 .x4 .x4, .subImm .x .x7 .x7 1]) s fun s' => Gp [.x7] s s' ∧
    s'.gpr .x7 = s.gpr .x4 + s.gpr .x4 - BitVec.ofNat 64 1 := by
  arun
  gpd

omit hp in
theorem k5_ok (s : State) : WP isa (.block [.movz .x .x4 7 0, .movz .x .x10 8 0]) s fun s' => Gp [.x4, .x10] s s' ∧
    s'.gpr .x4 = BitVec.ofNat 64 7 ∧ s'.gpr .x10 = BitVec.ofNat 64 8 := by
  arun
  gpd

theorem const_vals : ((σ.gpr .x3 <<< 12 + σ.gpr .x4).setWidth 32 = bW σ + BitVec.ofNat 32 (gam σ)) ∧
    ((σ.gpr .x3 <<< 12 - σ.gpr .x4).setWidth 32 = bW σ - BitVec.ofNat 32 (gam σ)) ∧
    ((σ.gpr .x4 - σ.gpr .x3 <<< 12 - BitVec.ofNat 64 1).setWidth 32 = BitVec.ofNat 32 (gam σ - 1) - bW σ) ∧
    ((σ.gpr .x4 + σ.gpr .x4 - BitVec.ofNat 64 1).setWidth 32 = BitVec.ofNat 32 (2 * gam σ - 1)) := by
  have h1 := hp.gam1
  have h2 := hp.gam2
  have h3 := hp.tau61
  unfold bW
  unfold gam at h1 h2 ⊢
  unfold tau at h3 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat] <;>
    generalize (σ.gpr .x4).toNat = g at * <;> generalize (σ.gpr .x3).toNat = u at * <;> omega_arith

omit hp in
/-- Before pass `i`. -/
abbrev Ps (σ : State) (i : Nat) (s : State) : Prop := Env σ i (s.gpr .x10) (8 * i) s ∧ s.gpr .x1 = wA σ

theorem consts_ok {s : State} (h : Tb σ 32 s) : WP isa (.block consts) s fun s' => Ps σ 0 s' ∧ s'.gpr .x10 = BitVec.ofNat 64 8 := by
  obtain ⟨c1, c2, c3, c4⟩ := const_vals hp
  have x3 : s.gpr .x3 = σ.gpr .x3 := h.gpr _ (by decide)
  have x4 : s.gpr .x4 = σ.gpr .x4 := h.gpr _ (by decide)
  rw [show consts = ([.subImm .x .x2 .x2 512, .lsl .x .x9 .x3 12, .add .x .x7 .x9 .x4] : List Instr) ++ .vop (.dup .s4 .v24 .x7) :: (([.sub .x .x7 .x9 .x4] : List Instr) ++
    .vop (.dup .s4 .v26 .x7) :: (([.sub .x .x7 .x4 .x9, .subImm .x .x7 .x7 1] : List Instr) ++ .vop (.dup .s4 .v27 .x7) :: (([.add .x .x7 .x4 .x4,
    .subImm .x .x7 .x7 1] : List Instr) ++ .vop (.dup .s4 .v28 .x7) :: .vop (.movi0 .v25) :: .vop (.movi0 .v29) :: .vop (.movi0 .v30) ::
    ([.movz .x .x4 7 0, .movz .x .x10 8 0] : List Instr)))) from rfl]
  rw [WP.block_append_iff]
  refine WP.mono (k1_ok s) fun s1 ⟨g1, r2, r9, u1⟩ => wp_vop rfl fun s2 h2 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (k2_ok s2) fun s3 ⟨g3, u2⟩ => wp_vop rfl fun s4 h4 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (k3_ok s4) fun s5 ⟨g5, u3⟩ => wp_vop rfl fun s6 h6 => ?_
  rw [WP.block_append_iff]
  refine WP.mono (k4_ok s6) fun s7 ⟨g7, u4⟩ => wp_vop rfl fun s8 h8 => wp_vop rfl fun s9 h9 => wp_vop rfl fun s10 h10 => wp_vop rfl fun s11 h11 =>
    WP.mono (k5_ok s11) fun s12 ⟨g12, r4, r10⟩ => ?_
  have a5 := (((g1.gv.trans (chgGv h2.chg)).trans g3.gv).trans (chgGv h4.chg)).trans g5.gv
  have a11 := ((((((a5.trans (chgGv h6.chg)).trans g7.gv).trans (chgGv h8.chg)).trans (chgGv h9.chg)).trans (chgGv h10.chg)).trans (chgGv h11.chg)).trans g12.gv
  have y1 : s2.gpr .x9 = σ.gpr .x3 <<< 12 := by rw [h2.gpr, r9, x3]
  have y2 : s4.gpr .x9 = σ.gpr .x3 <<< 12 := by rw [h4.gpr, g3.get .x9, y1]
  have z1 : s2.gpr .x4 = σ.gpr .x4 := by rw [h2.gpr, g1.get .x4, x4]
  have z2 : s4.gpr .x4 = σ.gpr .x4 := by rw [h4.gpr, g3.get .x4, z1]
  have z3 : s6.gpr .x4 = σ.gpr .x4 := by rw [h6.gpr, g5.get .x4, z2]
  refine ⟨⟨⟨⟨?_, r4, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩,
    ⟨fun j hj => ?_, fun e he => ?_, fun e he => ?_⟩, ?_, ?_, ?_, rfl⟩, ?_⟩, r10⟩
  · rw [a11.get .x3, x3]
  · rw [g12.v, h11.get .v24, h10.get .v24, h9.get .v24, h8.get .v24, g7.v, h6.get .v24, g5.v, h4.get .v24, g3.v, h2.v, MlKem.AArch64.vword_dup_s4 _ he, u1, x3, x4, c1]
  · rw [g12.v, h11.get .v26, h10.get .v26, h9.get .v26, h8.get .v26, g7.v, h6.get .v26, g5.v, h4.v, MlKem.AArch64.vword_dup_s4 _ he, u2, y1, z1, c2]
  · rw [g12.v, h11.get .v27, h10.get .v27, h9.get .v27, h8.get .v27, g7.v, h6.v, MlKem.AArch64.vword_dup_s4 _ he, u3, y2, z2, c3]
  · rw [g12.v, h11.get .v28, h10.get .v28, h9.get .v28, h8.v, MlKem.AArch64.vword_dup_s4 _ he, u4, z3, c4]
  · rw [g12.v, h11.get .v25, h10.get .v25, h9.v]
  · have := h.tab (i / 256) (by omega_using [hi]) (i % 256) (by omega_using [])
    rw [Nat.div_add_mod] at this
    rw [a11.mem]; exact this
  · rw [a11.mem]; exact h.fr.mono (by simp)
  · exact a11.rd.trans h.rd
  · exact a11.wr.trans h.wr
  · exact a11.sp.trans h.sp
  · rw [ite_eq_right (Nat.not_lt_zero _), a11.mem]
    exact coeffAt_frame h.fr (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.el.symm) hj
  · rw [g12.v, h11.get .v29, h10.v]; simp [vword, sumNat]
  · rw [g12.v, h11.v, ite_eq_left (fun _ h => absurd h (Nat.not_lt_zero _))]; simp [vword]
  · rw [g12.get .x2, h11.gpr, h10.gpr, h9.gpr, h8.gpr, g7.get .x2, h6.gpr, g5.get .x2, h4.gpr, g3.get .x2, h2.gpr, r2, h.x2]
    exact (BitVec.add_sub_cancel _ _).trans (BitVec.add_zero _).symm
  · rw [a11.get .x5, h.gpr _ (by decide)]; exact (BitVec.add_zero _).symm
  · rw [a11.get .x6, h.gpr _ (by decide)]; exact (BitVec.add_zero _).symm
  · rw [a11.get .x1, h.gpr _ (by decide)]

/-! ## The result -/

omit hp in
theorem finish_ok (s : State) : WP isa (.block finish) s fun s' => Gp [.x0, .x9, .x10] s s' ∧ s'.gpr .x0 =
    ((vword (s.v .v30) 0 ||| vword (s.v .v30) 1 ||| vword (s.v .v30) 2 ||| vword (s.v .v30) 3) + 1).setWidth 64 <<< 32 |||
      (vword (s.v .v29) 0 + vword (s.v .v29) 1 + vword (s.v .v29) 2 + vword (s.v .v29) 3).setWidth 64 := by
  unfold finish
  arun [Response.exec_umov_word (i := 0) (hi := by decide), Response.exec_umov_word (i := 1) (hi := by decide),
    Response.exec_umov_word (i := 2) (hi := by decide), Response.exec_umov_word (i := 3) (hi := by decide)]
  refine ⟨?_, rfl⟩
  gpd

omit hp in
theorem sum_four (f : Nat → Nat) : ∀ n, sumNat f (4 * n) = sumNat (fun i => f (4 * i + 0)) n + sumNat (fun i => f (4 * i + 1)) n +
    sumNat (fun i => f (4 * i + 2)) n + sumNat (fun i => f (4 * i + 3)) n
  | 0 => rfl
  | n + 1 => by
    have : sumNat f (4 * (n + 1)) = sumNat f (4 * n) + f (4 * n + 0) + f (4 * n + 1) + f (4 * n + 2) + f (4 * n + 3) := rfl
    rw [this, sum_four f n, sumNat, sumNat, sumNat, sumNat]
    omega_using []

omit hp in
theorem sumH_le (f : Nat → Nat) : ∀ n, sumNat (fun i => hN σ (f i)) n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (sumH_le f n) (by dsimp only; unfold hN; split <;> decide)

/-- The first `n` products are below `γ₂`. -/
def OkTo (σ : State) (n : Nat) : Prop := ∀ j < n, Ok σ j

instance (σ : State) (n : Nat) : Decidable (OkTo σ n) := inferInstanceAs (Decidable (∀ j < n, Ok σ j))

/-- What the function returns. -/
abbrev res (σ : State) : BitVec 64 := BitVec.ofNat 64 (sumNat (hN σ) 256 + if OkTo σ 256 then 4294967296 else 0)

omit hp in
theorem res_ok {s : State} (h : Dn σ 64 s) :
    ((vword (s.v .v30) 0 ||| vword (s.v .v30) 1 ||| vword (s.v .v30) 2 ||| vword (s.v .v30) 3) + 1).setWidth 64 <<< 32 |||
      (vword (s.v .v29) 0 + vword (s.v .v29) 1 + vword (s.v .v29) 2 + vword (s.v .v29) 3).setWidth 64 = res σ := by
  have hf : vword (s.v .v30) 0 ||| vword (s.v .v30) 1 ||| vword (s.v .v30) 2 ||| vword (s.v .v30) 3 = if OkTo σ 256 then 0 else -1 := by
    rw [h.fl 0 (by decide), h.fl 1 (by decide), h.fl 2 (by decide), h.fl 3 (by decide), mask_or, mask_or, mask_or]
    refine ite_congr (propext ⟨fun h j hj => ?_, fun h => ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩) (fun _ => rfl) fun _ => rfl
    · have e : 4 * (j / 4) + j % 4 = j := Nat.div_add_mod j 4
      have hi : j / 4 < 64 := by omega_using [hj]
      rw [← e]
      rcases cases4 (Nat.mod_lt j (show 0 < 4 by decide)) with r | r | r | r <;> rw [r]
      · exact h.1.1.1 _ hi
      · exact h.1.1.2 _ hi
      · exact h.1.2 _ hi
      · exact h.2 _ hi
    all_goals exact fun i hi => h _ (by omega_using [hi])
  have hc : vword (s.v .v29) 0 + vword (s.v .v29) 1 + vword (s.v .v29) 2 + vword (s.v .v29) 3 = BitVec.ofNat 32 (sumNat (hN σ) 256) := by
    rw [h.cn 0 (by decide), h.cn 1 (by decide), h.cn 2 (by decide), h.cn 3 (by decide), ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg _ (sum_four (hN σ) 64).symm
  have hb : sumNat (hN σ) 256 ≤ 256 := sumH_le (fun i => i) 256
  rw [hf, hc, res]
  generalize sumNat (hN σ) 256 = x at hb
  apply BitVec.eq_of_toNat_eq
  rw [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.toNat_setWidth, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split
  · rw [show ((0 : BitVec 32) + 1).toNat = 1 by decide]; omega_using [hb]
  · rw [show ((-1 : BitVec 32) + 1).toNat = 0 by decide]; omega_using [hb]

theorem passI_ok {i : Nat} (hi : i < 8) {u : State} (hu : Ps σ i u) :
    WP isa pass u fun u' => Ps σ (i + 1) u' ∧ u'.gpr .x10 = u.gpr .x10 - BitVec.ofNat 64 1 :=
  WP.mono (pass_ok hp hi hu.1 hu.2) fun u' ⟨h', i'⟩ => ⟨⟨by rw [h'.x10]; exact h', i'⟩, h'.x10⟩

theorem tab_ok : WP isa table σ (Tb σ 32) :=
  table_ok ⟨⟨pA σ, 419⟩, by rw [hp.rd]; simp, Region.contains_self _ _⟩
    ⟨⟨eA σ, 1536⟩, by rw [hp.wr]; simp, Region.contains_self _ _⟩ hp.pe

end

/-! ## Correctness -/

/-- Coefficient `j` of `c t₀`, from the packed `t₀` that 3 bytes at `p` precede, and the `τ` offsets at `w`. -/
def prodAt (m : Mem) (p w : Addr) (τ j : Nat) : Int :=
  (sumNat (fun k => tV m p ((coeffAt m w k).toNat + j)) τ : Int) - 4096 * τ

/-- Hint `j`. -/
def hintAt (m : Mem) (p w l h : Addr) (τ γ j : Nat) : Nat :=
  if Response.hintPredicate γ ((coeffAt m l j).toInt + prodAt m p w τ j) (coeffAt m h j).toInt then 1 else 0

/-- The products at the first `n` coefficients are in `(-γ, γ)`. -/
def prodsOk (m : Mem) (p w : Addr) (τ γ n : Nat) : Prop := ∀ j < n, -(γ : Int) < prodAt m p w τ j ∧ prodAt m p w τ j < γ

instance (m : Mem) (p w : Addr) (τ γ n : Nat) : Decidable (prodsOk m p w τ γ n) :=
  inferInstanceAs (Decidable (∀ j < n, -(γ : Int) < prodAt m p w τ j ∧ prodAt m p w τ j < γ))

/-- What the values must be. -/
structure HintPre (m : Mem) (w l : Addr) (τ γ : Nat) : Prop where
  tau0 : 0 < τ
  tau61 : τ ≤ 61
  gam1 : 1 ≤ γ
  gam2 : γ ≤ 524288
  off : ∀ k < τ, (coeffAt m w k).toNat ≤ 512
  low : ∀ j < 256, -524288 ≤ (coeffAt m l j).toInt ∧ (coeffAt m l j).toInt ≤ 524288

/-- `vg_mldsa_hint_t0(p = x0, w = x1, e = x2, tau = x3, gamma = x4, low = x5, high = x6)`. -/
def hintK : Contract isa where
  pre s := s.rd = [⟨s.gpr .x0, 419⟩, ⟨s.gpr .x1, 244⟩, ⟨s.gpr .x6, 1024⟩] ∧ s.wr = [⟨s.gpr .x2, 1536⟩, ⟨s.gpr .x5, 1024⟩] ∧
    (⟨s.gpr .x2, 1536⟩ : Region).Disjoint ⟨s.gpr .x5, 1024⟩ ∧
    (⟨s.gpr .x2, 1536⟩ : Region).Disjoint ⟨s.gpr .x0, 419⟩ ∧ (⟨s.gpr .x5, 1024⟩ : Region).Disjoint ⟨s.gpr .x0, 419⟩ ∧
    (⟨s.gpr .x2, 1536⟩ : Region).Disjoint ⟨s.gpr .x1, 244⟩ ∧ (⟨s.gpr .x5, 1024⟩ : Region).Disjoint ⟨s.gpr .x1, 244⟩ ∧
    (⟨s.gpr .x2, 1536⟩ : Region).Disjoint ⟨s.gpr .x6, 1024⟩ ∧ (⟨s.gpr .x5, 1024⟩ : Region).Disjoint ⟨s.gpr .x6, 1024⟩ ∧
    HintPre s.mem (s.gpr .x1) (s.gpr .x5) (s.gpr .x3).toNat (s.gpr .x4).toNat
  post s s' :=
    (∀ j < 256, coeffAt s'.mem (s.gpr .x5) j =
      BitVec.ofNat 32 (hintAt s.mem (s.gpr .x0) (s.gpr .x1) (s.gpr .x5) (s.gpr .x6) (s.gpr .x3).toNat (s.gpr .x4).toNat j)) ∧
    s'.gpr .x0 = BitVec.ofNat 64 (sumNat (hintAt s.mem (s.gpr .x0) (s.gpr .x1) (s.gpr .x5) (s.gpr .x6) (s.gpr .x3).toNat (s.gpr .x4).toNat) 256 +
      if prodsOk s.mem (s.gpr .x0) (s.gpr .x1) (s.gpr .x3).toNat (s.gpr .x4).toNat 256 then 4294967296 else 0)
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧
    s₁.gpr .x4 = s₂.gpr .x4 ∧ s₁.gpr .x5 = s₂.gpr .x5 ∧ s₁.gpr .x6 = s₂.gpr .x6 ∧ s₁.sp = s₂.sp ∧
    Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₁.mem (s₁.gpr .x1) (4 * (s₁.gpr .x3).toNat)) =
      Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt s₂.mem (s₂.gpr .x1) (4 * (s₂.gpr .x3).toNat))

theorem hintK_pre {s : State} (h : hintK.pre s) : Pre s := by
  obtain ⟨rd, wr, el, pe, _, we, wl, eh, lh, v⟩ := h
  exact ⟨rd, wr, pe.symm, we.symm, wl.symm, el, eh, lh, v.tau0, v.tau61, v.gam1, v.gam2, v.off, v.low⟩

theorem correct (s : State) (hs : hintK.pre s) : ∃ t s', Exec isa hintT0 s t s' ∧ abiPreserved s s' ∧ hintK.post s s' := by
  have hp := hintK_pre hs
  have hW : WP isa hintT0 s fun s' => hintK.post s s' := WP.seq (WP.mono (tab_ok hp) fun _ h1 => WP.seq (WP.mono (consts_ok hp h1) fun s2 ⟨h2, r2⟩ =>
    WP.seq (WP.mono (wp_countdown (cnt := .x10) (by decide) (by decide) (fun i u => Ps s i u) (fun i hi u hu _ => passI_ok hp hi hu) h2 r2)
      fun s3 h3 => WP.mono (finish_ok s3) fun s4 ⟨g4, r4⟩ => ⟨fun j hj => ?_, ?_⟩)))
  · obtain ⟨t, s', he, h⟩ := hW
    exact ⟨t, s', he, VG.Proof.MlKem.AArch64.abi_of rfl (by decide +kernel) he (by decide +kernel), h⟩
  · rw [g4.mem, h3.1.dn.lo j hj, ite_eq_left (show j < 4 * (8 * 8) from hj)]; rfl
  · rw [r4, res_ok h3.1.dn]; rfl

/-! ## Constant time -/

/-- The preconditions, with `τ` windows. -/
def PreN (τ : Nat) (σ : State) : Prop := hintK.pre σ ∧ tau σ = τ

abbrev RW (τ : Nat) (I : State → State → Prop) : State → State → Prop := Rel2 (PreN τ) hintK.pub I

theorem off_pub {σ₁ σ₂ : State} (h : hintK.pub σ₁ σ₂) {i : Nat} (hi : i < tau σ₁) : off σ₁ i = off σ₂ i := by
  have hi : i < (σ₁.gpr .x3).toNat := hi
  obtain ⟨_, h2, _, h4, _, _, _, _, hb⟩ := h
  rw [← h4, ← h2, Spec.MlDsa.leakBytes, Spec.MlDsa.leakBytes, Spec.Sha3.bytesAt, Spec.Sha3.bytesAt, List.map_map, List.map_map] at hb
  have hb := List.map_inj_left.mp hb
  refine congrArg BitVec.toNat ?_
  rw [coeffAt_eq, coeffAt_eq, ← show wA σ₁ = wA σ₂ from h2]
  refine congrArg _ (Mem.read_congr (n := 4) fun k hk => ?_)
  rw [coeffAddr, Offset.add_add]
  exact BitVec.eq_of_toNat_eq (hb (4 * i + k) (List.mem_range.mpr (by omega_using [hi, hk])))

section
variable {τ t : Nat} (ht : t < 8) {v : BitVec 64}

theorem win_ct {n m : Nat} (hm : n + m < τ) (g : Nat) : RelCT isa (RW τ fun σ s => Wi σ t v n g m s) (.block win) fun _ _ => True := by
  have spE {σ₁ σ₂ : State} (q : hintK.pub σ₁ σ₂) : σ₁.sp = σ₂.sp := q.2.2.2.2.2.2.2.1
  refine RelCT.block_append (RelCT.seq (relInv (I' := fun σ s => s.sp = σ.sp ∧ s.gpr .x9 = eA σ + BitVec.ofNat 64 (2 * (32 * t + off σ (n + m))))
    (fun σ s hp h => WP.mono (winA_ok (hintK_pre hp.1) (by rw [hp.2]; exact hm) h.env h.x1) fun s' h' => ⟨h'.2.2.sp.trans h.env.con.sp, h'.1⟩)
    (taintRel [.x1, .x2] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.env.con.sp, h₂.env.con.sp, spE q], fun r hr => ?_⟩) (by taint_decide)))
    (taintRel [.x9] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.1, h₂.1, spE q], fun r hr => ?_⟩) (by taint_decide)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.x1, h₂.x1, wA, wA, q.2.1]
    · rw [h₁.env.x2, h₂.env.x2, eA, eA, q.2.2.1]
  · rw [List.mem_singleton.mp hr, h₁.2, h₂.2, off_pub q (by rw [p₁.2]; exact hm), eA, eA, q.2.2.1]

include ht
theorem group_ct {n : Nat} (hn : n < τ) : RelCT isa (RW τ fun σ s => Gr σ t v n s) group (RW τ fun σ s => Gr σ t v (n + min 7 (τ - n)) s) := by
  by_cases h61 : τ ≤ 61
  swap
  · exact RelCT.of_false fun _ _ ⟨σ₁, _, p₁, _⟩ => h61 (by rw [← p₁.2]; exact (hintK_pre p₁.1).tau61)
  generalize hgg : min 7 (τ - n) = g
  have hng : n + g ≤ τ ∧ g ≤ 7 ∧ 0 < g := by omega_using [hgg, hn]
  refine RelCT.seq (relInv (I' := fun σ s => Wi σ t v n g 0 s ∧ s.gpr .x7 = BitVec.ofNat 64 g)
    (fun σ s hp h => ?_) (taintRel [.x8, .x4] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.env.con.sp, h₂.env.con.sp, q.2.2.2.2.2.2.2.1], fun r hr => ?_⟩) (by taint_decide)))
    (RelCT.seq (Small.relCount (by omega_using [hng]) hng.2.2 (fun m σ s => Wi σ t v n g m s) (fun m hm σ s hp h => ?_) fun m hm => ?_)
      (relInv (fun σ s hp h => ?_) (taintRel [] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨by rw [h₁.env.con.sp, h₂.env.con.sp, q.2.2.2.2.2.2.2.1],
        fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide))))
  · have := count_ok (hintK_pre hp.1) (by rw [hp.2]; exact hn) h
    rwa [gs, hp.2, hgg] at this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.x8, h₂.x8, p₁.2, p₂.2]
    · rw [h₁.env.con.x4, h₂.env.con.x4]
  · exact win_ok (hintK_pre hp.1) ht hm (by rw [hp.2]; exact hng.1) hng.2.1 h
  · exact RelCT.mono (win_ct (τ := τ) (by omega_using [hm, hng]) g) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, q, h₁.1, h₂.1⟩) fun _ _ h => h
  · exact flush_ok (hintK_pre hp.1) (by rw [hp.2]; exact hng.1) h

theorem groups_ct (h0 : 0 < τ) : RelCT isa (RW τ fun σ s => Gr σ t v 0 s) (.loop group (.nonzero .x .x8)) (RW τ fun σ s => Gr σ t v τ s) := by
  refine RelCT.mono (RelCT.loop (fun k s₁ s₂ => ∃ n, (k = τ - n ∧ n < τ) ∧ RW τ (fun σ s => Gr σ t v n s) s₁ s₂)
    (fun k => RelCT.exists_ fun n => ?_) τ) (fun s₁ s₂ h => ⟨0, ⟨rfl, h0⟩, h⟩) fun _ _ h => h
  by_cases hn : k = τ - n ∧ n < τ
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  obtain ⟨rfl, hn⟩ := hn
  refine RelCT.mono (group_ct ht hn) (fun _ _ h => h.2) fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ?_
  have h61 := (hintK_pre p₁.1).tau61
  rw [p₁.2] at h61
  generalize hgg : min 7 (τ - n) = g at *
  have hng : n + g ≤ τ ∧ 0 < g := by omega_using [hgg, hn]
  have e₁ := h₁.x8
  have e₂ := h₂.x8
  rw [p₁.2] at e₁
  rw [p₂.2] at e₂
  have hk : τ - (n + g) < 2 ^ 64 := by omega_using [h61]
  refine ⟨by rw [eval_cnt hk e₁, eval_cnt hk e₂], fun hc => ?_, fun hc => ?_⟩
  · rw [eval_cnt hk e₁, Option.some.injEq, Bool.not_eq_false', decide_eq_true_eq] at hc
    have : n + g = τ := by omega_using [hc, hng]
    rw [this] at h₁ h₂
    exact ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩
  · rw [eval_cnt hk e₁, Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ⟨τ - (n + g), by omega_using [hng, hn], n + g, ⟨rfl, by omega_using [hc]⟩, σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩

theorem pass_ct (h0 : 0 < τ) : RelCT isa (RW τ fun σ s => Env σ t v (8 * t) s ∧ s.gpr .x1 = wA σ) pass fun _ _ => True := by
  refine RelCT.seq (relInv (fun σ s hp h => start_ok h.1 h.2) (taintRel [] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨by rw [h₁.1.con.sp, h₂.1.con.sp, q.2.2.2.2.2.2.2.1], fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide)))
    (RelCT.seq (groups_ct ht h0) (taintRel [.x5, .x6] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨by rw [h₁.env.con.sp, h₂.env.con.sp, q.2.2.2.2.2.2.2.1], fun r hr => ?_⟩) (by taint_decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [h₁.env.x5, h₂.env.x5, lA, lA, q.2.2.2.2.2.1]
  · rw [h₁.env.x6, h₂.env.x6, hA, hA, q.2.2.2.2.2.2.1]

end

theorem hint_ct : ConstantTime isa hintK.pre hintK.pub hintT0 := by
  refine Small.relStart (Q := fun _ _ => True) (RelCT.mono (P := fun s₁ s₂ => ∃ τ, (0 < τ ∧ RW τ (fun σ s => s = σ) s₁ s₂))
    (RelCT.exists_ fun τ => ?_) (fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨tau σ₁, (hintK_pre p₁).tau0,
      σ₁, σ₂, ⟨p₁, rfl⟩, ⟨p₂, by rw [tau, ← q.2.2.2.1]⟩, q, h₁, h₂⟩) fun _ _ h => h)
  by_cases h0 : 0 < τ
  swap
  · exact RelCT.of_false fun _ _ h => h0 h.1
  refine RelCT.mono (P := RW τ fun σ s => s = σ) ?_ (fun _ _ h => h.2) fun _ _ h => h
  refine RelCT.seq (relInv (fun σ s hp h => by rw [h]; exact tab_ok (hintK_pre hp.1)) (taintRel [.x0, .x2] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨by rw [h₁, h₂, q.2.2.2.2.2.2.2.1], fun r hr => ?_⟩) (by taint_decide)))
    (RelCT.seq (relInv (fun σ s hp h => consts_ok (hintK_pre hp.1) h) (taintRel [] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨by rw [h₁.sp, h₂.sp, q.2.2.2.2.2.2.2.1], fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide)))
      (RelCT.seq (Small.relCount (by decide) (by decide) (fun i σ s => Ps σ i s) (fun i hi σ s hp h => passI_ok (hintK_pre hp.1) hi h) fun i hi => ?_)
        (taintRel [] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
          ⟨by rw [h₁.1.con.sp, h₂.1.con.sp, q.2.2.2.2.2.2.2.1], fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁, h₂, q.1]
    · rw [h₁, h₂, q.2.2.1]
  · exact RelCT.mono (pass_ct hi (v := BitVec.ofNat 64 (8 - i)) h0) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁.2 ▸ h₁.1.1, h₁.1.2⟩, ⟨h₂.2 ▸ h₂.1.1, h₂.1.2⟩⟩) fun _ _ h => h

/-! ## The contract -/

/-- `vg_mldsa_hint_t0(p: *const [u8; 419], w: *const [u32; 61], e: *mut [u16; 768], tau: u64, gamma2: u64, low: *mut [u32; 256], high: *const [u32; 256]) -> u64`. -/
def hintSig : Sig where
  params := [("p", .array false .u8 419), ("w", .array false .u32 61), ("e", .array true .u16 768), ("tau", .int .u64 true),
    ("gamma2", .int .u64 true), ("low", .array true .u32 256), ("high", .array false .u32 256)]
  ret := some .u64

/-- Writes to `low` the hints of `low + c t₀` for the high parts at `high`, where the packed `t₀` is at `p + 3` and the
offsets of the `tau` windows of `c` at `w`, and returns their number, plus `2³²` if `c t₀` is in `(-gamma2, gamma2)`. May leak the offsets. -/
def hintContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  hintSig.contract A
    (pre := fun _p w _e tau gamma2 low _high m => HintPre m w low tau.toNat gamma2.toNat)
    (post := fun p w _e tau gamma2 low high m m' r =>
      (∀ j < 256, coeffAt m' low j = BitVec.ofNat 32 (hintAt m p w low high tau.toNat gamma2.toNat j)) ∧
      r = BitVec.ofNat 64 (sumNat (hintAt m p w low high tau.toNat gamma2.toNat) 256 + if prodsOk m p w tau.toNat gamma2.toNat 256 then 4294967296 else 0))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun _p w _e tau _gamma2 _low _high m => Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m w (4 * tau.toNat)))

/-- A state that satisfies the preconditions. -/
def sat : State where
  gpr r := match r with | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | .x3 => 1 | .x4 => 1 | .x5 => 0x4000 | .x6 => 0x5000 | _ => 0
  sp := 0x10000
  mem _ := 0
  rd := [⟨0x1000, 419⟩, ⟨0x2000, 244⟩, ⟨0x5000, 1024⟩]
  wr := [⟨0x3000, 1536⟩, ⟨0x4000, 1024⟩]

theorem hintT0_verified : Verified AArch64.target hintT0 (hintContract AArch64.abi) :=
  Verified.of_correct correct hint_ct {
    pre := by sig_implies_pre [hintContract, hintSig, hintK, AArch64.abi, AArch64.argRegs]
    post := by sig_implies_post [hintContract, hintSig, hintK, AArch64.abi, AArch64.argRegs]
    pub := by sig_implies_pub [hintContract, hintSig, hintK, AArch64.abi, AArch64.argRegs]
    sat := by
      refine ⟨sat, ?_⟩
      sig_pre [hintContract, hintSig, hintK, AArch64.abi, AArch64.argRegs]
      and_intros
      all_goals first
        | rfl
        | decide
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨by decide, by decide, by decide, by decide,
            fun _ _ => by simp only [coeffAt, Mem.readW, Proof.MlDsa.Round.read_zero]; decide,
            fun _ _ => by simp only [coeffAt, Mem.readW, Proof.MlDsa.Round.read_zero]; decide⟩ }


end VG.Proof.MlDsa.AArch64.Optimized.T0
