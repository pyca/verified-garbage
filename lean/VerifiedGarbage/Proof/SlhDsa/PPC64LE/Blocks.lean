module

public import VerifiedGarbage.Proof.SlhDsa.Fld
public import VerifiedGarbage.Proof.X25519.PPC64LE.Instr
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Layout
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

-- separate module: the blocks the proofs of the code above `thash4` share (`wotsLeaves4`, `levels`, …).

/-!
# SLH-DSA on PPC64LE: the blocks of the code above `thash4`

The steps of the PPC64LE instructions the SLH-DSA code uses that
`Proof/X25519/PPC64LE/Instr.lean` lacks, in its style (`Upd`, `Mupd`), and
the blocks of `Impl/SlhDsa/PPC64LE/Layout.lean` the functions are built
from, as the bytes they write (`bytesAt`) and the ranges they change
(`Frame`): a field of an address (`setField`, `setFieldR`: its value's four
bytes big-endian, `toByte`), a copy of doublewords (`copyWords`), a masked
copy (`selWord`), the multiplication by `n` (`mulN`) and the mask of a
comparison (`maskZero`). As AArch64's (`Proof/SlhDsa/AArch64/Blocks.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Blocks

open VG VG.PPC64LE
open VG.Proof.X25519.PPC64LE (Upd Mupd WP.cons wp_add wp_sub wp_xor wp_and wp_li wp_lis wp_ori wp_addi wp_subi
  wp_lsl wp_lsr)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `ld t, off(n)`. -/
theorem wp_ld {t n : Reg} {off : Nat} {a : Addr} (hn : n ≠ .r0) (ho : off < 2 ^ 15 ∧ off % 4 = 0)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Upd s s' t (s.mem.readW a 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.load .d t n off :: is)) s Q := by
  subst ha
  exact WP.cons (exec_load_d hn ho hin) (k _ (Upd.write _ _ _))

/-- `std t, off(n)`. -/
theorem wp_std {t n : Reg} {off : Nat} {a : Addr} (hn : n ≠ .r0) (ho : off < 2 ^ 15 ∧ off % 4 = 0)
    (ha : s.gpr n + BitVec.ofNat 64 off = a) (hout : InRegions s.wr a 8)
    (k : ∀ s', Mupd s s' (s.mem.writeW a (s.gpr t)) → WP isa (.block is) s' Q) :
    WP isa (.block (.store .d t n off :: is)) s Q := by
  subst ha
  exact WP.cons (exec_store_d hn ho hout) (k _ ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- `stwbrx t, a, b`. -/
theorem wp_stwbrx {t a b : Reg} {ea : Addr} (hn : a ≠ .r0) (hea : s.gpr a + s.gpr b = ea)
    (hout : InRegions s.wr ea 4)
    (k : ∀ s', Mupd s s' (s.mem.writeW ea (rev32 ((s.gpr t).setWidth 32))) → WP isa (.block is) s' Q) :
    WP isa (.block (.storeRev .w t a b :: is)) s Q := by
  subst hea
  exact WP.cons (exec_storeRev_w hn hout) (k _ ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- `stdbrx t, a, b`. -/
theorem wp_stdbrx {t a b : Reg} {ea : Addr} (hn : a ≠ .r0) (hea : s.gpr a + s.gpr b = ea)
    (hout : InRegions s.wr ea 8)
    (k : ∀ s', Mupd s s' (s.mem.writeW ea (rev64 (s.gpr t))) → WP isa (.block is) s' Q) :
    WP isa (.block (.storeRev .d t a b :: is)) s Q := by
  subst hea
  exact WP.cons (exec_storeRev_d hn hout) (k _ ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- `ldbrx t, a, b`. -/
theorem wp_ldbrx {t a b : Reg} {ea : Addr} (hn : a ≠ .r0) (hea : s.gpr a + s.gpr b = ea)
    (hin : InRegions (s.rd ++ s.wr) ea 8)
    (k : ∀ s', Upd s s' t (rev64 (s.mem.readW ea 64)) → WP isa (.block is) s' Q) :
    WP isa (.block (.loadRev .d t a b :: is)) s Q := by
  subst hea
  exact WP.cons (exec_loadRev_d hn hin) (k _ (Upd.write _ _ _))

/-- `xori d, n, imm`. -/
theorem wp_xori {d n : Reg} {imm : BitVec 16}
    (k : ∀ s', Upd s s' d (s.gpr n ^^^ imm.setWidth 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.xori d n imm :: is)) s Q :=
  WP.cons exec_xori (k _ (Upd.write _ _ _))

/-- `oris d, n, imm`. -/
theorem wp_oris {d n : Reg} {imm : BitVec 16}
    (k : ∀ s', Upd s s' d (s.gpr n ||| imm.setWidth 64 <<< 16) → WP isa (.block is) s' Q) :
    WP isa (.block (.oris d n imm :: is)) s Q :=
  WP.cons exec_oris (k _ (Upd.write _ _ _))

/-- `or d, n, m`. -/
theorem wp_or {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n ||| s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .or d n m :: is)) s Q :=
  WP.cons exec_logic (k _ (Upd.write _ _ _))

/-- `mr d, n` (`addi d, n, 0`). -/
theorem wp_mov {d n : Reg} (hn : n ≠ .r0)
    (k : ∀ s', Upd s s' d (s.gpr n) → WP isa (.block is) s' Q) :
    WP isa (.block (Thash4.mov d n :: is)) s Q :=
  wp_addi hn (by decide) fun s' u => k s' (by simpa using u)

end

/-! ## Bytes of memory -/

theorem bytesAt_length' (m : Mem) (a : Addr) (n : Nat) : (bytesAt m a n).length = n := by simp [bytesAt]

theorem bytesAt_ext {m m' : Mem} {a a' : Addr} {n : Nat}
    (h : ∀ i < n, m' (a' + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) : bytesAt m' a' n = bytesAt m a n := by
  simp only [bytesAt]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-- Bytes a frame does not meet are unchanged. -/
theorem bytesAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, n⟩ r) (hn : n ≤ 2 ^ 64) : bytesAt m' a n = bytesAt m a n :=
  bytesAt_ext fun _ hi => hf.bytes (R := ⟨a, n⟩) hd hn hi

theorem ofNat_add' (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Byte `q` of a write of `n` bytes. -/
theorem write_in (m : Mem) (a : Addr) {n : Nat} (v : BitVec (8 * n)) {q : Nat} (hq : q < n) (hn : n < 2 ^ 64) :
    (m.write a n v) (a + BitVec.ofNat 64 q) = v.extractLsb' (8 * q) 8 := by
  simp only [Mem.write, Mem.sub_ofNat_toNat a (show q < 2 ^ 64 by omega_using [hq, hn]), hq, ite_true]

/-- A byte outside a write of `n` bytes. -/
theorem write_out (m : Mem) (a : Addr) {n : Nat} (v : BitVec (8 * n)) {x : Addr} (h : n ≤ (x - a).toNat) :
    (m.write a n v) x = m x :=
  Mem.write_apply (by omega_using [h])

/-- Byte `j < 8` of the doubleword at `a`. -/
theorem byte_readW64 (m : Mem) (a : Addr) {j : Nat} (hj : j < 8) :
    (m.readW a 64).extractLsb' (8 * j) 8 = m (a + BitVec.ofNat 64 j) := by
  rw [← Mem.extractLsb'_read m a (n := 8) hj]
  simp only [Mem.readW]
  rfl

/-- Byte `j < 8` of a doubleword written. -/
theorem writeW64_in (m : Mem) (a : Addr) (v : BitVec 64) {j : Nat} (hj : j < 8) :
    (m.writeW a v) (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  rw [← byte_readW64 (m.writeW a v) a hj, Mem.readW_writeW_self64]

/-- The four bytes of a 32-bit write. -/
theorem bytesAt_writeW32 (m : Mem) (a : Addr) (v : BitVec 32) :
    bytesAt (m.writeW a v) a 4 = (List.range 4).map fun d => v.extractLsb' (8 * d) 8 := by
  simp only [bytesAt]
  refine List.map_congr_left fun d hd => ?_
  rw [Mem.readW_byte (m.writeW a v) a (List.mem_range.mp hd), Mem.readW_writeW_self32]

/-- A write's frame. -/
theorem frame_write (m : Mem) (a : Addr) {n : Nat} (v : BitVec (8 * n)) (hn : n < 2 ^ 64) :
    Frame [⟨a, n⟩] m (m.write a n v) :=
  (Frame.refl _ _).write (List.mem_singleton_self _) _ (by
    simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_using [hn])

theorem frame_writeW (m : Mem) (a : Addr) {w : Nat} (v : BitVec w) (hw : w / 8 < 2 ^ 64) :
    Frame [⟨a, w / 8⟩] m (m.writeW a v) := frame_write m a _ hw

/-- A range at an offset of a range a region contains. -/
theorem contains_off {r : Region} {a : Addr} {n k l : Nat} (h : r.Contains a n) (hk : k + l ≤ n) :
    r.Contains (a + BitVec.ofNat 64 k) l := by
  unfold Region.Contains at h ⊢
  have e : a + BitVec.ofNat 64 k - r.base = (a - r.base) + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add]
    omega
  rw [e, BitVec.toNat_add]
  have h₁ := Nat.mod_le ((a - r.base).toNat + (BitVec.ofNat 64 k).toNat) (2 ^ 64)
  have h₂ : (BitVec.ofNat 64 k).toNat ≤ k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  omega

theorem inRegions_off {rs : List Region} {a : Addr} {n k l : Nat} (h : InRegions rs a n) (hk : k + l ≤ n) :
    InRegions rs (a + BitVec.ofNat 64 k) l := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, hr, contains_off hc hk⟩

/-! ## Fields of an address -/

/-- Byte `d` of a 32-bit value after `rev32` is its byte `3 - d`. -/
theorem rev32_byte (x : BitVec 32) : ∀ d < 4, (rev32 x).extractLsb' (8 * d) 8 = x.extractLsb' (8 * (3 - d)) 8 := by
  intro d hd
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega_using [hd]
  rcases this with rfl | rfl | rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [rev32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega_using [hi]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Byte `d` of a 32-bit value, as `toByte` writes byte `3 - d` of it. -/
theorem toByte4_getElem (x : BitVec 32) {d : Nat} (hd : d < 4) :
    (Spec.SlhDsa.toByte x.toNat 4)[d]'(by simp [Spec.SlhDsa.toByte, hd]) = x.extractLsb' (8 * (3 - d)) 8 := by
  simp only [Spec.SlhDsa.toByte, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ (4 - 1 - d) = 2 ^ (8 * (3 - d)) by rw [Nat.pow_mul]]

/-- The bytes of `rev32 x` little-endian are `x`'s big-endian. -/
theorem rev32_bytes (x : BitVec 32) :
    ((List.range 4).map fun d => (rev32 x).extractLsb' (8 * d) 8) = Spec.SlhDsa.toByte x.toNat 4 := by
  apply List.ext_getElem (by simp [Spec.SlhDsa.toByte])
  intro d h₁ _
  simp only [List.length_map, List.length_range] at h₁
  rw [List.getElem_map, List.getElem_range, rev32_byte _ _ h₁, toByte4_getElem _ h₁]

/-- What a store of a field (as `setField` and `setFieldR` make it) does. -/
structure FieldPost (s s' : State) (a : Addr) (v : Nat) : Prop where
  gpr : ∀ r, r ≠ .r9 → s'.gpr r = s.gpr r
  sp : s'.sp = s.sp
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : bytesAt s'.mem a 4 = Spec.SlhDsa.toByte v 4
  frame : Frame [⟨a, 4⟩] s.mem s'.mem

variable {is : List Instr} {s : State} {Q : State → Prop}

theorem toNat_setWidth32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) : (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

/-- `setFieldR b d r`: the field at `b + d` set to the register `r`, whose
value is below `2³²`. -/
theorem setFieldR_ok {b r : Reg} (hb : b ≠ .r9 ∧ b ≠ .r0) (hr9 : r ≠ .r9) {d : Nat} (hd : d < 2 ^ 15)
    (hr : (s.gpr r).toNat < 2 ^ 32) (hin : InRegions s.wr (s.gpr b + BitVec.ofNat 64 d) 4)
    (k : ∀ s', FieldPost s s' (s.gpr b + BitVec.ofNat 64 d) (s.gpr r).toNat → WP isa (.block is) s' Q) :
    WP isa (.block (setFieldR b d r ++ is)) s Q := by
  simp only [setFieldR, List.cons_append, List.nil_append]
  refine wp_li hd fun s₁ u₁ => ?_
  refine wp_stwbrx (ea := s.gpr b + BitVec.ofNat 64 d) hb.2 (by rw [u₁.other _ hb.1, u₁.gpr])
    (by rw [u₁.wr]; exact hin) fun s₂ u₂ => k s₂ ⟨fun g h => by rw [u₂.gpr, u₁.other _ h], by rw [u₂.sp, u₁.sp],
      by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr], ?_, ?_⟩
  · rw [u₂.mem, u₁.other _ hr9, u₁.mem, bytesAt_writeW32, rev32_bytes, toNat_setWidth32 hr]
  · rw [u₂.mem, u₁.mem]; exact frame_writeW (w := 32) _ _ _ (by decide)

theorem ext16_hi {u : Nat} (hu : u < 2 ^ 32) :
    BitVec.ofNat 16 (u / 65536) = (BitVec.ofNat 32 u).extractLsb' 16 16 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega_using [hu]

theorem ext16_lo (u : Nat) : BitVec.ofNat 16 u = (BitVec.ofNat 32 u).extractLsb' 0 16 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega_using []

/-- `lis` alone sets the low word to a value whose low 16 bits are 0. -/
theorem lis_only (x : BitVec 32) (h : x.extractLsb' 0 16 = 0) :
    ((x.extractLsb' 16 16 ++ (0 : BitVec 16)).signExtend 64).setWidth 32 = x := by
  have e := lis_ori x
  rw [h] at e
  simpa using e

/-- `movW9 u`: the low word of `r9` set to `u`. -/
theorem movW9_ok {u : Nat} (hu : u < 2 ^ 32)
    (k : ∀ s' x, Upd s s' .r9 x → x.setWidth 32 = BitVec.ofNat 32 u → WP isa (.block is) s' Q) :
    WP isa (.block (movW9 u ++ is)) s Q := by
  unfold movW9
  split
  · rename_i h
    simp only [List.cons_append, List.nil_append]
    refine wp_li h fun s₁ u₁ => k s₁ _ u₁ ?_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_using [hu]
  · rename_i h
    split
    · rename_i h0
      simp only [List.cons_append, List.nil_append]
      refine wp_lis fun s₁ u₁ => k s₁ _ u₁ ?_
      rw [ext16_hi hu]
      refine lis_only _ ?_
      rw [← ext16_lo]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
      omega_using [h0]
    simp only [List.cons_append, List.nil_append]
    refine wp_lis fun s₁ u₁ => wp_ori fun s₂ u₂ => k s₂ _ ⟨u₂.gpr, fun r h => by rw [u₂.other _ h, u₁.other _ h],
      by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr], by rw [u₂.sp, u₁.sp]⟩ ?_
    rw [u₁.gpr, ext16_hi hu, ext16_lo]
    exact lis_ori _

/-- The values the code sets fields to with `setField`: the types of the
addresses, and 0. -/
abbrev FieldV (v : Nat) : Prop := v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6

theorem FieldV.lt {v : Nat} (h : FieldV v) : bswap32 v < 2 ^ 32 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem field_bytes {v : Nat} (hv : FieldV v) :
    ((List.range 4).map fun d => (BitVec.ofNat 32 (bswap32 v)).extractLsb' (8 * d) 8) = Spec.SlhDsa.toByte v 4 := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `setField b d v`: the field at `b + d` set to `v`. -/
theorem setField_ok {b : Reg} (hb : b ≠ .r9 ∧ b ≠ .r0) {d v : Nat} (hd : d < 2 ^ 15) (hv : FieldV v)
    (hin : InRegions s.wr (s.gpr b + BitVec.ofNat 64 d) 4)
    (k : ∀ s', FieldPost s s' (s.gpr b + BitVec.ofNat 64 d) v → WP isa (.block is) s' Q) :
    WP isa (.block (setField b d v ++ is)) s Q := by
  simp only [setField, List.append_assoc, List.cons_append, List.nil_append]
  refine movW9_ok hv.lt fun s₁ x u hx => ?_
  refine VG.Proof.X25519.PPC64LE.wp_sw hb.2 hd (by rw [u.other _ hb.1]) (by rw [u.wr]; exact hin) fun s₂ u₂ =>
    k s₂ ⟨fun g h => by rw [u₂.gpr, u.other _ h], by rw [u₂.sp, u.sp], by rw [u₂.rd, u.rd], by rw [u₂.wr, u.wr], ?_, ?_⟩
  · rw [u₂.mem, u.mem, bytesAt_writeW32, u.gpr, hx, field_bytes hv]
  · rw [u₂.mem, u.mem]; exact frame_writeW (w := 32) _ _ _ (by decide)

/-! ## Copies -/

/-- What a copy of `len` bytes from `src` to `dst` does. -/
structure CopyPost (s s' : State) (dst src : Addr) (len : Nat) : Prop where
  gpr : ∀ r, r ≠ .r7 → s'.gpr r = s.gpr r
  sp : s'.sp = s.sp
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : ∀ q < len, s'.mem (dst + BitVec.ofNat 64 q) = s.mem (src + BitVec.ofNat 64 q)
  frame : Frame [⟨dst, len⟩] s.mem s'.mem

theorem CopyPost.refl (s : State) (dst src : Addr) : CopyPost s s dst src 0 :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩

theorem CopyPost.trans {s s₁ s₂ : State} {D Sr : Addr} {a b : Nat} (h₁ : CopyPost s s₁ D Sr a)
    (h₂ : CopyPost s₁ s₂ (D + BitVec.ofNat 64 a) (Sr + BitVec.ofNat 64 a) b)
    (hdis : Region.Disjoint ⟨D, a + b⟩ ⟨Sr, a + b⟩) (hab : a + b < 2 ^ 64) : CopyPost s s₂ D Sr (a + b) := by
  refine ⟨fun r h => by rw [h₂.gpr r h, h₁.gpr r h], by rw [h₂.sp, h₁.sp], by rw [h₂.rd, h₁.rd],
    by rw [h₂.wr, h₁.wr], fun q hq => ?_, ?_⟩
  · by_cases c : q < a
    · rw [h₂.frame.bytes (R := ⟨D, a⟩) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.base_disjoint D (Nat.le_refl a) (by omega_using [hab])) (by show a ≤ 2 ^ 64; omega_using [hab]) c,
        h₁.bytes q c]
    · have e₁ : D + BitVec.ofNat 64 q = D + BitVec.ofNat 64 a + BitVec.ofNat 64 (q - a) := by
        rw [ofNat_add', Nat.add_sub_cancel' (by omega_using [c])]
      have e₂ : Sr + BitVec.ofNat 64 a + BitVec.ofNat 64 (q - a) = Sr + BitVec.ofNat 64 q := by
        rw [ofNat_add', Nat.add_sub_cancel' (by omega_using [c])]
      rw [e₁, h₂.bytes _ (by omega_using [hq, c]), e₂]
      exact h₁.frame.bytes (R := ⟨Sr, a + b⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hdis.symm.sub_right (Region.sub_prefix (Nat.le_add_right a b))) (by show a + b ≤ 2 ^ 64; omega_using [hab]) hq
  · refine (h₁.frame.sub fun r hr => ?_).trans (h₂.frame.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (Nat.le_add_right a b)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base D (Nat.le_refl _)⟩

/-- A doubleword through `r7`. -/
theorem copy8_ok {t sr : Reg} (ht : t ≠ .r7 ∧ t ≠ .r0) (hs0 : sr ≠ .r0) {e₁ e₂ : Nat}
    (h₁ : e₁ % 8 = 0 ∧ e₁ < 32768) (h₂ : e₂ % 8 = 0 ∧ e₂ < 32768)
    (hsrc : InRegions (s.rd ++ s.wr) (s.gpr sr + BitVec.ofNat 64 e₁) 8)
    (hdst : InRegions s.wr (s.gpr t + BitVec.ofNat 64 e₂) 8)
    (k : ∀ s', CopyPost s s' (s.gpr t + BitVec.ofNat 64 e₂) (s.gpr sr + BitVec.ofNat 64 e₁) 8 →
      WP isa (.block is) s' Q) :
    WP isa (.block (.load .d .r7 sr e₁ :: .store .d .r7 t e₂ :: is)) s Q := by
  refine wp_ld hs0 ⟨h₁.2, by omega_using [h₁]⟩ rfl hsrc fun s₁ u₁ => ?_
  refine wp_std ht.2 ⟨h₂.2, by omega_using [h₂]⟩ (by rw [u₁.other _ ht.1]) (by rw [u₁.wr]; exact hdst)
    fun s₂ u₂ => k s₂ ?_
  refine ⟨fun r h => by rw [u₂.gpr, u₁.other _ h], by rw [u₂.sp, u₁.sp], by rw [u₂.rd, u₁.rd],
    by rw [u₂.wr, u₁.wr], fun q hq => ?_, ?_⟩
  · rw [u₂.mem, u₁.gpr, u₁.mem, writeW64_in _ _ _ hq, byte_readW64 _ _ hq]
  · rw [u₂.mem, u₁.mem]; exact frame_writeW (w := 64) _ _ _ (by decide)

/-- Blocks over `List.range`, one at a time. -/
theorem wp_range_flatMap {f : Nat → List Instr} {P : Nat → State → Prop} :
    ∀ (K : Nat) {s : State}, P 0 s → (∀ j < K, ∀ t, P j t → WP isa (.block (f j)) t (P (j + 1))) →
      WP isa (.block ((List.range K).flatMap f)) s (P K)
  | 0, _, h0, _ => WP.block_nil h0
  | K + 1, _, h0, hs => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact WP.block_append (WP.mono (wp_range_flatMap K h0 fun j hj => hs j (by omega_using [hj]))
      fun t ht => hs K (by omega_using []) t ht)

/-- `copyWords t d₂ sr d₁ w`: the `8 w` bytes at `sr + d₁` copied to `t + d₂`. -/
theorem copyWords_ok {t sr : Reg} (ht : t ≠ .r7 ∧ t ≠ .r0) (hs : sr ≠ .r7 ∧ sr ≠ .r0) {d₁ d₂ w : Nat}
    (hd₁ : d₁ % 8 = 0) (hd₂ : d₂ % 8 = 0) (hsrc : InRegions (s.rd ++ s.wr) (s.gpr sr + BitVec.ofNat 64 d₁) (8 * w))
    (hdst : InRegions s.wr (s.gpr t + BitVec.ofNat 64 d₂) (8 * w))
    (hdis : Region.Disjoint ⟨s.gpr t + BitVec.ofNat 64 d₂, 8 * w⟩ ⟨s.gpr sr + BitVec.ofNat 64 d₁, 8 * w⟩)
    (hf₁ : d₁ + 8 * w ≤ 32768) (hf₂ : d₂ + 8 * w ≤ 32768) :
    WP isa (.block (copyWords t d₂ sr d₁ w)) s
      (fun s' => CopyPost s s' (s.gpr t + BitVec.ofNat 64 d₂) (s.gpr sr + BitVec.ofNat 64 d₁) (8 * w)) := by
  refine WP.mono (wp_range_flatMap (P := fun j u => j ≤ w →
      CopyPost s u (s.gpr t + BitVec.ofNat 64 d₂) (s.gpr sr + BitVec.ofNat 64 d₁) (8 * j))
    w (fun _ => CopyPost.refl _ _ _) fun j hj u hu => ?_) fun u h => h (Nat.le_refl _)
  have c := hu (by omega_using [hj])
  have htu : u.gpr t = s.gpr t := c.gpr _ ht.1
  have hsu : u.gpr sr = s.gpr sr := c.gpr _ hs.1
  refine WP.mono (copy8_ok (s := u) (is := []) ht hs.2 (e₁ := d₁ + 8 * j) (e₂ := d₂ + 8 * j)
      ⟨by omega_using [hd₁], by omega_using [hf₁, hj]⟩ ⟨by omega_using [hd₂], by omega_using [hf₂, hj]⟩
      (by rw [hsu, c.rd, c.wr, ← ofNat_add']; exact inRegions_off hsrc (by omega_using [hj]))
      (by rw [htu, c.wr, ← ofNat_add']; exact inRegions_off hdst (by omega_using [hj]))
      fun s' c' => WP.block_nil c') fun u' c' _ => ?_
  rw [htu, hsu, ← ofNat_add', ← ofNat_add'] at c'
  have := CopyPost.trans c c' (by
      rw [show 8 * j + 8 = 8 * (j + 1) by omega_using []]
      exact (hdis.sub_left (Region.sub_prefix (by omega_using [hj]))).sub_right (Region.sub_prefix (by omega_using [hj])))
    (by omega_using [hf₂, hj])
  rwa [show 8 * j + 8 = 8 * (j + 1) by omega_using []] at this

/-! ## Masks -/

/-- `-((x - 1) ≫ 63)`: all ones if `x` is 0, and 0 if it is positive and below `2⁶³`. -/
theorem mask_zero {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (0 : BitVec 64) - ((x - 1) >>> 63) = if x = 0 then BitVec.allOnes 64 else 0 := by
  by_cases h : x = 0
  · subst h; decide
  · simp only [h, ↓reduceIte]
    have h1 : (1 : BitVec 64) ≤ x := by
      rw [BitVec.le_def]
      have : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      show 1 ≤ _; omega_using [this]
    have hs : (x - 1) >>> 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le h1, Nat.shiftRight_eq_div_pow]
      show _ = 0
      exact Nat.div_eq_of_lt (by have : (1 : BitVec 64).toNat = 1 := rfl; omega_using [hx, this])
    rw [hs]; decide

/-- `maskZero r tmp`: `r ← -((r - 1) ≫ 63)`, writing only `r` and `tmp`. -/
theorem maskZero_ok {r tmp : Reg} (hr : r ≠ .r0) (hrt : r ≠ tmp)
    (k : ∀ s', s'.gpr r = (0 : BitVec 64) - ((s.gpr r - 1) >>> 63) →
      (∀ g, g ≠ r → g ≠ tmp → s'.gpr g = s.gpr g) →
      s'.sp = s.sp → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (maskZero r tmp ++ is)) s Q := by
  simp only [maskZero, List.cons_append, List.nil_append]
  refine wp_subi hr (by decide) fun s₁ u₁ => wp_lsr (by decide) fun s₂ u₂ => wp_li (by decide) fun s₃ u₃ =>
    wp_sub fun s₄ u₄ => k s₄ ?_ (fun g h₁ h₂ => ?_) ?_ ?_ ?_ ?_
  · rw [u₄.gpr, u₃.gpr, u₃.other _ hrt, u₂.gpr, u₁.gpr]; rfl
  · rw [u₄.other _ h₁, u₃.other _ h₂, u₂.other _ h₁, u₁.other _ h₁]
  · rw [u₄.sp, u₃.sp, u₂.sp, u₁.sp]
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  · rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  · rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]

/-- The mask selects. -/
theorem sel (b : Bool) (lw sw : BitVec 64) :
    sw ^^^ ((lw ^^^ sw) &&& (if b then BitVec.allOnes 64 else 0)) = if b then lw else sw := by
  cases b
  · simp
  · simp only [ite_true, BitVec.and_allOnes]
    rw [BitVec.xor_comm lw sw, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- What the masked copy from `src` to `dst` does, for `len` bytes: the
bytes of `src` if `b`, and `dst`'s own otherwise. -/
structure SelPost (s s' : State) (b : Bool) (dst src : Addr) (len : Nat) : Prop where
  gpr : ∀ r, r ≠ .r8 → r ≠ .r7 → s'.gpr r = s.gpr r
  sp : s'.sp = s.sp
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : ∀ q < len, s'.mem (dst + BitVec.ofNat 64 q) =
    if b then s.mem (src + BitVec.ofNat 64 q) else s.mem (dst + BitVec.ofNat 64 q)
  frame : Frame [⟨dst, len⟩] s.mem s'.mem

theorem SelPost.trans {s s₁ s₂ : State} {b : Bool} {D Sr : Addr} {a c : Nat} (h₁ : SelPost s s₁ b D Sr a)
    (h₂ : SelPost s₁ s₂ b (D + BitVec.ofNat 64 a) (Sr + BitVec.ofNat 64 a) c)
    (hdis : Region.Disjoint ⟨D, a + c⟩ ⟨Sr, a + c⟩) (hac : a + c < 2 ^ 64) : SelPost s s₂ b D Sr (a + c) := by
  refine ⟨fun r h h' => by rw [h₂.gpr r h h', h₁.gpr r h h'], by rw [h₂.sp, h₁.sp], by rw [h₂.rd, h₁.rd],
    by rw [h₂.wr, h₁.wr], fun q hq => ?_, ?_⟩
  · by_cases cq : q < a
    · rw [h₂.frame.bytes (R := ⟨D, a⟩) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.base_disjoint D (Nat.le_refl a) (by omega_using [hac])) (by show a ≤ 2 ^ 64; omega_using [hac]) cq,
        h₁.bytes q cq]
    · have e₁ : D + BitVec.ofNat 64 q = D + BitVec.ofNat 64 a + BitVec.ofNat 64 (q - a) := by
        rw [ofNat_add', Nat.add_sub_cancel' (by omega_using [cq])]
      have e₂ : Sr + BitVec.ofNat 64 a + BitVec.ofNat 64 (q - a) = Sr + BitVec.ofNat 64 q := by
        rw [ofNat_add', Nat.add_sub_cancel' (by omega_using [cq])]
      have fs : s₁.mem (Sr + BitVec.ofNat 64 q) = s.mem (Sr + BitVec.ofNat 64 q) :=
        h₁.frame.bytes (R := ⟨Sr, a + c⟩) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact hdis.symm.sub_right (Region.sub_prefix (Nat.le_add_right a c))) (by show a + c ≤ 2 ^ 64; omega_using [hac]) hq
      have fd : s₁.mem (D + BitVec.ofNat 64 a + BitVec.ofNat 64 (q - a)) =
          s.mem (D + BitVec.ofNat 64 a + BitVec.ofNat 64 (q - a)) :=
        h₁.frame.bytes (R := ⟨D + BitVec.ofNat 64 a, c⟩) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint_base D (Nat.le_refl a) (by omega_using [hac])) (by show c ≤ 2 ^ 64; omega_using [hac])
          (by show q - a < c; omega_using [hq, cq])
      rw [e₁, h₂.bytes _ (by omega_using [hq, cq]), e₂, fs, fd]
  · refine (h₁.frame.sub fun r hr => ?_).trans (h₂.frame.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (Nat.le_add_right a c)⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base D (Nat.le_refl _)⟩

/-- One doubleword of the masked copy. -/
theorem sel8_ok {dst src : Reg} (hd : dst ≠ .r8 ∧ dst ≠ .r7 ∧ dst ≠ .r0) {b : Bool}
    (hm : s.gpr .r12 = if b then BitVec.allOnes 64 else 0) {d₁ w : Nat}
    (h₁ : (d₁ + 8 * w) % 8 = 0 ∧ d₁ + 8 * w < 32768)
    (h₂ : 8 * w < 32768) (hsrc : InRegions (s.rd ++ s.wr) (s.gpr src + BitVec.ofNat 64 (d₁ + 8 * w)) 8)
    (hdst : InRegions s.wr (s.gpr dst + BitVec.ofNat 64 (8 * w)) 8) (hs : src ≠ .r8 ∧ src ≠ .r0) :
    WP isa (.block (selWord dst src d₁ w)) s
      (fun s' => SelPost s s' b (s.gpr dst + BitVec.ofNat 64 (8 * w)) (s.gpr src + BitVec.ofNat 64 (d₁ + 8 * w)) 8) := by
  have hdst' : InRegions (s.rd ++ s.wr) (s.gpr dst + BitVec.ofNat 64 (8 * w)) 8 := by
    obtain ⟨r, h, c⟩ := hdst; exact ⟨r, List.mem_append_right _ h, c⟩
  simp only [selWord]
  refine wp_ld hd.2.2 ⟨h₂, by omega_using []⟩ rfl hdst' fun s₁ u₁ => ?_
  refine wp_ld hs.2 ⟨h₁.2, by omega_using [h₁]⟩ (by rw [u₁.other _ hs.1]) (by rw [u₁.rd, u₁.wr]; exact hsrc)
    fun s₂ u₂ => ?_
  refine wp_xor fun s₃ u₃ => wp_and fun s₄ u₄ => wp_xor fun s₅ u₅ => ?_
  refine wp_std hd.2.2 ⟨h₂, by omega_using []⟩ (by
      rw [u₅.other _ hd.1, u₄.other _ hd.2.1, u₃.other _ hd.2.1, u₂.other _ hd.2.1, u₁.other _ hd.1])
    (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]; exact hdst) fun s₆ u₆ => WP.block_nil ?_
  have hv : s₅.gpr .r8 = if b then s.mem.readW (s.gpr src + BitVec.ofNat 64 (d₁ + 8 * w)) 64
      else s.mem.readW (s.gpr dst + BitVec.ofNat 64 (8 * w)) 64 := by
    have a8 : s₂.gpr .r8 = s.mem.readW (s.gpr dst + BitVec.ofNat 64 (8 * w)) 64 := by
      rw [u₂.other _ (by decide), u₁.gpr]
    have a7 : s₂.gpr .r7 = s.mem.readW (s.gpr src + BitVec.ofNat 64 (d₁ + 8 * w)) 64 := by rw [u₂.gpr, u₁.mem]
    have a12 : s₂.gpr .r12 = if b then BitVec.allOnes 64 else 0 := by
      rw [u₂.other _ (by decide), u₁.other _ (by decide), hm]
    rw [u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₄.gpr, u₃.gpr, u₃.other _ (by decide),
      a8, a7, a12, sel]
  refine ⟨fun r h h' => by
      rw [u₆.gpr, u₅.other _ h, u₄.other _ h', u₃.other _ h', u₂.other _ h', u₁.other _ h],
    by rw [u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp], by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd],
    by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr], fun q hq => ?_, ?_⟩
  · have hm₅ : s₅.mem = s.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
    rw [u₆.mem, hm₅, writeW64_in _ _ _ hq, hv]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [byte_readW64 _ _ hq]
    · simp only [↓reduceIte]; rw [byte_readW64 _ _ hq]
  · rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
    exact frame_writeW (w := 64) _ _ _ (by decide)

/-- The masked copy of `w` doublewords from `src + d₁` into `dst`. -/
theorem selWords_ok {dst src : Reg} (hd : dst ≠ .r8 ∧ dst ≠ .r7 ∧ dst ≠ .r0)
    (hs : src ≠ .r8 ∧ src ≠ .r7 ∧ src ≠ .r0) {b : Bool}
    (hm : s.gpr .r12 = if b then BitVec.allOnes 64 else 0) {d₁ w : Nat} (hd₁ : d₁ % 8 = 0)
    (hf₁ : d₁ + 8 * w ≤ 32768) (hf₂ : 8 * w ≤ 32768)
    (hsrc : InRegions (s.rd ++ s.wr) (s.gpr src + BitVec.ofNat 64 d₁) (8 * w))
    (hdst : InRegions s.wr (s.gpr dst) (8 * w))
    (hdis : Region.Disjoint ⟨s.gpr dst, 8 * w⟩ ⟨s.gpr src + BitVec.ofNat 64 d₁, 8 * w⟩) :
    WP isa (.block ((List.range w).flatMap (selWord dst src d₁))) s
      (fun s' => SelPost s s' b (s.gpr dst) (s.gpr src + BitVec.ofNat 64 d₁) (8 * w)) := by
  refine WP.mono (wp_range_flatMap (P := fun j t => j ≤ w → SelPost s t b (s.gpr dst) (s.gpr src + BitVec.ofNat 64 d₁) (8 * j))
    w (fun _ => ⟨fun _ _ _ => rfl, rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩)
    fun j hj t ht => ?_) fun t h => h (Nat.le_refl _)
  have c := ht (by omega_using [hj])
  have hdt : t.gpr dst = s.gpr dst := c.gpr _ hd.1 hd.2.1
  have hst : t.gpr src = s.gpr src := c.gpr _ hs.1 hs.2.1
  refine WP.mono (sel8_ok (s := t) hd (b := b) (by rw [c.gpr _ (by decide) (by decide), hm])
      ⟨by omega_using [hd₁], by omega_using [hf₁, hj]⟩ (by omega_using [hf₂, hj])
      (by rw [hst, c.rd, c.wr, ← ofNat_add']; exact inRegions_off hsrc (by omega_using [hj]))
      (by rw [hdt, c.wr]
          have := inRegions_off (k := 8 * j) (l := 8) (show InRegions s.wr (s.gpr dst + BitVec.ofNat 64 0) (8 * w) by
            simpa using hdst) (by omega_using [hj])
          rwa [ofNat_add', Nat.zero_add] at this) ⟨hs.1, hs.2.2⟩) fun t' c' _ => ?_
  rw [hdt, hst, ← ofNat_add'] at c'
  have := SelPost.trans c c' (by
      rw [show 8 * j + 8 = 8 * (j + 1) by omega_using []]
      exact (hdis.sub_left (Region.sub_prefix (by omega_using [hj]))).sub_right (Region.sub_prefix (by omega_using [hj])))
    (by omega_using [hf₂, hj])
  rwa [show 8 * j + 8 = 8 * (j + 1) by omega_using []] at this

/-! ## The multiplication by `n` -/

theorem shl_ofNat (x k : Nat) : BitVec.ofNat 64 x <<< k = BitVec.ofNat 64 (x * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-- `mulN n r tmp`: `r ← r·n`, for `n` 16, 24 or 32 and `tmp ≠ r`; it writes
only `r` and `tmp`. -/
theorem mulN_ok {n : Nat} (hn : n = 16 ∨ n = 24 ∨ n = 32) {r tmp : Reg} (hrt : r ≠ tmp) {x : Nat}
    (hx : s.gpr r = BitVec.ofNat 64 x)
    (k : ∀ s', s'.gpr r = BitVec.ofNat 64 (x * n) → (∀ g, g ≠ r → g ≠ tmp → s'.gpr g = s.gpr g) →
      s'.sp = s.sp → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (mulN n r tmp ++ is)) s Q := by
  rcases hn with rfl | rfl | rfl
  · simp only [mulN, show (16 : Nat) ≠ 24 by decide, ite_false, ite_true, List.cons_append, List.nil_append]
    refine wp_lsl (by decide) fun s₁ u₁ => k s₁ ?_ (fun g h _ => u₁.other _ h) u₁.sp u₁.mem u₁.rd u₁.wr
    rw [u₁.gpr, hx, shl_ofNat]
  · simp only [mulN, ite_true, List.cons_append, List.nil_append]
    refine wp_lsl (by decide) fun s₁ u₁ => wp_lsl (by decide) fun s₂ u₂ => wp_add fun s₃ u₃ =>
      k s₃ ?_ (fun g h₁ h₂ => ?_) ?_ ?_ ?_ ?_
    · rw [u₃.gpr, u₂.gpr, u₂.other _ hrt.symm, u₁.gpr, u₁.other _ hrt, hx, shl_ofNat, shl_ofNat, ← BitVec.ofNat_add]
      congr 1; omega_using []
    · rw [u₃.other _ h₁, u₂.other _ h₁, u₁.other _ h₂]
    · rw [u₃.sp, u₂.sp, u₁.sp]
    · rw [u₃.mem, u₂.mem, u₁.mem]
    · rw [u₃.rd, u₂.rd, u₁.rd]
    · rw [u₃.wr, u₂.wr, u₁.wr]
  · simp only [mulN, show (32 : Nat) ≠ 24 by decide, show (32 : Nat) ≠ 16 by decide, ite_false,
      List.cons_append, List.nil_append]
    refine wp_lsl (by decide) fun s₁ u₁ => k s₁ ?_ (fun g h _ => u₁.other _ h) u₁.sp u₁.mem u₁.rd u₁.wr
    rw [u₁.gpr, hx, shl_ofNat]

end VG.Proof.SlhDsa.PPC64LE.Blocks
