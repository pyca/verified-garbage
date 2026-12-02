module

import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Ed448.AArch64.ScalarLit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Ed448.AArch64.ScalarLit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Spec.Ed448.Contract
public import VerifiedGarbage.Proof.Ed448.AArch64.ScalarLoop
import VerifiedGarbage.Proof.Ed448.ScalarWords
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.Ed25519.AArch64.Mem
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Impl.Ed448.AArch64.Scalar
meta import VerifiedGarbage.Proof.Ed448.AArch64.ScalarLoop
meta import VerifiedGarbage.Proof.Ed448.ScalarWords
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.PlainSimp
meta import VerifiedGarbage.TCB.AArch64.Target
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Ed25519.AArch64.Mem
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Spec.Ed448.Contract
meta import VerifiedGarbage.Impl.Ed448.AArch64.Scalar

/-! ### `Ed448.AArch64.ScalarMulAddMain`, which this module and modules that import it used -/

section

/-! ### `Ed448.AArch64.ScalarMain`, which this module and modules that import it used -/

section

/-! ### `Ed448.AArch64.ScalarOperands`, which this module and modules that import it used -/

section

/-!
# Ed448 scalar multiply-add on AArch64: the operands

Each 57-byte input is copied to the working space as eight words, the top
one its last byte (`copy57_ok`), without reading past it; the values of
words in the working space are `mv`. The inputs are outside the working
space, so the copies leave them unchanged.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x word off Outside ofs contains_sc writeW_outside
  word_writeW_self)
open VG.Spec.Ed448 (L bytesAt decodeLE)

/-- The value of the `n` words at `base + o`, lowest first. -/
def mv (m : Mem) (base : Addr) : Nat → Nat → Nat
  | _, 0 => 0
  | o, n + 1 => (word m base o).toNat + 2 ^ 64 * mv m base (o + 8) n

/-- A byte of a region disjoint from the working space is beyond it. -/
theorem far {base p : Addr} {n : Nat} (hd : (⟨p, n⟩ : Region).Disjoint ⟨base, 8192⟩) {i : Nat}
    (hi : i < n) (hn : n ≤ 2 ^ 64) : 8192 ≤ ofs base (p + BitVec.ofNat 64 i) := by
  refine Nat.le_of_not_lt fun h => hd _ (Offset.contains_base p (d := i) (n := 1) (k := n)
    (by omega_arith) (by omega_arith)) ?_
  simp only [Region.Contains]; simp only [ofs] at h; omega_arith

/-- A word of a buffer disjoint from the working space, after writes inside it. -/
theorem readW_far {base p : Addr} {n o k d : Nat} {m m' : Mem} (h : Outside base o k m m')
    (hk : o + k ≤ 8192) (hd : (⟨p, n⟩ : Region).Disjoint ⟨base, 8192⟩) (hdn : d + 8 ≤ n)
    (hn : n ≤ 2 ^ 64) :
    m'.readW (p + BitVec.ofNat 64 d) 64 = m.readW (p + BitVec.ofNat 64 d) 64 :=
  (Mem.readW_congr fun i hi => (h _ (Or.inr (by
    rw [Offset.add_add]; have := far hd (i := d + i) (by omega_arith) hn; omega_arith))).symm).symm

/-- One word copied from `src + 8i` to `x4 + o + 8i`. -/
def copyPair (src : Reg) (o i : Nat) : List Instr :=
  [.ldr .x .x5 src (8 * i), .str .x .x5 .x4 (o + 8 * i)]

theorem copy57_eq (src : Reg) (o : Nat) : copy57 src o =
    (List.range 7).flatMap (copyPair src o) ++
      ([.ldrb .x5 src 56, .str .x .x5 .x4 (o + 56)] : List Instr) := rfl

/-- What a copy keeps: all registers but `x5`, the permissions and the stack pointer. -/
structure CopyKeeps (s t : State) : Prop where
  gpr : ∀ r, r ≠ .x5 → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem CopyKeeps.trans {s t u : State} (h : CopyKeeps s t) (k : CopyKeeps t u) : CopyKeeps s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp⟩

/-- The setting of a copy: the base of the working space in `x4`, the
source in `src`, outside it. -/
structure CopyPre (s : State) (base p : Addr) (src : Reg) (o : Nat) : Prop where
  x4 : s.gpr .x4 = base
  hsrc : s.gpr src = p
  src5 : src ≠ .x5
  src4 : src ≠ .x4
  wr : (⟨base, 8192⟩ : Region) ∈ s.wr
  rd : (⟨p, 57⟩ : Region) ∈ s.rd ++ s.wr
  disj : (⟨p, 57⟩ : Region).Disjoint ⟨base, 8192⟩
  o8 : o % 8 = 0
  olt : o + 64 ≤ 8192

theorem CopyPre.of_keeps {s t : State} {base p : Addr} {src : Reg} {o : Nat}
    (h : CopyPre s base p src o) (k : CopyKeeps s t) : CopyPre t base p src o :=
  ⟨(k.gpr _ (by decide)).trans h.x4, (k.gpr _ h.src5).trans h.hsrc, h.src5, h.src4, k.wr ▸ h.wr,
    by rw [k.rd, k.wr]; exact h.rd, h.disj, h.o8, h.olt⟩

theorem copyPair_ok {s : State} {base p : Addr} {src : Reg} {o : Nat} (h : CopyPre s base p src o)
    (i : Nat) (hi : i < 7) :
    WP isa (.block (copyPair src o i)) s fun t =>
      t.mem = s.mem.writeW (off base (o + 8 * i)) (s.mem.readW (p + BitVec.ofNat 64 (8 * i)) 64) ∧
      CopyKeeps s t := by
  rw [copyPair, WP.block_cons_iff]
  refine ⟨_, exec_ldr_x ⟨by omega_arith, by omega_arith⟩ (by
    rw [h.hsrc]; exact ⟨_, h.rd, Offset.contains_base p (by omega_arith) (by omega_arith)⟩), ?_⟩
  rw [WP.block_cons_iff]
  have hw : InRegions (s.write .x .x5 (s.mem.readW (s.gpr src + BitVec.ofNat 64 (8 * i)) 64)).wr
      ((s.write .x .x5 (s.mem.readW (s.gpr src + BitVec.ofNat 64 (8 * i)) 64)).gpr .x4 +
        BitVec.ofNat 64 (o + 8 * i)) 8 := by
    rw [RegUpd.wr_write, RegUpd.gpr_write_of_ne _ _ _ (by decide), h.x4]
    exact ⟨_, h.wr, contains_sc (by have := h.olt; omega_arith)⟩
  refine ⟨_, exec_str_x ⟨by have := h.o8; omega_arith, by have := h.olt; omega_arith⟩ hw, WP.block_nil ?_⟩
  refine ⟨?_, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ hr, rfl, rfl, rfl⟩⟩
  simp only [RegUpd.mem_write, RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne _ _ _
    (show Reg.x4 ≠ .x5 by decide), BitVec.setWidth_eq, h.x4, h.hsrc]

/-- The first `n` words copied. -/
theorem copyWords_ok {s : State} {base p : Addr} {src : Reg} {o : Nat} (h : CopyPre s base p src o) :
    ∀ n ≤ 7, WP isa (.block ((List.range n).flatMap (copyPair src o))) s fun t =>
      (∀ j < n, word t.mem base (o + 8 * j) = s.mem.readW (p + BitVec.ofNat 64 (8 * j)) 64) ∧
      Outside base o (8 * n) s.mem t.mem ∧ CopyKeeps s t
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _,
      ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (copyWords_ok h n (by omega_arith)) fun a ⟨wa, oa, ka⟩ => ?_
    have olt := h.olt
    refine WP.mono (copyPair_ok (h.of_keeps ka) n (by omega_arith)) fun t ⟨mt, kt⟩ => ?_
    have rp : a.mem.readW (p + BitVec.ofNat 64 (8 * n)) 64 =
        s.mem.readW (p + BitVec.ofNat 64 (8 * n)) 64 :=
      readW_far oa (by omega_arith) h.disj (by omega_arith) (by omega_arith)
    refine ⟨fun j hj => ?_, ?_, ka.trans kt⟩
    · rw [mt, rp]
      rcases Nat.lt_or_ge j n with hj' | hj'
      · rw [Ed25519.AArch64.word_writeW_sep _ _ _ (by omega_arith) (by omega_arith) (by omega_arith)]
        exact wa j hj'
      · obtain rfl : j = n := by omega_arith
        exact word_writeW_self _ _ _ _
    · rw [mt]
      exact oa.mono (Nat.le_refl _) (by omega_arith) |>.trans
        ((writeW_outside _ _ _ (by omega_arith)).mono (by omega_arith) (by omega_arith))

theorem mv8 (m : Mem) (base : Addr) (o : Nat) : mv m base o 8 =
    (word m base o).toNat + 2 ^ 64 * ((word m base (o + 8)).toNat + 2 ^ 64 *
    ((word m base (o + 16)).toNat + 2 ^ 64 * ((word m base (o + 24)).toNat + 2 ^ 64 *
    ((word m base (o + 32)).toNat + 2 ^ 64 * ((word m base (o + 40)).toNat + 2 ^ 64 *
    ((word m base (o + 48)).toNat + 2 ^ 64 * (word m base (o + 56)).toNat)))))) := by
  simp only [mv, Nat.add_assoc, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero]

theorem toNat_byte64 (b : Byte) :
    (BitVec.setWidth (8 * 8) ((b.setWidth 32).setWidth 64)).toNat = b.toNat := by
  simp only [BitVec.toNat_setWidth]
  have := b.isLt
  omega_arith

/-- A 57-byte input copied as eight words. -/
theorem copy57_ok {s : State} {base p : Addr} {src : Reg} {o : Nat} (h : CopyPre s base p src o) :
    WP isa (.block (copy57 src o)) s fun t =>
      mv t.mem base o 8 = decodeLE (bytesAt s.mem p 57) ∧ Outside base o 64 s.mem t.mem ∧
      CopyKeeps s t := by
  rw [copy57_eq, WP.block_append_iff]
  refine WP.mono (copyWords_ok h 7 (Nat.le_refl _)) fun a ⟨wa, oa, ka⟩ => ?_
  have ha := h.of_keeps ka
  have olt := h.olt
  have o8 := h.o8
  have hb : InRegions (a.rd ++ a.wr) (a.gpr src + BitVec.ofNat 64 56) 1 := by
    rw [ha.hsrc]; exact ⟨_, ha.rd, Offset.contains_base p (d := 56) (n := 1) (by omega_arith) (by omega_arith)⟩
  have hw : InRegions a.wr (a.gpr .x4 + BitVec.ofNat 64 (o + 56)) 8 := by
    rw [ha.x4]; exact ⟨_, ha.wr, contains_sc (by omega_arith)⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, addr, State.load, State.store, read_x,
    Size.bytes, show (56 : Nat) % 1 = 0 from rfl, show (56 : Nat) < 4096 * 1 from by decide, and_self,
    hb, show (o + 56) % 8 = 0 by omega_arith, show o + 56 < 4096 * 8 by omega_arith, hw,
    RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write,
    ite_true, ite_false, reduceCtorEq, Option.bind_some, Option.map_some, Option.some.injEq,
    exists_eq_left']
  rw [ha.x4, ha.hsrc, Ed25519.AArch64.write64_eq_writeW]
  refine ⟨?_, oa.mono (Nat.le_refl _) (by omega_arith) |>.trans
    ((writeW_outside _ _ _ (by omega_arith)).mono (by omega_arith) (by omega_arith)),
    ka.trans ⟨fun r hr => by simp only [RegUpd.gpr_write, hr, ite_false], rfl, rfl, rfl⟩⟩
  have byte : (a.mem.read (p + BitVec.ofNat 64 56) 1) = s.mem (p + BitVec.ofNat 64 56) := by
    rw [Ed25519.AArch64.read_byte]
    exact oa _ (Or.inr (by have := far h.disj (i := 56) (by omega_arith) (by omega_arith); omega_arith))
  rw [mv8, decode57]
  have w0 := wa 0 (by omega_arith); have w1 := wa 1 (by omega_arith); have w2 := wa 2 (by omega_arith)
  have w3 := wa 3 (by omega_arith); have w4 := wa 4 (by omega_arith); have w5 := wa 5 (by omega_arith)
  have w6 := wa 6 (by omega_arith)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul] at w0 w1 w2 w3 w4 w5 w6
  simp only [Ed25519.AArch64.word_writeW_self]
  rw [Ed25519.AArch64.word_writeW_sep _ _ _ (by omega_arith) (by omega_arith) (by omega_arith),
    Ed25519.AArch64.word_writeW_sep _ _ _ (by omega_arith) (by omega_arith) (by omega_arith),
    Ed25519.AArch64.word_writeW_sep _ _ _ (by omega_arith) (by omega_arith) (by omega_arith),
    Ed25519.AArch64.word_writeW_sep _ _ _ (by omega_arith) (by omega_arith) (by omega_arith),
    Ed25519.AArch64.word_writeW_sep _ _ _ (by omega_arith) (by omega_arith) (by omega_arith),
    Ed25519.AArch64.word_writeW_sep _ _ _ (by omega_arith) (by omega_arith) (by omega_arith),
    Ed25519.AArch64.word_writeW_sep _ _ _ (by omega_arith) (by omega_arith) (by omega_arith),
    w0, w1, w2, w3, w4, w5, w6, byte, toNat_byte64]

theorem Outside.mv_eq {base : Addr} {o k : Nat} {m m' : Mem} (h : Outside base o k m m') :
    ∀ (n d : Nat), (d + 8 * n ≤ o ∨ o + k ≤ d) → d + 8 * n < 2 ^ 64 → mv m' base d n = mv m base d n
  | 0, _, _, _ => rfl
  | n + 1, d, hd, hl => by
    show (word m' base d).toNat + 2 ^ 64 * mv m' base (d + 8) n =
      (word m base d).toNat + 2 ^ 64 * mv m base (d + 8) n
    rw [Outside.mv_eq h n (d + 8) (by omega_arith) (by omega_arith), h.word (by omega_arith) (by omega_arith)]

/-- The bytes of a buffer disjoint from the working space, after writes
inside it only. -/
theorem bytesAt_outside {m m' : Mem} {p base : Addr} {n o k : Nat} (h : Outside base o k m m')
    (hk : o + k ≤ 8192) (hd : (⟨p, n⟩ : Region).Disjoint ⟨base, 8192⟩) (hn : n ≤ 2 ^ 64) :
    bytesAt m' p n = bytesAt m p n := by
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  exact h _ (Or.inr (by have := far hd hi hn; omega_arith))

/-- The operands: `k` at `XK`, `r` at `ACC` and `s` at `YS`. -/
theorem operands_ok {s : State} {base : Addr} (hb : s.gpr .x4 = base)
    (hw : (⟨base, 8192⟩ : Region) ∈ s.wr)
    (hr : (⟨s.gpr .x1, 57⟩ : Region) ∈ s.rd ++ s.wr) (hk : (⟨s.gpr .x2, 57⟩ : Region) ∈ s.rd ++ s.wr)
    (hs : (⟨s.gpr .x3, 57⟩ : Region) ∈ s.rd ++ s.wr)
    (dr : (⟨s.gpr .x1, 57⟩ : Region).Disjoint ⟨base, 8192⟩)
    (dk : (⟨s.gpr .x2, 57⟩ : Region).Disjoint ⟨base, 8192⟩)
    (ds : (⟨s.gpr .x3, 57⟩ : Region).Disjoint ⟨base, 8192⟩) :
    WP isa (.block operands) s fun t =>
      mv t.mem base XK 8 = decodeLE (bytesAt s.mem (s.gpr .x2) 57) ∧
      mv t.mem base ACC 8 = decodeLE (bytesAt s.mem (s.gpr .x1) 57) ∧
      mv t.mem base YS 8 = decodeLE (bytesAt s.mem (s.gpr .x3) 57) ∧
      Outside base XK 320 s.mem t.mem ∧
      t.gpr .x2 = base ∧ (∀ r, r ∉ [Reg.x2, .x5] → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  simp only [operands, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (copy57_ok ⟨hb, rfl, by decide, by decide, hw, hk, dk, by decide, by decide⟩)
    fun a ⟨va, oa, ka⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (copy57_ok ⟨(ka.gpr _ (by decide)).trans hb, (ka.gpr _ (by decide)), by decide,
    by decide, ka.wr ▸ hw, by rw [ka.rd, ka.wr]; exact hr, dr, by decide, by decide⟩)
    fun b ⟨vb, ob, kb⟩ => ?_
  rw [WP.block_append_iff]
  have kab := ka.trans kb
  refine WP.mono (copy57_ok ⟨(kab.gpr _ (by decide)).trans hb, (kab.gpr _ (by decide)), by decide,
    by decide, kab.wr ▸ hw, by rw [kab.rd, kab.wr]; exact hs, ds, by decide, by decide⟩)
    fun c ⟨vc, oc, kc⟩ => ?_
  have kac := kab.trans kc
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    Impl.Ed25519.AArch64.mov, show (0 : Nat) < 4096 from by decide,
    RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write,
    ite_true, Option.some.injEq, exists_eq_left']
  have x4c : c.gpr .x4 = base := (kac.gpr _ (by decide)).trans hb
  rw [x4c]
  refine ⟨?_, ?_, ?_, ?_, by simp only [BitVec.add_zero, BitVec.setWidth_eq],
    fun r hr => ?_, kac.rd, kac.wr, by simp only [RegUpd.sp_write]; exact kac.sp⟩
  · rw [Outside.mv_eq oc 8 XK (by decide) (by decide),
      Outside.mv_eq ob 8 XK (by decide) (by decide), va]
  · rw [Outside.mv_eq oc 8 ACC (by decide) (by decide), vb,
      bytesAt_outside oa (by decide) dr (by decide)]
  · rw [vc, bytesAt_outside ob (by decide) ds (by decide),
      bytesAt_outside oa (by decide) ds (by decide)]
  · exact ((oa.mono (by decide) (by decide)).trans (ob.mono (by decide) (by decide))).trans
      (oc.mono (by decide) (by decide))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [hr.1, ite_false]
    exact kac.gpr r hr.2

end VG.Proof.Ed448.AArch64

end

end

/-! ### `Ed448.AArch64.ScalarIO`, which only this module used -/

section

/-! ### `Ed448.AArch64.MemWords`, which only this module used -/

section

/-!
# Ed448 on AArch64: words stored and loaded relative to a register

A list of `str` (`strs`) or `ldr` (`ldrs`) at offsets from one base
register, proven once by induction on the list: the stores write the words
in turn (`wrs`), each of which a later read finds if the offsets are
separate (`word_wrs`), and the loads read them.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x word off Outside ofs writeW_outside word_writeW_sep
  word_writeW_self)

/-- `str x_r, [b, #d]` for each `(r, d)`. -/
def strs (b : Reg) (ps : List (Reg × Nat)) : List Instr := ps.map fun p => .str .x p.1 b p.2

/-- `ldr x_r, [b, #d]` for each `(r, d)`. -/
def ldrs (b : Reg) (ps : List (Reg × Nat)) : List Instr := ps.map fun p => .ldr .x p.1 b p.2

/-- The registers' values `g` written in turn at their offsets from `base`. -/
def wrs (m : Mem) (base : Addr) (g : Reg → BitVec 64) : List (Reg × Nat) → Mem
  | [] => m
  | p :: ps => wrs (m.writeW (off base p.2) (g p.1)) base g ps

theorem strs_ok {base : Addr} (b : Reg) : ∀ (ps : List (Reg × Nat)) (s : State), s.gpr b = base →
    (∀ p ∈ ps, p.2 % 8 = 0 ∧ p.2 < 32768 ∧ InRegions s.wr (off base p.2) 8) →
    WP isa (.block (strs b ps)) s fun t => t = { s with mem := wrs s.mem base s.gpr ps }
  | [], s, _, _ => WP.block_nil rfl
  | p :: ps, s, hb, hw => by
    obtain ⟨h8, hl, hr⟩ := hw p List.mem_cons_self
    rw [strs, List.map_cons, WP.block_cons_iff]
    refine ⟨_, exec_str_x ⟨h8, hl⟩ (by rw [hb]; exact hr), ?_⟩
    rw [hb]
    exact WP.mono (strs_ok b ps _ hb fun q hq => hw q (List.mem_cons_of_mem _ hq)) fun t ht => ht

/-- Two words at offsets `d` and `e` do not overlap. -/
def Sep8 (d e : Nat) : Prop := d + 8 ≤ e ∨ e + 8 ≤ d

instance (d e : Nat) : Decidable (Sep8 d e) := inferInstanceAs (Decidable (_ ∨ _))

theorem word_wrs_of_sep (m : Mem) (base : Addr) (g : Reg → BitVec 64) :
    ∀ (ps : List (Reg × Nat)) {d : Nat}, (∀ p ∈ ps, Sep8 p.2 d ∧ p.2 + 8 ≤ 2 ^ 64) →
      d + 8 ≤ 2 ^ 64 → word (wrs m base g ps) base d = word m base d
  | [], _, _, _ => rfl
  | p :: ps, d, h, hd => by
    rw [wrs, word_wrs_of_sep _ base g ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) hd]
    obtain ⟨h1, h2⟩ := h p List.mem_cons_self
    exact word_writeW_sep m base _ h1.symm h2 hd

theorem word_wrs (m : Mem) (base : Addr) (g : Reg → BitVec 64) :
    ∀ (ps : List (Reg × Nat)), ps.Pairwise (fun p q => Sep8 p.2 q.2) →
      (∀ p ∈ ps, p.2 + 8 ≤ 2 ^ 64) → ∀ p ∈ ps, word (wrs m base g ps) base p.2 = g p.1
  | [], _, _, _, hp => nomatch hp
  | p :: ps, hs, hl, q, hq => by
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [wrs, word_wrs_of_sep _ base g ps (fun r hr => ⟨hs.1 r hr |>.symm, hl r
        (List.mem_cons_of_mem _ hr)⟩) (hl _ List.mem_cons_self)]
      exact word_writeW_self m base _ _
    · exact word_wrs _ base g ps hs.2 (fun r hr => hl r (List.mem_cons_of_mem _ hr)) q hq
where
  symm {a b : Nat} (h : Sep8 a b) : Sep8 b a := h.symm

theorem wrs_outside (m : Mem) (base : Addr) (g : Reg → BitVec 64) {o n : Nat} (hn : o + n < 2 ^ 64) :
    ∀ (ps : List (Reg × Nat)), (∀ p ∈ ps, o ≤ p.2 ∧ p.2 + 8 ≤ o + n) →
      Outside base o n m (wrs m base g ps)
  | [], _ => Outside.refl _ _ _ _
  | p :: ps, h => by
    obtain ⟨h1, h2⟩ := h p List.mem_cons_self
    exact ((writeW_outside m base (g p.1) (by omega_using [hn, h2])).mono h1 (by omega_using [h2])).trans
      (wrs_outside _ base g hn ps fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem wrs_frame {R : Region} {m : Mem} (base : Addr) (g : Reg → BitVec 64) :
    ∀ (ps : List (Reg × Nat)) (m' : Mem), Frame [R] m m' →
      (∀ p ∈ ps, R.Contains (off base p.2) 8) → Frame [R] m (wrs m' base g ps)
  | [], _, h, _ => h
  | p :: ps, _, h, hc => wrs_frame base g ps _
      (h.writeW (List.mem_singleton_self _) _ (hc p List.mem_cons_self))
      fun q hq => hc q (List.mem_cons_of_mem _ hq)

theorem ldrs_ok {base : Addr} (b : Reg) : ∀ (ps : List (Reg × Nat)) (s : State), s.gpr b = base →
    (∀ p ∈ ps, p.2 % 8 = 0 ∧ p.2 < 32768 ∧ InRegions (s.rd ++ s.wr) (off base p.2) 8 ∧ p.1 ≠ b) →
    (ps.map (·.1)).Nodup →
    WP isa (.block (ldrs b ps)) s fun t =>
      (∀ p ∈ ps, t.gpr p.1 = word s.mem base p.2) ∧ Keeps (ps.map (·.1)) s t
  | [], s, _, _, _ => WP.block_nil ⟨(fun _ h => nomatch h), Keeps.refl _ _⟩
  | p :: ps, s, hb, hw, hnd => by
    obtain ⟨h8, hl, hr, hpb⟩ := hw p List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [ldrs, List.map_cons, WP.block_cons_iff]
    refine ⟨_, exec_ldr_x ⟨h8, hl⟩ (by rw [hb]; exact hr), ?_⟩
    let s1 := s.write .x p.1 (s.mem.readW (s.gpr b + BitVec.ofNat 64 p.2) 64)
    have k1 : ∀ r, r ≠ p.1 → s1.gpr r = s.gpr r := fun r hr =>
      RegUpd.gpr_write_of_ne s .x _ hr
    refine WP.mono (ldrs_ok b ps s1 ((k1 b (Ne.symm hpb)).trans hb) (fun q hq => hw q
      (List.mem_cons_of_mem _ hq)) hnd.2) fun t ⟨ht, kt⟩ => ⟨fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · rw [kt.gpr _ hnd.1, RegUpd.gpr_write_self, BitVec.setWidth_eq, hb]
      · exact ht q hq
    · refine ⟨fun r hr => ?_, kt.mem, kt.rd, kt.wr, kt.sp⟩
      rw [List.map_cons, List.mem_cons, not_or] at hr
      rw [kt.gpr r hr.2, k1 r hr.1]

end VG.Proof.Ed448.AArch64

end

end


/-!
# Ed448 scalar arithmetic on AArch64: entry and exit

The callee-saved registers saved in the working space and restored, the
constants set up, the remainder of the top bytes of a 114-byte input, and
the remainder written out as 57 bytes.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x const64_ok word off Outside ofs contains_sc)
open VG.Spec.Ed448 (L bytesAt decodeLE)

/-! ## The callee-saved registers -/

/-- The callee-saved registers `g` in the working space at `base`. -/
def Saved (base : Addr) (g : Reg → BitVec 64) (m : Mem) : Prop :=
  ∀ p ∈ saved, word m base p.2 = g p.1

theorem saved_ok : ∀ p ∈ saved, p.2 % 8 = 0 ∧ p.2 + 8 ≤ 64 := by decide

theorem saved_sep : saved.Pairwise (fun p q => Sep8 p.2 q.2) := by decide

theorem saveRegs_ok {s : State} {base : Addr} (b : Reg) (hb : s.gpr b = base)
    (hw : (⟨base, 8192⟩ : Region) ∈ s.wr) :
    WP isa (.block (saveRegs b)) s fun t =>
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
      Outside base 0 64 s.mem t.mem ∧ Saved base s.gpr t.mem := by
  refine WP.mono (strs_ok b saved s hb fun p hp => ?_) fun t ht => ?_
  · obtain ⟨h8, hl⟩ := saved_ok p hp
    exact ⟨h8, by omega_using [hl], _, hw, contains_sc (by omega_using [hl])⟩
  · subst ht
    refine ⟨rfl, rfl, rfl, rfl,
      wrs_outside _ _ _ (by omega_using []) _ fun p hp => ⟨Nat.zero_le _, (saved_ok p hp).2⟩,
      fun p hp => word_wrs _ _ _ _ saved_sep (fun q hq => by have := (saved_ok q hq).2; omega_using [this]) p hp⟩

/-- The registers `saved` holds. -/
def savedRegs : List Reg := saved.map (·.1)

theorem restoreRegs_ok {s : State} {base : Addr} (hb : s.gpr .x2 = base)
    (hw : (⟨base, 8192⟩ : Region) ∈ s.wr) {g : Reg → BitVec 64} (hsv : Saved base g s.mem) :
    WP isa (.block restoreRegs) s fun t =>
      (∀ p ∈ saved, t.gpr p.1 = g p.1) ∧ Keeps savedRegs s t := by
  refine WP.mono (ldrs_ok .x2 saved s hb (fun p hp => ?_) (by decide)) fun t ⟨ht, kt⟩ =>
    ⟨fun p hp => (ht p hp).trans (hsv p hp), kt⟩
  obtain ⟨h8, hl⟩ := saved_ok p hp
  exact ⟨h8, by omega_using [hl], ⟨_, List.mem_append_right _ hw, contains_sc (by omega_using [hl])⟩,
    (by decide : ∀ p ∈ saved, p.1 ≠ .x2) p hp⟩

/-! ## The constants -/

theorem consts_ok (s : State) :
    WP isa (.block consts) s fun t => Consts t ∧ Keeps constRegs s t := by
  simp only [consts, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (const64_ok s C0 c0) fun a ⟨a0, ka⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (const64_ok a C1 c1) fun b ⟨b1, kb⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (const64_ok b C2 c2) fun c ⟨c2', kc⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (const64_ok c C3 c3) fun d ⟨d3, kd⟩ => ?_
  apply WP.of_runBlock
  simp only [KT, Z, runBlock_cons, runStep_some, runBlock_nil, exec,
    show 16 * 0 < Size.x.bits from by decide, show 16 * 3 < Size.x.bits from by decide,
    ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [C0, RegUpd.gpr_write, reduceCtorEq, ite_false]
    rw [kd.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact a0
  · simp only [C1, RegUpd.gpr_write, reduceCtorEq, ite_false]
    rw [kd.gpr _ (by decide), kc.gpr _ (by decide)]; exact b1
  · simp only [C2, RegUpd.gpr_write, reduceCtorEq, ite_false]
    rw [kd.gpr _ (by decide)]; exact c2'
  · simp only [C3, RegUpd.gpr_write, reduceCtorEq, ite_false]; exact d3
  · simp only [KT, RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false]; rfl
  · simp only [Z, RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false]; rfl
  · simp only [constRegs, C0, C1, C2, C3, KT, Z, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hr
    simp only [RegUpd.gpr_write, hr.2.2.2.2.1, hr.2.2.2.2.2, ite_false]
    rw [kd.gpr _ (by simp [C3, hr.2.2.2.1]), kc.gpr _ (by simp [C2, hr.2.2.1]),
      kb.gpr _ (by simp [C1, hr.2.1]), ka.gpr _ (by simp [C0, hr.1])]
  · exact kd.mem.trans (kc.mem.trans (kb.mem.trans ka.mem))
  · exact kd.rd.trans (kc.rd.trans (kb.rd.trans ka.rd))
  · exact kd.wr.trans (kc.wr.trans (kb.wr.trans ka.wr))
  · exact kd.sp.trans (kc.sp.trans (kb.sp.trans ka.sp))

/-! ## The top bytes -/

theorem toNat_byte (b : Byte) : ((b.setWidth 32).setWidth 64).toNat = b.toNat := by
  simp only [BitVec.toNat_setWidth]
  have := b.isLt
  omega_using []

theorem decode_two (m : Mem) (p : Addr) :
    decodeLE (bytesAt m p 2) = (m p).toNat + 256 * (m (p + 1)).toNat := by
  simp only [bytesAt, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, decodeLE, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
  rfl

/-- The remainder of the top two bytes of a 114-byte input. -/
theorem init114_ok (s : State)
    (h0 : InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 112) 1)
    (h1 : InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 113) 1) :
    WP isa (.block init114) s fun t =>
      rem t = decodeLE (bytesAt s.mem (s.gpr .x1 + BitVec.ofNat 64 112) 2) ∧
      t.gpr .x3 = BitVec.ofNat 64 112 ∧
      Keeps [.x3, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12] s t := by
  apply WP.of_runBlock
  simp only [init114, zeroHigh, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    runBlock_cons, runStep_some, runBlock_nil, exec, read_x, addr, State.load,
    show (112 : Nat) % 1 = 0 from rfl,
    show (112 : Nat) < 4096 * 1 from by decide, show (113 : Nat) < 4096 * 1 from by decide,
    and_self, h0, h1, show 8 < Size.x.bits from by decide, show 16 * 0 < Size.x.bits from by decide,
    RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write,
    ite_true, ite_false, reduceCtorEq, Option.bind_some, Option.map_some,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, rfl, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [decode_two, show s.gpr .x1 + BitVec.ofNat 64 112 + 1 = s.gpr .x1 + BitVec.ofNat 64 113 by
      rw [BitVec.add_assoc]; rfl]
    simp only [rem, rv, R, RegUpd.gpr_write, ite_true, ite_false, reduceCtorEq, BitVec.setWidth_eq]
    have b0 := (s.mem (s.gpr .x1 + BitVec.ofNat 64 112)).isLt
    have b1 := (s.mem (s.gpr .x1 + BitVec.ofNat 64 113)).isLt
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, toNat_byte, toNat_byte, Nat.shiftLeft_eq]
    have z : (BitVec.setWidth Size.x.bits (0 : BitVec 16) <<< (16 * 0)).toNat = 0 := by decide
    rw [Ed25519.AArch64.read_byte, Ed25519.AArch64.read_byte, z]
    omega_using []
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2, ite_false]

/-! ## The result -/

theorem readW_write_byte (m : Mem) (q : Addr) {d e : Nat} (h : d + 8 ≤ e) (he : e < 2 ^ 64)
    (v : BitVec (8 * 1)) :
    (m.write (q + BitVec.ofNat 64 e) 1 v).readW (q + BitVec.ofNat 64 d) 64 =
      m.readW (q + BitVec.ofNat 64 d) 64 := by
  simp only [Mem.readW]
  rw [Mem.read_write_sep (Offset.sep q (Or.inl h) (by omega_using [h, he]) (by omega_using [he])) (by decide)]

theorem write_byte_self (m : Mem) (a : Addr) (v : BitVec (8 * 1)) : m.write a 1 v a = v := by
  simp only [Mem.write, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_lt_one, ite_true, Nat.mul_zero]
  exact BitVec.extractLsb'_eq_self

theorem toNat_zero8 : (0 : BitVec (8 * 1)).toNat = 0 := rfl

theorem outWords_ok : ∀ p ∈ outWords, p.2 % 8 = 0 ∧ p.2 + 8 ≤ 56 := by decide

theorem outWords_sep : outWords.Pairwise (fun p q => Sep8 p.2 q.2) := by decide

/-- The zero byte at `q + 56`. -/
theorem zeroByte_ok {s : State} {q : Addr} (hq : s.gpr .x0 = q)
    (hb : InRegions s.wr (q + BitVec.ofNat 64 56) 1) :
    WP isa (.block [.movz .x .x12 0 0, .strb .x12 .x0 56]) s fun t =>
      t.mem = s.mem.write (q + BitVec.ofNat 64 56) 1 0 ∧ (∀ r, r ≠ .x12 → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, addr, State.store, State.read, hq,
    show 16 * 0 < Size.x.bits from by decide, show (56 : Nat) % 1 = 0 from rfl,
    show (56 : Nat) < 4096 * 1 from by decide, and_self, RegUpd.wr_write, RegUpd.gpr_write,
    RegUpd.mem_write, ite_true, ite_false, reduceCtorEq, hb, Option.bind_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨congrArg _ (by decide), fun r hr => by simp only [hr, ite_false], rfl, trivial, rfl⟩

/-- The remainder to the 57 bytes at `q`. -/
theorem outStore_ok {s : State} {q : Addr} (hq : s.gpr .x0 = q) (hw : (⟨q, 57⟩ : Region) ∈ s.wr) :
    WP isa (.block (outWords.map (fun p => .str .x p.1 .x0 p.2) ++
        ([.movz .x .x12 0 0, .strb .x12 .x0 56] : List Instr))) s fun t =>
      decodeLE (bytesAt t.mem q 57) = rem s ∧ Frame [⟨q, 57⟩] s.mem t.mem ∧
      (∀ r, r ≠ .x12 → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  rw [WP.block_append_iff]
  refine WP.mono (strs_ok .x0 outWords s hq fun p hp => ?_) fun a ha => ?_
  · obtain ⟨h8, hl⟩ := outWords_ok p hp
    exact ⟨h8, by omega_using [hl], _, hw, Offset.contains_base q (by omega_using [hl]) (by omega_using [hl])⟩
  subst ha
  have hb : InRegions s.wr (q + BitVec.ofNat 64 56) 1 :=
    ⟨_, hw, Offset.contains_base q (d := 56) (n := 1) (by omega_using []) (by omega_using [])⟩
  refine WP.mono (zeroByte_ok hq hb) fun t ⟨mt, gt, rdt, wrt, spt⟩ => ?_
  refine ⟨?_, ?_, gt, rdt, wrt, spt⟩
  · rw [mt, decode57]
    have hw' : ∀ p ∈ outWords, word (wrs s.mem q s.gpr outWords) q p.2 = s.gpr p.1 :=
      word_wrs _ _ _ _ outWords_sep fun p hp => by have := (outWords_ok p hp).2; omega_using [this]
    have w0 := hw' (.x5, 0) (by decide)
    have w1 := hw' (.x6, 8) (by decide)
    have w2 := hw' (.x7, 16) (by decide)
    have w3 := hw' (.x8, 24) (by decide)
    have w4 := hw' (.x9, 32) (by decide)
    have w5 := hw' (.x10, 40) (by decide)
    have w6 := hw' (.x11, 48) (by decide)
    simp (disch := decide) only [readW_write_byte, write_byte_self, w0, w1, w2, w3, w4, w5, w6,
      toNat_zero8, Nat.mul_zero, Nat.add_zero]
    rw [rem_eq]
  · rw [mt]
    exact (wrs_frame q s.gpr outWords s.mem (Frame.refl _ _) fun p hp =>
      Offset.contains_base q (by have := (outWords_ok p hp).2; omega_using [this])
        (by have := (outWords_ok p hp).2; omega_using [this])).write
      (List.mem_singleton_self _) _ (Offset.contains_base q (d := 56) (n := 1) (by omega_using []) (by omega_using []))

end VG.Proof.Ed448.AArch64

end

end


/-!
# Ed448 scalar reduction on AArch64: the whole function

The contract the proof is written against (`scalarReduceLocal`, stated for
AArch64), and the
correctness of `vg_ed448_scalar_reduce` against it: the working space is
written only where the callee-saved registers are saved, so the input is
read unchanged; they are restored before the result is written.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps word off Outside ofs contains_sc)
open VG.Spec.Ed448 (L bytesAt decodeLE)

/-- A buffer of `n` bytes is its own encoding. -/
theorem bytesAt_encode (m : Mem) (q : Addr) (n : Nat) :
    bytesAt m q n = Spec.Ed448.encodeLE n (decodeLE (bytesAt m q n)) := by
  rw [encodeLE_eq, decodeLE_eq, bytesAt_eq, Proof.X25519.leNum_bytesAt_read,
    ← Proof.X25519.bytesAt_leBytes]

/-- `vg_ed448_scalar_reduce(out = x0, wide = x1, scratch = x2)`. -/
def scalarReduceLocal : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .x1, 114⟩] ∧ s.wr = [⟨s.gpr .x0, 57⟩, ⟨s.gpr .x2, 8192⟩] ∧
    (⟨s.gpr .x1, 114⟩ : Region).Disjoint ⟨s.gpr .x2, 8192⟩
  post s t := bytesAt t.mem (s.gpr .x0) 57 = Spec.Ed448.scalarReduce (bytesAt s.mem (s.gpr .x1) 114)
  pub s t := s.sp = t.sp ∧ s.gpr .x0 = t.gpr .x0 ∧ s.gpr .x1 = t.gpr .x1 ∧ s.gpr .x2 = t.gpr .x2

/-- `finish`: the callee-saved registers restored, and the remainder written to the 57 bytes at `q`. -/
theorem finish_ok {s : State} {base q : Addr} (hb : s.gpr .x2 = base)
    (hw : (⟨base, 8192⟩ : Region) ∈ s.wr) {g : Reg → BitVec 64} (hsv : Saved base g s.mem)
    (hq : s.gpr .x0 = q) (hwo : (⟨q, 57⟩ : Region) ∈ s.wr) :
    WP isa (.block finish) s fun t =>
      bytesAt t.mem q 57 = Spec.Ed448.encodeLE 57 (rem s) ∧ (∀ p ∈ saved, t.gpr p.1 = g p.1) ∧
      (∀ r, r ∉ Reg.x12 :: savedRegs → t.gpr r = s.gpr r) ∧ t.sp = s.sp := by
  rw [finish, List.append_assoc, WP.block_append_iff]
  refine WP.mono (restoreRegs_ok hb hw hsv) fun a ⟨ra, ka⟩ => ?_
  have qa : a.gpr .x0 = q := (ka.gpr _ (by decide)).trans hq
  refine WP.mono (outStore_ok qa (ka.wr ▸ hwo)) fun t ⟨vt, _, gt, _, _, spt⟩ => ?_
  refine ⟨?_, fun p hp => (gt _ ((by decide : ∀ p ∈ saved, p.1 ≠ .x12) p hp)).trans (ra p hp),
    fun r hr => ?_, spt.trans ka.sp⟩
  · rw [bytesAt_encode, vt, show rem a = rem s from Keeps.rv_eq ka (by decide)]
  · simp only [List.mem_cons, not_or] at hr
    rw [gt r hr.1, ka.gpr r hr.2]

theorem scalarReduce_correct {s : State} (hs : scalarReduceLocal.pre s) :
    WP isa scalarReduce s fun t => abiPreserved s t ∧ scalarReduceLocal.post s t := by
  apply WP.withPreservedV (hc := by lit_decide)
  obtain ⟨hr, hw, hd⟩ := hs
  have hws : (⟨s.gpr .x2, 8192⟩ : Region) ∈ s.wr := by rw [hw]; simp
  have hwo : (⟨s.gpr .x0, 57⟩ : Region) ∈ s.wr := by rw [hw]; simp
  rw [scalarReduce]
  apply WP.seq
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (saveRegs_ok .x2 rfl hws) fun s₁ ⟨g₁, rd₁, wr₁, sp₁, o₁, sv₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (consts_ok s₁) fun s₂ ⟨c₂, k₂⟩ => ?_
  have x1₂ : s₂.gpr .x1 = s.gpr .x1 := (k₂.gpr _ (by decide)).trans (congrFun g₁ _)
  have rdw₂ : s₂.rd ++ s₂.wr = s.rd ++ s.wr := by rw [k₂.rd, k₂.wr, rd₁, wr₁]
  have inw : ∀ d n, d + n ≤ 114 → InRegions (s₂.rd ++ s₂.wr) (s₂.gpr .x1 + BitVec.ofNat 64 d) n :=
    fun d n h => ⟨⟨s.gpr .x1, 114⟩, by rw [rdw₂, hr]; simp,
      by rw [x1₂]; exact Offset.contains_base _ h (by omega_using [h])⟩
  refine WP.mono (init114_ok s₂ (inw 112 1 (by omega_using [])) (inw 113 1 (by omega_using [])))
    fun s₃ ⟨v₃, b₃, k₃⟩ => ?_
  have c₃ : Consts s₃ := c₂.of_keeps k₃ (by decide)
  have x1₃ : s₃.gpr .x1 = s.gpr .x1 := (k₃.gpr _ (by decide)).trans x1₂
  have m₃ : s₃.mem = s₁.mem := k₃.mem.trans k₂.mem
  apply WP.seq
  have hi : LoopInv 114 s₃ 14 s₃ := by
    refine ⟨by decide, by decide, b₃, ?_, Keeps.refl _ _⟩
    rw [v₃, k₃.mem, k₃.gpr .x1 (by decide)]
    simp only [Nat.reduceMul, Nat.reduceSub]
    have hlt := decodeLE_lt' (bytesAt s₂.mem (s₂.gpr .x1 + BitVec.ofNat 64 112) 2)
    rw [bytesAt_length] at hlt
    have : (256 : Nat) ^ 2 < L := by decide +kernel
    exact (Nat.mod_eq_of_lt (by omega_using [hlt, this])).symm
  refine WP.mono (scalarLoop_ok s₃ c₃ (by decide) hi fun k hk => by
      rw [k₃.rd, k₃.wr, ← x1₂.trans x1₃.symm]
      exact inw (8 * k) 8 (by omega_using [hk])) fun s₄ ⟨v₄, k₄⟩ => ?_
  have x2₄ : s₄.gpr .x2 = s.gpr .x2 := by
    rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), g₁]
  have x0₄ : s₄.gpr .x0 = s.gpr .x0 := by
    rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), g₁]
  have wr₄ : s₄.wr = s.wr := by rw [k₄.wr, k₃.wr, k₂.wr, wr₁]
  have sv₄ : Saved (s.gpr .x2) s.gpr s₄.mem := by rw [k₄.mem, m₃]; exact sv₁
  refine WP.mono (finish_ok x2₄ (wr₄ ▸ hws) sv₄ x0₄ (wr₄ ▸ hwo)) fun t ⟨bt, rt, gt, spt⟩ => ?_
  refine ⟨⟨fun r hpres => ?_, spt.trans (k₄.sp.trans (k₃.sp.trans (k₂.sp.trans sp₁)))⟩, ?_⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hpres
    rcases hpres with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rt (.x19, 0) (by decide)
    · exact rt (.x20, 8) (by decide)
    · exact rt (.x21, 16) (by decide)
    · exact rt (.x22, 24) (by decide)
    · exact rt (.x23, 32) (by decide)
    · exact rt (.x24, 40) (by decide)
    · exact rt (.x25, 48) (by decide)
    · exact rt (.x26, 56) (by decide)
    all_goals
      rw [gt _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), g₁]
  · show bytesAt t.mem (s.gpr .x0) 57 = Spec.Ed448.scalarReduce (bytesAt s.mem (s.gpr .x1) 114)
    rw [bt, v₄, x1₃, m₃, bytesAt_outside o₁ (by decide) hd (by decide)]
    rfl

end VG.Proof.Ed448.AArch64

end

end

/-! ### `Ed448.AArch64.ScalarColumns`, which only this module used -/

section

/-!
# Ed448 scalar multiply-add on AArch64: the product

A word of a row (`rowStep_ok`): the accumulator's word plus the product and the
carry, loaded from and stored to the working space; a row's eight
(`rowSteps_ok`), by induction on them; and the eight rows (`product_ok`), each
adding `s` times a word of `k` to the accumulator's words from its own on.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps read_x word off Outside ofs contains_sc writeW_outside
  word_writeW_self)

/-- The working space at `base`, in `x2`, its word `i` in `x1`, with zero in `x26`. -/
structure Wk (s : State) (base : Addr) (i : Nat) : Prop where
  x2 : s.gpr .x2 = base
  x1 : s.gpr .x1 = off base (8 * i)
  wr : (⟨base, 8192⟩ : Region) ∈ s.wr
  z : s.gpr .x26 = 0

/-- The registers a row's word changes. -/
def stepX : List Reg := [.x6, .x7, .x13, .x14, .x15]

/-- What a row's words keep but the memory. -/
structure RowKeeps (s t : State) : Prop where
  gpr : ∀ r, r ∉ stepX → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem RowKeeps.refl (s : State) : RowKeeps s s := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem RowKeeps.trans {s t u : State} (h : RowKeeps s t) (k : RowKeeps t u) : RowKeeps s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp⟩

theorem Wk.of_row {s t : State} {base : Addr} {i : Nat} (h : Wk s base i) (k : RowKeeps s t) : Wk t base i :=
  ⟨(k.gpr _ (by decide)).trans h.x2, (k.gpr _ (by decide)).trans h.x1, k.wr ▸ h.wr,
    (k.gpr _ (by decide)).trans h.z⟩

theorem umulh_eq (a b : BitVec 64) :
    (a * b).toNat + 2 ^ 64 * (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)).toNat =
      a.toNat * b.toNat := mul_halves a b

theorem row_off (base : Addr) (i d : Nat) : off base (8 * i) + BitVec.ofNat 64 d = off base (d + 8 * i) := by
  rw [off, off, Offset.add_add, Nat.add_comm]

/-- The arithmetic of a row's word. -/
theorem rowStep_val (a y w c : BitVec 64) :
    (a * y + c + BitVec.ofNat 64 false.toNat + w + BitVec.ofNat 64 false.toNat).toNat +
      2 ^ 64 * (BitVec.ofNat 64 (a.toNat * y.toNat / 2 ^ 64) + 0 +
          BitVec.ofNat 64 (decide (2 ^ 64 ≤ (a * y).toNat + c.toNat + false.toNat)).toNat + 0 +
        BitVec.ofNat 64 (decide (2 ^ 64 ≤ (a * y + c + BitVec.ofNat 64 false.toNat).toNat + w.toNat +
          false.toNat)).toNat).toNat =
      w.toNat + a.toNat * y.toNat + c.toNat := by
  have hp := umulh_eq a y
  have hle : a.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := a.isLt; omega_arith) (by have := y.isLt; omega_arith)
  generalize a * y = lo at hp ⊢
  generalize BitVec.ofNat 64 (a.toNat * y.toNat / 2 ^ 64) = hi at hp ⊢
  generalize a.toNat * y.toNat = P at hp hle ⊢
  have v0 := addWithCarry_val lo c false
  generalize decide (2 ^ 64 ≤ lo.toNat + c.toNat + false.toNat) = c0 at v0 ⊢
  generalize lo + c + BitVec.ofNat 64 false.toNat = l1 at v0 ⊢
  have v1 := addWithCarry_val l1 w false
  generalize decide (2 ^ 64 ≤ l1.toNat + w.toNat + false.toNat) = c1 at v1 ⊢
  generalize l1 + w + BitVec.ofNat 64 false.toNat = l2 at v1 ⊢
  have b0 := Bool.toNat_le c0
  have b1 := Bool.toNat_le c1
  have e : (hi + 0 + BitVec.ofNat 64 c0.toNat + 0 + BitVec.ofNat 64 c1.toNat).toNat =
      (hi.toNat + c0.toNat + c1.toNat) % 2 ^ 64 := by
    rw [show hi + 0 = hi from BitVec.add_zero _, BitVec.toNat_add,
      show ∀ q : BitVec 64, q + 0 = q from BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := c0.toNat) (by omega_arith), Nat.mod_eq_of_lt (a := c1.toNat) (by omega_arith), Nat.mod_add_mod]
  rw [e]
  simp only [Bool.toNat_false, Nat.add_zero] at v0 v1
  have h1 := lo.isLt; have h2 := c.isLt; have h3 := w.isLt; have h4 := hi.isLt; have h5 := l2.isLt
  rw [Nat.mod_eq_of_lt (by omega_arith)]
  omega_arith

/-- `rowStep j`. -/
theorem rowStep_ok {s : State} {base : Addr} {i j : Nat} (hs : Wk s base i) (hi : i < 8) (hj : j < 8) :
    WP isa (.block (rowStep j)) s fun t => ∃ v : BitVec 64,
      t.mem = s.mem.writeW (off base (ACC + 8 * i + 8 * j)) v ∧
      v.toNat + 2 ^ 64 * (t.gpr .x6).toNat = (word s.mem base (ACC + 8 * i + 8 * j)).toNat +
        (s.gpr .x12).toNat * (word s.mem base (YS + 8 * j)).toNat + (s.gpr .x6).toNat ∧
      RowKeeps s t := by
  have ea : off base (8 * i) + BitVec.ofNat 64 (ACC + 8 * j) = off base (ACC + 8 * i + 8 * j) := by
    rw [row_off]; exact congrArg (off base) (by omega_arith)
  have l1 : InRegions (s.rd ++ s.wr) (off base (YS + 8 * j)) 8 :=
    ⟨_, List.mem_append_right _ hs.wr, contains_sc (by simp only [YS]; omega_arith)⟩
  have l2 : InRegions (s.rd ++ s.wr) (off base (ACC + 8 * i + 8 * j)) 8 :=
    ⟨_, List.mem_append_right _ hs.wr, contains_sc (by simp only [ACC]; omega_arith)⟩
  have w2 : InRegions s.wr (off base (ACC + 8 * i + 8 * j)) 8 :=
    ⟨_, hs.wr, contains_sc (by simp only [ACC]; omega_arith)⟩
  have ew : ∀ d, word s.mem base d = s.mem.read (off base d) 8 := fun d => by
    simp only [word, off, Mem.readW, BitVec.setWidth_eq]
  apply WP.of_runBlock
  simp only [rowStep, Z, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, addr, State.load, State.store,
    Size.bytes, show (ACC + 8 * j) % 8 = 0 by simp only [ACC]; omega_arith,
    show ACC + 8 * j < 4096 * 8 by simp only [ACC]; omega_arith,
    show (YS + 8 * j) % 8 = 0 by simp only [YS]; omega_arith,
    show YS + 8 * j < 4096 * 8 by simp only [YS]; omega_arith, and_self, hs.x2, hs.x1, ea,
    show base + BitVec.ofNat 64 (YS + 8 * j) = off base (YS + 8 * j) from rfl, l1, l2, w2,
    RegUpd.gpr_write, RegUpd.gpr_addWithCarry, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write,
    RegUpd.mem_addWithCarry, RegUpd.rd_addWithCarry, RegUpd.wr_addWithCarry,
    RegUpd.c_addWithCarry, RegUpd.c_write, BitVec.setWidth_eq, hs.z,
    ite_true, ite_false, reduceCtorEq, Option.bind_some, Option.map_some, Option.some.injEq,
    exists_eq_left']
  refine ⟨_, Ed25519.AArch64.write64_eq_writeW _ _ _, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl⟩⟩
  · rw [ew, ew]; exact rowStep_val _ _ _ _
  · simp only [stepX, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, RegUpd.gpr_addWithCarry, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, ite_false]

theorem mv_succ_last (m : Mem) (base : Addr) :
    ∀ (o n : Nat), mv m base o (n + 1) = mv m base o n + 2 ^ (64 * n) * (word m base (o + 8 * n)).toNat
  | o, 0 => by simp [mv]
  | o, n + 1 => by
    rw [mv, mv_succ_last m base (o + 8) n, mv, pow64_succ,
      show o + 8 + 8 * n = o + 8 * (n + 1) by omega_arith]
    generalize 2 ^ (64 * n) = Q
    grind

/-- A row's first `n` words. -/
theorem rowSteps_ok {s : State} {base : Addr} {i : Nat} (hs : Wk s base i) (hi : i < 8) :
    ∀ n ≤ 8, WP isa (.block ((List.range n).flatMap rowStep)) s fun t =>
      mv t.mem base (ACC + 8 * i) n + 2 ^ (64 * n) * (t.gpr .x6).toNat =
        mv s.mem base (ACC + 8 * i) n + (s.gpr .x12).toNat * mv s.mem base YS n + (s.gpr .x6).toNat ∧
      Outside base (ACC + 8 * i) (8 * n) s.mem t.mem ∧ RowKeeps s t
  | 0, _ => WP.block_nil ⟨by simp only [mv, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.add_zero],
      Outside.refl _ _ _ _, RowKeeps.refl s⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (rowSteps_ok hs hi n (by omega_arith)) fun a ⟨ea, oa, ka⟩ => ?_
    refine WP.mono (rowStep_ok (hs.of_row ka) hi (j := n) (by omega_arith)) fun t ⟨v, mt, et, kt⟩ => ?_
    have ot : Outside base (ACC + 8 * i + 8 * n) 8 a.mem t.mem := by
      rw [mt]; exact writeW_outside _ _ _ (by simp only [ACC]; omega_arith)
    refine ⟨?_, (oa.mono (Nat.le_refl _) (by omega_arith)).trans (ot.mono (by omega_arith) (by omega_arith)), ka.trans kt⟩
    have w0 : word t.mem base (ACC + 8 * i + 8 * n) = v := by rw [mt]; exact word_writeW_self _ _ _ _
    rw [oa.word (by omega_arith) (by simp only [ACC]; omega_arith),
      oa.word (d := YS + 8 * n) (by simp only [ACC, YS]; omega_arith) (by simp only [YS]; omega_arith),
      ka.gpr .x12 (by decide)] at et
    rw [mv_succ_last, mv_succ_last, mv_succ_last, Outside.mv_eq ot n _ (by omega_arith) (by simp only [ACC]; omega_arith),
      w0, pow64_succ]
    generalize (word s.mem base (ACC + 8 * i + 8 * n)).toNat = W at et ⊢
    generalize (word s.mem base (YS + 8 * n)).toNat = Y at et ⊢
    generalize (2 : Nat) ^ (64 * n) = Q at ea ⊢
    generalize (2 : Nat) ^ 64 = B at et ⊢
    generalize mv a.mem base (ACC + 8 * i) n = M at ea ⊢
    generalize mv s.mem base (ACC + 8 * i) n = N at ea ⊢
    generalize mv s.mem base YS n = S at ea ⊢
    grind

/-- The words of two ranges side by side. -/
theorem mv_add (m : Mem) (base : Addr) (o a : Nat) :
    ∀ b, mv m base o (a + b) = mv m base o a + 2 ^ (64 * a) * mv m base (o + 8 * a) b
  | 0 => by rw [Nat.add_zero, mv, Nat.mul_zero, Nat.add_zero]
  | b + 1 => by
    rw [← Nat.add_assoc, mv_succ_last, mv_add m base o a b, mv_succ_last m base (o + 8 * a) b,
      show o + 8 * (a + b) = o + 8 * a + 8 * b by omega_arith, show 64 * (a + b) = 64 * a + 64 * b by omega_arith,
      Nat.pow_add, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

/-- What a row keeps. -/
def rowX : List Reg := [.x1, .x3, .x6, .x7, .x12, .x13, .x14, .x15]

theorem rowHead_ok {s : State} {base : Addr} {i : Nat} (hs : Wk s base i) (hi : i < 8) :
    WP isa (.block [.ldr .x .x12 .x1 XK, .movz .x .x6 0 0]) s fun t =>
      t.gpr .x12 = word s.mem base (XK + 8 * i) ∧ t.gpr .x6 = 0 ∧ Keeps [.x6, .x12] s t := by
  have l : InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 XK) 8 := by
    rw [hs.x1, row_off]
    exact ⟨_, List.mem_append_right _ hs.wr, contains_sc (by simp only [XK]; omega_arith)⟩
  rw [WP.block_cons_iff]
  refine ⟨_, exec_ldr_x ⟨by decide, by decide⟩ l, ?_⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits from by decide,
    ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, RegUpd.gpr_write_self _ _ _ _, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [RegUpd.gpr_write_of_ne _ _ _ (by decide), RegUpd.gpr_write_self, BitVec.setWidth_eq, hs.x1, row_off]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [RegUpd.gpr_write_of_ne _ _ _ hr.1, RegUpd.gpr_write_of_ne _ _ _ hr.2]

theorem rowTail_ok {s : State} {base : Addr} {i : Nat} (hs : Wk s base i) (hi : i < 8) :
    WP isa (.block [.str .x .x6 .x1 (ACC + 64), .addImm .x .x1 .x1 8, .subImm .x .x3 .x3 1]) s fun t =>
      t.mem = s.mem.writeW (off base (ACC + 8 * i + 64)) (s.gpr .x6) ∧ t.gpr .x1 = off base (8 * (i + 1)) ∧
      t.gpr .x3 = s.gpr .x3 - BitVec.ofNat 64 1 ∧ (∀ r, r ≠ .x1 → r ≠ .x3 → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  have ea : s.gpr .x1 + BitVec.ofNat 64 (ACC + 64) = off base (ACC + 8 * i + 64) := by
    rw [hs.x1, row_off]; exact congrArg (off base) (by omega_arith)
  have w : InRegions s.wr (s.gpr .x1 + BitVec.ofNat 64 (ACC + 64)) 8 := by
    rw [ea]; exact ⟨_, hs.wr, contains_sc (by simp only [ACC]; omega_arith)⟩
  rw [WP.block_cons_iff]
  refine ⟨_, exec_str_x ⟨by decide, by decide⟩ w, ?_⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, show (8 : Nat) < 4096 from by decide,
    show (1 : Nat) < 4096 from by decide, ite_true, RegUpd.gpr_write, BitVec.setWidth_eq, ite_false, reduceCtorEq,
    Option.some.injEq, exists_eq_left']
  refine ⟨by rw [← ea]; rfl, ?_, trivial, fun r h1 h3 => ?_, rfl, rfl, rfl⟩
  · rw [hs.x1, row_off]; exact congrArg (off base) (by omega_arith)
  · simp only [h1, h3, ite_false]

/-- Row `i`: the accumulator's nine words from word `i` on. -/
theorem row_ok {s : State} {base : Addr} {i : Nat} (hs : Wk s base i) (hi : i < 8) :
    WP isa (.block row) s fun t =>
      mv t.mem base (ACC + 8 * i) 9 = mv s.mem base (ACC + 8 * i) 8 +
        (word s.mem base (XK + 8 * i)).toNat * mv s.mem base YS 8 ∧
      Wk t base (i + 1) ∧ t.gpr .x3 = s.gpr .x3 - BitVec.ofNat 64 1 ∧
      Outside base (ACC + 8 * i) 72 s.mem t.mem ∧ (∀ r, r ∉ rowX → t.gpr r = s.gpr r) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  rw [row, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (rowHead_ok hs hi) fun a ⟨a12, a6, ka⟩ => ?_
  have ha : Wk a base i := ⟨(ka.gpr _ (by decide)).trans hs.x2, (ka.gpr _ (by decide)).trans hs.x1,
    ka.wr ▸ hs.wr, (ka.gpr _ (by decide)).trans hs.z⟩
  refine WP.mono (rowSteps_ok ha hi 8 (Nat.le_refl _)) fun b ⟨eb, ob, kb⟩ => ?_
  refine WP.mono (rowTail_ok (ha.of_row kb) hi) fun t ⟨mt, t1, t3, gt, rdt, wrt, spt⟩ => ?_
  have ot : Outside base (ACC + 8 * i + 64) 8 b.mem t.mem := by
    rw [mt]; exact writeW_outside _ _ _ (by simp only [ACC]; omega_arith)
  have w0 : word t.mem base (ACC + 8 * i + 64) = b.gpr .x6 := by rw [mt]; exact word_writeW_self _ _ _ _
  rw [a12, a6, ka.mem, show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero] at eb
  have rdw := kb.wr.trans ka.wr
  refine ⟨?_, ⟨?_, t1, ?_, ?_⟩, ?_, ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [mv_succ_last, Outside.mv_eq ot 8 _ (by omega_arith) (by simp only [ACC]; omega_arith), w0]
    exact eb
  · rw [gt _ (by decide) (by decide), kb.gpr _ (by decide)]; exact ha.x2
  · rw [wrt, rdw]; exact hs.wr
  · rw [gt _ (by decide) (by decide), kb.gpr _ (by decide)]; exact ha.z
  · rw [t3, kb.gpr _ (by decide), ka.gpr _ (by decide)]
  · rw [← ka.mem]
    exact (ob.mono (Nat.le_refl _) (by omega_arith)).trans (ot.mono (by omega_arith) (by omega_arith))
  · simp only [rowX, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [gt r hr.1 hr.2.1, kb.gpr r (by
      simp only [stepX, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩), ka.gpr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.2.2.1, hr.2.2.2.2.1⟩)]
  · rw [rdt, kb.rd, ka.rd]
  · rw [wrt, rdw]
  · rw [spt, kb.sp, ka.sp]

theorem rowExit : ∀ i < 8, (BitVec.ofNat 64 (8 - i) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (8 - (i + 1))) ∧
    (BitVec.ofNat 64 (8 - (i + 1)) != 0) = decide (i + 1 ≠ 8) := by decide

/-- The registers the product changes. -/
def prodX : List Reg := .x26 :: rowX

theorem prodHead_ok {s : State} {base : Addr} (hb : s.gpr .x2 = base) (hw : (⟨base, 8192⟩ : Region) ∈ s.wr) :
    WP isa (.block [.movz .x Z 0 0, Impl.Ed25519.AArch64.mov .x1 .x2, .movz .x .x3 8 0]) s fun t =>
      Wk t base 0 ∧ t.gpr .x3 = BitVec.ofNat 64 8 ∧ Keeps [.x26, .x1, .x3] s t := by
  apply WP.of_runBlock
  simp only [Z, Impl.Ed25519.AArch64.mov, runBlock_cons, runStep_some, runBlock_nil, exec, read_x,
    show 16 * 0 < Size.x.bits from by decide, show (0 : Nat) < 4096 from by decide, ite_true,
    Option.some.injEq, exists_eq_left']
  refine ⟨⟨?_, ?_, hw, ?_⟩, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false]; exact hb
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true, BitVec.setWidth_eq, hb]
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_false, ite_true]; rfl
  · simp only [RegUpd.gpr_write, ite_true]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

/-- What the rows below `i` leave. -/
structure ProdInv (s₀ : State) (base : Addr) (i : Nat) (t : State) : Prop where
  wk : Wk t base i
  x3 : t.gpr .x3 = BitVec.ofNat 64 (8 - i)
  val : mv t.mem base ACC (8 + i) = mv s₀.mem base ACC 8 + mv s₀.mem base XK i * mv s₀.mem base YS 8
  mem : Outside base ACC 128 s₀.mem t.mem
  gpr : ∀ r, r ∉ prodX → t.gpr r = s₀.gpr r
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  sp : t.sp = s₀.sp

theorem ProdInv.step {s₀ s t : State} {base : Addr} {i : Nat} (hi : i < 8) (h : ProdInv s₀ base i s)
    (ht : mv t.mem base (ACC + 8 * i) 9 = mv s.mem base (ACC + 8 * i) 8 +
        (word s.mem base (XK + 8 * i)).toNat * mv s.mem base YS 8)
    (wt : Wk t base (i + 1)) (t3 : t.gpr .x3 = s.gpr .x3 - BitVec.ofNat 64 1)
    (ot : Outside base (ACC + 8 * i) 72 s.mem t.mem) (gt : ∀ r, r ∉ rowX → t.gpr r = s.gpr r)
    (rdt : t.rd = s.rd) (wrt : t.wr = s.wr) (spt : t.sp = s.sp) : ProdInv s₀ base (i + 1) t := by
  refine ⟨wt, by rw [t3, h.x3]; exact (rowExit i hi).1, ?_, h.mem.trans (ot.mono (by omega_arith) (by omega_arith)),
    fun r hr => ?_, rdt.trans h.rd, wrt.trans h.wr, spt.trans h.sp⟩
  · rw [h.mem.word (d := XK + 8 * i) (by simp only [ACC, XK]; omega_arith) (by simp only [XK]; omega_arith),
      Outside.mv_eq h.mem 8 YS (by decide) (by decide)] at ht
    have e0 := h.val
    rw [Nat.add_comm 8 i, mv_add] at e0
    rw [show 8 + (i + 1) = i + 9 by omega_arith, mv_add, Outside.mv_eq ot i ACC (by omega_arith) (by simp only [ACC]; omega_arith), ht,
      mv_succ_last s₀.mem base XK i, Nat.mul_add, ← Nat.add_assoc, e0, Nat.add_mul, Nat.add_assoc, Nat.mul_assoc]
  · rw [gt r fun hm => hr (List.mem_cons_of_mem _ hm)]; exact h.gpr r hr

/-- `product`: `r + k s` into the sixteen words at `ACC`, from `r`, `k` and `s` at `ACC`, `XK` and
`YS`. -/
theorem product_ok {s : State} {base : Addr} (hb : s.gpr .x2 = base) (hw : (⟨base, 8192⟩ : Region) ∈ s.wr) :
    WP isa product s fun t =>
      mv t.mem base ACC 16 = mv s.mem base ACC 8 + mv s.mem base XK 8 * mv s.mem base YS 8 ∧
      (∀ r, r ∉ prodX → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      t.sp = s.sp ∧ Outside base ACC 128 s.mem t.mem := by
  rw [product]
  refine WP.seq (WP.mono (prodHead_ok hb hw) fun a ⟨wa, a3, ka⟩ => ?_)
  have h0 : ProdInv s base 0 a := ⟨wa, a3, by simp only [mv, Nat.zero_mul, Nat.add_zero, ka.mem],
    by rw [ka.mem]; exact Outside.refl _ _ _ _, fun r hr => ka.gpr r (fun hm => hr
      ((by decide : ∀ q ∈ [Reg.x26, .x1, .x3], q ∈ prodX) r hm)), ka.rd, ka.wr, ka.sp⟩
  refine WP.loop (M := isa) (fun n (t : State) => ∃ i, n = 8 - i ∧ i < 8 ∧ ProdInv s base i t) ?_ 8 a
    ⟨0, rfl, by decide, h0⟩
  rintro n t ⟨i, rfl, hi, h⟩
  refine WP.mono (row_ok h.wk hi) fun u ⟨eu, wu, u3, ou, gu, rdu, wru, spu⟩ => ?_
  have hu := h.step hi eu wu u3 ou gu rdu wru spu
  simp only [eval, read_x, hu.x3, (rowExit i hi).2]
  by_cases hn : i + 1 = 8
  · have hv := hu.val
    rw [hn] at hv
    exact .inl ⟨by simp only [hn, ne_eq, not_true_eq_false, decide_false], hv, hu.gpr, hu.rd, hu.wr, hu.sp, hu.mem⟩
  · exact .inr ⟨by simp only [ne_eq, hn, not_false_eq_true, decide_true], 8 - (i + 1), by omega_arith, i + 1, rfl,
      by omega_arith, hu⟩

/-- `8n` bytes at `base + o` are `n` words. -/
theorem decode_mv (m : Mem) (base : Addr) :
    ∀ (n o : Nat), Spec.Ed448.decodeLE (Spec.Ed448.bytesAt m (off base o) (8 * n)) = mv m base o n
  | 0, _ => rfl
  | n + 1, o => by
    have e := words_step m (off base o) (8 * (n + 1)) 0 (by omega_arith)
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add, Nat.mul_one, BitVec.add_zero] at e
    rw [e, show 8 * (n + 1) - 8 = 8 * n by omega_arith, show off base o + BitVec.ofNat 64 8 = off base (o + 8)
      from Offset.add_add base o 8, decode_mv m base n (o + 8), mv]

end VG.Proof.Ed448.AArch64

end

end


/-!
# Ed448 scalar multiply-add on AArch64: the whole function

`vg_ed448_scalar_mul_add` copies `k`, `r` and `s` to the working space,
forms `r + k s` in sixteen words, and reduces them with
the loop of `vg_ed448_scalar_reduce`, from a zero remainder. The working
space is written only where the callee-saved registers are saved, the
operands and the product, so the inputs are read unchanged and the saved
registers are restored.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Proof.Ed25519.AArch64 (Keeps word off Outside ofs contains_sc)
open VG.Spec.Ed448 (L bytesAt decodeLE)

/-- `vg_ed448_scalar_mul_add(out = x0, r = x1, k = x2, s = x3, scratch = x4)`. -/
def scalarMulAddLocal : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .x1, 57⟩, ⟨s.gpr .x2, 57⟩, ⟨s.gpr .x3, 57⟩] ∧
    s.wr = [⟨s.gpr .x0, 57⟩, ⟨s.gpr .x4, 8192⟩] ∧
    (⟨s.gpr .x1, 57⟩ : Region).Disjoint ⟨s.gpr .x4, 8192⟩ ∧
    (⟨s.gpr .x2, 57⟩ : Region).Disjoint ⟨s.gpr .x4, 8192⟩ ∧
    (⟨s.gpr .x3, 57⟩ : Region).Disjoint ⟨s.gpr .x4, 8192⟩
  post s t := bytesAt t.mem (s.gpr .x0) 57 = Spec.Ed448.scalarMulAdd (bytesAt s.mem (s.gpr .x1) 57)
    (bytesAt s.mem (s.gpr .x2) 57) (bytesAt s.mem (s.gpr .x3) 57)
  pub s t := s.sp = t.sp ∧ s.gpr .x0 = t.gpr .x0 ∧ s.gpr .x1 = t.gpr .x1 ∧ s.gpr .x2 = t.gpr .x2 ∧
    s.gpr .x3 = t.gpr .x3 ∧ s.gpr .x4 = t.gpr .x4

/-- The loop over the words at `ACC`, with a zero remainder. -/
theorem accInit_ok (s : State) :
    WP isa (.block accInit) s fun t =>
      t.gpr .x1 = s.gpr .x2 + BitVec.ofNat 64 ACC ∧ rem t = 0 ∧ t.gpr .x3 = BitVec.ofNat 64 128 ∧
      Keeps [.x1, .x3, .x5, .x6, .x7, .x8, .x9, .x10, .x11] s t := by
  apply WP.of_runBlock
  simp only [accInit, zeroHigh, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    runBlock_cons, runStep_some, runBlock_nil, exec, show ACC < 4096 from by decide,
    show 16 * 0 < Size.x.bits from by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, rfl, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false, BitVec.setWidth_eq,
      Ed25519.AArch64.read_x]
  · simp only [rem, rv, R, RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2, ite_false]

theorem pow256_57 : (256 : Nat) ^ 57 = 2 ^ 456 :=
  calc (256 : Nat) ^ 57 = (2 ^ 8) ^ 57 := rfl
    _ = 2 ^ (8 * 57) := (Nat.pow_mul 2 8 57).symm
    _ = 2 ^ 456 := by rw [show 8 * 57 = 456 from rfl]

/-- The registers `vg_ed448_scalar_mul_add` changes before it restores the
callee-saved ones. -/
def mulAddClob : List Reg :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
    .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26]

theorem clob_sub : ∀ r ∈ clob, r ∈ mulAddClob := by decide
theorem accInit_sub : ∀ r ∈ [Reg.x1, .x3, .x5, .x6, .x7, .x8, .x9, .x10, .x11], r ∈ mulAddClob := by
  decide
theorem consts_sub : ∀ r ∈ constRegs, r ∈ mulAddClob := by decide
theorem prodX_sub : ∀ r ∈ prodX, r ∈ mulAddClob := by decide
theorem operands_sub : ∀ r ∈ [Reg.x2, .x5], r ∈ mulAddClob := by decide

theorem decodeLE_lt456 (m : Mem) (p : Addr) : decodeLE (bytesAt m p 57) < 2 ^ 456 := by
  have h := decodeLE_lt' (bytesAt m p 57)
  rw [bytesAt_length, pow256_57] at h
  exact h

theorem scalarMulAdd_correct {s : State} (hs : scalarMulAddLocal.pre s) :
    WP isa scalarMulAdd s fun t => abiPreserved s t ∧ scalarMulAddLocal.post s t := by
  apply WP.withPreservedV (hc := by lit_decide)
  obtain ⟨hr, hw, dr, dk, ds⟩ := hs
  obtain ⟨base, hbase⟩ : ∃ b, s.gpr .x4 = b := ⟨_, rfl⟩
  rw [hbase] at hw dr dk ds
  have hws : (⟨base, 8192⟩ : Region) ∈ s.wr := by rw [hw]; simp
  have hwo : (⟨s.gpr .x0, 57⟩ : Region) ∈ s.wr := by rw [hw]; simp
  have hin : ∀ r ∈ [Reg.x1, .x2, .x3], (⟨s.gpr r, 57⟩ : Region) ∈ s.rd ++ s.wr := by
    intro r hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl <;> rw [hr] <;> simp
  rw [scalarMulAdd]
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (saveRegs_ok .x4 hbase hws) fun s₁ ⟨g₁, rd₁, wr₁, sp₁, o₁, sv₁⟩ => ?_
  have in₁ : ∀ r ∈ [Reg.x1, .x2, .x3], (⟨s₁.gpr r, 57⟩ : Region) ∈ s₁.rd ++ s₁.wr := by
    rw [g₁, rd₁, wr₁]; exact hin
  refine WP.mono (operands_ok (s := s₁) (base := base) (by rw [g₁]; exact hbase) (wr₁ ▸ hws)
    (in₁ _ (by decide)) (in₁ _ (by decide)) (in₁ _ (by decide)) (by rw [g₁]; exact dr)
    (by rw [g₁]; exact dk) (by rw [g₁]; exact ds))
    fun s₂ ⟨vk₂, vr₂, vs₂, o₂, x2₂, g₂, rd₂, wr₂, sp₂⟩ => ?_
  have ek : decodeLE (bytesAt s₁.mem (s₁.gpr .x2) 57) = decodeLE (bytesAt s.mem (s.gpr .x2) 57) := by
    rw [g₁, bytesAt_outside o₁ (by decide) dk (by decide)]
  have er : decodeLE (bytesAt s₁.mem (s₁.gpr .x1) 57) = decodeLE (bytesAt s.mem (s.gpr .x1) 57) := by
    rw [g₁, bytesAt_outside o₁ (by decide) dr (by decide)]
  have es : decodeLE (bytesAt s₁.mem (s₁.gpr .x3) 57) = decodeLE (bytesAt s.mem (s.gpr .x3) 57) := by
    rw [g₁, bytesAt_outside o₁ (by decide) ds (by decide)]
  rw [ek] at vk₂; rw [er] at vr₂; rw [es] at vs₂
  refine WP.seq (WP.mono (product_ok x2₂ (wr₂ ▸ wr₁ ▸ hws))
    fun s₃ ⟨v₃, g₃, rd₃, wr₃, sp₃, o₃⟩ => ?_)
  rw [vk₂, vr₂, vs₂] at v₃
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (consts_ok s₃) fun s₄ ⟨c₄, k₄⟩ => ?_
  refine WP.mono (accInit_ok s₄) fun s₅ ⟨x1₅, r₅, x3₅, k₅⟩ => ?_
  have c₅ : Consts s₅ := c₄.of_keeps k₅ (by decide)
  have x2₄ : s₄.gpr .x2 = base := (k₄.gpr _ (by decide)).trans ((g₃ _ (by decide)).trans x2₂)
  have m₅ : s₅.mem = s₃.mem := k₅.mem.trans k₄.mem
  have rdw₅ : s₅.rd ++ s₅.wr = s.rd ++ s.wr := by
    rw [k₅.rd, k₅.wr, k₄.rd, k₄.wr, rd₃, wr₃, rd₂, wr₂, rd₁, wr₁]
  apply WP.seq
  have hi : LoopInv 128 s₅ 16 s₅ := by
    refine ⟨by decide, by decide, x3₅, ?_, Keeps.refl _ _⟩
    rw [r₅]; rfl
  refine WP.mono (scalarLoop_ok s₅ c₅ (by decide) hi fun k hk => by
      rw [rdw₅, x1₅, x2₄, Offset.add_add]
      exact ⟨_, List.mem_append_right _ hws, contains_sc (by simp only [ACC]; omega_using [hk])⟩)
    fun s₆ ⟨v₆, k₆⟩ => ?_
  have x2₆ : s₆.gpr .x2 = base := by rw [k₆.gpr _ (by decide), k₅.gpr _ (by decide), x2₄]
  have g₆ : ∀ r, r ∉ mulAddClob → s₆.gpr r = s.gpr r := fun r hr' => by
    rw [k₆.gpr r fun h => hr' (clob_sub r h), k₅.gpr r fun h => hr' (accInit_sub r h),
      k₄.gpr r fun h => hr' (consts_sub r h), g₃ r fun h => hr' (prodX_sub r h),
      g₂ r fun h => hr' (operands_sub r h), g₁]
  have x0₆ : s₆.gpr .x0 = s.gpr .x0 := g₆ _ (by decide)
  have wr₆ : s₆.wr = s.wr := by rw [k₆.wr, k₅.wr, k₄.wr, wr₃, wr₂, wr₁]
  have sv₆ : Saved base s.gpr s₆.mem := by
    intro p hp
    have hl := (saved_ok p hp).2
    rw [k₆.mem, m₅, Ed25519.AArch64.Outside.word o₃ (by simp only [ACC]; omega_using [hl]) (by omega_using [hl]),
      Ed25519.AArch64.Outside.word o₂ (by simp only [XK]; omega_using [hl]) (by omega_using [hl])]
    exact sv₁ p hp
  refine WP.mono (finish_ok x2₆ (wr₆ ▸ hws) sv₆ x0₆ (wr₆ ▸ hwo)) fun t ⟨bt, rt, gt, spt⟩ => ?_
  refine ⟨⟨fun r hpres => ?_, spt.trans (k₆.sp.trans (k₅.sp.trans (k₄.sp.trans
    (sp₃.trans (sp₂.trans sp₁)))))⟩, ?_⟩
  · simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hpres
    rcases hpres with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rt (.x19, 0) (by decide)
    · exact rt (.x20, 8) (by decide)
    · exact rt (.x21, 16) (by decide)
    · exact rt (.x22, 24) (by decide)
    · exact rt (.x23, 32) (by decide)
    · exact rt (.x24, 40) (by decide)
    · exact rt (.x25, 48) (by decide)
    · exact rt (.x26, 56) (by decide)
    all_goals rw [gt _ (by decide), g₆ _ (by decide)]
  · show bytesAt t.mem (s.gpr .x0) 57 = Spec.Ed448.scalarMulAdd (bytesAt s.mem (s.gpr .x1) 57)
      (bytesAt s.mem (s.gpr .x2) 57) (bytesAt s.mem (s.gpr .x3) 57)
    rw [bt, v₆, x1₅, x2₄, m₅, show (128 : Nat) = 8 * 16 from rfl, decode_mv, v₃]
    rfl

end VG.Proof.Ed448.AArch64

end

end

/-!
# Ed448 scalar arithmetic on AArch64: `Verified`

Correctness includes the ABI. Taint analysis checks that secret input bytes
never determine branches or memory addresses: only the arguments, which
are public, do. A concrete witness proves the signature contract is
satisfiable.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448.AArch64

theorem scalarReduce_ok (s : State) (hs : scalarReduceLocal.pre s) :
    ∃ t s', Exec isa scalarReduce s t s' ∧ abiPreserved s s' ∧ scalarReduceLocal.post s s' :=
  scalarReduce_correct hs

theorem scalarReduce_ct :
    ConstantTime isa scalarReduceLocal.pre scalarReduceLocal.pub scalarReduce := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2]) ?_ (by taint_decide)
  intro s₁ s₂ _ _ ⟨hsp, h0, h1, h2⟩
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [h0, h1, h2]

theorem scalarMulAdd_ok (s : State) (hs : scalarMulAddLocal.pre s) :
    ∃ t s', Exec isa scalarMulAdd s t s' ∧ abiPreserved s s' ∧ scalarMulAddLocal.post s s' :=
  scalarMulAdd_correct hs

theorem scalarMulAdd_ct :
    ConstantTime isa scalarMulAddLocal.pre scalarMulAddLocal.pub scalarMulAdd := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4]) ?_
    (by taint_decide)
  intro s₁ s₂ _ _ ⟨hsp, h0, h1, h2, h3, h4⟩
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  exacts [h0, h1, h2, h3, h4]

end VG.Proof.Ed448.AArch64
