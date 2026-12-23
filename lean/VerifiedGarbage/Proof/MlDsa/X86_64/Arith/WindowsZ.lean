module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.WindowsZ
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.SmallBits
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay21
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.LazyNtt
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.WindowsZ
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-!
# ML-DSA on x86-64: `vg_mldsa_add_windows` with AVX-512

The code adds the windows in one pass over the 256 coefficients, in four
registers of 64 bytes, each 128-bit lane of which does what a register of the
SSE2 code does (`AddWindows`). After the sums, each lane's sixteen words are
spread to doublewords, and `vshufi32x4` gathers the lanes of each sixteen
consecutive coefficients (`trans_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.WindowsZ

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith VG.Impl.MlDsa.X86_64.Arith.WindowsZ
open VG.Impl.MlDsa.X86_64.Arith.Small (rA rE rO)
open VG.Proof.MlDsa.X86_64.Arith (ea_atD)
open VG.Proof.MlDsa.X86_64.Arith.ZDot (ZOnly setZ_ok lane_readW512)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (DUpd wp_zop upd_addd upd_subd upd_minud zload_ok zstore_ok)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (coeffAt_write512 pR_contains64)
open VG.Proof.MlDsa.X86_64.Arith.AddWindows (adK fA wA eA tau grp bia off T S word_mem split_word dword_words word_zero
  xor0 gs gs_ok off_le S_le G_le relCount PreN RW taintEx off_pub sat res)
open VG.Proof.MlKem.X86_64 (Keep XOnly ifp ifn GOnly add_ofNat_zero wp_countdown ofNat64_beq_zero writesIn writesOnly_of
  ofNat64_pred WP.keep gprPreserved_of Rel2 relInv relStart taintRel read_zero)
open VG.Spec.MlDsa (q)
open VG.Proof.MlDsa.Arith
open VG.Impl.MlKem.X86_64 (xb xmov)
open VG.Proof.MlDsa (coeffAt winSum winByte sumNat WindowsPre)

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- A lane-wise instruction. -/
theorem zb_ok (op : ZBinOp) (d a b : XReg)
    (k : ∀ s', (∀ l < 4, s'.zlane d l = op.sse.eval (s.zlane a l) (s.zlane b l)) ∧ ZOnly [d] s s' →
      WP isa (.block is) s' Q) :
    WP isa (.block (zb op d a b :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [zb, exec]; rfl,
    k _ (setZ_ok s d fun l => op.sse.eval (s.zlane a l) (s.zlane b l))⟩

/-- `vshufi32x4`. -/
theorem zsh_ok (d a b : XReg) (n : BitVec 8)
    (k : ∀ s', (∀ l < 4, s'.zlane d l = shuf4Lanes (s.zlane a) (s.zlane b) n l) ∧ ZOnly [d] s s' →
      WP isa (.block is) s' Q) :
    WP isa (.block (zsh d a b n :: is)) s Q :=
  WP.block_cons_iff.mpr ⟨_, by simp only [zsh, exec]; rfl, k _ (setZ_ok s d (shuf4Lanes (s.zlane a) (s.zlane b) n))⟩

/-- A load of 64 bytes. -/
theorem zld_ok {d : XReg} {m : MemOp} (hr : InRegions (s.rd ++ s.wr) (s.ea m) 64)
    (k : ∀ s', (∀ l < 4, s'.zlane d l = s.mem.readW (s.ea m + BitVec.ofNat 64 (16 * l)) 128) ∧ ZOnly [d] s s' →
      WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdqu32Load d m :: is)) s Q := by
  obtain ⟨a, b⟩ := setZ_ok s d fun l => (s.mem.readW (s.ea m) 512).extractLsb' (128 * l) 128
  exact WP.block_cons_iff.mpr ⟨_, by simp only [exec, State.load512, hr, ite_true, Option.map_some],
    k _ ⟨fun l hl => by rw [a l hl, lane_readW512 _ _ hl], b⟩⟩

theorem tab_length : tab.length = 40 := by decide

theorem tab_row : ∀ k < 5, ∀ l < 4, tab.getD (8 * k + 2 * l) 0 = tab.getD (8 * k) 0 ∧
    tab.getD (8 * k + 2 * l + 1) 0 = tab.getD (8 * k + 1) 0 := by decide

/-- The row `k` of the table, in every lane. -/
def tl (k : Nat) : BitVec 128 := tab.getD (8 * k + 1) 0 ++ tab.getD (8 * k) 0

theorem trow_ok {d : XReg} {k : Nat} (hk : k < 5) (hb : s.gpr .rax = s.syms tbl)
    (c : ∀ s', (∀ l < 4, s'.zlane d l = tl k) ∧ ZOnly [d] s s' ∧ s'.syms = s.syms → WP isa (.block is) s' Q) :
    WP isa (.block (trow d k :: is)) s Q := by
  have hn : (s.ea (at_ .rax (64 * k)) - s.gpr (at_ .rax (64 * k)).base).toNat = 64 * k := by
    rw [ea_atD, show (at_ .rax (64 * k)).base = .rax from rfl, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_using [hk])
  obtain ⟨a, b⟩ := setZ_ok s d fun l => tab.getD (64 * k / 8 + (2 * l + 1)) 0 ++ tab.getD (64 * k / 8 + 2 * l) 0
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [trow, exec, hn]
    rw [ifp ⟨hb, by omega_using [], by rw [tab_length]; omega_using [hk]⟩], c _ ⟨fun l hl => ?_, b, rfl⟩⟩
  rw [a l hl, show 64 * k / 8 = 8 * k by omega_using [], ← Nat.add_assoc, (tab_row k hk l hl).1,
    (tab_row k hk l hl).2]
  rfl

end

/-! ## Bytes, words and doublewords -/

/-- What `pshufb` puts in a byte, for a byte `c` of the selector. -/
def sel (a : BitVec 128) (c : BitVec 8) : BitVec 8 := if c.msb then 0 else byte a (c.extractLsb' 0 4).toNat

theorem byte_ofBytes (f : Nat → BitVec 8) {i : Nat} (hi : i < 16) : byte (ofBytes f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [byte, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and]
  exact getLsbD_ofBytes f hi hr

theorem word_bytes (x : BitVec 128) (i : Nat) : word x i = byte x (2 * i + 1) ++ byte x (2 * i) := by
  apply BitVec.eq_of_getLsbD_eq; intro m hm
  rw [getLsbD_word, decide_eq_true hm, Bool.true_and, BitVec.getLsbD_append]
  by_cases a : m < 8
  · rw [ifp a, byte, BitVec.getLsbD_extractLsb', decide_eq_true a, Bool.true_and]; congr 1; omega_arith
  · rw [ifn a, byte, BitVec.getLsbD_extractLsb', decide_eq_true (show m - 8 < 8 by omega_arith), Bool.true_and]
    congr 1; omega_arith

theorem word_pshufb (a m : BitVec 128) {w : Nat} (hw : w < 8) :
    word (XBinOp.eval .pshufb a m) w = sel a (byte m (2 * w + 1)) ++ sel a (byte m (2 * w)) := by
  rw [word_bytes, show XBinOp.eval .pshufb a m = ofBytes (fun i => sel a (byte m i)) from rfl,
    byte_ofBytes _ (by omega_using [hw]), byte_ofBytes _ (by omega_using [hw])]

theorem shr8 (x y : BitVec 8) : (x ++ y) >>> 8 = (0 : BitVec 8) ++ x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_append, ifn (by omega_using [])]
  by_cases h : i < 8
  · rw [ifp h]; congr 1; omega_using []
  · rw [ifn h]; simp only [BitVec.getLsbD_zero, BitVec.ofNat_eq_ofNat]; exact BitVec.getLsbD_of_ge x _ (by omega_using [h])

/-- The selector of the odd bytes, as words. -/
abbrev mOdd : BitVec 128 := tl 1

theorem mOdd_bytes : ∀ w < 8, (byte mOdd (2 * w + 1)).msb = true ∧ (byte mOdd (2 * w)).msb = false ∧
    ((byte mOdd (2 * w)).extractLsb' 0 4).toNat = 2 * w + 1 := by decide

theorem word_odd (a : BitVec 128) {w : Nat} (hw : w < 8) : word (XBinOp.eval .pshufb a mOdd) w = word a w >>> 8 := by
  obtain ⟨h1, h2, h3⟩ := mOdd_bytes w hw
  rw [word_pshufb _ _ hw, sel, sel, ifp h1, ifn (by simp [h2]), h3, word_bytes a w, shr8]

/-- The selectors of words 0 to 3 and 4 to 7, as doublewords. -/
abbrev mLo : BitVec 128 := tl 2
@[inherit_doc mLo] abbrev mHi : BitVec 128 := tl 3

/-- The bytes of a selector of word `o + j` as doubleword `j`. -/
def ZxOk (M : BitVec 128) (o : Nat) : Prop := ∀ j < 4,
  (byte M (2 * (2 * j))).msb = false ∧ ((byte M (2 * (2 * j))).extractLsb' 0 4).toNat = 2 * (o + j) ∧
  (byte M (2 * (2 * j) + 1)).msb = false ∧ ((byte M (2 * (2 * j) + 1)).extractLsb' 0 4).toNat = 2 * (o + j) + 1 ∧
  (byte M (2 * (2 * j + 1))).msb = true ∧ (byte M (2 * (2 * j + 1) + 1)).msb = true

theorem zx_lo : ZxOk mLo 0 := by unfold ZxOk; decide
theorem zx_hi : ZxOk mHi 4 := by unfold ZxOk; decide

theorem dword_zx {M : BitVec 128} {o : Nat} (h : ZxOk M o) (a : BitVec 128) {j : Nat} (hj : j < 4) :
    (dword (XBinOp.eval .pshufb a M) j).toNat = (word a (o + j)).toNat := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h j hj
  rw [dword_words _ hj, word_pshufb _ _ (by omega_using [hj]), word_pshufb _ _ (by omega_using [hj])]
  simp only [sel, h1, h3, h5, h6, Bool.false_eq_true, ite_false, ite_true, h2, h4]
  rw [word_bytes a (o + j)]
  simp

/-- The unsigned minimum. -/
def minu (x y : BitVec 32) : BitVec 32 := if x.ult y then x else y

theorem minu_toNat (x y : BitVec 32) : (minu x y).toNat = min x.toNat y.toNat := by
  unfold minu
  split
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq] at h; omega_using [h]
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq] at h; omega_using [h]

/-- What the code computes of a coefficient `a`, a sum `x` and the bias `b`. -/
theorem red_toNat {x a b Q : BitVec 32} (ha : a.toNat < q) (hx : x.toNat ≤ 4096) (hb : b.toNat ≤ 4096) (hQ : Q.toNat = q) :
    (minu (minu (x + a - b) (x + a - b + Q)) (minu (x + a - b) (x + a - b + Q) - Q)).toNat =
      (a.toNat + x.toNat + q - b.toNat) % q := by
  have e : (x + a - b).toNat = (x.toNat + a.toNat + 4294967296 - b.toNat) % 4294967296 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add]; rw [q_eq] at ha; omega_using [ha, hx, hb]
  generalize x + a - b = r at e ⊢
  rw [minu_toNat, minu_toNat, BitVec.toNat_sub, minu_toNat, BitVec.toNat_add, hQ, e]
  rw [q_eq] at ha ⊢
  simp only [Nat.reducePow]
  rw [Nat.add_comm a.toNat]
  have hv : x.toNat + a.toNat < 8384514 := by omega_using [ha, hx]
  generalize x.toNat + a.toNat = v at e hv ⊢
  generalize b.toNat = c at e hb ⊢
  by_cases hc : c ≤ v
  · have h1 : (v + 4294967296 - c) % 4294967296 = v - c := by omega_using [hc, hv]
    rw [h1, Nat.mod_eq_of_lt (show v - c + 8380417 < 4294967296 by omega_using [hv]),
      Nat.min_eq_left (show v - c ≤ v - c + 8380417 by omega_using [])]
    by_cases hq : 8380417 ≤ v - c
    · rw [show (4294967296 - 8380417 + (v - c)) % 4294967296 = v - c - 8380417 by omega_using [hq, hv],
        Nat.min_eq_right (show v - c - 8380417 ≤ v - c by omega_using [])]
      omega_using [hq, hv, hc]
    · rw [show (4294967296 - 8380417 + (v - c)) % 4294967296 = 4294967296 - 8380417 + (v - c) by omega_using [hq, hv],
        Nat.min_eq_left (show v - c ≤ 4294967296 - 8380417 + (v - c) by omega_using [])]
      omega_using [hq, hv, hc]
  · have h1 : (v + 4294967296 - c) % 4294967296 = 4294967296 - (c - v) := by omega_using [hc, hb]
    rw [h1, show (4294967296 - (c - v) + 8380417) % 4294967296 = 8380417 - (c - v) by omega_using [hc, hb],
      Nat.min_eq_right (show 8380417 - (c - v) ≤ 4294967296 - (c - v) by omega_using [hc, hb]),
      show (4294967296 - 8380417 + (8380417 - (c - v))) % 4294967296 = 4294967296 - (c - v) by omega_using [hc, hb],
      Nat.min_eq_left (show 8380417 - (c - v) ≤ 4294967296 - (c - v) by omega_using [hc, hb])]
    omega_using [hc, hb]

/-! ## The sums of the windows -/

/-- Code on general-purpose registers. -/
structure Gz (rs : List Reg) (s s' : State) : Prop where
  keep : Keep rs s s'
  mem : s'.mem = s.mem
  zlane : ∀ r l, s'.zlane r l = s.zlane r l

theorem Gz.of {rs : List Reg} {s s' : State} (h : GOnly rs s s') (hy : s'.ymmHi = s.ymmHi) (hz : s'.zmmHi = s.zmmHi) :
    Gz rs s s' :=
  ⟨h.keep, h.mem, fun r l => by simp only [State.zlane, State.lane]; rw [h.xmm, hy, hz]⟩

/-- `r ← 0` for each. -/
theorem zer_ok : ∀ (rs : List XReg) (s : State),
    WP isa (.block (zer rs)) s fun s' => (∀ r ∈ rs, ∀ l < 4, s'.zlane r l = 0) ∧ ZOnly rs s s'
  | [], s => WP.block_nil ⟨fun _ h => absurd h List.not_mem_nil, ZOnly.refl _ s⟩
  | r :: rs, s => zb_ok .vpxord r r r fun s1 ⟨h1, o1⟩ => WP.mono (zer_ok rs s1) fun s2 ⟨h2, o2⟩ =>
    ⟨fun x hx l hl => by
      by_cases e : x ∈ rs
      · exact h2 x e l hl
      · have : x = r := by simpa [e] using hx
        subst this
        rw [o2.lane x e l hl, h1 l hl]; exact xor0 _,
      o1.trans o2⟩

/-- The sums of register `k`, as words: the even coefficients in `rE k`, the odd in `rO k`. -/
def Wo (X : Nat → Nat) (k : Nat) (s : State) : Prop := ∀ l < 4, ∀ w < 8,
  (word (s.zlane (rE k) l) w).toNat = X (64 * k + (16 * l + 2 * w)) ∧
    (word (s.zlane (rO k) l) w).toNat = X (64 * k + (16 * l + 2 * w + 1))

/-- The sums of register `k`, as bytes. -/
def Ba (A : Nat → Nat) (k : Nat) (s : State) : Prop := ∀ l < 4, ∀ w < 8,
  (word (s.zlane (rA k) l) w).toNat = A (64 * k + (16 * l + 2 * w)) + 256 * A (64 * k + (16 * l + 2 * w + 1))

theorem Wo.keep {X : Nat → Nat} {k : Nat} {s s' : State} (h : Wo X k s)
    (hl : ∀ l < 4, s'.zlane (rE k) l = s.zlane (rE k) l ∧ s'.zlane (rO k) l = s.zlane (rO k) l) : Wo X k s' :=
  fun l hl' w hw => by rw [(hl l hl').1, (hl l hl').2]; exact h l hl' w hw

theorem Ba.keep {A : Nat → Nat} {k : Nat} {s s' : State} (h : Ba A k s) (hl : ∀ l < 4, s'.zlane (rA k) l = s.zlane (rA k) l) :
    Ba A k s' :=
  fun l hl' w hw => by rw [hl l hl']; exact h l hl' w hw

theorem rA_ne : ∀ k < 4, rA k ≠ .xmm13 ∧ ∀ j < k, rA k ∉ [XReg.xmm13, rA j] := by decide

/-- A window added to register `k`. -/
theorem wadd_ok {A B : Nat → Nat} {s : State} (hA : ∀ i < 256, A i + B i ≤ 255) {k : Nat} (hk : k < 4) (hb : Ba A k s)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .rax + BitVec.ofNat 64 (64 * k)) 64)
    (hB : ∀ i < 64, (s.mem (s.gpr .rax + BitVec.ofNat 64 (64 * k + i))).toNat = B (64 * k + i)) :
    WP isa (.block [.vmovdqu32Load .xmm13 (at_ .rax (64 * k)), zb .vpaddw (rA k) (rA k) .xmm13]) s fun s' =>
      Ba (fun i => A i + B i) k s' ∧ ZOnly [.xmm13, rA k] s s' := by
  refine zld_ok (by rw [ea_atD]; exact hr) fun s1 ⟨v1, o1⟩ => zb_ok .vpaddw _ _ _ fun s2 ⟨v2, o2⟩ =>
    WP.block_nil ⟨fun l hl w hw => ?_, o1.trans o2⟩
  have hi : 16 * l + 2 * w + 1 < 64 := by omega_using [hl, hw]
  have ha : ∀ i, s.gpr .rax + BitVec.ofNat 64 (64 * k) + BitVec.ofNat 64 (16 * l) + BitVec.ofNat 64 i =
      s.gpr .rax + BitVec.ofNat 64 (64 * k + (16 * l + i)) := fun i => by rw [Offset.add_add, Offset.add_add]
  rw [v2 l hl, show ZBinOp.vpaddw.sse = .paddw from rfl, word_paddw _ _ hw, BitVec.toNat_add,
    o1.lane (rA k) (by simpa using (rA_ne k hk).1) l hl, hb l hl w hw, v1 l hl, ea_atD, word_mem _ _ hw, ha, ha,
    hB _ (by omega_using [hi]), ← Nat.add_assoc (16 * l), hB _ hi]
  have h1 := hA (64 * k + (16 * l + 2 * w)) (by omega_using [hi, hk])
  have h2 := hA (64 * k + (16 * l + 2 * w + 1)) (by omega_using [hi, hk])
  dsimp only
  omega_using [h1, h2]

/-- A window added to the first `m` registers. -/
theorem wins_ok {A B : Nat → Nat} {s : State} (hA : ∀ i < 256, A i + B i ≤ 255) (hs : ∀ k < 4, Ba A k s)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .rax) 256)
    (hB : ∀ i < 256, (s.mem (s.gpr .rax + BitVec.ofNat 64 i)).toNat = B i) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fun k => [.vmovdqu32Load .xmm13 (at_ .rax (64 * k)), zb .vpaddw (rA k) (rA k) .xmm13]))
      s fun s' => (∀ k < m, Ba (fun i => A i + B i) k s') ∧ ZOnly ((List.range m).flatMap fun k => [.xmm13, rA k]) s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), ZOnly.refl _ s⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (wins_ok hA hs hr hB m (by omega_using [hm])) fun s1 ⟨h1, o1⟩ => ?_
    have hm4 : m < 4 := by omega_using [hm]
    have hn : rA m ∉ (List.range m).flatMap fun k => [XReg.xmm13, rA k] := fun hr => by
      obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
      exact (rA_ne m hm4).2 j (List.mem_range.mp hj) hr
    obtain ⟨r, hr', hc⟩ := hr
    refine WP.mono (wadd_ok hA hm4 ((hs m hm4).keep fun l hl => o1.lane _ hn l hl)
      ⟨r, by rw [o1.rd, o1.wr]; exact hr', by rw [o1.gpr]; exact VG.Proof.MlDsa.SmallBits.contains_off hc (by omega_using [hm4])⟩
      fun i hi => by rw [o1.mem, o1.gpr]; exact hB _ (by omega_using [hm4, hi])) fun s2 ⟨h2, o2⟩ =>
      ⟨fun k hk => ?_, o1.trans o2⟩
    by_cases e : k = m
    · subst e; exact h2
    · have hk' : k < m := by omega_using [hk, e]
      refine (h1 k hk').keep fun l hl => o2.lane _ (fun h => ?_) l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact (rA_ne k (by omega_using [hk', hm4])).1 h
      · exact (rA_ne m hm4).2 k hk' (by rw [← h]; simp)

/-- The code of the sums of bytes added to the sums of words, on each lane. -/
def flS (k : Nat) : List Instr :=
  [xmov .xmm13 (rA k), xb .pand .xmm13 .xmm12, xb .paddw (rE k) .xmm13, xb .pshufb (rA k) .xmm14, xb .paddw (rO k) (rA k)]

theorem lane_fl : ∀ k < 4, zlaneSseBlock (fl k) = some (flS k) := by decide +kernel

theorem word_ff : ∀ w < 8, word (tl 0) w = 0xff := by decide

theorem fl_sse {k : Nat} (hk : k < 4) {t : State} (hm : t.xmm .xmm12 = tl 0) (ho : t.xmm .xmm14 = mOdd) :
    WP isa (.block (flS k)) t fun t' => (∀ w < 8, word (t'.xmm (rE k)) w = word (t.xmm (rE k)) w + (word (t.xmm (rA k)) w &&& 0xff) ∧
      word (t'.xmm (rO k)) w = word (t.xmm (rO k)) w + (word (t.xmm (rA k)) w >>> 8)) ∧ XOnly [.xmm13, rE k, rA k, rO k] t t' := by
  rcases cases4 hk with rfl | rfl | rfl | rfl
  all_goals
    simp only [flS, rE, rO, rA, List.getD_cons_zero, List.getD_cons_succ, xmov, xb]
    vrun [eval_movdqa, hm, ho]
    refine ⟨fun w hw => ?_, by xonly⟩
    rw [word_paddw _ _ hw, word_paddw _ _ hw, word_pand, word_ff w hw, word_odd _ hw]
    exact ⟨rfl, rfl⟩

theorem fl_ne : ∀ k < 4, ∀ j < k, rA k ∉ [XReg.xmm13, rE j, rA j, rO j] ∧ rE k ∉ [XReg.xmm13, rE j, rA j, rO j] ∧
    rO k ∉ [XReg.xmm13, rE j, rA j, rO j] := by decide

theorem fl_ne' : ∀ k < 4, ∀ j < k, rE j ∉ [XReg.xmm13, rE k, rA k, rO k] ∧ rO j ∉ [XReg.xmm13, rE k, rA k, rO k] := by decide

theorem fl12 : ∀ k < 4, XReg.xmm12 ∉ [XReg.xmm13, rE k, rA k, rO k] ∧ XReg.xmm14 ∉ [XReg.xmm13, rE k, rA k, rO k] := by decide

/-- The masks of the sums. -/
def Cg (s : State) : Prop := ∀ l < 4, s.zlane .xmm12 l = tl 0 ∧ s.zlane .xmm14 l = mOdd

/-- The sums of bytes of the first `m` registers added to the sums of words. -/
theorem fls_ok {X A : Nat → Nat} {s : State} (hc : Cg s) (hA : ∀ i < 256, A i ≤ 255) (hX : ∀ i < 256, X i ≤ 4096)
    (hs : ∀ k < 4, Ba A k s) (hw : ∀ k < 4, Wo X k s) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fl)) s fun s' => (∀ k < m, Wo (fun i => X i + A i) k s') ∧
      ZOnly ((List.range m).flatMap fun k => [.xmm13, rE k, rA k, rO k]) s s'
  | 0, _ => WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), ZOnly.refl _ s⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (fls_ok hc hA hX hs hw m (by omega_using [hm])) fun s1 ⟨h1, o1⟩ => ?_
    have hm4 : m < 4 := by omega_using [hm]
    have hn : ∀ r, (∀ k < m, r ∉ [XReg.xmm13, rE k, rA k, rO k]) →
        r ∉ (List.range m).flatMap fun k => [XReg.xmm13, rE k, rA k, rO k] := fun r h hr => by
      obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp hr
      exact h k (List.mem_range.mp hk) hr
    refine WP.mono (ZDot.zlanes (lane_fl m hm4) fun l hl => fl_sse hm4 (by
      rw [State.zproj_xmm, o1.lane _ (hn _ fun k hk => (fl12 k (by omega_using [hk, hm4])).1) l hl, (hc l hl).1])
      (by rw [State.zproj_xmm, o1.lane _ (hn _ fun k hk => (fl12 k (by omega_using [hk, hm4])).2) l hl, (hc l hl).2]))
      fun s2 ⟨A2, o2⟩ => ⟨fun k hk => ?_, o1.trans o2⟩
    by_cases e : k = m
    · subst e
      intro l hl w hw'
      have hi : 16 * l + 2 * w + 1 < 64 := by omega_using [hl, hw']
      obtain ⟨e1, e2⟩ := A2 l hl w hw'
      simp only [State.zproj_xmm] at e1 e2
      have i0 : 64 * k + (16 * l + 2 * w) < 256 := by omega_using [hi, hm4]
      have i1 : 64 * k + (16 * l + 2 * w + 1) < 256 := by omega_using [hi, hm4]
      obtain ⟨s1', s2'⟩ := split_word (hA _ i0) (hA _ i1) (hs k hm4 l hl w hw')
      obtain ⟨x1, x2⟩ := hw k hm4 l hl w hw'
      rw [e1, e2, o1.lane _ (hn _ fun j hj => (fl_ne k hm4 j hj).1) l hl, o1.lane _ (hn _ fun j hj => (fl_ne k hm4 j hj).2.1) l hl,
        o1.lane _ (hn _ fun j hj => (fl_ne k hm4 j hj).2.2) l hl, BitVec.toNat_add, BitVec.toNat_add, s1', s2', x1, x2]
      have a0 := hA _ i0; have a1 := hA _ i1; have y0 := hX _ i0; have y1 := hX _ i1
      exact ⟨Nat.mod_eq_of_lt (by omega_using [a0, y0]), Nat.mod_eq_of_lt (by omega_using [a1, y1])⟩
    · have hk' : k < m := by omega_using [hk, e]
      intro l hl w hw'
      rw [o2.lane _ (fl_ne' m hm4 k hk').1 l hl, o2.lane _ (fl_ne' m hm4 k hk').2 l hl]
      exact h1 k hk' l hl w hw'

/-! ## The loops -/

section
variable (σ : State)

/-- What holds while the windows are added. -/
structure Env (s : State) : Prop where
  rdi : s.gpr .rdi = fA σ
  rdx : s.gpr .rdx = eA σ
  rcx : s.gpr .rcx = σ.gpr .rcx
  r8 : s.gpr .r8 = σ.gpr .r8
  r9 : s.gpr .r9 = σ.gpr .r9
  mem : s.mem = σ.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  cg : Cg s

/-- After the first `n` windows. -/
structure Gr (n : Nat) (s : State) : Prop where
  env : Env σ s
  r10 : s.gpr .r10 = BitVec.ofNat 64 (tau σ - n)
  rsi : s.gpr .rsi = coeffAddr (wA σ) n
  sums : ∀ k < 4, Wo (S σ n) k s

/-- After `m` windows of the group of `g` windows from the `n`th. -/
structure Wi (n g m : Nat) (s : State) : Prop where
  env : Env σ s
  r10 : s.gpr .r10 = BitVec.ofNat 64 (tau σ - (n + g))
  rsi : s.gpr .rsi = coeffAddr (wA σ) (n + m)
  sums : ∀ k < 4, Wo (S σ n) k s
  bytes : ∀ k < 4, Ba (fun j => sumNat (fun i => T σ (n + i) j) m) k s

end

variable {σ : State}

theorem Env.z {s s' : State} (h : Env σ s) {rs : List XReg} (o : ZOnly rs s s') (hr : XReg.xmm12 ∉ rs ∧ XReg.xmm14 ∉ rs) :
    Env σ s' :=
  ⟨by rw [o.gpr, h.rdi], by rw [o.gpr, h.rdx], by rw [o.gpr, h.rcx], by rw [o.gpr, h.r8], by rw [o.gpr, h.r9],
    by rw [o.mem, h.mem], by rw [o.rd, h.rd], by rw [o.wr, h.wr],
    fun l hl => by rw [o.lane _ hr.1 l hl, o.lane _ hr.2 l hl]; exact h.cg l hl⟩

theorem Env.g {s s' : State} (h : Env σ s) {rs : List Reg} (o : Gz rs s s') (hr : ∀ r ∈ [Reg.rdi, .rdx, .rcx, .r8, .r9], r ∉ rs) :
    Env σ s' :=
  ⟨by rw [o.keep.gpr (hr _ (by simp)), h.rdi], by rw [o.keep.gpr (hr _ (by simp)), h.rdx],
    by rw [o.keep.gpr (hr _ (by simp)), h.rcx], by rw [o.keep.gpr (hr _ (by simp)), h.r8], by rw [o.keep.gpr (hr _ (by simp)), h.r9],
    by rw [o.mem, h.mem], by rw [o.keep.2.1, h.rd], by rw [o.keep.2.2, h.wr],
    fun l hl => by rw [o.zlane, o.zlane]; exact h.cg l hl⟩

theorem sub1_ok (r : Reg) (s : State) : WP isa (.block [.alu .sub r (.imm 1)]) s fun s' =>
    Gz [r] s s' ∧ s'.gpr r = s.gpr r - 1 ∧ s'.zf = some (s.gpr r - 1 == 0) := by
  vrund
  exact Gz.of (by gonlyd) rfl rfl

section
variable (hp : adK.pre σ)
include hp

/-- The load of an offset. -/
theorem winA_ok {i : Nat} (hi : i < tau σ) {s : State} (h : Env σ s) (hs : s.gpr .rsi = coeffAddr (wA σ) i) :
    WP isa (.block [.mov32 .rax (.mem (at_ .rsi 0)), .alu .add .rsi (.imm 4), .alu .add .rax (.reg .rdx)]) s fun s' =>
      s'.gpr .rax = eA σ + BitVec.ofNat 64 (off σ i) ∧ s'.gpr .rsi = coeffAddr (wA σ) (i + 1) ∧ Gz [.rax, .rsi] s s' := by
  have h61 : tau σ ≤ 61 := hp.2.2.2.2.2.tau61
  have hr : InRegions (s.rd ++ s.wr) (coeffAddr (wA σ) i) 4 := ⟨⟨wA σ, 244⟩, by rw [h.rd, hp.1]; simp,
    Offset.contains_base (wA σ) (d := 4 * i) (n := 4) (k := 244) (by omega_using [hi, h61]) (by omega_using [hi, h61])⟩
  have e4 : coeffAddr (wA σ) i + 4 = coeffAddr (wA σ) (i + 1) := coeffAddr_add (wA σ) i 1
  vrund [hs, hr, show BitVec.signExtend 64 (4 : BitVec 32) = 4 from rfl]
  refine ⟨?_, ?_, ⟨⟨fun r hr => ?_, rfl, rfl⟩, rfl, fun _ _ => rfl⟩⟩
  · rw [h.mem, ← coeffAt_eq, h.rdx, BitVec.add_comm,
      show BitVec.setWidth 64 (coeffAt σ.mem (wA σ) i) = BitVec.ofNat 64 (off σ i) from (BitVec.ofNat_toNat ..).symm]
  · exact e4
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]

omit hp in
theorem rA_regs : (XReg.xmm12 ∉ (List.range 4).flatMap fun k => [XReg.xmm13, rA k]) ∧
    (XReg.xmm14 ∉ (List.range 4).flatMap fun k => [XReg.xmm13, rA k]) ∧
    ∀ k < 4, rE k ∉ ((List.range 4).flatMap fun k => [XReg.xmm13, rA k]) ∧ rO k ∉ (List.range 4).flatMap fun k => [XReg.xmm13, rA k] := by
  decide

/-- A window added. -/
theorem win_ok {n g m : Nat} (hm : m < g) (hn : n + g ≤ tau σ) (hg : g ≤ grp σ) {s : State} (h : Wi σ n g m s) :
    WP isa win s fun s' => Wi σ n g (m + 1) s' ∧ s'.gpr .r11 = s.gpr .r11 - 1 ∧ s'.zf = some (s.gpr .r11 - 1 == 0) := by
  have hi : n + m < tau σ := by omega_using [hm, hn]
  have ho := off_le hp hi
  refine WP.seq (WP.mono (winA_ok hp hi h.env h.rsi) fun s1 ⟨a1, b1, g1⟩ => ?_)
  have e1 := h.env.g g1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (wins_ok (A := fun j => sumNat (fun i => T σ (n + i) j) m) (B := T σ (n + m))
    (fun j hj => G_le hp (n := n) (g := m + 1) (by omega_using [hm, hn]) (by omega_using [hm, hg]) j hj)
    (fun k hk => (h.bytes k hk).keep fun l _ => g1.zlane _ l) ?_ ?_ 4 (Nat.le_refl 4)) fun s2 ⟨h2, o2⟩ => ?_
  · refine ⟨⟨eA σ, 768⟩, by rw [e1.rd, hp.1]; simp, ?_⟩
    rw [a1]
    exact Offset.contains_base (eA σ) (by omega_using [ho]) (by omega_using [ho])
  · intro i hi'
    rw [a1, Offset.add_add, e1.mem]
    rfl
  · refine WP.mono (sub1_ok .r11 s2) fun s3 ⟨g3, r3, z3⟩ => ?_
    have e11 : s2.gpr .r11 = s.gpr .r11 := by rw [o2.gpr, g1.keep.gpr (by decide)]
    refine ⟨⟨(e1.z o2 ⟨rA_regs.1, rA_regs.2.1⟩).g g3 (by decide), ?_, ?_, fun k hk => ?_,
      fun k hk => (h2 k hk).keep fun l _ => g3.zlane _ l⟩, by rw [r3, e11], by rw [z3, e11]⟩
    · rw [g3.keep.gpr (by decide), o2.gpr, g1.keep.gpr (by decide), h.r10]
    · rw [g3.keep.gpr (by decide), o2.gpr, b1]; rfl
    · refine (h.sums k hk).keep fun l hl => ?_
      rw [g3.zlane, g3.zlane, o2.lane _ (rA_regs.2.2 k hk).1 l hl, o2.lane _ (rA_regs.2.2 k hk).2 l hl, g1.zlane, g1.zlane]
      exact ⟨rfl, rfl⟩

theorem count_ok {n : Nat} (hn : n < tau σ) {s : State} (h : Gr σ n s) :
    WP isa count s fun s' => Wi σ n (gs σ n) 0 s' ∧ s'.gpr .r11 = BitVec.ofNat 64 (gs σ n) := by
  have ht64 : tau σ ≤ 61 := hp.2.2.2.2.2.tau61
  have hgs := gs_ok hp hn
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (zer_ok [.xmm0, .xmm1, .xmm2, .xmm3] s) fun s1 ⟨b1, o1⟩ => ?_
  have e1 := h.env.z o1 (by decide)
  have x1 : s1.gpr .r10 = BitVec.ofNat 64 (tau σ - n) := by rw [o1.gpr, h.r10]
  have x8 : s1.gpr .r8 = BitVec.ofNat 64 (grp σ) := by rw [e1.r8, grp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine WP.mono (Q := fun (s2 : State) => Gz [.r11] s1 s2 ∧ s2.gpr .r11 = s1.gpr .r8 ∧ s2.cf = some (decide (tau σ - n < grp σ)))
    (by
      vrund
      refine ⟨Gz.of (by gonlyd) rfl rfl, ?_⟩
      rw [x1, e1.r8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [ht64])])
    fun s2 ⟨g2, r2, c2⟩ => ?_
  refine WP.seq (WP.mono (Q := fun (s3 : State) => Gz [.r11] s2 s3 ∧ s3.gpr .r11 = BitVec.ofNat 64 (gs σ n))
    (WP.ite (M := isa) (decide (tau σ - n < grp σ)) c2 (fun hc => ?_) fun hc => ?_) fun s3 ⟨g3, r3⟩ => ?_)
  · vrund
    refine ⟨Gz.of (by gonlyd) rfl rfl, ?_⟩
    rw [g2.keep.gpr (by decide), x1, gs, Nat.min_eq_right (Nat.le_of_lt (of_decide_eq_true hc))]
  · refine WP.block_nil ⟨⟨⟨fun _ _ => rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩, ?_⟩
    rw [r2, x8, gs, Nat.min_eq_left (Nat.le_of_not_lt (of_decide_eq_false hc))]
  refine WP.mono (Q := fun (s4 : State) => Gz [.r10] s3 s4 ∧ s4.gpr .r10 = s3.gpr .r10 - s3.gpr .r11)
    (by vrund; exact Gz.of (by gonlyd) rfl rfl) fun s4 ⟨g4, r4⟩ => ?_
  have e4 := (e1.g g2 (by decide)).g g3 (by decide) |>.g g4 (by decide)
  have hl : ∀ r l, s4.zlane r l = s1.zlane r l := fun r l => by rw [g4.zlane, g3.zlane, g2.zlane]
  refine ⟨⟨e4, ?_, ?_, fun k hk => ?_, fun k hk l hl' w hw => ?_⟩, by rw [g4.keep.gpr (by decide), r3]⟩
  · rw [r4, r3, g3.keep.gpr (by decide), g2.keep.gpr (by decide), x1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [ht64, hgs]
  · rw [g4.keep.gpr (by decide), g3.keep.gpr (by decide), g2.keep.gpr (by decide), o1.gpr, h.rsi]; rfl
  · refine (h.sums k hk).keep fun l hl' => ?_
    rw [hl, hl]
    have : ∀ k < 4, rE k ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3] ∧ rO k ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3] := by decide
    exact ⟨o1.lane _ (this k hk).1 l hl', o1.lane _ (this k hk).2 l hl'⟩
  · have : ∀ k < 4, rA k ∈ [XReg.xmm0, .xmm1, .xmm2, .xmm3] := by decide
    rw [hl, b1 _ (this k hk) l hl', word_zero]
    rfl

theorem flush_ok {n g : Nat} (hng : n + g ≤ tau σ) (hgg : g ≤ grp σ) {s : State} (h5 : Wi σ n g g s) :
    WP isa (.block ((List.range 4).flatMap fl ++ ([.alu .test .r10 (.reg .r10)] : List Instr))) s fun s' =>
      Gr σ (n + g) s' ∧ s'.zf = some (BitVec.ofNat 64 (tau σ - (n + g)) == 0) := by
  rw [WP.block_append_iff]
  refine WP.mono (fls_ok h5.env.cg (G_le hp hng hgg) (S_le hp (by omega_using [hng])) h5.bytes h5.sums 4 (Nat.le_refl 4))
    fun s6 ⟨w6, o6⟩ => ?_
  refine WP.mono (Q := fun (s7 : State) => Gz [] s6 s7 ∧ s7.zf = some (s6.gpr .r10 == 0))
    (by vrund; exact ⟨Gz.of (by gonlyd) rfl rfl, by rw [BitVec.and_self]⟩) fun s7 ⟨g7, z7⟩ => ?_
  refine ⟨⟨(h5.env.z o6 (by decide)).g g7 (by decide), ?_, ?_, fun k hk => ?_⟩, by rw [z7, o6.gpr, h5.r10]⟩
  · rw [g7.keep.gpr (by decide), o6.gpr, h5.r10]
  · rw [g7.keep.gpr (by decide), o6.gpr, h5.rsi]
  · have := (w6 k hk).keep fun l _ => ⟨g7.zlane (rE k) l, g7.zlane (rO k) l⟩
    rw [show (fun j => S σ n j + sumNat (fun i => T σ (n + i) j) g) = S σ (n + g) from
      funext fun j => (Proof.MlDsa.sumNat_add (fun i => T σ i j) n g).symm] at this
    exact this

/-- A group of windows added. -/
theorem group_ok {n : Nat} (hn : n < tau σ) {s : State} (h : Gr σ n s) :
    WP isa group s fun s' => Gr σ (n + gs σ n) s' ∧ s'.zf = some (BitVec.ofNat 64 (tau σ - (n + gs σ n)) == 0) := by
  have h61 : tau σ ≤ 61 := hp.2.2.2.2.2.tau61
  obtain ⟨hg, hng, hgg⟩ := gs_ok hp hn
  exact WP.seq (WP.mono (count_ok hp hn h) fun s1 ⟨h1, r1⟩ => WP.seq (wp_countdown (cnt := .r11) (by omega_using [h61, hng]) hg
    (fun m s => Wi σ n (gs σ n) m s) (fun m hm s h _ => win_ok hp hm hng hgg h) (fun s2 h2 => flush_ok hp hng hgg h2) h1 r1))

/-- All the windows added. -/
theorem groups_ok {s : State} (h : Gr σ 0 s) : WP isa (.loop group .ne) s (Gr σ (tau σ)) := by
  have h61 : tau σ ≤ 61 := hp.2.2.2.2.2.tau61
  refine WP.loop (M := isa) (fun k s => ∃ n, k = tau σ - n ∧ n < tau σ ∧ Gr σ n s) ?_ (tau σ) s ⟨0, rfl, hp.2.2.2.2.2.tau0, h⟩
  rintro k s ⟨n, rfl, hn, hs⟩
  refine WP.mono (group_ok hp hn hs) fun s' ⟨h', hz⟩ => ?_
  obtain ⟨hg, hng, _⟩ := gs_ok hp hn
  generalize gs σ n = g at hz h' hg hng
  have hev : isa.eval .ne s' = some (!decide (tau σ - (n + g) = 0)) := by
    simp only [eval, hz, ofNat64_beq_zero (show tau σ - (n + g) < 2 ^ 64 by omega_using [h61]), Option.map_some]
  by_cases he : n + g = tau σ
  · exact .inl ⟨by rw [hev, he, Nat.sub_self]; rfl, he ▸ h'⟩
  · exact .inr ⟨by rw [hev, decide_eq_false (by omega_using [hng, he])]; rfl, tau σ - (n + g), by omega_using [hg, hn], n + g, rfl,
      by omega_using [hng, he], h'⟩

end

/-! ## The sums added to `f` -/

theorem zlane_ext {s s' : State} {r : XReg} (h : ∀ e < 16, s'.zdword r e = s.zdword r e) : ∀ l < 4, s'.zlane r l = s.zlane r l := by
  intro l hl
  have e : ∀ i < 4, dword (s'.zlane r l) i = dword (s.zlane r l) i := fun i hi => by
    have := h (4 * l + i) (by omega_using [hl, hi])
    rwa [State.zdword, State.zdword, show (4 * l + i) / 4 = l by omega_using [hi], show (4 * l + i) % 4 = i by omega_using [hi]] at this
  rw [← ofDwords_dword (s'.zlane r l), ← ofDwords_dword (s.zlane r l), e 0 (by decide), e 1 (by decide), e 2 (by decide),
    e 3 (by decide)]

theorem zOnly_zd {rs : List XReg} {s s' : State} (o : ZOnly rs s s') {r : XReg} (hr : r ∉ rs) : ∀ e < 16, s'.zdword r e = s.zdword r e :=
  fun e he => by rw [State.zdword, State.zdword, o.lane r hr _ (by omega_using [he])]

/-- The constants of the end: the selectors of words to doublewords, `q` and the bias. -/
structure Cf (b : Nat) (s : State) : Prop where
  lo : ∀ l < 4, s.zlane .xmm12 l = mLo
  hi : ∀ l < 4, s.zlane .xmm14 l = mHi
  q : ∀ e < 16, (s.zdword .xmm15 e).toNat = q
  b : ∀ e < 16, (s.zdword .xmm13 e).toNat = b

theorem Cf.keep {b : Nat} {s s' : State} (h : Cf b s)
    (hk : ∀ r ∈ [XReg.xmm12, .xmm13, .xmm14, .xmm15], ∀ e < 16, s'.zdword r e = s.zdword r e) : Cf b s' :=
  ⟨fun l hl => by rw [zlane_ext (hk _ (by simp)) l hl, h.lo l hl], fun l hl => by rw [zlane_ext (hk _ (by simp)) l hl, h.hi l hl],
    fun e he => by rw [hk _ (by simp) e he]; exact h.q e he, fun e he => by rw [hk _ (by simp) e he]; exact h.b e he⟩

/-- What storing coefficients `a` to `z` changes. -/
structure Pt (f : Addr) (X : Nat → Nat) (b a z : Nat) (rs : List XReg) (s s' : State) : Prop where
  co : ∀ i < 256, (coeffAt s'.mem f i).toNat = if a ≤ i ∧ i < z then res s.mem f X b i else (coeffAt s.mem f i).toNat
  fr : Frame [pR f] s.mem s'.mem
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  other : ∀ x ∉ rs, ∀ e < 16, s'.zdword x e = s.zdword x e

theorem Pt.trans {f : Addr} {X : Nat → Nat} {b a z z' : Nat} {rs rs' : List XReg} {s s' s'' : State} (h : Pt f X b a z rs s s')
    (h' : Pt f X b z z' rs' s' s'') (haz : a ≤ z) (hz : z ≤ z') : Pt f X b a z' (rs ++ rs') s s'' where
  co i hi := by
    rw [h'.co i hi]
    split
    · rename_i h1
      rw [ifp (by omega_using [h1, haz]), res, h.co i hi, ifn (by omega_using [h1])]; rfl
    · rename_i h1
      rw [h.co i hi]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      omega_using [h1, hz]
  fr := h.fr.trans h'.fr
  gpr := h'.gpr.trans h.gpr
  rd := h'.rd.trans h.rd
  wr := h'.wr.trans h.wr
  other x hx e he := by
    rw [List.mem_append, not_or] at hx
    rw [h'.other x hx.2 e he, h.other x hx.1 e he]

theorem Pt.mono {f : Addr} {X : Nat → Nat} {b a z : Nat} {rs rs' : List XReg} {s s' : State} (h : Pt f X b a z rs s s')
    (hr : ∀ r ∈ rs, r ∈ rs') : Pt f X b a z rs' s s' := { h with other := fun x hx => h.other x fun hm => hx (hr x hm) }

/-- Sixteen sums `X`, in `r`, less the bias, added to coefficients `16 j` to `16 j + 15` of `f`. -/
theorem put_ok {t r : XReg} (h1 : r ≠ t) (h2 : XReg.xmm13 ≠ t ∧ XReg.xmm15 ≠ t) (h3 : XReg.xmm13 ≠ r ∧ XReg.xmm15 ≠ r)
    {j : Nat} (hj : j < 16) {f : Addr} {b : Nat} {s : State} (hc : Cf b s) (hb : b ≤ 4096) (ha : s.gpr .rdi = f) (hw : pR f ∈ s.wr)
    {X : Nat → Nat} (hX : ∀ e < 16, (s.zdword r e).toNat = X (16 * j + e)) (hX' : ∀ i < 256, X i ≤ 4096)
    (hF : ∀ i < 256, 16 * j ≤ i → (coeffAt s.mem f i).toNat < q) :
    WP isa (.block (put t r (64 * j))) s (Pt f X b (16 * j) (16 * j + 16) [t, r] s) := by
  have hm : s.ea (at_ .rdi (64 * j)) = coeffAddr f (16 * j) := by
    rw [ea_atD, ha, coeffAddr, show 4 * (16 * j) = 64 * j by omega_using []]
  simp only [put, zb]
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (zload_ok (d := t) hj hm (List.mem_append_right _ hw)) fun s1 u1 => ?_
  refine wp_zop (upd_addd s1 r r t) fun s2 u2 => wp_zop (upd_subd s2 r r .xmm13) fun s3 u3 =>
    wp_zop (upd_addd s3 t r .xmm15) fun s4 u4 => wp_zop (upd_minud s4 r r t) fun s5 u5 =>
    wp_zop (upd_subd s5 t r .xmm15) fun s6 u6 => wp_zop (upd_minud s6 r r t) fun s7 u7 => ?_
  have g7 : s7.gpr = s.gpr := by rw [u7.gpr, u6.gpr, u5.gpr, u4.gpr, u3.gpr, u2.gpr, u1.gpr]
  have m7 : s7.mem = s.mem := by rw [u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]
  have w7 : s7.wr = s.wr := by rw [u7.wr, u6.wr, u5.wr, u4.wr, u3.wr, u2.wr, u1.wr]
  have r7 : s7.rd = s.rd := by rw [u7.rd, u6.rd, u5.rd, u4.rd, u3.rd, u2.rd, u1.rd]
  have v7 : ∀ e < 16, s7.zdword r e = minu (minu (s.zdword r e + coeffAt s.mem f (16 * j + e) - s.zdword .xmm13 e)
      (s.zdword r e + coeffAt s.mem f (16 * j + e) - s.zdword .xmm13 e + s.zdword .xmm15 e))
      (minu (s.zdword r e + coeffAt s.mem f (16 * j + e) - s.zdword .xmm13 e)
        (s.zdword r e + coeffAt s.mem f (16 * j + e) - s.zdword .xmm13 e + s.zdword .xmm15 e) - s.zdword .xmm15 e) := fun e he => by
    rw [u7.val e he, u6.other r h1 e he, u6.val e he, u5.val e he, u5.other _ h3.2 e he, u4.other r h1 e he, u4.val e he,
      u4.other _ h2.2 e he, u3.val e he, u3.other _ h3.2 e he, u2.val e he, u2.other _ h3.1 e he, u2.other _ h3.2 e he,
      u1.other r h1 e he, u1.val e he, u1.other _ h2.1 e he, u1.other _ h2.2 e he]
    rfl
  refine WP.mono (zstore_ok (p := f) hj (by rw [ea_atD, g7, ← ea_atD]; exact hm) (by rw [w7]; exact hw)) fun s8 ⟨k8, _, z8, f8, c8⟩ =>
    ⟨fun i hi => ?_, by rw [← m7]; exact f8, by funext x; rw [k8.gpr (List.not_mem_nil), g7], by rw [k8.2.1, r7], by rw [k8.2.2, w7],
      fun x hx e he => ?_⟩
  · rw [c8 i hi, m7]
    by_cases h : i / 16 = j
    · have e1 : 16 * j + i % 16 = i := by omega_using [h]
      rw [ifp h, ifp (by omega_using [h]), v7 _ (Nat.mod_lt _ (by decide)), e1, res]
      have hx := hX (i % 16) (Nat.mod_lt _ (by decide))
      rw [e1] at hx
      rw [red_toNat (hF i hi (by omega_using [h])) (by rw [hx]; exact hX' i hi) (by rw [hc.b _ (Nat.mod_lt _ (by decide))]; exact hb)
        (hc.q _ (Nat.mod_lt _ (by decide))), hx, hc.b _ (Nat.mod_lt _ (by decide))]
    · rw [ifn h, ifn (by omega_using [h])]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    rw [z8, u7.other x hx.2 e he, u6.other x hx.1 e he, u5.other x hx.2 e he, u4.other x hx.1 e he, u3.other x hx.2 e he,
      u2.other x hx.2 e he, u1.other x hx.1 e he]

/-! ## The sums spread to doublewords, in order -/

/-- The lane-wise part of `spread`. -/
def sp1 (k : Nat) : List Instr :=
  [zb .vpshufb .xmm0 (rE k) .xmm12, zb .vpshufb .xmm1 (rE k) .xmm14, zb .vpshufb .xmm2 (rO k) .xmm12,
    zb .vpshufb .xmm3 (rO k) .xmm14,
    zb .vpunpckldq (rE k) .xmm0 .xmm2, zb .vpunpckhdq (rO k) .xmm0 .xmm2, zb .vpunpckldq .xmm0 .xmm1 .xmm3,
    zb .vpunpckhdq .xmm1 .xmm1 .xmm3]

/-- The shuffles of lanes of `spread`. -/
def sp2 (k : Nat) : List Instr :=
  [zsh .xmm2 (rE k) (rO k) 0x44, zsh (rE k) (rE k) (rO k) 0xEE, zsh .xmm3 .xmm0 .xmm1 0x44, zsh .xmm0 .xmm0 .xmm1 0xEE,
    zsh .xmm1 .xmm2 .xmm3 0x88, zsh .xmm2 .xmm2 .xmm3 0xDD, zsh .xmm3 (rE k) .xmm0 0x88, zsh (rE k) (rE k) .xmm0 0xDD]

theorem spread_eq (k : Nat) : spread k = sp1 k ++ sp2 k := rfl

/-- `sp1` on a lane. -/
def spS (k : Nat) : List Instr :=
  [xmov .xmm0 (rE k), xb .pshufb .xmm0 .xmm12, xmov .xmm1 (rE k), xb .pshufb .xmm1 .xmm14, xmov .xmm2 (rO k),
    xb .pshufb .xmm2 .xmm12, xmov .xmm3 (rO k), xb .pshufb .xmm3 .xmm14, xmov (rE k) .xmm0, xb .punpckldq (rE k) .xmm2,
    xmov (rO k) .xmm0, xb .punpckhdq (rO k) .xmm2, xmov .xmm0 .xmm1, xb .punpckldq .xmm0 .xmm3, xb .punpckhdq .xmm1 .xmm3]

theorem lane_sp : ∀ k < 4, zlaneSseBlock (sp1 k) = some (spS k) := by decide +kernel

/-- The doublewords of the even and odd words `e` and `o`, interleaved. -/
theorem spl {e o : BitVec 128} {X : Nat → Nat} (he : ∀ w < 8, (word e w).toNat = X (2 * w))
    (ho : ∀ w < 8, (word o w).toNat = X (2 * w + 1)) {M : BitVec 128} {c : Nat} (hM : ZxOk M c) (hc : c ≤ 4) {d : Nat} (hd : d < 4) :
    (dword (XBinOp.eval .punpckldq (XBinOp.eval .pshufb e M) (XBinOp.eval .pshufb o M)) d).toNat = X (2 * c + d) ∧
    (dword (XBinOp.eval .punpckhdq (XBinOp.eval .pshufb e M) (XBinOp.eval .pshufb o M)) d).toNat = X (2 * c + 4 + d) := by
  rw [dword_punpckldq' _ _ hd, dword_punpckhdq' _ _ hd]
  by_cases h : d % 2 = 0
  · rw [ifp h, ifp h, dword_zx hM _ (by omega_using [hd]), dword_zx hM _ (by omega_using [hd]), he _ (by omega_using [hd, hc]),
      he _ (by omega_using [hd, hc])]
    exact ⟨congrArg X (by omega_using [h]), congrArg X (by omega_using [h])⟩
  · rw [ifn h, ifn h, dword_zx hM _ (by omega_using [hd]), dword_zx hM _ (by omega_using [hd]), ho _ (by omega_using [hd, hc]),
      ho _ (by omega_using [hd, hc])]
    exact ⟨congrArg X (by omega_using [h]), congrArg X (by omega_using [h])⟩

theorem sp_sse {k : Nat} (hk : k < 4) {t : State} {X : Nat → Nat} (hm : t.xmm .xmm12 = mLo) (hh : t.xmm .xmm14 = mHi)
    (he : ∀ w < 8, (word (t.xmm (rE k)) w).toNat = X (2 * w)) (ho : ∀ w < 8, (word (t.xmm (rO k)) w).toNat = X (2 * w + 1)) :
    WP isa (.block (spS k)) t fun t' => (∀ d < 4, (dword (t'.xmm (rE k)) d).toNat = X d ∧ (dword (t'.xmm (rO k)) d).toNat = X (4 + d) ∧
      (dword (t'.xmm .xmm0) d).toNat = X (8 + d) ∧ (dword (t'.xmm .xmm1) d).toNat = X (12 + d)) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] t t' := by
  have L := fun d (hd : d < 4) => spl he ho zx_lo (by decide) hd
  have H := fun d (hd : d < 4) => spl he ho zx_hi (by decide) hd
  rcases cases4 hk with rfl | rfl | rfl | rfl
  all_goals
    simp only [spS, rE, rO, List.getD_cons_zero, List.getD_cons_succ, xmov, xb] at L H ⊢
    vrun [eval_movdqa, hm, hh]
    refine ⟨fun d hd => ⟨(L d hd).1.trans (congrArg X (by omega_using [])), (L d hd).2.trans (congrArg X (by omega_using [])),
      (H d hd).1.trans (congrArg X (by omega_using [])), (H d hd).2.trans (congrArg X (by omega_using []))⟩, by xonly⟩

/-- The lane-wise part: in lane `l`, coefficients `16 l` to `16 l + 15` of the sums `k`, four in each register. -/
theorem sp1_ok {k : Nat} (hk : k < 4) {s : State} {X : Nat → Nat} (hlo : ∀ l < 4, s.zlane .xmm12 l = mLo)
    (hhi : ∀ l < 4, s.zlane .xmm14 l = mHi) (hs : Wo X k s) :
    WP isa (.block (sp1 k)) s fun s' => (∀ l < 4, ∀ d < 4, (dword (s'.zlane (rE k) l) d).toNat = X (64 * k + (16 * l + d)) ∧
      (dword (s'.zlane (rO k) l) d).toNat = X (64 * k + (16 * l + (4 + d))) ∧
      (dword (s'.zlane .xmm0 l) d).toNat = X (64 * k + (16 * l + (8 + d))) ∧
      (dword (s'.zlane .xmm1 l) d).toNat = X (64 * k + (16 * l + (12 + d)))) ∧ ZOnly [.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] s s' :=
  WP.mono (ZDot.zlanes (lane_sp k hk) fun l hl => sp_sse hk (X := fun i => X (64 * k + (16 * l + i)))
    (by rw [State.zproj_xmm, hlo l hl]) (by rw [State.zproj_xmm, hhi l hl])
    (fun w hw => by rw [State.zproj_xmm]; exact (hs l hl w hw).1) (fun w hw => by rw [State.zproj_xmm]; exact (hs l hl w hw).2))
    fun s' ⟨A, o⟩ => ⟨fun l hl => by simpa only [State.zproj_xmm] using A l hl, o⟩

theorem sh (a b : Nat → BitVec 128) :
    shuf4Lanes a b 0x44 0 = a 0 ∧ shuf4Lanes a b 0x44 1 = a 1 ∧ shuf4Lanes a b 0x44 2 = b 0 ∧ shuf4Lanes a b 0x44 3 = b 1 ∧
    shuf4Lanes a b 0xEE 0 = a 2 ∧ shuf4Lanes a b 0xEE 1 = a 3 ∧ shuf4Lanes a b 0xEE 2 = b 2 ∧ shuf4Lanes a b 0xEE 3 = b 3 ∧
    shuf4Lanes a b 0x88 0 = a 0 ∧ shuf4Lanes a b 0x88 1 = a 2 ∧ shuf4Lanes a b 0x88 2 = b 0 ∧ shuf4Lanes a b 0x88 3 = b 2 ∧
    shuf4Lanes a b 0xDD 0 = a 1 ∧ shuf4Lanes a b 0xDD 1 = a 3 ∧ shuf4Lanes a b 0xDD 2 = b 1 ∧ shuf4Lanes a b 0xDD 3 = b 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The shuffles of lanes: lane `j` of output `m` is lane `m` of the `j`th register of `sp1`. -/
theorem sp2_ok {k : Nat} (hk : k < 4) (s : State) :
    WP isa (.block (sp2 k)) s fun s' => (∀ m < 4, ∀ j < 4,
      s'.zlane ((outs k).getD m .xmm0) j = s.zlane ([rE k, rO k, .xmm0, .xmm1].getD j .xmm0) m) ∧
      ZOnly [.xmm0, .xmm1, .xmm2, .xmm3, rE k] s s' := by
  rcases cases4 hk with rfl | rfl | rfl | rfl
  all_goals
    refine zsh_ok _ _ _ _ fun s1 ⟨e1, o1⟩ => zsh_ok _ _ _ _ fun s2 ⟨e2, o2⟩ => zsh_ok _ _ _ _ fun s3 ⟨e3, o3⟩ =>
      zsh_ok _ _ _ _ fun s4 ⟨e4, o4⟩ => zsh_ok _ _ _ _ fun s5 ⟨e5, o5⟩ => zsh_ok _ _ _ _ fun s6 ⟨e6, o6⟩ =>
      zsh_ok _ _ _ _ fun s7 ⟨e7, o7⟩ => zsh_ok _ _ _ _ fun s8 ⟨e8, o8⟩ =>
        WP.block_nil ⟨fun m hm j hj => ?_, ((((((((o1.trans o2).trans o3).trans o4).trans o5).trans o6).trans o7).trans o8).mono
          (by decide))⟩
    simp only [rE, rO, List.getD_cons_zero, List.getD_cons_succ] at e1 e2 e3 e4 e5 e6 e7 e8 o1 o2 o3 o4 o5 o6 o7 o8 ⊢
    rcases cases4 hm with rfl | rfl | rfl | rfl <;> rcases cases4 hj with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [outs, rE, List.getD_cons_zero, List.getD_cons_succ, e1, e2, e3, e4, e5, e6, e7, e8,
        o1.lane, o2.lane, o3.lane, o4.lane, o5.lane, o6.lane, o7.lane, o8.lane, sh]

/-- The sums `k`, as doublewords, sixteen consecutive coefficients in each output register. -/
theorem spread_ok {k : Nat} (hk : k < 4) {s : State} {X : Nat → Nat} (hlo : ∀ l < 4, s.zlane .xmm12 l = mLo)
    (hhi : ∀ l < 4, s.zlane .xmm14 l = mHi) (hs : Wo X k s) :
    WP isa (.block (spread k)) s fun s' => (∀ m < 4, ∀ e < 16, (s'.zdword ((outs k).getD m .xmm0) e).toNat = X (64 * k + 16 * m + e)) ∧
      ZOnly [.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] s s' := by
  rw [spread_eq, WP.block_append_iff]
  refine WP.mono (sp1_ok hk hlo hhi hs) fun s1 ⟨A, o1⟩ => WP.mono (sp2_ok hk s1) fun s2 ⟨B, o2⟩ =>
    ⟨fun m hm e he => ?_, (o1.trans o2).mono fun r hr => ?_⟩
  · have hl : e / 4 < 4 := by omega_using [he]
    have hd : e % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [State.zdword, B m hm _ hl]
    obtain ⟨x0, x1, x2, x3⟩ := A m hm _ hd
    rcases cases4 hl with h | h | h | h <;> rw [h] <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact x0.trans (congrArg X (by omega_using [h]))
    · exact x1.trans (congrArg X (by omega_using [h]))
    · exact x2.trans (congrArg X (by omega_using [h]))
    · exact x3.trans (congrArg X (by omega_using [h]))
  · rcases List.mem_append.mp hr with h | h
    · exact h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h <;> simp [h]

/-! ## The sums added to the coefficients -/

theorem outs_inj : ∀ k < 4, ∀ i < 4, ∀ j < 4, (outs k).getD i .xmm0 = (outs k).getD j .xmm0 → i = j := by decide

theorem outs_regs : ∀ k < 4, ∀ i < 4, rO k ≠ (outs k).getD i .xmm0 ∧ XReg.xmm13 ≠ (outs k).getD i .xmm0 ∧
    XReg.xmm15 ≠ (outs k).getD i .xmm0 ∧ (outs k).getD i .xmm0 ∈ [XReg.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] := by decide

theorem rO_regs : ∀ k < 4, XReg.xmm13 ≠ rO k ∧ XReg.xmm15 ≠ rO k := by decide

theorem regs12 : ∀ k < 4, ∀ r ∈ [XReg.xmm12, .xmm13, .xmm14, .xmm15], r ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] := by decide

theorem outs_ne (k : Nat) (hk : k < 4) : (∀ i < 4, ∀ j < 4, (outs k).getD i .xmm0 = (outs k).getD j .xmm0 → i = j) ∧
    (∀ i < 4, rO k ≠ (outs k).getD i .xmm0 ∧ XReg.xmm13 ≠ (outs k).getD i .xmm0 ∧ XReg.xmm15 ≠ (outs k).getD i .xmm0 ∧
      (outs k).getD i .xmm0 ∈ [XReg.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k]) ∧
    XReg.xmm13 ≠ rO k ∧ XReg.xmm15 ≠ rO k ∧
    ∀ r ∈ [XReg.xmm12, .xmm13, .xmm14, .xmm15], r ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] :=
  ⟨outs_inj k hk, outs_regs k hk, (rO_regs k hk).1, (rO_regs k hk).2, regs12 k hk⟩

theorem regs_ne : ∀ k < 4, ∀ j < k, rE k ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, rE j, rO j] ∧
    rO k ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, rE j, rO j] := by decide

section
variable {f : Addr} {b : Nat} {X : Nat → Nat} (hb : b ≤ 4096) (hX : ∀ i < 256, X i ≤ 4096)
include hb hX

/-- The first `m` output registers of the sums `k` added to `f`. -/
theorem puts_ok {k : Nat} (hk : k < 4) {s : State} (hc : Cf b s) (ha : s.gpr .rdi = f) (hw : pR f ∈ s.wr)
    (hs : ∀ m < 4, ∀ e < 16, (s.zdword ((outs k).getD m .xmm0) e).toNat = X (64 * k + 16 * m + e))
    (hF : ∀ i < 256, 64 * k ≤ i → (coeffAt s.mem f i).toNat < q) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fun i => put (rO k) ((outs k).getD i .xmm0) (256 * k + 64 * i))) s
      (Pt f X b (64 * k) (64 * k + 16 * m) ((List.range m).flatMap fun i => [rO k, (outs k).getD i .xmm0]) s)
  | 0, _ => WP.block_nil ⟨fun i _ => by rw [ifn (by omega_using [])], Frame.refl _ _, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (puts_ok hk hc ha hw hs hF m (by omega_using [hm])) fun s1 h1 => ?_
    have hm4 : m < 4 := by omega_using [hm]
    obtain ⟨n1, n2, n3, n4, n5⟩ := outs_ne k hk
    have hn : ∀ r, (r = rO k ∨ ∀ i < m, r ≠ (outs k).getD i .xmm0) → (∀ i < m, r ≠ (outs k).getD i .xmm0) → r ≠ rO k →
        r ∉ (List.range m).flatMap fun i => [rO k, (outs k).getD i .xmm0] := fun r _ h h' hr => by
      obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | hr
      · exact h' hr
      · exact h i (List.mem_range.mp hi) hr
    have ho : (outs k).getD m .xmm0 ∉ (List.range m).flatMap fun i => [rO k, (outs k).getD i .xmm0] :=
      hn _ (.inr fun i hi e => absurd (n1 m hm4 i (by omega_using [hi, hm4]) e) (by omega_using [hi]))
        (fun i hi e => absurd (n1 m hm4 i (by omega_using [hi, hm4]) e) (by omega_using [hi])) (n2 m hm4).1.symm
    have hcn : ∀ r ∈ [XReg.xmm12, .xmm13, .xmm14, .xmm15], r ∉ (List.range m).flatMap fun i => [rO k, (outs k).getD i .xmm0] :=
      fun r hr => hn r (.inr fun i hi e => n5 r hr (e ▸ (n2 i (by omega_using [hi, hm4])).2.2.2))
        (fun i hi e => n5 r hr (e ▸ (n2 i (by omega_using [hi, hm4])).2.2.2))
        fun e => n5 r hr (e ▸ by simp)
    rw [show 256 * k + 64 * m = 64 * (4 * k + m) by omega_using [], show 64 * k + 16 * (m + 1) = 64 * k + 16 * m + 16 by omega_using []]
    refine WP.mono (put_ok (n2 m hm4).1.symm ⟨n3, n4⟩ ⟨(n2 m hm4).2.1, (n2 m hm4).2.2.1⟩ (j := 4 * k + m) (by omega_using [hk, hm4])
      (hc.keep fun r hr => h1.other r (hcn r hr)) hb (by rw [h1.gpr, ha]) (by rw [h1.wr]; exact hw)
      (fun e he => by rw [h1.other _ ho e he, hs m hm4 e he]; exact congrArg X (by omega_using [])) hX
      fun i hi hij => by rw [h1.co i hi, ifn (by omega_using [hij])]; exact hF i hi (by omega_using [hij])) fun s2 h2 => ?_
    rw [show 16 * (4 * k + m) = 64 * k + 16 * m by omega_using []] at h2
    exact h1.trans h2 (by omega_using []) (by omega_using [])

/-- The sums `k` added to `f`. -/
theorem fin_ok {k : Nat} (hk : k < 4) {s : State} (hc : Cf b s) (ha : s.gpr .rdi = f) (hw : pR f ∈ s.wr) (hs : Wo X k s)
    (hF : ∀ i < 256, 64 * k ≤ i → (coeffAt s.mem f i).toNat < q) :
    WP isa (.block (fin k)) s (Pt f X b (64 * k) (64 * (k + 1)) [.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] s) := by
  rw [fin, WP.block_append_iff]
  refine WP.mono (spread_ok hk hc.lo hc.hi hs) fun s1 ⟨A, o1⟩ => ?_
  obtain ⟨_, n2, _, _, n5⟩ := outs_ne k hk
  refine WP.mono (puts_ok hb hX hk (hc.keep fun r hr => zOnly_zd o1 (n5 r hr)) (by rw [o1.gpr, ha]) (by rw [o1.wr]; exact hw) A
    (by rw [o1.mem]; exact hF) 4 (Nat.le_refl 4)) fun s2 h2 => ?_
  rw [show 64 * (k + 1) = 64 * k + 16 * 4 by omega_using []]
  refine ⟨fun i hi => by rw [h2.co i hi, o1.mem], by rw [← o1.mem]; exact h2.fr, by rw [h2.gpr, o1.gpr], by rw [h2.rd, o1.rd],
    by rw [h2.wr, o1.wr], fun x hx e he => ?_⟩
  refine (h2.other x (fun h => ?_) e he).trans (zOnly_zd o1 hx e he)
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · exact hx (h ▸ by simp)
  · exact hx (h ▸ (n2 i (List.mem_range.mp hi)).2.2.2)

/-- The first `m` sums added to `f`. -/
theorem fins_ok {s : State} (hc : Cf b s) (ha : s.gpr .rdi = f) (hw : pR f ∈ s.wr) (hs : ∀ k < 4, Wo X k s)
    (hF : ∀ i < 256, (coeffAt s.mem f i).toNat < q) : ∀ m ≤ 4,
    WP isa (.block ((List.range m).flatMap fin)) s
      (Pt f X b 0 (64 * m) ((List.range m).flatMap fun k => [.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k]) s)
  | 0, _ => WP.block_nil ⟨fun i _ => by rw [ifn (by omega_using [])], Frame.refl _ _, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, WP.block_append_iff]
    refine WP.mono (fins_ok hc ha hw hs hF m (by omega_using [hm])) fun s1 h1 => ?_
    have hm4 : m < 4 := by omega_using [hm]
    have hn : ∀ r, (∀ k < m, r ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k]) →
        r ∉ (List.range m).flatMap fun k => [XReg.xmm0, .xmm1, .xmm2, .xmm3, rE k, rO k] := fun r h hr => by
      obtain ⟨k, hk, hr⟩ := List.mem_flatMap.mp hr
      exact h k (List.mem_range.mp hk) hr
    refine WP.mono (fin_ok hb hX hm4
      (hc.keep fun r hr => h1.other r (hn r fun k hk => (outs_ne k (by omega_using [hk, hm4])).2.2.2.2 r hr))
      (by rw [h1.gpr, ha]) (by rw [h1.wr]; exact hw)
      ((hs m hm4).keep fun l hl => ⟨zlane_ext (h1.other _ (hn _ fun k hk => (regs_ne m hm4 k hk).1)) l hl,
        zlane_ext (h1.other _ (hn _ fun k hk => (regs_ne m hm4 k hk).2)) l hl⟩)
      fun i hi hij => by rw [h1.co i hi, ifn (by omega_using [hij])]; exact hF i hi) fun s2 h2 =>
        h1.trans h2 (by omega_using []) (by omega_using [])

end

theorem qword_lo (x : BitVec 64) : qword ((0 : BitVec 64) ++ x) 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, decide_eq_true hi, Bool.true_and]
  rw [ifp (by omega_using [hi])]
  exact congrArg _ (by omega_using [])

theorem dword_lo2 (x : BitVec 64) : dword (x ++ x) 0 = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [dword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
  rw [ifp (by omega_using [hi])]
  exact congrArg _ (by omega_using [])

/-- The selectors of words to doublewords, `q`, and the bias in every doubleword of `xmm13`. -/
theorem finInit_ok {s : State} (hb : (s.gpr .r9).toNat ≤ 4096) :
    WP isa (.block finInit) s fun s' => Cf (s.gpr .r9).toNat s' ∧ Keep [.rax] s s' ∧ s'.mem = s.mem ∧
      ∀ r ∉ [XReg.xmm12, .xmm13, .xmm14, .xmm15], ∀ l < 4, s'.zlane r l = s.zlane r l := by
  refine WP.block_cons_iff.mpr ⟨s.setReg .rax (s.syms tbl), by simp only [exec], ?_⟩
  have h0 : (s.setReg .rax (s.syms tbl)).gpr .rax = (s.setReg .rax (s.syms tbl)).syms tbl := by rw [RegUpd.gpr_setReg, ifp rfl]; rfl
  have k1 : Keep [.rax] s (s.setReg .rax (s.syms tbl)) :=
    ⟨fun r hr => by simp only [List.mem_singleton] at hr; simp only [RegUpd.gpr_setReg, hr, ite_false], rfl, rfl⟩
  have m1 : (s.setReg .rax (s.syms tbl)).mem = s.mem := rfl
  have l1 : ∀ r l, (s.setReg .rax (s.syms tbl)).zlane r l = s.zlane r l := fun _ _ => rfl
  have r9 : (s.setReg .rax (s.syms tbl)).gpr .r9 = s.gpr .r9 := by rw [RegUpd.gpr_setReg, ifn (by decide)]
  generalize s.setReg .rax (s.syms tbl) = s1 at h0 k1 m1 l1 r9
  refine trow_ok (by decide) h0 fun s2 ⟨a2, o2, y2⟩ => trow_ok (by decide) (by rw [o2.gpr, y2]; exact h0) fun s3 ⟨a3, o3, y3⟩ =>
    trow_ok (by decide) (by rw [o3.gpr, y3, o2.gpr, y2]; exact h0) fun s4 ⟨a4, o4, y4⟩ =>
      WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩⟩⟩
  have g4 : s4.gpr = s1.gpr := by rw [o4.gpr, o3.gpr, o2.gpr]
  rw [show (VOp.vmovq XReg.xmm13 Reg.r9).exec s4 = s4.setV .l128 .xmm13 ((0 : BitVec 64) ++ s4.gpr .r9) 0 from rfl]
  have hv : ∀ l < 4, ((ZOp.vpshufd .xmm13 .xmm13 0).exec ((ZOp.vpbroadcastq .xmm13 .xmm13).exec
      (s4.setV .l128 .xmm13 ((0 : BitVec 64) ++ s4.gpr .r9) 0))).zlane .xmm13 l =
      shufDwords (s4.gpr .r9 ++ s4.gpr .r9) 0 := fun l hl => by
    rw [zlane_vpshufd _ _ _ _ _ hl, ifp rfl, zlane_vpbroadcastq _ _ _ _ hl, ifp rfl, RegUpd.xmm_setV, ifp rfl, qword_lo]
  have hk : ∀ r, r ≠ .xmm13 → ∀ l < 4, ((ZOp.vpshufd .xmm13 .xmm13 0).exec ((ZOp.vpbroadcastq .xmm13 .xmm13).exec
      (s4.setV .l128 .xmm13 ((0 : BitVec 64) ++ s4.gpr .r9) 0))).zlane r l = s4.zlane r l := fun r hr l hl => by
    rw [zlane_vpshufd _ _ _ _ _ hl, ifn hr, zlane_vpbroadcastq _ _ _ _ hl, ifn hr, State.zlane_setV128 _ _ _ _ _ hl, ifn hr]
  have kt : ((ZOp.vpshufd .xmm13 .xmm13 0).exec ((ZOp.vpbroadcastq .xmm13 .xmm13).exec
      (s4.setV .l128 .xmm13 ((0 : BitVec 64) ++ s4.gpr .r9) 0))).gpr = s4.gpr ∧
      ((ZOp.vpshufd .xmm13 .xmm13 0).exec ((ZOp.vpbroadcastq .xmm13 .xmm13).exec
      (s4.setV .l128 .xmm13 ((0 : BitVec 64) ++ s4.gpr .r9) 0))).mem = s4.mem ∧
      ((ZOp.vpshufd .xmm13 .xmm13 0).exec ((ZOp.vpbroadcastq .xmm13 .xmm13).exec
      (s4.setV .l128 .xmm13 ((0 : BitVec 64) ++ s4.gpr .r9) 0))).rd = s4.rd ∧
      ((ZOp.vpshufd .xmm13 .xmm13 0).exec ((ZOp.vpbroadcastq .xmm13 .xmm13).exec
      (s4.setV .l128 .xmm13 ((0 : BitVec 64) ++ s4.gpr .r9) 0))).wr = s4.wr := ⟨rfl, rfl, rfl, rfl⟩
  generalize ((ZOp.vpshufd .xmm13 .xmm13 0).exec ((ZOp.vpbroadcastq .xmm13 .xmm13).exec
      (s4.setV .l128 .xmm13 ((0 : BitVec 64) ++ s4.gpr .r9) 0))) = s5 at hv hk kt
  obtain ⟨g5, m5, r5, w5⟩ := kt
  refine ⟨⟨fun l hl => ?_, fun l hl => ?_, fun e he => ?_, fun e he => ?_⟩,
    ⟨fun r hr => by rw [g5, g4, k1.gpr hr], by rw [r5, o4.rd, o3.rd, o2.rd, k1.2.1], by rw [w5, o4.wr, o3.wr, o2.wr, k1.2.2]⟩,
    by rw [m5, o4.mem, o3.mem, o2.mem, m1], fun r hr l hl => ?_⟩
  · rw [hk _ (by decide) l hl, o4.lane _ (by decide) l hl, o3.lane _ (by decide) l hl, a2 l hl]
  · rw [hk _ (by decide) l hl, o4.lane _ (by decide) l hl, a3 l hl]
  · rw [State.zdword, hk _ (by decide) _ (by omega_using [he]), a4 _ (by omega_using [he])]
    revert e; decide
  · rw [State.zdword, hv _ (by omega_using [he]), dword_shufDwords _ _ (Nat.mod_lt _ (by decide)),
      show ((0 : BitVec 8).extractLsb' (2 * (e % 4)) 2).toNat = 0 by simp, dword_lo2, g4, r9, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega_using [hb])]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hk _ hr.2.1 l hl, o4.lane _ (by simpa using hr.2.2.2) l hl, o3.lane _ (by simpa using hr.2.2.1) l hl,
      o2.lane _ (by simpa using hr.1) l hl, l1]

/-! ## The function -/

theorem init_regs : ∀ k < 4, rE k ∈ [XReg.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11] ∧
    rO k ∈ [XReg.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11] ∧
    rE k ∉ [XReg.xmm12, .xmm13, .xmm14, .xmm15] ∧ rO k ∉ [XReg.xmm12, .xmm13, .xmm14, .xmm15] := by decide

theorem init_ok (σ : State) : WP isa (.block init) σ (Gr σ 0) := by
  rw [init, List.append_assoc, WP.block_append_iff]
  refine WP.block_cons_iff.mpr ⟨σ.setReg .rax (σ.syms tbl), by simp only [exec], ?_⟩
  have h0 : (σ.setReg .rax (σ.syms tbl)).gpr .rax = (σ.setReg .rax (σ.syms tbl)).syms tbl := by rw [RegUpd.gpr_setReg, ifp rfl]; rfl
  have k1 : Keep [.rax] σ (σ.setReg .rax (σ.syms tbl)) :=
    ⟨fun r hr => by simp only [List.mem_singleton] at hr; simp only [RegUpd.gpr_setReg, hr, ite_false], rfl, rfl⟩
  have m1 : (σ.setReg .rax (σ.syms tbl)).mem = σ.mem := rfl
  generalize σ.setReg .rax (σ.syms tbl) = s1 at h0 k1 m1
  refine trow_ok (by decide) h0 fun s2 ⟨a2, o2, y2⟩ => trow_ok (by decide) (by rw [o2.gpr, y2]; exact h0) fun s3 ⟨a3, o3, _⟩ =>
    WP.block_nil ?_
  rw [WP.block_append_iff]
  refine WP.mono (zer_ok [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11] s3) fun s4 ⟨b4, o4⟩ => ?_
  refine WP.mono (Q := fun (s5 : State) => Gz [.r10] s4 s5 ∧ s5.gpr .r10 = s4.gpr .rcx)
    (by vrund; exact Gz.of (by gonlyd) rfl rfl) fun s5 ⟨g5, r5⟩ => ?_
  have g : ∀ r, r ≠ .rax → r ≠ .r10 → s5.gpr r = σ.gpr r := fun r h h' => by
    rw [g5.keep.gpr (by simpa using h'), o4.gpr, o3.gpr, o2.gpr, k1.gpr (by simpa using h)]
  refine ⟨⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
    g _ (by decide) (by decide), by rw [g5.mem, o4.mem, o3.mem, o2.mem, m1], by rw [g5.keep.2.1, o4.rd, o3.rd, o2.rd, k1.2.1],
    by rw [g5.keep.2.2, o4.wr, o3.wr, o2.wr, k1.2.2], fun l hl => ⟨?_, ?_⟩⟩, ?_, ?_, fun k hk l hl w hw => ?_⟩
  · rw [g5.zlane, o4.lane _ (by decide) l hl, o3.lane _ (by decide) l hl, a2 l hl]
  · rw [g5.zlane, o4.lane _ (by decide) l hl, a3 l hl]
  · rw [r5, o4.gpr, o3.gpr, o2.gpr, k1.gpr (by decide), Nat.sub_zero, tau, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [g _ (by decide) (by decide)]; exact (add_ofNat_zero _).symm
  · rw [g5.zlane, g5.zlane, b4 _ (init_regs k hk).1 l hl, b4 _ (init_regs k hk).2.1 l hl, word_zero]
    exact ⟨rfl, rfl⟩

theorem vz_ok (s : State) : WP isa (.block [.vop .vzeroupper]) s fun s' => s'.mem = s.mem := by
  vrund; rfl

theorem correct (hk : Code.allInstrs (writesIn [.rax, .rsi, .r10, .r11]) addWindows = true) (hctl : ctlOk addWindows = true)
    (s : State) (hs : adK.pre s) : ∃ t s', Exec isa addWindows s t s' ∧ abiPreserved s s' ∧ adK.post s s' := by
  have hW : WP isa addWindows s fun s' => adK.post s s' ∧ Frame [pR (s.gpr .rdi)] s.mem s'.mem := by
    refine WP.seq (WP.mono (init_ok s) fun s3' h0 => WP.seq (WP.mono (groups_ok hs h0) fun s3 h3 => ?_))
    rw [WP.block_append_iff, WP.block_append_iff]
    refine WP.mono (finInit_ok (by rw [h3.env.r9]; exact hs.2.2.2.2.2.bias)) fun s4 ⟨c4, k4, m4, l4⟩ => ?_
    rw [h3.env.r9] at c4
    have e4 : s4.mem = s.mem := by rw [m4, h3.env.mem]
    refine WP.mono (fins_ok (f := fA s) (X := S s (tau s)) (b := bia s) hs.2.2.2.2.2.bias (S_le hs (Nat.le_refl _)) c4
      (by rw [k4.gpr (by decide), h3.env.rdi]) (by rw [k4.2.2, h3.env.wr, hs.2.1]; exact List.mem_singleton_self _)
      (fun k hk => (h3.sums k hk).keep fun l hl => ⟨l4 _ (init_regs k hk).2.2.1 l hl, l4 _ (init_regs k hk).2.2.2 l hl⟩)
      (fun i hi => by rw [e4]; exact hs.2.2.2.2.2.red i hi) 4 (Nat.le_refl 4)) fun s5 p5 => ?_
    refine WP.mono (vz_ok s5) fun s6 m6 => ⟨fun j hj => ?_, ?_⟩
    · rw [m6, p5.co j hj, ifp ⟨Nat.zero_le _, hj⟩, res, e4]
    · rw [m6, ← e4]; exact p5.fr
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk2⟩ := WP.keep [.rax, .rsi, .r10, .r11] hW (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hk2 (by decide) hf (by simpa using hs.2.2.2.2.1)), hP⟩

/-! ## Constant time -/

section
variable {τ γ : Nat}

theorem win_ct {n m : Nat} (hm : n + m < τ) (g : Nat) : RelCT isa (RW τ γ fun σ s => Wi σ n g m s) win fun _ _ => True := by
  refine RelCT.seq (relInv (I' := fun σ s => s.gpr .rax = eA σ + BitVec.ofNat 64 (off σ (n + m)))
    (fun σ s hp h => WP.mono (winA_ok hp.1 (by rw [hp.2.1]; exact hm) h.env h.rsi) fun _ h' => h'.1)
    (taintRel [.rsi] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) (by taint_decide)))
    (taintEx [.rax] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) ⟨_, by taint_decide⟩)
  · rw [List.mem_singleton.mp hr, h₁.rsi, h₂.rsi, wA, wA, q.2.1]
  · rw [List.mem_singleton.mp hr, h₁, h₂, off_pub q (by rw [p₁.2.1]; exact hm), eA, eA, q.2.2.1]

theorem count_tr : (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.r10, .r8]) count hc).isSome = true) ∧
    (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block ((List.range 4).flatMap fl ++
      ([.alu .test .r10 (.reg .r10)] : List Instr))) hc).isSome = true) :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem group_ct {n : Nat} (hn : n < τ) : RelCT isa (RW τ γ fun σ s => Gr σ n s) group
    (RW τ γ fun σ s => Gr σ (n + min γ (τ - n)) s ∧ s.zf = some (BitVec.ofNat 64 (τ - (n + min γ (τ - n))) == 0)) := by
  by_cases h : 0 < min γ (τ - n) ∧ τ ≤ 61
  swap
  · refine RelCT.of_false fun _ _ ⟨σ₁, _, p₁, _⟩ => h ⟨?_, ?_⟩
    · have := (gs_ok p₁.1 (by rw [p₁.2.1]; exact hn)).1
      rwa [gs, p₁.2.1, p₁.2.2] at this
    · rw [← p₁.2.1]; exact p₁.1.2.2.2.2.2.tau61
  obtain ⟨hg, h61⟩ := h
  generalize hgg : min γ (τ - n) = g at hg
  have hng : n + g ≤ τ ∧ g ≤ γ := by omega_using [hgg, hn]
  refine RelCT.seq (relInv (I' := fun σ s => Wi σ n g 0 s ∧ s.gpr .r11 = BitVec.ofNat 64 g)
    (fun σ s hp h => ?_) (taintEx [.r10, .r8] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) count_tr.1))
    (RelCT.seq (relCount (by omega_using [h61, hng]) hg (fun m σ s => Wi σ n g m s) (fun m hm σ s hp h => ?_) fun m hm => ?_)
      (relInv (fun σ s hp h => ?_) (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) count_tr.2)))
  · have := count_ok hp.1 (by rw [hp.2.1]; exact hn) h
    rwa [gs, hp.2.1, hp.2.2, hgg] at this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [h₁.r10, h₂.r10, p₁.2.1, p₂.2.1]
    · rw [h₁.env.r8, h₂.env.r8, q.2.2.2.2.1]
  · exact win_ok hp.1 hm (by rw [hp.2.1]; exact hng.1) (by rw [hp.2.2]; exact hng.2) h
  · exact RelCT.mono (win_ct (τ := τ) (γ := γ) (by omega_using [hm, hng]) g) (fun _ _ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ =>
      ⟨σ₁, σ₂, p₁, p₂, q, h₁.1, h₂.1⟩) fun _ _ h => h
  · have := flush_ok hp.1 (by rw [hp.2.1]; exact hng.1) (by rw [hp.2.2]; exact hng.2) h
    rwa [hp.2.1] at this

theorem groups_ct (h0 : 0 < τ) : RelCT isa (RW τ γ fun σ s => Gr σ 0 s) (.loop group .ne) (RW τ γ fun σ s => Gr σ τ s) := by
  refine RelCT.mono (RelCT.loop (fun k s₁ s₂ => ∃ n, (k = τ - n ∧ n < τ) ∧ RW τ γ (fun σ s => Gr σ n s) s₁ s₂)
    (fun k => RelCT.exists_ fun n => ?_) τ) (fun s₁ s₂ h => ⟨0, ⟨rfl, h0⟩, h⟩) fun _ _ h => h
  by_cases hn : k = τ - n ∧ n < τ
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  obtain ⟨rfl, hn⟩ := hn
  refine RelCT.mono (group_ct hn) (fun _ _ h => h.2) fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, ⟨h₁, z₁⟩, h₂, z₂⟩ => ?_
  have hg := (gs_ok p₁.1 (by rw [p₁.2.1]; exact hn)).1
  rw [gs, p₁.2.1, p₁.2.2] at hg
  have h61 : tau σ₁ ≤ 61 := p₁.1.2.2.2.2.2.tau61
  rw [p₁.2.1] at h61
  generalize hgg : min γ (τ - n) = g at *
  have hng : n + g ≤ τ := by omega_using [hgg, hn]
  have ev : ∀ s : State, s.zf = some (BitVec.ofNat 64 (τ - (n + g)) == 0) → isa.eval .ne s = some (!decide (τ - (n + g) = 0)) :=
    fun s h => by simp only [eval, h, ofNat64_beq_zero (show τ - (n + g) < 2 ^ 64 by omega_using [h61]), Option.map_some]
  refine ⟨by rw [ev _ z₁, ev _ z₂], fun hc => ?_, fun hc => ?_⟩
  · rw [ev _ z₁, Option.some.injEq, Bool.not_eq_false', decide_eq_true_eq] at hc
    have : n + g = τ := by omega_using [hc, hng]
    rw [this] at h₁ h₂
    exact ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩
  · rw [ev _ z₁, Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ⟨τ - (n + g), by omega_using [hg, hn], n + g, ⟨rfl, by omega_using [hc]⟩, σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩

end

theorem init_tr : (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block init) hc).isSome = true) ∧
    (∃ hc : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs [.rdi])
      (.block (finInit ++ (List.range 4).flatMap fin ++ ([.vop .vzeroupper] : List Instr))) hc).isSome = true) :=
  ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem ct : ConstantTime isa adK.pre adK.pub addWindows := by
  refine relStart (Q := fun _ _ => True) (RelCT.mono (P := fun s₁ s₂ => ∃ τ, ∃ γ, (0 < τ ∧ RW τ γ (fun σ s => s = σ) s₁ s₂))
    (RelCT.exists_ fun τ => RelCT.exists_ fun γ => ?_) (fun s₁ s₂ ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ => ⟨tau σ₁, grp σ₁, p₁.2.2.2.2.2.tau0,
      σ₁, σ₂, ⟨p₁, rfl, rfl⟩, ⟨p₂, by rw [tau, ← q.2.2.2.1], by rw [grp, ← q.2.2.2.2.1]⟩, q, h₁, h₂⟩) fun _ _ h => h)
  by_cases h0 : 0 < τ
  swap
  · exact RelCT.of_false fun _ _ h => h0 h.1
  refine RelCT.mono (P := RW τ γ fun σ s => s = σ) ?_ (fun _ _ h => h.2) fun _ _ h => h
  refine RelCT.seq (relInv (fun σ s _ h => by rw [h]; exact init_ok σ) (taintEx [] (fun _ _ _ _ h => absurd h List.not_mem_nil) init_tr.1))
    (RelCT.seq (groups_ct h0) (taintEx [.rdi] (fun x y ⟨σ₁, σ₂, p₁, p₂, q, h₁, h₂⟩ r hr => ?_) init_tr.2))
  rw [List.mem_singleton.mp hr, h₁.env.rdi, h₂.env.rdi, fA, fA, q.1]

theorem checks : Code.allInstrs (writesIn [.rax, .rsi, .r10, .r11]) addWindows = true ∧ ctlOk addWindows = true := by
  decide +kernel

theorem verified : Verified X86_64.target addWindows (Proof.MlDsa.addWindowsContract X86_64.abi) :=
  Verified.of_correct (correct checks.1 checks.2) ct {
    pre := by sig_implies_pre [Proof.MlDsa.addWindowsContract, Proof.MlDsa.addWindowsSig, adK, X86_64.abi, X86_64.argRegs]
    post := by sig_implies_post [Proof.MlDsa.addWindowsContract, Proof.MlDsa.addWindowsSig, adK, X86_64.abi, X86_64.argRegs]
    pub := by sig_implies_pub [Proof.MlDsa.addWindowsContract, Proof.MlDsa.addWindowsSig, adK, X86_64.abi, X86_64.argRegs]
    sat := by
      refine ⟨sat, ?_⟩
      sig_pre [Proof.MlDsa.addWindowsContract, Proof.MlDsa.addWindowsSig, adK, X86_64.abi, X86_64.argRegs]
      and_intros
      all_goals first
        | rfl
        | decide
        | exact Region.disjoint_of_sep (by decide)
        | exact ⟨⟨by decide, by decide, by decide, by decide, fun _ _ => by simp only [coeffAt, Mem.readW, read_zero]; decide,
            0, by decide, by decide, fun _ _ => Nat.le_refl 0⟩, reduced_zero _⟩ }

end VG.Proof.MlDsa.X86_64.Arith.WindowsZ
