module

public import VerifiedGarbage.Proof.Ed448.HComb
public import VerifiedGarbage.Impl.Ed448.HComb53
import VerifiedGarbage.Proof.Ed448.HCombFacts
public import VerifiedGarbage.Proof.Ed448.X86.BaseLit
public import VerifiedGarbage.Proof.Ed448.X86.BaseMain
public import VerifiedGarbage.Proof.Ed448.X86.CombTbl
public import VerifiedGarbage.Proof.Framework.X86.SymFrame
public import VerifiedGarbage.Proof.X448.X86.Ops
import VerifiedGarbage.Proof.Ed448.X86.ScalarIO
import VerifiedGarbage.Proof.Ed448.X86.VerifyField
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.X448.X86.Bits
import VerifiedGarbage.Proof.X448.X86.ByteMem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.ReadHalves
import VerifiedGarbage.Proof.X448.X86.Counters
import VerifiedGarbage.Proof.X448.X86.FnLit
import VerifiedGarbage.Proof.X448.X86.Frame
import VerifiedGarbage.Proof.X448.X86.Iter
import VerifiedGarbage.Proof.Framework.X86.NoXmm

/-!
# edwards448's comb on x86 (32-bit)

The signed comb of 3 combs of 5 teeth, 31 bits apart (`Proof/Ed448/HComb.lean`, the tables
of `Impl/Ed448/HComb53.lean` in the static `combSym`).

* `combDigit_ok`: the index of comb `c`'s entry at column `j`, from its teeth's bits (a byte each at
  `BITS + j + 155 c + 31 m`, `[BP]` pointing at the first), and its top tooth's bit.
* `combSelect_ok`: the entry of that index into slots 8 and 9, scanning all 16 entries of comb
  `c`'s table (`[TP]`) in a loop from entry 15 down (`selScan_ok`), each entry's words halves of
  the static's 64-bit words (`tbl_word`), ORed in under the mask of its index being the digit's.
* `combNegate_ok`: its `x` negated if the top bit is 0.
* `combStep_ok`: the signed entry added to the accumulator by the field program `addAff`
  (`affAdd`), and `BP`, `TP` and `esi` moved to the next comb down; `combColumn_ok`: a column, the
  3 combs from 2 down; `combRounds_ok`: the 31 columns, a doubling between two. So `combBase_ok`
  leaves `hcomb … k` in slots 0–2.
-/

@[expose] public section

namespace VG.Proof.Ed448.X86

open VG VG.X86 VG.Proof.X448.X86
open VG.Proof.Ed448 (double pt affAdd)
open VG.Proof.X448 (negAff addPt basePt)
open VG.Proof.Ed448.HComb (bit top entry)
open VG.Impl.Ed448 (doubleOps)
open VG.Impl.Ed448.X86 (toOp field combSym TPTR BP TP JB JC digit negate addAff combStep
  combColumn combRounds tblSetup combBase combWord combWords selMask combAdd scan scanInit scanStep scanMid accX accZero accStore selChunk negateT digitT)
open VG.Impl.X448.X86 (BITS slot ACC ld st sc at_ cswap)
open VG.Proof.X25519.X86 (num num_congr)

/-! ## The tables -/

/-- Coordinate `c` of an entry: `x` or `y`. -/
def coord (c : Nat) (e : Spec.X448.Fe × Spec.X448.Fe) : Nat := if c = 0 then e.1.val else e.2.val

theorem setWidth_ofNat64 (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

theorem extract_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).extractLsb' 32 32 = BitVec.ofNat 32 (n / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem combWord_eq {c co m k : Nat} (hc : c < 3) (hco : co < 2) (hm : m < 16) (hk : k < 7) :
    combWord (224 * c + 112 * co + 7 * m + k) =
      BitVec.ofNat 64 (coord co (Impl.Ed448.HComb53.table c m) / 2 ^ (64 * k)) := by
  have e1 : (224 * c + 112 * co + 7 * m + k) / 224 = c := by omega_using [hc, hco, hm, hk]
  have e2 : (224 * c + 112 * co + 7 * m + k) % 112 / 7 = m := by omega_using [hc, hco, hm, hk]
  have e3 : (224 * c + 112 * co + 7 * m + k) % 224 = 112 * co + 7 * m + k := by omega_using [hc, hco, hm, hk]
  have e4 : (224 * c + 112 * co + 7 * m + k) % 7 = k := by omega_using [hc, hco, hm, hk]
  simp only [combWord, e1, e2, e3, e4]
  rcases (by omega_using [hco] : co = 0 ∨ co = 1) with rfl | rfl
  · simp only [coord, show 112 * 0 + 7 * m + k < 112 by omega_using [hm, hk], ↓reduceIte]
  · simp only [coord, show ¬ 112 * 1 + 7 * m + k < 112 by omega_using [hm, hk], ↓reduceIte, Nat.one_ne_zero]

theorem tbl_word {mem : Mem} {T : Addr} (h : TblWords T mem) {c co m w : Nat} (hc : c < 3)
    (hco : co < 2) (hm : m < 16) (hw : w < 14) :
    mem.readW (T + BitVec.ofNat 64 (1792 * c + 896 * co + 56 * m + 4 * w)) 32 =
      BitVec.ofNat 32 (coord co (Impl.Ed448.HComb53.table c m) / 2 ^ (32 * w)) := by
  obtain ⟨k, hk⟩ : ∃ k, w = 2 * k ∨ w = 2 * k + 1 := ⟨w / 2, by omega_using []⟩
  have hi : 224 * c + 112 * co + 7 * m + k < combWords.length := by
    rw [combWords_length]; omega_using [hc, hco, hm, hw, hk]
  have h64 := h _ hi
  rw [combWords_getD (by omega_using [hc, hco, hm, hw, hk]), combWord_eq hc hco hm (by omega_using [hw, hk])] at h64
  rcases hk with rfl | rfl
  · rw [show 1792 * c + 896 * co + 56 * m + 4 * (2 * k) = 8 * (224 * c + 112 * co + 7 * m + k) by omega_using [],
      Mem.readW_lo32 h64, setWidth_ofNat64, show 32 * (2 * k) = 64 * k by omega_using []]
  · rw [show 1792 * c + 896 * co + 56 * m + 4 * (2 * k + 1) = 8 * (224 * c + 112 * co + 7 * m + k) + 4 by omega_using [],
      ← Offset.add_add, Mem.readW_hi32 h64, extract_ofNat64, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 32 * (2 * k + 1) = 64 * k + 32 by omega_using []]

/-- A static's words `ws` at `P`: in 32-bit memory, readable, apart from what the code
writes. -/
structure StMem (ws : List (BitVec 64)) (P : BitVec 32) (s : State) : Prop where
  fit : P.toNat + 8 * ws.length ≤ 2 ^ 32
  rd : StR ws (P.setWidth 64) ∈ s.rd
  words : StWords ws (P.setWidth 64) s.mem
  far : ∀ r ∈ s.wr ++ [below (s.gpr .esp) 20], (StR ws (P.setWidth 64)).Disjoint r

/-- The comb's tables at `P`. -/
abbrev TblMem (P : BitVec 32) (s : State) : Prop := StMem combWords P s

/-- The comb's tables at `P`, whose address is at `TPTR`. -/
structure TblAt (base : Addr) (P : BitVec 32) (s : State) : Prop extends StMem combWords P s where
  ptr : word s.mem base TPTR = P

/-- The words survive code that uses at most 20 bytes of stack. -/
theorem StMem.frame {ws : List (BitVec 64)} {P : BitVec 32} {s t : State} (h : StMem ws P s)
    (hsp : t.gpr .esp = s.gpr .esp) (hr : t.rd = s.rd) (hw : t.wr = s.wr)
    (hf : Frame (s.wr ++ [below (s.gpr .esp) 20]) s.mem t.mem) : StMem ws P t :=
  ⟨h.fit, hr ▸ h.rd, h.words.frame (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_le_of_lt h.fit (by decide))) hf h.far,
    by rw [hsp, hw]; exact h.far⟩

theorem TblAt.frame {base : Addr} {P : BitVec 32} {s t : State} (h : TblAt base P s)
    (hsp : t.gpr .esp = s.gpr .esp) (hr : t.rd = s.rd) (hw : t.wr = s.wr)
    (hf : Frame (s.wr ++ [below (s.gpr .esp) 20]) s.mem t.mem)
    (hp : word t.mem base TPTR = word s.mem base TPTR) : TblAt base P t :=
  ⟨h.toStMem.frame hsp hr hw hf, hp.trans h.ptr⟩

/-- The words `V` at `a + c`, readable and beyond the working space. -/
def Cands (base : Addr) (a : BitVec 32) (c : Nat) (V : Nat → Nat) (s : State) : Prop :=
  ∀ j < 14, InRegions (s.rd ++ s.wr) (addr a (c + 4 * j)) 4 ∧
    (∀ i < 4, 8192 ≤ ofs base (addr a (c + 4 * j) + BitVec.ofNat 64 i)) ∧
    s.mem.readW (addr a (c + 4 * j)) 32 = BitVec.ofNat 32 (V j)

theorem Cands.keep {base : Addr} {a : BitVec 32} {c : Nat} {V : Nat → Nat} {s t : State}
    (h : Cands base a c V s) {o n : Nat} (hn : o + n ≤ 8192) (ho : Outside base o n s.mem t.mem)
    {rs : List Reg} (hk : Keeps rs s t) : Cands base a c V t := fun j hj => by
  obtain ⟨h1, h2, h3⟩ := h j hj
  refine ⟨by rw [hk.2.1, hk.2.2]; exact h1, h2, ?_⟩
  rw [← h3]
  exact Mem.readW_congr fun i hi => ho _ (Or.inr (Nat.le_trans hn (h2 i hi)))

theorem add_ofNat (a b : Nat) : BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) :=
  (BitVec.ofNat_add _ _).symm

/-- Bit `t` of `k`, a byte, for the comb's 465 bits. -/
abbrev CombBits (base : Addr) (k : Nat) (m : Mem) : Prop :=
  ∀ t < 465, m (off base (BITS + t)) = BitVec.ofNat 8 (bit k t)

/-! ## The selection -/

/-- Word `j` of coordinate `co` of entry `i` of comb `c`. -/
def tblLimb (c i co j : Nat) : Nat := coord co (Impl.Ed448.HComb53.table c i) / 2 ^ (32 * j) % 2 ^ 32

/-- A word of the selection after entry `n`, whose words are not reduced. -/
theorem selT_word {c d n co j : Nat} {w : BitVec 32}
    (hw : w = if n + 1 ≤ d then BitVec.ofNat 32 (tblLimb c d co j) else 0) :
    (BitVec.ofNat 32 (coord co (Impl.Ed448.HComb53.table c n) / 2 ^ (32 * j)) &&& mask (decide (d = n))) ||| w =
      if n ≤ d then BitVec.ofNat 32 (tblLimb c d co j) else 0 := by
  have e : BitVec.ofNat 32 (coord co (Impl.Ed448.HComb53.table c n) / 2 ^ (32 * j)) =
      BitVec.ofNat 32 (tblLimb c n co j) := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_ofNat, tblLimb, Nat.mod_mod])
  rw [e]
  by_cases h : d = n
  · subst h
    rw [hw, ite_eq_right (by omega_using []), ite_eq_left (Nat.le_refl _), decide_eq_true rfl]
    exact and_mask_true_or _
  · rw [decide_eq_false h, and_mask_false_or, hw]
    by_cases hlt : n + 1 ≤ d
    · rw [ite_eq_left hlt, ite_eq_left (by omega_using [hlt])]
    · rw [ite_eq_right hlt, ite_eq_right (by omega_using [hlt, h])]

theorem decEdx_ok {s : State} {k : Nat} (hk : k < 2 ^ 16) (hb : s.gpr .edx = BitVec.ofNat 32 (k + 1)) :
    WP isa (.block [.alu .sub .edx (.imm 1)]) s fun t =>
      t.gpr .edx = BitVec.ofNat 32 k ∧ Keeps [.edx] s t ∧ t.mem = s.mem ∧ t.zf = some (decide (k = 0)) := by
  have he : s.gpr .edx - (1 : BitVec 32) = BitVec.ofNat 32 k := by
    change s.gpr .edx - BitVec.ofNat 32 1 = _
    rw [hb, BitVec.ofNat_add, BitVec.add_sub_cancel]
  refine wp_alu (Or.inr (Or.inl rfl)) rfl fun t ht hz => WP.block_nil
    ⟨ht.gpr.trans he, ht.rest (by decide), ht.mem, ?_⟩
  rw [hz]
  change some (s.gpr .edx - (1 : BitVec 32) == 0) = _
  rw [he, ofNat_beq_zero (by omega_using [hk])]

/-! ## The selection, in SSE2 accumulators -/

/-- A 16-byte load's lanes are the 4-byte words at its address. -/
theorem readW128_lane (m : Mem) (a : Addr) {l : Nat} (hl : l < 4) :
    m.readW (a + BitVec.ofNat 64 (4 * l)) 32 = dword (m.readW a 128) l := by
  show (m.read (a + BitVec.ofNat 64 (4 * l)) 4).setWidth 32 = ((m.read a 16).setWidth 128).extractLsb' (32 * l) 32
  rw [Mem.read_eq_of_bytes (n := 4) (v := ((m.read a 16).setWidth 128).extractLsb' (32 * l) 32) fun j hj => ?_]
  · exact BitVec.setWidth_eq _
  · rw [Offset.add_add, ← Mem.extractLsb'_read m a (n := 16) (j := 4 * l + j) (by omega_using [hl, hj])]
    ext i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    rw [decide_eq_true (by omega_using [hl, hj, hi] : 32 * l + (8 * j + i) < 128), Bool.true_and,
      decide_eq_true (by omega_using [hj, hi] : 8 * j + i < 8 * 4), Bool.true_and]
    congr 1
    omega_using []

/-- An 8-byte load's low lanes are the 4-byte words at its address. -/
theorem readW64_lane (m : Mem) (a : Addr) {l : Nat} (hl : l < 2) :
    m.readW (a + BitVec.ofNat 64 (4 * l)) 32 = dword ((0 : BitVec 64) ++ m.readW a 64) l := by
  rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl
  · rw [show 4 * 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Mem.readW_lo32 rfl]
    ext i hi
    simp only [dword, BitVec.getElem_extractLsb', BitVec.getElem_setWidth, BitVec.getLsbD_append]
    rw [ite_eq_left (by omega_using [hi]), Nat.mul_zero, Nat.zero_add]
  · rw [Mem.readW_hi32 rfl]
    ext i hi
    simp only [dword, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
    rw [ite_eq_left (by omega_using [hi])]

theorem readW64_hi (v : BitVec 64) {l : Nat} (hl2 : 2 ≤ l) : dword ((0 : BitVec 64) ++ v) l = 0 := by
  ext i hi
  simp only [dword, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  rw [ite_eq_right (by omega_using [hl2])]
  simp

theorem dword_zero (l : Nat) : dword (0#128) l = 0#32 := by
  ext i hi
  simp [dword]

theorem setXmm_self (s : State) (r : XReg) (v : BitVec 128) : (s.setXmm r v).xmm r = v := by
  show (if r = r then v else s.xmm r) = v
  exact ite_eq_left rfl

theorem setXmm_ne (s : State) {r r' : XReg} (v : BitVec 128) (h : r' ≠ r) : (s.setXmm r v).xmm r' = s.xmm r' := by
  show (if r' = r then v else s.xmm r') = s.xmm r'
  exact ite_eq_right h

theorem sub_ofNat (x : BitVec 32) (a b : Nat) : x + BitVec.ofNat 32 (a + b) - BitVec.ofNat 32 b = x + BitVec.ofNat 32 a := by
  rw [← add_ofNat, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem dword_and (a b : BitVec 128) (l : Nat) : dword (a &&& b) l = dword a l &&& dword b l := by
  ext i hi
  simp only [dword, BitVec.getElem_extractLsb', BitVec.getElem_and, BitVec.getLsbD_and]

theorem dword_or (a b : BitVec 128) (l : Nat) : dword (a ||| b) l = dword a l ||| dword b l := by
  ext i hi
  simp only [dword, BitVec.getElem_extractLsb', BitVec.getElem_or, BitVec.getLsbD_or]

theorem dword_xor_self (a : BitVec 128) (l : Nat) : dword (a ^^^ a) l = 0 := by
  rw [BitVec.xor_self]
  ext i hi
  simp [dword]

/-- `mask b` broadcast to the four lanes (`movd`, `pshufd … 0`). -/
theorem bcast_mask (b : Bool) {l : Nat} (hl : l < 4) :
    dword (shufDwords ((0 : BitVec 96) ++ mask b) 0) l = mask b := by
  rcases (by omega_using [hl] : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> cases b <;> decide

theorem accX_ne4 (i : Nat) : accX i ≠ .xmm4 := by
  unfold accX; split <;> decide

theorem accX_ne7 (i : Nat) : accX i ≠ .xmm7 := by
  unfold accX; split <;> decide

theorem accX_inj {i j : Nat} (hi : i < 4) (hj : j < 4) (h : accX i = accX j) : i = j := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
  first | rfl | exact absurd h (by decide)

/-- An address in comb `c`'s table, from `ebp` at entry `n`. -/
theorem ebp_addr {P : BitVec 32} {a b d : Nat} (h : P.toNat + (a + b + d) < 2 ^ 32) :
    addr (P + BitVec.ofNat 32 a + BitVec.ofNat 32 b) d = P.setWidth 64 + BitVec.ofNat 64 (a + b + d) := by
  rw [show addr (P + BitVec.ofNat 32 a + BitVec.ofNat 32 b) d = addr P (a + b + d) by
    simp only [addr, BitVec.add_assoc, add_ofNat, Nat.add_assoc]]
  exact addr_eq h

/-- What the accumulator of chunk `i` holds after entries `n … 15` of coordinate `co`: lane `l` is
word `4 i + l` of the entry of index `d` if `n ≤ d` (and there is such a word), and zero otherwise. -/
def AccL (c d n co i : Nat) (v : BitVec 128) : Prop :=
  ∀ l < 4, dword v l = if 4 * i + l < 14 ∧ n ≤ d then BitVec.ofNat 32 (tblLimb c d co (4 * i + l)) else 0

/-- The four accumulators. -/
def AccT (c d n co : Nat) (s : State) : Prop := ∀ i < 4, AccL c d n co i (s.xmm (accX i))

theorem accL_zero (c d co i : Nat) (hd : d < 16) {v : BitVec 128} (h : ∀ l < 4, dword v l = 0) :
    AccL c d 16 co i v := fun l hl => by
  rw [h l hl, ite_eq_right (fun h' => by omega_using [h'.2, hd])]

/-- The mask and the OR of a chunk loaded into `xmm4`, whose lanes are `L`'s. -/
theorem selChunkTail_ok {s : State} {L : BitVec 128} {c d n co i : Nat}
    (h4 : s.xmm .xmm4 = L)
    (hL : ∀ l < 4, dword L l =
      if 4 * i + l < 14 then BitVec.ofNat 32 (coord co (Impl.Ed448.HComb53.table c n) / 2 ^ (32 * (4 * i + l))) else 0)
    (h7 : ∀ l < 4, dword (s.xmm .xmm7) l = mask (decide (d = n)))
    (ha : AccL c d (n + 1) co i (s.xmm (accX i))) :
    WP isa (.block [.xop (.bin .pand .xmm4 .xmm7), .xop (.bin .por (accX i) .xmm4)]) s fun t =>
      AccL c d n co i (t.xmm (accX i)) ∧ (∀ r, r ≠ accX i → r ≠ .xmm4 → t.xmm r = s.xmm r) ∧
      t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.zf = s.zf := by
  refine VG.X86.Wp.cons rfl (VG.X86.Wp.cons rfl (WP.block_nil ⟨fun l hl => ?_, fun r h1 h2 => ?_, rfl, rfl, rfl, rfl, rfl⟩))
  · simp only [XOp.exec, XBinOp.eval, State.setXmm, ite_true, ite_eq_right (accX_ne4 i)]
    rw [dword_or, dword_and, h4, hL l hl, h7 l hl, ha l hl]
    by_cases h14 : 4 * i + l < 14
    · simp only [h14, true_and, ite_true]
      rw [BitVec.or_comm]
      exact selT_word rfl
    · rw [ite_eq_right h14, ite_eq_right (fun h => h14 h.1), ite_eq_right (fun h => h14 h.1)]
      simp
  · simp only [XOp.exec, XBinOp.eval, State.setXmm, ite_eq_right h1, ite_eq_right h2]

/-- The tail's result, from the state before the load. -/
theorem chunkFinish {s : State} {L : BitVec 128} {c d n co i : Nat} {is : List Instr}
    (h : WP isa (.block is) (s.setXmm .xmm4 L) fun t =>
      AccL c d n co i (t.xmm (accX i)) ∧ (∀ r, r ≠ accX i → r ≠ .xmm4 → t.xmm r = (s.setXmm .xmm4 L).xmm r) ∧
      t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.zf = s.zf) :
    WP isa (.block is) (s.setXmm .xmm4 L) fun t =>
      AccL c d n co i (t.xmm (accX i)) ∧ (∀ r, r ≠ accX i → r ≠ .xmm4 → t.xmm r = s.xmm r) ∧
      t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.zf = s.zf :=
  WP.mono h fun _ ⟨a, x, g, m, r, w, z⟩ => ⟨a, fun r h1 h2 => by rw [x r h1 h2, setXmm_ne _ _ h2], g, m, r, w, z⟩

/-- **One chunk** of an entry: its 16 (or last 8) bytes, under the mask in `xmm7`, ORed into
its accumulator. -/
theorem selChunk_ok {s : State} {P : BitVec 32} (ht : StMem combWords P s) {c d n co i : Nat}
    (hc : c < 3) (hco : co < 2) (hn : n < 16) (hi : i < 4)
    (hp : s.gpr .ebp = P + BitVec.ofNat 32 (1792 * c) + BitVec.ofNat 32 (56 * n))
    (h7 : ∀ l < 4, dword (s.xmm .xmm7) l = mask (decide (d = n)))
    (ha : AccL c d (n + 1) co i (s.xmm (accX i))) :
    WP isa (.block (selChunk (896 * co) i)) s fun t =>
      AccL c d n co i (t.xmm (accX i)) ∧ (∀ r, r ≠ accX i → r ≠ .xmm4 → t.xmm r = s.xmm r) ∧
      t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.zf = s.zf := by
  have hf := ht.fit
  have hl := combWords_length
  -- The chunk's address `A`, readable.
  have hA : addr (s.gpr .ebp) (896 * co + 16 * i) =
      P.setWidth 64 + BitVec.ofNat 64 (1792 * c + 56 * n + (896 * co + 16 * i)) := by
    rw [hp]; exact ebp_addr (by omega_using [hf, hl, hc, hco, hn, hi])
  have hreg : ∀ w, 16 * i + w ≤ 56 →
      InRegions (s.rd ++ s.wr) (P.setWidth 64 + BitVec.ofNat 64 (1792 * c + 56 * n + (896 * co + 16 * i))) w :=
    fun w hw => ⟨_, List.mem_append_left _ ht.rd,
      Offset.contains_base _ (by omega_using [hl, hc, hco, hn, hw]) (by omega_using [hc, hco, hn, hi])⟩
  -- Its words.
  have hword : ∀ l < 4, 4 * i + l < 14 →
      s.mem.readW (P.setWidth 64 + BitVec.ofNat 64 (1792 * c + 56 * n + (896 * co + 16 * i)) +
        BitVec.ofNat 64 (4 * l)) 32 =
      BitVec.ofNat 32 (coord co (Impl.Ed448.HComb53.table c n) / 2 ^ (32 * (4 * i + l))) := fun l _ h14 => by
    rw [Offset.add_add, show 1792 * c + 56 * n + (896 * co + 16 * i) + 4 * l =
      1792 * c + 896 * co + 56 * n + 4 * (4 * i + l) by omega_using []]
    exact tbl_word ht.words hc hco hn h14
  by_cases h3 : i < 3
  · rw [selChunk, ite_eq_left h3]
    refine VG.X86.Wp.cons (s' := s.setXmm .xmm4
        (s.mem.readW (P.setWidth 64 + BitVec.ofNat 64 (1792 * c + 56 * n + (896 * co + 16 * i))) 128))
      (by
        have hea : s.ea (at_ .ebp (896 * co + 16 * i)) =
            P.setWidth 64 + BitVec.ofNat 64 (1792 * c + 56 * n + (896 * co + 16 * i)) := hA
        simp only [exec, hea, State.load128, hreg 16 (by omega_using [h3]), ite_true, Option.map_some]) ?_
    refine chunkFinish (selChunkTail_ok (setXmm_self _ _ _)
      (fun l hl' => by
        rw [ite_eq_left (by omega_using [h3, hl']), ← readW128_lane _ _ hl']
        exact hword l hl' (by omega_using [h3, hl']))
      (fun l hl' => by rw [setXmm_ne _ _ (by decide)]; exact h7 l hl')
      (by rw [setXmm_ne _ _ (accX_ne4 i)]; exact ha))
  · obtain rfl : i = 3 := by omega_using [hi, h3]
    rw [selChunk, ite_eq_right h3]
    have hA' : addr (s.gpr .ebp) (896 * co + 48) =
        P.setWidth 64 + BitVec.ofNat 64 (1792 * c + 56 * n + (896 * co + 16 * 3)) := hA
    refine VG.X86.Wp.cons (s' := s.setXmm .xmm4 ((0 : BitVec 64) ++
        s.mem.readW (P.setWidth 64 + BitVec.ofNat 64 (1792 * c + 56 * n + (896 * co + 16 * 3))) 64))
      (by
        have hea : s.ea (at_ .ebp (896 * co + 48)) =
            P.setWidth 64 + BitVec.ofNat 64 (1792 * c + 56 * n + (896 * co + 16 * 3)) := hA'
        simp only [exec, hea, State.load64, hreg 8 (by decide), ite_true, Option.map_some]) ?_
    refine chunkFinish (selChunkTail_ok (setXmm_self _ _ _)
      (fun l hl' => by
        by_cases h2 : l < 2
        · rw [ite_eq_left (by omega_using [h2]), ← readW64_lane _ _ h2]
          exact hword l hl' (by omega_using [h2])
        · rw [ite_eq_right (by omega_using [h2]), readW64_hi _ (by omega_using [h2])])
      (fun l hl' => by rw [setXmm_ne _ _ (by decide)]; exact h7 l hl')
      (by rw [setXmm_ne _ _ (accX_ne4 3)]; exact ha))

theorem StMem.out {ws : List (BitVec 64)} {P : BitVec 32} {s t : State} {base : Addr} (h : StMem ws P s)
    (hs : Scr s base) (hsp : t.gpr .esp = s.gpr .esp) (hr : t.rd = s.rd) (hw : t.wr = s.wr) {o n : Nat}
    (ho : Outside base o n s.mem t.mem) (h2 : o + n ≤ 8192) : StMem ws P t :=
  h.frame hsp hr hw ((Outside.frame (base := base) (n := 8192) fun p hp => ho p (by
      rcases hp with hp | hp
      · exact absurd hp (Nat.not_lt_zero _)
      · exact Or.inr (by omega_using [hp, h2]))).mono fun r hr => List.mem_append_left _ (by
        rw [List.mem_singleton.mp hr]; exact hs.wr))

theorem StMem.congr {ws : List (BitVec 64)} {P : BitVec 32} {s t : State} (h : StMem ws P s)
    (hm : t.mem = s.mem) (hr : t.rd = s.rd) (hw : t.wr = s.wr) (hsp : t.gpr .esp = s.gpr .esp) : StMem ws P t :=
  ⟨h.fit, hr ▸ h.rd, hm ▸ h.words, by rw [hw, hsp]; exact h.far⟩

/-- `ebp` and `edx` to the entry before. -/
theorem scanTail_ok {s : State} {n : Nat} (hn : n < 16) (h6 : s.gpr .edx = BitVec.ofNat 32 (n + 1)) :
    WP isa (.block [.alu .sub .ebp (.imm 56), .alu .sub .edx (.imm 1)]) s fun t =>
      t.gpr .ebp = s.gpr .ebp - BitVec.ofNat 32 56 ∧ t.gpr .edx = BitVec.ofNat 32 n ∧
      t.zf = some (decide (n = 0)) ∧ Keeps [.ebp, .edx] s t ∧ t.mem = s.mem := by
  refine wp_alu (Or.inr (Or.inl rfl)) rfl fun x vx _ => ?_
  refine WP.mono (decEdx_ok (k := n) (by omega_using [hn]) (by rw [vx.other _ (by decide), h6]))
    fun t ⟨te, tk, tm, tz⟩ => ⟨?_, te, tz, (vx.rest (by decide)).trans (tk.mono (by decide)), by rw [tm, vx.mem]⟩
  rw [tk.1 .ebp (by decide), vx.gpr]
  rfl

/-- The mask of entry `n` broadcast into `xmm7`. -/
theorem selMaskX_ok (s : State) {d n : Nat} (hd : d < 16) (hn : n < 16)
    (h5 : s.gpr .ecx = BitVec.ofNat 32 (d + 1)) (h6 : s.gpr .edx = BitVec.ofNat 32 (n + 1)) :
    WP isa (.block (selMask ++ ([.xop (.movd .xmm7 .ebx), .xop (.pshufd .xmm7 .xmm7 0)] : List Instr))) s fun v =>
      (∀ l < 4, dword (v.xmm .xmm7) l = mask (decide (d = n))) ∧ (∀ r, r ≠ .xmm7 → v.xmm r = s.xmm r) ∧
      Keeps [.eax, .ebx] s v ∧ v.mem = s.mem := by
  rw [WP.block_append_iff]
  refine WP.mono (NoXmm.WP.keepX (by decide) (selMask_ok s hd hn h5 h6)) fun u ⟨⟨u4, uk, um⟩, ux⟩ => ?_
  refine VG.X86.Wp.cons rfl (VG.X86.Wp.cons rfl (WP.block_nil ⟨fun l hl => ?_, fun r hr => ?_, ⟨uk.1, uk.2⟩, um⟩))
  · simp only [XOp.exec, State.setXmm, ite_true]
    rw [u4]
    exact bcast_mask _ hl
  · simp only [XOp.exec, State.setXmm, ite_eq_right hr]
    rw [ux]

/-- **One entry**: coordinate `co` of entry `n`, at `P + 1792 c + 56 n`, ORed into the accumulators under
its mask; `ebp` and `edx` moved to the entry before it. -/
theorem scanStep_ok {s : State} {P : BitVec 32} (ht : StMem combWords P s) {c d n co : Nat}
    (hc : c < 3) (hco : co < 2) (hd : d < 16) (hn : n < 16)
    (h5 : s.gpr .ecx = BitVec.ofNat 32 (d + 1)) (h6 : s.gpr .edx = BitVec.ofNat 32 (n + 1))
    (hp : s.gpr .ebp = P + BitVec.ofNat 32 (1792 * c) + BitVec.ofNat 32 (56 * n))
    (ha : AccT c d (n + 1) co s) :
    WP isa (.block (scanStep (896 * co))) s fun t =>
      AccT c d n co t ∧ Keeps [.eax, .ebx, .ebp, .edx] s t ∧ t.mem = s.mem ∧
      t.gpr .ebp = s.gpr .ebp - BitVec.ofNat 32 56 ∧ t.gpr .edx = BitVec.ofNat 32 n ∧
      t.zf = some (decide (n = 0)) := by
  unfold scanStep
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (selMaskX_ok s hd hn h5 h6) fun v ⟨v7, vx, vk, vm⟩ => ?_
  rw [WP.block_append_iff]
  let inv := fun k (t : State) =>
    (∀ i < 4, if i < k then AccL c d n co i (t.xmm (accX i)) else AccL c d (n + 1) co i (t.xmm (accX i))) ∧
    (∀ l < 4, dword (t.xmm .xmm7) l = mask (decide (d = n))) ∧
    t.gpr = v.gpr ∧ t.mem = v.mem ∧ t.rd = v.rd ∧ t.wr = v.wr
  obtain step : ∀ k t, k < 4 → inv k t → WP isa (.block (selChunk (896 * co) k)) t (inv (k + 1)) := by
    intro k t hk ⟨ta, t7, tg, tm, tr, tw⟩
    have htt : StMem combWords P t := ht.congr (by rw [tm, vm]) (by rw [tr, vk.2.1]) (by rw [tw, vk.2.2])
      (by rw [tg, vk.1 _ (by decide)])
    refine WP.mono (selChunk_ok htt hc hco hn hk (by rw [tg, vk.1 _ (by decide), hp]) t7
      (by have := ta k hk; rwa [ite_eq_right (Nat.lt_irrefl _)] at this))
      fun u ⟨ua, ux, ug, um, ur, uw, _⟩ => ⟨fun i hi => ?_, fun l hl => ?_, ug.trans tg, um.trans tm, ur.trans tr,
        uw.trans tw⟩
    · by_cases hik : i = k
      · subst hik; rw [ite_eq_left (Nat.lt_succ_self _)]; exact ua
      · rw [ux _ (fun h => hik (accX_inj hi hk h)) (accX_ne4 i)]
        have := ta i hi
        by_cases hlt : i < k
        · rw [ite_eq_left hlt] at this; rw [ite_eq_left (by omega_using [hlt])]; exact this
        · rw [ite_eq_right hlt] at this; rw [ite_eq_right (by omega_using [hlt, hik])]; exact this
    · rw [ux _ (fun h => accX_ne7 k h.symm) (by decide)]; exact t7 l hl
  refine WP.mono (wp_range_flatMap (M := isa) (N := 4) inv step 4 (by decide) v
    ⟨fun i hi => by rw [ite_eq_right (Nat.not_lt_zero _), vx _ (accX_ne7 i)]; exact ha i hi, v7, rfl, rfl, rfl, rfl⟩)
    fun w ⟨wa, _, wg, wm, wr, ww⟩ => ?_
  have hw6 : w.gpr .edx = BitVec.ofNat 32 (n + 1) := by rw [wg, vk.1 _ (by decide), h6]
  refine WP.mono (NoXmm.WP.keepX (by decide) (scanTail_ok hn hw6)) fun t ⟨⟨tp, te, tz, tk, tm⟩, tx⟩ =>
    ⟨fun i hi => by rw [tx]; have := wa i hi; rwa [ite_eq_left hi] at this, ?_, by rw [tm, wm, vm], ?_, te, tz⟩
  · exact (vk.mono (by decide)).trans ((Keeps.mono (⟨fun r _ => by rw [wg], wr, ww⟩ : Keeps [] v w) (by decide)).trans
      (tk.mono (by decide)))
  · rw [tp, wg, vk.1 _ (by decide)]

/-- The accumulators zeroed, and `ecx`, `edx` and `ebp` set for entry 15. -/
theorem accZero_ok (s : State) {c d co : Nat} (hd : d < 16) {is : List Instr} {Q : State → Prop}
    (k : ∀ t, AccT c d 16 co t → t.gpr = s.gpr → t.mem = s.mem → t.rd = s.rd → t.wr = s.wr → WP isa (.block is) t Q) :
    WP isa (.block (accZero ++ is)) s Q := by
  refine VG.X86.Wp.cons rfl (VG.X86.Wp.cons rfl (VG.X86.Wp.cons rfl (VG.X86.Wp.cons rfl (k _ ?_ rfl rfl rfl rfl))))
  intro i hi
  refine accL_zero c d co i hd fun l _ => ?_
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [accX, XOp.exec, XBinOp.eval, State.setXmm] <;> simp [dword_zero]

theorem scanInit_ok {s : State} {c d co : Nat} (hd : d < 16) (h5 : s.gpr .ecx = BitVec.ofNat 32 d) :
    WP isa (.block scanInit) s fun t =>
      AccT c d 16 co t ∧ Keeps [.ecx, .edx, .ebp] s t ∧ t.mem = s.mem ∧
      t.gpr .ecx = BitVec.ofNat 32 (d + 1) ∧ t.gpr .edx = BitVec.ofNat 32 (15 + 1) ∧
      t.gpr .ebp = s.gpr .ebp + BitVec.ofNat 32 (56 * 15) := by
  unfold scanInit
  refine accZero_ok (c := c) (co := co) s hd fun u ua ug um ur uw => ?_
  refine WP.mono (NoXmm.WP.keepX
    (c := .block [.alu .add .ecx (.imm 1), .mov .edx (.imm 16), .alu .add .ebp (.imm (15 * 56))]) (by decide)
    (wp_alu (Or.inl rfl) rfl fun x1 v1 _ => wp_mov rfl fun x2 v2 =>
    wp_alu (Or.inl rfl) rfl fun t v3 _ => WP.block_nil (M := isa) (Q := fun (t : State) =>
      Keeps [.ecx, .edx, .ebp] u t ∧ t.mem = u.mem ∧ t.gpr .ecx = BitVec.ofNat 32 (d + 1) ∧
        t.gpr .edx = BitVec.ofNat 32 (15 + 1) ∧ t.gpr .ebp = u.gpr .ebp + BitVec.ofNat 32 (56 * 15))
      ⟨(v1.rest (by decide)).trans ((v2.rest (by decide)).trans (v3.rest (by decide))), by rw [v3.mem, v2.mem, v1.mem],
        by rw [v3.other _ (by decide), v2.other _ (by decide), v1.gpr]; rw [ug, h5]; exact add_ofNat _ _,
        by rw [v3.other _ (by decide), v2.gpr]; rfl,
        by rw [v3.gpr, v2.other _ (by decide), v1.other _ (by decide)]; rfl⟩))
    fun t ⟨⟨tk, tm, tc, te, tp⟩, tx⟩ => ⟨fun i hi => by rw [tx]; exact ua i hi,
      ⟨fun r hr => by rw [tk.1 r hr, ug], by rw [tk.2.1, ur], by rw [tk.2.2, uw]⟩, by rw [tm, um], tc, te,
      by rw [tp, ug]⟩

private theorem ne_evalS {t : State} {b : Bool} (h : t.zf = some b) : isa.eval .ne t = some (!b) := by
  simp only [eval, h, Option.map_some]

/-- **A coordinate's loop**: entries 15 down to 0, ORed into the accumulators. -/
theorem scanLoop_ok {s : State} {P : BitVec 32} (ht : StMem combWords P s) {c d co : Nat}
    (hc : c < 3) (hco : co < 2) (hd : d < 16)
    (h5 : s.gpr .ecx = BitVec.ofNat 32 (d + 1)) (h6 : s.gpr .edx = BitVec.ofNat 32 (15 + 1))
    (hp : s.gpr .ebp = P + BitVec.ofNat 32 (1792 * c) + BitVec.ofNat 32 (56 * 15)) (ha : AccT c d 16 co s) :
    WP isa (.loop (.block (scanStep (896 * co))) .ne) s fun t =>
      AccT c d 0 co t ∧ Keeps [.eax, .ebx, .ebp, .edx] s t ∧ t.mem = s.mem ∧
      t.gpr .ebp = P + BitVec.ofNat 32 (1792 * c) - BitVec.ofNat 32 56 := by
  refine WP.loop (M := isa) (body := .block (scanStep (896 * co))) (c := .ne)
    (fun m (t : State) => m < 16 ∧ AccT c d (m + 1) co t ∧ Keeps [.eax, .ebx, .ebp, .edx] s t ∧ t.mem = s.mem ∧
      t.gpr .ecx = BitVec.ofNat 32 (d + 1) ∧ t.gpr .edx = BitVec.ofNat 32 (m + 1) ∧
      t.gpr .ebp = P + BitVec.ofNat 32 (1792 * c) + BitVec.ofNat 32 (56 * m)) ?_ 15 s
    ⟨by decide, ha, Keeps.refl _ _, rfl, h5, h6, hp⟩
  intro m t ⟨hm, ta, tk, tm, tc, te, tp⟩
  have htt : StMem combWords P t := ht.congr tm tk.2.1 tk.2.2 (tk.1 _ (by decide))
  refine WP.mono (scanStep_ok htt hc hco hd hm tc te tp ta) fun u ⟨ua, uk, um, up, ue, uz⟩ => ?_
  rw [ne_evalS uz]
  by_cases hm0 : m = 0
  · subst hm0
    refine .inl ⟨rfl, ua, tk.trans uk, um.trans tm, ?_⟩
    rw [up, tp, show BitVec.ofNat 32 (56 * 0) = 0#32 from rfl, BitVec.add_zero]
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega_using [hm0]⟩
    refine .inr ⟨by simp, m', by omega_using [], by omega_using [hm], ua, tk.trans uk, um.trans tm,
      (uk.1 _ (by decide)).trans tc, ue, ?_⟩
    rw [up, tp, show 56 * (m' + 1) = 56 * m' + 56 by omega_using []]
    exact sub_ofNat _ _ _

theorem qword_lo (x : BitVec 128) : (x.extractLsb' 0 64).setWidth 32 = dword x 0 := by
  ext i hi
  simp only [dword, BitVec.getElem_setWidth, BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  rw [decide_eq_true (by omega_using [hi] : i < 64), Bool.true_and]

theorem qword_hi (x : BitVec 128) : (x.extractLsb' 0 64).extractLsb' 32 32 = dword x 1 := by
  ext i hi
  simp only [dword, BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  rw [decide_eq_true (by omega_using [hi] : 32 + i < 64), Bool.true_and]
  congr 1
  omega_using []

theorem readW_self128 (m : Mem) (a : Addr) (v : BitVec 128) : (m.writeW a v).readW a 128 = v :=
  Mem.readW_writeW_self m a 16 v (by decide)

theorem readW_self64 (m : Mem) (a : Addr) (v : BitVec 64) : (m.writeW a v).readW a 64 = v :=
  Mem.readW_writeW_self m a 8 v (by decide)

/-- A write of `w / 8` bytes at `d` leaves the rest of the working space. -/
theorem writeW_outsideN (m : Mem) (base : Addr) {d w : Nat} (v : BitVec w) (h : d + w / 8 ≤ 8192) :
    Outside base d (w / 8) m (m.writeW (off base d) v) := by
  intro x hx
  simp only [Mem.writeW]
  apply Mem.write_apply
  rw [Offset.lt_iff x base (by omega_using [h])]
  simp only [ofs] at hx
  omega_using [hx]

/-- **The accumulators' store** into the slot at `o`. -/
theorem accStore_ok {s : State} {base : Addr} (hs : Scr s base) {o : Nat} (ho : o + 56 ≤ 4096) :
    WP isa (.block (accStore o)) s fun t =>
      (∀ j < 14, word t.mem base (o + 4 * j) = dword (s.xmm (accX (j / 4))) (j % 4)) ∧
      Outside base o 56 s.mem t.mem ∧ t.gpr = s.gpr ∧ t.xmm = s.xmm ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  unfold accStore
  let m1 := s.mem.writeW (off base o) (s.xmm .xmm0)
  let m2 := m1.writeW (off base (o + 16)) (s.xmm .xmm1)
  let m3 := m2.writeW (off base (o + 32)) (s.xmm .xmm2)
  let m4 := m3.writeW (off base (o + 48)) ((s.xmm .xmm3).extractLsb' 0 64)
  refine VG.X86.Wp.cons (s' := { s with mem := m1 })
    (by simp only [exec, hs.ea (by omega_using [ho] : o < 8192), State.store128,
      hs.write (d := o) (n := 16) (by omega_using [ho]), ite_true]; rfl) ?_
  refine VG.X86.Wp.cons (s' := { s with mem := m2 })
    (by simp only [exec, (show Scr { s with mem := m1 } base from ⟨hs.edi, hs.wr, hs.nowrap⟩).ea (by omega_using [ho] : o + 16 < 8192), State.store128,
      (show Scr { s with mem := m1 } base from ⟨hs.edi, hs.wr, hs.nowrap⟩).write (d := o + 16) (n := 16) (by omega_using [ho]), ite_true]; rfl) ?_
  refine VG.X86.Wp.cons (s' := { s with mem := m3 })
    (by simp only [exec, (show Scr { s with mem := m2 } base from ⟨hs.edi, hs.wr, hs.nowrap⟩).ea (by omega_using [ho] : o + 32 < 8192), State.store128,
      (show Scr { s with mem := m2 } base from ⟨hs.edi, hs.wr, hs.nowrap⟩).write (d := o + 32) (n := 16) (by omega_using [ho]), ite_true]; rfl) ?_
  refine VG.X86.Wp.cons (s' := { s with mem := m4 })
    (by simp only [exec, (show Scr { s with mem := m3 } base from ⟨hs.edi, hs.wr, hs.nowrap⟩).ea (by omega_using [ho] : o + 48 < 8192), State.store64,
      (show Scr { s with mem := m3 } base from ⟨hs.edi, hs.wr, hs.nowrap⟩).write (d := o + 48) (n := 8) (by omega_using [ho]), ite_true]; rfl) ?_
  have o1 : Outside base o 16 s.mem m1 := writeW_outsideN (d := o) (w := 128) s.mem base _ (by omega_using [ho])
  have o2 : Outside base (o + 16) 16 m1 m2 := writeW_outsideN (d := o + 16) (w := 128) m1 base _ (by omega_using [ho])
  have o3 : Outside base (o + 32) 16 m2 m3 := writeW_outsideN (d := o + 32) (w := 128) m2 base _ (by omega_using [ho])
  have o4 : Outside base (o + 48) 8 m3 m4 := writeW_outsideN (d := o + 48) (w := 64) m3 base _ (by omega_using [ho])
  refine WP.block_nil ⟨fun j hj => ?_, ?_, rfl, rfl, rfl, rfl⟩
  · obtain ⟨i, l, hl, rfl⟩ : ∃ i l, l < 4 ∧ j = 4 * i + l := ⟨j / 4, j % 4, Nat.mod_lt _ (by decide), by omega_using []⟩
    rw [show (4 * i + l) / 4 = i by omega_using [hl], show (4 * i + l) % 4 = l by omega_using [hl]]
    have e : ∀ e, 16 * i = e → off base (o + 4 * (4 * i + l)) = off base (o + e) + BitVec.ofNat 64 (4 * l) :=
      fun e h => by rw [Offset.add_add, ← h, show o + 16 * i + 4 * l = o + 4 * (4 * i + l) by omega_using []]
    rcases (by omega_using [hj, hl] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [o4.word (by omega_using [hl]) (by omega_using [ho, hl]), o3.word (by omega_using [hl]) (by omega_using [ho, hl]),
        o2.word (by omega_using [hl]) (by omega_using [ho, hl])]
      show (s.mem.writeW (off base o) (s.xmm .xmm0)).readW (off base (o + 4 * (4 * 0 + l))) 32 = _
      rw [e 0 rfl, Nat.add_zero, readW128_lane _ _ hl, readW_self128]
      rfl
    · rw [o4.word (by omega_using [hl]) (by omega_using [ho, hl]), o3.word (by omega_using [hl]) (by omega_using [ho, hl])]
      show (m1.writeW (off base (o + 16)) (s.xmm .xmm1)).readW (off base (o + 4 * (4 * 1 + l))) 32 = _
      rw [e 16 rfl, readW128_lane _ _ hl, readW_self128]
      rfl
    · rw [o4.word (by omega_using [hl]) (by omega_using [ho, hl])]
      show (m2.writeW (off base (o + 32)) (s.xmm .xmm2)).readW (off base (o + 4 * (4 * 2 + l))) 32 = _
      rw [e 32 rfl, readW128_lane _ _ hl, readW_self128]
      rfl
    · show (m3.writeW (off base (o + 48)) ((s.xmm .xmm3).extractLsb' 0 64)).readW (off base (o + 4 * (4 * 3 + l))) 32 = _
      rw [e 48 rfl]
      rcases (by omega_using [hj] : l = 0 ∨ l = 1) with rfl | rfl
      · rw [show 4 * 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
          Mem.readW_lo32 (readW_self64 _ _ _)]
        exact qword_lo _
      · rw [Mem.readW_hi32 (readW_self64 _ _ _)]
        exact qword_hi _
  · exact (o1.mono (by omega_using []) (by omega_using [])).trans
      ((o2.mono (by omega_using []) (by omega_using [])).trans
        ((o3.mono (by omega_using []) (by omega_using [])).trans (o4.mono (by omega_using []) (by omega_using []))))

theorem sub56_add (x : BitVec 32) : x - BitVec.ofNat 32 56 + BitVec.ofNat 32 (16 * 56) = x + BitVec.ofNat 32 (56 * 15) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega_using [x.isLt]

/-- The slots after a selection of entry `(x, y)`. -/
def selEnvT (q : Spec.X448.Fe × Spec.X448.Fe) (e : Env) : Env :=
  Fun.update (Fun.update e 8 q.1) 9 q.2

/-- Code that writes only slots 8 and 9 keeps the working space but the slots. -/
theorem sel_wsOut {base : Addr} {m m' : Mem} (h : Outside base (slot 8) 240 m m') : WsOut2 base 64 2816 ACC 512 m m' :=
  fun p _ hp _ => h p (by have h8 : slot 8 = 1088 := rfl; omega_using [hp, h8])

/-- Slots 8 and 9 hold the entry, and the rest is kept. -/
theorem selEnv_of {s t : State} {base : Addr} {c d : Nat}
    (hw : ∀ co < 2, ∀ j < 14, word t.mem base (slot (8 + co) + 4 * j) = BitVec.ofNat 32 (tblLimb c d co j))
    (tm : Outside base (slot 8) 240 s.mem t.mem) (tk : Keeps workRegs s t) :
    Keep base s t ∧ E t.mem base = selEnvT (Impl.Ed448.HComb53.table c d) (E s.mem base) := by
  obtain lx : ∀ j < 14, limbs t.mem base (slot 8) j = (Impl.Ed448.HComb53.table c d).1.val / 2 ^ (32 * j) % 2 ^ 32 :=
    fun j hj => by
      change (word t.mem base (slot (8 + 0) + 4 * j)).toNat = _
      rw [hw 0 (by decide) j hj, BitVec.toNat_ofNat, tblLimb, Nat.mod_mod]
      rfl
  obtain ly : ∀ j < 14, limbs t.mem base (slot 9) j = (Impl.Ed448.HComb53.table c d).2.val / 2 ^ (32 * j) % 2 ^ 32 :=
    fun j hj => by
      change (word t.mem base (slot (8 + 1) + 4 * j)).toNat = _
      rw [hw 1 (by decide) j hj, BitVec.toNat_ofNat, tblLimb, Nat.mod_mod]
      rfl
  obtain other : ∀ i : Index, i ≠ 8 → i ≠ 9 → ∀ j < 14,
      limbs t.mem base (slot i.val) j = limbs s.mem base (slot i.val) j := fun i h8' h9' j hj => by
    have e8 := slot_sep h8'
    have e9 := slot_sep h9'
    have hi := slot_bound i
    change slot i.val + 56 ≤ 3584 at hi
    exact tm.limbs (by change slot i.val + 56 ≤ slot 8 ∨ slot 8 + 56 ≤ slot i.val at e8
                       change slot i.val + 56 ≤ slot 9 ∨ slot 9 + 56 ≤ slot i.val at e9
                       simp only [slot] at e8 e9 ⊢
                       omega_using [e8, e9]) (by omega_using [hi]) hj
  refine ⟨⟨tk, sel_wsOut tm⟩, ?_⟩
  funext i
  by_cases i9 : i = 9
  · subst i9; rw [selEnvT, Fun.update_self]; exact F_digits _ ly
  · rw [selEnvT, Fun.update_of_ne i9]
    by_cases i8 : i = 8
    · subst i8; rw [Fun.update_self]; exact F_digits _ lx
    · rw [Fun.update_of_ne i8]
      exact congrArg Proof.X448.toFe (num_congr (other i i8 i9))

/-- The accumulators' words, after all 16 entries. -/
theorem accT_word {c d co : Nat} {t : State} (h : AccT c d 0 co t) {j : Nat} (hj : j < 14) :
    dword (t.xmm (accX (j / 4))) (j % 4) = BitVec.ofNat 32 (tblLimb c d co j) := by
  rw [h (j / 4) (by omega_using [hj]) (j % 4) (Nat.mod_lt _ (by decide)), Nat.div_add_mod,
    ite_eq_left ⟨hj, Nat.zero_le _⟩]

/-- The middle block: `x` into slot 8, the accumulators zeroed, and `edx` and `ebp` back at entry 15. -/
theorem scanMid_ok {s : State} {base : Addr} (hs : Scr s base) {c d : Nat} (hd : d < 16) :
    WP isa (.block scanMid) s fun y =>
      AccT c d 16 1 y ∧ Keeps [.edx, .ebp] s y ∧ Outside base (slot 8) 56 s.mem y.mem ∧
      (∀ j < 14, word y.mem base (slot 8 + 4 * j) = dword (s.xmm (accX (j / 4))) (j % 4)) ∧
      y.gpr .edx = BitVec.ofNat 32 (15 + 1) ∧ y.gpr .ebp = s.gpr .ebp + BitVec.ofNat 32 (16 * 56) := by
  have h8 : slot 8 = 1088 := rfl
  unfold scanMid
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (accStore_ok hs (o := slot 8) (by omega_using [h8])) fun w ⟨wf, wo, wg, _, wr, ww⟩ => ?_
  refine accZero_ok (c := c) (co := 1) w hd fun x xa xg xm xr xw => ?_
  refine WP.mono (NoXmm.WP.keepX (c := .block [.mov .edx (.imm 16), .alu .add .ebp (.imm (16 * 56))]) (by decide)
    (wp_mov rfl fun x2 v2 => wp_alu (Or.inl rfl) rfl fun y v3 _ =>
      WP.block_nil (M := isa) (Q := fun (y : State) => Keeps [.edx, .ebp] x y ∧ y.mem = x.mem ∧
        y.gpr .edx = BitVec.ofNat 32 (15 + 1) ∧ y.gpr .ebp = x.gpr .ebp + BitVec.ofNat 32 (16 * 56))
      ⟨(v2.rest (by decide)).trans (v3.rest (by decide)), by rw [v3.mem, v2.mem],
        by rw [v3.other _ (by decide), v2.gpr]; rfl, by rw [v3.gpr, v2.other _ (by decide)]; rfl⟩))
    fun y ⟨⟨yk, ym, ye, yp⟩, yx⟩ => ⟨fun i hi => by rw [yx]; exact xa i hi,
      ⟨fun r hr => by rw [yk.1 r hr, xg, wg], by rw [yk.2.1, xr, wr], by rw [yk.2.2, xw, ww]⟩,
      by rw [ym, xm]; exact wo, fun j hj => by rw [ym, xm]; exact wf j hj, ye, by rw [yp, xg, wg]⟩

/-- **The scan**: the entry of index `d` of comb `c`'s table, at `P + 1792 c` in `ebp`, into slots 8
and 9, every entry read, `x` and then `y` from entry 15 down to 0. -/
theorem selScan_ok {s : State} {base : Addr} {P : BitVec 32} (hs : Scr s base) (ht : StMem combWords P s)
    {c d : Nat} (hc : c < 3) (hd : d < 16) (h5 : s.gpr .ecx = BitVec.ofNat 32 d)
    (hp : s.gpr .ebp = P + BitVec.ofNat 32 (1792 * c)) :
    WP isa scan s fun t => Keep base s t ∧
      E t.mem base = selEnvT (Impl.Ed448.HComb53.table c d) (E s.mem base) := by
  have h8 : slot 8 = 1088 := rfl
  have h9 : slot 9 = 1216 := rfl
  unfold scan
  rw [WP.seq_iff]
  refine WP.mono (scanInit_ok (c := c) (co := 0) hd h5) fun u ⟨ua, uk, um, uc, ue, up⟩ => ?_
  rw [WP.seq_iff]
  have hu : StMem combWords P u := ht.congr um uk.2.1 uk.2.2 (uk.1 _ (by decide))
  refine WP.mono (scanLoop_ok (co := 0) hu hc (by decide) hd uc ue (by rw [up, hp]) ua)
    fun v ⟨va, vk, vm, vp⟩ => ?_
  rw [WP.seq_iff]
  have kv : Keeps workRegs s v := (uk.mono (by decide)).trans (vk.mono (by decide))
  refine WP.mono (scanMid_ok (c := c) (hs.of_keeps kv (by decide)) hd) fun y ⟨ya, yk, oy', yw, ye, yp⟩ => ?_
  rw [WP.seq_iff]
  have gy : ∀ r, r ≠ .edx → r ≠ .ebp → y.gpr r = v.gpr r := fun r h1 h2 => yk.1 r (by simp [h1, h2])
  have oy : Outside base (slot 8) 56 s.mem y.mem := by rw [vm, um] at oy'; exact oy'
  have ry : y.rd = s.rd := by rw [yk.2.1, kv.2.1]
  have wy : y.wr = s.wr := by rw [yk.2.2, kv.2.2]
  have spy : y.gpr .esp = s.gpr .esp := by rw [gy _ (by decide) (by decide), kv.1 _ (by decide)]
  have hy : StMem combWords P y := ht.out hs spy ry wy oy (by omega_using [h8])
  have cy : y.gpr .ecx = BitVec.ofNat 32 (d + 1) := by rw [gy _ (by decide) (by decide), vk.1 _ (by decide), uc]
  have py : y.gpr .ebp = P + BitVec.ofNat 32 (1792 * c) + BitVec.ofNat 32 (56 * 15) := by
    rw [yp, vp, sub56_add]
  refine WP.mono (scanLoop_ok (co := 1) hy hc (by decide) hd cy ye py ya)
    fun z ⟨za, zk, zm, _⟩ => ?_
  have ky : Keeps workRegs s y := ⟨fun r hr => by
      rw [gy r (fun h => hr (by rw [h]; decide)) (fun h => hr (by rw [h]; decide)), kv.1 r hr], ry, wy⟩
  have kz : Keeps workRegs s z := ky.trans (zk.mono (by decide))
  refine WP.mono (accStore_ok (hs.of_keeps kz (by decide)) (o := slot 9) (by omega_using [h9]))
    fun t ⟨tf, tO, tg, _, tr, tw⟩ => ?_
  refine selEnv_of (fun co hco j hj => ?_) ?_ ⟨fun r hr => by rw [tg, kz.1 r hr], by rw [tr, kz.2.1], by rw [tw, kz.2.2]⟩
  · rcases (by omega_using [hco] : co = 0 ∨ co = 1) with rfl | rfl
    · rw [show slot (8 + 0) = slot 8 from rfl, tO.word (by omega_using [h8, h9, hj]) (by omega_using [h8, hj]), zm,
        yw j hj]
      exact accT_word va hj
    · rw [show slot (8 + 1) = slot 9 from rfl, tf j hj]
      exact accT_word za hj
  · rw [← zm] at oy
    exact (oy.mono (by omega_using []) (by omega_using [h8])).trans (tO.mono (by omega_using [h8, h9]) (by omega_using [h8, h9]))

/-! ## The digit -/

/-- One tooth: `ecx := 2 ecx + (b ⊕ top ⊕ 1)`, `b` the byte at `ebp + o`. -/
def digStepCode (o : Nat) : List Instr :=
  [.alu .add .ecx (.reg .ecx), .movzx8 .eax (at_ .ebp o), .alu .xor .eax (.reg .ebx),
    .alu .xor .eax (.imm 1), .alu .add .ecx (.reg .eax)]

theorem digitT_eq : digitT = ([.movzx8 .ebx (at_ .ebp 124), .mov .ecx (.imm 0)] : List Instr) ++
    (digStepCode 93 ++ (digStepCode 62 ++ (digStepCode 31 ++ digStepCode 0))) := rfl

theorem digStep_ok {s : State} {base : Addr} (hs : Scr s base) {d o : Nat} (hdo : d + o < 8192)
    (hp : s.gpr .ebp = s.gpr .edi + BitVec.ofNat 32 d) :
    WP isa (.block (digStepCode o)) s fun t =>
      t.gpr .ecx = s.gpr .ecx + s.gpr .ecx + (((s.mem (off base (d + o))).setWidth 32 ^^^ s.gpr .ebx) ^^^ 1) ∧
      Keeps [.eax, .ecx] s t ∧ t.mem = s.mem := by
  unfold digStepCode
  refine wp_alu (Or.inl rfl) rfl fun u1 v1 _ => ?_
  have hs1 := hs.of_upd v1 (by decide)
  refine wp_load8 (hs1.ea_ptr (by rw [v1.other _ (by decide), v1.other _ (by decide), hp]) hdo)
    (by rw [v1.rd, v1.wr]; exact hs.read (by omega_using [hdo])) fun u2 v2 => ?_
  refine wp_alu (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) rfl fun u3 v3 _ => ?_
  refine wp_alu (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) rfl fun u4 v4 _ => ?_
  refine wp_alu (Or.inl rfl) rfl fun t ht _ => WP.block_nil ⟨?_, ?_, ?_⟩
  · rw [ht.gpr]; change u4.gpr .ecx + u4.gpr .eax = _
    rw [v4.gpr, v4.other .ecx (by decide)]; change u3.gpr .ecx + (u3.gpr .eax ^^^ 1) = _
    rw [v3.gpr, v3.other .ecx (by decide)]; change u2.gpr .ecx + ((u2.gpr .eax ^^^ u2.gpr .ebx) ^^^ 1) = _
    rw [v2.gpr, v2.other .ecx (by decide), v2.other .ebx (by decide), v1.gpr, v1.other .ebx (by decide), v1.mem]
    rfl
  · exact (v1.rest (by decide)).trans ((v2.rest (by decide)).trans ((v3.rest (by decide)).trans
      ((v4.rest (by decide)).trans (ht.rest (by decide)))))
  · rw [ht.mem, v4.mem, v3.mem, v2.mem, v1.mem]

theorem dig_val : ∀ b0 < 2, ∀ b1 < 2, ∀ b2 < 2, ∀ b3 < 2, ∀ tp < 2,
    (let x := fun b : Nat => ((BitVec.ofNat 8 b).setWidth 32 ^^^ (BitVec.ofNat 8 tp).setWidth 32) ^^^ (1 : BitVec 32)
     let c3 := (0 : BitVec 32) + 0 + x b3
     let c2 := c3 + c3 + x b2
     let c1 := c2 + c2 + x b1
     c1 + c1 + x b0) =
      BitVec.ofNat 32 ((((0 + (1 - (b0 ^^^ tp)) * 2 ^ 0) + (1 - (b1 ^^^ tp)) * 2 ^ 1) +
        (1 - (b2 ^^^ tp)) * 2 ^ 2) + (1 - (b3 ^^^ tp)) * 2 ^ 3) := by
  decide

/-- **The digit**: comb `c`'s index at column `j`, from the bits at `[BP]`. -/
theorem combDigitT_ok {s : State} {base : Addr} (hs : Scr s base) {k c j : Nat} (hc : c < 3) (hj : j < 31)
    (p1 : s.gpr .ebp = s.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c)) (hb : CombBits base k s.mem) :
    WP isa (.block digitT) s fun t =>
      t.gpr .ecx = BitVec.ofNat 32 (HComb.idx 5 31 k c j) ∧
      Keeps [.eax, .ebx, .ecx] s t ∧ t.mem = s.mem := by
  have hB : BITS = 3072 := rfl
  obtain bm : ∀ m < 5, s.mem (off base (BITS + j + 155 * c + 31 * m)) =
      BitVec.ofNat 8 (bit k ((c * 5 + m) * 31 + j)) := fun m hm => by
    rw [show BITS + j + 155 * c + 31 * m = BITS + ((c * 5 + m) * 31 + j) by omega_using []]
    exact hb _ (by omega_using [hc, hj, hm])
  rw [digitT_eq, WP.block_append_iff]
  refine wp_load8 (hs.ea_ptr (d := BITS + j + 155 * c) (k := 124) p1 (by omega_using [hB, hc, hj])) (hs.read (by omega_using [hB, hc, hj])) fun u2 v2 => ?_
  refine wp_mov rfl fun u3 v3 => WP.block_nil ?_
  have k3 : Keeps [.eax, .ebx, .ecx] s u3 := (v2.rest (by decide)).trans (v3.rest (by decide))
  have m3 : u3.mem = s.mem := by rw [v3.mem, v2.mem]
  have hs3 := hs.of_keeps k3 (by decide)
  have p3 : u3.gpr .ebp = u3.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c) := by
    rw [v3.other _ (by decide), v2.other _ (by decide), v3.other _ (by decide), v2.other _ (by decide), p1]
  have x3 : u3.gpr .ebx = (BitVec.ofNat 8 (bit k ((c * 5 + 4) * 31 + j))).setWidth 32 := by
    rw [v3.other _ (by decide), v2.gpr, ← bm 4 (by decide)]
  have c3 : u3.gpr .ecx = 0 := v3.gpr
  -- The four teeth, from 3 down.
  have step : ∀ (m : Nat) (u : State), m < 4 → Scr u base → Keeps [.eax, .ebx, .ecx] s u → u.mem = s.mem →
      u.gpr .ebp = u.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c) →
      WP isa (.block (digStepCode (31 * m))) u fun t =>
        t.gpr .ecx = u.gpr .ecx + u.gpr .ecx +
          (((BitVec.ofNat 8 (bit k ((c * 5 + m) * 31 + j))).setWidth 32 ^^^ u.gpr .ebx) ^^^ 1) ∧
        Keeps [.eax, .ebx, .ecx] s t ∧ t.mem = s.mem ∧
        t.gpr .ebp = t.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c) ∧ t.gpr .ebx = u.gpr .ebx :=
    fun m u hm hsu ku mu pu => WP.mono (digStep_ok hsu (by omega_using [hB, hc, hj, hm]) pu) fun t ⟨tc, tk, tm⟩ =>
      ⟨by rw [tc, mu, bm m (by omega_using [hm])], ku.trans (tk.mono (by simp)), tm.trans mu,
        by rw [tk.1 _ (by decide), tk.1 _ (by decide), pu], tk.1 _ (by decide)⟩
  rw [WP.block_append_iff]
  refine WP.mono (step 3 u3 (by decide) hs3 k3 m3 p3) fun u4 ⟨c4, k4, m4, p4, x4⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (step 2 u4 (by decide) (hs.of_keeps k4 (by decide)) k4 m4 p4) fun u5 ⟨c5, k5, m5, p5, x5⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (step 1 u5 (by decide) (hs.of_keeps k5 (by decide)) k5 m5 p5) fun u6 ⟨c6, k6, m6, p6, x6⟩ => ?_
  refine WP.mono (step 0 u6 (by decide) (hs.of_keeps k6 (by decide)) k6 m6 p6) fun t ⟨ct, kt, mt, _, _⟩ =>
    ⟨?_, kt, mt⟩
  rw [ct, c6, c5, c4, x6, x5, x4, x3, c3]
  have l := fun p => HComb.bit_lt k p
  rw [show HComb.idx 5 31 k c j = (((0 + (1 - (bit k ((c * 5 + 0) * 31 + j) ^^^ top 5 31 k c j)) * 2 ^ 0) +
      (1 - (bit k ((c * 5 + 1) * 31 + j) ^^^ top 5 31 k c j)) * 2 ^ 1) +
      (1 - (bit k ((c * 5 + 2) * 31 + j) ^^^ top 5 31 k c j)) * 2 ^ 2) +
      (1 - (bit k ((c * 5 + 3) * 31 + j) ^^^ top 5 31 k c j)) * 2 ^ 3 from rfl]
  exact dig_val _ (l _) _ (l _) _ (l _) _ (l _) _ (l _)

theorem combDigit_ok {s : State} {base : Addr} (hs : Scr s base) {k c j : Nat} (hc : c < 3) (hj : j < 31)
    (hp : word s.mem base BP = s.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c)) (hb : CombBits base k s.mem) :
    WP isa (.block digit) s fun t =>
      t.gpr .ecx = BitVec.ofNat 32 (HComb.idx 5 31 k c j) ∧
      Keeps [.eax, .ebx, .ecx, .ebp] s t ∧ t.mem = s.mem := by
  unfold digit
  refine load_ok hs (by decide) fun u v => ?_
  refine WP.mono (combDigitT_ok (k := k) (hs.of_upd v (by decide)) hc hj (by rw [v.gpr, v.other _ (by decide), hp])
    (by rw [v.mem]; exact hb)) fun t ⟨tc, tk, tm⟩ => ⟨tc, (v.rest (by decide)).trans (tk.mono (by simp)), by rw [tm, v.mem]⟩

/-- **The selection**: the index from the bits at `[BP]`, the table at `[TP]`, and the scan of its
entries, before the code `R`. -/
theorem combSelect_ok {s : State} {base : Addr} {P : BitVec 32} (hs : Scr s base) (ht : TblAt base P s)
    {k c j : Nat} (hc : c < 3) (hj : j < 31)
    (hp : word s.mem base BP = s.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c))
    (htp : word s.mem base TP = P + BitVec.ofNat 32 (1792 * c)) (hb : CombBits base k s.mem)
    {R : Prog isa} {Q : State → Prop}
    (hR : ∀ t, Keep base s t →
      E t.mem base = selEnvT (Impl.Ed448.HComb53.table c (HComb.idx 5 31 k c j)) (E s.mem base) → WP isa R t Q) :
    WP isa (.seq (.block ([ld .ebp BP] ++ digitT ++ [ld .ebp TP])) (.seq scan R)) s Q := by
  rw [WP.seq_iff, WP.block_append_iff]
  refine WP.mono (combDigit_ok hs hc hj hp hb) fun u ⟨uc, uk, um⟩ => ?_
  have hsu := hs.of_keeps uk (by decide)
  refine load_ok hsu (by decide) fun v hv => WP.block_nil (WP.seq ?_)
  have kv : Keeps workRegs s v := (uk.mono (by decide)).trans (hv.rest (by decide))
  have mv : v.mem = s.mem := by rw [hv.mem, um]
  have pv : v.gpr .ebp = P + BitVec.ofNat 32 (1792 * c) := by rw [hv.gpr, um, htp]
  have tv : StMem combWords P v := ht.toStMem.congr mv kv.2.1 kv.2.2 (kv.1 _ (by decide))
  refine WP.mono (selScan_ok (hs.of_keeps kv (by decide)) tv hc (idx_lt' k c j) (by rw [hv.other _ (by decide), uc]) pv)
    fun t ⟨kt, et⟩ => hR t (Keep.trans ⟨kv, by rw [mv]; exact WsOut2.refl _ _ _ _ _ _⟩ kt) (by rw [et, mv])
where
  idx_lt' (k c j : Nat) : HComb.idx 5 31 k c j < 16 := VG.Proof.Ed448.HComb.idx_lt 5 31 k c j

theorem bit_mask : ∀ b < 2, (BitVec.ofNat 8 b).setWidth 32 - (1 : BitVec 32) = mask (decide (b = 0)) := by decide

/-- **The negation**, from `ebp`: the entry's `x` negated (swapped with slot 12's) if the top bit is 0. -/
theorem combNegateT_ok {s : State} {base : Addr} (hs : Scr s base) {k c j : Nat} (hc : c < 3) (hj : j < 31)
    (p1 : s.gpr .ebp = s.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c)) (hb : CombBits base k s.mem) :
    WP isa (.block negateT) s fun t => Keep base s t ∧
      E t.mem base = opSwap 8 12 (decide (top 5 31 k c j = 0)) (E s.mem base) := by
  have hB : BITS = 3072 := rfl
  unfold negateT
  simp only [List.cons_append, List.nil_append]
  refine wp_load8 (hs.ea_ptr (d := BITS + j + 155 * c) (k := 124) p1 (by omega_using [hB, hc, hj]))
    (hs.read (by omega_using [hB, hc, hj])) fun u2 v2 => ?_
  refine wp_alu (Or.inr (Or.inl rfl)) rfl fun s3 h3 _ => ?_
  have k3 : Keeps workRegs s s3 := (v2.rest (by decide)).trans (h3.rest (by decide))
  have m3 : s3.mem = s.mem := by rw [h3.mem, v2.mem]
  have x3 : s3.gpr .ebx = mask (decide (top 5 31 k c j = 0)) := by
    rw [h3.gpr]; change u2.gpr .ebx - 1 = _
    rw [v2.gpr, show BITS + j + 155 * c + 124 = BITS + ((c * 5 + (5 - 1)) * 31 + j) by omega_using [],
      hb _ (by omega_using [hc, hj])]
    exact bit_mask _ (HComb.bit_lt _ _)
  refine WP.mono (cswapE (hs.of_keeps k3 (by decide)) 8 12 (by decide) x3) fun t ⟨kt, _, et⟩ => ⟨?_, by rw [et, m3]⟩
  exact Keep.trans ⟨k3, by rw [m3]; exact WsOut2.refl _ _ _ _ _ _⟩ kt

/-- **The negation**, from the bits at `[BP]`. -/
theorem combNegate_ok {s : State} {base : Addr} (hs : Scr s base) {k c j : Nat} (hc : c < 3) (hj : j < 31)
    (hp : word s.mem base BP = s.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c)) (hb : CombBits base k s.mem) :
    WP isa (.block negate) s fun t => Keep base s t ∧
      E t.mem base = opSwap 8 12 (decide (top 5 31 k c j = 0)) (E s.mem base) := by
  unfold negate
  rw [WP.block_append_iff]
  refine load_ok hs (by decide) fun u v => WP.block_nil ?_
  refine WP.mono (combNegateT_ok (k := k) (hs.of_upd v (by decide)) hc hj (by rw [v.gpr, v.other _ (by decide), hp])
    (by rw [v.mem]; exact hb)) fun t ⟨kt, et⟩ => ⟨Keep.trans ⟨v.rest (by decide), by rw [v.mem]; exact WsOut2.refl _ _ _ _ _ _⟩ kt,
      by rw [et, v.mem]⟩

/-! ## The addition -/

/-- `addAff 0 1 2` as X448's field operations on slots. -/
def affFields : List FieldOp := [
  .mul 12 2 2, .mul 13 0 8, .mul 14 1 9, .mul 15 13 14, .mulSmall 15 15, .add 16 0 1, .add 17 8 9, .mul 16 16 17,
  .sub 16 16 13, .sub 16 16 14, .sub 17 14 13, .add 18 12 15, .sub 12 12 15, .mul 13 2 18, .mul 0 13 16,
  .mul 13 2 12, .mul 1 13 17, .mul 2 18 12]

theorem affFields_impl : addAff 0 1 2 = affFields.map FieldOp.impl := by decide +kernel

theorem neg_impl : ([.sub (slot 12) (slot 21) (slot 8)] : List Impl.X448.X86.Op) =
    ([.sub 12 21 8] : List FieldOp).map FieldOp.impl := rfl

/-- The slots after a comb's entry: the entry `q`, negated if `b`, added. -/
def digitEnv (q : Spec.X448.Fe × Spec.X448.Fe) (b : Bool) (e : Env) : Env :=
  applyOps affFields (opSwap 8 12 b (applyOps [.sub 12 21 8] (selEnvT q e)))

theorem digitEnv_pt (q : Spec.X448.Fe × Spec.X448.Fe) (b : Bool) (e : Env) (h0 : e 21 = 0) :
    pt (digitEnv q b e) 0 1 2 = affAdd (pt e 0 1 2) (if b then negAff q else q) := by
  have e1 : (if b then negAff q else q) = (if b then e 21 - q.1 else q.1, q.2) := by
    rw [h0]; cases b <;> rfl
  rw [e1]
  rfl

/-- What a comb's entry keeps: 1, `d` and zero. -/
theorem digitEnv_keep (q : Spec.X448.Fe × Spec.X448.Fe) (b : Bool) (e : Env)
    (i : Index) (hi : i = 10 ∨ i = 11 ∨ i = 21) : digitEnv q b e i = e i := by
  rcases hi with rfl | rfl | rfl <;> rfl

/-- The signed entry, added. -/
theorem entry_add (k c j : Nat) (p : Spec.Ed448.Point) :
    affAdd p (if decide (top 5 31 k c j = 0) then negAff (Impl.Ed448.HComb53.table c (HComb.idx 5 31 k c j))
      else Impl.Ed448.HComb53.table c (HComb.idx 5 31 k c j)) =
      addPt p (basePt (entry Impl.Ed448.HComb53.table 5 31 k c j)) := by
  rw [VG.Proof.Ed448.HComb.affAdd_basePt, entry]
  rcases (show top 5 31 k c j = 0 ∨ top 5 31 k c j = 1 by have : top 5 31 k c j < 2 := HComb.bit_lt _ _; omega_using [this])
    with h | h <;> simp [h]

/-! ## A comb's entry -/

theorem seq_blocks {a b : List Instr} {c : Prog isa} {s : State} {Q : State → Prop} :
    WP isa (.seq (.block a) (.seq (.block b) c)) s Q ↔ WP isa (.seq (.block (a ++ b)) c) s Q := by
  exact ⟨fun h => WP.seq (WP.block_append_iff.mpr (WP.mono (WP.seq_iff.mp h) fun _ ht => WP.seq_iff.mp ht)),
    fun h => WP.seq (WP.mono (WP.block_append_iff.mp (WP.seq_iff.mp h)) fun _ ht => WP.seq ht)⟩


theorem CombBits.keep {base : Addr} {k : Nat} {m m' : Mem} (h : CombBits base k m)
    (hm : WsOut2 base 64 2816 ACC 512 m m') : CombBits base k m' := fun t ht => by
  have hB : BITS = 3072 := rfl
  have hA : ACC = 3584 := rfl
  rw [hm _ (by rw [ofs_off' base (by omega_using [ht, hB])]; omega_using [ht, hB])
    (by rw [ofs_off' base (by omega_using [ht, hB])]; omega_using [hB])
    (by rw [ofs_off' base (by omega_using [ht, hB])]; omega_using [ht, hB, hA])]
  exact h t ht

/-- **A comb's signed entry**, added to the accumulator. -/
theorem combAdd_ok {s : State} {base : Addr} {P : BitVec 32} (hs : Scr s base) (hc : CallCtx s base)
    (ht : TblAt base P s) {k c j : Nat} (hc3 : c < 3) (hj : j < 31)
    (hp : word s.mem base BP = s.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c))
    (htp : word s.mem base TP = P + BitVec.ofNat 32 (1792 * c)) (hb : CombBits base k s.mem) :
    WP isa Impl.Ed448.X86.combAdd s fun t => Keep base s t ∧
      E t.mem base = digitEnv (Impl.Ed448.HComb53.table c (HComb.idx 5 31 k c j))
        (decide (top 5 31 k c j = 0)) (E s.mem base) := by
  unfold Impl.Ed448.X86.combAdd
  refine seq_blocks.mpr (seq_blocks.mpr ?_)
  rw [neg_impl, affFields_impl]
  refine combSelect_ok hs ht hc3 hj hp htp hb fun s1 k1 e1 => ?_
  have hs1 := k1.scr hs
  refine WP.seq (WP.mono (ops_ok hs1 (k1.ctx hc) [.sub 12 21 8]) fun s2 ⟨k2, e2⟩ => ?_)
  have k02 := k1.trans k2
  have hs2 := k02.scr hs
  refine seq_blocks.mpr (WP.seq (WP.mono (combNegate_ok hs2 hc3 hj (by
      rw [k02.mem.word (Or.inr (by decide)) (Or.inr (by decide)) (by decide), k02.regs.1 _ (by decide), hp])
    (hb.keep k02.mem)) fun s3 ⟨k3, e3⟩ => ?_))
  have k03 := k02.trans k3
  refine WP.mono (ops_ok (k03.scr hs) (k03.ctx hc) affFields) fun t ⟨kt, et⟩ => ⟨k03.trans kt, ?_⟩
  rw [et, e3, e2, e1]
  rfl

/-! ## The pointers -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- A store to the working space, which keeps the flags. -/
theorem combStoreZ_ok {base : Addr} (hs : Scr s base) {r : Reg} {o : Nat} (ho : o + 4 ≤ 8192)
    (k : ∀ t, Mupd s t (s.mem.writeW (off base o) (s.gpr r)) → t.zf = s.zf → WP isa (.block is) t Q) :
    WP isa (.block (st r o :: is)) s Q :=
  WP.cons (t := {s with mem := s.mem.writeW (off base o) (s.gpr r)})
    (by simp only [reduceExec, show s.ea (sc o) = off base o from hs.ea (by omega_using [ho]), State.store32,
      hs.write ho, ite_true]) (k _ ⟨rfl, rfl, rfl, rfl⟩ rfl)

end

/-- `[b] := [a] op v`, by `eax`. -/
theorem aluWord_ok {s : State} {base : Addr} (hs : Scr s base) {op : AluOp} (hop : op = .add ∨ op = .sub)
    {a b : Nat} (ha : a + 4 ≤ 8192) (hb : b + 4 ≤ 8192) (v : BitVec 32) :
    WP isa (.block [ld .eax a, .alu op .eax (.imm v), st .eax b]) s fun t =>
      word t.mem base b = aluVal op (word s.mem base a) v ∧ t.zf = some (aluVal op (word s.mem base a) v == 0) ∧
      Keeps [.eax] s t ∧ Outside base b 4 s.mem t.mem ∧ t.mem = s.mem.writeW (off base b) (aluVal op (word s.mem base a) v) := by
  refine load_ok hs ha fun u1 v1 => ?_
  refine wp_alu (by rcases hop with rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl)]) rfl fun u2 v2 z2 => ?_
  refine combStoreZ_ok ((hs.of_upd v1 (by decide)).of_upd v2 (by decide)) hb fun t ht zt => WP.block_nil ?_
  have g : u2.gpr .eax = aluVal op (word s.mem base a) v := by rw [v2.gpr, v1.gpr]
  have m : t.mem = s.mem.writeW (off base b) (aluVal op (word s.mem base a) v) := by rw [ht.mem, v2.mem, v1.mem, g]
  refine ⟨by rw [m]; exact Mem.readW_writeW_self32 _ _ _, by rw [zt, z2, v1.gpr], ?_, by rw [m]; exact writeW_outside _ _ _ hb, m⟩
  exact (v1.rest (by decide)).trans ((v2.rest (by decide)).trans (ht.rest _))

theorem add_ofNat' (x : BitVec 32) (a b : Nat) : x + BitVec.ofNat 32 a + BitVec.ofNat 32 b = x + BitVec.ofNat 32 (a + b) := by
  rw [BitVec.add_assoc, add_ofNat]

/-! ## A step -/

theorem E_out' {base : Addr} {o n : Nat} {m m' : Mem} (h : Outside base o n m m') (i : Index)
    (hi : slot i.val + 56 ≤ o ∨ o + n ≤ slot i.val) : E m' base i = E m base i := by
  simp only [E, F]
  rw [h.fe hi (by have := i.isLt; simp only [slot]; omega_using [])]


/-- What the comb keeps, from `s₀` (after the tables' address is stored): the registers but `esi`
and the field operations', the working space but the slots, `ACC`'s 512 bytes and the comb's
words (`TPTR` to `JC`), the tables and the scalar's bits, 1, `d` and zero. -/
structure CInv (base : Addr) (P : BitVec 32) (k : Nat) (s₀ s : State) : Prop where
  scr : Scr s base
  ctx : CallCtx s base
  regs : Keeps (.esi :: workRegs) s₀ s
  mem : WsOut2 base 64 2816 ACC 532 s₀.mem s.mem
  tbl : TblAt base P s
  bits : CombBits base k s.mem
  one : E s.mem base 10 = 1
  d : E s.mem base 11 = Spec.Ed448.d
  zero : E s.mem base 21 = 0

theorem wsW {base : Addr} {m m' : Mem} (h : WsOut2 base 64 2816 ACC 512 m m') : WsOut2 base 64 2816 ACC 532 m m' :=
  fun p h8 h1 h2 => h p h8 h1 (by rcases h2 with h2 | h2 <;> [exact Or.inl h2; exact Or.inr (by omega_using [h2])])

theorem wsOut {base : Addr} {m m' : Mem} {o n : Nat} (h : Outside base o n m m') (ho : ACC ≤ o)
    (hn : o + n ≤ ACC + 532) : WsOut2 base 64 2816 ACC 532 m m' :=
  fun p _ _ h2 => h p (by rcases h2 with h2 | h2 <;> [exact Or.inl (by omega_using [h2, ho]); exact Or.inr (by omega_using [h2, hn])])

theorem CombBits.out {base : Addr} {k : Nat} {m m' : Mem} (h : CombBits base k m) {o n : Nat}
    (hm : Outside base o n m m') (ho : BITS + 465 ≤ o) : CombBits base k m' := fun t ht => by
  have hB : BITS = 3072 := rfl
  rw [hm _ (Or.inl (by rw [ofs_off' base (by omega_using [ht, hB])]; omega_using [ht, ho]))]
  exact h t ht

/-- The tables after code that keeps them. -/
theorem TblAt.keepK {base : Addr} {P : BitVec 32} {s t : State} (h : TblAt base P s) (hc : CallCtx s base)
    (k : Keep base s t) {c : Prog isa} (hu : stackUse c ≤ 20)
    (hf : Frame (s.wr ++ [below (s.gpr .esp) (stackUse c)]) s.mem t.mem) : TblAt base P t :=
  h.frame (k.regs.1 _ (by decide)) k.regs.2.1 k.regs.2.2 (Frame.below_mono hf hu hc.sp)
    (k.mem.word (Or.inr (by decide)) (Or.inr (by decide)) (by decide))

/-- The tables after stores to the working space past `TPTR`. -/
theorem TblAt.out {base : Addr} {P : BitVec 32} {s t : State} (h : TblAt base P s) (hs : Scr s base)
    (hsp : t.gpr .esp = s.gpr .esp) (hr : t.rd = s.rd) (hw : t.wr = s.wr) {o n : Nat}
    (ho : Outside base o n s.mem t.mem) (h1 : TPTR + 4 ≤ o) (h2 : o + n ≤ 8192) : TblAt base P t :=
  h.frame hsp hr hw ((Outside.frame (base := base) (n := 8192) fun p hp => ho p (by
      rcases hp with hp | hp
      · exact absurd hp (Nat.not_lt_zero _)
      · exact Or.inr (by omega_using [hp, h2]))).mono fun r hr => List.mem_append_left _ (by
        rw [List.mem_singleton.mp hr]; exact hs.wr))
    (ho.word (Or.inl (by omega_using [h1])) (by decide))

theorem combStep_eq : combStep = .seq combAdd (.block (([ld .eax BP, .alu .sub .eax (.imm 155), st .eax BP] : List Instr) ++
    (([ld .eax TP, .alu .sub .eax (.imm 1792), st .eax TP] : List Instr) ++ ([.alu .sub .esi (.imm 1)] : List Instr)))) := rfl

/-- **A step**: comb `c`'s signed entry added, `BP`, `TP` and `esi` moved to comb `c - 1`. -/
theorem combStep_ok {s₀ s : State} {base : Addr} {P : BitVec 32} {k c j : Nat} (hc3 : c < 3) (hj : j < 31)
    (h : CInv base P k s₀ s) (he : s.gpr .esi = BitVec.ofNat 32 (c + 1))
    (hp : word s.mem base BP = s.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c))
    (htp : word s.mem base TP = P + BitVec.ofNat 32 (1792 * c)) :
    WP isa combStep s fun t => CInv base P k s₀ t ∧ t.gpr .esi = BitVec.ofNat 32 c ∧ t.zf = some (decide (c = 0)) ∧
      word t.mem base BP = s.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * c) - BitVec.ofNat 32 155 ∧
      word t.mem base TP = P + BitVec.ofNat 32 (1792 * c) - BitVec.ofNat 32 1792 ∧
      word t.mem base JB = word s.mem base JB ∧ word t.mem base JC = word s.mem base JC ∧
      pt (E t.mem base) 0 1 2 = addPt (pt (E s.mem base) 0 1 2) (basePt (entry Impl.Ed448.HComb53.table 5 31 k c j)) := by
  have hs := h.scr
  have hc := h.ctx
  rw [combStep_eq]
  refine WP.seq (WP.mono (WP.withFrame (NoSp.of_all (by lit_decide)) (Nat.le_trans (by lit_decide) hc.sp)
    (combAdd_ok hs hc h.tbl hc3 hj hp htp h.bits)) fun s1 ⟨⟨k1, e1⟩, f1⟩ => ?_)
  have hs1 := k1.scr hs
  have t1 := h.tbl.keepK hc k1 (by lit_decide) f1
  rw [WP.block_append_iff]
  refine WP.mono (aluWord_ok hs1 (Or.inr rfl) (by decide) (by decide) 155) fun s2 ⟨w2, _, k2, o2, _⟩ => ?_
  have hs2 := hs1.of_keeps k2 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (aluWord_ok hs2 (Or.inr rfl) (by decide) (by decide) 1792) fun s3 ⟨w3, _, k3, o3, _⟩ => ?_
  refine WP.mono (decCounter_ok (k := c) (by omega_using [hc3])
    (by rw [k3.1 _ (by decide), k2.1 _ (by decide), k1.regs.1 _ (by decide), he])) fun t ⟨et, gt, mt, rt, wt, zt⟩ => ?_
  have kt : Keeps [.esi] s3 t := ⟨fun r hr => gt r (by simpa using hr), rt, wt⟩
  have k13 : Keeps [.eax, .esi] s1 t := (k2.mono (by simp)).trans ((k3.mono (by simp)).trans (kt.mono (by simp)))
  have o13 : Outside base BP 8 s1.mem t.mem := fun p hp => by
    rw [mt, o3 p (by simp only [BP, TP] at hp ⊢; omega_using [hp]), o2 p (by simp only [BP] at hp ⊢; omega_using [hp])]
  have wJ : ∀ d, d + 4 ≤ 8192 → BP + 8 ≤ d → word t.mem base d = word s.mem base d := fun d hd h8 => by
    rw [o13.word (Or.inr h8) hd, k1.mem.word (Or.inr (by simp only [BP] at h8; omega_using [h8]))
      (Or.inr (by simp only [BP, ACC] at h8 ⊢; omega_using [h8])) hd]
  have hsp : t.gpr .esp = s.gpr .esp := by rw [k13.1 _ (by decide), k1.regs.1 _ (by decide)]
  have Et : ∀ i : Index, E t.mem base i = E s1.mem base i := fun i =>
    E_out' o13 i (Or.inl (by have := i.isLt; simp only [slot, BP]; omega_using [this]))
  have z1 : E s.mem base 21 = 0 := h.zero
  refine ⟨⟨hs1.of_keeps k13 (by decide), hc.keep hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, et, zt, ?_, ?_,
    wJ _ (by decide) (by decide), wJ _ (by decide) (by decide), ?_⟩
  · exact h.regs.trans ((k1.regs.mono (fun _ hm => List.mem_cons_of_mem _ hm)).trans (k13.mono (by decide)))
  · exact h.mem.trans ((wsW k1.mem).trans (wsOut o13 (by decide) (by decide)))
  · exact t1.out hs1 (by rw [k13.1 _ (by decide)]) k13.2.1 k13.2.2 o13 (by decide) (by decide)
  · exact (h.bits.keep k1.mem).out o13 (by decide)
  · rw [Et, e1, digitEnv_keep _ _ _ 10 (Or.inl rfl)]; exact h.one
  · rw [Et, e1, digitEnv_keep _ _ _ 11 (Or.inr (Or.inl rfl))]; exact h.d
  · rw [Et, e1, digitEnv_keep _ _ _ 21 (Or.inr (Or.inr rfl))]; exact h.zero
  · rw [mt, o3.word (Or.inl (by decide)) (by decide), w2, k1.mem.word (Or.inr (by decide)) (Or.inr (by decide)) (by decide), hp]
    rfl
  · rw [mt, w3, o2.word (Or.inr (by decide)) (by decide), k1.mem.word (Or.inr (by decide)) (Or.inr (by decide)) (by decide), htp]
    rfl
  · rw [show pt (E t.mem base) 0 1 2 = pt (E s1.mem base) 0 1 2 from pt_congr' (Et 0) (Et 1) (Et 2), e1,
      digitEnv_pt _ _ _ z1, entry_add]

/-! ## A column -/

theorem combColumn_eq : combColumn = .seq (.block (([ld .eax JB, .alu .add .eax (.imm 310), st .eax BP] : List Instr) ++
    (([ld .eax TPTR, .alu .add .eax (.imm 3584), st .eax TP] : List Instr) ++ ([.mov .esi (.imm 3)] : List Instr)))) (.loop combStep .ne) := rfl

private theorem ne_eval {t : State} {b : Bool} (h : t.zf = some b) : isa.eval .ne t = some (!b) := by
  simp only [eval, h, Option.map_some]

/-- **A column**: the 3 combs' signed entries, from comb 2 down, added to the accumulator. -/
theorem combColumn_ok {s₀ s : State} {base : Addr} {P : BitVec 32} {k j : Nat} (hj : j < 31)
    (h : CInv base P k s₀ s) (hjb : word s.mem base JB = s.gpr .edi + BitVec.ofNat 32 (BITS + j)) :
    WP isa combColumn s fun t => CInv base P k s₀ t ∧ word t.mem base JB = word s.mem base JB ∧
      word t.mem base JC = word s.mem base JC ∧
      pt (E t.mem base) 0 1 2 = HComb.column Impl.Ed448.HComb53.table 5 31 k j (pt (E s.mem base) 0 1 2) 3 := by
  have hs := h.scr
  rw [combColumn_eq, WP.seq_iff, WP.block_append_iff]
  refine WP.mono (aluWord_ok hs (Or.inl rfl) (by decide) (by decide) 310) fun s1 ⟨w1, _, k1, o1, _⟩ => ?_
  have hs1 := hs.of_keeps k1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (aluWord_ok hs1 (Or.inl rfl) (by decide) (by decide) 3584) fun s2 ⟨w2, _, k2, o2, _⟩ => ?_
  refine wp_mov rfl fun s3 v3 => WP.block_nil ?_
  have k3 : Keeps [.eax, .esi] s s3 := (k1.mono (by simp)).trans ((k2.mono (by simp)).trans (v3.rest (by decide)))
  have m3 : s3.mem = s2.mem := v3.mem
  have o3 : Outside base BP 8 s.mem s3.mem := fun p hp => by
    rw [m3, o2 p (by simp only [BP, TP] at hp ⊢; omega_using [hp]), o1 p (by simp only [BP] at hp ⊢; omega_using [hp])]
  have E3 : ∀ i : Index, E s3.mem base i = E s.mem base i := fun i =>
    E_out' o3 i (Or.inl (by have := i.isLt; simp only [slot, BP]; omega_using [this]))
  have I3 : CInv base P k s₀ s3 := ⟨hs.of_keeps k3 (by decide), h.ctx.keep (k3.1 _ (by decide)),
    h.regs.trans (k3.mono (by decide)), h.mem.trans (wsOut o3 (by decide) (by decide)),
    h.tbl.out hs (k3.1 _ (by decide)) k3.2.1 k3.2.2 o3 (by decide) (by decide), h.bits.out o3 (by decide),
    by rw [E3]; exact h.one, by rw [E3]; exact h.d, by rw [E3]; exact h.zero⟩
  have edi3 : s3.gpr .edi = s.gpr .edi := k3.1 _ (by decide)
  have bp3 : word s3.mem base BP = s3.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * 2) := by
    rw [m3, o2.word (Or.inl (by decide)) (by decide), w1, edi3, hjb]
    exact add_ofNat' _ _ _
  have tp3 : word s3.mem base TP = P + BitVec.ofNat 32 (1792 * 2) := by
    rw [m3, w2, o1.word (Or.inl (by decide)) (by decide), h.tbl.ptr]
    rfl
  have jb3 : word s3.mem base JB = word s.mem base JB := o3.word (Or.inr (by decide)) (by decide)
  have jc3 : word s3.mem base JC = word s.mem base JC := o3.word (Or.inr (by decide)) (by decide)
  have pt3 : pt (E s3.mem base) 0 1 2 = pt (E s.mem base) 0 1 2 := pt_congr' (E3 0) (E3 1) (E3 2)
  let F := HComb.column Impl.Ed448.HComb53.table 5 31 k j (pt (E s.mem base) 0 1 2) 3
  refine WP.loop (M := isa) (body := combStep) (c := .ne)
    (Q := fun t => CInv base P k s₀ t ∧ word t.mem base JB = word s.mem base JB ∧
      word t.mem base JC = word s.mem base JC ∧ pt (E t.mem base) 0 1 2 = F)
    (fun m (t : State) => 1 ≤ m ∧ m ≤ 3 ∧ CInv base P k s₀ t ∧ t.gpr .esi = BitVec.ofNat 32 m ∧
      t.gpr .edi = s.gpr .edi ∧
      word t.mem base BP = t.gpr .edi + BitVec.ofNat 32 (BITS + j + 155 * (m - 1)) ∧
      word t.mem base TP = P + BitVec.ofNat 32 (1792 * (m - 1)) ∧
      word t.mem base JB = word s.mem base JB ∧ word t.mem base JC = word s.mem base JC ∧
      HComb.column Impl.Ed448.HComb53.table 5 31 k j (pt (E t.mem base) 0 1 2) m = F) ?_ 3 s3
    ⟨by decide, le_rfl, I3, v3.gpr, edi3, bp3, tp3, jb3, jc3, by rw [pt3]⟩
  intro m t ⟨hm1, hm3, ht, et, edt, bpt, tpt, jbt, jct, colt⟩
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega_using [hm1]⟩
  refine WP.mono (combStep_ok (c := c) (by omega_using [hm3]) hj ht et (by rw [bpt]; rfl) (by rw [tpt]; rfl))
    fun u ⟨hu, eu, zu, bpu, tpu, jbu, jcu, ptu⟩ => ?_
  rw [ne_eval zu]
  have colu : HComb.column Impl.Ed448.HComb53.table 5 31 k j (pt (E u.mem base) 0 1 2) c = F := by
    rw [ptu, ← colt]; rfl
  by_cases hc0 : c = 0
  · subst hc0
    exact .inl ⟨rfl, hu, jbu.trans jbt, jcu.trans jct, colu⟩
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega_using [hc0]⟩
    have edu : u.gpr .edi = s.gpr .edi := by rw [hu.regs.1 _ (by decide), ← ht.regs.1 _ (by decide), edt]
    refine .inr ⟨by simp, c' + 1, by omega_using [], by omega_using [], by omega_using [hm3], hu, eu, edu, ?_, ?_,
      jbu.trans jbt, jcu.trans jct, colu⟩
    · rw [bpu, edt, ← edu, show BITS + j + 155 * (c' + 1) = BITS + j + 155 * (c' + 1 - 1) + 155 by omega_using []]
      exact sub_ofNat _ _ _
    · rw [tpu, show 1792 * (c' + 1) = 1792 * (c' + 1 - 1) + 1792 by omega_using []]
      exact sub_ofNat _ _ _

/-! ## The columns -/

theorem combRounds_eq : combRounds =
    .seq (.block (([.mov .eax (.reg .edi), .alu .add .eax (.imm (BitVec.ofNat 32 (BITS + 30))), st .eax JB] : List Instr) ++
      ([.mov .eax (.imm 30), st .eax JC] : List Instr))) (.seq combColumn
    (.loop (.seq (field doubleOps) <| .seq (.block [ld .eax JB, .alu .sub .eax (.imm 1), st .eax JB]) <|
      .seq combColumn (.block [ld .eax JC, .alu .sub .eax (.imm 1), st .eax JC])) .ne)) := rfl

/-- `[JB] := edi + BITS + 30` and `[JC] := 30`. -/
theorem roundsHead_ok {s : State} {base : Addr} (hs : Scr s base) :
    WP isa (.block (([.mov .eax (.reg .edi), .alu .add .eax (.imm (BitVec.ofNat 32 (BITS + 30))), st .eax JB] : List Instr) ++
      ([.mov .eax (.imm 30), st .eax JC] : List Instr))) s fun t =>
      word t.mem base JB = s.gpr .edi + BitVec.ofNat 32 (BITS + 30) ∧ word t.mem base JC = BitVec.ofNat 32 30 ∧
      Keeps [.eax] s t ∧ Outside base JB 8 s.mem t.mem := by
  simp only [List.cons_append, List.nil_append]
  refine wp_mov rfl fun u1 v1 => wp_alu (Or.inl rfl) rfl fun u2 v2 _ => ?_
  have hs2 := (hs.of_upd v1 (by decide)).of_upd v2 (by decide)
  refine store_ok hs2 (by decide) fun u3 v3 => wp_mov rfl fun u4 v4 => ?_
  refine store_ok ((hs2.of_keeps (v3.rest []) (by decide)).of_upd v4 (by decide)) (by decide) fun t vt => WP.block_nil ?_
  have g2 : u2.gpr .eax = s.gpr .edi + BitVec.ofNat 32 (BITS + 30) := by
    rw [v2.gpr]; change u1.gpr .eax + _ = _; rw [v1.gpr]
  have m3 : u3.mem = s.mem.writeW (off base JB) (s.gpr .edi + BitVec.ofNat 32 (BITS + 30)) := by
    rw [v3.mem, v2.mem, v1.mem, g2]
  have mt : t.mem = u3.mem.writeW (off base JC) (BitVec.ofNat 32 30) := by
    rw [vt.mem, v4.mem, v4.gpr]; rfl
  refine ⟨?_, by rw [mt]; exact Mem.readW_writeW_self32 _ _ _, ?_, fun p hp => ?_⟩
  · rw [mt, (writeW_outside _ _ _ (by decide)).word (Or.inl (by decide)) (by decide), m3]
    exact Mem.readW_writeW_self32 _ _ _
  · exact (v1.rest (by decide)).trans ((v2.rest (by decide)).trans ((v3.rest _).trans ((v4.rest (by decide)).trans (vt.rest _))))
  · rw [mt, writeW_outside _ _ _ (by decide) p (by simp only [JB, JC] at hp ⊢; omega_using [hp]), m3,
      writeW_outside _ _ _ (by decide) p (by simp only [JB] at hp ⊢; omega_using [hp])]

/-- The invariant after stores to the comb's words. -/
theorem CInv.out {base : Addr} {P : BitVec 32} {k : Nat} {s₀ s t : State} (h : CInv base P k s₀ s)
    {rs : List Reg} (hk : Keeps rs s t) (he : .edi ∉ rs) (hp : .esp ∉ rs) (hsub : ∀ r ∈ rs, r ∈ Reg.esi :: workRegs)
    {o n : Nat} (ho : Outside base o n s.mem t.mem) (h1 : TPTR + 4 ≤ o) (h2 : o + n ≤ ACC + 532) : CInv base P k s₀ t :=
  have hsl : ∀ i : Index, E t.mem base i = E s.mem base i := fun i =>
    E_out' ho i (Or.inl (by have := i.isLt; simp only [slot, TPTR] at h1 ⊢; omega_using [this, h1]))
  ⟨h.scr.of_keeps hk he, h.ctx.keep (hk.1 _ hp), h.regs.trans (hk.mono hsub),
    h.mem.trans (wsOut ho (by simp only [TPTR, ACC] at h1 ⊢; omega_using [h1]) h2),
    h.tbl.out h.scr (hk.1 _ hp) hk.2.1 hk.2.2 ho h1 (by simp only [ACC] at h2 ⊢; omega_using [h2]),
    h.bits.out ho (by simp only [TPTR, BITS] at h1 ⊢; omega_using [h1]),
    by rw [hsl]; exact h.one, by rw [hsl]; exact h.d, by rw [hsl]; exact h.zero⟩

theorem run_succ (p : Spec.Ed448.Point) {j : Nat} (hj : 1 ≤ j) (k : Nat) :
    HComb.run Impl.Ed448.HComb53.table 5 3 31 k p (j + 1) =
      HComb.run Impl.Ed448.HComb53.table 5 3 31 k (double (HComb.column Impl.Ed448.HComb53.table 5 31 k j p 3)) j := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega_using [hj]⟩
  rfl

theorem run_one (p : Spec.Ed448.Point) (k : Nat) :
    HComb.run Impl.Ed448.HComb53.table 5 3 31 k p 1 = HComb.column Impl.Ed448.HComb53.table 5 31 k 0 p 3 := rfl

private theorem dec_fact : ∀ m < 31, 1 ≤ m →
    BitVec.ofNat 32 m - 1 = BitVec.ofNat 32 (m - 1) ∧ (BitVec.ofNat 32 m - 1 == 0) = decide (m - 1 = 0) := by
  decide

/-- **The columns**: from 30 down to 0, a doubling between two. -/
theorem combRounds_ok {s₀ s : State} {base : Addr} {P : BitVec 32} {k : Nat} (h : CInv base P k s₀ s) :
    WP isa combRounds s fun t => CInv base P k s₀ t ∧
      pt (E t.mem base) 0 1 2 = HComb.run Impl.Ed448.HComb53.table 5 3 31 k (pt (E s.mem base) 0 1 2) 31 := by
  have hs := h.scr
  rw [combRounds_eq]
  refine WP.seq (WP.mono (roundsHead_ok hs) fun s1 ⟨jb1, jc1, k1, o1⟩ => ?_)
  have I1 := h.out k1 (by decide) (by decide) (by decide) o1 (by decide) (by decide)
  have ed1 : s1.gpr .edi = s.gpr .edi := k1.1 _ (by decide)
  have pt1 : pt (E s1.mem base) 0 1 2 = pt (E s.mem base) 0 1 2 := pt_congr'
    (E_out' o1 0 (Or.inl (by decide))) (E_out' o1 1 (Or.inl (by decide))) (E_out' o1 2 (Or.inl (by decide)))
  refine WP.seq (WP.mono (combColumn_ok (j := 30) (by decide) I1 (by rw [jb1, ed1])) fun s2 ⟨I2, jb2, jc2, pt2⟩ => ?_)
  let R := HComb.run Impl.Ed448.HComb53.table 5 3 31 k (pt (E s.mem base) 0 1 2) 31
  refine WP.loop (M := isa) (c := .ne)
    (Q := fun t => CInv base P k s₀ t ∧ pt (E t.mem base) 0 1 2 = R)
    (fun m (t : State) => 1 ≤ m ∧ m ≤ 30 ∧ CInv base P k s₀ t ∧
      word t.mem base JB = t.gpr .edi + BitVec.ofNat 32 (BITS + m) ∧ word t.mem base JC = BitVec.ofNat 32 m ∧
      HComb.run Impl.Ed448.HComb53.table 5 3 31 k (double (pt (E t.mem base) 0 1 2)) m = R) ?_ 30 s2
    ⟨by decide, le_rfl, I2, by rw [jb2, jb1, I2.regs.1 _ (by decide), ← I1.regs.1 _ (by decide), ed1],
      by rw [jc2, jc1], by rw [pt2, pt1]; exact (run_succ (pt (E s.mem base) 0 1 2) (j := 30) (by decide) k).symm⟩
  intro m t ⟨hm1, hm30, ht, jbt, jct, runt⟩
  have hst := ht.scr
  have hct := ht.ctx
  -- The doubling.
  have hdbl : WP isa (field doubleOps) t fun u => Keep base t u ∧ E u.mem base = applyOps doubleFields (E t.mem base) := by
    rw [field, doubleFields_impl]; exact ops_ok hst hct doubleFields
  refine WP.seq (WP.mono (WP.withFrame (NoSp.of_all (by lit_decide)) (Nat.le_trans (by lit_decide) hct.sp) hdbl)
    fun u ⟨⟨ku, eu⟩, fu⟩ => ?_)
  have hsu := ku.scr hst
  have Iu : CInv base P k s₀ u := ⟨hsu, ku.ctx hct, ht.regs.trans (ku.regs.mono fun _ hm => List.mem_cons_of_mem _ hm),
    ht.mem.trans (wsW ku.mem), ht.tbl.keepK hct ku (by lit_decide) fu, ht.bits.keep ku.mem,
    by rw [eu]; exact ht.one, by rw [eu]; exact ht.d, by rw [eu]; exact ht.zero⟩
  have ptu : pt (E u.mem base) 0 1 2 = double (pt (E t.mem base) 0 1 2) := by rw [eu]; rfl
  have jbu : word u.mem base JB = u.gpr .edi + BitVec.ofNat 32 (BITS + m) := by
    rw [ku.mem.word (Or.inr (by decide)) (Or.inr (by decide)) (by decide), ku.regs.1 _ (by decide), jbt]
  have jcu : word u.mem base JC = BitVec.ofNat 32 m := by
    rw [ku.mem.word (Or.inr (by decide)) (Or.inr (by decide)) (by decide), jct]
  -- `JB` down a column.
  refine WP.seq (WP.mono (aluWord_ok hsu (Or.inr rfl) (by decide) (by decide) 1) fun v ⟨wv, _, kv, ov, _⟩ => ?_)
  have Iv := Iu.out kv (by decide) (by decide) (by decide) ov (by decide) (by decide)
  have edv : v.gpr .edi = u.gpr .edi := kv.1 _ (by decide)
  have ptv : pt (E v.mem base) 0 1 2 = pt (E u.mem base) 0 1 2 := pt_congr'
    (E_out' ov 0 (Or.inl (by decide))) (E_out' ov 1 (Or.inl (by decide))) (E_out' ov 2 (Or.inl (by decide)))
  have jbv : word v.mem base JB = v.gpr .edi + BitVec.ofNat 32 (BITS + (m - 1)) := by
    rw [wv, jbu, edv, show BITS + m = BITS + (m - 1) + 1 by omega_using [hm1]]
    exact sub_ofNat _ _ _
  have jcv : word v.mem base JC = BitVec.ofNat 32 m := by rw [ov.word (Or.inr (by decide)) (by decide), jcu]
  -- The next column.
  refine WP.seq (WP.mono (combColumn_ok (j := m - 1) (by omega_using [hm30]) Iv jbv) fun w ⟨Iw, jbw, jcw, ptw⟩ => ?_)
  -- `JC` down a column.
  refine WP.mono (aluWord_ok Iw.scr (Or.inr rfl) (by decide) (by decide) 1) fun x ⟨wx, zx, kx, ox, _⟩ => ?_
  have Ix := Iw.out kx (by decide) (by decide) (by decide) ox (by decide) (by decide)
  have ptx : pt (E x.mem base) 0 1 2 = pt (E w.mem base) 0 1 2 := pt_congr'
    (E_out' ox 0 (Or.inl (by decide))) (E_out' ox 1 (Or.inl (by decide))) (E_out' ox 2 (Or.inl (by decide)))
  obtain ⟨d1, d2⟩ := dec_fact m (by omega_using [hm30]) hm1
  have zx' : x.zf = some (decide (m - 1 = 0)) := by
    rw [zx]; change some (word w.mem base JC - 1 == 0) = _; rw [jcw, jcv, d2]
  rw [show isa.eval .ne x = some (!decide (m - 1 = 0)) by simp only [eval, zx', Option.map_some]]
  have ptx' : pt (E x.mem base) 0 1 2 =
      HComb.column Impl.Ed448.HComb53.table 5 31 k (m - 1) (double (pt (E t.mem base) 0 1 2)) 3 := by
    rw [ptx, ptw, ptv, ptu]
  by_cases hm : m - 1 = 0
  · obtain rfl : m = 1 := by omega_using [hm1, hm]
    refine .inl ⟨by simp, Ix, ?_⟩
    rw [ptx', ← runt, run_one]
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega_using [hm1, hm]⟩
    refine .inr ⟨by simp, m' + 1, by omega_using [], by omega_using [], by omega_using [hm30], Ix, ?_, ?_, ?_⟩
    · rw [ox.word (Or.inl (by decide)) (by decide), jbw, jbv, kx.1 _ (by decide), Iw.regs.1 _ (by decide),
        ← Iv.regs.1 _ (by decide)]
      rfl
    · rw [wx]; change word w.mem base JC - 1 = _; rw [jcw, jcv, d1]
      rfl
    · rw [ptx', ← runt]
      exact (run_succ _ (by omega_using []) k).symm

/-! ## The whole comb -/

/-- What the comb changes: `esi` and the field operations' registers, the slots, the field
functions' working space and the comb's words (`TPTR` to `JC`). -/
structure CombKeep (base : Addr) (s t : State) : Prop where
  regs : Keeps (.esi :: workRegs) s t
  mem : WsOut2 base 64 2816 ACC 532 s.mem t.mem

/-- A static's address, by a balanced frame, to the word at `d`. -/
theorem symTo_ok (sym : String) {s : State} {base : Addr} (hs : Scr s base) (hc : CallCtx s base) {d : Nat}
    (hd : d + 4 ≤ 8192) :
    WP isa (.seq (.frame (.symPush .eax sym) (.block []) (.pop .ecx 1)) (.block [st .eax d])) s fun t =>
      Keeps [.eax, .ecx] s t ∧ word t.mem base d = s.syms sym ∧
      ∀ p, ofs base p < 8192 → (ofs base p < d ∨ d + 4 ≤ ofs base p) → t.mem p = s.mem p := by
  have h4 : 4 ≤ (s.gpr .esp).toNat := Nat.le_trans (by decide) hc.sp
  refine WP.seq (WP.mono (symFrame_ok sym s h4) fun u hu => ?_)
  have ku : Keeps [.eax, .ecx] s u := ⟨hu.gpr, hu.rd, hu.wr⟩
  have mu : ∀ p, ofs base p < 8192 → u.mem p = s.mem p := fun p hp => by
    refine hu.frame p fun r hr => ?_
    rw [List.mem_singleton.mp hr]
    intro hx
    refine hc.sep p ?_ (below_sub (by decide) hc.sp p hx)
    simp only [Region.Contains]
    simp only [ofs] at hp
    omega_using [hp]
  refine store_ok (hs.of_keeps ku (by decide)) hd fun t ht => WP.block_nil ?_
  have ot : Outside base d 4 u.mem t.mem := by rw [ht.mem]; exact writeW_outside _ _ _ hd
  refine ⟨ku.trans (ht.rest _), ?_, fun p h8 h2 => ?_⟩
  · rw [ht.mem, hu.addr]; exact Mem.readW_writeW_self32 _ _ _
  · rw [ot p h2, mu p h8]

theorem tblSetup_ok {s : State} {base : Addr} (hs : Scr s base) (hc : CallCtx s base) :
    WP isa tblSetup s fun t => Keeps [.eax, .ecx] s t ∧ word t.mem base TPTR = s.syms combSym ∧
      WsOut2 base TPTR 4 TPTR 4 s.mem t.mem := by
  unfold tblSetup
  exact WP.mono (symTo_ok combSym hs hc (by decide)) fun t ⟨k, w, m⟩ => ⟨k, w, fun p h8 h1 _ => m p h8 h1⟩

/-- The slots before the comb: the accumulator at the start, 1, `d` and zero. -/
structure CombInit (e : Env) : Prop where
  a : pt e 0 1 2 = ⟨Impl.Ed448.HComb53.start.1, Impl.Ed448.HComb53.start.2, 1⟩
  one : e 10 = 1
  d : e 11 = Spec.Ed448.d
  zero : e 21 = 0

theorem combInit (e : Env) (he : ∀ i : Index, e i = Proof.X448.toFe (Impl.Ed448.X86.combVal i.val)) : CombInit e := by
  have v : ∀ i : Index, ∀ x : Spec.X448.Fe, Impl.Ed448.X86.combVal i.val = x.val → e i = x := fun i x h => by
    rw [he, h, Proof.X448.toFe_self]
  have g1 : e 0 = Impl.Ed448.HComb53.start.1 := v 0 _ rfl
  have g2 : e 1 = Impl.Ed448.HComb53.start.2 := v 1 _ rfl
  have g3 : e 2 = 1 := v 2 1 (by decide +kernel)
  refine ⟨?_, v 10 1 (by decide +kernel), v 11 _ rfl, v 21 0 (by decide +kernel)⟩
  simp only [pt, g1, g2, g3]

/-- **The comb**: `hcomb … k` into slots 0–2. -/
theorem combBase_ok {s : State} {base : Addr} {P : BitVec 32} (hs : Scr s base) (hc : CallCtx s base)
    (hP : s.syms combSym = P) (ht : TblMem P s) {k : Nat} (hb : CombBits base k s.mem) (hi : CombInit (E s.mem base)) :
    WP isa combBase s fun t => CombKeep base s t ∧
      pt (E t.mem base) 0 1 2 = HComb.hcomb Impl.Ed448.HComb53.table 5 3 31 Impl.Ed448.HComb53.start k := by
  have hB : BITS = 3072 := rfl
  unfold combBase
  refine WP.seq (WP.mono (WP.withFrame (NoSp.of_all (by lit_decide)) (Nat.le_trans (by lit_decide) hc.sp)
    (tblSetup_ok hs hc)) fun s1 ⟨⟨k1, p1, o1⟩, f1⟩ => ?_)
  have hs1 := hs.of_keeps k1 (by decide)
  have hc1 : CallCtx s1 base := hc.keep (k1.1 _ (by decide))
  have t1 : TblAt base P s1 := ⟨ht.frame (k1.1 _ (by decide)) k1.2.1 k1.2.2
    (Frame.below_mono f1 (by lit_decide) hc.sp), p1.trans hP⟩
  have e1 : ∀ i : Index, E s1.mem base i = E s.mem base i := fun i =>
    congrArg Proof.X448.toFe (num_congr fun j hj => congrArg BitVec.toNat (o1.word
      (Or.inl (by have := i.isLt; simp only [slot, TPTR]; omega_using [this, hj]))
      (Or.inl (by have := i.isLt; simp only [slot, TPTR]; omega_using [this, hj]))
      (by have := i.isLt; simp only [slot]; omega_using [this, hj])))
  have b1 : CombBits base k s1.mem := fun q hq => by
    rw [o1 _ (by rw [ofs_off' base (by omega_using [hq, hB])]; omega_using [hq, hB])
      (Or.inl (by rw [ofs_off' base (by omega_using [hq, hB])]; simp only [TPTR]; omega_using [hq, hB]))
      (Or.inl (by rw [ofs_off' base (by omega_using [hq, hB])]; simp only [TPTR]; omega_using [hq, hB]))]
    exact hb q hq
  have I1 : CInv base P k s1 s1 := ⟨hs1, hc1, Keeps.refl _ _, WsOut2.refl _ _ _ _ _ _, t1,
    b1, by rw [e1]; exact hi.one, by rw [e1]; exact hi.d, by rw [e1]; exact hi.zero⟩
  refine WP.mono (combRounds_ok I1) fun t ⟨It, ptt⟩ => ⟨⟨(k1.mono (by decide)).trans It.regs, ?_⟩, ?_⟩
  · have w : WsOut2 base 64 2816 ACC 532 s.mem s1.mem := fun p h8 _ h2 => o1 p h8
      (by rcases h2 with h2 | h2 <;> [exact Or.inl (by simp only [TPTR, ACC] at h2 ⊢; omega_using [h2]); exact Or.inr (by simp only [TPTR, ACC] at h2 ⊢; omega_using [h2])])
      (by rcases h2 with h2 | h2 <;> [exact Or.inl (by simp only [TPTR, ACC] at h2 ⊢; omega_using [h2]); exact Or.inr (by simp only [TPTR, ACC] at h2 ⊢; omega_using [h2])])
    exact w.trans It.mem
  · rw [ptt, show pt (E s1.mem base) 0 1 2 = pt (E s.mem base) 0 1 2 from pt_congr' (e1 0) (e1 1) (e1 2), hi.a]
    rfl

/-! ## The bits above the scalar's -/

theorem bit_mod (k t : Nat) : (k >>> t) &&& 1 = bit k t := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; rfl

/-- The comb's tables' result, `hcomb … k`. -/
abbrev hc53 (k : Nat) : Spec.Ed448.Point :=
  HComb.hcomb Impl.Ed448.HComb53.table 5 3 31 Impl.Ed448.HComb53.start k

/-- The bytes of bits `a` to 464 at `BITS` are zeroed. -/
theorem zeroBits_ok {s : State} {base : Addr} (hs : Scr s base) (a : Nat) :
    WP isa (.block (Impl.Ed448.X86.zeroBits a)) s fun t =>
      (∀ j < 465 - a, t.mem (off base (BITS + a + j)) = 0) ∧ Outside base (BITS + a) (465 - a) s.mem t.mem ∧
        Keeps [.edx] s t := by
  have hB : BITS = 3072 := rfl
  unfold Impl.Ed448.X86.zeroBits
  rw [List.map_eq_flatMap]
  refine wp_mov rfl fun u hu => ?_
  obtain ku : Keeps [.edx] s u := hu.rest (by decide)
  obtain hsu := hs.of_keeps ku (by decide)
  let inv := fun n (t : State) =>
    (∀ j < n, t.mem (off base (BITS + a + j)) = 0) ∧ Outside base (BITS + a) (465 - a) u.mem t.mem ∧ Keeps [] u t
  obtain step : ∀ n t, n < 465 - a → inv n t →
      WP isa (.block [.store8 (sc (BITS + a + n)) .dl]) t (inv (n + 1)) := by
    intro n t hn ⟨tf, tm, tk⟩
    refine WP.mono (storeByte_ok (hsu.of_keeps tk (by decide)) (d := BITS + a + n) (by omega_using [hB, hn]))
      fun v ⟨vm, vk⟩ => ⟨fun j hj => ?_, tm.trans ?_, tk.trans vk⟩
    · rw [vm, writeW8_apply]
      obtain eq : off base (BITS + a + j) = off base (BITS + a + n) ↔ j = n := by
        rw [off_eq_iff base (by omega_using [hB, hj, hn]) (by omega_using [hB, hn])]
        omega_using []
      by_cases he : j = n
      · rw [ite_eq_left (eq.mpr he), tk.1 _ (by decide), hu.gpr]; rfl
      · rw [ite_eq_right (fun h => he (eq.mp h))]; exact tf j (by omega_using [hj, he])
    · intro x hx
      rw [vm]
      exact writeW8_outside _ _ _ (by omega_using [hB, hn]) (by omega_using [hn, hx])
  refine WP.mono (wp_range_flatMap (M := isa) (N := 465 - a) inv step (465 - a) le_rfl u
    ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), Outside.refl _ _ _ _, Keeps.refl _ _⟩) fun t ⟨tf, tm, tk⟩ =>
    ⟨tf, by rw [← hu.mem]; exact tm, ku.trans (tk.mono (by simp))⟩

/-! ## Pieces for the relational proof -/

/-- The step's last block. -/
abbrev combTail : List Instr := [ld .eax BP, .alu .sub .eax (.imm 155), st .eax BP] ++
  ([ld .eax TP, .alu .sub .eax (.imm 1792), st .eax TP] ++ [.alu .sub .esi (.imm 1)])

theorem combStep_tail : combStep = .seq combAdd (.block combTail) := rfl

/-- `BP` and `TP` down a comb, and `esi` down. -/
theorem combTail_ok {s : State} {base : Addr} (hs : Scr s base) {c : Nat} (hc3 : c < 3)
    (he : s.gpr .esi = BitVec.ofNat 32 (c + 1)) :
    WP isa (.block combTail) s fun t =>
      word t.mem base BP = word s.mem base BP - BitVec.ofNat 32 155 ∧
      word t.mem base TP = word s.mem base TP - BitVec.ofNat 32 1792 ∧
      t.gpr .esi = BitVec.ofNat 32 c ∧ t.zf = some (decide (c = 0)) ∧ Keeps [.eax, .esi] s t ∧
      Outside base BP 8 s.mem t.mem := by
  rw [WP.block_append_iff]
  refine WP.mono (aluWord_ok hs (Or.inr rfl) (by decide) (by decide) 155) fun s2 ⟨w2, _, k2, o2, _⟩ => ?_
  have hs2 := hs.of_keeps k2 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (aluWord_ok hs2 (Or.inr rfl) (by decide) (by decide) 1792) fun s3 ⟨w3, _, k3, o3, _⟩ => ?_
  refine WP.mono (decCounter_ok (k := c) (by omega_using [hc3])
    (by rw [k3.1 _ (by decide), k2.1 _ (by decide), he])) fun t ⟨et, gt, mt, rt, wt, zt⟩ => ?_
  have kt : Keeps [.esi] s3 t := ⟨fun r hr => gt r (by simpa using hr), rt, wt⟩
  refine ⟨?_, ?_, et, zt, (k2.mono (by simp)).trans ((k3.mono (by simp)).trans (kt.mono (by simp))), fun p hp => ?_⟩
  · rw [mt, o3.word (Or.inl (by decide)) (by decide), w2]; rfl
  · rw [mt, w3, o2.word (Or.inr (by decide)) (by decide)]; rfl
  · rw [mt, o3 p (by simp only [BP, TP] at hp ⊢; omega_using [hp]), o2 p (by simp only [BP] at hp ⊢; omega_using [hp])]

/-- The column's first block. -/
abbrev colHead : List Instr := [ld .eax JB, .alu .add .eax (.imm 310), st .eax BP] ++
  ([ld .eax TPTR, .alu .add .eax (.imm 3584), st .eax TP] ++ [.mov .esi (.imm 3)])

theorem combColumn_head : combColumn = .seq (.block colHead) (.loop combStep .ne) := rfl

/-- `BP` and `TP` at comb 2 of the column, and `esi` at 3. -/
theorem colHead_ok {s : State} {base : Addr} (hs : Scr s base) :
    WP isa (.block colHead) s fun t =>
      word t.mem base BP = word s.mem base JB + BitVec.ofNat 32 310 ∧
      word t.mem base TP = word s.mem base TPTR + BitVec.ofNat 32 3584 ∧
      t.gpr .esi = BitVec.ofNat 32 3 ∧ Keeps [.eax, .esi] s t ∧ Outside base BP 8 s.mem t.mem := by
  rw [WP.block_append_iff]
  refine WP.mono (aluWord_ok hs (Or.inl rfl) (by decide) (by decide) 310) fun s1 ⟨w1, _, k1, o1, _⟩ => ?_
  have hs1 := hs.of_keeps k1 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (aluWord_ok hs1 (Or.inl rfl) (by decide) (by decide) 3584) fun s2 ⟨w2, _, k2, o2, _⟩ => ?_
  refine wp_mov rfl fun t v => WP.block_nil ?_
  refine ⟨?_, ?_, v.gpr, (k1.mono (by simp)).trans ((k2.mono (by simp)).trans (v.rest (by decide))), fun p hp => ?_⟩
  · rw [v.mem, o2.word (Or.inl (by decide)) (by decide), w1]; rfl
  · rw [v.mem, w2, o1.word (Or.inl (by decide)) (by decide)]; rfl
  · rw [v.mem, o2 p (by simp only [BP, TP] at hp ⊢; omega_using [hp]), o1 p (by simp only [BP] at hp ⊢; omega_using [hp])]

end VG.Proof.Ed448.X86
