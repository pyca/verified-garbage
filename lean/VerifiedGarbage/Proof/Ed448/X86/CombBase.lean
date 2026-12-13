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
  combColumn combRounds tblSetup combBase combWord combWords selWordT selCoordT selMask zeroSlot combAdd scan scanInit scanStep negateT digitT)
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

/-- The words of coordinate `co` of entry `m` of comb `c`, whose table's address is `P + 1792 c`. -/
theorem TblAt.cands {base : Addr} {P : BitVec 32} {s : State} (h : TblAt base P s) (hs : Scr s base) {c co m : Nat}
    (hc : c < 3) (hco : co < 2) (hm : m < 16) :
    Cands base (P + BitVec.ofNat 32 (1792 * c)) (896 * co + 56 * m)
      (fun w => coord co (Impl.Ed448.HComb53.table c m) / 2 ^ (32 * w)) s := fun w hw => by
  have hf := h.fit
  have hl := combWords_length
  have hd : (TblR (P.setWidth 64)).Disjoint ⟨base, 8192⟩ := h.far _ (List.mem_append_left _ hs.wr)
  have e : addr (P + BitVec.ofNat 32 (1792 * c)) (896 * co + 56 * m + 4 * w) =
      P.setWidth 64 + BitVec.ofNat 64 (1792 * c + 896 * co + 56 * m + 4 * w) := by
    have e : 1792 * c + (896 * co + 56 * m + 4 * w) = 1792 * c + 896 * co + 56 * m + 4 * w := by omega_using []
    rw [addr, Offset.add_add, e]
    exact addr_eq (by omega_using [hf, hl, hc, hco, hm, hw])
  rw [e]
  refine ⟨⟨_, List.mem_append_left _ h.rd, Offset.contains_base _ (by omega_using [hl, hc, hco, hm, hw])
    (by omega_using [hc, hco, hm, hw])⟩, fun i hi => ?_, tbl_word h.words hc hco hm hw⟩
  rw [Offset.add_add]
  exact VG.Proof.Ed448.X86.far hd (by omega_using [hl, hc, hco, hm, hw, hi]) (by omega_using [hl])

theorem add_ofNat (a b : Nat) : BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) :=
  (BitVec.ofNat_add _ _).symm

/-- Bit `t` of `k`, a byte, for the comb's 465 bits. -/
abbrev CombBits (base : Addr) (k : Nat) (m : Mem) : Prop :=
  ∀ t < 465, m (off base (BITS + t)) = BitVec.ofNat 8 (bit k t)

/-! ## The selection -/

/-- Word `j` of coordinate `co` of entry `i` of comb `c`. -/
def tblLimb (c i co j : Nat) : Nat := coord co (Impl.Ed448.HComb53.table c i) / 2 ^ (32 * j) % 2 ^ 32

theorem selWordT_ok {s : State} {base : Addr} (hs : Scr s base) {o j c : Nat} (ho : o + 56 ≤ 4096)
    (hj : j < 14) {V : Nat → Nat} (hv : Cands base (s.gpr .ebp) c V s) {b : Bool} (h4 : s.gpr .ebx = mask b) :
    WP isa (.block (selWordT o c j)) s fun t =>
      t.mem = s.mem.writeW (off base (o + 4 * j))
        ((BitVec.ofNat 32 (V j) &&& mask b) ||| word s.mem base (o + 4 * j)) ∧
      Keeps [.eax] s t := by
  obtain ⟨hr, _, hval⟩ := hv j hj
  unfold selWordT
  refine wp_load (a := addr (s.gpr .ebp) (c + 4 * j)) rfl hr fun u1 v1 =>
    wp_alu (Or.inr (Or.inr (Or.inl rfl))) rfl fun u2 v2 _ => ?_
  obtain hs2 : Scr u2 base := (hs.of_upd v1 (by decide)).of_upd v2 (by decide)
  refine wp_alu (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (readSc hs2 (by omega_using [ho, hj])) fun u3 v3 _ => ?_
  refine store_ok (hs2.of_upd v3 (by decide)) (by omega_using [ho, hj]) fun u4 v4 => WP.block_nil ⟨?_, ?_⟩
  · rw [v4.mem, v3.mem, v3.gpr]
    change u2.mem.writeW _ (u2.gpr .eax ||| word u2.mem base _) = _
    rw [v2.gpr, v2.mem, v1.mem]
    change s.mem.writeW _ ((u1.gpr .eax &&& u1.gpr .ebx) ||| _) = _
    rw [v1.gpr, v1.other _ (by decide), h4, hval]
  · exact (v1.rest (by decide)).trans ((v2.rest (by decide)).trans ((v3.rest (by decide)).trans (v4.rest _)))

theorem selCoordT_ok {s : State} {base : Addr} (hs : Scr s base) {o c : Nat} (ho : o + 56 ≤ 4096)
    {a : BitVec 32} (ha : s.gpr .ebp = a) {V : Nat → Nat} (hv : Cands base a c V s) {b : Bool}
    (h4 : s.gpr .ebx = mask b) :
    WP isa (.block (selCoordT o c)) s fun t =>
      (∀ j < 14, word t.mem base (o + 4 * j) =
        (BitVec.ofNat 32 (V j) &&& mask b) ||| word s.mem base (o + 4 * j)) ∧
      Outside base o 56 s.mem t.mem ∧ Keeps [.eax] s t := by
  let inv := fun n (t : State) =>
    (∀ j < n, word t.mem base (o + 4 * j) =
      (BitVec.ofNat 32 (V j) &&& mask b) ||| word s.mem base (o + 4 * j)) ∧
    (∀ j, n ≤ j → j < 14 → word t.mem base (o + 4 * j) = word s.mem base (o + 4 * j)) ∧
    Outside base o 56 s.mem t.mem ∧ Keeps [.eax] s t
  obtain step : ∀ n t, n < 14 → inv n t → WP isa (.block (selWordT o c n)) t (inv (n + 1)) := by
    intro n t hn ⟨tf, ta, tm, tk⟩
    refine WP.mono (selWordT_ok (V := V) (hs.of_keeps tk (by decide)) ho hn
      (by rw [tk.1 _ (by decide), ha]; exact hv.keep (by omega_using [ho]) tm tk) ((tk.1 _ (by decide)).trans h4))
      fun u ⟨um, uk⟩ => ?_
    obtain out : Outside base (o + 4 * n) 4 t.mem u.mem := by
      rw [um]; exact writeW_outside _ _ _ (by omega_using [ho, hn])
    refine ⟨fun j hj => ?_, fun j hj hj' => ?_, tm.trans (out.mono (by omega_using []) (by omega_using [hn])),
      tk.trans uk⟩
    · rw [um, word_write t.mem base (by omega_using [ho, hn]) (by omega_using [ho, hn, hj])]
      by_cases h : j = n
      · rw [ite_eq_left h, h, ta n (Nat.le_refl _) hn]
      · rw [ite_eq_right h]; exact tf j (by omega_using [hj, h])
    · rw [out.word (by omega_using [hj]) (by omega_using [ho, hj'])]
      exact ta j (by omega_using [hj]) hj'
  refine WP.mono (wp_range_flatMap (M := isa) (N := 14) inv step 14 (by decide) s ?_)
    fun t ⟨tf, _, tm, tk⟩ => ⟨tf, tm, tk⟩
  exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl, Outside.refl _ _ _ _, Keeps.refl _ _⟩

theorem sub_ofNat (x : BitVec 32) (a b : Nat) : x + BitVec.ofNat 32 (a + b) - BitVec.ofNat 32 b = x + BitVec.ofNat 32 a := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

/-- Comb `c`'s table at `a`, its entries' words (`TblAt.cands`). -/
def RowAt (base : Addr) (a : BitVec 32) (c : Nat) (s : State) : Prop :=
  ∀ m < 16, ∀ co < 2, Cands base a (896 * co + 56 * m)
    (fun w => coord co (Impl.Ed448.HComb53.table c m) / 2 ^ (32 * w)) s

theorem RowAt.keep {base : Addr} {a : BitVec 32} {c : Nat} {s t : State} (h : RowAt base a c s) {o n : Nat}
    (hn : o + n ≤ 8192) (ho : Outside base o n s.mem t.mem) {rs : List Reg} (hk : Keeps rs s t) :
    RowAt base a c t := fun m hm co hco => (h m hm co hco).keep hn ho hk

/-- The words at `a + o + c` are those at `(a + o) + c`. -/
theorem Cands.shift {base : Addr} {a : BitVec 32} {o c : Nat} {V : Nat → Nat} {s : State}
    (h : Cands base a (o + c) V s) : Cands base (a + BitVec.ofNat 32 o) c V s := fun j hj => by
  have e : addr (a + BitVec.ofNat 32 o) (c + 4 * j) = addr a (o + c + 4 * j) := by
    simp only [addr, BitVec.add_assoc, add_ofNat, Nat.add_assoc]
  rw [e]
  exact h j hj

/-- The selection after entries `n … 15`: slots 8 and 9 hold the entry of index `d` if `n ≤ d`, and
zero otherwise. -/
def SelT (base : Addr) (c d n : Nat) (m : Mem) : Prop :=
  ∀ co < 2, ∀ j < 14, word m base (slot (8 + co) + 4 * j) =
    if n ≤ d then BitVec.ofNat 32 (tblLimb c d co j) else 0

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

/-- **One entry** of the scan: entry `n`, at `a + 56 n`, ORed in under its mask, and `ebp` and `edx`
moved to the entry before it. -/
theorem scanStep_ok {s : State} {base : Addr} (hs : Scr s base) {c d n : Nat} (hd : d < 16) (hn : n < 16)
    (h5 : s.gpr .ecx = BitVec.ofNat 32 (d + 1)) (h6 : s.gpr .edx = BitVec.ofNat 32 (n + 1)) {a : BitVec 32}
    (hp : s.gpr .ebp = a + BitVec.ofNat 32 (56 * n)) (hrow : RowAt base a c s) (hsel : SelT base c d (n + 1) s.mem) :
    WP isa (.block scanStep) s fun t =>
      SelT base c d n t.mem ∧ Outside base (slot 8) 240 s.mem t.mem ∧ Keeps [.eax, .ebx, .ebp, .edx] s t ∧
      t.gpr .ebp = s.gpr .ebp - BitVec.ofNat 32 56 ∧ t.gpr .edx = BitVec.ofNat 32 n ∧
      t.zf = some (decide (n = 0)) := by
  have h8 : slot 8 = 1088 := rfl
  have h9 : slot 9 = 1216 := rfl
  unfold scanStep
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (selMask_ok s hd hn h5 h6) fun u ⟨u4, uk, um⟩ => ?_
  obtain hsu := hs.of_keeps uk (by decide)
  obtain ru : RowAt base a c u := hrow.keep (o := 0) (n := 0) (by decide) (by rw [um]; exact Outside.refl _ _ _ _) uk
  rw [WP.block_append_iff]
  have r0 : Cands base (a + BitVec.ofNat 32 (56 * n)) 0 _ u := Cands.shift (by
    have r := ru n hn 0 (by decide)
    rwa [show 896 * 0 + 56 * n = 56 * n + 0 by omega_using []] at r)
  refine WP.mono (selCoordT_ok hsu (o := slot 8) (by omega_using [h8]) ((uk.1 _ (by decide)).trans hp) r0 u4)
    fun v ⟨vf, vm, vk⟩ => ?_
  obtain hsv := hsu.of_keeps vk (by decide)
  obtain rv : RowAt base a c v := ru.keep (by omega_using [h8]) vm vk
  have r1 : Cands base (a + BitVec.ofNat 32 (56 * n)) 896 _ v := Cands.shift (by
    have r := rv n hn 1 (by decide)
    rwa [show 896 * 1 + 56 * n = 56 * n + 896 by omega_using []] at r)
  rw [WP.block_append_iff]
  refine WP.mono (selCoordT_ok hsv (o := slot 9) (by omega_using [h9])
    ((vk.1 _ (by decide)).trans ((uk.1 _ (by decide)).trans hp)) r1 ((vk.1 _ (by decide)).trans u4))
    fun w ⟨wf, wm, wk⟩ => ?_
  refine wp_alu (Or.inr (Or.inl rfl)) rfl fun x vx _ => ?_
  refine WP.mono (decEdx_ok (k := n) (by omega_using [hn]) (by
      rw [vx.other _ (by decide), wk.1 _ (by decide), vk.1 _ (by decide), uk.1 _ (by decide), h6]))
    fun t ⟨te, tk, tm, tz⟩ => ⟨?_, ?_, ?_, ?_, te, tz⟩
  · intro co hco j hj
    rw [tm, vx.mem]
    rcases (by omega_using [hco] : co = 0 ∨ co = 1) with rfl | rfl
    · rw [show slot (8 + 0) = slot 8 from rfl, wm.word (by omega_using [h8, h9, hj]) (by omega_using [h8, hj]), vf j hj, um]
      exact selT_word (hsel 0 (by decide) j hj)
    · rw [show slot (8 + 1) = slot 9 from rfl, wf j hj, vm.word (by omega_using [h8, h9, hj]) (by omega_using [h9, hj]), um]
      exact selT_word (hsel 1 (by decide) j hj)
  · rw [tm, vx.mem, ← um]
    exact (vm.mono (by omega_using [h8]) (by omega_using [h8])).trans
      (wm.mono (by omega_using [h8, h9]) (by omega_using [h8, h9]))
  · exact (uk.mono (by decide)).trans ((vk.mono (by decide)).trans ((wk.mono (by decide)).trans
      ((vx.rest (by decide)).trans (tk.mono (by decide)))))
  · rw [tk.1 .ebp (by decide), vx.gpr, wk.1 _ (by decide), vk.1 _ (by decide), uk.1 _ (by decide)]
    rfl

/-- The slots after a selection of entry `(x, y)`. -/
def selEnvT (q : Spec.X448.Fe × Spec.X448.Fe) (e : Env) : Env :=
  Fun.update (Fun.update e 8 q.1) 9 q.2

/-- The scan's first block: slots 8 and 9 zeroed, `ecx`, `edx` and `ebp` set for entry 15. -/
theorem scanInit_ok {s : State} {base : Addr} (hs : Scr s base) {c d : Nat} (hd : d < 16)
    (h5 : s.gpr .ecx = BitVec.ofNat 32 d) :
    WP isa (.block scanInit) s fun t =>
      SelT base c d 16 t.mem ∧ Outside base (slot 8) 240 s.mem t.mem ∧ Keeps workRegs s t ∧
      t.gpr .ecx = BitVec.ofNat 32 (d + 1) ∧ t.gpr .edx = BitVec.ofNat 32 (15 + 1) ∧
      t.gpr .ebp = s.gpr .ebp + BitVec.ofNat 32 (56 * 15) := by
  have h8 : slot 8 = 1088 := rfl
  have h9 : slot 9 = 1216 := rfl
  unfold scanInit
  simp only [List.append_assoc, List.cons_append]
  refine wp_mov rfl fun u hu => ?_
  obtain ku : Keeps [.eax] s u := hu.rest (by decide)
  obtain hsu := hs.of_keeps ku (by decide)
  refine WP.block_append_iff.mpr (WP.mono (zeroSlot_ok hsu (o := slot 8) (by omega_using [h8]) hu.gpr)
    fun v ⟨vf, vm, vk⟩ => ?_)
  obtain hsv := hsu.of_keeps vk (by decide)
  refine WP.block_append_iff.mpr (WP.mono (zeroSlot_ok hsv (o := slot 9) (by omega_using [h9])
    ((vk.1 _ (by decide)).trans hu.gpr)) fun w ⟨wf, wm, wk⟩ => ?_)
  obtain kw : Keeps [.eax] s w := ku.trans ((vk.mono (by simp)).trans (wk.mono (by simp)))
  refine wp_alu (Or.inl rfl) rfl fun x1 v1 _ => wp_mov rfl fun x2 v2 => wp_alu (Or.inl rfl) rfl fun t v3 _ =>
    WP.block_nil ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro co hco j hj
    rw [ite_eq_right (by omega_using [hd]), v3.mem, v2.mem, v1.mem]
    rcases (by omega_using [hco] : co = 0 ∨ co = 1) with rfl | rfl
    · rw [show slot (8 + 0) = slot 8 from rfl, wm.word (by omega_using [h8, h9, hj]) (by omega_using [h8, hj]), vf j hj]
    · exact wf j hj
  · rw [v3.mem, v2.mem, v1.mem, ← hu.mem]
    exact (vm.mono (by omega_using [h8]) (by omega_using [h8])).trans
      (wm.mono (by omega_using [h8, h9]) (by omega_using [h8, h9]))
  · exact (kw.mono (by decide)).trans ((v1.rest (by decide)).trans ((v2.rest (by decide)).trans (v3.rest (by decide))))
  · rw [v3.other _ (by decide), v2.other _ (by decide), v1.gpr, kw.1 _ (by decide), h5]
    exact add_ofNat _ _
  · rw [v3.other _ (by decide), v2.gpr]
    rfl
  · rw [v3.gpr, v2.other _ (by decide), v1.other _ (by decide), kw.1 _ (by decide)]
    rfl

/-- Code that writes only slots 8 and 9 keeps the working space but the slots. -/
theorem sel_wsOut {base : Addr} {m m' : Mem} (h : Outside base (slot 8) 240 m m') : WsOut2 base 64 2816 ACC 512 m m' :=
  fun p _ hp _ => h p (by have h8 : slot 8 = 1088 := rfl; omega_using [hp, h8])

private theorem ne_evalS {t : State} {b : Bool} (h : t.zf = some b) : isa.eval .ne t = some (!b) := by
  simp only [eval, h, Option.map_some]

/-- **The scan**: the entry of index `d` of comb `c`'s table at `ebp` into slots 8 and 9, every entry
read, from entry 15 down to 0. -/
theorem selScan_ok {s : State} {base : Addr} (hs : Scr s base) {c d : Nat} (hd : d < 16)
    (h5 : s.gpr .ecx = BitVec.ofNat 32 d) (hrow : RowAt base (s.gpr .ebp) c s) :
    WP isa scan s fun t => Keep base s t ∧
      E t.mem base = selEnvT (Impl.Ed448.HComb53.table c d) (E s.mem base) := by
  have h8 : slot 8 = 1088 := rfl
  unfold scan
  rw [WP.seq_iff]
  refine WP.mono (scanInit_ok (c := c) hs hd h5) fun w ⟨sel0, ow, kw, cw, dw, pw⟩ => ?_
  let Q := fun t => Keep base s t ∧ E t.mem base = selEnvT (Impl.Ed448.HComb53.table c d) (E s.mem base)
  have fin : ∀ t, SelT base c d 0 t.mem → Outside base (slot 8) 240 s.mem t.mem → Keeps workRegs s t → Q t := by
    intro t ts tm tk
    obtain lx : ∀ j < 14, limbs t.mem base (slot 8) j = (Impl.Ed448.HComb53.table c d).1.val / 2 ^ (32 * j) % 2 ^ 32 :=
      fun j hj => by
        change (word t.mem base (slot (8 + 0) + 4 * j)).toNat = _
        rw [ts 0 (by decide) j hj, ite_eq_left (Nat.zero_le _), BitVec.toNat_ofNat, tblLimb, Nat.mod_mod]
        rfl
    obtain ly : ∀ j < 14, limbs t.mem base (slot 9) j = (Impl.Ed448.HComb53.table c d).2.val / 2 ^ (32 * j) % 2 ^ 32 :=
      fun j hj => by
        change (word t.mem base (slot (8 + 1) + 4 * j)).toNat = _
        rw [ts 1 (by decide) j hj, ite_eq_left (Nat.zero_le _), BitVec.toNat_ofNat, tblLimb, Nat.mod_mod]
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
  refine WP.loop (M := isa) (body := .block scanStep) (c := .ne) (Q := Q)
    (fun m (t : State) => m < 16 ∧ SelT base c d (m + 1) t.mem ∧ Outside base (slot 8) 240 s.mem t.mem ∧
      Keeps workRegs s t ∧ t.gpr .ecx = BitVec.ofNat 32 (d + 1) ∧ t.gpr .edx = BitVec.ofNat 32 (m + 1) ∧
      t.gpr .ebp = s.gpr .ebp + BitVec.ofNat 32 (56 * m) ∧ RowAt base (s.gpr .ebp) c t) ?_ 15 w
    ⟨by decide, sel0, ow, kw, cw, dw, pw, hrow.keep (by omega_using [h8]) ow kw⟩
  intro m t ⟨hm, ts, tm, tk, tc, te, tp, tr⟩
  refine WP.mono (scanStep_ok (hs.of_keeps tk (by decide)) hd hm tc te tp tr ts)
    fun u ⟨us, um, uk, up, ue, uz⟩ => ?_
  rw [ne_evalS uz]
  have ku : Keeps workRegs s u := tk.trans (uk.mono (by decide))
  have mu : Outside base (slot 8) 240 s.mem u.mem := tm.trans um
  by_cases hm0 : m = 0
  · subst hm0
    exact .inl ⟨rfl, fin u us mu ku⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega_using [hm0]⟩
    refine .inr ⟨by simp, m', by omega_using [], by omega_using [hm], us, mu, ku,
      (uk.1 _ (by decide)).trans tc, ue, ?_, tr.keep (by omega_using [h8]) um uk⟩
    rw [up, tp, show 56 * (m' + 1) = 56 * m' + 56 by omega_using []]
    exact sub_ofNat _ _ _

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
  have rv : RowAt base (v.gpr .ebp) c v := fun m hm co hco => by
    rw [pv]
    exact (ht.cands hs hc hco hm).keep (o := 0) (n := 0) (by decide) (by rw [mv]; exact Outside.refl _ _ _ _) kv
  refine WP.mono (selScan_ok (hs.of_keeps kv (by decide)) (idx_lt' k c j) (by rw [hv.other _ (by decide), uc]) rv)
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
