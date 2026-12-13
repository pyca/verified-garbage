module

public import VerifiedGarbage.Impl.Rc2.X86.Fn
public import VerifiedGarbage.Impl.Rc2.X86.Ssse3
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.X86.Scrub
public import VerifiedGarbage.Proof.Framework.X86.ScrubProved
public import VerifiedGarbage.Proof.Rc2.Expansion
public import VerifiedGarbage.Proof.Rc2.X86.Cbc.Chained
public import VerifiedGarbage.Proof.Rc2.X86.Key
public import VerifiedGarbage.Proof.Rc2.X86.PiLookup
public import VerifiedGarbage.Proof.Rc2.X86.Stream.Frame
public import VerifiedGarbage.Spec.Rc2.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.X86.ByteLookup
import VerifiedGarbage.Proof.Framework.X86.ByteMap
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.X86.Sse
import VerifiedGarbage.Proof.Framework.X86.SseDword
import VerifiedGarbage.Proof.Framework.X86.SseRegUpd
import VerifiedGarbage.Proof.Framework.X86.SseTaint
import VerifiedGarbage.Proof.Framework.X86.SseWord
import VerifiedGarbage.Proof.Framework.X86.StackScratch
import VerifiedGarbage.Proof.Framework.X86.SymFrame
import VerifiedGarbage.Proof.Framework.X86.Syms
import VerifiedGarbage.Proof.Rc2.CbcScratch
import VerifiedGarbage.Proof.Rc2.Scratch
import VerifiedGarbage.Proof.Rc2.Table
import VerifiedGarbage.Proof.Rc2.X86.Cbc.Lit
import VerifiedGarbage.Proof.Rc2.X86.KeyIO
import VerifiedGarbage.Proof.Rc2.X86.Lit
import VerifiedGarbage.Proof.Rc2.X86.Ssse3Lit
import VerifiedGarbage.Proof.Rc2.X86.Stream.Lit
meta import VerifiedGarbage.Impl.Rc2.X86.Fn
meta import VerifiedGarbage.Impl.Rc2.X86.Ssse3
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.X86.Reduce
meta import VerifiedGarbage.Proof.Framework.X86.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86.Scrub
meta import VerifiedGarbage.Proof.Framework.X86.ScrubProved
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.Framework.X86.StackScratch
meta import VerifiedGarbage.Proof.Framework.X86.SymFrame
meta import VerifiedGarbage.Proof.Framework.X86.Syms
meta import VerifiedGarbage.Proof.Rc2.CbcScratch
meta import VerifiedGarbage.Proof.Rc2.Expansion
meta import VerifiedGarbage.Proof.Rc2.Scratch
meta import VerifiedGarbage.Proof.Rc2.X86.Cbc.Chained
meta import VerifiedGarbage.Proof.Rc2.X86.Cbc.Lit
meta import VerifiedGarbage.Proof.Rc2.X86.Key
meta import VerifiedGarbage.Proof.Rc2.X86.KeyIO
meta import VerifiedGarbage.Proof.Rc2.X86.Lit
meta import VerifiedGarbage.Proof.Rc2.X86.Ssse3Lit
meta import VerifiedGarbage.Proof.Rc2.X86.Stream.Frame
meta import VerifiedGarbage.Proof.Rc2.X86.Stream.Lit
meta import VerifiedGarbage.Spec.Rc2.Contract

/-!
# RC2 on x86: PITABLE read by `pshufb`

`Impl.Rc2.X86.Ssse3.piLookup` leaves PITABLE[EAX & 255] in EAX
(`piLookup_ok`), keeping memory, as the baseline's look-up does
(`piLookupSse_ok`), when EBP holds the address of the table.

The values the registers take are functions of the index (`evV`, `odV`,
`hiV`, then `pairV`, `quadV`, `octV`, `allV` and `resV`, as the code makes
them), and `resV_byte` is the look-up: byte 0 of `resV` is PITABLE's byte at
the index. The code is run once (`rows_ok`), to those values.
-/

@[expose] public section

namespace VG.Proof.Rc2.X86.Ssse3

open VG VG.X86 VG.X86.RegUpd VG.X86.ByteMap VG.X86.ByteLookup VG.Impl.Rc2.X86 VG.Impl.Rc2.X86.Ssse3
open VG.Impl.Rc2 (piSym piQuads piQuad)

/-! ## The table's rows -/

/-- Row `r` of the table, as `tb` loads it. -/
def row (r : Nat) : BitVec 128 := piQuads.getD (2 * r + 1) 0 ++ piQuads.getD (2 * r) 0

theorem row_byte {r c : Nat} (hr : r < 16) (hc : c < 16) :
    byte (row r) c = Spec.Rc2.piTable.getD (16 * r + c) 0 := by
  rw [row, byte_append _ _ hc, Proof.Rc2.piQuads_getD (by omega_using [hr]),
    Proof.Rc2.piQuads_getD (by omega_using [hr]), ← Proof.Rc2.piQuad_byte (by omega_using [hr, hc])]
  by_cases h : c < 8
  · rw [ite_eq_left h, show (16 * r + c) / 8 = 2 * r by omega_using [h],
      show (16 * r + c) % 8 = c % 8 by omega_using []]
  · rw [ite_eq_right h, show (16 * r + c) / 8 = 2 * r + 1 by omega_using [h, hc],
      show (16 * r + c) % 8 = c % 8 by omega_using []]

/-! ## The index vectors -/

/-- `xmm6`: the low nibble in byte 0, `0x80` in bytes 1 to 3. -/
def evV (a : BitVec 32) : BitVec 128 := (0 : BitVec 96) ++ (a &&& (15 : BitVec 32) ||| (0x80808000 : BitVec 32))

/-- `xmm7`: the low nibble in byte 1, `0x80` in bytes 0, 2 and 3. -/
def odV (a : BitVec 32) : BitVec 128 := (0 : BitVec 96) ++ (a &&& (15 : BitVec 32) ||| (0x80808000 : BitVec 32)).rotateRight 24

/-- `xmm5`: the high nibble in byte 0. -/
def hiV (a : BitVec 32) : BitVec 128 := (0 : BitVec 96) ++ (a >>> 4 &&& (15 : BitVec 32))

theorem lo_eq (a : BitVec 32) : a &&& (15 : BitVec 32) = BitVec.ofNat 32 (a.setWidth 8 &&& 0x0f#8).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (a &&& (15 : BitVec 32)).toNat = a.toNat % 16 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  have h2 : (a.setWidth 8 &&& 0x0f#8).toNat = a.toNat % 256 % 16 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  rw [h1, BitVec.toNat_ofNat, h2]
  omega_using []

theorem hi_eq (a : BitVec 32) : a >>> 4 &&& (15 : BitVec 32) = BitVec.ofNat 32 (a.setWidth 8 >>> 4).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (a >>> 4 &&& (15 : BitVec 32)).toNat = a.toNat / 16 % 16 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  have h2 : (a.setWidth 8 >>> 4).toNat = a.toNat % 256 / 16 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  rw [h1, BitVec.toNat_ofNat, h2]
  omega_using []

/-- What the look-up needs of the index vectors of a nibble. -/
theorem nibble_vec : ∀ n < 16,
    (byte ((0 : BitVec 96) ++ (BitVec.ofNat 32 n ||| (0x80808000 : BitVec 32))) 0).msb = false ∧
    ((byte ((0 : BitVec 96) ++ (BitVec.ofNat 32 n ||| (0x80808000 : BitVec 32))) 0).extractLsb' 0 4).toNat = n ∧
    (byte ((0 : BitVec 96) ++ (BitVec.ofNat 32 n ||| (0x80808000 : BitVec 32))) 1).msb = true ∧
    (byte ((0 : BitVec 96) ++ (BitVec.ofNat 32 n ||| (0x80808000 : BitVec 32)).rotateRight 24) 0).msb = true ∧
    (byte ((0 : BitVec 96) ++ (BitVec.ofNat 32 n ||| (0x80808000 : BitVec 32)).rotateRight 24) 1).msb = false ∧
    ((byte ((0 : BitVec 96) ++ (BitVec.ofNat 32 n ||| (0x80808000 : BitVec 32)).rotateRight 24) 1).extractLsb' 0 4).toNat = n ∧
    (byte ((0 : BitVec 96) ++ BitVec.ofNat 32 n) 0).msb = false ∧
    ((byte ((0 : BitVec 96) ++ BitVec.ofNat 32 n) 0).extractLsb' 0 4).toNat = n := by
  decide

/-! ## The rows' bytes, put together -/

/-- The OR of rows `2 k` and `2 k + 1` through their index vectors. -/
def pairV (a : BitVec 32) (k : Nat) : BitVec 128 :=
  XBinOp.eval .por (XBinOp.eval .pshufb (row (2 * k)) (evV a)) (XBinOp.eval .pshufb (row (2 * k + 1)) (odV a))

def quadV (a : BitVec 32) (k : Nat) : BitVec 128 := XBinOp.eval .punpcklwd (pairV a k) (pairV a (k + 1))

def octV (a : BitVec 32) (k : Nat) : BitVec 128 := XBinOp.eval .punpckldq (quadV a k) (quadV a (k + 2))

def allV (a : BitVec 32) : BitVec 128 := XBinOp.eval .punpcklqdq (octV a 0) (octV a 4)

def resV (a : BitVec 32) : BitVec 128 := XBinOp.eval .pshufb (allV a) (hiV a)

/-- The index's low nibble. -/
abbrev lo (a : BitVec 32) : Nat := (a.setWidth 8 &&& 0x0f#8).toNat

theorem lo_lt (a : BitVec 32) : lo a < 16 := (nibbles (a.setWidth 8)).2.2.2.2.2.2.1

theorem pair_byte (a : BitVec 32) (k : Nat) {j : Nat} (hj : j < 2) :
    byte (pairV a k) j = byte (row (2 * k + j)) (lo a) := by
  obtain ⟨e0, e0', e1, o0, o1, o1', -, -⟩ := nibble_vec (lo a) (lo_lt a)
  rw [pairV, show ∀ x y : BitVec 128, XBinOp.eval .por x y = x ||| y from fun _ _ => rfl, byte_or,
    byte_pshufb _ _ (by omega_using [hj]), byte_pshufb _ _ (by omega_using [hj]), evV, odV, lo_eq]
  rcases (by omega_using [hj] : j = 0 ∨ j = 1) with rfl | rfl
  · rw [e0, e0', o0]; simp
  · rw [e1, o1, o1']; simp

/-- A byte of a register is a byte of one of its words. -/
theorem byte_eq_word (v : BitVec 128) (i : Nat) : byte v i = (word v (i / 2)).extractLsb' (8 * (i % 2)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  simp only [byte, word, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and,
    show 8 * (i % 2) + r < 16 by omega_using [hr]]
  exact congrArg _ (by omega_using [])

theorem byte_punpcklwd (x y : BitVec 128) {i : Nat} (hi : i < 4) :
    byte (XBinOp.eval .punpcklwd x y) i = if i < 2 then byte x i else byte y (i - 2) := by
  rw [byte_eq_word, word_punpcklwd _ _ (by omega_using [hi])]
  by_cases h : i < 2
  · rw [ite_eq_left h, ite_eq_left (by omega_using [h]), byte_eq_word x,
      show i / 2 / 2 = i / 2 by omega_using [h]]
  · rw [ite_eq_right h, ite_eq_right (by omega_using [h, hi]), byte_eq_word y,
      show i / 2 / 2 = (i - 2) / 2 by omega_using [h, hi], show i % 2 = (i - 2) % 2 by omega_using [h]]

theorem byte_punpckldq (x y : BitVec 128) {i : Nat} (hi : i < 8) :
    byte (XBinOp.eval .punpckldq x y) i = if i < 4 then byte x i else byte y (i - 4) := by
  rw [punpckldq_eq, byte_eq_dword]
  by_cases h : i < 4
  · rw [ite_eq_left h, show i / 4 = 0 by omega_using [h], dword_ofDwords_0, byte_eq_dword x,
      show i / 4 = 0 by omega_using [h]]
  · rw [ite_eq_right h, show i / 4 = 1 by omega_using [h, hi], dword_ofDwords_1, byte_eq_dword y,
      show (i - 4) / 4 = 0 by omega_using [h, hi], show (i - 4) % 4 = i % 4 by omega_using [h]]

theorem quad_byte (a : BitVec 32) (k : Nat) {j : Nat} (hj : j < 4) :
    byte (quadV a k) j = byte (row (2 * k + j)) (lo a) := by
  rw [quadV, byte_punpcklwd _ _ hj]
  by_cases h : j < 2
  · rw [ite_eq_left h, pair_byte a k h]
  · rw [ite_eq_right h, pair_byte a (k + 1) (by omega_using [h, hj]),
      show 2 * (k + 1) + (j - 2) = 2 * k + j by omega_using [h]]

theorem oct_byte (a : BitVec 32) (k : Nat) {j : Nat} (hj : j < 8) :
    byte (octV a k) j = byte (row (2 * k + j)) (lo a) := by
  rw [octV, byte_punpckldq _ _ hj]
  by_cases h : j < 4
  · rw [ite_eq_left h, quad_byte a k h]
  · rw [ite_eq_right h, quad_byte a (k + 2) (by omega_using [h, hj]),
      show 2 * (k + 2) + (j - 4) = 2 * k + j by omega_using [h]]

theorem all_byte (a : BitVec 32) {j : Nat} (hj : j < 16) : byte (allV a) j = byte (row j) (lo a) := by
  rw [allV, byte_punpcklqdq _ _ hj]
  by_cases h : j < 8
  · rw [ite_eq_left h, oct_byte a 0 h, show 2 * 0 + j = j by omega_using []]
  · rw [ite_eq_right h, oct_byte a 4 (by omega_using [h, hj]), show 2 * 4 + (j - 8) = j by omega_using [h]]

/-- **The look-up.** -/
theorem resV_byte (a : BitVec 32) : byte (resV a) 0 = Spec.Rc2.pi (a.setWidth 8) := by
  obtain ⟨-, -, -, -, -, hl, ll, sum⟩ := nibbles (a.setWidth 8)
  obtain ⟨-, -, -, -, -, -, h0, h0'⟩ := nibble_vec _ hl
  rw [resV, byte_pshufb _ _ (by decide), hiV, hi_eq, h0, h0', ite_eq_right Bool.false_ne_true,
    all_byte a hl, row_byte hl ll, sum]
  rfl

theorem resV_dword (a : BitVec 32) : dword (resV a) 0 &&& 255 = (Spec.Rc2.pi (a.setWidth 8)).setWidth 32 := by
  rw [← resV_byte, byte_low _ (by decide : 0 < 4), idx_and255]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    Nat.mul_zero, Nat.shiftRight_zero]

/-! ## The code -/

theorem syms_setXmm (s : State) (d : XReg) (v : BitVec 128) : (s.setXmm d v).syms = s.syms := rfl

theorem start_ok (s : State) :
    WP isa (.block start) s fun t =>
      t.xmm .xmm5 = hiV (s.gpr .eax) ∧ t.xmm .xmm6 = evV (s.gpr .eax) ∧ t.xmm .xmm7 = odV (s.gpr .eax) ∧
      (∀ r, r ≠ .eax → r ≠ .ebx → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  unfold start
  lrun
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ne_eq, not_false_eq_true, xmm_setXmm_self, xmm_setXmm_of_ne, xmm_setReg, xmm_setFlags,
      xmm_arithFlags, gpr_setXmm, gpr_setReg, gpr_setFlags, gpr_arithFlags, mem_setXmm, mem_setReg,
      mem_setFlags, mem_arithFlags, rd_setXmm, rd_setReg, rd_setFlags, rd_arithFlags, wr_setXmm, wr_setReg,
      wr_setFlags, wr_arithFlags, reduceCtorEq]
  · rfl
  · rfl
  · rfl
  · intro r ha hb
    simp only [ha, hb, ite_false]

/-- The sixteen rows, read once. -/
theorem rows_ok (s : State) (a : BitVec 32) (hb : s.gpr .ebp = s.syms piSym) (h5 : s.xmm .xmm5 = hiV a)
    (h6 : s.xmm .xmm6 = evV a) (h7 : s.xmm .xmm7 = odV a) :
    WP isa (.block rows) s fun t =>
      t.xmm .xmm1 = resV a ∧ t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  unfold rows octet quad pair tb
  lrun [memOp, syms_setXmm, hb, Proof.Rc2.piQuads_length, Nat.reduceDiv]
  refine ⟨?_, funext fun r => ?_, ?_, ?_, ?_⟩
  · simp only [xmm_setXmm_self, h5, h6, h7, resV, allV, octV, quadV, pairV, row, Nat.reduceMul, Nat.reduceAdd]
  · simp only [gpr_setXmm]
  · simp only [mem_setXmm]
  · simp only [rd_setXmm]
  · simp only [wr_setXmm]

/-- PITABLE[EAX & 255] into EAX, keeping memory; the table's address is in EBP. -/
theorem piLookup_ok (s : State) (hw : InRegions s.wr (addr (s.gpr .edi) 0) 16)
    (hb : s.gpr .ebp = s.syms piSym) :
    WP isa (.block Ssse3.piLookup) s fun t =>
      t.gpr .eax = (Spec.Rc2.pi ((s.gpr .eax).setWidth 8)).setWidth 32 ∧
      (∀ r, r ≠ .eax → r ≠ .ebx → r ≠ .edx → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  rw [Ssse3.piLookup, List.append_assoc, WP.block_append_iff]
  refine VG.X86.WP.mono_syms (start_ok s) fun t ⟨t5, t6, t7, tg, tm, trd, twr⟩ ts => ?_
  rw [WP.block_append_iff]
  refine WP.mono (rows_ok t (s.gpr .eax) (by rw [tg .ebp (by decide) (by decide), ts]; exact hb) t5 t6 t7)
    fun u ⟨u1, ug, um, urd, uwr⟩ => ?_
  have edi : u.gpr .edi = s.gpr .edi := by rw [ug]; exact tg .edi (by decide) (by decide)
  refine WP.mono (extract_ok u (by rw [uwr, twr, edi]; exact hw)) fun y ⟨y1, yg, ym, yrd, ywr⟩ =>
    ⟨?_, fun r ha hb' _ => ?_, ?_, ?_, ?_⟩
  · rw [y1, u1, resV_dword]
  · rw [yg r ha, ug, tg r ha hb']
  · rw [ym, um, tm]
  · rw [yrd, urd, trd]
  · rw [ywr, uwr, twr]

end VG.Proof.Rc2.X86.Ssse3

end

/-!
# Verified RC2 key expansion on x86 with PITABLE read by `pshufb`

`Impl.Rc2.X86.Ssse3.expandKey` meets the baseline's contract
(`keyContract`) with four bytes of stack (`keyContractS 4`), in constant
time: `key`, the key expansion `init` calls. The loops are the baseline's,
proven for any look-up (`LookOk`, `Proof/Rc2/X86/KeyIO.lean`); the look-up
is `Ssse3.piLookup_ok`, with the table's address in EBP, which the function
takes in a frame of its own after the copy of the key (`symFrame_ok`).
-/

@[expose] public section

namespace VG.Proof.Rc2.X86.Ssse3

open VG VG.X86 VG.X86.RegUpd VG.Impl.Rc2.X86 VG.Impl.Rc2.X86.Ssse3
open VG.Impl.Rc2 (piSym)

/-- What the look-up needs: the 16 bytes at EDI writable, and the table's address in EBP. -/
def LookPre (s : State) : Prop := InRegions s.wr (addr32 (s.gpr .edi)) 16 ∧ s.gpr .ebp = s.syms piSym

theorem lookOk : LookOk Ssse3.piLookup LookPre where
  run s h := by
    have hw : InRegions s.wr (addr (s.gpr .edi) 0) 16 := by
      rw [show addr (s.gpr .edi) 0 = (s.gpr .edi).setWidth 64 by simp only [addr, BitVec.add_zero]]
      exact h.1
    refine WP.mono (piLookup_ok s hw h.2) fun t ⟨h1, hg, hm, hrd, hwr⟩ => ⟨h1, ⟨fun r hr => ?_, hm, hrd, hwr⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact hg r hr.1 hr.2.1 hr.2.2
  keep s s' h wr edi ebp sy := by
    refine ⟨?_, ?_⟩
    · rw [wr, edi]; exact h.1
    · rw [ebp, sy]; exact h.2

/-- The table's address from EAX into EBP, and the count of the copy back into ECX. -/
theorem takeBase_ok (s : State) :
    ∃ s', runBlock isa [rr .ebp .eax, rr .ecx .esi] s = some s' ∧
      s'.gpr .ebp = s.gpr .eax ∧ s'.gpr .ecx = s.gpr .esi ∧ Keep [.ebp, .ecx] s s' := by
  refine ⟨(s.setReg .ebp (s.gpr .eax)).setReg .ecx (s.gpr .esi), by
    simp only [runBlock_cons, reduceExec, rr, readSrc, Option.map_some, runStep_some, runBlock_nil,
      gpr_setReg, reduceCtorEq, ↓reduceIte], ?_, ?_, ?_⟩
  · simp only [gpr_setReg, reduceCtorEq, ↓reduceIte]
  · simp only [gpr_setReg, ↓reduceIte]
  · constructor
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_setReg, hr.1, hr.2, ite_false]
    · simp only [mem_setReg]
    · simp only [rd_setReg]
    · simp only [wr_setReg]

theorem prefix_frame {m m' : Mem} {p : Addr} {l : Proof.Rc2.KeyBytes} {n : Nat} {rs : List Region}
    (h : Proof.Rc2.BytesPrefix m p l n) (hn : n ≤ 128) (frame : Frame rs m m')
    (sep : ∀ r ∈ rs, (Region.mk p 128).Disjoint r) : Proof.Rc2.BytesPrefix m' p l n := by
  intro i hi
  rw [← h i hi]
  exact frame.bytes (R := ⟨p, 128⟩) sep (show (128 : Nat) ≤ 2 ^ 64 by decide) (show i < 128 by omega_using [hi, hn])

theorem key_body_correct (s : State) (hs : (keyContractS 4).pre s) :
    WP isa Ssse3.expandKey s (fun s' => abiPreserved s s' ∧ keyContract.post s s') := by
  obtain ⟨⟨hrd, hwr, keyOut, keyScratch, outScratch, argsOut, argsScratch, retOut, retScratch, keyFit, outFit,
    scratchFit, spFit, ht, ht', hb, hb'⟩, spLo, stkOut, stkScratch⟩ := hs
  obtain writes : ∀ i < 4, InRegions s.wr (addr32 (arg s 4) + BitVec.ofNat 64 (4 * i)) 4 := by
    intro i hi
    rw [hwr]
    exact ⟨⟨addr32 (arg s 4), 512⟩, by simp, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  have argRead (st : State) (rd : st.rd = s.rd) (wr : st.wr = s.wr)
      (sp : st.gpr .esp = s.gpr .esp) : ∀ i < 5, InRegions (st.rd ++ st.wr) (argAddr st i) 4 := by
    intro i hi
    obtain fit : (st.gpr .esp).toNat + 24 ≤ 2 ^ 32 := by rw [sp]; exact spFit
    rw [argAddr_eq st i (by omega_using [hi, fit]), sp, rd, wr, hrd, hwr]
    exact ⟨⟨argAddr s 0, 20⟩, by simp, argContains s spFit i hi⟩
  -- The stack the function uses is apart from the arguments and the return address.
  obtain stkEq : below (s.gpr .esp) 4 = ⟨addr32 (s.gpr .esp) - BitVec.ofNat 64 4, 4⟩ := by
    show (⟨(s.gpr .esp - BitVec.ofNat 32 4).setWidth 64, 4⟩ : Region) = _
    rw [Taint.sub_setWidth spLo]; rfl
  obtain argsStk : (Region.mk (argAddr s 0) 20).Disjoint (below (s.gpr .esp) 4) := by
    rw [stkEq, argAddr_eq s 0 (by omega_using [spFit])]
    exact Offset.disjoint_below _ (by decide)
  obtain retStk : (Region.mk (addr32 (s.gpr .esp)) 4).Disjoint (below (s.gpr .esp) 4) := by
    rw [stkEq]; exact Offset.base_disjoint_below _ (by decide)
  rw [Ssse3.expandKey]
  apply WP.seq
  obtain ⟨s₀, run₀, scratch₀, keep₀⟩ := loadArg_ok s .eax 4 (argRead s rfl rfl rfl 4 (by decide))
  refine WP.of_runBlock ⟨s₀, run₀, ?_⟩
  have gpr₀ (r : Reg) (hr : r ≠ .eax) : s₀.gpr r = s.gpr r := keep₀.reg r (by simpa using hr)
  apply WP.seq
  rw [WP.block_append_iff, keySave_eq]
  apply WP.mono (saveCode_ok s₀ .eax savedReg 4 (by decide)
    (by rw [scratch₀]; omega_using [scratchFit]) (by rw [keep₀.wr, scratch₀]; exact writes))
  intro s₁ h₁
  obtain sp₁ : s₁.gpr .esp = s.gpr .esp := by rw [h₁.1]; exact gpr₀ .esp (by decide)
  obtain savedFrame : Frame [⟨addr32 (arg s 4), 512⟩] s.mem s₁.mem := by
    rw [h₁.2.2.2, keep₀.mem, scratch₀]
    apply (saveMem_frame_le _ _ _ 4 64 (by decide) (by decide)).sub
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨⟨addr32 (arg s 4), 512⟩, List.mem_cons_self, Region.sub_prefix (by decide)⟩
  obtain args₁ : ∀ i < 5, arg s₁ i = arg s i :=
    args_frame savedFrame sp₁ spFit (by simpa using argsScratch)
  apply WP.mono (pinKey_ok s₁ (argRead s₁ (h₁.2.1.trans keep₀.rd) (h₁.2.2.1.trans keep₀.wr) sp₁))
  intro s₂ ⟨key₂, len₂, ptr₂, zero₂, keep₂⟩
  rw [args₁ 0 (by decide)] at key₂
  rw [args₁ 1 (by decide)] at len₂
  rw [args₁ 3 (by decide)] at ptr₂
  obtain scratchFrame : Frame [⟨addr32 (arg s 4), 512⟩] s.mem s₂.mem := by
    rw [keep₂.mem]; exact savedFrame
  obtain sp₂ : s₂.gpr .esp = s.gpr .esp := (keep₂.reg .esp (by decide)).trans sp₁
  obtain rd₂ : s₂.rd = s.rd := keep₂.rd.trans (h₁.2.1.trans keep₀.rd)
  obtain wr₂ : s₂.wr = s.wr := keep₂.wr.trans (h₁.2.2.1.trans keep₀.wr)
  obtain source₂ : Spec.Rc2.bytesAt s₂.mem (addr32 (s₂.gpr .ebp)) (arg s 1).toNat =
      Spec.Rc2.bytesAt s.mem (addr32 (arg s 0)) (arg s 1).toNat := by
    rw [key₂]
    exact bytesAt_frame scratchFrame (by simpa using keyScratch) (by omega_using [])
  obtain read₂ : ∀ i < (arg s 1).toNat,
      InRegions (s₂.rd ++ s₂.wr) (addr32 (s₂.gpr .ebp) + BitVec.ofNat 64 i) 1 := by
    intro i hi
    rw [rd₂, wr₂, key₂, hrd, hwr]
    exact ⟨⟨addr32 (arg s 0), (arg s 1).toNat⟩, by simp,
      Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  obtain write₂ : ∀ i < 128, InRegions s₂.wr (addr32 (s₂.gpr .edi) + BitVec.ofNat 64 i) 1 := by
    intro i hi
    rw [wr₂, ptr₂, hwr]
    exact ⟨⟨addr32 (arg s 3), 128⟩, by simp, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  obtain lanes₂ : InRegions s₂.wr (addr32 (s₂.gpr .edi)) 16 := by
    rw [wr₂, ptr₂, hwr]
    exact ⟨⟨addr32 (arg s 3), 128⟩, by simp, by simp [Region.Contains]⟩
  obtain length : (Spec.Rc2.bytesAt s.mem (addr32 (arg s 0)) (arg s 1).toNat).length = (arg s 1).toNat := by
    simp [Spec.Rc2.bytesAt]
  -- The copy of the key.
  apply WP.seq
  apply WP.mono (copyLoop_ok s₂ (arg s 1).toNat ht ht' (by rw [key₂]; exact keyFit) (by rw [ptr₂]; exact outFit)
    (by simpa using len₂) zero₂ read₂ write₂ (by rw [key₂, ptr₂]; exact keyOut))
  intro s₃ ⟨_, frame₃, prefix₃⟩
  rw [source₂, ptr₂] at prefix₃
  obtain sp₃ : s₃.gpr .esp = s.gpr .esp := (frame₃.reg .esp (by decide)).trans sp₂
  obtain outFrame₃ : Frame [⟨addr32 (arg s 3), 128⟩] s₂.mem s₃.mem := by
    have h := frame₃.mem
    rw [ptr₂] at h; exact h
  -- The table's address.
  apply WP.seq
  rw [tableBase]
  apply WP.mono (symFrame_ok piSym s₃ (by rw [sp₃]; exact spLo))
  intro s₄ h₄
  obtain stkFrame₄ : Frame [below (s.gpr .esp) 4] s₃.mem s₄.mem := by
    have h := h₄.frame
    rw [sp₃] at h; exact h
  apply WP.seq
  obtain ⟨s₅, run₅, base₅, count₅, keep₅⟩ := takeBase_ok s₄
  refine WP.of_runBlock ⟨s₅, run₅, ?_⟩
  have gpr₅ (r : Reg) (h₁ : r ≠ .eax) (h₂ : r ≠ .ecx) (h₃ : r ≠ .ebp) : s₅.gpr r = s₃.gpr r :=
    (keep₅.reg r (by simp [h₂, h₃])).trans (h₄.gpr r (by simp [h₁, h₂]))
  obtain ptr₅ : s₅.gpr .edi = arg s 3 :=
    (gpr₅ .edi (by decide) (by decide) (by decide)).trans ((frame₃.reg .edi (by decide)).trans ptr₂)
  obtain len₅ : s₅.gpr .esi = arg s 1 :=
    (gpr₅ .esi (by decide) (by decide) (by decide)).trans ((frame₃.reg .esi (by decide)).trans len₂)
  obtain sp₅ : s₅.gpr .esp = s.gpr .esp := (gpr₅ .esp (by decide) (by decide) (by decide)).trans sp₃
  obtain rd₅ : s₅.rd = s.rd := keep₅.rd.trans (h₄.rd.trans (frame₃.rd.trans rd₂))
  obtain wr₅ : s₅.wr = s.wr := keep₅.wr.trans (h₄.wr.trans (frame₃.wr.trans wr₂))
  obtain look₅ : LookPre s₅ := by
    refine ⟨?_, ?_⟩
    · rw [wr₅, ptr₅, hwr]
      exact ⟨⟨addr32 (arg s 3), 128⟩, by simp, by simp [Region.Contains]⟩
    · rw [base₅, h₄.addr, runBlock_syms run₅, h₄.syms]
  obtain write₅ : ∀ i < 128, InRegions s₅.wr (addr32 (s₅.gpr .edi) + BitVec.ofNat 64 i) 1 := by
    intro i hi
    rw [wr₅, ptr₅, hwr]
    exact ⟨⟨addr32 (arg s 3), 128⟩, by simp, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  obtain prefix₅ : Proof.Rc2.BytesPrefix s₅.mem (addr32 (arg s 3))
      (Proof.Rc2.fill (Spec.Rc2.bytesAt s.mem (addr32 (arg s 0)) (arg s 1).toNat) 0) (arg s 1).toNat := by
    rw [keep₅.mem]
    exact prefix_frame prefix₃ ht' stkFrame₄ (by simpa using stkOut.symm)
  -- The fill, and the reduction.
  apply WP.seq
  apply VG.X86.WP.mono_syms (maybeFill_ok lookOk s₅ (Spec.Rc2.bytesAt s.mem (addr32 (arg s 0)) (arg s 1).toNat)
    (by rw [length]; exact ht) (by rw [length]; exact ht') (by rw [ptr₅]; exact outFit)
    (by rw [length, len₅]; simp) (by rw [length, count₅, h₄.gpr .esi (by decide), frame₃.reg .esi (by decide), len₂]; simp)
    write₅ look₅ (by rw [ptr₅, length]; exact prefix₅))
  intro s₆ ⟨_, frame₆, prefix₆⟩ sy₆
  rw [ptr₅, length] at prefix₆
  obtain ptr₆ : s₆.gpr .edi = arg s 3 := (frame₆.reg .edi (by decide)).trans ptr₅
  obtain sp₆ : s₆.gpr .esp = s.gpr .esp := (frame₆.reg .esp (by decide)).trans sp₅
  obtain outFrame₆ : Frame [⟨addr32 (arg s 3), 128⟩] s₅.mem s₆.mem := by
    have h := frame₆.mem
    rw [ptr₅] at h; exact h
  -- Memory from the entry: the saved registers, the schedule and the stack.
  obtain frame₆' : Frame [⟨addr32 (arg s 4), 512⟩, ⟨addr32 (arg s 3), 128⟩, below (s.gpr .esp) 4] s.mem s₆.mem := by
    refine (scratchFrame.mono (by simp)).trans ((outFrame₃.mono (by simp)).trans ((stkFrame₄.mono (by simp)).trans ?_))
    rw [← keep₅.mem]
    exact outFrame₆.mono (by simp)
  obtain args₆ := args_frame frame₆' sp₆ spFit (by simpa using ⟨argsScratch, argsOut, argsStk⟩)
  apply WP.seq
  apply WP.mono (expandReduce_ok lookOk s₆ _ (arg s 2).toNat hb hb' (by rw [ptr₆]; exact outFit)
    (argRead s₆ (frame₆.rd.trans rd₅) (frame₆.wr.trans wr₅) sp₆ 2 (by decide))
    (by simpa only [arg, argAddr, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq, addr32,
      BitVec.ofNat_eq_ofNat] using args₆ 2 (by decide))
    (by rw [frame₆.wr, frame₆.reg .edi (by decide)]; exact write₅)
    (lookOk.keep s₅ s₆ look₅ frame₆.wr (frame₆.reg .edi (by decide)) (frame₆.reg .ebp (by decide)) sy₆)
    (by rw [ptr₆]; exact prefix₆))
  intro s₇ h₇
  obtain core := h₇.1
  obtain outFrame₇ : Frame [⟨addr32 (arg s 3), 128⟩] s₆.mem s₇.mem := by
    have h := core.mem
    rw [ptr₆] at h; exact h
  obtain sp₇ : s₇.gpr .esp = s.gpr .esp := (core.reg .esp (by decide)).trans sp₆
  obtain rd₇ := core.rd.trans (frame₆.rd.trans rd₅)
  obtain wr₇ := core.wr.trans (frame₆.wr.trans wr₅)
  obtain expanded : Proof.Rc2.BytesPrefix s₇.mem (addr32 (arg s 3))
      (Spec.Rc2.expandBytes (Spec.Rc2.bytesAt s.mem (addr32 (arg s 0)) (arg s 1).toNat) (arg s 2).toNat) 128 := by
    have h := h₇.2
    rw [ptr₆] at h
    rw [Proof.Rc2.expandBytes_eq, length]; exact h
  rw [WP.block_append_iff]
  obtain frame₇ : Frame [⟨addr32 (arg s 4), 512⟩, ⟨addr32 (arg s 3), 128⟩, below (s.gpr .esp) 4] s.mem s₇.mem :=
    frame₆'.trans (outFrame₇.mono (by simp))
  obtain args₇ := args_frame frame₇ sp₇ spFit (by simpa using ⟨argsScratch, argsOut, argsStk⟩)
  obtain ⟨s₈, run₈, base₈, keep₈⟩ := loadArg_ok s₇ .eax 4 (argRead s₇ rd₇ wr₇ sp₇ 4 (by decide))
  refine WP.of_runBlock ⟨s₈, run₈, ?_⟩
  rw [args₇ 4 (by decide)] at base₈
  obtain rd₈ := keep₈.rd.trans rd₇
  obtain wr₈ := keep₈.wr.trans wr₇
  obtain scratchRead : ∀ i ∈ List.range 4,
      InRegions (s₈.rd ++ s₈.wr) (addr32 (s₈.gpr .eax) + BitVec.ofNat 64 (4 * i)) 4 := by
    intro i hi
    rw [rd₈, wr₈, base₈, hrd, hwr]
    obtain bound := List.mem_range.mp hi
    exact ⟨⟨addr32 (arg s 4), 512⟩, by simp, Offset.contains_base _ (by omega_using [bound]) (by omega_using [bound])⟩
  -- After the saves, only the schedule and the stack change.
  obtain later : Frame [⟨addr32 (arg s 3), 128⟩, below (s.gpr .esp) 4] s₂.mem s₇.mem := by
    refine (outFrame₃.mono (by simp)).trans ((stkFrame₄.mono (by simp)).trans ?_)
    rw [← keep₅.mem]
    exact (outFrame₆.mono (by simp)).trans (outFrame₇.mono (by simp))
  obtain stored : ∀ i ∈ List.range 4,
      s₈.mem.readW (addr32 (s₈.gpr .eax) + BitVec.ofNat 64 (4 * i)) 32 = s.gpr (savedReg i) := by
    intro i hi
    obtain bound := List.mem_range.mp hi
    rw [keep₈.mem, base₈, later.readW (r := ⟨addr32 (arg s 4), 512⟩)
      (Offset.contains_base _ (by omega_using [bound]) (by omega_using [bound]))
      (by simpa using ⟨outScratch.symm, stkScratch.symm⟩) (by decide),
      keep₂.mem, h₁.2.2.2, scratch₀]
    rw [saveMem_read _ _ _ 4 (by decide) i bound]
    exact gpr₀ _ (by
      obtain sep : ∀ i ∈ List.range 4, savedReg i ≠ .eax := by decide
      exact sep i hi)
  rw [keyRestore_eq]
  apply WP.mono (restoreCode_ok s₈ .eax savedReg (List.range 4) s.gpr (by rw [base₈]; omega_using [scratchFit])
    (by decide) (by decide) scratchRead stored)
  intro s₉ h₉
  constructor
  · constructor
    · intro r hr
      by_cases he : r = .esp
      · subst r
        exact (h₉.2.reg .esp (by decide)).trans ((keep₈.reg .esp (by decide)).trans sp₇)
      · exact h₉.1 r (by
          obtain covered : ∀ r ∈ calleeSaved, r ≠ .esp → r ∈ (List.range 4).map savedReg := by decide
          exact covered r hr he)
    · rw [h₉.2.mem, keep₈.mem]
      exact frame₇.readW (Region.contains_self _ _) (by simpa [addr32] using ⟨retScratch, retOut, retStk⟩) (by decide)
  · change Spec.Rc2.scheduleAt s₉.mem (addr32 (arg s 3)) = _
    rw [h₉.2.mem, keep₈.mem]
    exact Proof.Rc2.scheduleAt_expanded expanded

/-! ## Constant time -/

/-- Only `esp` and the arguments are public; the frame in which the function takes the table's address
is within the four bytes of stack it may use. -/
def keyTaint : VG.X86.Taint.T :=
  { regs := .ofList [.esp], flags := false, lens := [128, 512], argLen := 24, room := 4 }

theorem keyTaint_wf {s : State} (h : (keyContractS 4).pre s) : VG.X86.Taint.Wf keyTaint s := by
  obtain ⟨⟨_, wr, _, _, osc, ao, asc, ro, rsc, _, ofit, sfit, spfit, _⟩, spLo, so, ssc⟩ := h
  refine Taint.Wf.entryRoom rfl ⟨fun _ => ⟨?_, ?_, ?_⟩, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim, fun _ => ⟨spfit, ?_⟩,
    fun _ h => (List.not_mem_nil h).elim⟩ fun _ => ⟨spLo, ?_⟩
  · rw [wr]
    exact .cons (Nat.le_refl _) (.cons (Nat.le_refl _) .nil)
  · simp only [wr, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil,
      and_true]
    exact ⟨osc, fun _ h => h.elim⟩
  · simp only [wr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · have := (arg s 3).isLt
      simp only [addr32, BitVec.toNat_setWidth]; omega_using [ofit, this]
    · have := (arg s 4).isLt
      simp only [addr32, BitVec.toNat_setWidth]; omega_using [sfit, this]
  · simp only [keyTaint, wr, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · exact Taint.frame_disjoint (n := 20) (by omega_using [spfit]) ro ao
    · exact Taint.frame_disjoint (n := 20) (by omega_using [spfit]) rsc asc
  · show ∀ r ∈ s.wr, Region.Disjoint ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 4, 4⟩ r
    rw [← Taint.sub_setWidth spLo, wr]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact so
    · exact ssc

theorem keyTaint_agree {s₁ s₂ : State} (h₁ : (keyContractS 4).pre s₁) (h₂ : (keyContractS 4).pre s₂)
    (hp : keyContract.pub s₁ s₂) : VG.X86.Taint.Agree keyTaint s₁ s₂ := by
  obtain ⟨sp, args⟩ := hp
  have fit : ∀ s, (keyContractS 4).pre s → (s.gpr .esp).toNat + 24 ≤ 2 ^ 32 := by
    intro s hs; exact hs.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun _ => ?_,
    keyTaint_wf h₁, keyTaint_wf h₂, VG.X86.Taint.slotsOk_empty,
    VG.X86.Taint.slotsAgree_empty, fun _ => sp, fun k h4 hk => ?_⟩
  · simp only [keyTaint, RegSet.mem_ofList, List.mem_singleton] at hr
    subst r; exact sp
  · rw [h₁.1.2.1, h₂.1.2.1, args 3 (by decide), args 4 (by decide)]
  · simp only [keyTaint] at hk
    rw [show Taint.depth keyTaint.stk = 0 from rfl, Nat.zero_add]
    rw [Taint.argByte_eq (fit _ h₁) h4 hk, Taint.argByte_eq (fit _ h₂) h4 hk,
      Mem.readW_byte s₁.mem _ (Nat.mod_lt _ (by decide)),
      Mem.readW_byte s₂.mem _ (Nat.mod_lt _ (by decide))]
    exact congrArg _ (args ((k - 4) / 4) (by omega_using [hk]))

theorem expandKey_constantTime : ConstantTime isa (keyContractS 4).pre keyContract.pub Ssse3.expandKey := by
  exact VG.Taint.constantTime (A := VG.X86.sseTaint) keyTaint (fun _ _ h₁ h₂ hp => keyTaint_agree h₁ h₂ hp)
    (by taint_decide)

/-! ## The key expansion `init` calls -/

theorem key_nosp : NoSp Ssse3.expandKey := NoSp.of_all (by lit_decide)

theorem key_stack : stackUse Ssse3.expandKey = 4 := by lit_decide

/-- `vg_rc2_expand_key_ssse3`. -/
def key : KeyFn 4 where
  name := keyName
  code := Ssse3.expandKey
  correct := key_body_correct
  ct := expandKey_constantTime
  nosp := key_nosp
  stack := key_stack

end VG.Proof.Rc2.X86.Ssse3

end

/-!
# RC2 on x86 (32-bit), without secret residue

`vg_rc2_cbc_init`, `vg_rc2_cbc_encrypt_chained` and
`vg_rc2_cbc_decrypt_chained` as emitted (`Impl.Rc2.X86.Fn`), each followed by
the zeroing of the stack below `esp` that it uses and the clearing of the
registers a callee may change (`X86.Scrub.verifiedScrubbedAll`); and
`vg_rc2_cbc_init_ssse3` (`Impl.Rc2.X86.Fn.cbcInitSsse3`), `init` over the key
expansion that reads PITABLE by `pshufb` (`Proof.Rc2.X86.Ssse3.key`), which
uses four more bytes of stack. Their postconditions read the memory on
return only within their buffers (`Proof.Rc2.cbcInitPostOut_local`,
`Proof.Rc2.cbcEncChainedPostOut_local`,
`Proof.Rc2.cbcDecChainedPostOut_local`).
-/

@[expose] public section

namespace VG.Proof.Rc2.X86.Scrub

open VG.X86 VG.X86.Scrub

/-! ## Postconditions -/

theorem cbcInitOut : PostOut (Spec.Rc2.cbcInitContract X86.abi 632) (Spec.Rc2.cbcInitSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain (Proof.Rc2.cbcInitPostOut_local _)

theorem cbcInitSsse3Out :
    PostOut (Spec.Rc2.cbcInitContract X86.abi 636) (Spec.Rc2.cbcInitSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain (Proof.Rc2.cbcInitPostOut_local _)

theorem cbcEncryptChainedOut :
    PostOut (Spec.Rc2.cbcEncryptChainedContract X86.abi 560) (Spec.Rc2.cbcChainedSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain (Proof.Rc2.cbcEncChainedPostOut_local (pb := 32))

theorem cbcDecryptChainedOut :
    PostOut (Spec.Rc2.cbcDecryptChainedContract X86.abi 560) (Spec.Rc2.cbcChainedSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain (Proof.Rc2.cbcDecChainedPostOut_local (pb := 32))

/-! ## The functions as emitted -/

/-- `Spec.Rc2.cbcInitApi` as emitted (`Impl.Rc2.X86.Fn.cbcInit`) meets its contract
in constant time and returns without secret residue. -/
theorem cbcInit_scrubbed :
    VerifiedScrubbed X86.target Impl.Rc2.X86.Fn.cbcInit (Spec.Rc2.cbcInitContract X86.abi 632) 32 :=
  verifiedScrubbedAll (api := Spec.Rc2.cbcInitApi)
    { code := Impl.StackScratch.X86.withStackScratch 608 6 Impl.Rc2.X86.Stream.init
      verified := Proof.Rc2.X86.Stream.init_framed }
    cbcInitOut

/-! ### `init` with PITABLE read by `pshufb` -/

/-- `init` over `vg_rc2_expand_key_ssse3`, with its working space as an argument. -/
theorem initSsse3_verified :
    Verified X86.target Impl.Rc2.X86.Ssse3.init (Proof.Rc2.cbcInitScratchContract X86.abi 28) :=
  Proof.Rc2.X86.Stream.init_verifiedS Proof.Rc2.X86.Ssse3.key Proof.Rc2.X86.Stream.init_implies28

theorem initSsse3FrameSat_pre : ∃ s, (Spec.Rc2.cbcInitContract X86.abi 636).pre s := by
  implies_sat [Spec.Rc2.cbcInitContract, Spec.Rc2.cbcInitSig, Spec.Rc2.cbcInitPost, X86.abi,
    X86.argSlots, X86.argVal, X86.argBytes]
    [Proof.Rc2.X86.Stream.initFrameSat, Proof.Rc2.X86.Stream.initSat, X86.arg, X86.argAddr, Mem.readW, Mem.read]
    using Proof.Rc2.X86.Stream.initFrameSat

/-- With its working space in a frame of 608 bytes, as `Proof.Rc2.X86.Stream.init_framed`. -/
theorem initSsse3_framed :
    Verified X86.target
      (Impl.StackScratch.X86.withStackScratch 608 6 Impl.Rc2.X86.Ssse3.init)
      (Spec.Rc2.cbcInitContract X86.abi 636) :=
  X86.Verified.stackScratch (sig := Spec.Rc2.cbcInitSig) (nm := "scratch") (e := .u64)
    (n := 72) (post := Spec.Rc2.cbcInitPost X86.abi.ptrBits) (wa := true) (stack := 28)
    (bytes := 608) initSsse3_verified (by decide) (by lit_decide) (by lit_decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Rc2.cbcInitPost_local _)
    (fun vs m m₁ m₂ r hl _ hb h => Proof.Rc2.cbcInitPostOut_local _ vs m m₁ m₂ r hl hb h) initSsse3FrameSat_pre

/-- `Spec.Rc2.cbcInitApi` with PITABLE read by `pshufb`, as emitted
(`Impl.Rc2.X86.Fn.cbcInitSsse3`), meets its contract in constant time and
returns without secret residue. -/
theorem cbcInitSsse3_scrubbed :
    VerifiedScrubbed X86.target Impl.Rc2.X86.Fn.cbcInitSsse3 (Spec.Rc2.cbcInitContract X86.abi 636) 32 :=
  verifiedScrubbedAll (api := Spec.Rc2.cbcInitApi)
    { code := Impl.StackScratch.X86.withStackScratch 608 6 Impl.Rc2.X86.Ssse3.init
      verified := initSsse3_framed }
    cbcInitSsse3Out

/-- `Spec.Rc2.cbcEncryptChainedApi` as emitted (`Impl.Rc2.X86.Fn.cbcEncryptChained`) meets its contract
in constant time and returns without secret residue. -/
theorem cbcEncryptChained_scrubbed :
    VerifiedScrubbed X86.target Impl.Rc2.X86.Fn.cbcEncryptChained (Spec.Rc2.cbcEncryptChainedContract X86.abi 560) 0 :=
  verifiedScrubbedAll (api := Spec.Rc2.cbcEncryptChainedApi)
    { code := Impl.StackScratch.X86.withStackScratch 544 4 Impl.Rc2.X86.Cbc.encrypt
      verified := Proof.Rc2.X86.Cbc.encryptChained_framed }
    cbcEncryptChainedOut

/-- `Spec.Rc2.cbcDecryptChainedApi` as emitted (`Impl.Rc2.X86.Fn.cbcDecryptChained`) meets its contract
in constant time and returns without secret residue. -/
theorem cbcDecryptChained_scrubbed :
    VerifiedScrubbed X86.target Impl.Rc2.X86.Fn.cbcDecryptChained (Spec.Rc2.cbcDecryptChainedContract X86.abi 560) 0 :=
  verifiedScrubbedAll (api := Spec.Rc2.cbcDecryptChainedApi)
    { code := Impl.StackScratch.X86.withStackScratch 544 4 Impl.Rc2.X86.Cbc.decrypt
      verified := Proof.Rc2.X86.Cbc.decryptChained_framed }
    cbcDecryptChainedOut

end VG.Proof.Rc2.X86.Scrub
