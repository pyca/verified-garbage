module

public import VerifiedGarbage.Proof.Framework.PlainSimp
import Mathlib.Tactic.ClearExcept
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombPublic
public import VerifiedGarbage.Proof.Weierstrass.CombW
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Comb
public import VerifiedGarbage.Proof.Weierstrass.CombLay
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TComb
import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
public import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
public import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.Framework.Range
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
public import VerifiedGarbage.Proof.Mont.AArch64.Rounds
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
public import VerifiedGarbage.Proof.Weierstrass.Pow
public import VerifiedGarbage.Proof.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
public import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombDigit
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
public import VerifiedGarbage.Proof.Weierstrass.Law3
public import VerifiedGarbage.Proof.Weierstrass.CombDigitW
public import VerifiedGarbage.Proof.Ed25519.AArch64.SqrRows
public import VerifiedGarbage.Proof.Framework.AArch64.Simd
public import VerifiedGarbage.Proof.Framework.AArch64.Simd64
public import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
public import VerifiedGarbage.Proof.Framework.BitByte
public import VerifiedGarbage.Proof.Mont.AArch64.P256Square
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Blocks
public import VerifiedGarbage.Proof.Weierstrass.AArch64.CombSelect
public import VerifiedGarbage.Proof.Weierstrass.AArch64.MontCall
public import VerifiedGarbage.Proof.Weierstrass.AArch64.MontFn384
public import VerifiedGarbage.Proof.Weierstrass.Words
public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.Mont.Words
public import VerifiedGarbage.Proof.Weierstrass.Comb
public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Impl.Mont.AArch64
import VerifiedGarbage.Proof.Mont.AArch64.Words

/-! ### `Weierstrass.AArch64.TCombTbl`, which this module and modules that import it used -/

section

/-!
# The comb from tables in memory on AArch64: the tables

The tables at `T` (`TblMem`): `ws.length` words, readable, word `i` at
`T + 8 i` the word `i` of `ws`; they survive a change of the working space
only (`TblMem.unch`). For the comb's words (`tcombWords`), the words of
entry `m` of table `j` are its coordinates in Montgomery form
(`tbl_entry`, `tcombWords_entry`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass

/-- The words `ws` at `T`, readable (in one region). -/
structure TblMem (s : State) (T : Addr) (ws : List (BitVec 64)) : Prop where
  rd : InRegions (s.rd ++ s.wr) T (8 * ws.length)
  val : ∀ i < ws.length, s.mem.readW (T + BitVec.ofNat 64 (8 * i)) 64 = ws.getD i 0

/-- The tables survive a change of the memory that keeps their bytes and the
regions. -/
theorem TblMem.unch {s s' : State} {T : Addr} {ws : List (BitVec 64)} (h : TblMem s T ws)
    (hrd : s'.rd ++ s'.wr = s.rd ++ s.wr)
    (hm : ∀ i < ws.length, ∀ b < 8,
      s'.mem (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) =
        s.mem (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    TblMem s' T ws :=
  ⟨hrd ▸ h.rd, fun i hi => by
    rw [← h.val i hi]; exact Mem.readW_congr fun b hb => hm i hi b (by omega_using [hb])⟩

/-- The `x` and `y` of entry `m` of table `j`, in Montgomery form, at
`16 n m` and `16 n m + 8 n` bytes into the table, at `T + 16 n H j`. -/
theorem tbl_entry {s : State} {T : Addr} {n R p H J : Nat} {tbl : List (List (Nat × Nat))}
    (hT : TblMem s T (tcombWords n R p tbl)) (hJ : tbl.length = J)
    (hH : ∀ j < J, (tbl.getD j []).length = H) {j m : Nat} (hj : j < J) (hm : m < H)
    (hx : (combAt tbl j m).1 * R % p < 2 ^ (64 * n)) (hy : (combAt tbl j m).2 * R % p < 2 ^ (64 * n)) :
    wordsVal s.mem (T + BitVec.ofNat 64 (j * (16 * n * H))) (16 * n * m) n = (combAt tbl j m).1 * R % p ∧
    wordsVal s.mem (T + BitVec.ofNat 64 (j * (16 * n * H))) (16 * n * m + 8 * n) n =
      (combAt tbl j m).2 * R % p :=
  tcombWords_entry hT.val hJ hH hj hm hx hy

end VG.Proof.Weierstrass.AArch64

end

end

/-! ### `Weierstrass.TCombLay`, which only this module used -/

section

/-!
# The fixed-base comb from tables in memory: where it keeps its numbers

As the comb's (`CombLay`), with the table of bits `w J` bytes, past the
scalar's `kbytes` cleared in words by the comb (`TCombLay`). `TCombCfg.toComb` is the comb of
the same slots with no tables, whose layout this one gives
(`TCombLay.comb`): so the addition's facts are the comb's.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open VG VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64 VG.Proof.Mont

/-- The comb of the same slots, with `J` empty tables. -/
def _root_.VG.Impl.Weierstrass.AArch64.TCombCfg.toComb (K : TCombCfg) : CombCfg where
  M := K.M
  S := K.S
  A := K.A
  E := K.E
  D := K.D
  neg := K.neg
  zero := K.zero
  bits := K.bits
  tbl := List.replicate K.J []
  start := K.start
  one := K.one

theorem _root_.VG.Impl.Weierstrass.AArch64.TCombCfg.toComb_J (K : TCombCfg) : K.toComb.J = K.J := by
  simp [CombCfg.J, TCombCfg.toComb]

/-- The words of the table of bits that the comb clears, past the scalar's
`kbytes`, up to `w J`. -/
def _root_.VG.Impl.Weierstrass.AArch64.TCombCfg.zw (K : TCombCfg) : Nat := (K.w * K.J - K.kbytes + 7) / 8

/-- What the comb writes: the comb's, and the cleared words of the table of
bits. -/
def tcombW (K : TCombCfg) : List (Nat × Nat) := combW K.toComb ++ [(K.bits + K.kbytes, 8 * K.zw)]

/-- The comb's layout (`CombLay` of `toComb`), the table of bits of `w J` bytes (and its cleared words) in the working space,
apart from what the loop writes and its cleared words apart from the
slots and the modulus, with offsets `ldrb` encodes, and the digits'
width and number in range. -/
structure TCombLay (K : TCombCfg) (size : Nat) : Prop where
  comb : CombLay K.toComb size
  w : 4 ≤ K.w ∧ K.w < 9
  kbytes : K.kbytes ≤ K.w * K.J
  bits : K.bits + K.kbytes + 8 * K.zw ≤ size
  bits8 : 0 < K.zw → (K.bits + K.kbytes) % 8 = 0
  bitsw : K.bits + K.w * K.J ≤ 4096
  bits_w : ∀ w ∈ combW K.toComb, K.bits + K.kbytes + 8 * K.zw ≤ w.1 ∨ w.1 + w.2 ≤ K.bits
  bits_sl : ∀ x ∈ K.M.mo :: combSlots K.toComb,
    K.bits + K.kbytes + 8 * K.zw ≤ x ∨ x + 8 * K.M.n ≤ K.bits + K.kbytes
  n8 : K.M.n ≤ 9
  n2 : K.M.n % 2 = 1 → 5 ≤ K.M.n ∧ K.E.y = K.E.x + 8 * K.M.n
  e16 : K.E.x % 16 = 0 ∧ (K.M.n % 2 = 0 → K.E.y % 16 = 0)
  tbl : 16 * K.M.n * K.H ≤ 32768 ∧ K.tblBytes < 65536

end VG.Proof.Weierstrass

end

end

/-!
# The fixed-base comb from tables in memory on AArch64

As the comb (`Proof/Weierstrass/AArch64/Comb.lean`), for digits of `w` bits
and tables in memory (`Impl/Weierstrass/AArch64/TComb.lean`): iteration `j`
selects the entry of the digit's magnitude (`digitW_ok`, whose
words are the entry's coordinates in Montgomery form, `tbl_entry`), negates
`y` for a negative digit (`tentry_ok`), and adds it to `A` (the
comb's addition, on `toComb`), so that `A`, which represented `[combEW (j+1)]G`,
represents `[combEW j]G` (`combW_add`, `tstep_ok`); after the `J` digits,
`[k]G` (`tcomb_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open Spec.Weierstrass

/-- The registers the comb from tables changes: the comb's, the rest of the
entry's, and `x21` and `x30`, the address of the table of the next window's
entry the pipelined comb selects (`TCombCfg.combJP`, `TCombCfg.combJP2`). -/
def tcombClob (n : Nat) : List Reg := entryRegs n ++ combClob n ++ [.x21, .x30]

theorem combClob_tcombClob {n : Nat} : ∀ r ∈ combClob n, r ∈ tcombClob n := fun _ hr =>
  List.mem_append_left _ (List.mem_append_right _ hr)

/-- `x ∈ l` for the comb's lists, through `toComb`. -/
macro "tcomb_mem" : tactic => `(tactic| plain_simp_names first
                   | list_mem
                   | (simp only [List.mem_cons, List.mem_append, List.mem_singleton, true_or, or_true, combSlots,
                       combWs, combRo, rcbW, rcbR, List.cons_append, List.nil_append, TCombCfg.toComb]))

/-- The selection's registers are neither `x0` nor `x19`. -/
theorem sel_regs {n : Nat} (hn : n ≤ 9) {r : Reg} (hr : r = .x0 ∨ r = .x19) :
    r ∉ Reg.x1 :: Reg.x2 :: Reg.x3 :: Reg.x4 :: Reg.x5 :: Reg.x6 :: Reg.x7 :: Reg.x16 :: Reg.x17 ::
      entryRegs n := by
  intro h
  simp only [List.mem_cons] at h
  rcases hr with rfl | rfl <;>
  rcases h with h | h | h | h | h | h | h | h | h | h <;>
    first | exact absurd h (by decide) | exact entryRegs_regs n hn _ h (by simp)

theorem tcombClob_sub : ∀ n ≤ 9, ∀ r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x9, .x16, .x17] ++
    entryRegs n, r ∈ tcombClob n := by decide +kernel

/-- The table's words are where the selection loads them. -/
theorem tbl_addr (T : Addr) (n H j e i : Nat) :
    T + BitVec.ofNat 64 (j * (16 * n * H)) + BitVec.ofNat 64 (16 * n * e + 8 * i) =
      T + BitVec.ofNat 64 (8 * (j * (H * (2 * n)) + e * (2 * n) + i)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  grind

/-- What `select` and `selectPublic` do, of any code `sel`. -/
def TSelOk (K : TCombCfg) (sel : Prog isa) : Prop :=
  ∀ {s : State} {base : Addr} {size : Nat}, Scr s base size → ∀ {j a : Nat} {T : Addr},
    s.gpr .x19 = BitVec.ofNat 64 j → s.gpr .x2 = BitVec.ofNat 64 a → a ≤ K.H → K.H % 2 = 0 → 0 < K.H →
    16 * K.M.n * K.H ≤ 32768 → K.tblBytes < 65536 → K.H ≤ 128 → s.syms K.tsym = T →
    (∀ d ∈ [K.E.x, K.E.y, K.E.z], d + 8 * K.M.n ≤ size ∧ d % 8 = 0) →
    (K.E.x % 16 = 0 ∧ (K.M.n % 2 = 0 → K.E.y % 16 = 0)) →
    ((K.E.x + 8 * K.M.n ≤ K.E.y ∨ K.E.y + 8 * K.M.n ≤ K.E.x) ∧
      (K.E.x + 8 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.x) ∧
      (K.E.y + 8 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.y)) →
    K.one < 2 ^ (64 * K.M.n) →
    InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (j * K.tblBytes)) (16 * K.M.n * K.H) →
    (∀ e < K.H, ∀ i < 2 * K.M.n, ∀ b < 8, size ≤ ofs base
      (T + BitVec.ofNat 64 (j * K.tblBytes) + BitVec.ofNat 64 (16 * K.M.n * e + 8 * i) + BitVec.ofNat 64 b)) →
    WP isa sel s fun t =>
      wordsVal t.mem base K.E.x K.M.n = (if 1 ≤ a then
        wordsVal s.mem (T + BitVec.ofNat 64 (j * K.tblBytes)) (16 * K.M.n * (a - 1)) K.M.n else 0) ∧
      wordsVal t.mem base K.E.y K.M.n = (if 1 ≤ a then
        wordsVal s.mem (T + BitVec.ofNat 64 (j * K.tblBytes)) (16 * K.M.n * (a - 1) + 8 * K.M.n) K.M.n
        else K.one) ∧
      wordsVal t.mem base K.E.z K.M.n = (if 1 ≤ a then K.one else 0) ∧
      KeepRegs (.x1 :: .x2 :: .x3 :: .x4 :: .x5 :: .x6 :: .x7 :: .x16 :: .x17 :: entryRegs K.M.n) s t ∧
      Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)] s.mem t.mem

/-! ## The loop -/

/-- The tables survive a change of the working space only. -/
theorem TblMem.of_unch {s s' : State} {T : Addr} {ws : List (BitVec 64)} {base : Addr} {size : Nat}
    {W : List (Nat × Nat)} (h : TblMem s T ws) (hrd : s'.rd ++ s'.wr = s.rd ++ s.wr)
    (hU : Unch base W s.mem s'.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ size)
    (hout : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    TblMem s' T ws :=
  h.unch hrd fun i hi b hb => hU _ fun w hw => Or.inr (by have := hW w hw; have := hout i hi b hb; omega_arith)

/-- What the comb reads and never writes, at the start: the curve's `a` and
`3b`, zero, the table of the scalar's bits (`kbytes` bytes, the rest of its
`w J` zero after `init`), the tables' address, and the tables, apart from the
working space. -/
structure TCombFixed (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (s₀ : State) (k : Nat)
    (T : Addr) (ws : List (BitVec 64)) : Prop where
  a : tmv C K.M.n base s₀ K.S.a = Fin.ofNat C.p C.a
  b : tmv C K.M.n base s₀ K.S.b3 = Fin.ofNat C.p C.b
  ro_lt : ∀ x ∈ combRo K.toComb, wordsVal s₀.mem base x K.M.n < C.p
  zero : wordsVal s₀.mem base K.zero K.M.n = 0
  bits : ∀ t < K.kbytes, s₀.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0
  k_lt : k < 2 ^ K.kbytes
  tsym : s₀.syms K.tsym = T
  tbl : TblMem s₀ T ws
  out : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)

/-- What the comb writes is in the working space. -/
theorem tcombW_size {K : TCombCfg} {C : Curve} {size : Nat} {mem : Mem} {base : Addr}
    (hL : TCombLay K size) (hM : ModOkA K.M size C.p mem base) : ∀ w ∈ tcombW K, w.1 + w.2 ≤ size := by
  intro w hw
  simp only [tcombW, combW, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with (⟨y, hy, rfl⟩ | rfl) | rfl
  · exact hL.comb.lay.le y (combWs_slots _ y hy)
  · exact hM.tmp
  · exact hL.bits

/-- A slot read only is apart from what the comb writes. -/
theorem tcombW_ro {K : TCombCfg} {size : Nat} (hL : TCombLay K size) {x : Nat}
    (hx : x ∈ combRo K.toComb) : ∀ w ∈ tcombW K, x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact combW_ro hL.comb hx w hw
  · simp only [List.mem_singleton] at hw; subst hw
    have := hL.bits_sl x (List.mem_cons_of_mem _ (combRo_slots x hx)); dsimp only; omega_using [this]

/-- The bytes of the table of bits, apart from what the loop writes. -/
theorem combW_bits {K : TCombCfg} {size : Nat} (hL : TCombLay K size) {t : Nat} (ht : t < K.w * K.J) :
    ∀ w ∈ combW K.toComb, K.bits + t + 1 ≤ w.1 ∨ w.1 + w.2 ≤ K.bits + t := by
  have : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  intro w hw; have := hL.bits_w w hw; omega_arith

end VG.Proof.Weierstrass.AArch64
