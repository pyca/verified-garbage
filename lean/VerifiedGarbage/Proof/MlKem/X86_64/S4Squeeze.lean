module

public import VerifiedGarbage.Proof.Sha3.Compl
public import VerifiedGarbage.Proof.Sha3.Seed34
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Bitslice.Lanes
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Base
public import VerifiedGarbage.Proof.Sha3.X86_64.Permute
import VerifiedGarbage.Proof.Sha3.X86_64.X4.Wp
public import VerifiedGarbage.Impl.Sha3.X86_64.X4Reg
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Round
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Sha3.X86_64.Round
import VerifiedGarbage.Proof.Framework.X86_64.Spill
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-! ### `Sha3.X86_64.X4R.Loop`, which this module and modules that import it used -/

section

/-! ### `Sha3.X86_64.X4.Loop`, which this module and modules that import it used -/

section

/-!
# Keccak-f[1600] four times at once on x86-64: the memory

Where the permutations read and write (`Pre4`).
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.X4

open VG VG.X86_64 VG.Impl.Sha3.X86_64.X4
open VG.Spec.Sha3 (keccakF rnd RC)
open VG.Proof.Sha3 (C outState outState_eq foldl_succ)

/-- Where `permute4` reads and writes: the four states at `src`, and the 800
bytes at `oth`, which do not overlap. -/
structure Pre4 (s₀ : State) (src oth : Addr) : Prop where
  src_in : ∀ i < 25, InRegions s₀.wr (src + BitVec.ofNat 64 (32 * i)) 32
  oth_in : ∀ i < 25, InRegions s₀.wr (oth + BitVec.ofNat 64 (32 * i)) 32
  src_oth : Region.Disjoint ⟨src, 800⟩ ⟨oth, 800⟩

theorem in_append {rd wr : List Region} {a : Addr} {n : Nat} (h : InRegions wr a n) :
    InRegions (rd ++ wr) a n :=
  let ⟨r, hr, hc⟩ := h
  ⟨r, List.mem_append_right _ hr, hc⟩

/-! ## The table of the round constants -/

open VG.Impl.Sha3.X86_64.X4R (rcName rcTab rcAt rcInit rcNext)

/-- The offset from the table's end, in `rax`, of round `r`'s row. -/
def rcOff (r : Nat) : BitVec 64 := BitVec.ofInt 64 ((64 * r : Nat) - 1536 : Int)

/-- `rcAt r` is the round constant `rc r` for each `r < N`. -/
structure Rcs (N : Nat) (rc : Nat → BitVec 64) (s : State) : Prop where
  rdx : s.gpr .rdx = s.syms rcName
  row : ∀ r < N, ∃ k < 24, (s.gpr .rax + BitVec.ofInt 64 ((1536 + 64 * r : Nat) : Int)).toNat = 8 * (8 * k) ∧ rc r = RC k

theorem Rcs.congr {N : Nat} {rc : Nat → BitVec 64} {s s' : State} (h : Rcs N rc s) (hg : s'.gpr = s.gpr)
    (hy : s'.syms = s.syms) : Rcs N rc s' :=
  ⟨by rw [hg, hy, h.rdx], by rw [hg]; exact h.row⟩

theorem rcOff_row : ∀ r < 25, ∀ i < 2, r + i < 24 →
    (rcOff r + BitVec.ofInt 64 ((1536 + 64 * i : Nat) : Int)).toNat = 8 * (8 * (r + i)) := by decide +kernel

theorem Rcs.of_off {N r : Nat} {s : State} (hdx : s.gpr .rdx = s.syms rcName) (hax : s.gpr .rax = rcOff r) (hN : N ≤ 2)
    (hr : r + N ≤ 24) : Rcs N (fun i => RC (r + i)) s :=
  ⟨hdx, fun i hi => ⟨r + i, by omega_using [hr, hi], by
    rw [hax]; exact rcOff_row r (by omega_using [hr]) i (by omega_using [hi, hN]) (by omega_using [hr, hi]), rfl⟩⟩

theorem rcTab_length : rcTab.length = 192 := by decide +kernel

/-- An entry of a table made of `m` copies of each `f k`. -/
theorem getD_copies (f : Nat → BitVec 64) (m : Nat) (l : List (BitVec 64)) :
    ∀ n k i, k < n → i < m → ((List.range n).flatMap (fun r => List.replicate m (f r)) ++ l).getD (m * k + i) 0 = f k := by
  have hl n : ((List.range n).flatMap fun r => List.replicate m (f r)).length = n * m := by
    rw [List.length_flatMap]; simp only [List.length_replicate, List.map_const', List.sum_replicate_nat, List.length_range]
  intro n
  induction n generalizing l with
  | zero => intro k i h; omega
  | succ n ih =>
    intro k i h hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    by_cases hk : k < n
    · exact ih _ k i hk hi
    · obtain rfl : k = n := by omega_using [h, hk]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl, Nat.mul_comm]; exact Nat.le_add_right _ _), hl,
        Nat.mul_comm, Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [List.length_replicate]; exact hi),
        List.getElem?_replicate, ite_eq_left hi, Option.getD_some]

theorem rcTab_get : ∀ k < 24, ∀ i < 8, rcTab.getD (8 * k + i) 0 = RC k := fun k hk i hi => by
  have h := getD_copies RC 8 [] 24 k i hk hi
  rwa [List.append_nil] at h

theorem Rcs.ea {N : Nat} {rc : Nat → BitVec 64} {s : State} (h : Rcs N rc s) (r : Nat) :
    s.ea (rcAt r) - s.syms rcName = s.gpr .rax + BitVec.ofInt 64 ((1536 + 64 * r : Nat) : Int) := by
  rw [← h.rdx]
  simp only [State.ea, rcAt, BitVec.mul_one]
  rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel]

theorem qword_same (x : BitVec 64) (i : Nat) (hi : i < 2) : qword (x ++ x) i = x := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl
  · exact qword_app0 _ _
  · exact qword_app1 _ _

/-- A round constant, in each element of a `ymm` register. -/
theorem exec_rcY {N : Nat} {rc : Nat → BitVec 64} {s : State} (h : Rcs N rc s) {r : Nat} (hr : r < N) (d : XReg) :
    exec (.vmovdquTbl d (rcAt r) rcName rcTab) s = some (s.setV .l256 d (rc r ++ rc r) (rc r ++ rc r)) := by
  obtain ⟨k, hk, e, hc⟩ := h.row r hr
  have g (i : Nat) (hi : i < 8) : rcTab.getD (8 * k + i) 0 = rc r := (rcTab_get k hk i hi).trans hc.symm
  have hl : 8 * k + 4 ≤ rcTab.length := by rw [rcTab_length]; omega_using [hk]
  simp only [exec, show (rcAt r).base = .rdx from rfl, h.ea r, e, h.rdx, show 8 * (8 * k) % 8 = 0 by omega_using [],
    show 8 * (8 * k) / 8 = 8 * k by omega_using [], hl, and_self, ite_true, g 0 (by decide), g 1 (by decide),
    g 2 (by decide), g 3 (by decide)]

/-- A round constant, in each element of a `zmm` register. -/
theorem exec_rcZ {N : Nat} {rc : Nat → BitVec 64} {s : State} (h : Rcs N rc s) {r : Nat} (hr : r < N) (d : XReg) :
    exec (.vmovdqu32Tbl d (rcAt r) rcName rcTab) s =
      some (s.setZ d (rc r ++ rc r) (rc r ++ rc r) (rc r ++ rc r) (rc r ++ rc r)) := by
  obtain ⟨k, hk, e, hc⟩ := h.row r hr
  have g (i : Nat) (hi : i < 8) : rcTab.getD (8 * k + i) 0 = rc r := (rcTab_get k hk i hi).trans hc.symm
  have hl : 8 * k + 8 ≤ rcTab.length := by rw [rcTab_length]; omega_using [hk]
  simp only [exec, show (rcAt r).base = .rdx from rfl, h.ea r, e, h.rdx, show 8 * (8 * k) % 8 = 0 by omega_using [],
    show 8 * (8 * k) / 8 = 8 * k by omega_using [], hl, and_self, ite_true, g 0 (by decide), g 1 (by decide),
    g 2 (by decide), g 3 (by decide), g 4 (by decide), g 5 (by decide), g 6 (by decide), g 7 (by decide)]

/-- `s'` is `s` but for `rax`, `rdx`, the flags and the vector registers, `rax` the offset of round `r`'s row. -/
structure RcSt (s s' : State) (r : Nat) : Prop where
  rdx : s'.gpr .rdx = s'.syms rcName
  rax : s'.gpr .rax = rcOff r
  rest : ∀ g, g ≠ .rax → g ≠ .rdx → s'.gpr g = s.gpr g
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr

theorem rcInit_ok (s : State) : WP isa (.block rcInit) s fun s' =>
    RcSt s s' 0 ∧ (∀ r k, s'.lane r k = s.lane r k) ∧ ∀ r k, s'.vz r k = s.vz r k := by
  refine WP.cons rfl (WP.cons rfl (Sha3.X86_64.wp_nil ⟨⟨?_, ?_, fun g h₁ h₂ => ?_, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩))
  · simp [State.setReg]
  · rfl
  · simp [State.setReg, h₁, h₂]

theorem rcOff_next : ∀ r < 12, rcOff (2 * r) + 128 = rcOff (2 * (r + 1)) ∧
    (rcOff (2 * r) + 128 == 0) = decide (r + 1 = 12) := by decide +kernel

theorem rcNext_ok {s₀ s : State} {r : Nat} (hr : r < 12) (h : RcSt s₀ s (2 * r)) : WP isa (.block rcNext) s fun s' =>
    RcSt s₀ s' (2 * (r + 1)) ∧ s'.mem = s.mem ∧ s'.zf = some (decide (r + 1 = 12)) ∧
      (∀ r k, s'.lane r k = s.lane r k) ∧ ∀ r k, s'.vz r k = s.vz r k := by
  obtain ⟨e₁, e₂⟩ := rcOff_next r hr
  refine WP.cons rfl (Sha3.X86_64.wp_nil ⟨⟨?_, ?_, fun g h₁ h₂ => ?_, h.mem, h.rd, h.wr⟩, rfl, ?_, fun _ _ => rfl, fun _ _ => rfl⟩)
  · exact h.rdx
  · simp [State.setReg, h.rax, ← e₁]
  · simp [State.setReg, h₁, h.rest g h₁ h₂]
  · exact congrArg some (by rw [← e₂, ← h.rax]; rfl)

end VG.Proof.Sha3.X86_64.X4

end

end

/-! ### `Sha3.X86_64.X4R.Round`, which only this module used -/

section

/-! ### `Sha3.X86_64.X4R.Wp`, which only this module used -/

section

/-!
# Keccak-f[1600] four times at once, in registers: one instruction at a time

Weakest-precondition rules for the EVEX-encoded instructions of `permute4R`
(`Impl/Sha3/X86_64/X4Reg.lean`) on the thirty-two `ymm` registers, and for
its copies of a register (`wp_ecopy`: `vmovdqa` between two of
`ymm0`–`ymm15`), in terms of the four 64-bit elements of each (`qy`), one per
state.
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.X4R

open VG VG.X86_64 VG.Impl.Sha3.X86_64.X4R

/-- The number of states: eight with `w`, in the `zmm` registers. -/
def nE (w : Bool) : Nat := bif w then 8 else 4

theorem nE_le (w : Bool) : nE w ≤ 8 := by cases w <;> decide

/-- Element `k` (`k < 8`) of `zmm r`. -/
def qz (s : State) (r : VReg) (k : Nat) : BitVec 64 := qword (s.vz r (k / 2)) (k % 2)

/-! ## Values -/

theorem qword_xor (x y : BitVec 128) (i : Nat) : qword (x ^^^ y) i = qword x i ^^^ qword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [qword, hj]

theorem ternlog96 (a b c : BitVec 128) : ternlog a b c 0x96 = a ^^^ b ^^^ c := by
  simp only [ternlog, List.range, List.range.loop, List.foldl, show (0x96 : BitVec 8).getLsbD 0 = false from rfl, show (0x96 : BitVec 8).getLsbD 1 = true from rfl, show (0x96 : BitVec 8).getLsbD 2 = true from rfl, show (0x96 : BitVec 8).getLsbD 3 = false from rfl, show (0x96 : BitVec 8).getLsbD 4 = true from rfl, show (0x96 : BitVec 8).getLsbD 5 = false from rfl, show (0x96 : BitVec 8).getLsbD 6 = false from rfl, show (0x96 : BitVec 8).getLsbD 7 = true from rfl, Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd, Nat.reduceBNe, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, show (0 : BitVec 128).getLsbD j = false from BitVec.getLsbD_zero, hj,
    decide_true, Bool.true_and]
  generalize a.getLsbD j = x; generalize b.getLsbD j = y; generalize c.getLsbD j = z
  revert x y z; decide

theorem ternlogD2 (a b c : BitVec 128) : ternlog a b c 0xD2 = (~~~b &&& c) ^^^ a := by
  simp only [ternlog, List.range, List.range.loop, List.foldl, show (0xD2 : BitVec 8).getLsbD 0 = false from rfl, show (0xD2 : BitVec 8).getLsbD 1 = true from rfl, show (0xD2 : BitVec 8).getLsbD 2 = false from rfl, show (0xD2 : BitVec 8).getLsbD 3 = false from rfl, show (0xD2 : BitVec 8).getLsbD 4 = true from rfl, show (0xD2 : BitVec 8).getLsbD 5 = false from rfl, show (0xD2 : BitVec 8).getLsbD 6 = true from rfl, show (0xD2 : BitVec 8).getLsbD 7 = true from rfl, Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd, Nat.reduceBNe, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, show (0 : BitVec 128).getLsbD j = false from BitVec.getLsbD_zero, hj,
    decide_true, Bool.true_and]
  generalize a.getLsbD j = x; generalize b.getLsbD j = y; generalize c.getLsbD j = z
  revert x y z; decide

theorem ternlog9C (a b c : BitVec 128) : ternlog a b c 0x9C = (~~~c &&& a) ^^^ b := by
  simp only [ternlog, List.range, List.range.loop, List.foldl, show (0x9C : BitVec 8).getLsbD 0 = false from rfl, show (0x9C : BitVec 8).getLsbD 1 = false from rfl, show (0x9C : BitVec 8).getLsbD 2 = true from rfl, show (0x9C : BitVec 8).getLsbD 3 = true from rfl, show (0x9C : BitVec 8).getLsbD 4 = true from rfl, show (0x9C : BitVec 8).getLsbD 5 = false from rfl, show (0x9C : BitVec 8).getLsbD 6 = false from rfl, show (0x9C : BitVec 8).getLsbD 7 = true from rfl, Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd, Nat.reduceBNe, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, show (0 : BitVec 128).getLsbD j = false from BitVec.getLsbD_zero, hj,
    decide_true, Bool.true_and]
  generalize a.getLsbD j = x; generalize b.getLsbD j = y; generalize c.getLsbD j = z
  revert x y z; decide

theorem ternlogC6 (a b c : BitVec 128) : ternlog a b c 0xC6 = (~~~a &&& c) ^^^ b := by
  simp only [ternlog, List.range, List.range.loop, List.foldl, show (0xC6 : BitVec 8).getLsbD 0 = false from rfl, show (0xC6 : BitVec 8).getLsbD 1 = true from rfl, show (0xC6 : BitVec 8).getLsbD 2 = true from rfl, show (0xC6 : BitVec 8).getLsbD 3 = false from rfl, show (0xC6 : BitVec 8).getLsbD 4 = false from rfl, show (0xC6 : BitVec 8).getLsbD 5 = false from rfl, show (0xC6 : BitVec 8).getLsbD 6 = true from rfl, show (0xC6 : BitVec 8).getLsbD 7 = true from rfl, Nat.testBit, Nat.reduceShiftRight, Nat.reduceAnd, Nat.reduceBNe, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, show (0 : BitVec 128).getLsbD j = false from BitVec.getLsbD_zero, hj,
    decide_true, Bool.true_and]
  generalize a.getLsbD j = x; generalize b.getLsbD j = y; generalize c.getLsbD j = z
  revert x y z; decide

theorem qword_tern96 (a b c : BitVec 128) (i : Nat) :
    qword (ternlog a b c 0x96) i = qword a i ^^^ qword b i ^^^ qword c i := by
  rw [ternlog96, qword_xor, qword_xor]

theorem qword_ternD2 (a b c : BitVec 128) {i : Nat} (hi : i < 2) :
    qword (ternlog a b c 0xD2) i = (qword b i ^^^ 0xffffffffffffffff) &&& qword c i ^^^ qword a i := by
  rw [ternlogD2]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have e : (0xffffffffffffffff : BitVec 64).getLsbD j = true := by
    rw [show (0xffffffffffffffff : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]; simp [hj]
  simp only [qword, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_not, e, show 64 * i + j < 128 by omega_using [hi, hj]]
  cases b.getLsbD (64 * i + j) <;> rfl

theorem qword_ror (x : BitVec 128) (n : BitVec 8) {i : Nat} (hi : i < 2) :
    qword (rorQwords x n) i = (qword x i).rotateRight (n.toNat % 64) := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl <;> simp [rorQwords, VG.Proof.Sha3.X86_64.X4.qword_app0,
    VG.Proof.Sha3.X86_64.X4.qword_app1]

/-! ## The machine -/

/-- `s'` is `s` with the elements of `zmm d` set to `v`. -/
structure YUpd (w : Bool) (s s' : State) (d : VReg) (v : Nat → BitVec 64) : Prop where
  val : ∀ k < nE w, qz s' d k = v k
  other : ∀ r, r ≠ d → ∀ k < nE w, qz s' r k = qz s r k
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  zf : s'.zf = s.zf
  syms : s'.syms = s.syms

/-- A write of the lanes `L` (those of the low half without `w`). -/
theorem YUpd.setVz (s : State) (d : VReg) (L : Nat → BitVec 128) {v : Nat → BitVec 64}
    (hv : ∀ k < 8, qword (L (k / 2)) (k % 2) = v k) : YUpd true s (s.setVz d (L 0) (L 1) (L 2) (L 3)) d v :=
  ⟨fun k hk => by rw [qz, vz_setVz _ _ _ _ (Nat.div_lt_of_lt_mul hk), ite_eq_left rfl]; exact hv k hk,
    fun r hr k hk => by rw [qz, vz_setVz _ _ _ _ (Nat.div_lt_of_lt_mul hk), ite_eq_right hr]; rfl,
    by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl⟩

theorem div2 {k : Nat} (hk : k < 4) : k / 2 < 2 := by omega_using [hk]

theorem YUpd.setVy (s : State) (d : VReg) (x : BitVec 256) {v : Nat → BitVec 64}
    (hv : ∀ k < 4, qword (lane256 x (k / 2)) (k % 2) = v k) : YUpd false s (s.setVy d x) d v :=
  ⟨fun k hk => by
      rw [qz, vz_setVy _ _ _ _ (Nat.lt_trans (div2 hk) (by decide)), ite_eq_left rfl, ite_eq_left (div2 hk)]
      exact hv k hk,
    fun r hr k hk => by rw [qz, vz_setVy _ _ _ _ (Nat.lt_trans (div2 hk) (by decide)), ite_eq_right hr]; rfl,
    by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl⟩

/-- A write of two lanes, one for each `i < 2`. -/
theorem YUpd.setVy2 (s : State) (d : VReg) (L : Nat → BitVec 128) {v : Nat → BitVec 64}
    (hv : ∀ k < 4, qword (L (k / 2)) (k % 2) = v k) : YUpd false s (s.setVy d (L 1 ++ L 0)) d v :=
  YUpd.setVy s d _ fun k hk => by
    rw [← hv k hk, lane256]
    rcases (by omega_using [hk] : k / 2 = 0 ∨ k / 2 = 1) with e | e <;> rw [e]
    · exact congrArg (qword · _) (lane_app0 _ _)
    · exact congrArg (qword · _) (lane_app1 _ _)

/-- A lane of a register's low half. -/
theorem qz_lane (s : State) (r : VReg) {k : Nat} (hk : k < 4) :
    qword (lane256 (s.vy r) (k / 2)) (k % 2) = qz s r k := by rw [qz, vz_lo s r (div2 hk)]

section
variable {w : Bool} {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_exor {d a b : VReg} (k : ∀ s', YUpd w s s' d (fun i => qz s a i ^^^ qz s b i) → WP isa (.block is) s' Q) :
    WP isa (.block (eb w .vpxorq d a b :: is)) s Q := by
  cases w
  · exact WP.cons rfl (k _ (YUpd.setVy2 s d (fun i => lane256 (s.vy a) i ^^^ lane256 (s.vy b) i) fun i hi => by
      rw [qword_xor, qz_lane _ _ hi, qz_lane _ _ hi]))
  · exact WP.cons rfl (k _ (YUpd.setVz s d (fun i => s.vz a i ^^^ s.vz b i) fun i _ => qword_xor _ _ _))

theorem wp_ecopy {d a : VReg} (k : ∀ s', YUpd w s s' d (fun i => qz s a i) → WP isa (.block is) s' Q) :
    WP isa (.block (copy w d a :: is)) s Q := by
  cases w
  · exact WP.cons rfl (k _ (YUpd.setVy s d (s.vy a) fun i hi => qz_lane _ _ hi))
  · exact WP.cons rfl (k _ (YUpd.setVz s d (s.vz a) fun i _ => rfl))

theorem wp_tern96 {d a b : VReg}
    (k : ∀ s', YUpd w s s' d (fun i => qz s d i ^^^ qz s a i ^^^ qz s b i) → WP isa (.block is) s' Q) :
    WP isa (.block (tern w d a b 0x96 :: is)) s Q := by
  cases w
  · exact WP.cons rfl (k _ (YUpd.setVy2 s d
      (fun i => ternlog (lane256 (s.vy d) i) (lane256 (s.vy a) i) (lane256 (s.vy b) i) 0x96) fun i hi => by
        rw [qword_tern96, qz_lane _ _ hi, qz_lane _ _ hi, qz_lane _ _ hi]))
  · exact WP.cons rfl (k _ (YUpd.setVz s d (fun i => ternlog (s.vz d i) (s.vz a i) (s.vz b i) 0x96)
      fun i _ => qword_tern96 _ _ _ _))

theorem mod2 (k : Nat) : k % 2 < 2 := Nat.mod_lt _ (by decide)

theorem wp_ternD2 {d a b : VReg}
    (k : ∀ s', YUpd w s s' d (fun i => (qz s a i ^^^ 0xffffffffffffffff) &&& qz s b i ^^^ qz s d i) →
      WP isa (.block is) s' Q) :
    WP isa (.block (tern w d a b 0xD2 :: is)) s Q := by
  cases w
  · exact WP.cons rfl (k _ (YUpd.setVy2 s d
      (fun i => ternlog (lane256 (s.vy d) i) (lane256 (s.vy a) i) (lane256 (s.vy b) i) 0xD2) fun i hi => by
        rw [qword_ternD2 _ _ _ (mod2 i), qz_lane _ _ hi, qz_lane _ _ hi, qz_lane _ _ hi]))
  · exact WP.cons rfl (k _ (YUpd.setVz s d (fun i => ternlog (s.vz d i) (s.vz a i) (s.vz b i) 0xD2)
      fun i _ => qword_ternD2 _ _ _ (mod2 i)))

theorem wp_eror {d a : VReg} {n : Nat} (hn : n < 64)
    (k : ∀ s', YUpd w s s' d (fun i => (qz s a i).rotateRight n) → WP isa (.block is) s' Q) :
    WP isa (.block (ror w d a n :: is)) s Q := by
  have en : (BitVec.ofNat 8 n).toNat % 64 = n := by rw [BitVec.toNat_ofNat]; omega_using [hn]
  cases w
  · exact WP.cons rfl (k _ (YUpd.setVy2 s d (fun i => rorQwords (lane256 (s.vy a) i) (BitVec.ofNat 8 n)) fun i hi => by
      rw [qword_ror _ _ (mod2 i), en, qz_lane _ _ hi]))
  · exact WP.cons rfl (k _ (YUpd.setVz s d (fun i => rorQwords (s.vz a i) (BitVec.ofNat 8 n)) fun i _ => by
      rw [qword_ror _ _ (mod2 i), en]; rfl))

/-- The quadwords of 32 bytes of memory. -/
theorem qword_readW (m : Mem) (a : Addr) {k : Nat} (hk : k < 4) :
    qword (lane256 (m.readW a 256) (k / 2)) (k % 2) = m.readW (a + BitVec.ofNat 64 (8 * k)) 64 := by
  have e := readW_extract m a (k := 8 * k) (n := 8) (w := 256) (by omega_using [hk])
  rw [← e]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [qword, lane256, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    decide_eq_true (show 64 * (k % 2) + j < 128 by omega_using [hj])]
  congr 1; omega_using []

theorem wp_evld {d : VReg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 32)
    (k : ∀ s', YUpd false s s' d (fun i => s.mem.readW (a + BitVec.ofNat 64 (8 * i)) 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.evLoad d m :: is)) s Q :=
  WP.cons (s' := s.setVy d (s.mem.readW a 256))
    (by simp only [exec, ha, State.load256, hin, ite_true, Option.map_some])
    (k _ (YUpd.setVy _ _ _ fun _ hi => qword_readW _ _ hi))

/-- A round constant, in each element of `T`. -/
theorem wp_rcld {N r : Nat} {rc : Nat → BitVec 64} (h : X4.Rcs N rc s) (hr : r < N)
    (k : ∀ s', YUpd w s s' T (fun _ => rc r) → WP isa (.block is) s' Q) :
    WP isa (.block (rcLoad w r :: is)) s Q := by
  cases w
  · refine WP.cons (X4.exec_rcY h hr _) ?_
    have u := YUpd.setVy2 s T (fun _ => rc r ++ rc r) fun i _ => X4.qword_same (rc r) _ (mod2 i)
    have e : s.setVy T ((rc r ++ rc r) ++ (rc r ++ rc r)) = s.setV .l256 .xmm15 (rc r ++ rc r) (rc r ++ rc r) :=
      congr (congrArg (s.setV .l256 .xmm15) (lane_app0 _ _)) (lane_app1 _ _)
    exact k _ (by rw [← e]; exact u)
  · exact WP.cons (X4.exec_rcZ h hr _) (k _ (YUpd.setVz s T (fun _ => rc r ++ rc r) fun i _ => X4.qword_same _ _ (mod2 i)))

theorem wp_evst {m : MemOp} {r : VReg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 32)
    (k : WP isa (.block is) { s with mem := s.mem.writeW a (s.vy r) } Q) :
    WP isa (.block (.evStore m r :: is)) s Q :=
  WP.cons (by simp [exec, State.store256, ha, hout]) k

/-- The 32 bytes at `a` into the high half of a register. -/
theorem wp_einsld {d : VReg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 32)
    (k : ∀ s', YUpd true s s' d (fun i => if i < 4 then qz s d i else
      s.mem.readW (a + BitVec.ofNat 64 (8 * (i - 4))) 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.e5InsertLoad d d m 1 :: is)) s Q := by
  refine WP.cons (s' := s.setVz d (s.vz d 0) (s.vz d 1) (lane256 (s.mem.readW a 256) 0) (lane256 (s.mem.readW a 256) 1))
    (by simp only [exec, ha, State.load256, hin, ite_true, Option.map_some]; rfl)
    (k _ (YUpd.setVz s d (fun i => if i < 2 then s.vz d i else lane256 (s.mem.readW a 256) (i - 2)) fun i hi => ?_))
  by_cases h : i < 4
  · rw [ite_eq_left (div2 h), ite_eq_left h]; rfl
  · rw [ite_eq_right (show ¬ i / 2 < 2 by omega_using [h]), ite_eq_right h, ← qword_readW _ _ (by omega_using [hi]),
      show i / 2 - 2 = (i - 4) / 2 by omega_using [h], show i % 2 = (i - 4) % 2 by omega_using [h]]

theorem wp_eextst {m : MemOp} {r : VReg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 32)
    (k : WP isa (.block is) { s with mem := s.mem.writeW a (s.vz r 3 ++ s.vz r 2) } Q) :
    WP isa (.block (.e5ExtractStore m r 1 :: is)) s Q :=
  WP.cons (by simp [exec, State.store256, ha, hout]) k

end

/-- Element `k` of a register's stored high half, read back. -/
theorem readW_eextst (m : Mem) (a : Addr) (s : State) (r : VReg) {k : Nat} (hk : k < 4) :
    (m.writeW a (s.vz r 3 ++ s.vz r 2)).readW (a + BitVec.ofNat 64 (8 * k)) 64 = qz s r (k + 4) := by
  rw [← qword_readW _ _ hk, show (m.writeW a (s.vz r 3 ++ s.vz r 2)).readW a 256 = _ from
    Mem.readW_writeW_self m a 32 (s.vz r 3 ++ s.vz r 2) (by decide), qz, lane256,
    show (k + 4) / 2 = k / 2 + 2 by omega_using [], show (k + 4) % 2 = k % 2 by omega_using []]
  rcases (by omega_using [hk] : k / 2 = 0 ∨ k / 2 = 1) with e | e <;> rw [e]
  · exact congrArg (qword · _) (lane_app0 _ _)
  · exact congrArg (qword · _) (lane_app1 _ _)

/-- Element `k` of a stored register, read back. -/
theorem readW_evst (m : Mem) (a : Addr) (s : State) (r : VReg) {k : Nat} (hk : k < 4) :
    (m.writeW a (s.vy r)).readW (a + BitVec.ofNat 64 (8 * k)) 64 = qz s r k := by
  rw [← qz_lane _ _ hk, ← qword_readW _ _ hk]
  exact congrArg (fun x => qword (lane256 x _) _) (Mem.readW_writeW_self m a 32 (s.vy r) (by decide))

end VG.Proof.Sha3.X86_64.X4R

end

end


/-!
# Keccak-f[1600] four times at once, in registers: two rounds

The two rounds of an iteration (`rounds2`) on the states held in the registers
`lreg i` (`Regs4`), by evaluation (`rounds2_ok`).
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.X4R

open VG VG.X86_64 VG.Impl.Sha3.X86_64.X4R
open VG.Proof.Sha3 (outState)
open VG.Proof.Sha3.Compl (msk sA sOut eval_sA eval_sOut)
open VG.Bitslice
open VG.Bitslice.Anf (Poly atom one pxor pand pror seqP seqP_eq eval_pxor eval_pand eval_pror eval_atom eval_one)
open VG.Proof.Sha3.X86_64.X4 (KState Lane la la_eq not_eq_xor)
open VG.Proof.Sha3.X86_64 (wp_nil)
open VG.Impl.Sha3.X86_64 (at_)

variable {w : Bool}

/-- The states are held in the registers: lane `i` of state `k` is element
`k` of `lreg i`. -/
def Regs4 (w : Bool) (s : State) (A : Nat → KState) : Prop := ∀ i < 25, ∀ k < nE w, qz s (lreg i) k = (A k)[i]!

/-! ## Registers -/

theorem vreg_inj : ∀ i < 32, ∀ j < 32, vreg i = vreg j → i = j := by decide +kernel

theorem lnum_lt : ∀ i < 25, lnum i < 32 := by decide
theorem lnum_inj : ∀ i < 25, ∀ j < 25, lnum i = lnum j → i = j := by decide +kernel

theorem lreg_ne {i j : Nat} (hi : i < 25) (hj : j < 25) (h : i ≠ j) : lreg i ≠ lreg j :=
  fun e => h (lnum_inj i hi j hj (vreg_inj _ (lnum_lt i hi) _ (lnum_lt j hj) e))

/-- `s'` agrees with `s` but for the vector registers and the flags. -/
structure Same (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms

theorem Same.refl (s : State) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {s₁ s₂ s₃ : State} (h₁ : Same s₁ s₂) (h₂ : Same s₂ s₃) : Same s₁ s₃ :=
  ⟨h₂.gpr.trans h₁.gpr, h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₂.syms.trans h₁.syms⟩

theorem YUpd.same {s s' : State} {d : VReg} {v : Nat → BitVec 64} (h : YUpd w s s' d v) : Same s s' :=
  ⟨h.gpr, h.mem, h.rd, h.wr, h.syms⟩

/-- Running `f 0, …, f (n - 1)`, one instruction each. -/
theorem wp_range_map {f : Nat → Instr} {N : Nat} (Inv : Nat → State → Prop)
    (hstep : ∀ k s, k < N → Inv k s → WP isa (.block [f k]) s (Inv (k + 1))) (s : State) (hs : Inv 0 s) :
    WP isa (.block ((List.range N).map f)) s (Inv N) := by
  rw [List.map_eq_flatMap]
  exact wp_range_flatMap (M := isa) Inv hstep N (Nat.le_refl _) s hs

/-! ## θ: the columns -/

/-! ## An iteration, by evaluation

`rounds2 w` is evaluated once (`check`) over the ANF domain (`Bitslice.Anf`), a
value being a polynomial in the lanes of the state that one of the two rounds
starts from. The second round's lanes are the first one's outputs: where an
instruction gives lane `j` of those (`cuts`), its value is compared with what
the specification says it is (`Compl.sOut`), and is lane `j` of the second
round's state from then on. At the end the registers `lreg i` hold the lanes of
the second round's output. -/

/-- A value: the round whose state it is a polynomial of (`true` for the second), and the polynomial. -/
abbrev Val := Bool × Poly

/-- Values by number: of the registers, here. -/
abbrev Vals (α : Type) := List (Option α)

abbrev Env := Vals Val

def get {α : Type} (e : Vals α) (i : Nat) : Option α := e.getD i none

/-- `e` with number `d` set to `v`, evaluated. -/
def put {α : Type} : Nat → α → Vals α → Option (Vals α)
  | _, _, [] => none
  | 0, v, _ :: e => some (some v :: e)
  | d + 1, v, x :: e => (put d v e).bind fun e => some (x :: e)

/-- `x ⊕ (¬y ∧ z)`. -/
noncomputable def chiP (x y z : Poly) : Option Poly :=
  (seqP (pxor y one)).bind fun a => (seqP (pand a z)).bind fun b => seqP (pxor b x)

/-- `f` of three values of the same round. -/
def op3 (f : Poly → Poly → Poly → Option Poly) : Option Val → Option Val → Option Val → Option Val
  | some (r, x), some (r₁, y), some (r₂, z) => if r₁ = r ∧ r₂ = r then (f x y z).map (r, ·) else none
  | _, _, _ => none

/-- The number of the register an instruction writes. -/
def dst : Op → Nat
  | .cp d _ | .xor3 d _ _ | .chi0 d _ _ | .ror d _ _ | .xorT d => d
  | .rc _ => 15

/-- What an instruction writes. -/
noncomputable def val (e : Env) : Op → Option Val
  | .cp _ a => get e a
  | .xor3 d a b => op3 (fun x y z => (seqP (pxor x y)).bind fun t => seqP (pxor t z)) (get e d) (get e a) (get e b)
  | .chi0 d a b => op3 chiP (get e d) (get e a) (get e b)
  | .ror _ a n => if n < 64 then (get e a).bind fun v => (seqP (pror n v.2)).map (v.1, ·) else none
  | .rc r => if r < 2 then some (r == 1, atom 25) else none
  | .xorT d => op3 (fun x y _ => seqP (pxor x y)) (get e d) (get e 15) (get e 15)

/-- The instructions of `rounds8` that give a lane of the first round's output, and which. -/
def cuts8 : List (Nat × Nat) :=
  [(52, 1), (67, 2), (68, 3), (69, 4), (71, 0), (74, 8), (75, 9), (76, 5), (77, 6), (85, 10), (87, 11), (88, 12),
    (91, 13), (92, 14), (93, 7), (96, 17), (98, 18), (99, 19), (100, 15), (102, 24), (103, 20), (104, 21),
    (105, 22), (106, 23), (109, 16)]

/-- Those of `rounds4`. -/
def cuts4 : List (Nat × Nat) :=
  [(54, 1), (64, 2), (67, 8), (68, 9), (69, 5), (70, 6), (71, 7), (75, 3), (79, 4), (86, 10), (87, 11), (88, 12),
    (91, 0), (94, 13), (95, 14), (100, 17), (101, 18), (102, 19), (103, 15), (104, 16), (105, 24), (106, 20),
    (107, 21), (109, 22), (112, 23)]

/-- Those of `rounds2 w`. -/
def cuts (w : Bool) : List (Nat × Nat) := bif w then cuts8 else cuts4

/-- The value `v` of instruction `n`, renamed if it is a lane of the first round's output by `cs`. -/
noncomputable def renamed (cs : List (Nat × Nat)) (n : Nat) (v : Val) : Option Val :=
  match cs.lookup n with
  | none => some v
  | some j => if j < 25 ∧ v = (false, sOut (j % 5) (j / 5)) then (seqP (sA j)).map (true, ·) else none

noncomputable def run (cs : List (Nat × Nat)) : List Op → Nat → Env → Option Env
  | [], _, e => some e
  | o :: os, n, e => (val e o).bind fun v => (renamed cs n v).bind fun v => (put (dst o) v e).bind (run cs os (n + 1))

/-- The lanes of the first round's state in their registers. -/
def env₀ : Env := (List.range 32).map fun r => ((List.range 25).find? (lnum · == r)).map fun i => (false, sA i)

noncomputable def check (w : Bool) : Bool :=
  match run (cuts w) (rounds2 w) 0 env₀ with
  | some e => (List.range 25).all fun j => get e (lnum j) == some (true, sOut (j % 5) (j / 5))
  | none => false

kernel_fn check

theorem check_ok : ∀ w, check w = true := by lit_decide

/-! ### What the evaluation says of the machine -/

theorem put_length {α : Type} {d : Nat} {v : α} {e e' : Vals α} (h : put d v e = some e') : e'.length = e.length := by
  induction d generalizing e e' with
  | zero => cases e with
    | nil => cases h
    | cons x e => cases h; rfl
  | succ d ih => cases e with
    | nil => cases h
    | cons x e =>
      obtain ⟨e₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      cases h₂; exact congrArg (· + 1) (ih h₁)

theorem get_put {α : Type} {d : Nat} {v : α} {e e' : Vals α} (h : put d v e = some e') (i : Nat) :
    get e' i = if i = d then some v else get e i := by
  induction d generalizing e e' i with
  | zero => cases e with
    | nil => cases h
    | cons x e => cases h; cases i <;> simp [get]
  | succ d ih => cases e with
    | nil => cases h
    | cons x e =>
      obtain ⟨e₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      cases h₂
      cases i with
      | zero => simp [get]
      | succ i => simpa [get] using ih h₁ i

theorem put_lt {α : Type} {d : Nat} {v : α} {e e' : Vals α} (h : put d v e = some e') : d < e.length := by
  induction d generalizing e e' with
  | zero => cases e with
    | nil => cases h
    | cons x e => exact Nat.succ_pos _
  | succ d ih => cases e with
    | nil => cases h
    | cons x e =>
      obtain ⟨e₁, h₁, _⟩ := Option.bind_eq_some_iff.mp h
      exact Nat.succ_lt_succ (ih h₁)

theorem get_lt {α : Type} {e : Vals α} {i : Nat} {v : α} (h : get e i = some v) : i < e.length := by
  by_contra hn
  rw [get, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn)] at h
  cases h

/-- The atoms of a round from `A` with the round constant `rc`. -/
def atoms (A : KState) (rc : Lane) (i : Nat) : Lane := if h : i < 25 then A[i] ^^^ msk i else rc

theorem atoms_lane (A : KState) (rc : Lane) : ∀ i (hi : i < 25), atoms A rc i = A[i] ^^^ msk i :=
  fun _ hi => dite_eq_left hi

section
variable (A : Nat → KState) (rc : Bool → Lane)

/-- The state that round `r` starts from. -/
def stOf (r : Bool) (k : Nat) : KState := bif r then outState (A k) (rc false) else A k

/-- The value `v` in state `k`. -/
def valOf (v : Val) (k : Nat) : Lane := Anf.eval (atoms (stOf A rc v.1 k) (rc v.1)) v.2

/-- The registers hold the values `e`. -/
def Holds (w : Bool) (e : Env) (s : State) : Prop :=
  e.length = 32 ∧ ∀ i v, get e i = some v → ∀ k < nE w, qz s (vreg i) k = valOf A rc v k

theorem valOf_sA {r : Bool} {j k : Nat} (hj : j < 25) : valOf A rc (r, sA j) k = (stOf A rc r k)[j]! :=
  eval_sA (atoms_lane _ _) hj

theorem valOf_sOut {r : Bool} {j k : Nat} (hj : j < 25) :
    valOf A rc (r, sOut (j % 5) (j / 5)) k = (outState (stOf A rc r k) (rc r))[j]! := by
  refine (eval_sOut (atoms_lane _ _) (rc := rc r) (dite_eq_right (by decide)) (Nat.mod_lt _ (by decide))
    (by omega_using [hj])).trans ?_
  simp [outState, hj]

variable {A rc}

theorem renamed_ok {cs : List (Nat × Nat)} {n : Nat} {v v' : Val} (h : renamed cs n v = some v') (k : Nat) : valOf A rc v' k = valOf A rc v k := by
  unfold renamed at h
  split at h
  · cases h; rfl
  · split at h
    · rename_i j _ hj
      obtain ⟨hj, rfl⟩ := hj
      rw [seqP_eq] at h; cases h
      rw [valOf_sA _ _ hj, valOf_sOut _ _ hj]; rfl
    · cases h

theorem op3_ok {f : Poly → Poly → Poly → Option Poly} {a b c : Option Val} {v : Val} (h : op3 f a b c = some v) :
    ∃ x y z, a = some (v.1, x) ∧ b = some (v.1, y) ∧ c = some (v.1, z) ∧ f x y z = some v.2 := by
  unfold op3 at h
  split at h
  · split at h
    · rename_i r x r₁ y r₂ z hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨x, y, z, rfl, rfl, rfl, hp⟩
    · cases h
  · cases h

theorem chiP_ok {V : Nat → Lane} {x y z p : Poly} (h : chiP x y z = some p) :
    Anf.eval V p = (Anf.eval V y ^^^ 0xffffffffffffffff) &&& Anf.eval V z ^^^ Anf.eval V x := by
  simp only [chiP, seqP_eq, Option.bind_some, Option.some.injEq] at h
  subst h
  rw [eval_pxor, eval_pand, eval_pxor, eval_one]; rfl

theorem YUpd.congr {s s' : State} {d : VReg} {v v' : Nat → BitVec 64} (h : YUpd w s s' d v)
    (e : ∀ k < nE w, v k = v' k) : YUpd w s s' d v' :=
  ⟨fun k hk => (h.val k hk).trans (e k hk), h.other, h.gpr, h.mem, h.rd, h.wr, h.zf, h.syms⟩

theorem op_ok {o : Op} {e : Env} {v : Val} {s : State} (hv : val e o = some v) (hs : Holds A rc w e s)
    (hr : X4.Rcs 2 (fun r => rc (r == 1)) s) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', YUpd w s s' (vreg (dst o)) (valOf A rc v) → WP isa (.block is) s' Q) :
    WP isa (.block (o.instr w :: is)) s Q := by
  have hs := hs.2
  cases o with
  | cp d a => exact wp_ecopy fun s' u => k s' (u.congr fun j hj => hs a v hv j hj)
  | xor3 d a b =>
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := op3_ok hv
    simp only [seqP_eq, Option.bind_some, Option.some.injEq] at h
    refine wp_tern96 fun s' u => k s' (u.congr fun j hj => ?_)
    rw [hs _ _ hx j hj, hs _ _ hy j hj, hs _ _ hz j hj]
    simp only [valOf, ← h, eval_pxor]
  | chi0 d a b =>
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := op3_ok hv
    refine wp_ternD2 fun s' u => k s' (u.congr fun j hj => ?_)
    rw [hs _ _ hx j hj, hs _ _ hy j hj, hs _ _ hz j hj]
    exact (chiP_ok h).symm
  | ror d a n =>
    simp only [val] at hv
    split at hv
    · rename_i hn
      obtain ⟨v₀, h₀, hv⟩ := Option.bind_eq_some_iff.mp hv
      rw [seqP_eq] at hv; cases hv
      refine wp_eror hn fun s' u => k s' (u.congr fun j hj => ?_)
      rw [hs _ _ h₀ j hj]
      exact (eval_pror _ _ _).symm
    · cases hv
  | rc r =>
    simp only [val] at hv
    split at hv
    · rename_i h; cases hv
      exact wp_rcld hr h fun s' u => k s' (u.congr fun j _ => ((eval_atom _ _).trans (dite_eq_right (by decide))).symm)
    · cases hv
  | xorT d =>
    obtain ⟨x, y, z, hx, hy, _, h⟩ := op3_ok hv
    simp only [seqP_eq, Option.some.injEq] at h
    refine wp_exor fun s' u => k s' (u.congr fun j hj => ?_)
    rw [hs _ _ hx j hj, show qz s T j = _ from hs _ _ hy j hj]
    simp only [valOf, ← h, eval_pxor]

theorem run_ok {cs : List (Nat × Nat)} {os : List Op} {n : Nat} {e e' : Env} {s : State} (h : run cs os n e = some e') (hs : Holds A rc w e s)
    (hr : X4.Rcs 2 (fun r => rc (r == 1)) s) :
    WP isa (.block (os.map (Op.instr w))) s fun s' => Same s s' ∧ Holds A rc w e' s' := by
  induction os generalizing n e s with
  | nil => cases h; exact wp_nil ⟨Same.refl _, hs⟩
  | cons o os ih =>
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v', hv', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e₁, he, h⟩ := Option.bind_eq_some_iff.mp h
    refine op_ok hv hs hr fun s₁ u => ?_
    have hd : dst o < 32 := hs.1 ▸ put_lt he
    refine WP.mono (ih h ⟨(put_length he).trans hs.1, fun i x hx k hk => ?_⟩
      (hr.congr u.gpr u.syms)) fun s' ⟨k', h'⟩ => ⟨u.same.trans k', h'⟩
    have hi : i < 32 := by rw [← hs.1, ← put_length he]; exact get_lt hx
    rw [get_put he] at hx
    by_cases ei : i = dst o
    · rw [ite_eq_left ei] at hx
      cases hx
      rw [ei, u.val k hk, renamed_ok hv']
    · rw [ite_eq_right ei] at hx
      rw [u.other _ (fun he => ei (vreg_inj i hi _ hd he)) k hk]
      exact hs.2 i x hx k hk

end

theorem env₀_get : ∀ i < 32, ∀ v, get env₀ i = some v → ∃ j < 25, lnum j = i ∧ v = (false, sA j) := by
  intro i hi v h
  simp only [get, env₀, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some] at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨j, List.mem_range.mp (List.mem_of_find?_eq_some hj), by simpa using List.find?_some hj, rfl⟩

/-- Two rounds. -/
theorem rounds2_ok (s : State) (A : Nat → KState) (rc : Bool → Lane) (hA : Regs4 w s A) (hr : X4.Rcs 2 (fun r => rc (r == 1)) s) :
    WP isa (.block ((rounds2 w).map (Op.instr w))) s fun s' =>
      Same s s' ∧ Regs4 w s' fun k => outState (outState (A k) (rc false)) (rc true) := by
  have hc := check_ok w
  unfold check at hc
  split at hc
  · rename_i e he
    refine WP.mono (run_ok (A := A) he ⟨rfl, fun i v hv k hk => ?_⟩ hr) fun s' ⟨hk, hs⟩ => ⟨hk, fun i hi k hk => ?_⟩
    · obtain ⟨j, hj, rfl, rfl⟩ := env₀_get i (show i < 32 from get_lt hv) v hv
      rw [valOf_sA _ _ hj]; exact hA j hj k hk
    · have := eq_of_beq (List.all_eq_true.mp hc i (List.mem_range.mpr hi))
      refine (hs.2 _ _ this k hk).trans (valOf_sOut _ _ hi)
  · cases hc

end VG.Proof.Sha3.X86_64.X4R

end

end


/-!
# Keccak-f[1600] four times at once, in registers: the permutation

`permute4R` loads the four interleaved states at `rdi` into the registers
(`load_ok`), runs the 24 rounds on them (`round_ok`, one per iteration of
its loop), and stores them back (`store_ok`): Keccak-f[1600] on each of the
four states (`permute4R_ok`), with the interface of `X4.permute4_ok`.
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.X4R

open VG VG.X86_64 VG.Impl.Sha3.X86_64.X4R
open VG.Spec.Sha3 (keccakF rnd RC)
open VG.Proof.Sha3 (outState outState_eq foldl_succ out)
open VG.Proof.Sha3.X86_64.X4 (KState Lane la la_eq Lanes4 Pre4 la_contains Rcs RcSt rcInit_ok rcNext_ok)
open VG.Proof.Sha3.X86_64 (wp_nil ea_at)
open VG.Impl.Sha3.X86_64 (at_)

variable {w : Bool}

/-! ## Loading and storing the states -/

/-- After loading the first `n` lanes. -/
def LdInv (s₀ : State) (A : Nat → KState) (n : Nat) (s : State) : Prop :=
  Same s₀ s ∧ ∀ i < n, ∀ k < 4, qz s (lreg i) k = (A k)[i]!

theorem load_ok (s₀ : State) (src : Addr) (A : Nat → KState) (hdi : s₀.gpr .rdi = src)
    (hin : ∀ i < 25, InRegions s₀.wr (src + BitVec.ofNat 64 (32 * i)) 32) (hA : Lanes4 s₀.mem src A) :
    WP isa (.block load) s₀ fun s => Same s₀ s ∧ Regs4 false s A := by
  refine WP.mono (wp_range_map (LdInv s₀ A) (fun i s hi ⟨hw, hl⟩ => ?_) s₀
    ⟨Same.refl _, fun _ h => absurd h (by omega_using [])⟩) fun s h => h
  refine wp_evld (by rw [ea_at, hw.gpr, hdi]) (by rw [hw.rd, hw.wr]; exact X4.in_append (hin i hi))
    fun s' u => wp_nil ⟨hw.trans u.same, fun j hj k hk => ?_⟩
  by_cases e : j = i
  · subst e; rw [u.val k hk, la_eq, hw.mem, hA j hi k hk]
  · rw [u.other _ (lreg_ne (by omega_using [hi, hj]) hi e) k hk, hl j (by omega_using [hj, e]) k hk]

/-- After storing the first `n` lanes. -/
def StInv (s₀ : State) (src : Addr) (n : Nat) (s : State) : Prop :=
  s.gpr = s₀.gpr ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ (∀ r k, qz s r k = qz s₀ r k) ∧
    Frame [⟨src, 800⟩] s₀.mem s.mem ∧ ∀ i < n, ∀ k < 4, s.mem.readW (la src i k) 64 = qz s₀ (lreg i) k

theorem store_ok (s₀ : State) (src : Addr) (hdi : s₀.gpr .rdi = src)
    (hin : ∀ i < 25, InRegions s₀.wr (src + BitVec.ofNat 64 (32 * i)) 32) :
    WP isa (.block store) s₀ (StInv s₀ src 25) := by
  refine wp_range_map (StInv s₀ src) (fun i s hi ⟨hg, hrd, hwr, hq, hf, hl⟩ => ?_) s₀
    ⟨rfl, rfl, rfl, fun _ _ => rfl, Frame.refl _ _, fun _ h => absurd h (by omega_using [])⟩
  refine wp_evst (by rw [ea_at, hg, hdi]) (by rw [hwr]; exact hin i hi) (wp_nil ⟨hg, hrd, hwr, hq, ?_, ?_⟩)
  · exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base src (by omega_using [hi]) (by omega_using [hi]))
  · intro j hj k hk
    by_cases e : j = i
    · subst e
      show (s.mem.writeW _ _).readW _ 64 = _
      rw [← la_eq, readW_evst _ _ _ _ hk, hq]
    · show (s.mem.writeW _ _).readW _ 64 = _
      have := readW_writeW_off s.mem src (s.vy (lreg i)) (d := 32 * j + 8 * k) (e := 32 * i) (n := 8)
        (by omega_using [hi, hj, hk]) (by omega_using [hi]) (by omega_using [hk, e])
      rw [this]
      exact hl j (by omega_using [hj, e]) k hk

/-- The lanes of the four states at `rsi` into the high halves, after the
first `n`. -/
def LdHInv (s₀ : State) (A : Nat → KState) (n : Nat) (s : State) : Prop :=
  Same s₀ s ∧ ∀ i < 25, ∀ k < 8, k < 4 ∨ i < n → qz s (lreg i) k = (A k)[i]!

theorem loadH_ok (s₀ : State) (oth : Addr) (A : Nat → KState) (hsi : s₀.gpr .rsi = oth)
    (hin : ∀ i < 25, InRegions s₀.wr (oth + BitVec.ofNat 64 (32 * i)) 32) (h₀ : Regs4 false s₀ A)
    (hA : Lanes4 s₀.mem oth fun k => A (k + 4)) :
    WP isa (.block loadH) s₀ fun s => Same s₀ s ∧ Regs4 true s A := by
  refine WP.mono (wp_range_map (LdHInv s₀ A) (fun i s hi ⟨hw, hl⟩ => ?_) s₀
    ⟨Same.refl _, fun i hi k _ h => h₀ i hi k (h.resolve_right (by omega_using []))⟩)
    fun s h => ⟨h.1, fun i hi k hk => h.2 i hi k hk (.inr hi)⟩
  refine wp_einsld (by rw [ea_at, hw.gpr, hsi]) (by rw [hw.rd, hw.wr]; exact X4.in_append (hin i hi))
    fun s' u => wp_nil ⟨hw.trans u.same, fun j hj k hk h => ?_⟩
  by_cases e : j = i
  · subst e
    rw [u.val k hk]
    by_cases h4 : k < 4
    · rw [ite_eq_left h4, hl j hj k hk (.inl h4)]
    · rw [ite_eq_right h4, la_eq, hw.mem, hA j hi _ (by omega_using [hk])]
      exact congrArg (fun x => (A x)[j]!) (show k - 4 + 4 = k by omega_using [h4])
  · rw [u.other _ (lreg_ne hj hi e) k hk, hl j hj k hk (h.imp id fun h => by omega_using [h, e])]

theorem storeH_ok (s₀ : State) (oth : Addr) (hsi : s₀.gpr .rsi = oth)
    (hin : ∀ i < 25, InRegions s₀.wr (oth + BitVec.ofNat 64 (32 * i)) 32) :
    WP isa (.block storeH) s₀ fun s => s.gpr = s₀.gpr ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧
      Frame [⟨oth, 800⟩] s₀.mem s.mem ∧ ∀ i < 25, ∀ k < 4, s.mem.readW (la oth i k) 64 = qz s₀ (lreg i) (k + 4) := by
  refine WP.mono (wp_range_map (fun n s => s.gpr = s₀.gpr ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ (∀ r k, qz s r k = qz s₀ r k) ∧
      Frame [⟨oth, 800⟩] s₀.mem s.mem ∧ ∀ i < n, ∀ k < 4, s.mem.readW (la oth i k) 64 = qz s₀ (lreg i) (k + 4))
    (fun i s hi ⟨hg, hrd, hwr, hq, hf, hl⟩ => ?_) s₀
    ⟨rfl, rfl, rfl, fun _ _ => rfl, Frame.refl _ _, fun _ h => absurd h (by omega_using [])⟩)
    fun s ⟨h1, h2, h3, _, h5, h6⟩ => ⟨h1, h2, h3, h5, h6⟩
  refine wp_eextst (by rw [ea_at, hg, hsi]) (by rw [hwr]; exact hin i hi) (wp_nil ⟨hg, hrd, hwr, hq, ?_, ?_⟩)
  · exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base oth (by omega_using [hi]) (by omega_using [hi]))
  · intro j hj k hk
    by_cases e : j = i
    · subst e
      show (s.mem.writeW _ _).readW _ 64 = _
      rw [← la_eq, readW_eextst _ _ _ _ hk, hq]
    · show (s.mem.writeW _ _).readW _ 64 = _
      have := readW_writeW_off s.mem oth (s.vz (lreg i) 3 ++ s.vz (lreg i) 2) (d := 32 * j + 8 * k) (e := 32 * i) (n := 8)
        (by omega_using [hi, hj, hk]) (by omega_using [hi]) (by omega_using [hk, e])
      rw [this]
      exact hl j (by omega_using [hj, e]) k hk

/-! ## The 24 rounds -/

/-- Before round `r`. -/
structure RInv (w : Bool) (s₀ : State) (A : Nat → KState) (r : Nat) (s : State) : Prop where
  regs : Regs4 w s fun k => (List.range r).foldl rnd (A k)
  st : RcSt s₀ s r

/-- Iteration `r`: rounds `2 r` and `2 r + 1`. -/
theorem body_step {s₀ : State} {A : Nat → KState} {r : Nat} (hr : r < 12) {s : State} (h : RInv w s₀ A (2 * r) s) :
    WP isa (.block (body w)) s fun s' => eval .ne s' = some (!decide (r + 1 = 12)) ∧ RInv w s₀ A (2 * (r + 1)) s' := by
  unfold body
  rw [WP.block_append_iff]
  have hrc : Rcs 2 (fun i => (fun b : Bool => RC (2 * r + b.toNat)) (i == 1)) s := by
    obtain ⟨hd, hw⟩ := Rcs.of_off h.st.rdx h.st.rax (Nat.le_refl 2) (by omega_using [hr])
    exact ⟨hd, fun i hi => by rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl <;> exact hw _ hi⟩
  refine WP.mono (rounds2_ok s _ (fun b => RC (2 * r + b.toNat)) h.regs hrc) fun s₁ ⟨k, r₁⟩ => ?_
  have st₁ : RcSt s₀ s₁ (2 * r) := ⟨by rw [k.gpr, k.syms, h.st.rdx], by rw [k.gpr, h.st.rax],
    fun g h₁ h₂ => by rw [k.gpr, h.st.rest g h₁ h₂], k.mem.trans h.st.mem, k.rd.trans h.st.rd, k.wr.trans h.st.wr⟩
  refine WP.mono (rcNext_ok hr st₁) fun s' ⟨st, _, hz, _, hv⟩ => ⟨?_, ⟨fun i hi j hj => ?_, st⟩⟩
  · simp only [eval, hz, Option.map_some]
  · rw [show qz s' (lreg i) j = qz s₁ (lreg i) j from congrArg (qword · _) (hv _ _), r₁ i hi j hj,
      show 2 * (r + 1) = 2 * r + 1 + 1 from rfl]
    simp only [foldl_succ, ← outState_eq, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]

/-- The loop of `rounds`. -/
theorem loop_ok {s₀ s₁ : State} {A : Nat → KState} (st₁ : RcSt s₀ s₁ 0) (r₁ : Regs4 w s₁ A) :
    WP isa (.loop (.block (body w)) .ne) s₁ (RInv w s₀ A 24) := by
  let Inv : Nat → State → Prop := fun n s => ∃ r, n = 12 - r ∧ r < 12 ∧ RInv w s₀ A (2 * r) s
  refine WP.loop (M := isa) (Q := RInv w s₀ A 24) Inv (fun n s ⟨r, hn, hr, h⟩ => ?_) 12 s₁
    ⟨0, rfl, by omega_using [], ⟨by simpa using r₁, st₁⟩⟩
  refine WP.mono (body_step hr h) fun s' ⟨he, h'⟩ => ?_
  by_cases hlast : r + 1 = 12
  · exact .inl ⟨by show eval .ne s' = _; rw [he, hlast]; rfl, by rw [hlast] at h'; exact h'⟩
  · exact .inr ⟨by show eval .ne s' = _; rw [he]; simp [hlast], 12 - (r + 1), by omega_using [hn, hr], r + 1, rfl, by omega_using [hr, hlast], h'⟩

/-- After loading the states, `rcInit`. -/
theorem init_ok {s₀ s : State} {A : Nat → KState} (k : Same s₀ s) (h : Regs4 w s A) :
    WP isa (.block rcInit) s fun s' => RcSt s₀ s' 0 ∧ Regs4 w s' A :=
  WP.mono (rcInit_ok s) fun s' ⟨st, _, hv⟩ => ⟨⟨st.rdx, st.rax, fun g h₁ h₂ => by rw [st.rest g h₁ h₂, k.gpr],
      st.mem.trans k.mem, st.rd.trans k.rd, st.wr.trans k.wr⟩, fun i hi j hj => by
    rw [show qz s' (lreg i) j = qz s (lreg i) j from congrArg (qword · _) (hv _ _), h i hi j hj]⟩

/-- The 24 rounds, on the states in the registers: Keccak-f[1600] on each. -/
theorem rounds_ok {s₀ s : State} {A : Nat → KState} (k : Same s₀ s) (h : Regs4 w s A) :
    WP isa (rounds w) s (RInv w s₀ A 24) :=
  WP.seq (WP.mono (init_ok k h) fun _ ⟨st, r⟩ => loop_ok st r)

/-- The 24 rounds on each of the four states at `src`: Keccak-f[1600] on each, with every register but `rax` and
`rdx` as it was. -/
theorem permute4R_ok {s₀ : State} {src oth : Addr} (hp : Pre4 s₀ src oth)
    (hdi : s₀.gpr .rdi = src) {A : Nat → KState} (hA : Lanes4 s₀.mem src A) :
    WP isa permute4R s₀ fun s =>
      Lanes4 s.mem src (fun k => keccakF (A k)) ∧ Frame [⟨src, 800⟩, ⟨oth, 800⟩] s₀.mem s.mem ∧
      s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ ∀ g, g ≠ .rax → g ≠ .rdx → s.gpr g = s₀.gpr g := by
  unfold permute4R
  refine WP.seq ?_
  refine WP.mono (load_ok s₀ src A hdi hp.src_in hA) fun s₁ ⟨k₁, r₁⟩ => ?_
  refine WP.seq (WP.mono (rounds_ok k₁ r₁) fun s₂ h₂ => ?_)
  refine WP.mono (store_ok s₂ src (by rw [h₂.st.rest _ (by decide) (by decide), hdi]) (by rw [h₂.st.wr]; exact hp.src_in))
    fun s ⟨hg, hrd, hwr, _, hf, hl⟩ => ⟨fun i hi k hk => by rw [hl i hi k hk, h₂.regs i hi k hk]; rfl,
      ?_, hrd.trans h₂.st.rd, hwr.trans h₂.st.wr, fun g ha hd => by rw [hg, h₂.st.rest g ha hd]⟩
  rw [← h₂.st.mem]
  refine hf.sub fun R hR => ?_
  simp only [List.mem_singleton] at hR; subst hR
  exact ⟨_, by simp, fun _ h => h⟩

/-- The 24 rounds on each of eight states, the first four at `src` and the
others at `oth`. -/
theorem permute8R_ok {s₀ : State} {src oth : Addr} (hp : Pre4 s₀ src oth)
    (hdi : s₀.gpr .rdi = src) (hsi : s₀.gpr .rsi = oth) {A : Nat → KState} (hA : Lanes4 s₀.mem src A)
    (hB : Lanes4 s₀.mem oth fun k => A (k + 4)) :
    WP isa permute8R s₀ fun s =>
      Lanes4 s.mem src (fun k => keccakF (A k)) ∧ Lanes4 s.mem oth (fun k => keccakF (A (k + 4))) ∧
      Frame [⟨src, 800⟩, ⟨oth, 800⟩] s₀.mem s.mem ∧
      s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ ∀ g, g ≠ .rax → g ≠ .rdx → s.gpr g = s₀.gpr g := by
  unfold permute8R
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (load_ok s₀ src A hdi hp.src_in hA) fun s₁ ⟨k₁, r₁⟩ => ?_
  refine WP.mono (loadH_ok s₁ oth A (by rw [k₁.gpr, hsi]) (by rw [k₁.wr]; exact hp.oth_in) r₁ (by rw [k₁.mem]; exact hB))
    fun s₂ ⟨k₂, r₂⟩ => ?_
  refine WP.seq (WP.mono (rounds_ok (k₁.trans k₂) r₂) fun s₃ h₃ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (store_ok s₃ src (by rw [h₃.st.rest _ (by decide) (by decide), hdi]) (by rw [h₃.st.wr]; exact hp.src_in))
    fun s₄ ⟨g₄, d₄, w₄, q₄, f₄, l₄⟩ => ?_
  refine WP.mono (storeH_ok s₄ oth (by rw [g₄, h₃.st.rest _ (by decide) (by decide), hsi]) (by rw [w₄, h₃.st.wr]; exact hp.oth_in))
    fun s ⟨hg, hrd, hwr, hf, hl⟩ => ⟨fun i hi k hk => ?_, fun i hi k hk => ?_, ?_, by rw [hrd, d₄, h₃.st.rd],
      by rw [hwr, w₄, h₃.st.wr], fun g ha hd => by rw [hg, g₄, h₃.st.rest g ha hd]⟩
  · rw [hf.readW (la_contains src hi hk) (by simpa using hp.src_oth) (by decide), l₄ i hi k hk,
      h₃.regs i hi k (Nat.lt_trans hk (by decide))]; rfl
  · rw [hl i hi k hk, q₄, h₃.regs i hi (k + 4) (Nat.add_lt_add_right hk 4)]; rfl
  · rw [← h₃.st.mem]
    refine (f₄.sub fun R hR => ?_).trans (hf.sub fun R hR => ?_) <;>
    · simp only [List.mem_singleton] at hR; subst hR
      exact ⟨_, by simp, fun _ h => h⟩

end VG.Proof.Sha3.X86_64.X4R

namespace VG.Proof.Sha3.X86_64.X4

/-!
# Keccak-f[1600] four times at once with AVX2: the 24 rounds

`permute4M` applies Keccak-f[1600] to each of the four interleaved states at
`rdi`, using the 800 bytes at `rsi` for every other round and for the masks,
and the table at `rdx` (`permute4M_ok`). As for `X4R.rounds2`, its two
rounds are evaluated once (`rounds_check`) over the ANF domain. A value is a
polynomial in the lanes of the state that round `r` starts from, or half of a
rotation (`Val`); besides the registers, the lanes of the two buffers have
values too (`slot`). An instruction that gives lane `j` of a round's output
(`cuts`) is compared with the specification, rotated as that round's are
(`rowRot`), and its value is lane `j` of the next round's state, rotated so,
from then on.
-/

open VG VG.X86_64 VG.Impl.Sha3.X86_64.X4
open VG.Spec.Sha3 (keccakF rnd RC)
open VG.Proof.Sha3 (C outState outState_eq foldl_succ)
open VG.Proof.Sha3.Compl (msk sA sB sC sOut eval_sA eval_sC eval_sOut)
open VG.Bitslice
open VG.Bitslice.Anf (Poly atom one zero pxor pand pror seqP seqP_eq eval_pxor eval_pand eval_pror eval_atom eval_one eval_zero)
open VG.Proof.Sha3.X86_64 (ea_at wp_nil)
open X4R (Vals get put put_length get_put put_lt get_lt atoms atoms_lane)

/-! ## The table -/

/-- The offset from the end of the round constants, in `rax`, of round `r`'s row. -/
def tabOff (r : Nat) : BitVec 64 := BitVec.ofInt 64 ((32 * r : Nat) - 768 : Int)

/-- `rcRow r` is the round constant `rc r`, rotated, for each `r < N`. -/
structure Tab (N : Nat) (rc : Nat → BitVec 64) (s : State) : Prop where
  rdx : s.gpr .rdx = s.syms tabName
  row : ∀ r < N, ∃ k < 24, (s.gpr .rax + BitVec.ofInt 64 ((768 + 32 * r : Nat) : Int)).toNat = 8 * (4 * k) ∧
    (rc r).rotateRight (rowRot r) = (RC k).rotateRight (rowRot k)

theorem Tab.congr {N : Nat} {rc : Nat → BitVec 64} {s s' : State} (h : Tab N rc s) (hg : s'.gpr = s.gpr)
    (hy : s'.syms = s.syms) : Tab N rc s' :=
  ⟨by rw [hg, hy, h.rdx], by rw [hg]; exact h.row⟩

theorem tabOff_row : ∀ r < 25, ∀ i < 2, r + i < 24 →
    (tabOff r + BitVec.ofInt 64 ((768 + 32 * i : Nat) : Int)).toNat = 8 * (4 * (r + i)) := by decide +kernel

theorem Tab.of_off {N r : Nat} {s : State} (hdx : s.gpr .rdx = s.syms tabName) (hax : s.gpr .rax = tabOff (2 * r))
    (hN : N ≤ 2) (hr : 2 * r + N ≤ 24) : Tab N (fun i => RC (2 * r + i)) s :=
  ⟨hdx, fun i hi => ⟨2 * r + i, by omega_using [hr, hi], by
    rw [hax]; exact tabOff_row (2 * r) (by omega_using [hr]) i (by omega_using [hi, hN]) (by omega_using [hr, hi]), by
    rw [rowRot, rowRot, Nat.mul_add_mod]⟩⟩

theorem tab_length : tab.length = 112 := by decide +kernel
theorem tab_rc : ∀ k < 24, ∀ i < 4, tab.getD (4 * k + i) 0 = (RC k).rotateRight (rowRot k) := fun k hk i hi =>
  getD_copies (fun k => (RC k).rotateRight (rowRot k)) 4 _ 24 k i hk hi
theorem tab_msk : ∀ m < 4, ∀ i < 4, tab.getD (96 + 4 * m + i) 0 = mskQ.getD (2 * m + i % 2) 0 := by decide +kernel
theorem msk_off : ∀ m < 4, (BitVec.ofInt 64 ((768 + 32 * m : Nat) : Int)).toNat = 8 * (96 + 4 * m) := by decide +kernel

/-- Four quadwords of the table, from number `k`. -/
theorem exec_tab {s : State} {m : MemOp} {k : Nat} {v : Nat → BitVec 64} (d : XReg) (hb : m.base = .rdx)
    (hdx : s.gpr .rdx = s.syms tabName) (hm : (s.ea m - s.syms tabName).toNat = 8 * k) (hk : k + 4 ≤ 112)
    (hv : ∀ i < 4, tab.getD (k + i) 0 = v i) :
    exec (.vmovdquTbl d m tabName tab) s = some (s.setV .l256 d (v 1 ++ v 0) (v 3 ++ v 2)) := by
  have hl : k + 4 ≤ tab.length := by rw [tab_length]; exact hk
  simp only [exec, hb, hdx, hm, show 8 * k % 8 = 0 by omega_using [], show 8 * k / 8 = k by omega_using [], hl, and_self,
    ite_true, hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)]

/-- `s'` is `s` but for `rax`, `rdx`, the flags and the vector registers, `rax` the offset of round `r`'s row. -/
structure TabSt (s s' : State) (r : Nat) : Prop where
  rdx : s'.gpr .rdx = s'.syms tabName
  rax : s'.gpr .rax = tabOff r
  rest : ∀ g, g ≠ .rax → g ≠ .rdx → s'.gpr g = s.gpr g
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr

theorem tabInit_ok (s : State) : WP isa (.block tabInit) s fun s' => TabSt s s' 0 ∧ ∀ r k, s'.lane r k = s.lane r k := by
  refine WP.cons rfl (WP.cons rfl (Sha3.X86_64.wp_nil ⟨⟨?_, ?_, fun g h₁ h₂ => ?_, rfl, rfl, rfl⟩, fun _ _ => rfl⟩))
  · simp [State.setReg]
  · rfl
  · simp [State.setReg, h₁, h₂]

theorem tabOff_next : ∀ r < 12, tabOff (2 * r) + 64 = tabOff (2 * (r + 1)) ∧
    (tabOff (2 * r) + 64 == 0) = decide (r + 1 = 12) := by decide +kernel

theorem tabNext_ok {s₀ s : State} {r : Nat} (hr : r < 12) (h : TabSt s₀ s (2 * r)) : WP isa (.block tabNext) s fun s' =>
    TabSt s₀ s' (2 * (r + 1)) ∧ s'.mem = s.mem ∧ s'.zf = some (decide (r + 1 = 12)) ∧ ∀ r k, s'.lane r k = s.lane r k := by
  obtain ⟨e₁, e₂⟩ := tabOff_next r hr
  refine WP.cons rfl (Sha3.X86_64.wp_nil ⟨⟨?_, ?_, fun g h₁ h₂ => ?_, h.mem, h.rd, h.wr⟩, rfl, ?_, fun _ _ => rfl⟩)
  · exact h.rdx
  · simp [State.setReg, h.rax, ← e₁]
  · simp [State.setReg, h₁, h.rest g h₁ h₂]
  · exact congrArg some (by rw [← e₂, ← h.rax]; rfl)

/-! ## The evaluation -/

/-- A value, of the state that round `r` starts from. -/
inductive Val
  /-- `x`. -/
  | p (r : Nat) (x : Poly)
  /-- `x << n`. -/
  | l (r : Nat) (x : Poly) (n : Nat)
  /-- `(x >> n) ⊕ y`. -/
  | h (r : Nat) (x : Poly) (n : Nat) (y : Poly)
  /-- Mask `m` of `vpshufb`. -/
  | m (m : Nat)
  deriving DecidableEq

/-- The number of lane `i` of a buffer, after those of the sixteen registers. -/
def slot : Buf → Nat → Nat
  | .fst, i => 16 + i
  | .snd, i => 41 + i

/-- `x ⊕ y`; of the two halves of a rotation, the rotation. -/
noncomputable def xorV : Option Val → Option Val → Option Val
  | some (.p r x), some (.p r' y) => if r' = r then (seqP (pxor x y)).map (.p r) else none
  | some (.h r x n z), some (.p r' y) => if r' = r then (seqP (pxor z y)).map (.h r x n) else none
  | some (.h r x n z), some (.l r' y m) =>
    if r' = r ∧ y = x ∧ n < 64 ∧ m = 64 - n then (seqP (pror n x)).bind fun t => (seqP (pxor t z)).map (.p r) else none
  | _, _ => none

/-- `x ∨ y`, of the two halves of a rotation. -/
noncomputable def orV : Option Val → Option Val → Option Val
  | some (.h r x n z), some (.l r' y m) =>
    if r' = r ∧ y = x ∧ n < 64 ∧ m = 64 - n ∧ z = zero then (seqP (pror n x)).map (.p r) else none
  | _, _ => none

/-- The value of register `i`. -/
def rg (e : Vals Val) (i : Nat) : Option Val := if i < 16 then get e i else none

/-- What an instruction writes, with `N` rows of round constants. -/
noncomputable def val (N : Nat) (e : Vals Val) : Op → Option Val
  | .xor _ a b => xorV (rg e a) (rg e b)
  | .or _ a b => orV (rg e a) (rg e b)
  | .andn _ a b => match rg e a, rg e b with
    | some (.p r x), some (.p r' y) =>
      if r' = r then (seqP (pxor x one)).bind fun t => (seqP (pand t y)).map (.p r) else none
    | _, _ => none
  | .dbl _ a => match rg e a with
    | some (.p r x) => some (.l r x 1)
    | _ => none
  | .shl _ a n => match rg e a with
    | some (.p r x) => if n < 64 then some (.l r x n) else none
    | _ => none
  | .shr _ a n => match rg e a with
    | some (.p r x) => if n < 64 then some (.h r x n zero) else none
    | _ => none
  | .ld _ b i => if i < 25 then get e (slot b i) else none
  | .xorM _ a b i => if i < 25 then xorV (rg e a) (get e (slot b i)) else none
  | .rc _ r => if r < N then some (.p r (pror (rowRot r) (atom 25))) else none
  | .msk _ m => if 0 < N ∧ m < 4 then some (.m m) else none
  | .shuf _ a m => match rg e a, get e (slot .snd (20 + m)) with
    | some (.p r x), some (.m m') => if m' = m ∧ m < 4 then (seqP (pror (mskRot m) x)).map (.p r) else none
    | _, _ => none
  | .st _ i a => if i < 25 then rg e a else none

/-- What an instruction writes to. -/
def dst : Op → Nat
  | .xor d _ _ | .andn d _ _ | .or d _ _ | .dbl d _ | .shl d _ _ | .shr d _ _ | .ld d _ _ | .xorM d _ _ _
  | .rc d _ | .msk d _ | .shuf d _ _ => d
  | .st b i _ => slot b i

/-- `d` is a register, where the instruction writes one. -/
def dstOk : Op → Bool
  | .st .. => true
  | o => dst o < 16

/-- The instructions of `rounds` that give a lane of a round's output, and which. -/
def cuts : List (Nat × Nat) :=
  [(41, 1), (44, 2), (47, 3), (53, 4), (62, 0), (74, 5), (77, 6), (80, 7), (85, 8), (86, 9), (110, 10),
    (113, 11), (116, 12), (121, 13), (122, 14), (142, 17), (146, 18), (148, 15), (152, 16), (156, 19),
    (188, 22), (190, 23), (195, 21), (197, 20), (199, 24), (244, 1), (247, 2), (250, 3), (256, 4), (263, 0),
    (278, 5), (281, 6), (284, 7), (289, 8), (290, 9), (313, 10), (316, 11), (319, 12), (325, 14), (326, 13),
    (346, 18), (350, 17), (351, 16), (353, 15), (355, 19), (393, 23), (395, 21), (396, 22), (399, 24),
    (400, 20)]

/-- Lane `x + 5 y` of a round's output (`sOut`), rotated right by `n`: `pror n (sOut x y)`, but in normal form. -/
noncomputable def outR (n x y : Nat) : Poly :=
  let t := pxor (pand (pxor (pror n (sB ((x + 1) % 5) y)) one) (pror n (sB ((x + 2) % 5) y))) (pror n (sB x y))
  if x = 0 ∧ y = 0 then pxor t (pror n (atom 25)) else t

/-- The value `v` of instruction `n`, renamed if it is a lane of a round's output by `cs`. -/
noncomputable def renamed (cs : List (Nat × Nat)) (n : Nat) (v : Val) : Option Val :=
  match cs.lookup n with
  | none => some v
  | some j => match v with
    | .p r x => if j < 25 ∧ x = outR (rowRot r) (j % 5) (j / 5) then
        (seqP (pror (rowRot r) (sA j))).map (.p (r + 1)) else none
    | _ => none

noncomputable def run (N : Nat) (cs : List (Nat × Nat)) : List Op → Nat → Vals Val → Option (Vals Val)
  | [], _, e => some e
  | o :: os, n, e => if dstOk o then
      (val N e o).bind fun v => (renamed cs n v).bind fun v => (put (dst o) v e).bind (run N cs os (n + 1))
    else none

/-- The 25 lanes of round `r`'s state at `rdi`. -/
noncomputable def memV (r i : Nat) : Option Val := if 16 ≤ i ∧ i < 41 then some (.p r (sA (i - 16))) else none

/-- Round `r`'s state between iterations, and with `b` the masks. -/
noncomputable def invV (b : Bool) (r i : Nat) : Option Val :=
  if i < 5 then some (.p r (sC i)) else if i < 10 then some (.p r (sA (i + 15)))
  else if 16 ≤ i ∧ i < 36 then some (.p r (sA (i - 16)))
  else if b = true ∧ 61 ≤ i ∧ i < 65 then some (.m (i - 61)) else none

noncomputable def ofV (f : Nat → Option Val) : Vals Val := (List.range 66).map f

/-- `e` has every value that `e'` has. -/
def covers : Vals Val → Vals Val → Bool
  | x :: e, y :: e' => (y.isNone || x == y) && covers e e'
  | [], [] => true
  | _, _ => false

/-- The code `os` turns the values `e` into those of `e'`. -/
noncomputable def check (N : Nat) (cs : List (Nat × Nat)) (os : List Op) (e e' : Vals Val) : Bool :=
  match run N cs os 0 e with
  | some e₁ => covers e₁ e'
  | none => false

kernel_fn check

theorem start_check : check 0 [] start (ofV (memV 0)) (ofV (invV false 0)) = true := by lit_decide
theorem masks_check : check 1 [] masks (ofV (invV false 0)) (ofV (invV true 0)) = true := by lit_decide
theorem rounds_check : check 2 cuts rounds (ofV (invV true 0)) (ofV (invV true 2)) = true := by lit_decide
theorem finish_check : check 0 [] finish (ofV (invV false 0)) (ofV (memV 0)) = true := by lit_decide

/-! ## What it says of the machine -/

theorem covers_get {e e' : Vals Val} (h : covers e e' = true) {i : Nat} {v : Val} (hv : get e' i = some v) :
    get e i = some v := by
  induction e' generalizing e i with
  | nil => cases hv
  | cons y e' ih =>
    cases e with
    | nil => cases h
    | cons x e =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      cases i with
      | zero =>
        cases (show y = some v from hv)
        exact eq_of_beq h₁
      | succ i => exact ih h₂ hv

theorem rot_xor (x : Lane) {n : Nat} (hn : n < 64) : x >>> n ^^^ x <<< (64 - n) = x.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [VG.Bitslice.getLsbD_rotateRight_lt _ _ _ hi, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 64 - n
  · rw [Nat.mod_eq_of_lt (by omega_using [h, hn]), Nat.add_comm i n]; simp [h, hi]
  · rw [show (i + n) % 64 = i - (64 - n) by omega_using [h, hi, hn], BitVec.getLsbD_of_ge x (n + i) (by omega_using [h, hn])]
    simp [h, hi]

theorem rot_or (x : Lane) {n : Nat} (hn : n < 64) : x >>> n ||| x <<< (64 - n) = x.rotateRight n := by
  rw [← rot_xor x hn]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 64 - n
  · simp [h]
  · rw [BitVec.getLsbD_of_ge x (n + i) (by omega_using [h, hn])]; simp

section
variable (A : Nat → KState) (rc : Nat → Lane)

/-- The state that round `r` starts from. -/
def stOf (k : Nat) : Nat → KState
  | 0 => A k
  | r + 1 => outState (stOf k r) (rc r)

/-- The value of a polynomial of round `r`, in state `k`. -/
def ev (k r : Nat) (x : Poly) : Lane := Anf.eval (atoms (stOf A rc k r) (rc r)) x

/-- The value `v` in state `k`. -/
def valOf (k : Nat) : Val → Lane
  | .p r x => ev A rc k r x
  | .l r x n => ev A rc k r x <<< n
  | .h r x n y => ev A rc k r x >>> n ^^^ ev A rc k r y
  | .m m => mskQ.getD (2 * m + k % 2) 0

theorem ev_sA {k r j : Nat} (hj : j < 25) : ev A rc k r (sA j) = (stOf A rc k r)[j]! := eval_sA (atoms_lane _ _) hj

theorem eval_outR (V : Nat → Lane) (n x y : Nat) : Anf.eval V (outR n x y) = (Anf.eval V (sOut x y)).rotateRight n := by
  have h1 : (BitVec.allOnes 64).rotateRight n = BitVec.allOnes 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_rotateRight]
    simp only [BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
    split
    · rename_i h; exact decide_eq_true (by omega_using [h])
    · exact decide_eq_true (by omega_using [hi])
  unfold outR sOut
  simp only
  split <;> simp only [eval_pxor, eval_pand, eval_pror, eval_one, eval_atom, Anf.rotateRight_xor, Anf.rotateRight_and, h1]

theorem ev_sOut {k r j : Nat} (hj : j < 25) :
    ev A rc k r (sOut (j % 5) (j / 5)) = (stOf A rc k (r + 1))[j]! := by
  refine (eval_sOut (atoms_lane _ _) (rc := rc r) (dite_eq_right (by decide)) (Nat.mod_lt _ (by decide))
    (by omega_using [hj])).trans ?_
  simp [stOf, outState, hj]

/-- What number `i` holds in state `k`: a register, or a lane of the buffers at `src` and `oth`. -/
def held (src oth : Addr) (s : State) (i k : Nat) : Lane :=
  if i < 16 then q4 s (xreg i) k
  else if i < 41 then s.mem.readW (la src (i - 16) k) 64
  else s.mem.readW (la oth (i - 41) k) 64

/-- The registers and the buffers hold the values `e`. -/
def Holds (src oth : Addr) (e : Vals Val) (s : State) : Prop :=
  e.length = 66 ∧ ∀ i v, get e i = some v → ∀ k < 4, held src oth s i k = valOf A rc k v

end

/-- `s'` is `s` but for the vector registers, the flags and the two buffers. -/
structure Kept (src oth : Addr) (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  mem : Frame [⟨src, 800⟩, ⟨oth, 800⟩] s.mem s'.mem
  syms : s'.syms = s.syms

theorem Kept.refl (src oth : Addr) (s : State) : Kept src oth s s := ⟨rfl, rfl, rfl, Frame.refl _ _, rfl⟩

theorem Kept.trans {src oth : Addr} {s₁ s₂ s₃ : State} (h₁ : Kept src oth s₁ s₂) (h₂ : Kept src oth s₂ s₃) :
    Kept src oth s₁ s₃ :=
  ⟨h₂.gpr.trans h₁.gpr, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₁.mem.trans h₂.mem, h₂.syms.trans h₁.syms⟩

/-- Where the code runs: the buffers, and `N` rows of round constants. -/
structure At (N : Nat) (src oth : Addr) (rc : Nat → Lane) (s : State) : Prop where
  rdi : s.gpr .rdi = src
  rsi : s.gpr .rsi = oth
  src_in : ∀ i < 25, InRegions s.wr (src + BitVec.ofNat 64 (32 * i)) 32
  oth_in : ∀ i < 25, InRegions s.wr (oth + BitVec.ofNat 64 (32 * i)) 32
  disj : Region.Disjoint ⟨src, 800⟩ ⟨oth, 800⟩
  rcs : 0 < N → Tab N rc s

theorem At.kept {N : Nat} {src oth : Addr} {rc : Nat → Lane} {s s' : State} (h : At N src oth rc s)
    (k : Kept src oth s s') : At N src oth rc s' :=
  ⟨by rw [k.gpr, h.rdi], by rw [k.gpr, h.rsi], by rw [k.wr]; exact h.src_in, by rw [k.wr]; exact h.oth_in, h.disj,
    fun hN => (h.rcs hN).congr k.gpr k.syms⟩

/-- The address of a buffer. -/
def bufA (src oth : Addr) : Buf → Addr
  | .fst => src
  | .snd => oth

section
variable {N : Nat} {src oth : Addr} {A : Nat → KState} {rc : Nat → Lane}

theorem At.reg {s : State} (h : At N src oth rc s) (b : Buf) : s.gpr b.reg = bufA src oth b := by
  cases b; exacts [h.rdi, h.rsi]

theorem At.out {s : State} (h : At N src oth rc s) (b : Buf) {i : Nat} (hi : i < 25) :
    InRegions s.wr (bufA src oth b + BitVec.ofNat 64 (32 * i)) 32 := by
  cases b; exacts [h.src_in i hi, h.oth_in i hi]

theorem held_slot (s : State) (b : Buf) {i : Nat} (hi : i < 25) (k : Nat) :
    held src oth s (slot b i) k = s.mem.readW (la (bufA src oth b) i k) 64 := by
  cases b
  · simp only [held, slot, bufA, show ¬ 16 + i < 16 by omega_using [], show 16 + i < 41 by omega_using [hi],
      show 16 + i - 16 = i by omega_using [], ite_true, ite_false]
  · simp only [held, slot, bufA, show ¬ 41 + i < 16 by omega_using [], show ¬ 41 + i < 41 by omega_using [],
      show 41 + i - 41 = i by omega_using [], ite_false]

theorem xreg_inj : ∀ i < 16, ∀ j < 16, xreg i = xreg j → i = j := by decide +kernel

/-- A register written. -/
theorem held_upd {s s' : State} {d : Nat} {v : Nat → Lane} (hd : d < 16) (u : VUpd s s' (xreg d) v) (i : Nat) {k : Nat}
    (hk : k < 4) : held src oth s' i k = if i = d then v k else held src oth s i k := by
  by_cases e : i = d
  · subst e; rw [ite_eq_left rfl, held, ite_eq_left hd, u.val k hk]
  · rw [ite_eq_right e]; unfold held
    by_cases hi : i < 16
    · rw [ite_eq_left hi, ite_eq_left hi, u.other _ (fun h => e (xreg_inj i hi d hd h)) k hk]
    · rw [ite_eq_right hi, ite_eq_right hi, u.mem]

/-- A lane of a buffer written. -/
theorem held_st {s s' : State} {b : Buf} {j : Nat} {r : XReg} (hd : Region.Disjoint ⟨src, 800⟩ ⟨oth, 800⟩) (hj : j < 25)
    (hq : ∀ x k, q4 s' x k = q4 s x k)
    (hm : s'.mem = s.mem.writeW (bufA src oth b + BitVec.ofNat 64 (32 * j)) (s.ymm r)) {i : Nat} (hi : i < 66) {k : Nat}
    (hk : k < 4) : held src oth s' i k = if i = slot b j then q4 s r k else held src oth s i k := by
  by_cases e : i = slot b j
  · subst e
    rw [ite_eq_left rfl, held_slot _ _ hj, hm, ← la_eq, readW_write256 _ _ _ hk, q4_ymm _ _ hk]
  · rw [ite_eq_right e]
    by_cases h16 : i < 16
    · simp only [held, h16, ite_true, hq]
    · have hf : ∀ c, c ≠ b → ∀ i < 25, held src oth s' (slot c i) k = held src oth s (slot c i) k := fun c hc i hi => by
        rw [held_slot _ _ hi, held_slot _ _ hi, hm]
        have f : Frame [⟨bufA src oth b, 800⟩] s.mem (s.mem.writeW (bufA src oth b + BitVec.ofNat 64 (32 * j)) (s.ymm r)) :=
          (Frame.refl _ _).writeW (List.mem_singleton_self _) _
            (Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj]))
        refine f.readW (la_contains _ hi hk) ?_ (by decide)
        cases b <;> cases c
        · exact absurd rfl hc
        · simpa [bufA] using hd.symm
        · simpa [bufA] using hd
        · exact absurd rfl hc
      have hs : ∀ i < 25, i ≠ j → held src oth s' (slot b i) k = held src oth s (slot b i) k := fun i hi hij => by
        rw [held_slot _ _ hi, held_slot _ _ hi, hm]
        exact readW_writeW_off s.mem _ (s.ymm r) (d := 32 * i + 8 * k) (e := 32 * j) (n := 8)
          (by omega_using [hi, hk]) (by omega_using [hj]) (by omega_using [hk, hij])
      by_cases h41 : i < 41
      · obtain ⟨i', rfl⟩ : ∃ i', i = slot .fst i' := ⟨i - 16, by simp only [slot]; omega_using [h16]⟩
        have hi' : i' < 25 := by simp only [slot] at h41; omega_using [h41]
        cases b
        · exact hs i' hi' fun h => e (h ▸ rfl)
        · exact hf .fst (by decide) i' hi'
      · obtain ⟨i', rfl⟩ : ∃ i', i = slot .snd i' := ⟨i - 41, by simp only [slot]; omega_using [h41]⟩
        have hi' : i' < 25 := by simp only [slot] at hi; omega_using [hi]
        cases b
        · exact hf .snd (by decide) i' hi'
        · exact hs i' hi' fun h => e (h ▸ rfl)

theorem VUpd.congr {s s' : State} {d : XReg} {v v' : Nat → BitVec 64} (h : VUpd s s' d v) (e : ∀ k < 4, v k = v' k) :
    VUpd s s' d v' :=
  ⟨fun k hk => (h.val k hk).trans (e k hk), h.other, h.gpr, h.mem, h.rd, h.wr, h.syms⟩

theorem xorV_ok {a b : Option Val} {v : Val} (h : xorV a b = some v) :
    ∃ x y, a = some x ∧ b = some y ∧ ∀ k, valOf A rc k v = valOf A rc k x ^^^ valOf A rc k y := by
  unfold xorV at h
  split at h
  · split at h
    · rename_i e; subst e; simp only [seqP_eq, Option.map_some, Option.some.injEq] at h; subst h
      exact ⟨_, _, rfl, rfl, fun k => eval_pxor _ _ _⟩
    · cases h
  · split at h
    · rename_i e; subst e; simp only [seqP_eq, Option.map_some, Option.some.injEq] at h; subst h
      refine ⟨_, _, rfl, rfl, fun k => ?_⟩
      simp only [valOf, ev, eval_pxor, BitVec.xor_assoc]
    · cases h
  · split at h
    · rename_i e; obtain ⟨rfl, rfl, hn, rfl⟩ := e; simp only [seqP_eq, Option.map_some, Option.bind_some, Option.some.injEq] at h; subst h
      refine ⟨_, _, rfl, rfl, fun k => ?_⟩
      simp only [valOf, ev, eval_pxor, eval_pror]
      rw [← rot_xor _ hn, BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm (_ <<< _)]
    · cases h
  · cases h

theorem orV_ok {a b : Option Val} {v : Val} (h : orV a b = some v) :
    ∃ x y, a = some x ∧ b = some y ∧ ∀ k, valOf A rc k v = valOf A rc k x ||| valOf A rc k y := by
  unfold orV at h
  split at h
  · split at h
    · rename_i e; obtain ⟨rfl, rfl, hn, rfl, rfl⟩ := e; simp only [seqP_eq, Option.map_some, Option.some.injEq] at h; subst h
      refine ⟨_, _, rfl, rfl, fun k => ?_⟩
      simp only [valOf, ev, eval_pror, eval_zero]
      rw [show ∀ z : Lane, z ^^^ 0 = z from fun _ => BitVec.xor_zero]
      exact (rot_or _ hn).symm
    · cases h
  · cases h

theorem wp_vdbl {d a : XReg} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', VUpd s s' d (fun i => q4 s a i <<< 1) → WP isa (.block is) s' Q) :
    WP isa (.block (vb .vpaddq d a a :: is)) s Q :=
  WP.cons rfl (k _ (VUpd.vbin _ _ _ _ _ fun i _ => by
    have e (x : BitVec 64) : x + x = x <<< 1 := by rw [BitVec.shiftLeft_eq_mul_twoPow]; exact (BitVec.mul_two ..).symm
    simp only [reduceVBinOpSse, reduceXBinOpEval]
    rcases (Nat.mod_two_eq_zero_or_one i) with h | h <;> rw [q4, h, ← e] <;> simp only [qword_app0, qword_app1]))

/-- Four quadwords of the table, in a register. -/
theorem wp_tab {d : XReg} {m : MemOp} {n : Nat} {v : Nat → BitVec 64} {is : List Instr} {s : State} {Q : State → Prop}
    (hb : m.base = .rdx) (hdx : s.gpr .rdx = s.syms tabName) (hm : (s.ea m - s.syms tabName).toNat = 8 * n)
    (hn : n + 4 ≤ 112) (hv : ∀ i < 4, tab.getD (n + i) 0 = v i)
    (k : ∀ s', VUpd s s' d v → WP isa (.block is) s' Q) : WP isa (.block (.vmovdquTbl d m tabName tab :: is)) s Q := by
  refine WP.cons (exec_tab d hb hdx hm hn hv) (k _ ⟨fun i hi => ?_, fun r' hr' i _ => ?_, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [q4, State.lane_setV256, ite_true]
    rcases cases4 hi with rfl | rfl | rfl | rfl
    exacts [qword_app0 _ _, qword_app1 _ _, qword_app0 _ _, qword_app1 _ _]
  · simp only [q4, State.lane_setV256, ite_eq_right hr']

/-- A round constant, in each element of a register. -/
theorem wp_rcLd {d : XReg} {r : Nat} {is : List Instr} {s : State} {Q : State → Prop} (h : Tab N rc s) (hr : r < N)
    (k : ∀ s', VUpd s s' d (fun _ => (rc r).rotateRight (rowRot r)) → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdquTbl d (rcRow r) tabName tab :: is)) s Q := by
  obtain ⟨n, hn, e, hc⟩ := h.row r hr
  refine wp_tab (n := 4 * n) rfl h.rdx ?_ (by omega_using [hn]) (fun i hi => (tab_rc n hn i hi).trans hc.symm) k
  rw [← e, ← h.rdx]
  simp only [State.ea, rcRow, BitVec.mul_one]
  rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel]

/-- A mask of `vpshufb`. -/
theorem wp_mskLd {d : XReg} {m : Nat} {is : List Instr} {s : State} {Q : State → Prop} (h : Tab N rc s) (hm : m < 4)
    (k : ∀ s', VUpd s s' d (fun i => mskQ.getD (2 * m + i % 2) 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdquTbl d (mskRow m) tabName tab :: is)) s Q := by
  refine wp_tab (n := 96 + 4 * m) rfl h.rdx ?_ (by omega_using [hm]) (tab_msk m hm) k
  rw [← msk_off m hm, ← h.rdx, mskRow, ea_at, BitVec.add_comm, BitVec.add_sub_cancel]; rfl

theorem rg_ok {e : Vals Val} {s : State} (hs : Holds A rc src oth e s) {i : Nat} {v : Val} (h : rg e i = some v) :
    ∀ k < 4, q4 s (xreg i) k = valOf A rc k v := by
  unfold rg at h
  split at h
  · rename_i hi
    exact fun k hk => (ite_eq_left hi).symm.trans (hs.2 i v h k hk)
  · cases h

/-- One instruction. -/
theorem op_ok {o : Op} {e : Vals Val} {v : Val} {s : State} (hv : val N e o = some v) (hd : dstOk o = true)
    (hs : Holds A rc src oth e s) (ha : At N src oth rc s) {is : List Instr} {Q : State → Prop}
    (K : ∀ s', Kept src oth s s' → (∀ i < 66, ∀ k < 4, held src oth s' i k =
      if i = dst o then valOf A rc k v else held src oth s i k) → WP isa (.block is) s' Q) :
    WP isa (.block (o.instr :: is)) s Q := by
  have fin {d : Nat} {w : Nat → Lane} (hd : d < 16) (hw : ∀ k < 4, w k = valOf A rc k v) (e : dst o = d) (s' : State)
      (u : VUpd s s' (xreg d) w) : WP isa (.block is) s' Q :=
    K s' ⟨u.gpr, u.rd, u.wr, by rw [u.mem]; exact Frame.refl _ _, u.syms⟩ fun i _ k hk => by
      rw [held_upd hd u i hk, e, hw k hk]
  have lane {b : Buf} {i : Nat} (hi : i < 25) {x : Val} (hx : get e (slot b i) = some x) : ∀ k < 4,
      s.mem.readW (bufA src oth b + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * k)) 64 = valOf A rc k x := fun k hk => by
    rw [la_eq, ← held_slot s b hi k]; exact hs.2 _ _ hx k hk
  have ea (b : Buf) (i : Nat) : s.ea (Impl.Sha3.X86_64.at_ b.reg (32 * i)) = bufA src oth b + BitVec.ofNat 64 (32 * i) := by
    rw [ea_at, ha.reg]
  cases o with
  | xor d a b =>
    obtain ⟨x, y, hx, hy, h⟩ := xorV_ok (A := A) (rc := rc) hv
    exact wp_vxor (fin (of_decide_eq_true hd) (fun k hk => by rw [h, rg_ok hs hx k hk, rg_ok hs hy k hk]) rfl)
  | or d a b =>
    obtain ⟨x, y, hx, hy, h⟩ := orV_ok (A := A) (rc := rc) hv
    exact wp_vor (fin (of_decide_eq_true hd) (fun k hk => by rw [h, rg_ok hs hx k hk, rg_ok hs hy k hk]) rfl)
  | andn d a b =>
    simp only [val] at hv
    split at hv
    · rename_i r x r' y hx hy
      split at hv
      · rename_i e; subst e; simp only [seqP_eq, Option.map_some, Option.bind_some, Option.some.injEq] at hv; subst hv
        refine wp_vandn (fin (of_decide_eq_true hd) (fun k hk => ?_) rfl)
        rw [rg_ok hs hx k hk, rg_ok hs hy k hk, not_eq_xor]
        simp only [valOf, ev, eval_pand, eval_pxor, eval_one]; rfl
      · cases hv
    · cases hv
  | dbl d a =>
    simp only [val] at hv
    split at hv
    · rename_i r x hx; cases hv
      exact wp_vdbl (fin (of_decide_eq_true hd) (fun k hk => by rw [rg_ok hs hx k hk]; rfl) rfl)
    · cases hv
  | shl d a n =>
    simp only [val] at hv
    split at hv
    · rename_i r x hx
      split at hv
      · rename_i hn; cases hv
        exact wp_vshl hn (fin (of_decide_eq_true hd) (fun k hk => by rw [rg_ok hs hx k hk]; rfl) rfl)
      · cases hv
    · cases hv
  | shr d a n =>
    simp only [val] at hv
    split at hv
    · rename_i r x hx
      split at hv
      · rename_i hn; cases hv
        exact wp_vshr hn (fin (of_decide_eq_true hd) (fun k hk => by
          rw [rg_ok hs hx k hk]; simp only [valOf, ev, eval_zero]; exact BitVec.xor_zero.symm) rfl)
      · cases hv
    · cases hv
  | ld d b i =>
    simp only [val] at hv
    split at hv
    · rename_i hi
      exact wp_vld (ea b i) (in_append (ha.out b hi)) (fin (of_decide_eq_true hd) (lane hi hv) rfl)
    · cases hv
  | xorM d a b i =>
    simp only [val] at hv
    split at hv
    · rename_i hi
      obtain ⟨x, y, hx, hy, h⟩ := xorV_ok (A := A) (rc := rc) hv
      exact wp_vxorLd (ea b i) (in_append (ha.out b hi)) (fin (of_decide_eq_true hd)
        (fun k hk => by rw [h, rg_ok hs hx k hk, lane hi hy k hk]) rfl)
    · cases hv
  | rc d r =>
    simp only [val] at hv
    split at hv
    · rename_i hr; cases hv
      refine wp_rcLd (ha.rcs (Nat.zero_lt_of_lt hr)) hr (fin (of_decide_eq_true hd) (fun k hk => ?_) rfl)
      simp only [valOf, ev, eval_atom, eval_pror]
      exact congrArg (BitVec.rotateRight · _) (show atoms (stOf A rc k r) (rc r) 25 = rc r from dite_eq_right (by decide)).symm
    · cases hv
  | msk d m =>
    simp only [val] at hv
    split at hv
    · rename_i hm; cases hv
      exact wp_mskLd (ha.rcs hm.1) hm.2 (fin (of_decide_eq_true hd) (fun k hk => rfl) rfl)
    · cases hv
  | shuf d a m =>
    simp only [val] at hv
    split at hv
    · rename_i r x m' hx hy
      split at hv
      · rename_i e; obtain ⟨rfl, hm⟩ := e; simp only [seqP_eq, Option.map_some, Option.some.injEq] at hv; subst hv
        refine wp_vshuf (ea .snd (20 + m')) (in_append (ha.out .snd (by omega_using [hm]))) hm
          (lane (b := .snd) (by omega_using [hm]) hy) (fin (of_decide_eq_true hd) (fun k hk => ?_) rfl)
        rw [rg_ok hs hx k hk]; simp only [valOf, ev, eval_pror]
      · cases hv
    · cases hv
  | st b i a =>
    simp only [val] at hv
    split at hv
    · rename_i hi
      refine wp_vstS (ea b i) (ha.out b hi) fun s' hg hq hm hrd hwr hsy => K s' ⟨hg, hrd, hwr, ?_, hsy⟩ fun j hj k hk => ?_
      · rw [hm]
        refine (Frame.refl _ _).writeW (r := ⟨bufA src oth b, 800⟩) (by cases b <;> simp [bufA]) _
          (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
      · rw [held_st ha.disj hi hq hm hj hk, rg_ok hs hv k hk]; rfl
    · cases hv

theorem renamed_ok {cs : List (Nat × Nat)} {n : Nat} {v v' : Val} (h : renamed cs n v = some v') (k : Nat) :
    valOf A rc k v' = valOf A rc k v := by
  unfold renamed at h
  split at h
  · cases h; rfl
  · split at h
    · split at h
      · rename_i j _ _ r x hj
        obtain ⟨hj, rfl⟩ := hj; simp only [seqP_eq, Option.map_some, Option.some.injEq] at h; subst h
        simp only [valOf, ev, eval_pror, eval_outR]
        exact congrArg (BitVec.rotateRight · _) ((ev_sA A rc hj).trans (ev_sOut A rc hj).symm)
      · cases h
    · cases h

theorem dst_lt {o : Op} {e : Vals Val} {v : Val} (hv : val N e o = some v) (hd : dstOk o = true) : dst o < 66 := by
  cases o with
  | st b i a =>
    simp only [val] at hv
    split at hv
    · rename_i hi; cases b <;> simp only [dst, slot] <;> omega_using [hi]
    · cases hv
  | _ => exact Nat.lt_trans (of_decide_eq_true hd) (by decide)

theorem run_ok {cs : List (Nat × Nat)} {os : List Op} {n : Nat} {e e' : Vals Val} {s : State}
    (h : run N cs os n e = some e') (hs : Holds A rc src oth e s) (ha : At N src oth rc s) :
    WP isa (.block (os.map Op.instr)) s fun s' => Kept src oth s s' ∧ Holds A rc src oth e' s' := by
  induction os generalizing n e s with
  | nil => cases h; exact wp_nil ⟨Kept.refl _ _ _, hs⟩
  | cons o os ih =>
    unfold run at h
    split at h
    · rename_i hd
      obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v', hv', h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e₁, he, h⟩ := Option.bind_eq_some_iff.mp h
      refine op_ok hv hd hs ha fun s₁ k₁ u => ?_
      refine WP.mono (ih h ⟨(put_length he).trans hs.1, fun i x hx k hk => ?_⟩ (ha.kept k₁))
        fun s' ⟨k₂, h'⟩ => ⟨k₁.trans k₂, h'⟩
      have hi : i < 66 := by rw [← hs.1, ← put_length he]; exact get_lt hx
      rw [get_put he] at hx
      rw [u i hi k hk]
      by_cases ei : i = dst o
      · rw [ite_eq_left ei] at hx ⊢
        cases hx; exact (renamed_ok hv' k).symm
      · rw [ite_eq_right ei] at hx ⊢
        exact hs.2 i x hx k hk
    · cases h

theorem check_ok {cs : List (Nat × Nat)} {os : List Op} {e e' : Vals Val} {s : State} (h : check N cs os e e' = true)
    (hl : e'.length = 66) (hs : Holds A rc src oth e s) (ha : At N src oth rc s) :
    WP isa (.block (os.map Op.instr)) s fun s' => Kept src oth s s' ∧ Holds A rc src oth e' s' := by
  unfold check at h
  split at h
  · rename_i e₁ he
    exact WP.mono (run_ok he hs ha) fun s' ⟨k, h'⟩ => ⟨k, hl, fun i v hv => h'.2 i v (covers_get h hv)⟩
  · cases h

/-! ## The states between rounds -/

/-- The states `A`, between iterations: their lanes but the last plane at `src`, and the column parities and the last
plane in registers. -/
structure Between (src : Addr) (A : Nat → KState) (s : State) : Prop where
  cols : ∀ x < 5, ∀ k < 4, q4 s (xreg x) k = C (A k) x
  last : ∀ x < 5, ∀ k < 4, q4 s (xreg (5 + x)) k = (A k)[20 + x]!
  mem : ∀ i < 20, ∀ k < 4, s.mem.readW (la src i k) 64 = (A k)[i]!

theorem get_ofV {f : Nat → Option Val} {i : Nat} : get (ofV f) i = if i < 66 then f i else none := by
  simp only [X4R.get, ofV, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < 66
  · rw [List.getElem?_range h, ite_eq_left h]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt h), ite_eq_right h]; rfl

theorem ofV_length (f : Nat → Option Val) : (ofV f).length = 66 := by simp [ofV]

/-- The masks of `vpshufb`, at `oth`. -/
def Masked (oth : Addr) (s : State) : Prop :=
  ∀ m < 4, ∀ k < 4, s.mem.readW (la oth (20 + m) k) 64 = mskQ.getD (2 * m + k % 2) 0

theorem holds_invV {b : Bool} {s : State} (h : Between src A s) (hm : b = true → Masked oth s) :
    Holds A rc src oth (ofV (invV b 0)) s := by
  refine ⟨ofV_length _, fun i v hv k hk => ?_⟩
  rw [get_ofV, invV] at hv
  split at hv
  · split at hv
    · rename_i hi; cases hv
      exact (ite_eq_left (by omega_using [hi])).trans ((h.cols i hi k hk).trans (eval_sC (atoms_lane _ _) hi).symm)
    · split at hv
      · rename_i h5 hi; cases hv
        obtain ⟨x, rfl⟩ : ∃ x, i = 5 + x := ⟨i - 5, by omega_using [h5]⟩
        rw [show 5 + x + 15 = 20 + x by omega_using []]
        exact (ite_eq_left (by omega_using [hi])).trans ((h.last x (by omega_using [hi]) k hk).trans
          (ev_sA A rc (k := k) (r := 0) (show 20 + x < 25 by omega_using [hi])).symm)
      · split at hv
        · rename_i hi; cases hv
          obtain ⟨x, rfl⟩ : ∃ x, i = slot .fst x := ⟨i - 16, by simp only [slot]; omega_using [hi]⟩
          have hx : x < 20 := by simp only [slot] at hi; omega_using [hi]
          rw [held_slot _ _ (by omega_using [hx]), show slot .fst x - 16 = x by simp only [slot]; omega_using []]
          exact (h.mem x hx k hk).trans (ev_sA A rc (k := k) (r := 0) (show x < 25 by omega_using [hx])).symm
        · split at hv
          · rename_i hi; cases hv
            obtain ⟨m, rfl⟩ : ∃ m, i = slot .snd (20 + m) := ⟨i - 61, by simp only [slot]; omega_using [hi]⟩
            have hx : m < 4 := by simp only [slot] at hi; omega_using [hi]
            rw [held_slot _ _ (by omega_using [hx]), show slot .snd (20 + m) - 61 = m by simp only [slot]; omega_using []]
            exact hm hi.1 m hx k hk
          · cases hv
  · cases hv

theorem masked_of {r : Nat} {s : State} (h : Holds A rc src oth (ofV (invV true r)) s) : Masked oth s := fun m hm k hk => by
  have := h.2 (slot .snd (20 + m)) (.m m) (by
    simp only [slot]
    rw [get_ofV, ite_eq_left (by omega_using [hm]), invV, ite_eq_right (by omega_using []), ite_eq_right (by omega_using []),
      ite_eq_right (by omega_using []), ite_eq_left ⟨rfl, by omega_using [], by omega_using [hm]⟩,
      show 41 + (20 + m) - 61 = m by omega_using []]) k hk
  rwa [held_slot _ _ (by omega_using [hm])] at this

theorem between_of {b : Bool} {r : Nat} {s : State} (h : Holds A rc src oth (ofV (invV b r)) s) :
    Between src (fun k => stOf A rc k r) s := by
  refine ⟨fun x hx k hk => ?_, fun x hx k hk => ?_, fun i hi k hk => ?_⟩
  · have := h.2 x _ (by rw [get_ofV, ite_eq_left (by omega_using [hx]), invV, ite_eq_left hx]) k hk
    exact (ite_eq_left (by omega_using [hx])).symm.trans (this.trans (eval_sC (atoms_lane _ _) hx))
  · have := h.2 (5 + x) (.p r (sA (20 + x))) (by
      rw [get_ofV, ite_eq_left (by omega_using [hx]), invV, ite_eq_right (by omega_using []), ite_eq_left (by omega_using [hx]),
        show 5 + x + 15 = 20 + x by omega_using []]) k hk
    exact (ite_eq_left (by omega_using [hx])).symm.trans (this.trans (ev_sA A rc (by omega_using [hx])))
  · have := h.2 (slot .fst i) (.p r (sA i)) (by
      simp only [slot]
      rw [get_ofV, ite_eq_left (by omega_using [hi]), invV, ite_eq_right (by omega_using []), ite_eq_right (by omega_using []),
        ite_eq_left (by omega_using [hi]), show 16 + i - 16 = i by omega_using []]) k hk
    rw [held_slot _ _ (by omega_using [hi])] at this
    exact this.trans (ev_sA A rc (by omega_using [hi]))

theorem start_ok {s : State} (hA : Lanes4 s.mem src A) (ha : At 0 src oth rc s) :
    WP isa (.block (start.map Op.instr)) s fun s' => Kept src oth s s' ∧ Between src A s' := by
  refine WP.mono (check_ok (A := A) start_check (ofV_length _) ⟨ofV_length _, fun i v hv k hk => ?_⟩ ha)
    fun s' ⟨k, h⟩ => ⟨k, between_of h⟩
  rw [get_ofV, memV] at hv
  split at hv
  · split at hv
    · rename_i hi; cases hv
      obtain ⟨x, rfl⟩ : ∃ x, i = slot .fst x := ⟨i - 16, by simp only [slot]; omega_using [hi]⟩
      have hx : x < 25 := by simp only [slot] at hi; omega_using [hi]
      rw [held_slot _ _ hx, show slot .fst x - 16 = x by simp only [slot]; omega_using []]
      exact (hA x hx k hk).trans (ev_sA A rc (k := k) (r := 0) hx).symm
    · cases hv
  · cases hv

theorem finish_ok {s : State} (hA : Between src A s) (ha : At 0 src oth rc s) :
    WP isa (.block (finish.map Op.instr)) s fun s' => Kept src oth s s' ∧ Lanes4 s'.mem src A := by
  refine WP.mono (check_ok finish_check (ofV_length _) (holds_invV hA fun h => absurd h (by decide)) ha) fun s' ⟨k, h⟩ => ⟨k, fun i hi j hj => ?_⟩
  have := h.2 (slot .fst i) (.p 0 (sA i)) (by
    simp only [slot]
    rw [get_ofV, ite_eq_left (by omega_using [hi]), memV, ite_eq_left (by omega_using [hi]),
      show 16 + i - 16 = i by omega_using []]) j hj
  rw [held_slot _ _ hi] at this
  exact this.trans (ev_sA A rc hi)

theorem masks_ok {s : State} (hA : Between src A s) (ha : At 1 src oth rc s) :
    WP isa (.block (masks.map Op.instr)) s fun s' => Kept src oth s s' ∧ Between src A s' ∧ Masked oth s' :=
  WP.mono (check_ok masks_check (ofV_length _) (holds_invV hA fun h => absurd h (by decide)) ha) fun _ h =>
    ⟨h.1, between_of h.2, masked_of h.2⟩

/-- Two rounds. -/
theorem rounds_ok {s : State} (hA : Between src A s) (hm : Masked oth s) (ha : At 2 src oth rc s) :
    WP isa (.block (rounds.map Op.instr)) s fun s' =>
      Kept src oth s s' ∧ Between src (fun k => stOf A rc k 2) s' ∧ Masked oth s' :=
  WP.mono (check_ok rounds_check (ofV_length _) (holds_invV hA fun _ => hm) ha) fun _ h =>
    ⟨h.1, between_of h.2, masked_of h.2⟩

end

/-! ## The 24 rounds -/

/-- Before round `r`. -/
structure RInv (s₀ : State) (src oth : Addr) (A : Nat → KState) (r : Nat) (s : State) : Prop where
  state : Between src (fun k => (List.range r).foldl rnd (A k)) s
  masks : Masked oth s
  rdx : s.gpr .rdx = s.syms tabName
  rax : s.gpr .rax = tabOff r
  rest : ∀ g, g ≠ .rax → g ≠ .rdx → s.gpr g = s₀.gpr g
  mem : Frame [⟨src, 800⟩, ⟨oth, 800⟩] s₀.mem s.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- Where the code runs, with the next `N` round constants. -/
theorem RInv.at {s₀ s : State} {src oth : Addr} (hp : Pre4 s₀ src oth) (hdi : s₀.gpr .rdi = src)
    (hsi : s₀.gpr .rsi = oth) {A : Nat → KState} {r : Nat} (h : RInv s₀ src oth A (2 * r) s) {N : Nat} (hN : N ≤ 2)
    (hr : 2 * r + N ≤ 24) : At N src oth (fun i => RC (2 * r + i)) s :=
  ⟨by rw [h.rest _ (by decide) (by decide), hdi], by rw [h.rest _ (by decide) (by decide), hsi], by rw [h.wr]; exact hp.src_in,
    by rw [h.wr]; exact hp.oth_in, hp.src_oth, fun _ => Tab.of_off h.rdx h.rax hN hr⟩

theorem Between.same {src : Addr} {A : Nat → KState} {s s' : State} (h : Between src A s) (hl : ∀ r k, s'.lane r k = s.lane r k)
    (hm : s'.mem = s.mem) : Between src A s' := by
  have hq : ∀ r k, q4 s' r k = q4 s r k := fun r k => congrArg (qword · _) (hl _ _)
  exact ⟨fun x hx k hk => by rw [hq, h.cols x hx k hk], fun x hx k hk => by rw [hq, h.last x hx k hk], by rw [hm]; exact h.mem⟩

/-- Iteration `r`: rounds `2 r` and `2 r + 1`. -/
theorem body_step {s₀ : State} {src oth : Addr} {A : Nat → KState} (hp : Pre4 s₀ src oth)
    (hdi : s₀.gpr .rdi = src) (hsi : s₀.gpr .rsi = oth) {r : Nat}
    (hr : r < 12) {s : State} (h : RInv s₀ src oth A (2 * r) s) :
    WP isa (.block body) s fun s' =>
      eval .ne s' = some (!decide (r + 1 = 12)) ∧ RInv s₀ src oth A (2 * (r + 1)) s' := by
  rw [body, WP.block_append_iff]
  refine WP.mono (rounds_ok h.state h.masks (h.at hp hdi hsi (Nat.le_refl 2) (by omega_using [hr])))
    fun s₁ ⟨k, h₁, hm⟩ => ?_
  refine WP.mono (tabNext_ok (s₀ := s₁) hr ⟨by rw [k.gpr, k.syms, h.rdx], by rw [k.gpr, h.rax], fun _ _ _ => rfl, rfl, rfl, rfl⟩)
    fun s' ⟨st, _, hz, hl⟩ => ?_
  have e : (fun k => stOf (fun k => (List.range (2 * r)).foldl rnd (A k)) (fun i => RC (2 * r + i)) k 2) =
      fun k => (List.range (2 * (r + 1))).foldl rnd (A k) := funext fun k => by
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 from rfl, foldl_succ, foldl_succ, ← outState_eq, ← outState_eq]
    simp only [stOf, Nat.add_zero]
  rw [e] at h₁
  refine ⟨?_, h₁.same hl st.mem, fun m => by rw [st.mem]; exact hm m, st.rdx, st.rax, fun g ha hd => by rw [st.rest g ha hd, k.gpr, h.rest g ha hd],
    by rw [st.mem]; exact h.mem.trans k.mem, by rw [st.rd, k.rd, h.rd], by rw [st.wr, k.wr, h.wr]⟩
  simp only [eval, hz, Option.map_some]

/-- The 24 rounds. -/
theorem loop_ok {s₀ s₁ : State}
    {src oth : Addr} {A : Nat → KState} (hp : Pre4 s₀ src oth) (hdi : s₀.gpr .rdi = src)
    (hsi : s₀.gpr .rsi = oth) (h₀ : RInv s₀ src oth A 0 s₁) :
    WP isa (.loop (.block body) .ne) s₁ (RInv s₀ src oth A 24) := by
  let Inv : Nat → State → Prop := fun n s => ∃ r, n = 12 - r ∧ r < 12 ∧ RInv s₀ src oth A (2 * r) s
  refine WP.loop (M := isa) (Q := RInv s₀ src oth A 24) Inv (fun n s ⟨r, hn, hr, h⟩ => ?_) 12 s₁
    ⟨0, rfl, by omega_using [], h₀⟩
  refine WP.mono (body_step hp hdi hsi hr h) fun s' ⟨he, h'⟩ => ?_
  by_cases hlast : r + 1 = 12
  · exact .inl ⟨by show eval .ne s' = _; rw [he, hlast]; rfl, by rw [hlast] at h'; exact h'⟩
  · exact .inr ⟨by show eval .ne s' = _; rw [he]; simp [hlast], 12 - (r + 1), by omega_using [hn, hr], r + 1, rfl,
      by omega_using [hr, hlast], h'⟩

/-- The 24 rounds: Keccak-f[1600] on each of the four states at `src`,
with every register but `rax` and `rdx` as they were. -/
theorem permute4M_ok {s₀ : State} {src oth : Addr} (hp : Pre4 s₀ src oth)
    (hdi : s₀.gpr .rdi = src) (hsi : s₀.gpr .rsi = oth) {A : Nat → KState} (hA : Lanes4 s₀.mem src A) :
    WP isa permute4M s₀ fun s =>
      Lanes4 s.mem src (fun k => keccakF (A k)) ∧ Frame [⟨src, 800⟩, ⟨oth, 800⟩] s₀.mem s.mem ∧
      s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ ∀ g, g ≠ .rax → g ≠ .rdx → s.gpr g = s₀.gpr g := by
  unfold permute4M
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (start_ok (rc := RC) hA ⟨hdi, hsi, hp.src_in, hp.oth_in, hp.src_oth, fun h => absurd h (by decide)⟩)
    fun s₁ ⟨k₁, h₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (tabInit_ok s₁) fun s₂ ⟨st, hl⟩ => ?_
  have hg (g : Reg) (ha : g ≠ .rax) (hd : g ≠ .rdx) : s₂.gpr g = s₀.gpr g := by rw [st.rest g ha hd, k₁.gpr]
  have hwr : s₂.wr = s₀.wr := st.wr.trans k₁.wr
  refine WP.mono (masks_ok (oth := oth) (rc := fun i => RC (2 * 0 + i)) (h₁.same hl st.mem) ⟨(hg _ (by decide) (by decide)).trans hdi,
    (hg _ (by decide) (by decide)).trans hsi, by rw [hwr]; exact hp.src_in, by rw [hwr]; exact hp.oth_in, hp.src_oth,
    fun _ => Tab.of_off st.rdx st.rax (by decide) (by decide)⟩) fun s₃ ⟨k₂, h₂, hm⟩ => WP.seq ?_
  have h₀ : RInv s₀ src oth A 0 s₃ := ⟨h₂, hm, by rw [k₂.gpr, k₂.syms, st.rdx], by rw [k₂.gpr, st.rax],
    fun g ha hd => by rw [k₂.gpr, hg g ha hd], (st.mem ▸ k₁.mem : Frame _ s₀.mem s₂.mem).trans k₂.mem,
    k₂.rd.trans (st.rd.trans k₁.rd), k₂.wr.trans hwr⟩
  refine WP.mono (loop_ok hp hdi hsi h₀) fun s₃ h₃ => ?_
  exact WP.mono (finish_ok h₃.state (h₃.at (r := 12) hp hdi hsi (Nat.zero_le 2) (Nat.le_refl 24)))
    fun s ⟨k, h⟩ => ⟨h, h₃.mem.trans k.mem, k.rd.trans h₃.rd, k.wr.trans h₃.wr,
        fun g ha hg => by rw [k.gpr, h₃.rest g ha hg]⟩

end VG.Proof.Sha3.X86_64.X4

namespace VG.Proof.Sha3.X86_64.X4

open VG VG.X86_64 VG.Impl.Sha3.X86_64.X4
open VG.Spec.Sha3 (keccakF)

/-- `permute4` (`permute4M`, or with `fast` `X4R.permute4R`): Keccak-f[1600]
on each of the four states at `src`, with every register but `rax` and `rdx`
as they were. -/
theorem permute4_ok {s₀ : State} {src oth : Addr} (hp : Pre4 s₀ src oth)
    (hdi : s₀.gpr .rdi = src) (hsi : s₀.gpr .rsi = oth) {A : Nat → KState} (hA : Lanes4 s₀.mem src A)
    (fast : Bool := false) :
    WP isa (permute4 fast) s₀ fun s =>
      Lanes4 s.mem src (fun k => keccakF (A k)) ∧ Frame [⟨src, 800⟩, ⟨oth, 800⟩] s₀.mem s.mem ∧
      s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ ∀ g, g ≠ .rax → g ≠ .rdx → s.gpr g = s₀.gpr g := by
  cases fast
  · exact permute4M_ok hp hdi hsi hA
  · exact X4R.permute4R_ok hp hdi hA

end VG.Proof.Sha3.X86_64.X4

end

end

/-! ### `MlKem.X86_64.S4Absorb`, which this module and modules that import it used -/

section

/-!
# ML-KEM on x86-64: `vg_mlkem_sample_ntt4_avx2`, the round constants and the padded seeds

After the prologue, the four states holding the padded seeds, byte by byte (`absorb_ok`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.S4

variable {w16 : Bool}

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Sample4
open VG.Spec.MlKem
open VG.Proof.Sha3.X86_64.X4 (q4 VUpd la ba Lanes4 wp_vmovq wp_vbcast wp_vst wp_vxor readW_write256 q4_ymm)
open VG.Proof.Sha3.X86_64 (wp_movi64)

/-- `Env` after writes below the saved registers. -/
theorem EnvW.write {σ s s' : State} (he : EnvW w16 σ s) {a n : Nat} (h : a + n ≤ oSave)
    (hf : Frame [⟨at' σ a, n⟩] s.mem s'.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hg : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp], s'.gpr r = s.gpr r) : EnvW w16 σ s' := by
  refine ⟨hrd.trans he.rd, hwr.trans he.wr, by rw [hg .rbx (by simp), he.rbx], by rw [hg .r12 (by simp), he.r12],
    by rw [hg .r13 (by simp), he.r13], by rw [hg .rsp (by simp), he.rsp], by rw [hg .rbp (by simp), he.rbp],
    fun i hi => ?_, ?_⟩
  · rw [hf.readW (Region.contains_self _ _) (by
        simpa using Offset.disjoint (scr σ) (d := oSave + 8 * i) (n := 8) (e := a) (k := n) (by simp only [oSave] at h ⊢; omega_using [h])
          (by simp only [oSave]; omega_using [hi]) (by simp only [oSave] at h; omega_using [h])) (by decide)]
    exact he.saved i hi
  · refine he.frame.trans (hf.sub fun r hr => ?_)
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨scrR σ, by simp, Offset.sub_base _ (by simp only [oSave] at h; omega_using [h])⟩

/-! ## Bytes written -/

/-- A byte of a write at `p + e`. -/
theorem wb_in (m : Mem) (p : Addr) {w : Nat} (v : BitVec w) {e d : Nat} (h₁ : e ≤ d) (h₂ : 8 * (d - e + 1) ≤ w)
    (hw : w < 2 ^ 64) : (m.writeW (p + BitVec.ofNat 64 e) v) (p + BitVec.ofNat 64 d) = v.extractLsb' (8 * (d - e)) 8 := by
  rw [← writeW_byte m _ v h₂ hw, Offset.add_add, Nat.add_sub_cancel' h₁]

/-- A byte outside a write at `p + e`. -/
theorem wb_out (m : Mem) (p : Addr) {w : Nat} (v : BitVec w) {e d : Nat} (h : d < e ∨ e + w / 8 ≤ d)
    (hd : d < 2 ^ 63) (he : e + w / 8 < 2 ^ 63) :
    (m.writeW (p + BitVec.ofNat 64 e) v) (p + BitVec.ofNat 64 d) = m (p + BitVec.ofNat 64 d) := by
  refine writeW_byte_off _ _ _ _ ?_
  rw [Offset.sub_toNat' _ (by bdd_omega) (by bdd_omega)]
  split <;> omega_arith

/-! ## The states, byte by byte -/

/-- The offset of byte `q` of state `k`. -/
abbrev off4 (k q : Nat) : Nat := 32 * (q / 8) + 8 * k + q % 8

/-- The bytes of the states after a write at `p + e`. -/
theorem bytes_write {m : Mem} {p : Addr} {F : Nat → Nat → Byte}
    (h : ∀ k < 4, ∀ q < 200, m (ba p k q) = F k q) {w : Nat} (v : BitVec w) {e : Nat} (hw : w < 2 ^ 64)
    (he : e + w / 8 < 2 ^ 62) {k q : Nat} (hk : k < 4) (hq : q < 200) :
    (m.writeW (p + BitVec.ofNat 64 e) v) (ba p k q) =
      if e ≤ off4 k q ∧ off4 k q < e + w / 8 then v.extractLsb' (8 * (off4 k q - e)) 8 else F k q := by
  split
  · rename_i hc
    simp only [off4] at hc
    exact wb_in m p v hc.1 (by bdd_omega) hw
  · rename_i hc
    simp only [off4] at hc
    rw [ba, wb_out m p v (by bdd_omega) (by bdd_omega) (by bdd_omega)]
    exact h k hk q hq

/-- The four states hold `F`. -/
def SB (σ : State) (m : Mem) (F : Nat → Nat → Byte) : Prop :=
  ∀ k < 4, ∀ q < 200, m (ba (scr σ) k q) = F k q

/-- During the writes to the states, after the round constants (in `m₁`). -/
structure AIW (w16 : Bool) (σ : State) (m₁ : Mem) (s : State) : Prop where
  env : EnvW w16 σ s
  r14 : s.gpr .r14 = 1
  frame : Frame [⟨scr σ, 800⟩] m₁ s.mem

theorem AIW.write {σ : State} {m₁ : Mem} {s s' : State} (h : AIW w16 σ m₁ s) {e n : Nat} (hn : e + n ≤ 800)
    (hm : ∃ v : BitVec (8 * n), s'.mem = s.mem.writeW (at' σ e) v) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hg : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r) : AIW w16 σ m₁ s' := by
  obtain ⟨v, hv⟩ := hm
  have hf : Frame [⟨at' σ e, n⟩] s.mem s'.mem := by
    rw [hv]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
      rw [show 8 * n / 8 = n by bdd_omega]; exact Region.contains_self _ _)
  refine ⟨h.env.write (by simp only [oSave]; omega_using [hn]) hf hrd hwr fun r hr => hg r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide),
    by rw [hg _ (by decide), h.r14], h.frame.trans (hf.sub fun r hr => ?_)⟩
  simp only [List.mem_singleton] at hr; subst hr
  exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ hn⟩

/-! ### Zeroing -/

/-- After zeroing the first `n` lanes of each state. -/
structure ZInvW (w16 : Bool) (σ : State) (m₁ : Mem) (n : Nat) (s : State) : Prop where
  ai : AIW w16 σ m₁ s
  x0 : ∀ k < 4, q4 s .xmm0 k = 0
  bytes : ∀ k < 4, ∀ q < 200, q / 8 < n → s.mem (ba (scr σ) k q) = 0

theorem zero_step {σ : State} (hp : PreW w16 σ) {m₁ : Mem} {i : Nat} (hi : i < 25) {s : State} (h : ZInvW w16 σ m₁ i s) :
    WP isa (.block [Impl.Sha3.X86_64.X4.st .rbx i .xmm0]) s (ZInvW w16 σ m₁ (i + 1)) := by
  refine wp_vst (a := at' σ (32 * i)) (by rw [VG.Proof.Sha3.X86_64.ea_at, h.ai.env.rbx])
    (by rw [h.ai.env.wr]; exact in_scr hp rfl (by bdd_omega)) fun s' g' q' m' r' w' => VG.Proof.Sha3.X86_64.wp_nil ?_
  refine ⟨h.ai.write (e := 32 * i) (n := 32) (by bdd_omega) ⟨_, m'⟩ r' w' fun r _ => by rw [g'],
    fun k hk => by rw [q', h.x0 k hk], fun k hk q hq hn => ?_⟩
  rw [m']
  have hb := bytes_write (m := s.mem) (p := scr σ) (F := fun k q => s.mem (ba (scr σ) k q))
    (fun _ _ _ _ => rfl) (s.ymm .xmm0) (e := 32 * i) (by decide) (by bdd_omega) hk hq
  rw [hb]
  split
  · rename_i hc
    simp only [off4] at hc ⊢
    rw [show 8 * (32 * (q / 8) + 8 * k + q % 8 - 32 * i) = 64 * k + 8 * (q % 8) by bdd_omega, ← extract_extract (s.ymm .xmm0) (64 * k) 64 (8 * (q % 8)) 8 (by bdd_omega),
      q4_ymm _ _ hk, h.x0 k hk]
    apply BitVec.eq_of_getLsbD_eq; intro j _; simp
  · rename_i hc
    simp only [off4] at hc
    exact h.bytes k hk q hq (by bdd_omega)

theorem zero4_eq : zero4 = Impl.Sha3.X86_64.X4.vb .vpxor .xmm0 .xmm0 .xmm0 ::
    (List.range 25).flatMap fun i => [Impl.Sha3.X86_64.X4.st .rbx i .xmm0] := rfl

theorem zero_ok {σ : State} (hp : PreW w16 σ) {m₁ : Mem} {s : State} (h : AIW w16 σ m₁ s) :
    WP isa (.block zero4) s (fun s' => AIW w16 σ m₁ s' ∧ SB σ s'.mem fun _ _ => 0) := by
  rw [zero4_eq]
  refine wp_vxor fun s₁ u₁ => WP.mono (wp_range_flatMap (M := isa) (ZInvW w16 σ m₁) (fun i s hi h => zero_step hp hi h)
    25 (Nat.le_refl _) s₁ ⟨h.write (e := 0) (n := 0) (by bdd_omega) ⟨0, ?_⟩ u₁.rd u₁.wr fun r _ => by rw [u₁.gpr],
      fun k hk => by rw [u₁.val k hk, BitVec.xor_self]; rfl, fun _ _ _ _ h => absurd h (by bdd_omega)⟩)
    fun s' h' => ⟨h'.ai, fun k hk q hq => h'.bytes k hk q hq (by bdd_omega)⟩
  rw [u₁.mem]
  funext x
  simp [Mem.writeW, Mem.write]

/-! ### The seeds -/

/-- Byte `q` of seed `k` (0 past its end). -/
abbrev Bq (σ : State) (k q : Nat) : Byte := (B σ k).getD q 0

/-- The states after the first `K` seeds, and the first `i` lanes of seed `K`. -/
def HF (σ : State) (K i : Nat) (k q : Nat) : Byte :=
  if (k < K ∧ q < 34) ∨ (k = K ∧ q < 8 * i) then Bq σ k q else 0

open VG.Proof.Sha3.X86_64 (wp_movm wp_store wp_movzx8 wp_store8 wp_mov32i wp_nil) in
theorem lane_step {σ : State} (hp : PreW w16 σ) {m₁ : Mem} {K i : Nat} (hK : K < 4) (hi : i < 4) {s : State}
    (h : AIW w16 σ m₁ s ∧ SB σ s.mem (HF σ K i)) :
    WP isa (.block [.mov .rax (.mem (at_ .r12 (34 * K + 8 * i))), .store (at_ .rbx (32 * i + 8 * K)) .rax]) s
      (fun s' => AIW w16 σ m₁ s' ∧ SB σ s'.mem (HF σ K (i + 1))) := by
  obtain ⟨ha, hb⟩ := h
  refine wp_movm (a := sd σ + BitVec.ofNat 64 (34 * K + 8 * i)) (by rw [ea_at, ha.env.r12])
    (in_sd' hp ha.env.rd ha.env.wr (by bdd_omega)) fun s₁ u₁ => wp_store (a := at' σ (32 * i + 8 * K))
      (by rw [ea_at, u₁.other _ (by decide), ha.env.rbx]) (by rw [u₁.wr]; exact in_scr hp ha.env.wr (by bdd_omega))
      fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hm : s₂.mem = s.mem.writeW (at' σ (32 * i + 8 * K)) (s.mem.readW (sd σ + BitVec.ofNat 64 (34 * K + 8 * i)) 64) := by
    rw [m₂, u₁.mem, u₁.gpr]
  refine ⟨ha.write (e := 32 * i + 8 * K) (n := 8) (by bdd_omega) ⟨_, hm⟩ (r₂.trans u₁.rd) (w₂.trans u₁.wr)
    fun r hr => by rw [g₂, u₁.other r hr], fun k hk q hq => ?_⟩
  rw [hm, bytes_write hb _ (by decide) (by bdd_omega) hk hq]
  simp only [off4]
  by_cases hc : 32 * i + 8 * K ≤ 32 * (q / 8) + 8 * k + q % 8 ∧ 32 * (q / 8) + 8 * k + q % 8 < 32 * i + 8 * K + 64 / 8
  · have hk' : k = K := by bdd_omega
    have hq' : q / 8 = i := by bdd_omega
    subst hk'
    rw [ifp hc, HF, ifp (.inr ⟨rfl, by bdd_omega⟩),
      show 8 * (32 * (q / 8) + 8 * k + q % 8 - (32 * i + 8 * k)) = 8 * (q % 8) by bdd_omega,
      byte_readW _ _ (by bdd_omega), Offset.add_add, show 34 * k + 8 * i + q % 8 = 34 * k + q by bdd_omega,
      seed_byte hp ha.env.frame hK (by bdd_omega)]
  · rw [ifn hc, HF, HF]
    by_cases hc' : (k < K ∧ q < 34) ∨ (k = K ∧ q < 8 * i)
    · rw [ifp hc', ifp (by bdd_omega)]
    · rw [ifn hc', ifn (by bdd_omega)]

theorem byte_setWidth (b : Byte) : BitVec.setWidth 8 (BitVec.setWidth 64 b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]

open VG.Proof.Sha3.X86_64 (wp_movm wp_store wp_movzx8 wp_store8 wp_mov32i wp_nil) in
/-- Byte `32 + j` of seed `K`. -/
theorem byte_step {σ : State} (hp : PreW w16 σ) {m₁ : Mem} {K j : Nat} (hK : K < 4) (hj : j < 2) {s : State}
    (h : AIW w16 σ m₁ s ∧ SB σ s.mem fun k q => if (k < K ∧ q < 34) ∨ (k = K ∧ q < 32 + j) then Bq σ k q else 0) :
    WP isa (.block [.movzx8 .rax (at_ .r12 (34 * K + (32 + j))), .store8 (at_ .rbx (128 + 8 * K + j)) .rax]) s
      (fun s' => AIW w16 σ m₁ s' ∧
        SB σ s'.mem fun k q => if (k < K ∧ q < 34) ∨ (k = K ∧ q < 32 + (j + 1)) then Bq σ k q else 0) := by
  obtain ⟨ha, hb⟩ := h
  refine wp_movzx8 (a := sd σ + BitVec.ofNat 64 (34 * K + (32 + j))) (by rw [ea_at, ha.env.r12])
    (in_sd' hp ha.env.rd ha.env.wr (by bdd_omega)) fun s₁ u₁ => wp_store8 (a := at' σ (128 + 8 * K + j))
      (by rw [ea_at, u₁.other _ (by decide), ha.env.rbx]) (by rw [u₁.wr]; exact in_scr hp ha.env.wr (by bdd_omega))
      fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hm : s₂.mem = s.mem.writeW (at' σ (128 + 8 * K + j)) (s.mem (sd σ + BitVec.ofNat 64 (34 * K + (32 + j)))) := by
    rw [m₂, u₁.mem, u₁.gpr, byte_setWidth]
  refine ⟨ha.write (e := 128 + 8 * K + j) (n := 1) (by bdd_omega) ⟨_, hm⟩ (r₂.trans u₁.rd) (w₂.trans u₁.wr)
    fun r hr => by rw [g₂, u₁.other r hr], fun k hk q hq => ?_⟩
  rw [hm, bytes_write hb _ (by decide) (by bdd_omega) hk hq]
  simp only [off4]
  by_cases hc : 128 + 8 * K + j ≤ 32 * (q / 8) + 8 * k + q % 8 ∧ 32 * (q / 8) + 8 * k + q % 8 < 128 + 8 * K + j + 8 / 8
  · have hk' : k = K := by bdd_omega
    have hq' : q = 32 + j := by bdd_omega
    subst hk' hq'
    rw [ifp hc, ifp (.inr ⟨rfl, by bdd_omega⟩), show 8 * (32 * ((32 + j) / 8) + 8 * k + (32 + j) % 8 -
      (128 + 8 * k + j)) = 0 by bdd_omega, Proof.Sha3.extractLsb'_byte, seed_byte hp ha.env.frame hK (by bdd_omega)]
  · rw [ifn hc]
    by_cases hc' : (k < K ∧ q < 34) ∨ (k = K ∧ q < 32 + j)
    · rw [ifp hc', ifp (by bdd_omega)]
    · rw [ifn hc', ifn (by bdd_omega)]

theorem seedLanes_eq (K : Nat) : seedLanes K = (List.range 4).flatMap (fun i =>
    [.mov .rax (.mem (at_ .r12 (34 * K + 8 * i))), .store (at_ .rbx (32 * i + 8 * K)) .rax]) ++
    (([.movzx8 .rax (at_ .r12 (34 * K + (32 + 0))), .store8 (at_ .rbx (128 + 8 * K + 0)) .rax] : List Instr) ++
      ([.movzx8 .rax (at_ .r12 (34 * K + (32 + 1))), .store8 (at_ .rbx (128 + 8 * K + 1)) .rax] : List Instr)) := by
  simp only [seedLanes, Nat.add_zero]; rfl

/-- The states after the first `K` seeds. -/
def GF (σ : State) (K : Nat) (k q : Nat) : Byte := if k < K ∧ q < 34 then Bq σ k q else 0

theorem seed_step {σ : State} (hp : PreW w16 σ) {m₁ : Mem} {K : Nat} (hK : K < 4) {s : State}
    (h : AIW w16 σ m₁ s ∧ SB σ s.mem (GF σ K)) :
    WP isa (.block (seedLanes K)) s (fun s' => AIW w16 σ m₁ s' ∧ SB σ s'.mem (GF σ (K + 1))) := by
  rw [seedLanes_eq, WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun i s => AIW w16 σ m₁ s ∧ SB σ s.mem (HF σ K i))
    (fun i s hi h => lane_step hp hK hi h) 4 (Nat.le_refl _) s ⟨h.1, fun k hk q hq => ?_⟩) fun s₁ h₁ => ?_
  · rw [h.2 k hk q hq, GF, HF]
    by_cases hc : k < K ∧ q < 34
    · rw [ifp hc, ifp (.inl hc)]
    · rw [ifn hc, ifn (by bdd_omega)]
  rw [WP.block_append_iff]
  refine WP.mono (byte_step hp (j := 0) hK (by decide) ⟨h₁.1, fun k hk q hq => ?_⟩) fun s₂ h₂ =>
    WP.mono (byte_step hp (j := 1) hK (by decide) h₂) fun s₃ ⟨h₃, b₃⟩ => ⟨h₃, fun k hk q hq => ?_⟩
  · rw [h₁.2 k hk q hq, HF]
  · rw [b₃ k hk q hq, GF]
    dsimp only
    by_cases hc : (k < K ∧ q < 34) ∨ (k = K ∧ q < 32 + (1 + 1))
    · rw [ifp hc]
      by_cases hc' : k < K + 1 ∧ q < 34
      · rw [ifp hc']
      · rw [ifn hc']; omega
    · rw [ifn hc]
      by_cases hc' : k < K + 1 ∧ q < 34
      · omega
      · rw [ifn hc']

/-! ### The padding -/

open VG.Proof.Sha3.X86_64 (wp_store8 wp_mov32i wp_nil) in
/-- The byte `c` (in `rax`) to byte `q₀` of state `K`. -/
theorem cbyte_step {σ : State} (hp : PreW w16 σ) {m₁ : Mem} {F : Nat → Nat → Byte} {K q₀ : Nat} (hK : K < 4)
    (hq₀ : q₀ < 200) {c : Byte} {s : State} (hax : s.gpr .rax = c.setWidth 64) (h : AIW w16 σ m₁ s ∧ SB σ s.mem F) :
    WP isa (.block [.store8 (at_ .rbx (32 * (q₀ / 8) + 8 * K + q₀ % 8)) .rax]) s
      (fun s' => AIW w16 σ m₁ s' ∧ s'.gpr .rax = s.gpr .rax ∧
        SB σ s'.mem fun k q => if k = K ∧ q = q₀ then c else F k q) := by
  obtain ⟨ha, hb⟩ := h
  refine wp_store8 (a := at' σ (32 * (q₀ / 8) + 8 * K + q₀ % 8)) (by rw [ea_at, ha.env.rbx])
    (by exact in_scr hp ha.env.wr (by bdd_omega)) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hm : s₂.mem = s.mem.writeW (at' σ (32 * (q₀ / 8) + 8 * K + q₀ % 8)) c := by
    rw [m₂, hax, byte_setWidth]
  refine ⟨ha.write (n := 1) (by bdd_omega) ⟨_, hm⟩ r₂ w₂ fun r _ => by rw [g₂], by rw [g₂], fun k hk q hq => ?_⟩
  rw [hm, bytes_write hb _ (by decide) (by bdd_omega) hk hq]
  simp only [off4]
  by_cases hc : 32 * (q₀ / 8) + 8 * K + q₀ % 8 ≤ 32 * (q / 8) + 8 * k + q % 8 ∧
      32 * (q / 8) + 8 * k + q % 8 < 32 * (q₀ / 8) + 8 * K + q₀ % 8 + 8 / 8
  · have e : k = K ∧ q = q₀ := by bdd_omega
    rw [ifp hc, ifp e, show 8 * (32 * (q / 8) + 8 * k + q % 8 - (32 * (q₀ / 8) + 8 * K + q₀ % 8)) = 0 by bdd_omega,
      Proof.Sha3.extractLsb'_byte]
  · rw [ifn hc, ifn (by bdd_omega)]

/-- The four states hold their padded seeds. -/
def PF (σ : State) (k q : Nat) : Byte :=
  if q < 34 then Bq σ k q else if q = 34 then 0x1f else if q = 167 then 0x80 else 0

/-- The byte `c` to byte `q₀` of each state. -/
theorem cbytes_ok {σ : State} (hp : PreW w16 σ) {m₁ : Mem} {F : Nat → Nat → Byte} {q₀ : Nat} (hq₀ : q₀ < 200)
    {c : Byte} {s : State} (hax : s.gpr .rax = c.setWidth 64) (h : AIW w16 σ m₁ s ∧ SB σ s.mem F) :
    WP isa (.block ((List.range 4).flatMap fun k => [.store8 (at_ .rbx (32 * (q₀ / 8) + 8 * k + q₀ % 8)) .rax])) s
      (fun s' => AIW w16 σ m₁ s' ∧ SB σ s'.mem fun k q => if q = q₀ then c else F k q) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun K s' => AIW w16 σ m₁ s' ∧ s'.gpr .rax = c.setWidth 64 ∧
      SB σ s'.mem fun k q => if k < K ∧ q = q₀ then c else F k q)
    (fun K s' hK ⟨ha, hx, hb⟩ => WP.mono (cbyte_step hp hK hq₀ hx ⟨ha, hb⟩) fun s'' ⟨ha', hx', hb'⟩ =>
      ⟨ha', hx'.trans hx, fun k hk q hq => ?_⟩) 4 (Nat.le_refl _) s ⟨h.1, hax, fun k hk q hq => ?_⟩)
    fun s' ⟨ha, _, hb⟩ => ⟨ha, fun k hk q hq => ?_⟩
  · rw [hb' k hk q hq]
    dsimp only
    by_cases e : k = K ∧ q = q₀
    · rw [ifp e, ifp (by bdd_omega)]
    · rw [ifn e]
      by_cases e' : k < K ∧ q = q₀
      · rw [ifp e', ifp (by bdd_omega)]
      · rw [ifn e', ifn (by bdd_omega)]
  · rw [h.2 k hk q hq]; dsimp only; rw [ifn (by bdd_omega)]
  · rw [hb k hk q hq]
    dsimp only
    by_cases e : q = q₀
    · rw [ifp e, ifp ⟨hk, e⟩]
    · rw [ifn e, ifn (by bdd_omega)]

theorem absorb4_eq : absorb4 = zero4 ++ ((List.range 4).flatMap seedLanes ++
    (([.mov32 .rax (.imm 0x1f)] : List Instr) ++ ((List.range 4).flatMap (fun k =>
      [Instr.store8 (at_ .rbx (32 * (34 / 8) + 8 * k + 34 % 8)) .rax]) ++
    (([.mov32 .rax (.imm 0x80)] : List Instr) ++ (List.range 4).flatMap (fun k =>
      [Instr.store8 (at_ .rbx (32 * (167 / 8) + 8 * k + 167 % 8)) .rax]))))) := by
  simp only [absorb4, List.append_assoc, List.cons_append, List.nil_append]

open VG.Proof.Sha3.X86_64 (wp_mov32i) in
/-- The padded seeds in the four states. -/
theorem absorb_ok {σ : State} (hp : PreW w16 σ) {m₁ : Mem} {s : State} (h : AIW w16 σ m₁ s) :
    WP isa (.block absorb4) s (fun s' => AIW w16 σ m₁ s' ∧ SB σ s'.mem (PF σ)) := by
  rw [absorb4_eq, WP.block_append_iff]
  refine WP.mono (zero_ok hp h) fun s₁ ⟨h₁, z₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun K s => AIW w16 σ m₁ s ∧ SB σ s.mem (GF σ K))
    (fun K s hK h => seed_step hp hK h) 4 (Nat.le_refl _) s₁ ⟨h₁, fun k hk q hq => ?_⟩) fun s₂ h₂ => ?_
  · rw [z₁ k hk q hq, GF, ifn (by bdd_omega)]
  rw [WP.block_append_iff]
  refine WP.mono (wp_mov32i (is := []) fun s₃ u₃ => VG.Proof.Sha3.X86_64.wp_nil
    (Q := fun s₃ => AIW w16 σ m₁ s₃ ∧ s₃.gpr .rax = (0x1f : Byte).setWidth 64 ∧ SB σ s₃.mem (GF σ 4))
    ⟨h₂.1.write (e := 0) (n := 0) (by bdd_omega) ⟨0, ?_⟩ u₃.rd u₃.wr fun r hr => u₃.other r hr, by rw [u₃.gpr]; rfl,
      by rw [u₃.mem]; exact h₂.2⟩) fun s₃ ⟨a₃, x₃, b₃⟩ => ?_
  · rw [u₃.mem]; funext x; simp [Mem.writeW, Mem.write]
  rw [WP.block_append_iff]
  refine WP.mono (cbytes_ok hp (by decide) x₃ ⟨a₃, b₃⟩) fun s₄ ⟨a₄, b₄⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (wp_mov32i (is := []) fun s₅ u₅ => VG.Proof.Sha3.X86_64.wp_nil
    (Q := fun s₅ => AIW w16 σ m₁ s₅ ∧ s₅.gpr .rax = (0x80 : Byte).setWidth 64 ∧
      SB σ s₅.mem fun k q => if q = 34 then 0x1f else GF σ 4 k q)
    ⟨a₄.write (e := 0) (n := 0) (by bdd_omega) ⟨0, ?_⟩ u₅.rd u₅.wr fun r hr => u₅.other r hr, by rw [u₅.gpr]; rfl,
      by rw [u₅.mem]; exact b₄⟩) fun s₅ ⟨a₅, x₅, b₅⟩ => ?_
  · rw [u₅.mem]; funext x; simp [Mem.writeW, Mem.write]
  refine WP.mono (cbytes_ok hp (by decide) x₅ ⟨a₅, b₅⟩) fun s₆ ⟨a₆, b₆⟩ => ⟨a₆, fun k hk q hq => ?_⟩
  rw [b₆ k hk q hq, PF]
  dsimp only
  rw [GF]
  by_cases e1 : q < 34
  · rw [ifn (show ¬ q = 167 by bdd_omega), ifn (show ¬ q = 34 by bdd_omega), ifp (show k < 4 ∧ q < 34 from ⟨hk, e1⟩),
      ifp e1]
  · rw [ifn e1, ifn (show ¬ (k < 4 ∧ q < 34) by bdd_omega)]
    by_cases e2 : q = 34
    · rw [ifn (show ¬ q = 167 by bdd_omega), ifp e2, ifp e2]
    · rw [ifn e2, ifn e2]

end VG.Proof.MlKem.X86_64.S4

end

end

/-!
# ML-KEM on x86-64: `vg_mlkem_sample_ntt4_avx2`, squeezing

The padded seeds are the states that `Keccak-f` turns into the absorbed ones
(`padded_A0`), and the four states hold them after `absorb4` (`lanes_A0`).
Each `squeeze` permutes the four states (`permute4_ok`) and copies the
first 168 bytes of each to block `n` of its output, at `r15`, which then
holds the first `168 (n + 1)` bytes of the seed's XOF output (`SqInvW`);
`squeezes` runs them in a loop (`blocks_ok`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.S4

variable {w16 : Bool}

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Sample4
open VG.Spec.MlKem
open VG.Spec.Sha3 (keccakF RC)
open VG.Proof.Sha3 (byteOf Rep xorByte byteOf_xorByte byteOf_xorBytes absorb_pad iterF iterF_succ iterF_keccakF)
open VG.Proof.MlKem (padded xofByte)
open VG.Proof.Sha3.X86_64.X4 (la ba Lanes4 lanes4_of_bytes byte_of_lanes4 Pre4 permute4_ok)

/-! ## The padded seeds -/

export VG.Proof.Sha3.Seed34 (A0 padded_A0 byteOf_A0 xofByte_A0)

theorem B_length (σ : State) (k : Nat) : (B σ k).length = 34 := VG.Proof.Sha3.bytesAt_length _ _ _

/-! ## `Env` after writes -/

/-- `Env` after writes below the saved registers. -/
theorem EnvW.low {σ s s' : State} (he : EnvW w16 σ s) {rs : List Region} (hrs : ∀ r ∈ rs, Region.Sub r ⟨scr σ, oSave⟩)
    (hf : Frame rs s.mem s'.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hg : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp], s'.gpr r = s.gpr r) : EnvW w16 σ s' := by
  refine ⟨hrd.trans he.rd, hwr.trans he.wr, by rw [hg .rbx (by simp), he.rbx], by rw [hg .r12 (by simp), he.r12],
    by rw [hg .r13 (by simp), he.r13], by rw [hg .rsp (by simp), he.rsp], by rw [hg .rbp (by simp), he.rbp],
    fun i hi => ?_, ?_⟩
  · rw [hf.readW (Region.contains_self _ _) (fun r hr => ((Offset.base_disjoint (scr σ) (k := oSave)
        (e := oSave + 8 * i) (n := 8) (by omega_arith) (by simp only [oSave]; omega_arith)).symm).sub_right (hrs r hr))
      (by decide)]
    exact he.saved i hi
  · refine he.frame.trans (hf.sub fun r hr => ⟨scrR σ, by simp, fun x hx => Offset.sub_base (scr σ) (d := 0)
      (n := oSave) (k := 8192) (by simp only [oSave]; omega_arith) x (by rw [BitVec.add_zero]; exact hrs r hr x hx)⟩)

/-- `Env` after code that writes no memory and keeps its registers. -/
theorem EnvW.keep {σ s s' : State} (he : EnvW w16 σ s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s')
    (hrs : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp], r ∉ rs) : EnvW w16 σ s' :=
  EnvW.low he (rs := []) (by simp) (by rw [hm]; exact Frame.refl _ _) hk.2.1 hk.2.2 fun r hr => hk.gpr (hrs r hr)

/-! ## Loops of blocks -/

theorem sx_ofNat {x : Nat} (hx : x < 2 ^ 31) : (BitVec.ofNat 32 x).signExtend 64 = BitVec.ofNat 64 x := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
    omega_arith
  · rw [BitVec.msb_eq_decide]; simp; omega_arith

theorem cnt_zero {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n == 0) = decide (n = 0) := by
  by_cases hn : n = 0
  · subst hn; rfl
  · simp only [hn, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg BitVec.toNat e
    simp at this; omega_arith

theorem cnt_sub (n : Nat) (h₁ : 1 ≤ n) :
    BitVec.ofNat 64 n - (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (n - 1) := by
  rw [show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 from rfl,
    BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) h₁]

theorem eval_ne (s : State) : isa.eval .ne s = s.zf.map (!·) := rfl

/-- In a loop of blocks: at block `i`, with `r15` at `D + step (i - b)` and
`r10` the number of blocks left. -/
def BInv (P : Nat → State → Prop) (D : Addr) (step b n m : Nat) (s : State) : Prop :=
  ∃ i, b ≤ i ∧ i < b + n ∧ m = b + n - i ∧ P i s ∧ s.gpr .r15 = D + BitVec.ofNat 64 (step * (i - b)) ∧
    s.gpr .r10 = BitVec.ofNat 64 (b + n - i)

open VG.Proof.Sha3.X86_64 (wp_mov wp_addi wp_mov32i wp_subi wp_nil) in
/-- `blocks start step n body` from `P b`, where `P` does not depend on
`r15`, `r10` or the flags, and `body` takes block `i` (with `r15` at
`rbx + start + step (i - b)`) from `P i` to `P (i + 1)` and keeps `r15`
and `r10`. -/
theorem blocks_ok {start step b n : Nat} {body : Prog isa} {P : Nat → State → Prop} {s : State}
    (hn : 0 < n) (hn' : n < 2 ^ 31) (hst : start < 2 ^ 31) (hsp : step < 2 ^ 31)
    (hP : ∀ i s s', P i s → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
      (∀ r, r ≠ .r15 → r ≠ .r10 → s'.gpr r = s.gpr r) → P i s')
    (hbody : ∀ i t, b ≤ i → i < b + n → P i t →
      t.gpr .r15 = s.gpr .rbx + BitVec.ofNat 64 start + BitVec.ofNat 64 (step * (i - b)) →
      WP isa body t fun t' => P (i + 1) t' ∧ t'.gpr .r15 = t.gpr .r15 ∧ t'.gpr .r10 = t.gpr .r10)
    (h : P b s) : WP isa (blocks start step n body) s (P (b + n)) := by
  unfold blocks
  refine WP.seq (wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_mov32i fun s₃ u₃ => wp_nil ?_)
  refine WP.loop (M := isa) (BInv P (s.gpr .rbx + BitVec.ofNat 64 start) step b n) (fun m t ht => ?_) n s₃
    ⟨b, Nat.le_refl _, by omega_arith, by omega_arith, hP _ _ _ h (u₃.mem.trans (u₂.mem.trans u₁.mem))
      (u₃.rd.trans (u₂.rd.trans u₁.rd)) (u₃.wr.trans (u₂.wr.trans u₁.wr))
      (fun r h₁ h₂ => (u₃.other r h₂).trans ((u₂.other r h₁).trans (u₁.other r h₁))), ?_, ?_⟩
  · obtain ⟨i, hb, hi, rfl, hPi, hbp, h10⟩ := ht
    refine WP.seq (WP.mono (hbody i t hb hi hPi hbp) fun t₁ ⟨hP₁, bp₁, r₁⟩ =>
      wp_addi fun t₂ u₂ => wp_subi fun t₃ u₃ z₃ => wp_nil ?_)
    have hP₃ : P (i + 1) t₃ := hP _ _ _ hP₁ (u₃.mem.trans u₂.mem) (u₃.rd.trans u₂.rd) (u₃.wr.trans u₂.wr)
      fun r h₁ h₂ => (u₃.other r h₂).trans (u₂.other r h₁)
    have c₃ : t₂.gpr .r10 - (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (b + n - i - 1) := by
      rw [u₂.other _ (by decide), r₁, h10, cnt_sub _ (by omega_arith)]
    rw [eval_ne, z₃, c₃, cnt_zero (by omega_arith)]
    by_cases hl : b + n - i - 1 = 0
    · left
      refine ⟨by simp [hl], ?_⟩
      rw [show b + n = i + 1 by omega_arith]
      exact hP₃
    · right
      refine ⟨by simp [hl], b + n - (i + 1), by omega_arith, i + 1, by omega_arith, by omega_arith, rfl, hP₃, ?_, ?_⟩
      · rw [u₃.other _ (by decide), u₂.gpr, bp₁, hbp, sx_ofNat hsp,
          BitVec.add_assoc (s.gpr .rbx + BitVec.ofNat 64 start), BitVec.ofNat_add_ofNat,
          show i + 1 - b = (i - b) + 1 by omega_arith, Nat.mul_succ]
      · rw [u₃.gpr, c₃, show b + n - i - 1 = b + n - (i + 1) by omega_arith]
  · rw [u₃.other _ (by decide), u₂.gpr, u₁.gpr, sx_ofNat hst, Nat.sub_self, Nat.mul_zero, add_ofNat_zero]
  · rw [u₃.gpr, show b + n - b = n by omega_arith]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_arith

/-! ## The squeezes -/

/-- After `n` squeezes. -/
structure SqInvW (w16 : Bool) (σ : State) (n : Nat) (s : State) : Prop where
  env : EnvW w16 σ s
  r14 : s.gpr .r14 = 1
  lanes : Lanes4 s.mem (scr σ) fun k => iterF n (A0 (B σ k))
  buf : ∀ k < 4, ∀ p < 168 * n, s.mem (at' σ (oBuf + 504 * k + p)) = xofByte (B σ k) p

/-- `SqInvW` with 32-bit coefficients. -/
abbrev SqInv := SqInvW false

theorem lanes_A0 {σ : State} {m : Mem} (h : SB σ m (PF σ)) : Lanes4 m (scr σ) fun k => iterF 0 (A0 (B σ k)) :=
  lanes4_of_bytes fun k hk q hq => by
    rw [h k hk q hq, show iterF 0 (A0 (B σ k)) = A0 (B σ k) from rfl, byteOf_A0 (B_length σ k) hq, PF]

theorem sx800 : BitVec.signExtend 64 (BitVec.ofNat 32 oTmp) = BitVec.ofNat 64 800 := by decide
theorem sx2368 : BitVec.signExtend 64 (BitVec.ofNat 32 oBuf) = BitVec.ofNat 64 2368 := by decide

theorem args_ok {σ s : State} (he : EnvW w16 σ s) :
    WP isa (.block permArgs) s fun s' => (s'.mem = s.mem ∧ s'.gpr .rdi = scr σ ∧ s'.gpr .rsi = at' σ 800) ∧
      Keep [.rdi, .rsi] s s' := by
  refine WP.keep _ ?_ (by decide)
  unfold permArgs
  xrun [he.rbx, sx800]

/-- The permutation's precondition, in the scratch space. -/
theorem pre4 {σ : State} (hp : PreW w16 σ) {s : State} (hwr : s.wr = σ.wr) : Pre4 s (scr σ) (at' σ 800) :=
  ⟨fun i _ => in_scr hp hwr (a := 32 * i) (by omega_arith),
    fun i _ => by rw [at', Offset.add_add]; exact in_scr hp hwr (by omega_arith),
    Offset.base_disjoint _ (by omega_arith) (by omega_arith)⟩

/-- A buffer byte, read through a frame of the states. -/
theorem buf_frame {σ : State} {m m' : Mem} {rs : List Region}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' σ oBuf, 2016⟩ r) (hf : Frame rs m m') {k p : Nat} (hk : k < 4)
    (hp' : p < 504) : m' (at' σ (oBuf + 504 * k + p)) = m (at' σ (oBuf + 504 * k + p)) := by
  have := hf.bytes (R := ⟨at' σ oBuf, 2016⟩) hd (by simp only; omega_arith) (i := 504 * k + p) (by simp only; omega_arith)
  simpa only [at', Offset.add_add, Nat.add_assoc] using this

end VG.Proof.MlKem.X86_64.S4
