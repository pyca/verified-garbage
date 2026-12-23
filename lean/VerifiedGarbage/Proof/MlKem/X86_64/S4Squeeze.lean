module

public import VerifiedGarbage.Proof.Sha3.Compl
public import VerifiedGarbage.Proof.Sha3.Seed34
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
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

/-! ### `Sha3.X86_64.X4R.Loop`, which this module and modules that import it used -/

section

/-! ### `Sha3.X86_64.X4.Loop`, which this module and modules that import it used -/

section

/-!
# Keccak-f[1600] four times at once on x86-64: the 24 rounds

`permute4M` applies Keccak-f[1600] to each of the four interleaved states at
`rdi`, using the 800 bytes at `rsi` for every other round and the table of
round constants at `rdx` (`permute4M_ok`).
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.X4

open VG VG.X86_64 VG.Impl.Sha3.X86_64.X4
open VG.Spec.Sha3 (keccakF rnd RC)
open VG.Proof.Sha3 (C outState outState_eq foldl_succ)

/-- Where `permute4` reads and writes: the four states at `src`, the 800
bytes at `oth`, and the table at `tbl`, none of which overlap, and the
round constants in the table. -/
structure Pre4 (s₀ : State) (src oth tbl : Addr) : Prop where
  src_in : ∀ i < 25, InRegions s₀.wr (src + BitVec.ofNat 64 (32 * i)) 32
  oth_in : ∀ i < 25, InRegions s₀.wr (oth + BitVec.ofNat 64 (32 * i)) 32
  tbl_in : ∀ r < 24, InRegions (s₀.rd ++ s₀.wr) (tbl + BitVec.ofNat 64 (32 * r)) 32
  src_oth : Region.Disjoint ⟨src, 800⟩ ⟨oth, 800⟩
  src_tbl : Region.Disjoint ⟨src, 800⟩ ⟨tbl, 768⟩
  oth_tbl : Region.Disjoint ⟨oth, 800⟩ ⟨tbl, 768⟩
  rc : ∀ r < 24, ∀ k < 4, s₀.mem.readW (la tbl r k) 64 = RC r

section
variable (src oth : Addr)

/-- The states the rounds read before round `r`, and those they write. -/
def cur (r : Nat) : Addr := if r % 2 = 0 then src else oth
def nxt (r : Nat) : Addr := if r % 2 = 0 then oth else src

theorem cur_succ (r : Nat) : cur src oth (r + 1) = nxt src oth r := by
  simp only [cur, nxt]; split <;> split <;> first | rfl | omega

theorem nxt_succ (r : Nat) : nxt src oth (r + 1) = cur src oth r := by
  simp only [cur, nxt]; split <;> split <;> first | rfl | omega

theorem cur_cases (r : Nat) :
    (cur src oth r = src ∧ nxt src oth r = oth) ∨ (cur src oth r = oth ∧ nxt src oth r = src) := by
  simp only [cur, nxt]; split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

end

theorem in_append {rd wr : List Region} {a : Addr} {n : Nat} (h : InRegions wr a n) :
    InRegions (rd ++ wr) a n :=
  let ⟨r, hr, hc⟩ := h
  ⟨r, List.mem_append_right _ hr, hc⟩

theorem la_rc (tbl : Addr) (r k : Nat) : la (tbl + BitVec.ofNat 64 (32 * r)) 0 k = la tbl r k := by
  simp only [la, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_zero, Nat.zero_add]

namespace Pre4
variable {s₀ : State} {src oth tbl : Addr} (h : Pre4 s₀ src oth tbl)
include h

theorem env (r : Nat) (hr : r < 24) :
    Env s₀.rd s₀.wr (cur src oth r) (nxt src oth r) (tbl + BitVec.ofNat 64 (32 * r)) := by
  have hsub : Region.Sub ⟨tbl + BitVec.ofNat 64 (32 * r), 32⟩ ⟨tbl, 768⟩ := Offset.sub_base tbl (by omega_using [hr])
  rcases cur_cases src oth r with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
  · exact ⟨fun i hi => in_append (h.src_in i hi), h.oth_in, h.tbl_in r hr, h.src_oth.symm,
      h.oth_tbl.sub_right hsub⟩
  · exact ⟨fun i hi => in_append (h.oth_in i hi), h.src_in, h.tbl_in r hr, h.src_oth,
      h.src_tbl.sub_right hsub⟩

/-- Writes to the states keep the table. -/
theorem rc_frame {m : Mem} (hf : Frame [⟨src, 800⟩, ⟨oth, 800⟩] s₀.mem m) {r k : Nat} (hr : r < 24)
    (hk : k < 4) : m.readW (la tbl r k) 64 = RC r := by
  rw [hf.readW (Offset.contains_base tbl (show 32 * r + 8 * k + 64 / 8 ≤ 768 by omega_using [hr, hk]) (by omega_using [hr, hk]))
    (by simpa using ⟨h.src_tbl.symm, h.oth_tbl.symm⟩) (by decide)]
  exact h.rc r hr k hk

end Pre4

/-- The rounds' invariant, before round `r`. -/
structure LInv (s₀ : State) (src oth tbl : Addr) (A : Nat → KState) (r : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = cur src oth r
  rsi : s.gpr .rsi = nxt src oth r
  rdx : s.gpr .rdx = tbl + BitVec.ofNat 64 (32 * r)
  rest : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → s.gpr g = s₀.gpr g
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  state : Lanes4 s.mem (cur src oth r) fun k => (List.range r).foldl rnd (A k)
  frame : Frame [⟨src, 800⟩, ⟨oth, 800⟩] s₀.mem s.mem
  cols : ∀ x < 5, ∀ k < 4, q4 s (preg x) k = C ((List.range r).foldl rnd (A k)) x

theorem end_beq (tbl : Addr) (r : Nat) (hr : r < 24) :
    (tbl + BitVec.ofNat 64 (32 * r) + 32 - (tbl + BitVec.ofNat 64 768) == 0) = decide (r + 1 = 24) := by
  rw [show tbl + BitVec.ofNat 64 (32 * r) + 32 = tbl + BitVec.ofNat 64 (32 * r + 32) by
      rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl,
    Offset.add_sub_add_left, Offset.ofNat_sub_ofNat_beq (by omega_using [hr]) (by omega_using [])]
  simp only [show (32 * r + 32 = 768) = (r + 1 = 24) by apply propext; omega_using []]

theorem round_step {s₀ : State} {src oth tbl : Addr} {A : Nat → KState} (hp : Pre4 s₀ src oth tbl)
    (hcx : s₀.gpr .rcx = tbl + BitVec.ofNat 64 768) {r : Nat} (hr : r < 24) {s : State}
    (hL : LInv s₀ src oth tbl A r s) :
    WP isa (.block round) s fun s' =>
      eval .ne s' = some (!decide (r + 1 = 24)) ∧ LInv s₀ src oth tbl A (r + 1) s' := by
  have he := hp.env r hr
  refine WP.mono (round_ok s _ _ _ _ (RC r) (by rw [hL.rd, hL.wr]; exact he) hL.rdi hL.rsi hL.rdx
    hL.state (fun k hk => by rw [la_rc]; exact hp.rc_frame hL.frame hr hk) hL.cols)
    fun s' ⟨hl, hf, hrd, hwr, hdi, hsi, hdx, hg, hzf, hc⟩ => ?_
  have hcx' : s.gpr .rcx = tbl + BitVec.ofNat 64 768 := by
    rw [hL.rest _ (by decide) (by decide) (by decide) (by decide), hcx]
  refine ⟨?_, by rw [hdi, cur_succ], by rw [hsi, nxt_succ],
    by rw [hdx, BitVec.add_assoc, show (32 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]; rfl,
    fun g a b c d => by rw [hg g a b c d, hL.rest g a b c d], hrd.trans hL.rd, hwr.trans hL.wr, ?_, ?_,
    fun x hx k hk => by rw [hc x hx k hk, foldl_succ, outState_eq]⟩
  · simp only [eval, hzf, hcx', Option.map_some, end_beq tbl r hr]
  · intro i hi k hk
    rw [cur_succ, hl i hi k hk]
    simp only [foldl_succ, ← outState_eq]
  · refine hL.frame.trans (hf.sub fun R hR => ?_)
    simp only [List.mem_singleton] at hR; subst hR
    rcases cur_cases src oth r with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact ⟨_, by simp, fun _ h => h⟩

/-- Two rounds, from an even round `r`. -/
theorem body_ok {s₀ : State} {src oth tbl : Addr} {A : Nat → KState} (hp : Pre4 s₀ src oth tbl)
    (hcx : s₀.gpr .rcx = tbl + BitVec.ofNat 64 768) {r : Nat} (hr : r + 2 ≤ 24) {s : State}
    (hL : LInv s₀ src oth tbl A r s) :
    WP isa (.block (round ++ round)) s fun s' =>
      eval .ne s' = some (!decide (r + 2 = 24)) ∧ LInv s₀ src oth tbl A (r + 2) s' := by
  rw [WP.block_append_iff]
  exact WP.mono (round_step hp hcx (by omega_using [hr]) hL) fun s₁ ⟨_, h₁⟩ => round_step hp hcx (by omega_using [hr]) h₁

/-- The 24 rounds: Keccak-f[1600] on each of the four states at `src`,
with `rdi`, `rsi` and every register but `rax` and `rdx` as they were. -/
theorem permute4M_ok {s₀ : State} {src oth tbl : Addr} (hp : Pre4 s₀ src oth tbl)
    (hdi : s₀.gpr .rdi = src) (hsi : s₀.gpr .rsi = oth) (hdx : s₀.gpr .rdx = tbl)
    (hcx : s₀.gpr .rcx = tbl + BitVec.ofNat 64 768) {A : Nat → KState} (hA : Lanes4 s₀.mem src A) :
    WP isa permute4M s₀ fun s =>
      Lanes4 s.mem src (fun k => keccakF (A k)) ∧ Frame [⟨src, 800⟩, ⟨oth, 800⟩] s₀.mem s.mem ∧
      s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.gpr .rdx = tbl + BitVec.ofNat 64 768 ∧
      ∀ g, g ≠ .rax → g ≠ .rdx → s.gpr g = s₀.gpr g := by
  refine WP.seq (WP.mono (columns_ok s₀ src A ⟨hdi, fun i hi => in_append (hp.src_in i hi), hA⟩)
    fun s₁ ⟨k₁, c₁⟩ => ?_)
  have h₀ : LInv s₀ src oth tbl A 0 s₁ :=
    ⟨by rw [k₁.gpr, hdi]; rfl, by rw [k₁.gpr, hsi]; rfl, by rw [k₁.gpr, hdx]; exact (BitVec.add_zero _).symm,
      fun _ _ _ _ _ => by rw [k₁.gpr], k₁.rd, k₁.wr, by rw [k₁.mem]; simpa [cur] using hA,
      by rw [k₁.mem]; exact Frame.refl _ _, fun x hx k hk => by rw [c₁ x hx k hk]; rfl⟩
  let Inv : Nat → State → Prop := fun n s => ∃ j, n = 12 - j ∧ j < 12 ∧ LInv s₀ src oth tbl A (2 * j) s
  refine WP.loop (M := isa) (Q := fun s => LInv s₀ src oth tbl A 24 s) Inv (fun n s ⟨j, hn, hj, hL⟩ => ?_)
    12 s₁ ⟨0, rfl, by omega_using [], h₀⟩ |>.mono fun s hL => ?_
  · refine WP.mono (body_ok hp hcx (by omega_using [hj]) hL) fun s' ⟨he, hl⟩ => ?_
    by_cases hlast : 2 * j + 2 = 24
    · exact .inl ⟨by show eval .ne s' = _; rw [he, hlast]; rfl, hlast ▸ hl⟩
    · exact .inr ⟨by show eval .ne s' = _; rw [he]; simp [hlast], 12 - (j + 1), by omega_using [hn, hj], j + 1, rfl, by omega_using [hj, hlast],
        by rw [show 2 * (j + 1) = 2 * j + 2 by omega_using []]; exact hl⟩
  · refine ⟨fun i hi k hk => ?_, hL.frame, hL.rd, hL.wr, hL.rdx, fun g a d => ?_⟩
    · have := hL.state i hi k hk
      simp only [cur, show 24 % 2 = 0 from rfl, ite_true] at this
      exact this
    · by_cases e₁ : g = .rdi
      · subst e₁; rw [hL.rdi, hdi]; rfl
      · by_cases e₂ : g = .rsi
        · subst e₂; rw [hL.rsi, hsi]; rfl
        · exact hL.rest g a e₁ e₂ d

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

theorem qword_tern9C (a b c : BitVec 128) {i : Nat} (hi : i < 2) :
    qword (ternlog a b c 0x9C) i = (qword c i ^^^ 0xffffffffffffffff) &&& qword a i ^^^ qword b i := by
  rw [ternlog9C]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have e : (0xffffffffffffffff : BitVec 64).getLsbD j = true := by
    rw [show (0xffffffffffffffff : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]; simp [hj]
  simp only [qword, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_not, e, show 64 * i + j < 128 by omega_using [hi, hj]]
  cases c.getLsbD (64 * i + j) <;> rfl

theorem qword_ternC6 (a b c : BitVec 128) {i : Nat} (hi : i < 2) :
    qword (ternlog a b c 0xC6) i = (qword a i ^^^ 0xffffffffffffffff) &&& qword c i ^^^ qword b i := by
  rw [ternlogC6]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have e : (0xffffffffffffffff : BitVec 64).getLsbD j = true := by
    rw [show (0xffffffffffffffff : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]; simp [hj]
  simp only [qword, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_not, e, show 64 * i + j < 128 by omega_using [hi, hj]]
  cases a.getLsbD (64 * i + j) <;> rfl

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

/-- A write of the lanes `L` (those of the low half without `w`). -/
theorem YUpd.setVz (s : State) (d : VReg) (L : Nat → BitVec 128) {v : Nat → BitVec 64}
    (hv : ∀ k < 8, qword (L (k / 2)) (k % 2) = v k) : YUpd true s (s.setVz d (L 0) (L 1) (L 2) (L 3)) d v :=
  ⟨fun k hk => by rw [qz, vz_setVz _ _ _ _ (Nat.div_lt_of_lt_mul hk), ite_eq_left rfl]; exact hv k hk,
    fun r hr k hk => by rw [qz, vz_setVz _ _ _ _ (Nat.div_lt_of_lt_mul hk), ite_eq_right hr]; rfl,
    by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl⟩

theorem div2 {k : Nat} (hk : k < 4) : k / 2 < 2 := by omega_using [hk]

theorem YUpd.setVy (s : State) (d : VReg) (x : BitVec 256) {v : Nat → BitVec 64}
    (hv : ∀ k < 4, qword (lane256 x (k / 2)) (k % 2) = v k) : YUpd false s (s.setVy d x) d v :=
  ⟨fun k hk => by
      rw [qz, vz_setVy _ _ _ _ (Nat.lt_trans (div2 hk) (by decide)), ite_eq_left rfl, ite_eq_left (div2 hk)]
      exact hv k hk,
    fun r hr k hk => by rw [qz, vz_setVy _ _ _ _ (Nat.lt_trans (div2 hk) (by decide)), ite_eq_right hr]; rfl,
    by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl, by cases d <;> rfl⟩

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

theorem wp_tern9C {d a b : VReg}
    (k : ∀ s', YUpd w s s' d (fun i => (qz s b i ^^^ 0xffffffffffffffff) &&& qz s d i ^^^ qz s a i) →
      WP isa (.block is) s' Q) :
    WP isa (.block (tern w d a b 0x9C :: is)) s Q := by
  cases w
  · exact WP.cons rfl (k _ (YUpd.setVy2 s d
      (fun i => ternlog (lane256 (s.vy d) i) (lane256 (s.vy a) i) (lane256 (s.vy b) i) 0x9C) fun i hi => by
        rw [qword_tern9C _ _ _ (mod2 i), qz_lane _ _ hi, qz_lane _ _ hi, qz_lane _ _ hi]))
  · exact WP.cons rfl (k _ (YUpd.setVz s d (fun i => ternlog (s.vz d i) (s.vz a i) (s.vz b i) 0x9C)
      fun i _ => qword_tern9C _ _ _ (mod2 i)))

theorem wp_ternC6 {d a b : VReg}
    (k : ∀ s', YUpd w s s' d (fun i => (qz s d i ^^^ 0xffffffffffffffff) &&& qz s b i ^^^ qz s a i) →
      WP isa (.block is) s' Q) :
    WP isa (.block (tern w d a b 0xC6 :: is)) s Q := by
  cases w
  · exact WP.cons rfl (k _ (YUpd.setVy2 s d
      (fun i => ternlog (lane256 (s.vy d) i) (lane256 (s.vy a) i) (lane256 (s.vy b) i) 0xC6) fun i hi => by
        rw [qword_ternC6 _ _ _ (mod2 i), qz_lane _ _ hi, qz_lane _ _ hi, qz_lane _ _ hi]))
  · exact WP.cons rfl (k _ (YUpd.setVz s d (fun i => ternlog (s.vz d i) (s.vz a i) (s.vz b i) 0xC6)
      fun i _ => qword_ternC6 _ _ _ (mod2 i)))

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

/-- The quadwords of 16 bytes of memory. -/
theorem qword_readW128 (m : Mem) (a : Addr) {k : Nat} (hk : k < 2) :
    qword (m.readW a 128) k = m.readW (a + BitVec.ofNat 64 (8 * k)) 64 := by
  have e := readW_extract m a (k := 8 * k) (n := 8) (w := 128) (by omega_using [hk])
  rw [← e, qword, show 8 * (8 * k) = 64 * k by omega_using []]

/-- A round constant, in each element of `T`. -/
theorem wp_rcld {off : Nat} {a : Addr} {rc : BitVec 64} (ha : s.ea (Impl.Sha3.X86_64.at_ .rdx off) = a)
    (hin : InRegions (s.rd ++ s.wr) a 32) (hrc : ∀ k < 4, s.mem.readW (a + BitVec.ofNat 64 (8 * k)) 64 = rc)
    (k : ∀ s', YUpd w s s' T (fun _ => rc) → WP isa (.block is) s' Q) :
    WP isa (.block (rcLoad w off :: is)) s Q := by
  cases w
  · refine WP.cons (s' := s.setVy T (s.mem.readW a 256))
      (by simp only [rcLoad, Bool.cond_false, exec, ha, State.load256, hin, ite_true, Option.map_some])
      (k _ (YUpd.setVy _ _ _ fun i hi => ?_))
    rw [qword_readW _ _ hi, hrc i hi]
  · have hin' : InRegions (s.rd ++ s.wr) a 16 :=
      hin.imp fun r ⟨hr, h⟩ => ⟨hr, Nat.le_trans (Nat.add_le_add_left (by decide) _) h⟩
    refine WP.cons (s' := s.setVz T (s.mem.readW a 128) (s.mem.readW a 128) (s.mem.readW a 128) (s.mem.readW a 128))
      (by simp only [rcLoad, Bool.cond_true, exec, ha, State.load128, hin', ite_true, Option.map_some]; rfl)
      (k _ (YUpd.setVz s T (fun _ => s.mem.readW a 128) fun i _ => ?_))
    rw [qword_readW128 _ _ (mod2 i), hrc _ (Nat.lt_trans (mod2 i) (by decide))]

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

theorem vreg_inj : ∀ i < 31, ∀ j < 31, vreg i = vreg j → i = j := by decide +kernel

theorem lnum_lt : ∀ i < 25, lnum i < 31 := by decide
theorem lnum_inj : ∀ i < 25, ∀ j < 25, lnum i = lnum j → i = j := by decide +kernel

theorem lreg_ne {i j : Nat} (hi : i < 25) (hj : j < 25) (h : i ≠ j) : lreg i ≠ lreg j :=
  fun e => h (lnum_inj i hi j hj (vreg_inj _ (lnum_lt i hi) _ (lnum_lt j hj) e))

/-- `s'` agrees with `s` but for the vector registers and the flags. -/
structure Same (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr

theorem Same.refl (s : State) : Same s s := ⟨rfl, rfl, rfl, rfl⟩

theorem Same.trans {s₁ s₂ s₃ : State} (h₁ : Same s₁ s₂) (h₂ : Same s₂ s₃) : Same s₁ s₃ :=
  ⟨h₂.gpr.trans h₁.gpr, h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr⟩

theorem YUpd.same {s s' : State} {d : VReg} {v : Nat → BitVec 64} (h : YUpd w s s' d v) : Same s s' :=
  ⟨h.gpr, h.mem, h.rd, h.wr⟩

/-- Running `f 0, …, f (n - 1)`, one instruction each. -/
theorem wp_range_map {f : Nat → Instr} {N : Nat} (Inv : Nat → State → Prop)
    (hstep : ∀ k s, k < N → Inv k s → WP isa (.block [f k]) s (Inv (k + 1))) (s : State) (hs : Inv 0 s) :
    WP isa (.block ((List.range N).map f)) s (Inv N) := by
  rw [List.map_eq_flatMap]
  exact wp_range_flatMap (M := isa) Inv hstep N (Nat.le_refl _) s hs

/-! ## θ: the columns -/

/-! ## An iteration, by evaluation

`rounds2` is evaluated once (`check`) over the ANF domain (`Bitslice.Anf`), a
value being a polynomial in the lanes of the state that one of the two rounds
starts from. The second round's lanes are the first one's outputs: where an
instruction gives lane `j` of those (`cuts`), its value is compared with what
the specification says it is (`Compl.sOut`), and is lane `j` of the second
round's state from then on. At the end the registers `lreg i` hold the lanes of
the second round's output. -/

/-- A value: the round whose state it is a polynomial of (`true` for the second), and the polynomial. -/
abbrev Val := Bool × Poly

/-- The values of the registers, by number. -/
abbrev Env := List (Option Val)

def get (e : Env) (i : Nat) : Option Val := e.getD i none

/-- `e` with register `d` set to `v`, evaluated. -/
def put : Nat → Val → Env → Option Env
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
  | .cp d _ | .xor3 d _ _ | .chi0 d _ _ | .chi1 d _ _ | .chi2 d _ _ | .ror d _ _ | .xorT d => d
  | .rc _ => 15

/-- What an instruction writes. -/
noncomputable def val (e : Env) : Op → Option Val
  | .cp _ a => get e a
  | .xor3 d a b => op3 (fun x y z => (seqP (pxor x y)).bind fun t => seqP (pxor t z)) (get e d) (get e a) (get e b)
  | .chi0 d a b => op3 chiP (get e d) (get e a) (get e b)
  | .chi1 d a b => op3 chiP (get e a) (get e b) (get e d)
  | .chi2 d a b => op3 chiP (get e a) (get e d) (get e b)
  | .ror _ a n => if n < 64 then (get e a).bind fun v => (seqP (pror n v.2)).map (v.1, ·) else none
  | .rc off => if off = 0 then some (false, atom 25) else if off = 32 then some (true, atom 25) else none
  | .xorT d => op3 (fun x y _ => seqP (pxor x y)) (get e d) (get e 15) (get e 15)

/-- The instructions of `rounds2` that give a lane of the first round's output, and which. -/
def cuts : List (Nat × Nat) :=
  [(66, 3), (70, 2), (74, 4), (77, 1), (82, 5), (83, 9), (85, 6), (86, 7), (90, 8), (95, 12), (96, 11), (97, 13), (98, 14),
    (99, 10), (103, 15), (105, 19), (106, 18), (107, 16), (108, 17), (113, 22), (114, 21), (115, 20), (116, 23),
    (117, 24), (122, 0)]

/-- The value `v` of instruction `n`, renamed if it is a lane of the first round's output. -/
noncomputable def renamed (n : Nat) (v : Val) : Option Val :=
  match cuts.lookup n with
  | none => some v
  | some j => if j < 25 ∧ v = (false, sOut (j % 5) (j / 5)) then (seqP (sA j)).map (true, ·) else none

noncomputable def run : List Op → Nat → Env → Option Env
  | [], _, e => some e
  | o :: os, n, e => (val e o).bind fun v => (renamed n v).bind fun v => (put (dst o) v e).bind (run os (n + 1))

/-- The lanes of the first round's state in their registers. -/
def env₀ : Env := (List.range 31).map fun r => ((List.range 25).find? (lnum · == r)).map fun i => (false, sA i)

noncomputable def check : Bool :=
  match run rounds2 0 env₀ with
  | some e => (List.range 25).all fun j => get e (lnum j) == some (true, sOut (j % 5) (j / 5))
  | none => false

theorem check_ok : check = true := by decide +kernel

/-! ### What the evaluation says of the machine -/

theorem put_length {d : Nat} {v : Val} {e e' : Env} (h : put d v e = some e') : e'.length = e.length := by
  induction d generalizing e e' with
  | zero => cases e with
    | nil => cases h
    | cons x e => cases h; rfl
  | succ d ih => cases e with
    | nil => cases h
    | cons x e =>
      obtain ⟨e₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      cases h₂; exact congrArg (· + 1) (ih h₁)

theorem get_put {d : Nat} {v : Val} {e e' : Env} (h : put d v e = some e') (i : Nat) :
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

theorem put_lt {d : Nat} {v : Val} {e e' : Env} (h : put d v e = some e') : d < e.length := by
  induction d generalizing e e' with
  | zero => cases e with
    | nil => cases h
    | cons x e => exact Nat.succ_pos _
  | succ d ih => cases e with
    | nil => cases h
    | cons x e =>
      obtain ⟨e₁, h₁, _⟩ := Option.bind_eq_some_iff.mp h
      exact Nat.succ_lt_succ (ih h₁)

theorem get_lt {e : Env} {i : Nat} {v : Val} (h : get e i = some v) : i < e.length := by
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
  e.length = 31 ∧ ∀ i v, get e i = some v → ∀ k < nE w, qz s (vreg i) k = valOf A rc v k

theorem valOf_sA {r : Bool} {j k : Nat} (hj : j < 25) : valOf A rc (r, sA j) k = (stOf A rc r k)[j]! :=
  eval_sA (atoms_lane _ _) hj

theorem valOf_sOut {r : Bool} {j k : Nat} (hj : j < 25) :
    valOf A rc (r, sOut (j % 5) (j / 5)) k = (outState (stOf A rc r k) (rc r))[j]! := by
  refine (eval_sOut (atoms_lane _ _) (rc := rc r) (dite_eq_right (by decide)) (Nat.mod_lt _ (by decide))
    (by omega_using [hj])).trans ?_
  simp [outState, hj]

variable {A rc}

theorem renamed_ok {n : Nat} {v v' : Val} (h : renamed n v = some v') (k : Nat) : valOf A rc v' k = valOf A rc v k := by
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
  ⟨fun k hk => (h.val k hk).trans (e k hk), h.other, h.gpr, h.mem, h.rd, h.wr, h.zf⟩

/-- The round constants of the two rounds at `p`. -/
structure Rcs (rc : Bool → Lane) (s : State) (p : Addr) : Prop where
  inR : ∀ r : Bool, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 (bif r then 32 else 0)) 32
  val : ∀ r : Bool, ∀ k < 4, s.mem.readW (p + BitVec.ofNat 64 (bif r then 32 else 0) + BitVec.ofNat 64 (8 * k)) 64 = rc r

theorem Rcs.same {s s' : State} {p : Addr} (h : Rcs rc s p) (e : Same s s') : Rcs rc s' p :=
  ⟨by rw [e.rd, e.wr]; exact h.inR, by rw [e.mem]; exact h.val⟩

theorem op_ok {o : Op} {e : Env} {v : Val} {s : State} (hv : val e o = some v) (hs : Holds A rc w e s)
    (hr : Rcs rc s (s.gpr .rdx)) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', YUpd w s s' (vreg (dst o)) (valOf A rc v) → WP isa (.block is) s' Q) :
    WP isa (.block (o.instr w :: is)) s Q := by
  have hs := hs.2
  have rcld (r : Bool) (hv : v = (r, atom 25)) (k : ∀ s', YUpd w s s' T (valOf A rc v) → WP isa (.block is) s' Q) :
      WP isa (.block (rcLoad w (bif r then 32 else 0) :: is)) s Q :=
    wp_rcld (VG.Proof.Sha3.X86_64.ea_at _ _ _) (hr.inR r) (hr.val r) fun s' u => k s' (u.congr fun j _ => by
      subst hv; exact ((eval_atom _ _).trans (dite_eq_right (by decide))).symm)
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
  | chi1 d a b =>
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := op3_ok hv
    refine wp_tern9C fun s' u => k s' (u.congr fun j hj => ?_)
    rw [hs _ _ hx j hj, hs _ _ hy j hj, hs _ _ hz j hj]
    exact (chiP_ok h).symm
  | chi2 d a b =>
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := op3_ok hv
    refine wp_ternC6 fun s' u => k s' (u.congr fun j hj => ?_)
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
  | rc off =>
    simp only [val] at hv
    split at hv
    · rename_i h; subst h; cases hv; exact rcld false rfl k
    · split at hv
      · rename_i h; subst h; cases hv; exact rcld true rfl k
      · cases hv
  | xorT d =>
    obtain ⟨x, y, z, hx, hy, _, h⟩ := op3_ok hv
    simp only [seqP_eq, Option.some.injEq] at h
    refine wp_exor fun s' u => k s' (u.congr fun j hj => ?_)
    rw [hs _ _ hx j hj, show qz s T j = _ from hs _ _ hy j hj]
    simp only [valOf, ← h, eval_pxor]

theorem run_ok {os : List Op} {n : Nat} {e e' : Env} {s : State} (h : run os n e = some e') (hs : Holds A rc w e s)
    (hr : Rcs rc s (s.gpr .rdx)) :
    WP isa (.block (os.map (Op.instr w))) s fun s' => Same s s' ∧ Holds A rc w e' s' := by
  induction os generalizing n e s with
  | nil => cases h; exact wp_nil ⟨Same.refl _, hs⟩
  | cons o os ih =>
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v', hv', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e₁, he, h⟩ := Option.bind_eq_some_iff.mp h
    refine op_ok hv hs hr fun s₁ u => ?_
    have hd : dst o < 31 := hs.1 ▸ put_lt he
    refine WP.mono (ih h ⟨(put_length he).trans hs.1, fun i x hx k hk => ?_⟩
      (by rw [u.gpr]; exact hr.same u.same)) fun s' ⟨k', h'⟩ => ⟨u.same.trans k', h'⟩
    have hi : i < 31 := by rw [← hs.1, ← put_length he]; exact get_lt hx
    rw [get_put he] at hx
    by_cases ei : i = dst o
    · rw [ite_eq_left ei] at hx
      cases hx
      rw [ei, u.val k hk, renamed_ok hv']
    · rw [ite_eq_right ei] at hx
      rw [u.other _ (fun he => ei (vreg_inj i hi _ hd he)) k hk]
      exact hs.2 i x hx k hk

end

theorem env₀_get : ∀ i < 31, ∀ v, get env₀ i = some v → ∃ j < 25, lnum j = i ∧ v = (false, sA j) := by
  intro i hi v h
  simp only [get, env₀, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some] at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨j, List.mem_range.mp (List.mem_of_find?_eq_some hj), by simpa using List.find?_some hj, rfl⟩

/-- Two rounds. -/
theorem rounds2_ok (s : State) (A : Nat → KState) (rc : Bool → Lane) (hA : Regs4 w s A) (hr : Rcs rc s (s.gpr .rdx)) :
    WP isa (.block (rounds2.map (Op.instr w))) s fun s' =>
      Same s s' ∧ Regs4 w s' fun k => outState (outState (A k) (rc false)) (rc true) := by
  have hc := check_ok
  unfold check at hc
  split at hc
  · rename_i e he
    refine WP.mono (run_ok (A := A) he ⟨rfl, fun i v hv k hk => ?_⟩ hr) fun s' ⟨hk, hs⟩ => ⟨hk, fun i hi k hk => ?_⟩
    · obtain ⟨j, hj, rfl, rfl⟩ := env₀_get i (show i < 31 from get_lt hv) v hv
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
open VG.Proof.Sha3.X86_64.X4 (KState Lane la la_eq Lanes4 Pre4 end_beq la_contains la_rc)
open VG.Proof.Sha3.X86_64 (wp_nil ea_at)
open VG.Impl.Sha3.X86_64 (at_)

variable {w : Bool}

/-! ## A round -/

theorem body_ok (s : State) (A : Nat → KState) (rc : Bool → Lane) (hA : Regs4 w s A) (hr : Rcs rc s (s.gpr .rdx)) :
    WP isa (.block (body w)) s fun s' =>
      Regs4 w s' (fun k => outState (outState (A k) (rc false)) (rc true)) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
      s'.wr = s.wr ∧ s'.gpr .rdx = s.gpr .rdx + 64 ∧ (∀ g, g ≠ .rdx → s'.gpr g = s.gpr g) ∧
      s'.zf = some (s.gpr .rdx + 64 - s.gpr .rcx == 0) := by
  unfold body
  rw [WP.block_append_iff]
  refine WP.mono (rounds2_ok s A rc hA hr) fun s₁ ⟨k, r₁⟩ => WP.cons rfl (WP.cons rfl (wp_nil ?_))
  refine ⟨r₁, k.mem, k.rd, k.wr, ?_, fun g hg => ?_, ?_⟩
  · simp [State.setReg, k.gpr]
  · simp [State.setReg, k.gpr, hg]
  · simp [State.setReg, k.gpr]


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
structure RInv (w : Bool) (s₀ : State) (tbl : Addr) (A : Nat → KState) (r : Nat) (s : State) : Prop where
  regs : Regs4 w s fun k => (List.range r).foldl rnd (A k)
  rdx : s.gpr .rdx = tbl + BitVec.ofNat 64 (32 * r)
  rest : ∀ g, g ≠ .rdx → s.gpr g = s₀.gpr g
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

theorem end_beq2 (tbl : Addr) {r : Nat} (hr : r < 12) :
    (tbl + BitVec.ofNat 64 (64 * r) + 64 - (tbl + BitVec.ofNat 64 768) == 0) = decide (r + 1 = 12) := by
  rw [show tbl + BitVec.ofNat 64 (64 * r) + 64 = tbl + BitVec.ofNat 64 (64 * r + 64) by
      rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl,
    Offset.add_sub_add_left, Offset.ofNat_sub_ofNat_beq (by omega_using [hr]) (by omega_using [])]
  simp only [show (64 * r + 64 = 768) = (r + 1 = 12) by apply propext; omega_using []]

/-- Iteration `r`: rounds `2 r` and `2 r + 1`. -/
theorem body_step {s₀ : State} {src oth tbl : Addr} {A : Nat → KState} (hp : Pre4 s₀ src oth tbl)
    (hcx : s₀.gpr .rcx = tbl + BitVec.ofNat 64 768) {r : Nat} (hr : r < 12) {s : State}
    (h : RInv w s₀ tbl A (2 * r) s) :
    WP isa (.block (body w)) s fun s' => eval .ne s' = some (!decide (r + 1 = 12)) ∧
      RInv w s₀ tbl A (2 * (r + 1)) s' := by
  have hdx : s.gpr .rdx = tbl + BitVec.ofNat 64 (64 * r) := by
    rw [h.rdx, show 32 * (2 * r) = 64 * r by omega_using []]
  have hoff : ∀ b : Bool, s.gpr .rdx + BitVec.ofNat 64 (bif b then 32 else 0) =
      tbl + BitVec.ofNat 64 (32 * (2 * r + b.toNat)) := fun b => by
    rw [hdx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    cases b
    · exact congrArg (tbl + BitVec.ofNat 64 ·) (by simp only [Bool.cond_false, Bool.toNat_false]; omega_using [])
    · exact congrArg (tbl + BitVec.ofNat 64 ·) (by simp only [Bool.cond_true, Bool.toNat_true]; omega_using [])
  have hlt : ∀ b : Bool, 2 * r + b.toNat < 24 := fun b => by cases b <;> simp <;> omega_using [hr]
  refine WP.mono (body_ok s _ (fun b => RC (2 * r + b.toNat)) h.regs
    ⟨fun b => by rw [hoff, h.rd, h.wr]; exact hp.tbl_in _ (hlt b), fun b k hk => by
      rw [hoff, h.mem, ← hp.rc _ (hlt b) k hk, ← la_rc, la]
      simp only [Nat.mul_zero, Nat.zero_add]⟩)
    fun s' ⟨hg, hm, hrd, hwr, hdx', ho, hz⟩ => ?_
  have hcx' : s.gpr .rcx = tbl + BitVec.ofNat 64 768 := by rw [h.rest _ (by decide), hcx]
  refine ⟨?_, ⟨fun i hi k hk => ?_, ?_, fun g hg' => by rw [ho g hg', h.rest g hg'], hm.trans h.mem,
    hrd.trans h.rd, hwr.trans h.wr⟩⟩
  · simp only [eval, hz, hdx, hcx', Option.map_some, end_beq2 tbl hr]
  · rw [hg i hi k hk, show 2 * (r + 1) = 2 * r + 1 + 1 from rfl]
    simp only [foldl_succ, ← outState_eq, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  · rw [hdx', hdx, BitVec.add_assoc, show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add]
    exact congrArg (tbl + BitVec.ofNat 64 ·) (by omega_using [])

/-- The 24 rounds, on the states in the registers: Keccak-f[1600] on each. -/
theorem rounds_ok {s₀ : State} {src oth tbl : Addr} (hp : Pre4 s₀ src oth tbl) (hdx : s₀.gpr .rdx = tbl)
    (hcx : s₀.gpr .rcx = tbl + BitVec.ofNat 64 768) {A : Nat → KState} {s₁ : State} (k₁ : Same s₀ s₁)
    (r₁ : Regs4 w s₁ A) : WP isa (.loop (.block (body w)) .ne) s₁ (RInv w s₀ tbl A 24) := by
  have h₀ : RInv w s₀ tbl A 0 s₁ := ⟨by simpa using r₁, by rw [k₁.gpr, hdx]; exact (BitVec.add_zero _).symm,
    fun g _ => by rw [k₁.gpr], k₁.mem, k₁.rd, k₁.wr⟩
  let Inv : Nat → State → Prop := fun n s => ∃ r, n = 12 - r ∧ r < 12 ∧ RInv w s₀ tbl A (2 * r) s
  refine WP.loop (M := isa) (Q := RInv w s₀ tbl A 24) Inv (fun n s ⟨r, hn, hr, h⟩ => ?_) 12 s₁ ⟨0, rfl, by omega_using [], h₀⟩
  refine WP.mono (body_step hp hcx hr h) fun s' ⟨he, h'⟩ => ?_
  by_cases hlast : r + 1 = 12
  · exact .inl ⟨by show eval .ne s' = _; rw [he, hlast]; rfl, by rw [hlast] at h'; exact h'⟩
  · exact .inr ⟨by show eval .ne s' = _; rw [he]; simp [hlast], 12 - (r + 1), by omega_using [hn, hr], r + 1, rfl, by omega_using [hr, hlast], h'⟩


/-- The 24 rounds on each of the four states at `src` (with the table of
`X4.permute4`, and its interface): Keccak-f[1600] on each, with `rdx` at the
end of the table and every other register as it was. -/
theorem permute4R_ok {s₀ : State} {src oth tbl : Addr} (hp : Pre4 s₀ src oth tbl)
    (hdi : s₀.gpr .rdi = src) (hdx : s₀.gpr .rdx = tbl)
    (hcx : s₀.gpr .rcx = tbl + BitVec.ofNat 64 768) {A : Nat → KState} (hA : Lanes4 s₀.mem src A) :
    WP isa permute4R s₀ fun s =>
      Lanes4 s.mem src (fun k => keccakF (A k)) ∧ Frame [⟨src, 800⟩, ⟨oth, 800⟩] s₀.mem s.mem ∧
      s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.gpr .rdx = tbl + BitVec.ofNat 64 768 ∧
      ∀ g, g ≠ .rax → g ≠ .rdx → s.gpr g = s₀.gpr g := by
  unfold permute4R
  refine WP.seq (WP.mono (load_ok s₀ src A hdi hp.src_in hA) fun s₁ ⟨k₁, r₁⟩ => ?_)
  refine WP.seq (WP.mono (rounds_ok hp hdx hcx k₁ r₁) fun s₂ h₂ => ?_)
  refine WP.mono (store_ok s₂ src (by rw [h₂.rest _ (by decide), hdi]) (by rw [h₂.wr]; exact hp.src_in))
    fun s ⟨hg, hrd, hwr, _, hf, hl⟩ => ⟨fun i hi k hk => by rw [hl i hi k hk, h₂.regs i hi k hk]; rfl,
      ?_, hrd.trans h₂.rd, hwr.trans h₂.wr, by rw [hg, h₂.rdx], fun g _ hd => by rw [hg, h₂.rest g hd]⟩
  rw [← h₂.mem]
  refine hf.sub fun R hR => ?_
  simp only [List.mem_singleton] at hR; subst hR
  exact ⟨_, by simp, fun _ h => h⟩

/-- The 24 rounds on each of eight states, the first four at `src` and the
others at `oth`. -/
theorem permute8R_ok {s₀ : State} {src oth tbl : Addr} (hp : Pre4 s₀ src oth tbl)
    (hdi : s₀.gpr .rdi = src) (hsi : s₀.gpr .rsi = oth) (hdx : s₀.gpr .rdx = tbl)
    (hcx : s₀.gpr .rcx = tbl + BitVec.ofNat 64 768) {A : Nat → KState} (hA : Lanes4 s₀.mem src A)
    (hB : Lanes4 s₀.mem oth fun k => A (k + 4)) :
    WP isa permute8R s₀ fun s =>
      Lanes4 s.mem src (fun k => keccakF (A k)) ∧ Lanes4 s.mem oth (fun k => keccakF (A (k + 4))) ∧
      Frame [⟨src, 800⟩, ⟨oth, 800⟩] s₀.mem s.mem ∧
      s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.gpr .rdx = tbl + BitVec.ofNat 64 768 ∧
      ∀ g, g ≠ .rax → g ≠ .rdx → s.gpr g = s₀.gpr g := by
  unfold permute8R
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (load_ok s₀ src A hdi hp.src_in hA) fun s₁ ⟨k₁, r₁⟩ => ?_
  refine WP.mono (loadH_ok s₁ oth A (by rw [k₁.gpr, hsi]) (by rw [k₁.wr]; exact hp.oth_in) r₁ (by rw [k₁.mem]; exact hB))
    fun s₂ ⟨k₂, r₂⟩ => ?_
  refine WP.seq (WP.mono (rounds_ok hp hdx hcx (k₁.trans k₂) r₂) fun s₃ h₃ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (store_ok s₃ src (by rw [h₃.rest _ (by decide), hdi]) (by rw [h₃.wr]; exact hp.src_in))
    fun s₄ ⟨g₄, d₄, w₄, q₄, f₄, l₄⟩ => ?_
  refine WP.mono (storeH_ok s₄ oth (by rw [g₄, h₃.rest _ (by decide), hsi]) (by rw [w₄, h₃.wr]; exact hp.oth_in))
    fun s ⟨hg, hrd, hwr, hf, hl⟩ => ⟨fun i hi k hk => ?_, fun i hi k hk => ?_, ?_, by rw [hrd, d₄, h₃.rd],
      by rw [hwr, w₄, h₃.wr], by rw [hg, g₄, h₃.rdx], fun g _ hd => by rw [hg, g₄, h₃.rest g hd]⟩
  · rw [hf.readW (la_contains src hi hk) (by simpa using hp.src_oth) (by decide), l₄ i hi k hk,
      h₃.regs i hi k (Nat.lt_trans hk (by decide))]; rfl
  · rw [hl i hi k hk, q₄, h₃.regs i hi (k + 4) (Nat.add_lt_add_right hk 4)]; rfl
  · rw [← h₃.mem]
    refine (f₄.sub fun R hR => ?_).trans (hf.sub fun R hR => ?_) <;>
    · simp only [List.mem_singleton] at hR; subst hR
      exact ⟨_, by simp, fun _ h => h⟩

end VG.Proof.Sha3.X86_64.X4R

namespace VG.Proof.Sha3.X86_64.X4

open VG VG.X86_64 VG.Impl.Sha3.X86_64.X4
open VG.Spec.Sha3 (keccakF)

/-- `permute4` (`permute4M`, or with `fast` `X4R.permute4R`): Keccak-f[1600]
on each of the four states at `src`, with `rdi`, `rsi` and every register but
`rax` and `rdx` as they were. -/
theorem permute4_ok {s₀ : State} {src oth tbl : Addr} (hp : Pre4 s₀ src oth tbl)
    (hdi : s₀.gpr .rdi = src) (hsi : s₀.gpr .rsi = oth) (hdx : s₀.gpr .rdx = tbl)
    (hcx : s₀.gpr .rcx = tbl + BitVec.ofNat 64 768) {A : Nat → KState} (hA : Lanes4 s₀.mem src A)
    (fast : Bool := false) :
    WP isa (permute4 fast) s₀ fun s =>
      Lanes4 s.mem src (fun k => keccakF (A k)) ∧ Frame [⟨src, 800⟩, ⟨oth, 800⟩] s₀.mem s.mem ∧
      s.rd = s₀.rd ∧ s.wr = s₀.wr ∧ s.gpr .rdx = tbl + BitVec.ofNat 64 768 ∧
      ∀ g, g ≠ .rax → g ≠ .rdx → s.gpr g = s₀.gpr g := by
  cases fast
  · exact permute4M_ok hp hdi hsi hdx hcx hA
  · exact X4R.permute4R_ok hp hdi hdx hcx hA

end VG.Proof.Sha3.X86_64.X4

end

end

/-! ### `MlKem.X86_64.S4Absorb`, which this module and modules that import it used -/

section

/-!
# ML-KEM on x86-64: `vg_mlkem_sample_ntt4_avx2`, the round constants and the padded seeds

After the prologue, the table of the round constants (`rc_ok`), and the four
states holding the padded seeds, byte by byte (`absorb_ok`).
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

/-! ## The round constants -/

/-- After the first `n` round constants. -/
structure RcInvW (w16 : Bool) (σ s₀ : State) (n : Nat) (s : State) : Prop where
  keep : Keep [.rax] s₀ s
  frame : Frame [⟨at' σ oRc, 768⟩] s₀.mem s.mem
  rc : ∀ r < n, ∀ k < 4, s.mem.readW (la (scr σ) (50 + r) k) 64 = Spec.Sha3.RC r

theorem rc_step {σ : State} (hp : PreW w16 σ) {s₀ : State} (he : EnvW w16 σ s₀) {r : Nat} (hr : r < 24) {s : State}
    (h : RcInvW w16 σ s₀ r s) :
    WP isa (.block [.movImm64 .rax (Spec.Sha3.RC r), .vop (.vmovq .xmm0 .rax),
      .vop (.vpbroadcastq .l256 .xmm0 .xmm0), Impl.Sha3.X86_64.X4.st .rbx (oRc / 32 + r) .xmm0]) s
      (RcInvW w16 σ s₀ (r + 1)) := by
  have hbx : s.gpr .rbx = scr σ := by rw [h.keep.gpr (by decide), he.rbx]
  refine wp_movi64 fun s₁ u₁ => wp_vmovq fun s₂ u₂ => wp_vbcast fun s₃ u₃ =>
    wp_vst (a := at' σ (32 * (50 + r))) (by rw [VG.Proof.Sha3.X86_64.ea_at, u₃.gpr, u₂.gpr, u₁.other _ (by decide), hbx]; rfl)
      (by rw [u₃.wr, u₂.wr, u₁.wr, h.keep.2.2, he.wr]; exact in_scr hp rfl (by bdd_omega))
      fun s₄ g₄ _ m₄ r₄ w₄ => VG.Proof.Sha3.X86_64.wp_nil ?_
  have hv : ∀ k < 4, q4 s₃ .xmm0 k = Spec.Sha3.RC r := fun k hk => by
    rw [u₃.val k hk, u₂.val 0 (by decide), ite_eq_left rfl, u₁.gpr]
  have hm : s₄.mem = s.mem.writeW (at' σ (32 * (50 + r))) (s₃.ymm .xmm0) := by rw [m₄, u₃.mem, u₂.mem, u₁.mem]
  refine ⟨⟨fun g hg => by rw [g₄, u₃.gpr, u₂.gpr, u₁.other g (by simpa using hg), h.keep.gpr hg],
      by rw [r₄, u₃.rd, u₂.rd, u₁.rd, h.keep.2.1], by rw [w₄, u₃.wr, u₂.wr, u₁.wr, h.keep.2.2]⟩, ?_,
    fun r' hr' k hk => ?_⟩
  · rw [hm]
    exact h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by simp only [oRc]; omega_using [])
      (by simp only [oRc]; omega_using [hr]) (by simp only [oRc]; omega_using []))
  · rw [hm]
    by_cases e : r' = r
    · subst e
      rw [la, ← Offset.add_add, readW_write256 _ _ _ hk, q4_ymm _ _ hk, hv k hk]
    · have e := readW_writeW_off s.mem (scr σ) (s₃.ymm .xmm0) (d := 32 * (50 + r') + 8 * k)
        (e := 32 * (50 + r)) (n := 8) (by bdd_omega) (by bdd_omega) (by bdd_omega)
      exact e.trans (h.rc r' (by bdd_omega) k hk)

theorem rcTable_eq : Impl.Sha3.X86_64.X4.rcTable .rbx (oRc / 32) = (List.range 24).flatMap fun r =>
    [.movImm64 .rax (Spec.Sha3.RC r), .vop (.vmovq .xmm0 .rax), .vop (.vpbroadcastq .l256 .xmm0 .xmm0),
      Impl.Sha3.X86_64.X4.st .rbx (oRc / 32 + r) .xmm0] := rfl

/-- The table of the round constants. -/
theorem rc_ok {σ : State} (hp : PreW w16 σ) {s₀ : State} (he : EnvW w16 σ s₀) :
    WP isa (.block (Impl.Sha3.X86_64.X4.rcTable .rbx (oRc / 32))) s₀ (RcInvW w16 σ s₀ 24) := by
  rw [rcTable_eq]
  exact wp_range_flatMap (M := isa) (RcInvW w16 σ s₀) (fun r s hr h => rc_step hp he hr h) 24 (Nat.le_refl _) s₀
    ⟨Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (by bdd_omega)⟩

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
  rc : ∀ r < 24, ∀ k < 4, s.mem.readW (la (scr σ) (50 + r) k) 64 = RC r
  lanes : Lanes4 s.mem (scr σ) fun k => iterF n (A0 (B σ k))
  buf : ∀ k < 4, ∀ p < 168 * n, s.mem (at' σ (oBuf + 504 * k + p)) = xofByte (B σ k) p

/-- `SqInvW` with 32-bit coefficients. -/
abbrev SqInv := SqInvW false

theorem lanes_A0 {σ : State} {m : Mem} (h : SB σ m (PF σ)) : Lanes4 m (scr σ) fun k => iterF 0 (A0 (B σ k)) :=
  lanes4_of_bytes fun k hk q hq => by
    rw [h k hk q hq, show iterF 0 (A0 (B σ k)) = A0 (B σ k) from rfl, byteOf_A0 (B_length σ k) hq, PF]

theorem la_tbl (σ : State) (r k : Nat) : la (at' σ 1600) r k = la (scr σ) (50 + r) k := by
  rw [la, la, at', Offset.add_add, show 1600 + (32 * r + 8 * k) = 32 * (50 + r) + 8 * k by omega_arith]

theorem sx800 : BitVec.signExtend 64 (BitVec.ofNat 32 oTmp) = BitVec.ofNat 64 800 := by decide
theorem sx1600 : BitVec.signExtend 64 (BitVec.ofNat 32 oRc) = BitVec.ofNat 64 1600 := by decide
theorem sx2368 : BitVec.signExtend 64 (BitVec.ofNat 32 oBuf) = BitVec.ofNat 64 2368 := by decide

theorem args_ok {σ s : State} (he : EnvW w16 σ s) :
    WP isa (.block permArgs) s fun s' => (s'.mem = s.mem ∧ s'.gpr .rdi = scr σ ∧ s'.gpr .rsi = at' σ 800 ∧
      s'.gpr .rdx = at' σ 1600 ∧ s'.gpr .rcx = at' σ 2368) ∧ Keep [.rdi, .rsi, .rdx, .rcx] s s' := by
  refine WP.keep _ ?_ (by decide)
  unfold permArgs
  xrun [he.rbx, sx800, sx1600, sx2368]

/-- The permutation's precondition, in the scratch space. -/
theorem pre4 {σ : State} (hp : PreW w16 σ) {s : State} (hrd : s.rd = σ.rd) (hwr : s.wr = σ.wr)
    (hrc : ∀ r < 24, ∀ k < 4, s.mem.readW (la (scr σ) (50 + r) k) 64 = RC r) :
    Pre4 s (scr σ) (at' σ 800) (at' σ 1600) :=
  ⟨fun i _ => in_scr hp hwr (a := 32 * i) (by omega_arith),
    fun i _ => by rw [at', Offset.add_add]; exact in_scr hp hwr (by omega_arith),
    fun r _ => by rw [at', Offset.add_add]; exact in_scr' hp hrd hwr (by omega_arith),
    Offset.base_disjoint _ (by omega_arith) (by omega_arith),
    Offset.base_disjoint _ (by omega_arith) (by omega_arith),
    Offset.disjoint _ (by omega_arith) (by omega_arith) (by omega_arith),
    fun r hr k hk => by rw [la_tbl]; exact hrc r hr k hk⟩

/-- A buffer byte, read through a frame of the states. -/
theorem buf_frame {σ : State} {m m' : Mem} {rs : List Region}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' σ oBuf, 2016⟩ r) (hf : Frame rs m m') {k p : Nat} (hk : k < 4)
    (hp' : p < 504) : m' (at' σ (oBuf + 504 * k + p)) = m (at' σ (oBuf + 504 * k + p)) := by
  have := hf.bytes (R := ⟨at' σ oBuf, 2016⟩) hd (by simp only; omega_arith) (i := 504 * k + p) (by simp only; omega_arith)
  simpa only [at', Offset.add_add, Nat.add_assoc] using this

end VG.Proof.MlKem.X86_64.S4
