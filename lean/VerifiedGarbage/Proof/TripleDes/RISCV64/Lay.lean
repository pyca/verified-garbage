module

public import VerifiedGarbage.Impl.TripleDes.RISCV64.Lay
public import VerifiedGarbage.Proof.Framework.RISCV64.Keep
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.TripleDes.Laid
import VerifiedGarbage.Proof.Framework.RISCV64.MRun
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.RISCV64.Bytes
import VerifiedGarbage.Proof.Framework.RISCV64.Loops
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.TripleDes.Schedule
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.RISCV64.Spill

/-!
# The schedules' copy on RISC-V, laid out for forward passes

`copyKeys_ok`: `copyKeys b off up` copies the 16 doublewords from `t2` on to
`off(b)` on, 8 bytes apart, up or down (`kpos`), writing only them;
`layCopy_ok`: `layCopy dec b off` leaves at `off(b)` the schedule at `a0`,
laid out for the direction `dec` (`Proof.TripleDes.laid`), writing only its
384 bytes and the temporaries `t0`–`t5`.
-/

@[expose] public section

namespace VG.Proof.TripleDes.RISCV64

open VG VG.RISCV64 VG.Impl.TripleDes.RISCV64
open VG.Impl.Words.RISCV64 (loadLE64)
open VG.RISCV64.Bytes (loadLE64_ok)
open VG.CallLay (inRegions_sub)

/-- The offset of key `j` of a copy from `off` on, up or down. -/
def kpos (off : Nat) (up : Bool) (j : Nat) : Nat := if up then off + 8 * j else off - 8 * j

/-- The lowest offset of a copy's 16 keys. -/
def klow (off : Nat) (up : Bool) : Nat := if up then off else off - 120

/-- The registers the copies write. -/
def layRegs : List Reg := [.t0, .t1, .t2, .t3, .t4, .t5]

/-- After `k` keys of `copyKeys` from `s₀`. -/
structure KeysInv (b : Reg) (off : Nat) (up : Bool) (S : Addr) (s₀ : State) (k : Nat) (s : State) :
    Prop where
  le : k < 16
  dst : s.gpr .t0 = s₀.gpr b + BitVec.ofNat 64 (kpos off up k)
  src : s.gpr .t2 = S + BitVec.ofNat 64 (8 * k)
  cnt : s.gpr .t4 = BitVec.ofNat 64 (16 - k)
  done : ∀ j < k, s.mem.readW (s₀.gpr b + BitVec.ofNat 64 (kpos off up j)) 64 =
    s₀.mem.readW (S + BitVec.ofNat 64 (8 * j)) 64
  frame : Frame [⟨s₀.gpr b + BitVec.ofNat 64 (klow off up), 128⟩] s₀.mem s.mem
  keep : Keep layRegs s₀ s

/-- What `copyKeys` leaves, from `s₀` after its first block. -/
structure KeysDone (b : Reg) (off : Nat) (up : Bool) (S : Addr) (s₀ : State) (s : State) : Prop where
  done : ∀ j < 16, s.mem.readW (s₀.gpr b + BitVec.ofNat 64 (kpos off up j)) 64 =
    s₀.mem.readW (S + BitVec.ofNat 64 (8 * j)) 64
  src : s.gpr .t2 = S + BitVec.ofNat 64 128
  frame : Frame [⟨s₀.gpr b + BitVec.ofNat 64 (klow off up), 128⟩] s₀.mem s.mem
  keep : Keep layRegs s₀ s

theorem kpos_succ (off : Nat) (up : Bool) (j : Nat) (hj : up = true ∨ 8 * (j + 1) ≤ off) (P : Addr) :
    P + BitVec.ofNat 64 (kpos off up j) + BitVec.ofInt 64 (if up then 8 else -8) =
      P + BitVec.ofNat 64 (kpos off up (j + 1)) := by
  cases up
  · have hj : 8 * (j + 1) ≤ off := by simpa using hj
    simp only [kpos, Bool.false_eq_true, ite_false]
    rw [show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 from rfl, ← BitVec.sub_eq_add_neg,
      Offset.add_ofNat_sub _ (by omega_using [hj])]
    exact congrArg (fun n => P + BitVec.ofNat 64 n) (by omega_using [hj])
  · simp only [kpos, ite_true]
    rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, Offset.add_ofNat_add_ofNat]
    exact congrArg (fun n => P + BitVec.ofNat 64 n) (by omega_using [])

theorem klow_sub (off : Nat) (up : Bool) (hlow : up ∨ 120 ≤ off) {j : Nat} (hj : j < 16) (P : Addr) :
    Region.Sub ⟨P + BitVec.ofNat 64 (kpos off up j), 8⟩ ⟨P + BitVec.ofNat 64 (klow off up), 128⟩ := by
  cases up
  · have : 120 ≤ off := by simpa using hlow
    exact Offset.sub P (by simp only [kpos, klow, Bool.false_eq_true, ite_false]; omega_using [this, hj])
      (by simp only [kpos, klow, Bool.false_eq_true, ite_false]; omega_using [this, hj])
  · exact Offset.sub P (by simp only [kpos, klow, ite_true]; omega_using [])
      (by simp only [kpos, klow, ite_true]; omega_using [hj])

theorem kpos_le (off : Nat) (up : Bool) {j : Nat} (hj : j < 16) : kpos off up j ≤ off + 120 := by
  cases up <;> simp only [kpos, Bool.false_eq_true, ite_false, ite_true] <;> omega_using [hj]

theorem kpos_al (off : Nat) (up : Bool) (hoff : off % 8 = 0) (j : Nat) : kpos off up j % 8 = 0 := by
  cases up <;> simp only [kpos, Bool.false_eq_true, ite_false, ite_true] <;> omega_using [hoff]

theorem kpos_inj (off : Nat) (up : Bool) (hlow : up ∨ 120 ≤ off) {i j : Nat} (hi : i < 16) (hj : j < 16)
    (h : i ≠ j) : kpos off up i + 8 ≤ kpos off up j ∨ kpos off up j + 8 ≤ kpos off up i := by
  cases up
  · have : 120 ≤ off := by simpa using hlow
    simp only [kpos, Bool.false_eq_true, ite_false]; omega_using [this, hi, hj, h]
  · simp only [kpos, ite_true]; omega_using [h]

theorem keysStep {b : Reg} (hb : b ∉ layRegs) {off : Nat} {up : Bool} (ho : off < 2048)
    (hlow : up ∨ 120 ≤ off) {S : Addr} {s₀ : State}
    (hal : (s₀.gpr b).toNat % 8 = 0) (hoff : off % 8 = 0)
    (hw : InRegions s₀.wr (s₀.gpr b + BitVec.ofNat 64 (klow off up)) 128)
    (hr : InRegions (s₀.rd ++ s₀.wr) S 128)
    (hsep : Region.Disjoint ⟨S, 128⟩ ⟨s₀.gpr b + BitVec.ofNat 64 (klow off up), 128⟩)
    {k : Nat} {t : State} (I : KeysInv b off up S s₀ k t) :
    WP isa (.block (loadLE64 .t1 .t3 .t5 .t2 0 ++
      ([.store .d .t1 .t0 0, .addi .t2 .t2 8, .addi .t0 .t0 (if up then 8 else -8), .addi .t4 .t4 (-1)] :
        List Instr)))
      t fun u =>
        (isa.eval (.nonzero .t4) u = some false ∧ KeysDone b off up S s₀ u) ∨
        (isa.eval (.nonzero .t4) u = some true ∧ k + 1 < 16 ∧ KeysInv b off up S s₀ (k + 1) u) := by
  have hk := I.le
  have hbt : ∀ r ∈ layRegs, b ≠ r := fun r hr e => hb (e ▸ hr)
  have gb : t.gpr b = s₀.gpr b := I.keep.gpr hb
  have hrd : t.rd = s₀.rd := I.keep.2.1
  have hwr : t.wr = s₀.wr := I.keep.2.2
  -- the source word, unchanged
  have hsrc : Region.Sub ⟨S + BitVec.ofNat 64 (8 * k), 8⟩ ⟨S, 128⟩ := Offset.sub_base S (by omega_using [hk])
  have hsrcR : InRegions (t.rd ++ t.wr) (S + BitVec.ofNat 64 (8 * k)) 8 := by
    rw [hrd, hwr]; exact inRegions_sub hr (by omega_using [hk]) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (loadLE64_ok (d := .t1) (tmp := .t3) (hi := .t5) (n := .t2) (off := 0) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [I.src, BitVec.add_zero, hrd, hwr]; exact inRegions_sub hr (by omega_using [hk]) (by decide))
    (by rw [I.src, Offset.add_add, hrd, hwr]; exact inRegions_sub hr (by omega_using [hk]) (by decide)))
    fun t₁ ⟨v₁, g₁, m₁, rd₁, wr₁, _⟩ => ?_
  have hA : t₁.gpr .t0 + BitVec.ofNat 64 0 = s₀.gpr b + BitVec.ofNat 64 (kpos off up k) := by
    rw [BitVec.add_zero, g₁ _ (by decide) (by decide) (by decide), I.dst]
  have hkl : klow off up ≤ kpos off up k ∧ kpos off up k + 8 ≤ klow off up + 128 := by
    rcases up
    · have : 120 ≤ off := by simpa using hlow
      simp only [kpos, klow, Bool.false_eq_true, ite_false]; omega_using [this, hk]
    · simp only [kpos, klow, ite_true]; omega_using [hk]
  have hcon : (⟨s₀.gpr b + BitVec.ofNat 64 (klow off up), 128⟩ : Region).Contains
      (s₀.gpr b + BitVec.ofNat 64 (kpos off up k)) 8 :=
    Offset.contains _ hkl.1 hkl.2 (by have := kpos_le off up hk; rcases up <;>
      simp only [klow, Bool.false_eq_true, ite_false, ite_true] <;> omega_using [ho])
  have halA : (t₁.gpr .t0 + BitVec.ofNat 64 0).toNat % 8 = 0 := by
    rw [hA]; exact Spill.al8 hal (kpos_al off up hoff k)
  have hinA : InRegions t₁.wr (t₁.gpr .t0 + BitVec.ofNat 64 0) 8 := by
    rw [hA, wr₁, hwr]
    have h := inRegions_sub hw (off := kpos off up k - klow off up) (l := 8) (by omega_using [hkl]) (by decide)
    rwa [Offset.add_add_eq (c := kpos off up k) _ (by omega_using [hkl])] at h
  let u₁ : State := { t₁ with mem := t₁.mem.writeW (t₁.gpr .t0 + BitVec.ofNat 64 0) (t₁.gpr .t1) }
  let u₂ := u₁.write .t2 (u₁.gpr .t2 + BitVec.ofInt 64 8)
  let u₃ := u₂.write .t0 (u₂.gpr .t0 + BitVec.ofInt 64 (if up then 8 else -8))
  let u := u₃.write .t4 (u₃.gpr .t4 + BitVec.ofInt 64 (-1))
  refine WP.of_runBlock ⟨u, by
    rw [runBlock_cons, exec_store_d (by decide) halA hinA, runStep_some, runBlock_cons,
      exec_addi (by decide), runStep_some, runBlock_cons, exec_addi (by cases up <;> decide),
      runStep_some, runBlock_cons, exec_addi (by decide), runStep_some, runBlock_nil], ?_⟩
  have ut0 : u.gpr .t0 = t₁.gpr .t0 + BitVec.ofInt 64 (if up then 8 else -8) := by
    simp only [u, u₃, u₂, u₁, RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false]
  have ut2 : u.gpr .t2 = t₁.gpr .t2 + BitVec.ofInt 64 8 := by
    simp only [u, u₃, u₂, u₁, RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false]
  have ut4 : u.gpr .t4 = t₁.gpr .t4 + BitVec.ofInt 64 (-1) := by
    simp only [u, u₃, u₂, u₁, RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false]
  have ug : ∀ r, r ∉ layRegs → u.gpr r = t.gpr r := fun r hr => by
    have h : r ≠ .t0 ∧ r ≠ .t1 ∧ r ≠ .t2 ∧ r ≠ .t3 ∧ r ≠ .t4 ∧ r ≠ .t5 := by
      simp only [layRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hr
    simp only [u, u₃, u₂, u₁, RegUpd.gpr_write, h.1, h.2.2.1, h.2.2.2.2.1, ite_false]
    exact g₁ r h.2.1 h.2.2.2.1 h.2.2.2.2.2
  have um : u.mem = t.mem.writeW (s₀.gpr b + BitVec.ofNat 64 (kpos off up k)) (t.mem.readW (S + BitVec.ofNat 64 (8 * k)) 64) := by
    show t₁.mem.writeW _ _ = _
    rw [hA, m₁, v₁, I.src, BitVec.add_zero]
  have urd : u.rd = s₀.rd := by rw [← hrd, ← rd₁]; rfl
  have uwr : u.wr = s₀.wr := by rw [← hwr, ← wr₁]; rfl
  -- the source word in `t` is `s₀`'s
  have hdis : Region.Disjoint ⟨S + BitVec.ofNat 64 (8 * k), 8⟩ ⟨s₀.gpr b + BitVec.ofNat 64 (klow off up), 128⟩ := hsep.sub_left hsrc
  have hval : t.mem.readW (S + BitVec.ofNat 64 (8 * k)) 64 = s₀.mem.readW (S + BitVec.ofNat 64 (8 * k)) 64 :=
    I.frame.readW (Region.contains_self _ 8) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hdis) (by decide)
  have hframe : Frame [⟨s₀.gpr b + BitVec.ofNat 64 (klow off up), 128⟩] s₀.mem u.mem := by
    rw [um]; exact I.frame.writeW (List.mem_singleton_self _) _ hcon
  have hdone : ∀ j < k + 1, u.mem.readW (s₀.gpr b + BitVec.ofNat 64 (kpos off up j)) 64 =
      s₀.mem.readW (S + BitVec.ofNat 64 (8 * j)) 64 := by
    intro j hj
    rw [um]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Mem.readW_writeW_sep (Offset.sep _ (kpos_inj off up hlow (by omega_using [hj, hk]) hk (by omega_using [hj]))
          (by have := kpos_le off up (j := j) (by omega_using [hj, hk]); omega_using [this, ho])
          (by have := kpos_le off up hk; omega_using [this, ho])) (by decide)]
      exact I.done j hj
    · rw [Mem.readW_writeW_self64, hval]
  have hcnt' : u.gpr .t4 = BitVec.ofNat 64 (16 - (k + 1)) := by
    rw [ut4, g₁ _ (by decide) (by decide) (by decide), I.cnt]
    exact (by decide : ∀ k < 16, BitVec.ofNat 64 (16 - k) + BitVec.ofInt 64 (-1) =
      BitVec.ofNat 64 (16 - (k + 1))) k hk
  have hsrc' : u.gpr .t2 = S + BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [ut2, g₁ _ (by decide) (by decide) (by decide), I.src, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl,
      Offset.add_add_eq (c := 8 * (k + 1)) _ (by omega_using [])]
  have hkeep : Keep layRegs s₀ u := ⟨fun r hr => (ug r hr).trans (I.keep.gpr hr), urd, uwr⟩
  rw [Steps.eval_nonzero_ofNat _ _ (by omega_using []) hcnt']
  by_cases e : k + 1 = 16
  · exact .inl ⟨by simp [e], fun j hj => hdone j (by omega_using [hj, e]), by rw [hsrc', e], hframe, hkeep⟩
  · refine .inr ⟨by simp; omega_using [hk, e], by omega_using [hk, e],
      ⟨by omega_using [hk, e], ?_, hsrc', hcnt', hdone, hframe, hkeep⟩⟩
    rw [ut0, g₁ _ (by decide) (by decide) (by decide), I.dst]
    exact kpos_succ off up k (by rcases hlow with h | h; exact .inl h; exact .inr (by omega_using [h, hk, e])) _

theorem copyKeys_ok {b : Reg} (hb : b ∉ layRegs) {off : Nat} {up : Bool} (ho : off < 2048)
    (hlow : up ∨ 120 ≤ off) (s : State) {S : Addr} (hS : s.gpr .t2 = S)
    (hal : (s.gpr b).toNat % 8 = 0) (hoff : off % 8 = 0)
    (hw : InRegions s.wr (s.gpr b + BitVec.ofNat 64 (klow off up)) 128)
    (hr : InRegions (s.rd ++ s.wr) S 128)
    (hsep : Region.Disjoint ⟨S, 128⟩ ⟨s.gpr b + BitVec.ofNat 64 (klow off up), 128⟩) :
    WP isa (copyKeys b off up) s fun t =>
      (∀ j < 16, t.mem.readW (s.gpr b + BitVec.ofNat 64 (kpos off up j)) 64 =
        s.mem.readW (S + BitVec.ofNat 64 (8 * j)) 64) ∧
      t.gpr .t2 = S + BitVec.ofNat 64 128 ∧
      Frame [⟨s.gpr b + BitVec.ofNat 64 (klow off up), 128⟩] s.mem t.mem ∧ Keep layRegs s t := by
  have hb0 : b ≠ .t0 := fun e => hb (e ▸ by decide)
  have hb4 : b ≠ .t4 := fun e => hb (e ▸ by decide)
  unfold copyKeys
  apply WP.seq
  let s₀ := (s.write .t0 (s.gpr b + BitVec.ofInt 64 (off : Int))).write .t4 (BitVec.ofInt 64 16)
  refine WP.of_runBlock ⟨s₀, by
    rw [runBlock_cons, exec_addi (by unfold imm12; omega_using [ho]), runStep_some, runBlock_cons,
      exec_li (by decide), runStep_some, runBlock_nil], ?_⟩
  have g₀ : ∀ r, r ≠ .t0 → r ≠ .t4 → s₀.gpr r = s.gpr r := fun r h0 h4 => by
    simp only [s₀, RegUpd.gpr_write, h0, h4, ite_false]
  have gb : s₀.gpr b = s.gpr b := g₀ b hb0 hb4
  have k₀ : Keep layRegs s s₀ := ⟨fun r hr => g₀ r (fun e => hr (e ▸ by decide)) (fun e => hr (e ▸ by decide)),
    rfl, rfl⟩
  have I₀ : KeysInv b off up S s₀ 0 s₀ := by
    refine ⟨by decide, ?_, ?_, ?_, fun j hj => absurd hj (by omega_using []), Frame.refl _ _, Keep.refl _ _⟩
    · rw [gb]
      have e : s₀.gpr .t0 = s.gpr b + BitVec.ofNat 64 off := by
        simp only [s₀, RegUpd.gpr_write, reduceCtorEq, ite_true, ite_false, BitVec.ofInt_natCast]
      rw [e]; cases up <;> simp [kpos]
    · rw [g₀ _ (by decide) (by decide), hS]; simp
    · simp only [s₀, RegUpd.gpr_write, ite_true]; rfl
  refine WP.loop (M := isa) (fun n t => ∃ k, n = 16 - k ∧ KeysInv b off up S s₀ k t) ?_ 16 s₀ ⟨0, rfl, I₀⟩
  rintro n t ⟨k, rfl, I⟩
  refine WP.mono (keysStep (s₀ := s₀) hb ho hlow (by rw [gb]; exact hal) hoff
    (by rw [gb]; exact hw) hr (by rw [gb]; exact hsep) I) fun u hu => ?_
  rcases hu with ⟨ev, D⟩ | ⟨ev, hk1, J⟩
  · refine .inl ⟨ev, fun j hj => ?_, D.src, by rw [← gb]; exact D.frame, (k₀.trans D.keep).mono (by simp)⟩
    rw [← gb]; exact D.done j hj
  · exact .inr ⟨ev, 16 - (k + 1), by omega_using [hk1], k + 1, rfl, J⟩

/-! ## The three copies -/

/-- Copy `c`'s first offset from the copy's start, and whether it goes up. -/
def layOc (dec : Bool) (c : Nat) : Nat :=
  if dec then (if c = 0 then 376 else if c = 1 then 128 else 120)
  else (if c = 0 then 0 else if c = 1 then 248 else 256)

def layUp (dec : Bool) (c : Nat) : Bool := if dec then c = 1 else c ≠ 1

/-- The 128 bytes that copy `c` writes are the copy's `layReg dec c`-th. -/
def layReg (dec : Bool) (c : Nat) : Nat := if dec then 2 - c else c

theorem layCopy_eq (dec : Bool) (b : Reg) (off : Nat) :
    layCopy dec b off = .seq (.block [.addi .t2 .a0 0])
      (.seq (copyKeys b (off + layOc dec 0) (layUp dec 0)) (.seq (copyKeys b (off + layOc dec 1) (layUp dec 1))
        (copyKeys b (off + layOc dec 2) (layUp dec 2)))) := by
  cases dec <;> rfl

theorem layUp_low : ∀ dec : Bool, ∀ c < 3, layUp dec c = true ∨ 120 ≤ layOc dec c := by decide

theorem layOc_le : ∀ dec : Bool, ∀ c < 3, layOc dec c ≤ 376 := by decide

theorem layOc_al : ∀ dec : Bool, ∀ c < 3, layOc dec c % 8 = 0 := by decide

theorem layReg_lt : ∀ dec : Bool, ∀ c < 3, layReg dec c < 3 := by decide

theorem layReg_inj : ∀ dec : Bool, ∀ c < 3, ∀ c' < 3, c ≠ c' → layReg dec c ≠ layReg dec c' := by decide

theorem klow_lay (dec : Bool) (off : Nat) {c : Nat} (hc : c < 3) :
    klow (off + layOc dec c) (layUp dec c) = off + 128 * layReg dec c := by
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega_using [hc]
  all_goals cases dec <;> simp [klow, layOc, layUp, layReg] <;> omega_using []

/-- The offset of key `j` of copy `c` from the copy's start, off-free. -/
def layPos (dec : Bool) (c j : Nat) : Nat := if layUp dec c then layOc dec c + 8 * j else layOc dec c - 8 * j

theorem kpos_lay (dec : Bool) (off : Nat) {c j : Nat} (hc : c < 3) (hj : j < 16) :
    kpos (off + layOc dec c) (layUp dec c) j = off + layPos dec c j := by
  have h := layUp_low dec c hc
  unfold kpos layPos
  split
  · omega_using []
  · have : 120 ≤ layOc dec c := by simpa [*] using h
    omega_using [this, hj]

theorem layPos_laid : ∀ dec : Bool, ∀ i < 48,
    laidIdx dec i / 16 < 3 ∧ layPos dec (laidIdx dec i / 16) (laidIdx dec i % 16) = 8 * i := by
  decide

/-- What the copy leaves of word `j` of component `c` of the schedule at `A`. -/
def LayWord (dec : Bool) (B : Addr) (off : Nat) (A : Addr) (m m' : Mem) (c : Nat) : Prop :=
  ∀ j < 16, m'.readW (B + BitVec.ofNat 64 (off + layPos dec c j)) 64 = m.readW (A + BitVec.ofNat 64 (8 * (16 * c + j))) 64

theorem layCopy_ok (dec : Bool) {b : Reg} (hb : b ∉ layRegs) {off : Nat} (ho : off + 376 < 2048)
    (hoff : off % 8 = 0) (s : State) (hal : (s.gpr b).toNat % 8 = 0)
    (hP : (s.gpr b).toNat + off + 384 ≤ 2 ^ 64)
    (hw : InRegions s.wr (s.gpr b + BitVec.ofNat 64 off) 384)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .a0) 384)
    (hsep : Region.Disjoint ⟨s.gpr .a0, 384⟩ ⟨s.gpr b + BitVec.ofNat 64 off, 384⟩) :
    WP isa (layCopy dec b off) s fun t =>
      Spec.TripleDes.scheduleAt t.mem (s.gpr b + BitVec.ofNat 64 off) =
        laid dec (Spec.TripleDes.scheduleAt s.mem (s.gpr .a0)) ∧
      Frame [⟨s.gpr b + BitVec.ofNat 64 off, 384⟩] s.mem t.mem ∧ Keep layRegs s t := by
  generalize hBdef : s.gpr b = B at hal hP hw hsep ⊢
  generalize hAdef : s.gpr .a0 = A at hr hsep ⊢
  let Rg : Nat → Region := fun r => ⟨B + BitVec.ofNat 64 (off + 128 * r), 128⟩
  have hRg : ∀ r < 3, Region.Sub (Rg r) ⟨B + BitVec.ofNat 64 off, 384⟩ := fun r hr =>
    Offset.sub _ (by omega_using []) (by omega_using [hr])
  have hRdis : ∀ r < 3, ∀ r' < 3, r ≠ r' → (Rg r).Disjoint (Rg r') := fun r hr r' hr' h =>
    Offset.disjoint _ (by omega_using [h]) (by omega_using [hr, hP]) (by omega_using [hr', hP])
  have hSrc : ∀ c < 3, Region.Sub ⟨A + BitVec.ofNat 64 (128 * c), 128⟩ ⟨A, 384⟩ := fun c hc =>
    Offset.sub_base _ (by omega_using [hc])
  -- one copy, from any state that keeps `b`, `rd`, `wr` and the source
  have step : ∀ c < 3, ∀ u : State, u.gpr b = B → u.rd = s.rd → u.wr = s.wr →
      u.gpr .t2 = A + BitVec.ofNat 64 (128 * c) →
      (∀ i < 384, u.mem (A + BitVec.ofNat 64 i) = s.mem (A + BitVec.ofNat 64 i)) →
      WP isa (copyKeys b (off + layOc dec c) (layUp dec c)) u fun v =>
        LayWord dec B off A s.mem v.mem c ∧ v.gpr .t2 = A + BitVec.ofNat 64 (128 * (c + 1)) ∧
        Frame [Rg (layReg dec c)] u.mem v.mem ∧ Keep layRegs u v := by
    intro c hc u hub hurd huwr hut2 husrc
    have hlo := klow_lay dec off hc
    refine WP.mono (copyKeys_ok (off := off + layOc dec c) hb (by have := layOc_le dec c hc; omega_using [this, ho])
      (by rcases layUp_low dec c hc with h | h; exact .inl h; exact .inr (by omega_using [h])) u hut2
      (by rw [hub]; exact hal) (by have := layOc_al dec c hc; omega_using [this, hoff])
      (by rw [hub, huwr, hlo]
          have h := inRegions_sub hw (off := 128 * layReg dec c) (l := 128)
            (by have := layReg_lt dec c hc; omega_using [this]) (by decide)
          rwa [Offset.add_add] at h)
      (by rw [hurd, huwr]; exact inRegions_sub hr (by omega_using [hc]) (by decide))
      (by rw [hub, hlo]
          exact (hsep.sub_left (hSrc c hc)).sub_right (hRg _ (layReg_lt dec c hc))))
      fun v ⟨hd, ht2, hf, hk⟩ => ⟨fun j hj => ?_, ?_, by rw [hub, hlo] at hf; exact hf, hk⟩
    · rw [← kpos_lay dec off hc hj, ← hub, hd j hj, Offset.add_add_eq (c := 8 * (16 * c + j)) _ (by omega_using [])]
      have hsub : Region.Sub ⟨A + BitVec.ofNat 64 (8 * (16 * c + j)), 8⟩ ⟨A, 384⟩ :=
        Offset.sub_base _ (by omega_using [hc, hj])
      exact Mem.readW_congr fun i hi => by
        rw [Offset.add_add]
        exact husrc _ (by omega_using [hc, hj, hi])
    · rw [ht2, Offset.add_add_eq (c := 128 * (c + 1)) _ (by omega_using [])]
  have hword : ∀ c < 3, ∀ j < 16,
      Region.Sub ⟨B + BitVec.ofNat 64 (off + layPos dec c j), 8⟩ (Rg (layReg dec c)) := by
    intro c hc j hj
    have h := klow_sub (off + layOc dec c) (layUp dec c)
      (by rcases layUp_low dec c hc with h | h; exact .inl h; exact .inr (by omega_using [h])) hj B
    rwa [kpos_lay dec off hc hj, klow_lay dec off hc] at h
  have keepW : ∀ {m m' : Mem} {c c' : Nat}, c < 3 → c' < 3 → c ≠ c' →
      Frame [Rg (layReg dec c')] m m' → LayWord dec B off A s.mem m c → LayWord dec B off A s.mem m' c :=
    fun hc hc' hne hf hw j hj => by
      rw [← hw j hj]
      exact hf.readW (Region.contains_self _ 8) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hRdis _ (layReg_lt dec _ hc) _ (layReg_lt dec _ hc') (layReg_inj dec _ hc _ hc' hne)).sub_left
          (hword _ hc j hj)) (by decide)
  have srcKeep : ∀ {m m' : Mem} {c' : Nat}, c' < 3 → Frame [Rg (layReg dec c')] m m' →
      (∀ i < 384, m (A + BitVec.ofNat 64 i) = s.mem (A + BitVec.ofNat 64 i)) →
      ∀ i < 384, m' (A + BitVec.ofNat 64 i) = s.mem (A + BitVec.ofNat 64 i) :=
    fun hc' hf hm i hi => by
      rw [← hm i hi]
      exact hf.bytes (R := ⟨A, 384⟩) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hsep.sub_right (hRg _ (layReg_lt dec _ hc'))) (by show 384 ≤ 2 ^ 64; decide) hi
  rw [layCopy_eq]
  apply WP.seq
  let s₁ := s.write .t2 (s.gpr .a0 + BitVec.ofInt 64 0)
  refine WP.of_runBlock ⟨s₁, by rw [runBlock_cons, exec_addi (by decide), runStep_some, runBlock_nil], ?_⟩
  have hb₁ : s₁.gpr b = B := by
    rw [RegUpd.gpr_write_of_ne _ _ (fun e => hb (by subst e; decide))]; exact hBdef
  have ht₁ : s₁.gpr .t2 = A + BitVec.ofNat 64 (128 * 0) := by
    simp only [s₁, RegUpd.gpr_write, ite_true, hAdef]; rfl
  have k₀ : Keep layRegs s s₁ :=
    ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ (fun e => hr (by subst e; decide)), rfl, rfl⟩
  apply WP.seq
  refine WP.mono (step 0 (by decide) s₁ hb₁ rfl rfl ht₁ (fun i _ => rfl)) fun t₁ ⟨w₁, ht₁', f₁, k₁⟩ => ?_
  apply WP.seq
  refine WP.mono (step 1 (by decide) t₁ ((k₁.gpr hb).trans hb₁) k₁.2.1 k₁.2.2 ht₁'
    (srcKeep (by decide) f₁ fun i _ => rfl)) fun t₂ ⟨w₂, ht₂', f₂, k₂⟩ => ?_
  refine WP.mono (step 2 (by decide) t₂ ((k₂.gpr hb).trans ((k₁.gpr hb).trans hb₁)) (k₂.2.1.trans k₁.2.1)
    (k₂.2.2.trans k₁.2.2) ht₂' (srcKeep (by decide) f₂ (srcKeep (by decide) f₁ fun i _ => rfl)))
    fun t₃ ⟨w₃, _, f₃, k₃⟩ => ?_
  have W : ∀ c < 3, LayWord dec B off A s.mem t₃.mem c := by
    intro c hc
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega_using [hc]
    · exact keepW (by decide) (by decide) (by decide) f₃ (keepW (by decide) (by decide) (by decide) f₂ w₁)
    · exact keepW (by decide) (by decide) (by decide) f₃ w₂
    · exact w₃
  refine ⟨?_, ?_, ((k₀.trans (k₁.trans (k₂.trans k₃))).mono (by simp))⟩
  · apply Vector.ext
    intro i hi
    obtain ⟨hc, hpos⟩ := layPos_laid dec i hi
    have hL : laidIdx dec i < 48 := by omega_using [hc]
    rw [VG.Proof.TripleDes.scheduleAt_readW _ _ i hi]
    simp only [laid, Vector.getElem_ofFn]
    rw [VG.Proof.TripleDes.vector_getD _ _ hL, VG.Proof.TripleDes.scheduleAt_readW _ _ _ hL, Offset.add_add,
      ← hpos, W _ hc _ (Nat.mod_lt _ (by decide)), show 16 * (laidIdx dec i / 16) + laidIdx dec i % 16 = laidIdx dec i by
        omega_using []]
  · have fs : ∀ {m m' : Mem} {c : Nat}, c < 3 → Frame [Rg (layReg dec c)] m m' →
        Frame [⟨B + BitVec.ofNat 64 off, 384⟩] m m' := fun hc hf =>
      hf.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, hRg _ (layReg_lt dec _ hc)⟩
    exact (fs (by decide) f₁).trans ((fs (by decide) f₂).trans (fs (by decide) f₃))

end VG.Proof.TripleDes.RISCV64
