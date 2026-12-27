module

public import VerifiedGarbage.Proof.Sm4.Scratch
public import VerifiedGarbage.Impl.StackScratch.RISCV64
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.Proof.Framework.RISCV64.KeepFp
import VerifiedGarbage.Proof.Framework.RISCV64.StackScratch
import VerifiedGarbage.Proof.Framework.RISCV64.Keep
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Sm4.RISCV64.Lit
public import VerifiedGarbage.Proof.Sm4.RISCV64.Ecb
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Sm4.Scratch
meta import VerifiedGarbage.Impl.StackScratch.RISCV64
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.TCB.RISCV64.Target
meta import VerifiedGarbage.Proof.Framework.RISCV64.StackScratch
meta import VerifiedGarbage.Proof.Framework.RISCV64.Keep
meta import VerifiedGarbage.Proof.Framework.RISCV64.Exec
meta import VerifiedGarbage.Proof.Sm4.RISCV64.Lit
meta import VerifiedGarbage.Proof.Sm4.RISCV64.Ecb
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RegSet
public import VerifiedGarbage.Impl.Sm4.RISCV64.ExpandKey
public import VerifiedGarbage.Proof.Framework.WriteBytes
public import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Sm4.Common
import VerifiedGarbage.Proof.Sm4.Layout
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Sm4.RISCV64.LayersLit
import VerifiedGarbage.Proof.Sm4.Planes
public import VerifiedGarbage.Proof.Sm4.RISCV64.Round
import VerifiedGarbage.Proof.Framework.RISCV64.Spill
import VerifiedGarbage.Proof.Framework.RISCV64.Bytes
import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad64
meta import VerifiedGarbage.Impl.Sm4.RISCV64.ExpandKey
meta import VerifiedGarbage.Proof.Framework.WriteBytes
meta import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad
meta import VerifiedGarbage.Proof.Framework.Interleave
meta import VerifiedGarbage.Proof.Sm4.Common
meta import VerifiedGarbage.Proof.Sm4.Layout
meta import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Sm4.RISCV64.LayersLit
meta import VerifiedGarbage.Proof.Sm4.Planes
meta import VerifiedGarbage.Proof.Sm4.RISCV64.Round
meta import VerifiedGarbage.Proof.Framework.RISCV64.Spill
meta import VerifiedGarbage.Proof.Framework.RISCV64.Bytes
meta import VerifiedGarbage.Proof.Framework.RISCV64.ByteLoad64

/-! ### `Sm4.RISCV64.KeyEk`, which only this module used -/

section

/-! ### `Sm4.RISCV64.KeyInit`, which only this module used -/

section

/-!
# The start of the SM4 key schedule on RISCV64

As on PPC64LE (`Proof/Sm4/PPC64LE/KeyVerified.lean`): the planes of `CK`
stored as constants (through a pointer to the table, beyond
an offset's reach from `a5`), and `MK ⊕ FK` stored to the sixteen blocks of
the tail buffer (`loadHalf_ok`, the key read a byte at a time), whose
words, bitsliced, are the key schedule's initial state `keyInit`.
-/

@[expose] public section

namespace VG.Proof.Sm4.RISCV64

open VG VG.RISCV64 VG.RISCV64.Straight VG.Impl.Sm4.RISCV64
open VG.Impl.Aes.RISCV64 (q m sb t0 t1 t2 movR ldS stS xorR)
open VG.Impl.Words.RISCV64 (li64 loadLE64)
open VG.Impl.Sm4 (planeOf fkWord)

/-! ## Stores of a register -/

/-- `sd r, 8 k(sb)` for each `k` of `ks`. -/
theorem storeAll_ok (r : Reg) : ∀ (ks : List Nat) {s : State} {b : Addr}, s.gpr sb = b →
    (⟨b, 8 * slots⟩ : Region) ∈ s.wr → b.toNat % 8 = 0 → (∀ k ∈ ks, k < tableSlot) →
    ∃ s', runBlock isa (ks.map fun k => stS k r) s = some s' ∧ (∀ k ∈ ks, slotW s' k = s.gpr r) ∧
      (∀ k < slots, k ∉ ks → slotW s' k = slotW s k) ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      Frame [⟨b, 8 * slots⟩] s.mem s'.mem
  | [], s, _, _, _, _, _ => ⟨s, rfl, by simp, fun _ _ _ => rfl, rfl, rfl, rfl, Frame.refl _ _⟩
  | k :: ks, s, b, hb, hw, hal, hk => by
    have hk0 : k < tableSlot := hk k List.mem_cons_self
    rw [tableSlot_eq] at hk0
    have e₁ := stS_ok s r (k := k) (by omega_using [hk0]) (by rw [hb]; exact hal) ⟨_, hw, by
      rw [hb]; exact VG.Offset.contains_base b (by rw [slots_eq]; omega_using [hk0]) (by omega_using [hk0])⟩
    let s₁ : State := { s with mem := s.mem.writeW (wordAddr (s.gpr sb) k) (s.gpr r) }
    obtain ⟨s', e', v', o', g', rd', wr', f'⟩ := storeAll_ok r ks (s := s₁) hb hw hal
      fun k h => hk k (List.mem_cons_of_mem _ h)
    have hslot : ∀ j < slots, slotW s₁ j = if j = k then s.gpr r else slotW s j := fun j hj => by
      simp only [slotW, s₁]
      exact readW_slot_write _ hj (by rw [slots_eq]; omega_using [hk0])
    refine ⟨s', by rw [List.map_cons, show (stS k r :: ks.map fun k => stS k r) = [stS k r] ++ ks.map fun k => stS k r
        from rfl, Interleave.runBlock_append, e₁, Option.bind_some]; exact e', fun j hj => ?_, fun j hj hn => ?_,
      by rw [g'], by rw [rd'], by rw [wr'], ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hj'
      · by_cases hin : j ∈ ks
        · rw [v' j hin]
        · rw [o' j (by rw [slots_eq]; omega_using [hk0]) hin, hslot j (by rw [slots_eq]; omega_using [hk0]), ite_eq_left rfl]
      · rw [v' j hj']
    · simp only [List.mem_cons, not_or] at hn
      rw [o' j hj hn.2, hslot j hj, ite_eq_right hn.1]
    · refine Frame.trans (fun x hx => ?_) f'
      simp only [s₁, Mem.writeW, Mem.write, wordAddr, hb]
      exact ite_eq_right fun h => hx _ (List.mem_singleton_self _) (VG.Offset.sub_base b
        (show 8 * k + 8 ≤ 8 * slots by rw [slots_eq]; omega_using [hk0]) _ (by simp only [Region.Contains]; omega_using [h]))

/-! ## `MK ⊕ FK` -/

/-- `t0 := ` the key's 64-bit word `h` (little-endian, through `t2` and
`t3`) `⊕ FK`, through `t1`. -/
theorem keyWord_ok (s : State) (h : Nat) (hh : h < 2)
    (hr : ∀ i < 2, InRegions (s.rd ++ s.wr) (s.gpr .a0 + BitVec.ofNat 64 (8 * h + 4 * i)) 4) :
    ∃ s', runBlock isa (loadLE64 t0 t2 (m 1) .a0 (8 * h) ++ li64 t1 t2 (fkWord h) ++
        ([xorR t0 t0 t1] : List Instr)) s = some s' ∧
      s'.gpr t0 = s.mem.readW (s.gpr .a0 + BitVec.ofNat 64 (8 * h)) 64 ^^^ fkWord h ∧
      (∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ m 1 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨s₁, e₁, v₁, o₁, m₁, rd₁, wr₁, -⟩ := Interleave.runBlock_of_WP (Bytes.loadLE64_ok (s := s)
    (d := t0) (tmp := t2) (hi := m 1) (n := .a0) (off := 8 * h) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega_using [hh])
    (by have := hr 0 (by decide); simpa using this) (by have := hr 1 (by decide); simpa using this))
  obtain ⟨s₂, e₂, h₂⟩ := Interleave.runBlock_of_WP (ByteLoad.li64_ok (s := s₁) (d := t1) (tmp := t2)
    (by decide) (fkWord h))
  subst h₂
  let s₂ := (s₁.write t2 (sext32 ((fkWord h).setWidth 32))).write t1 (fkWord h)
  let s₃ := s₂.write t0 (s₂.gpr t0 ^^^ s₂.gpr t1)
  have e₃ : runBlock isa [xorR t0 t0 t1] s₂ = some s₃ := by
    simp only [xorR, runBlock_cons, exec_logic, runStep_some, runBlock_nil, s₃]
  have g₂ : ∀ r, r ≠ t1 → r ≠ t2 → s₂.gpr r = s₁.gpr r := fun r h1 h2 => by
    rw [RegUpd.gpr_write_of_ne _ _ h1, RegUpd.gpr_write_of_ne _ _ h2]
  refine ⟨s₃, ?_, ?_, fun r h0 h1 h2 h3 => ?_, m₁, rd₁, wr₁⟩
  · rw [Interleave.runBlock_append, Interleave.runBlock_append, e₁, Option.bind_some, e₂, Option.bind_some, e₃]
  · rw [RegUpd.gpr_write_self, g₂ _ (by decide) (by decide), v₁, RegUpd.gpr_write_self]
  · rw [RegUpd.gpr_write_of_ne _ _ h0, g₂ r h1 h2, o₁ r h0 h2 h3]

theorem tailAt_lt {b h : Nat} (hb : b < 16) (hh : h < 2) : tailAt b h < tableSlot := by
  simp only [tailAt, tailSlot_eq, tableSlot_eq]; omega_using [hb, hh]

/-- Half `h` of the key, XOR `FK`, to the sixteen blocks. -/
theorem loadHalf_ok {s : State} {b : Addr} (h : Nat) (hh : h < 2) (hb : s.gpr sb = b)
    (hw : (⟨b, 8 * slots⟩ : Region) ∈ s.wr) (hal : b.toNat % 8 = 0)
    (hr : ∀ i < 2, InRegions (s.rd ++ s.wr) (s.gpr .a0 + BitVec.ofNat 64 (8 * h + 4 * i)) 4) :
    ∃ s', runBlock isa (loadHalf h) s = some s' ∧
      (∀ c < 16, slotW s' (tailAt c h) = s.mem.readW (s.gpr .a0 + BitVec.ofNat 64 (8 * h)) 64 ^^^ fkWord h) ∧
      (∀ k < slots, (∀ c < 16, k ≠ tailAt c h) → slotW s' k = slotW s k) ∧
      (∀ r, r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ m 1 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      Frame [⟨b, 8 * slots⟩] s.mem s'.mem := by
  obtain ⟨s₁, e₁, v₁, o₁, m₁, rd₁, wr₁⟩ := keyWord_ok s h hh hr
  obtain ⟨s', e', v', k', g', rd', wr', f'⟩ := storeAll_ok t0 ((List.range 16).map fun c => tailAt c h)
    (s := s₁) (by rw [o₁ _ (by decide) (by decide) (by decide) (by decide), hb]) (by rw [wr₁]; exact hw) hal
    (fun k hk => by simp only [List.mem_map, List.mem_range] at hk; obtain ⟨c, hc, rfl⟩ := hk
                    exact tailAt_lt hc hh)
  refine ⟨s', ?_, fun c hc => ?_, fun k hk hne => ?_, fun r h0 h1 h2 h3 => by rw [g', o₁ r h0 h1 h2 h3],
    by rw [rd', rd₁], by rw [wr', wr₁], by rw [← m₁]; exact f'⟩
  · rw [loadHalf, Interleave.runBlock_append, e₁, Option.bind_some]
    simpa only [List.map_map, Function.comp_def] using e'
  · rw [v' _ (by simp only [List.mem_map, List.mem_range]; exact ⟨c, hc, rfl⟩), v₁]
  · rw [k' k hk (by simp only [List.mem_map, List.mem_range, not_exists, not_and]; exact fun c hc h' => hne c hc h'.symm)]
    simp only [slotW, m₁, o₁ sb (by decide) (by decide) (by decide) (by decide)]

end VG.Proof.Sm4.RISCV64

end

end

/-! ### `Sm4.RISCV64.KeyLoop`, which only this module used -/

section

/-!
# The loop of the SM4 key schedule on RISCV64

Each iteration runs four rounds of the key schedule (`rounds4_ok .key`),
puts the state's words of the first copy in the tail buffer as a block
(`fromBs0_step`), and
stores them to the schedule as little-endian words (`extract_ok`): the
first block's 64-bit words, byte-reversed (stored big-endian a byte at a
time, `storeBE`). As on PPC64LE (`Proof/Sm4/PPC64LE/KeyLoop.lean`).
-/

@[expose] public section

namespace VG.Proof.Sm4.RISCV64

open VG VG.RISCV64 VG.RISCV64.Straight VG.Impl.Sm4.RISCV64
open VG.Impl.Aes.RISCV64 (q sb t0 t1 movR ldS stS)
open VG.Impl.Words.RISCV64 (storeBE)
open VG.RISCV64.ByteLoad (beBytes)
open VG.WriteBytes (writeBytes writeBytes_frame)
open VG.Proof.Aes.RISCV64 (sboxWrites)
open VG.Impl.Sm4 (planeOf fkWord)
open VG.Proof.Sm4 (WordRel quads ofBlock outBlock keyInit rkOf readW64_bit getLsbD_outBlock' ofInt_nat)

/-! ## Bytes -/

/-- A byte of a big-endian word written. -/
theorem beBytes_byte (m : Mem) (q : Addr) (x : BitVec 64) {t j : Nat} (ht : t < 8) (hj : j < 8) :
    ((writeBytes m q (beBytes 8 x)) (q + BitVec.ofNat 64 t)).getLsbD j = x.getLsbD (8 * (7 - t) + j) := by
  simp only [writeBytes, VG.Offset.add_sub_cancel_left, BitVec.toNat_ofNat, ByteLoad.beBytes_length]
  rw [Nat.mod_eq_of_lt (by omega_arith)]
  simp only [ht, ↓reduceIte, beBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
    Option.map_some, Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp only [hj, decide_true, Bool.true_and]

/-- A byte outside the bytes written. -/
theorem writeBytes_other (m : Mem) (q x : Addr) (xs : List Byte) (h : ¬ (x - q).toNat < xs.length) :
    writeBytes m q xs x = m x := by
  simp only [writeBytes, h, ite_false]

/-- `storeBE 8 t0 t1 a1 off`. -/
theorem storeBE8_ok (s : State) {off : Nat} (ho : off + 8 ≤ 2048)
    (hw : ∀ j < 8, InRegions s.wr (s.gpr .a1 + BitVec.ofNat 64 (off + j)) 1) :
    ∃ s', runBlock isa (storeBE 8 t0 t1 .a1 off) s = some s' ∧
      s'.mem = writeBytes s.mem (s.gpr .a1 + BitVec.ofNat 64 off) (beBytes 8 (s.gpr t0)) ∧
      (∀ r, r ≠ t1 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨s', e', h'⟩ := Interleave.runBlock_of_WP (ByteLoad.storeBE_ok (s := s) (v := t0) (tmp := t1) (n := .a1)
    (off := off) (w := 8) (by decide) (by decide) (by decide) (by decide) ho hw)
  subst h'
  exact ⟨_, e', rfl, fun r hr => RegUpd.gpr_write_of_ne _ _ hr, rfl, rfl⟩

/-- A byte of the tail buffer's block `0`. -/
theorem tail_byte (s : State) {h t j : Nat} (hh : h < 2) (ht : t < 8) (hj : j < 8) :
    (slotW s (tailAt 0 h)).getLsbD (8 * t + j) = ((tailBlock s 0)[8 * h + t]'(by omega_arith)).getLsbD j := by
  rw [slotW, readW64_bit _ _ ht hj]
  simp only [tailBlock, Spec.Sm4.blockAt, Vector.getElem_ofFn, wordAddr, addr_add, tailAt]
  rw [show 8 * (tailSlot + 2 * 0 + h) + t = 8 * tailSlot + 16 * 0 + (8 * h + t) by omega_arith]

/-! ## The extraction -/

/-- The schedule's bytes `16 m … 16 m + 15`: the words of the tail buffer's
first block, the last first, each little-endian. -/
theorem extract_ok {s : State} {b S : Addr} {m : Nat} (hm : m < 8) (hb : s.gpr sb = b) (hal : b.toNat % 8 = 0)
    (ha1 : s.gpr .a1 = S + BitVec.ofNat 64 (16 * m))
    (hS : ∀ t < 16, InRegions s.wr (S + BitVec.ofNat 64 (16 * m + t)) 1)
    (hT : ∀ t < 2, InRegions (s.rd ++ s.wr) (wordAddr b (tailAt 0 t)) 8)
    (hsep : ∀ t < 2, Region.Disjoint ⟨wordAddr b (tailAt 0 t), 8⟩ ⟨S + BitVec.ofNat 64 (16 * m), 16⟩) :
    ∃ s', runBlock isa extract s = some s' ∧
      (∀ t < 16, ∀ j < 8, (s'.mem (S + BitVec.ofNat 64 (16 * m + t))).getLsbD j =
        ((tailBlock s 0)[15 - t]'(by omega_arith)).getLsbD j) ∧
      Frame [⟨S + BitVec.ofNat 64 (16 * m), 16⟩] s.mem s'.mem ∧
      (∀ r, r ≠ t0 → r ≠ t1 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain hal' : (s.gpr sb).toNat % 8 = 0 := by rw [hb]; exact hal
  obtain ⟨s₁, e₁, v₁, o₁, m₁, rd₁, wr₁⟩ := ldMask_ok (r := t0) (k := tailAt 0 1)
    (by simp only [tailAt, tailSlot_eq]; omega_arith) hal' (by rw [hb]; exact hT 1 (by decide)) rfl
  obtain ha1₁ : s₁.gpr .a1 = S + BitVec.ofNat 64 (16 * m) := by rw [o₁ _ (by decide), ha1]
  obtain ⟨s₃, e₃, m₃, g₃, rd₃, wr₃⟩ := storeBE8_ok s₁ (off := 0) (by decide) fun j hj => by
    rw [wr₁, ha1₁, addr_add, Nat.zero_add]; exact hS j (by omega_arith)
  obtain hb₃ : s₃.gpr sb = b := by rw [g₃ _ (by decide), o₁ _ (by decide), hb]
  obtain ⟨s₄, e₄, v₄, o₄, m₄, rd₄, wr₄⟩ := ldMask_ok (s := s₃) (r := t0) (k := tailAt 0 0)
    (by simp only [tailAt, tailSlot_eq]; omega_arith) (by rw [hb₃]; exact hal)
    (by rw [rd₃, wr₃, rd₁, wr₁, hb₃]; exact hT 0 (by decide)) rfl
  obtain ha1₄ : s₄.gpr .a1 = S + BitVec.ofNat 64 (16 * m) := by
    rw [o₄ _ (by decide), g₃ _ (by decide), ha1₁]
  obtain ⟨s₆, e₆, m₆, g₆, rd₆, wr₆⟩ := storeBE8_ok s₄ (off := 8) (by decide) fun j hj => by
    rw [wr₄, wr₃, wr₁, ha1₄, addr_add]; exact hS (8 + j) (by omega_arith)
  obtain hW₃ : s₃.mem = writeBytes s.mem (S + BitVec.ofNat 64 (16 * m)) (beBytes 8 (slotW s (tailAt 0 1))) := by
    rw [m₃, ha1₁, v₁, m₁, addr_add, Nat.add_zero]
  obtain q0 : s₄.gpr t0 = slotW s (tailAt 0 0) := by
    rw [v₄]
    simp only [slotW, hb₃, hb, hW₃]
    exact (writeBytes_frame _ _ _ (Region.contains_self _ _)).readW (Region.contains_self _ _)
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hsep 0 (by decide)).sub_right (Region.sub_prefix (by simp [ByteLoad.beBytes_length])))
      (by decide)
  obtain hm6 : s₆.mem = writeBytes (writeBytes s.mem (S + BitVec.ofNat 64 (16 * m)) (beBytes 8 (slotW s (tailAt 0 1))))
      (S + BitVec.ofNat 64 (16 * m + 8)) (beBytes 8 (slotW s (tailAt 0 0))) := by
    rw [m₆, m₄, hW₃, ha1₄, q0, addr_add]
  refine ⟨s₆, ?_, fun t ht j hj => ?_, ?_, fun r hr h1 => ?_, by rw [rd₆, rd₄, rd₃, rd₁],
    by rw [wr₆, wr₄, wr₃, wr₁]⟩
  · rw [extract, Interleave.runBlock_append, Interleave.runBlock_append, Interleave.runBlock_append,
      e₁, Option.bind_some, e₃, Option.bind_some, e₄, Option.bind_some, e₆]
  · rw [hm6]
    by_cases h8 : t < 8
    · rw [writeBytes_other _ _ _ _ (by
          rw [ByteLoad.beBytes_length]
          exact VG.Proof.Sm4.off_sub_not S (n := 8) (Or.inl (by omega_arith)) (by omega_arith) (by decide) (by omega_arith)),
        ← addr_add, beBytes_byte _ _ _ h8 hj, show 8 * (7 - t) + j = 8 * (7 - t) + j from rfl,
        tail_byte s (by decide) (by omega_arith) hj]
      simp only [show 8 * 1 + (7 - t) = 15 - t by omega_arith]
    · rw [show S + BitVec.ofNat 64 (16 * m + t) = S + BitVec.ofNat 64 (16 * m + 8) + BitVec.ofNat 64 (t - 8) by
          rw [addr_add, show 16 * m + 8 + (t - 8) = 16 * m + t by omega_arith], beBytes_byte _ _ _ (by omega_arith) hj,
        tail_byte s (by decide) (by omega_arith) hj]
      simp only [show 8 * 0 + (7 - (t - 8)) = 15 - t by omega_arith]
  · rw [hm6]
    exact (writeBytes_frame _ _ _ (by
        rw [ByteLoad.beBytes_length]; exact VG.Offset.contains S (by omega_arith) (by omega_arith) (by omega_arith))).trans
      (writeBytes_frame _ _ _ (by
        rw [ByteLoad.beBytes_length]; exact VG.Offset.contains S (by omega_arith) (by omega_arith) (by omega_arith)))
  · rw [g₆ r h1, o₄ r hr, g₃ r h1, o₁ r hr]

/-! ## The loop -/

/-- What the loop keeps, after `m` of its eight iterations: the state holds
the key schedule's words after `4 m` rounds, and the schedule its first
`4 m` round keys. -/
structure EkInv (s₀ : State) (b S : Addr) (key : Spec.Sm4.Block) (m : Nat) (s : State) : Prop where
  base : s.gpr sb = b
  a1 : s.gpr .a1 = S + BitVec.ofNat 64 (16 * m)
  a4 : s.gpr .a4 = b + BitVec.ofNat 64 (8 * tableEnd)
  kr : AtEntry s b (4 * m)
  keys : KeyCtx s Spec.Sm4.ck
  masks : MasksOk s
  st : StRel s (fun _ => quads .key Spec.Sm4.ck m (keyInit key))
  sched : ∀ i < 4 * m, ∀ c < 4, ∀ j < 8,
    (s.mem (S + BitVec.ofNat 64 (4 * i + c))).getLsbD j = (rkOf key i).getLsbD (8 * c + j)
  saved : Saved s₀ b s.mem
  frame : Frame [⟨b, 8 * slots⟩, ⟨S, 128⟩] s₀.mem s.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- The scratch buffer and the schedule, writable and apart. -/
structure EkPre (s₀ : State) (b S : Addr) : Prop where
  scr : (⟨b, 8 * slots⟩ : Region) ∈ s₀.wr
  sch : (⟨S, 128⟩ : Region) ∈ s₀.wr
  sep : Region.Disjoint ⟨S, 128⟩ ⟨b, 8 * slots⟩
  fit : b.toNat + 8 * slots ≤ 2 ^ 64
  fitS : S.toNat + 128 ≤ 2 ^ 64
  al : b.toNat % 8 = 0

theorem ekIter_ok {s₀ : State} {b S : Addr} {key : Spec.Sm4.Block} (hp : EkPre s₀ b S) {m : Nat} (hm : m < 8)
    {s : State} (hi : EkInv s₀ b S key m s) :
    ∃ s', runBlock isa keyBody s = some s' ∧ EkInv s₀ b S key (m + 1) s' ∧
      (s'.gpr t0 == 0) = decide (m + 1 = 8) := by
  have hfit := hp.fit
  have hfitS := hp.fitS
  rw [slots_eq] at hfit
  obtain hc0 : Ctx s s := Ctx.refl hi.masks
  -- Four rounds.
  obtain ⟨s₁, e₁, c₁, k₁, X₁⟩ := rounds4_ok .key hi.keys hc0 (by rw [hi.base]; exact hi.kr) hm hi.st
  obtain ⟨s₂, e₂, kr₂, o₂, m₂, rd₂, wr₂⟩ := addKp_ok s₁ 256 (by decide)
  obtain c₂ : Ctx s s₂ := c₁.kr o₂ m₂ rd₂ wr₂
  rw [show BitVec.ofInt 64 256 = BitVec.ofNat 64 256 from rfl] at kr₂
  obtain X₂ : StRel s₂ (fun _ => quads .key Spec.Sm4.ck (m + 1) (keyInit key)) :=
    X₁.congr fun k => by simp only [slotW, m₂, o₂ sb (by decide)]
  -- The words to the tail buffer.
  obtain ⟨s₃, e₃, c₃, kr₃, X₃, T₃⟩ := fromBs0_step hi.keys c₂ X₂
  obtain base₃ : s₃.gpr sb = b := by rw [c₃.base, hi.base]
  obtain a1₃ : s₃.gpr .a1 = S + BitVec.ofNat 64 (16 * m) := by rw [c₃.keep _ (by decide) (by decide), hi.a1]
  obtain wr₃ : s₃.wr = s₀.wr := by rw [c₃.wr, hi.wr]
  obtain rd₃ : s₃.rd = s₀.rd := by rw [c₃.rd, hi.rd]
  obtain inS : ∀ t < 16, InRegions s₃.wr (S + BitVec.ofNat 64 (16 * m + t)) 1 := fun t ht =>
    ⟨_, by rw [wr₃]; exact hp.sch, VG.Offset.contains_base S (by omega_arith) (by omega_arith)⟩
  obtain inT : ∀ t < 2, InRegions (s₃.rd ++ s₃.wr) (wordAddr b (tailAt 0 t)) 8 := fun t ht =>
    ⟨_, List.mem_append_right _ (by rw [wr₃]; exact hp.scr), by
      rw [wordAddr]; exact VG.Offset.contains_base b (by rw [tailAt, tailSlot_eq, slots_eq]; omega_arith)
        (by rw [tailAt, tailSlot_eq]; omega_arith)⟩
  obtain sepTS : ∀ k < slots, Region.Disjoint ⟨wordAddr b k, 8⟩ ⟨S + BitVec.ofNat 64 (16 * m), 16⟩ := fun k hk =>
    (hp.sep.sub_left (VG.Offset.sub_base S (by omega_arith))).sub_right
      (VG.Offset.sub_base b (by rw [slots_eq] at hk ⊢; omega_arith)) |>.symm
  -- To the schedule.
  obtain ⟨s₄, e₄, B₄, f₄, o₄, rd₄, wr₄⟩ := extract_ok hm base₃ hp.al a1₃ inS inT
    (fun t ht => sepTS _ (by have := tailAt_lt (b := 0) (by decide) ht; rw [tableSlot_eq] at this; rw [slots_eq]; omega_arith))
  obtain keep₄ : ∀ k < slots, slotW s₄ k = slotW s₃ k := fun k hk => by
    simp only [slotW, o₄ sb (by decide) (by decide), base₃]
    exact f₄.readW (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact sepTS k hk) (by decide)
  obtain ⟨s₅, e₅, r₅, o₅, m₅, rd₅, wr₅⟩ := addI_ok s₄ .a1 .a1 (imm := 16) (by decide)
  rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl] at r₅
  obtain ⟨s₆, e₆, z₆, g₆, m₆, rd₆, wr₆⟩ := subR_ok s₅ t0 kr .a4
  obtain mem₆ : s₆.mem = s₄.mem := by rw [m₆, m₅]
  obtain g₆' : ∀ r, r ≠ .a1 → r ≠ t0 → r ≠ t1 → s₆.gpr r = s₃.gpr r := fun r h1 h2 h3 => by rw [g₆ r h2, o₅ r h1, o₄ r h2 h3]
  obtain base₆ : s₆.gpr sb = b := by rw [g₆' _ (by decide) (by decide) (by decide), base₃]
  obtain keep₆ : ∀ k < slots, slotW s₆ k = slotW s₃ k := fun k hk => by
    rw [← keep₄ k hk]; simp only [slotW, mem₆, g₆' sb (by decide) (by decide) (by decide), o₄ sb (by decide) (by decide)]
  obtain kr₆ : AtEntry s₆ b (4 * (m + 1)) := by
    rw [AtEntry, g₆' _ (by decide) (by decide) (by decide), kr₃, kr₂, k₁, show s.gpr kr = _ from hi.kr, addr_add,
      show 8 * tableSlot + 64 * (4 * m) + 256 = 8 * tableSlot + 64 * (4 * (m + 1)) by omega_arith]
  obtain rdi₆ : s₆.gpr .a4 = b + BitVec.ofNat 64 (8 * tableEnd) := by
    rw [g₆' _ (by decide) (by decide) (by decide), c₃.keep _ (by decide) (by decide), hi.a4]
  obtain hent : ∀ (st : State) e j, entryW st.mem (st.gpr sb) e j = slotW st (tableSlot + 8 * e + j) := fun st e j => by
    simp only [entryW, slotW, wordAddr]; rw [show 8 * (tableSlot + 8 * e + j) = 8 * tableSlot + 64 * e + 8 * j by omega_arith]
  obtain key₃ := hi.keys.of_ctx c₃
  -- The schedule's bytes outside this iteration's.
  obtain old₆ : ∀ x, (∀ r ∈ [(⟨b, 8 * tableSlot⟩ : Region), ⟨S + BitVec.ofNat 64 (16 * m), 16⟩], ¬ r.Contains x 1) →
      s₆.mem x = s.mem x := fun x hx => by
    rw [mem₆, f₄ x (fun r hr => hx r (by simp at hr; simp [hr])),
      c₃.frame x (fun r hr => by simp at hr; subst hr; rw [hi.base]; exact hx _ (by simp))]
  refine ⟨s₆, ?_, ⟨base₆, ?_,
    rdi₆, kr₆, ⟨by rw [base₆, wr₆, wr₅, wr₄, wr₃]; exact hp.scr, by rw [base₆]; rw [slots_eq]; exact hfit,
      by rw [base₆]; exact hp.al,
      fun e he => (key₃.keys e he).congr fun j hj => by
        rw [hent s₆, hent s₃, keep₆ _ (by rw [tableSlot_eq, slots_eq]; omega_arith)]⟩,
    fun kv hkv => by rw [keep₆ _ (by have := mask_lt hkv; rw [slots_eq]; omega_arith)]; exact c₃.masks kv hkv,
    fun w hw => (X₃ w hw).congr fun j hj => keep₆ _ (by simp only [stateSlot, slots_eq]; omega_arith),
    fun i hi' c hc j hj => ?_, fun i hi' => ?_, ?_, by rw [rd₆, rd₅, rd₄, rd₃], by rw [wr₆, wr₅, wr₄, wr₃]⟩, ?_⟩
  · rw [keyBody, Interleave.runBlock_append, Interleave.runBlock_append, Interleave.runBlock_append, Interleave.runBlock_append, e₁, Option.bind_some,
      e₂, Option.bind_some,
      e₃, Option.bind_some, e₄, Option.bind_some,
      show ([.addi .a1 .a1 16, .sub t0 kr .a4] : List Instr) =
        [.addi .a1 .a1 16] ++ [.sub t0 kr .a4] from rfl, Interleave.runBlock_append, e₅, Option.bind_some, e₆]
  · rw [g₆ _ (by decide), r₅, o₄ _ (by decide) (by decide), a1₃, addr_add, show 16 * m + 16 = 16 * (m + 1) by omega_arith]
  · by_cases hnew : 4 * m ≤ i
    · have ht : 4 * (i - 4 * m) + c < 16 := by omega_arith
      obtain hB := B₄ _ ht j hj
      rw [show 16 * m + (4 * (i - 4 * m) + c) = 4 * i + c by omega_arith] at hB
      rw [mem₆, hB, T₃, getLsbD_outBlock' _ _ hj]
      simp only [rkOf]
      rw [show i / 4 + 1 = m + 1 by omega_arith, show 3 - (15 - (4 * (i - 4 * m) + c)) / 4 = i % 4 by omega_arith,
        show 8 * (3 - (15 - (4 * (i - 4 * m) + c)) % 4) + j = 8 * c + j by omega_arith]
    · rw [old₆ _ (fun r hr => ?_)]
      · exact hi.sched i (by omega_arith) c hc j hj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · intro hc'
          exact hp.sep (S + BitVec.ofNat 64 (4 * i + c)) (VG.Offset.contains_base S (by omega_arith) (by omega_arith))
            (Region.sub_prefix (show 8 * tableSlot ≤ 8 * slots by rw [tableSlot_eq, slots_eq]; omega_arith) _ hc')
        · exact VG.Proof.Sm4.not_contains_off S (Or.inl (by omega_arith)) (by omega_arith) (by decide) (by omega_arith)
  · have hk : savedSlot + (i + 1) < slots := by rw [savedSlot_eq, slots_eq]; omega_arith
    obtain h1 : s₆.mem.readW (wordAddr b (savedSlot + (i + 1))) 64 = s₃.mem.readW (wordAddr b (savedSlot + (i + 1))) 64 := by
      have := keep₆ _ hk; simp only [slotW, base₆, base₃] at this; exact this
    obtain h2 : s₃.mem.readW (wordAddr b (savedSlot + (i + 1))) 64 = s.mem.readW (wordAddr b (savedSlot + (i + 1))) 64 :=
      c₃.frame.readW (r := ⟨wordAddr b (savedSlot + (i + 1)), 8⟩) (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        rw [hi.base, wordAddr]
        exact VG.Offset.disjoint_base _ (by rw [tableSlot_eq, savedSlot_eq]; omega_arith) (by rw [savedSlot_eq]; omega_arith))
        (by decide)
    rw [h1, h2]; exact hi.saved i hi'
  · rw [mem₆]
    refine hi.frame.trans ((c₃.frame.sub fun r hr => ⟨⟨b, 8 * slots⟩, List.mem_cons_self, ?_⟩).trans
      (f₄.sub fun r hr => ⟨⟨S, 128⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩))
    · simp only [List.mem_singleton] at hr; subst hr; rw [hi.base]
      exact Region.sub_prefix (by rw [tableSlot_eq, slots_eq]; omega_arith)
    · simp only [List.mem_singleton] at hr; subst hr; exact VG.Offset.sub_base S (by omega_arith)
  · rw [z₆, o₅ _ (by decide), o₅ _ (by decide), o₄ _ (by decide) (by decide), o₄ _ (by decide) (by decide), kr₃, kr₂, k₁,
      show s.gpr kr = _ from hi.kr, c₃.keep _ (by decide) (by decide), hi.a4, addr_add,
      show 8 * tableSlot + 64 * (4 * m) + 256 = 8 * tableSlot + 64 * (4 * (m + 1)) by omega_arith,
      show 8 * tableEnd = 8 * tableSlot + 64 * 32 by rw [tableSlot_eq, tableEnd_eq],
      entry_beq _ (by rw [tableSlot_eq]; omega_arith) (by rw [tableSlot_eq]; omega_arith)]
    simp only [decide_eq_decide]; omega_arith

end VG.Proof.Sm4.RISCV64

end

end

/-!
# The SM4 key schedule on RISCV64: the whole function

`expandKey_wp`: with the working space as an argument (`expandKeyRISCV64`),
`expandKey` saves the callee-saved registers, sets the masks, stores the
table of `CK`'s planes, bitslices sixteen copies of `MK ⊕ FK`, runs the
loop (`ekIter_ok`) and restores the registers; the schedule is the
specification's `expandKey`. As on PPC64LE (`Proof/Sm4/PPC64LE/KeyVerified.lean`),
with the working space aligned to 8 bytes.
-/

@[expose] public section

namespace VG.Proof.Sm4

open VG VG.RISCV64 VG.Impl.Sm4.RISCV64

/-- The key schedule on RISCV64 with its working space at `a2`. -/
def expandKeyRISCV64 : Contract RISCV64.isa where
  pre s :=
    let key : Region := ⟨s.gpr .a0, 16⟩
    let sched : Region := ⟨s.gpr .a1, 128⟩
    let scratch : Region := ⟨s.gpr .a2, 8 * slots⟩
    s.rd = [key] ∧ s.wr = [sched, scratch] ∧ key.Disjoint sched ∧ key.Disjoint scratch ∧
      sched.Disjoint scratch ∧
      (s.gpr .a0).toNat + 16 ≤ 2 ^ 64 ∧ (s.gpr .a1).toNat + 128 ≤ 2 ^ 64 ∧
      (s.gpr .a2).toNat + 8 * slots ≤ 2 ^ 64 ∧ (s.gpr .a2).toNat % 8 = 0
  post s s' :=
    Spec.Sm4.scheduleAt s'.mem (s.gpr .a1) = Spec.Sm4.expandKey (Spec.Sm4.blockAt s.mem (s.gpr .a0))
  pub s₁ s₂ :=
    s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧ s₁.sp = s₂.sp

end VG.Proof.Sm4

namespace VG.Proof.Sm4.RISCV64

open VG VG.RISCV64 VG.RISCV64.Straight VG.Impl.Sm4.RISCV64
open VG.Impl.Aes.RISCV64 (q m sb t0 t1 t2 movR ldS stS)
open VG.Impl.Words.RISCV64 (li64)
open VG.Proof.Aes.RISCV64 (sboxWrites)
open VG.Impl.Sm4 (planeOf fkWord)
open VG.Proof.Sm4 (planeOf_rel fkWord_bit WordRel quads ofBlock outBlock keyInit rkOf readW64_bit getLsbD_wordAt ofInt_nat
  expandKeyRISCV64)

/-! ## `MK ⊕ FK` in the tail buffer -/

theorem keyInit_bit (key : Spec.Sm4.Block) {w i j : Nat} (hi : i < 4) (hj : j < 8) :
    (keyInit key w).getLsbD (8 * (3 - i) + j) =
      ((key.getD (4 * w + i) 0).getLsbD j ^^ (Spec.Sm4.fk.getD w 0).getLsbD (8 * (3 - i) + j)) := by
  rw [keyInit, BitVec.getLsbD_xor, getLsbD_wordAt _ _ hi hj]

/-- Byte `i` of block `c` of the tail buffer, from its words. -/
theorem tailBlock_bit (s : State) {c i j : Nat} (hi : i < 16) (hj : j < 8) :
    ((tailBlock s c).getD i 0).getLsbD j = (slotW s (tailAt c (i / 8))).getLsbD (8 * (i % 8) + j) := by
  rw [slotW, readW64_bit _ _ (by omega_arith) hj, VG.Proof.Sm4.blockAt_getD _ _ hi, wordAddr, addr_add, addr_add, tailAt]
  rw [show 8 * tailSlot + 16 * c + i = 8 * (tailSlot + 2 * c + i / 8) + i % 8 by omega_arith]

/-- The tail buffer's blocks are `MK ⊕ FK`, from the key's 64-bit words `K h`. -/
theorem keyInit_rel {s : State} {key : Spec.Sm4.Block} {K : Nat → BitVec 64}
    (hK : ∀ h < 2, ∀ t < 8, ∀ j < 8, (K h).getLsbD (8 * t + j) = (key.getD (8 * h + t) 0).getLsbD j)
    (hT : ∀ c < 16, ∀ h < 2, slotW s (tailAt c h) = K h ^^^ fkWord h) :
    ∀ c < 16, ∀ w < 4, ofBlock (tailBlock s c) w = keyInit key w := by
  intro c hc w hw
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  obtain hi : 3 - k / 8 < 4 := by omega_arith
  rw [show k = 8 * (3 - (3 - k / 8)) + k % 8 by omega_arith, keyInit_bit key (w := w) hi (by omega_arith)]
  simp only [ofBlock]
  rw [getLsbD_wordAt _ _ hi (by omega_arith), tailBlock_bit s (c := c) (by omega_arith) (by omega_arith), hT c hc _ (by omega_arith),
    BitVec.getLsbD_xor, fkWord_bit (by omega_arith)]
  obtain e1 : 8 * ((4 * w + (3 - k / 8)) % 8) + k % 8 = 8 * (4 * (w % 2) + (3 - k / 8)) + k % 8 := by omega_arith
  rw [e1, hK _ (by omega_arith) _ (by omega_arith) _ (by omega_arith)]
  obtain h1 : 2 * ((4 * w + (3 - k / 8)) / 8) + (8 * (4 * (w % 2) + (3 - k / 8)) + k % 8) / 32 = w := by omega_arith
  obtain h2 : 8 * (3 - (8 * (4 * (w % 2) + (3 - k / 8)) + k % 8) % 32 / 8) +
      (8 * (4 * (w % 2) + (3 - k / 8)) + k % 8) % 8 = 8 * (3 - (3 - k / 8)) + k % 8 := by omega_arith
  obtain h3 : 8 * ((4 * w + (3 - k / 8)) / 8) + (4 * (w % 2) + (3 - k / 8)) = 4 * w + (3 - k / 8) := by omega_arith
  rw [h1, h2, h3]

theorem ckEntries_mem {e j : Nat} (he : e < 32) (hj : j < 8) :
    (8 * e + j, planeOf (Spec.Sm4.ck e) j) ∈ ckEntries := by
  simp only [ckEntries, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨e, he, j, hj, rfl⟩

theorem ckEntries_lt : ∀ kv ∈ ckEntries, kv.1 < 256 := by decide +kernel

/-! ## The loop and the whole function -/

theorem ekLoop_wp {s₀ s : State} {b S : Addr} {key : Spec.Sm4.Block} (hp : EkPre s₀ b S)
    (hi : EkInv s₀ b S key 0 s) :
    WP isa (.loop (.block keyBody) (.nonzero t0)) s (EkInv s₀ b S key 8) := by
  refine WP.loop (M := isa) (fun n s => ∃ m, n = 8 - m ∧ m < 8 ∧ EkInv s₀ b S key m s)
    (fun n s hs => ?_) 8 s ⟨0, rfl, by omega_arith, hi⟩
  obtain ⟨m, rfl, hm, hi⟩ := hs
  obtain ⟨s', e', hi', z'⟩ := ekIter_ok hp hm hi
  refine WP.of_runBlock ⟨s', e', ?_⟩
  by_cases h8 : m + 1 = 8
  · exact .inl ⟨by rw [eval_nonzero, z', h8]; rfl, by rw [h8] at hi'; exact hi'⟩
  · exact .inr ⟨by rw [eval_nonzero, z']; simp [h8], 8 - (m + 1), by omega_arith, m + 1, rfl, by omega_arith, hi'⟩

end VG.Proof.Sm4.RISCV64

end

end

/-!
# SM4 key expansion on RISCV64 meets its contracts

`expandKey_verified`: `expandKey` is correct (`expandKey_wp`) and constant
time, by the taint analysis with the pointers and the stack pointer public.
`expandKey_framed` runs it with its working space on the stack, zeroed on
return, as `ecb_framed` does. As on PPC64LE
(`Proof/Sm4/PPC64LE/KeyVerified.lean`).
-/

@[expose] public section

namespace VG.Proof.Sm4.RISCV64

open VG VG.RISCV64 VG.Impl.Sm4.RISCV64
open VG.Proof.Sm4 (expandKeyRISCV64)

theorem expandKeyTaint_agree (s₁ s₂ : State) (_ : expandKeyRISCV64.pre s₁) (_ : expandKeyRISCV64.pre s₂)
    (hp : expandKeyRISCV64.pub s₁ s₂) : taint.Agree (Taint.ofRegs [.a0, .a1, .a2]) s₁ s₂ := by
  obtain ⟨h1, h2, h3, hsp⟩ := hp
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [h1, h2, h3]

/-- The registers key expansion writes: all but `ra`. -/
def expandKeyWrites : List Reg :=
  [.t0, .t1, .t2, .s0, .s1, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9,
   .s10, .s11, .t3, .t4, .t5, .t6]

/-- A state satisfying the precondition. -/
def expandKeySat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | .a2 => 0x3000 | _ => 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 128⟩, ⟨0x3000, 8 * 396⟩]

/-- A state satisfying the key schedule's precondition: the key at
`0x1000`, the schedule at `0x2000`. -/
def expandKeyFrameSat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | _ => 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 128⟩]

theorem expandKeyFrameSat_pre : ∃ s, (Spec.Sm4.expandKeyContract abi 3168).pre s := by
  implies_sat [Spec.Sm4.expandKeyContract, Spec.Sm4.expandKeySig, abi, argRegs]
    [expandKeyFrameSat] using expandKeyFrameSat

end VG.Proof.Sm4.RISCV64
