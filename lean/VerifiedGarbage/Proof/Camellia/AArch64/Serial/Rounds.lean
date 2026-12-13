module

public import VerifiedGarbage.Impl.Camellia.AArch64.Serial.Core
public import VerifiedGarbage.Proof.Camellia.SerialPure
public import VerifiedGarbage.Proof.Camellia.Words
public import VerifiedGarbage.Proof.Framework.AArch64.Tbl
public import VerifiedGarbage.Proof.Framework.Block
import Mathlib.Tactic.IntervalCases
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Interleave


/-! ### `Camellia.AArch64.Serial.ByteOps`, which only this module used -/

section

/-! # Byte-lane identities for Camellia's register substitution -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl
open VG.Impl.Camellia.AArch64.Serial
open VG.Proof.Camellia.Serial

theorem dup_byte (x : BitVec 64) (e : Nat) (he : e < 16) :
    vbyte (ofVDwords x x) e = byte x (e % 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vbyte, ofVDwords, byte, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hi, decide_true, Bool.true_and]
  by_cases h : e < 8
  · simp only [show 8*e+i < 64 by omega_using [hi, h], ite_true, Nat.mod_eq_of_lt h]
  · simp only [show ¬8*e+i < 64 by omega_using [h], ite_false]
    congr 1
    omega_using [he, h]

/-! ## The rotations of a word's bytes -/

/-- The bytes through `SBOX4`, counting from the least significant. -/
def preChosen (e : Nat) : Bool := e%8 = 1 ∨ e%8 = 4
/-- The bytes through `SBOX2`. -/
def leftChosen (e : Nat) : Bool := e%8 = 3 ∨ e%8 = 6
/-- The bytes through `SBOX3`. -/
def rightChosen (e : Nat) : Bool := e%8 = 2 ∨ e%8 = 5

/-- What `rotateIn` leaves of `x`. -/
def rotIn (x : BitVec 64) : BitVec 64 :=
  ((x &&& keepIn) ||| (inHigh &&& x.rotateRight 63)) ||| (inLow &&& x.rotateRight 7)

/-- What `rotateOut` leaves of `y`. -/
def rotOut (y : BitVec 64) : BitVec 64 :=
  (((y &&& keepOut) ||| (outHigh &&& y.rotateRight 63)) ||| (outLow &&& y.rotateRight 7)) |||
    ((downLow &&& y.rotateRight 1) ||| (inLow &&& y.rotateRight 8).rotateRight 49)

/-- The masks' bits. -/
theorem mask_bits : ∀ i < 64,
    keepIn.getLsbD i = !preChosen (i / 8) ∧
    inHigh.getLsbD i = (preChosen (i / 8) && decide (i % 8 ≠ 0)) ∧
    inLow.getLsbD i = (preChosen (i / 8) && decide (i % 8 = 0)) ∧
    keepOut.getLsbD i = !(leftChosen (i / 8) || rightChosen (i / 8)) ∧
    outHigh.getLsbD i = (leftChosen (i / 8) && decide (i % 8 ≠ 0)) ∧
    outLow.getLsbD i = (leftChosen (i / 8) && decide (i % 8 = 0)) ∧
    downLow.getLsbD i = (rightChosen (i / 8) && decide (i % 8 ≠ 7)) ∧
    inLow.getLsbD ((i + 49) % 64) = (rightChosen (i / 8) && decide (i % 8 = 7)) := by
  decide

theorem ror_bit (x : BitVec 64) {r i : Nat} (hr : r < 64) (hi : i < 64) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % 64) := by
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hr]
  by_cases h : i < 64 - r
  · simp only [h, ↓reduceIte]; congr 1; omega_using [h, hr]
  · simp only [h, ↓reduceIte, hi, decide_true, Bool.true_and]; congr 1; omega_using [h, hr, hi]

theorem getLsbD_byte (x : BitVec 64) (j : Nat) {k : Nat} (hk : k < 8) :
    (byte x j).getLsbD k = x.getLsbD (8 * j + k) := by
  simp only [byte, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]

theorem rotl1_bit (b : Byte) {k : Nat} (hk : k < 8) : (b.rotateLeft 1).getLsbD k = b.getLsbD ((k + 7) % 8) := by
  rw [BitVec.getLsbD_rotateLeft, show (1 : Nat) % 8 = 1 from rfl]
  by_cases h : k < 1
  · simp only [h, ↓reduceIte]; congr 1; omega_using [h]
  · simp only [h, ↓reduceIte, hk, decide_true, Bool.true_and]; congr 1; omega_using [h, hk]

theorem rotl7_bit (b : Byte) {k : Nat} (hk : k < 8) : (b.rotateLeft 7).getLsbD k = b.getLsbD ((k + 1) % 8) := by
  rw [BitVec.getLsbD_rotateLeft, show (7 : Nat) % 8 = 7 from rfl]
  by_cases h : k < 7
  · simp only [h, ↓reduceIte]; congr 1; omega_using [h]
  · simp only [h, ↓reduceIte, hk, decide_true, Bool.true_and]; congr 1; omega_using [h, hk]

/-- Bit `i` of `rotIn x`: of the bytes through `SBOX4`, the bit below it in its byte. -/
theorem rotIn_bit (x : BitVec 64) {i : Nat} (hi : i < 64) :
    (rotIn x).getLsbD i =
      x.getLsbD (if preChosen (i / 8) then 8 * (i / 8) + (i % 8 + 7) % 8 else i) := by
  obtain ⟨h0, h1, h2, -⟩ := mask_bits i hi
  simp only [rotIn, BitVec.getLsbD_or, BitVec.getLsbD_and, ror_bit x (by decide : 63 < 64) hi,
    ror_bit x (by decide : 7 < 64) hi, h0, h1, h2]
  by_cases hp : preChosen (i / 8) = true
  · have hp' := hp
    simp only [preChosen, decide_eq_true_eq] at hp'
    by_cases hk : i % 8 = 0
    · simp [hp, hk]
      congr 1; omega_using [hp', hk, hi]
    · simp [hp, hk]
      congr 1; omega_using [hp', hk, hi]
  · simp [hp]

/-- Bit `i` of `rotOut y`. -/
theorem rotOut_bit (y : BitVec 64) {i : Nat} (hi : i < 64) :
    (rotOut y).getLsbD i =
      y.getLsbD (if leftChosen (i / 8) then 8 * (i / 8) + (i % 8 + 7) % 8
        else if rightChosen (i / 8) then 8 * (i / 8) + (i % 8 + 1) % 8 else i) := by
  obtain ⟨-, -, -, h3, h4, h5, h6, h7⟩ := mask_bits i hi
  simp only [rotOut, BitVec.getLsbD_or, BitVec.getLsbD_and, ror_bit y (by decide : 63 < 64) hi,
    ror_bit y (by decide : 7 < 64) hi, ror_bit y (by decide : 1 < 64) hi,
    ror_bit (inLow &&& y.rotateRight 8) (by decide : 49 < 64) hi,
    ror_bit y (by decide : 8 < 64) (Nat.mod_lt (i + 49) (by decide : 0 < 64)), h3, h4, h5, h6, h7]
  by_cases hl : leftChosen (i / 8) = true
  · have hl' := hl
    simp only [leftChosen, decide_eq_true_eq] at hl'
    have hr : rightChosen (i / 8) = false := by
      simp only [rightChosen, decide_eq_false_iff_not]; omega_using [hl']
    by_cases hk : i % 8 = 0
    · simp [hl, hr, hk]
      congr 1; omega_using [hl', hk, hi]
    · simp [hl, hr, hk]
      congr 1; omega_using [hl', hk, hi]
  · by_cases hr : rightChosen (i / 8) = true
    · have hr' := hr
      simp only [rightChosen, decide_eq_true_eq] at hr'
      by_cases hk : i % 8 = 7
      · simp [hl, hr, hk]
        congr 1; omega_using [hr', hk, hi]
      · simp [hl, hr, hk]
        congr 1; omega_using [hr', hk, hi]
    · simp [hl, hr]

/-- The bytes through `SBOX4` are rotated left by one bit. -/
theorem rotIn_byte (x : BitVec 64) (j : Nat) (hj : j < 8) :
    byte (rotIn x) j = if preChosen j then (byte x j).rotateLeft 1 else byte x j := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_byte _ _ hk, rotIn_bit _ (by omega_using [hj, hk]), show (8 * j + k) / 8 = j by omega_using [hk],
    show (8 * j + k) % 8 = k by omega_using [hk]]
  cases preChosen j
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [getLsbD_byte _ _ hk]
  · simp only [↓reduceIte]; rw [rotl1_bit _ hk, getLsbD_byte _ _ (Nat.mod_lt _ (by decide))]

theorem chosen_disjoint : ∀ j < 8, ¬(leftChosen j = true ∧ rightChosen j = true) := by decide

/-- The bytes through `SBOX2` are rotated left by one bit, those through `SBOX3` by seven. -/
theorem rotOut_byte (y : BitVec 64) (j : Nat) (hj : j < 8) :
    byte (rotOut y) j =
      (let c := if leftChosen j then (byte y j).rotateLeft 1 else byte y j
       if rightChosen j then c.rotateLeft 7 else c) := by
  have hd := chosen_disjoint j hj
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_byte _ _ hk, rotOut_bit _ (by omega_using [hj, hk]), show (8 * j + k) / 8 = j by omega_using [hk],
    show (8 * j + k) % 8 = k by omega_using [hk]]
  cases hl : leftChosen j <;> cases hr : rightChosen j
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [getLsbD_byte _ _ hk]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rotl7_bit _ hk, getLsbD_byte _ _ (Nat.mod_lt _ (by decide))]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rotl1_bit _ hk, getLsbD_byte _ _ (Nat.mod_lt _ (by decide))]
  · exact absurd ⟨hl, hr⟩ hd

/-- A word is its bytes. -/
theorem eq_packed (x : BitVec 64) (t : Nat → Byte) (h : ∀ j < 8, byte x j = t j) : x = packed t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h₁ := congrArg (fun b : Byte => b.getLsbD (i%8)) (h (i/8) (by omega_using [hi]))
  have h₂ := congrArg (fun b : Byte => b.getLsbD (i%8)) (byte_packed t (i/8) (by omega_using [hi]))
  simp only [getLsbD_byte _ _ (show i % 8 < 8 by omega_using []), show 8*(i/8)+i%8=i by omega_using []] at h₁ h₂
  exact h₁.trans h₂.symm

theorem low64_eq_packed (v : BitVec 128) (t : Nat → Byte)
    (h : ∀ j < 8, vbyte v j = t j) : v.extractLsb' 0 64 = packed t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h₁ := congrArg (fun b : Byte => b.getLsbD (i%8)) (h (i/8) (by omega_using [hi]))
  have h₂ := congrArg (fun b : Byte => b.getLsbD (i%8))
    (byte_packed t (i/8) (by omega_using [hi]))
  simp only [vbyte, BitVec.getLsbD_extractLsb', show i%8 < 8 by omega_using [],
    decide_true, Bool.true_and, show 8*(i/8)+i%8=i by omega_using []] at h₁
  simp only [byte, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    show i%8 < 8 by omega_using [], decide_true, Bool.true_and,
    show 8*(i/8)+i%8=i by omega_using []] at h₂
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,Nat.zero_add]
  exact h₁.trans h₂.symm

end VG.Proof.Camellia.AArch64.Serial

end

end

/-! # Camellia's four S-box variants through one register table -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl
open VG.Impl.Camellia.AArch64.Serial
open VG.Proof.Camellia.Serial

def Constants (s : State) : Prop :=
  s.v .v4 = bc 64 ∧ s.v .v5 = bc 128 ∧ s.v .v6 = bc 192

/-- The masks of the rotations, in their registers. -/
def Masks (s : State) : Prop :=
  s.gpr .x0 = keepIn ∧ s.gpr .x3 = inHigh ∧ s.gpr .x4 = inLow ∧ s.gpr .x9 = keepOut ∧
  s.gpr .x13 = outHigh ∧ s.gpr .x14 = outLow ∧ s.gpr .x15 = downLow

/-- The masks' registers. -/
def maskRegs : List Reg := [.x0, .x3, .x4, .x9, .x13, .x14, .x15]

theorem Masks.of_regs {s t : State} (hm : Masks s) (h : ∀ r ∈ maskRegs, t.gpr r = s.gpr r) : Masks t :=
  ⟨(h _ (by decide)).trans hm.1, (h _ (by decide)).trans hm.2.1, (h _ (by decide)).trans hm.2.2.1,
    (h _ (by decide)).trans hm.2.2.2.1, (h _ (by decide)).trans hm.2.2.2.2.1,
    (h _ (by decide)).trans hm.2.2.2.2.2.1, (h _ (by decide)).trans hm.2.2.2.2.2.2⟩

def Table (s : State) : Prop :=
  ∀ k < 256, tbyte s.v k = Spec.Camellia.sbox1Table.getD k 0

theorem Constants.preserved {s t : State} (hc : Constants s)
    (hv : VOnly [.v0,.v1,.v2,.v3] s t) : Constants t :=
  ⟨(hv.2 _ (by decide)).trans hc.1,(hv.2 _ (by decide)).trans hc.2.1,
    (hv.2 _ (by decide)).trans hc.2.2⟩

theorem Masks.preserved {s t : State} (hm : Masks s)
    (hv : VOnly [.v0,.v1,.v2,.v3] s t) : Masks t :=
  hm.of_regs fun r _ => congrFun hv.gpr r

theorem Table.preserved {s t : State} (ht : Table s)
    (hv : VOnly [.v0,.v1,.v2,.v3] s t) : Table t := by
  intro k hk
  rw [tbyte_congr' (fun j hj => hv.2 _ (by
    have hn := treg_ne j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1⟩)) k hk]
  exact ht k hk

theorem indices_run (s : State) (hc : Constants s) :
    ∃ t, runBlock isa indices s = some t ∧
      t.v .v0 = s.v .v0 ∧
      (∀ e < 16, vbyte (t.v .v1) e = vbyte (s.v .v0) e ^^^ 64) ∧
      (∀ e < 16, vbyte (t.v .v2) e = vbyte (s.v .v0) e ^^^ 128) ∧
      (∀ e < 16, vbyte (t.v .v3) e = vbyte (s.v .v0) e ^^^ 192) ∧
      VOnly [.v0,.v1,.v2,.v3] s t := by
  let a := s.setV .v1 (s.v .v0 ^^^ s.v .v4)
  let b := a.setV .v2 (a.v .v0 ^^^ a.v .v5)
  let c := b.setV .v3 (b.v .v0 ^^^ b.v .v6)
  have h0 : c.v .v0 = s.v .v0 := by simp [c,b,a,State.setV]
  have h1 : c.v .v1 = s.v .v0 ^^^ bc 64 := by simp [c,b,a,State.setV,hc.1]
  have h2 : c.v .v2 = s.v .v0 ^^^ bc 128 := by simp [c,b,a,State.setV,hc.2.1]
  have h3 : c.v .v3 = s.v .v0 ^^^ bc 192 := by simp [c,b,a,State.setV,hc.2.2]
  refine ⟨c,?_,h0,?_,?_,?_,?_⟩
  · simp only [indices,runBlock_cons,exec_eorv,runStep_some,runBlock_nil]
    rfl
  · intro e he; rw [h1,vbyte_xor,vbyte_bc _ he]
  · intro e he; rw [h2,vbyte_xor,vbyte_bc _ he]
  · intro e he; rw [h3,vbyte_xor,vbyte_bc _ he]
  · exact ((VOnly.setV s (by simp) _).trans
      (VOnly.setV a (by simp) _)).trans (VOnly.setV b (by simp) _)

/-- Lookup in the single SBOX1 table, retaining every prepared constant. -/
theorem lookup_run (s : State) (hc : Constants s) (ht : Table s) :
    ∃ t, runBlock isa (indices ++ VG.Impl.Tbl.AArch64.select true) s = some t ∧
      (∀ e < 16, vbyte (t.v .v0) e = Spec.Camellia.sbox1 (vbyte (s.v .v0) e)) ∧
      VOnly [.v0,.v1,.v2,.v3] s t := by
  obtain ⟨a,ha,h0,h1,h2,h3,hv⟩ := indices_run s hc
  let I := fun e => vbyte (s.v .v0) e
  obtain ⟨b,hb,bo,bv⟩ := select_full_run (s := a) I
    (fun e _ => by rw [h0]) h1 h2 h3
  refine ⟨b,?_,?_,hv.trans bv⟩
  · rw [VG.Interleave.runBlock_append,ha,Option.bind_some,hb]
  · intro e he
    rw [bo e he,ht.preserved hv _ (I e).isLt]
    rfl

/-- The rotations surrounding SBOX1 are exactly SBOX1, SBOX2, SBOX3 and SBOX4. -/
theorem substituted_byte (x : BitVec 64) (j : Nat) (hj : j < 8) :
    (let a := if preChosen j then (byte x j).rotateLeft 1 else byte x j
     let b := Spec.Camellia.sbox1 a
     let c := if leftChosen j then b.rotateLeft 1 else b
     if rightChosen j then c.rotateLeft 7 else c) = substitutedByte x j := by
  interval_cases j <;> rfl

/-- `rotateIn`: the bytes through `SBOX4` rotated. -/
theorem rotateIn_run (s : State) (hm : Masks s) :
    ∃ t, runBlock isa rotateIn s = some t ∧ t.gpr .x10 = rotIn (s.gpr .x10) ∧
      (∀ r, r ∉ [.x10,.x11,.x12,.x16] → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let a := s.write .x .x11 (s.read .x .x10 &&& s.read .x .x0)
  let b := a.write .x .x12 (a.read .x .x3 &&& (a.read .x .x10).rotateRight 63)
  let c := b.write .x .x16 (b.read .x .x4 &&& (b.read .x .x10).rotateRight 7)
  let d := c.write .x .x11 (c.read .x .x11 ||| c.read .x .x12)
  let t := d.write .x .x10 (d.read .x .x11 ||| d.read .x .x16)
  refine ⟨t,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · rfl
  · simp only [t,d,c,b,a,State.read,Size.bits,gpr_write,BitVec.setWidth_eq,↓reduceIte,reduceCtorEq,
      hm.1,hm.2.1,hm.2.2.1,rotIn]
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [t,d,c,b,a,gpr_write_of_ne _ _ _ hr.1,gpr_write_of_ne _ _ _ hr.2.1,
      gpr_write_of_ne _ _ _ hr.2.2.1,gpr_write_of_ne _ _ _ hr.2.2.2]

/-- `rotateOut`: the bytes through `SBOX2` and `SBOX3` rotated. -/
theorem rotateOut_run (s : State) (hm : Masks s) :
    ∃ t, runBlock isa rotateOut s = some t ∧ t.gpr .x10 = rotOut (s.gpr .x10) ∧
      (∀ r, r ∉ [.x10,.x11,.x12,.x16,.x17] → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let a := s.write .x .x11 (s.read .x .x10 &&& s.read .x .x9)
  let b := a.write .x .x12 (a.read .x .x13 &&& (a.read .x .x10).rotateRight 63)
  let c := b.write .x .x16 (b.read .x .x14 &&& (b.read .x .x10).rotateRight 7)
  let d := c.write .x .x17 (c.read .x .x15 &&& (c.read .x .x10).rotateRight 1)
  let e := d.write .x .x10 (d.read .x .x4 &&& (d.read .x .x10).rotateRight 8)
  let f := e.write .x .x17 (e.read .x .x17 ||| (e.read .x .x10).rotateRight 49)
  let g := f.write .x .x11 (f.read .x .x11 ||| f.read .x .x12)
  let h := g.write .x .x11 (g.read .x .x11 ||| g.read .x .x16)
  let t := h.write .x .x10 (h.read .x .x11 ||| h.read .x .x17)
  refine ⟨t,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · rfl
  · simp only [t,h,g,f,e,d,c,b,a,State.read,Size.bits,gpr_write,BitVec.setWidth_eq,↓reduceIte,reduceCtorEq,
      hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.1,hm.2.2.2.2.2.1,hm.2.2.2.2.2.2,rotOut]
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [t,h,g,f,e,d,c,b,a,gpr_write_of_ne _ _ _ hr.1,gpr_write_of_ne _ _ _ hr.2.1,
      gpr_write_of_ne _ _ _ hr.2.2.1,gpr_write_of_ne _ _ _ hr.2.2.2.1,gpr_write_of_ne _ _ _ hr.2.2.2.2]

/-- The complete constant-time substitution preserves the register-resident table. -/
theorem substitute_run (s : State) (hc : Constants s) (hm : Masks s) (ht : Table s) :
    ∃ t, runBlock isa substitute s = some t ∧
      t.gpr .x10 = substituted (s.gpr .x10) ∧
      (∀ r, r ∉ [.x10,.x11,.x12,.x16,.x17] → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
      (∀ v, v ∉ [.v0,.v1,.v2,.v3] → t.v v = s.v v) := by
  obtain ⟨p,pe,pv,pg,pm,prd,pwr,psp,pvec⟩ := rotateIn_run s hm
  have pc : Constants p := by simpa only [Constants,pvec] using hc
  have pt : Table p := by simpa only [Table,pvec] using ht
  let a := p.setV .v0 (ofVDwords (p.gpr .x10) (p.gpr .x10))
  have av : VOnly [.v0,.v1,.v2,.v3] p a := VOnly.setV p (by simp) _
  obtain ⟨c,ce,cb,cv⟩ := lookup_run a (pc.preserved av) (pt.preserved av)
  have ac := av.trans cv
  let g := c.write .x .x10 ((c.v .v0).extractLsb' 0 64)
  have word : g.gpr .x10 = packed fun j => Spec.Camellia.sbox1 (byte (rotIn (s.gpr .x10)) j) := by
    rw [show g.gpr .x10 = (c.v .v0).extractLsb' 0 64 by
      simp only [g,gpr_write_self,Size.bits,BitVec.setWidth_eq]]
    apply low64_eq_packed
    intro j hj
    rw [cb j (by omega_using [hj]),show a.v .v0 = ofVDwords (p.gpr .x10) (p.gpr .x10) from rfl,
      dup_byte _ j (by omega_using [hj]),Nat.mod_eq_of_lt hj,pv]
  have gother : ∀ r, r ∉ [.x10,.x11,.x12,.x16] → g.gpr r = s.gpr r := by
    intro r hr
    have h10 : r ≠ .x10 := fun h => hr (by rw [h]; exact List.mem_cons_self)
    rw [show g.gpr r = c.gpr r from gpr_write_of_ne _ _ _ h10,ac.gpr,pg r hr]
  have gm : Masks g := hm.of_regs fun r hr => gother r (by revert r; decide)
  obtain ⟨t,te,tv,tg,tm,trd,twr,tsp,tvec⟩ := rotateOut_run g gm
  refine ⟨t,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hdup : runBlock isa [.vop (.dup .d2 .v0 .x10)] p = some a := rfl
    have eq : substitute = rotateIn ++ ([.vop (.dup .d2 .v0 .x10)] ++
        ((indices ++ VG.Impl.Tbl.AArch64.select true) ++ ([.umov .x .x10 .v0 0] ++ rotateOut))) := by
      simp only [substitute,List.append_assoc]
    rw [eq,VG.Interleave.runBlock_append,pe,Option.bind_some,
      VG.Interleave.runBlock_append,hdup,Option.bind_some,
      VG.Interleave.runBlock_append,ce,Option.bind_some,
      VG.Interleave.runBlock_append,runBlock_cons]
    rw [show exec (.umov .x .x10 .v0 0) c = some g by simp [exec,Size.bits,g]]
    rw [runStep_some,runBlock_nil,Option.bind_some,te]
  · rw [tv,word,substituted]
    refine eq_packed _ _ fun j hj => ?_
    rw [rotOut_byte _ j hj,byte_packed _ j hj,rotIn_byte _ j hj]
    exact substituted_byte _ j hj
  · intro r hr
    have h4 : r ∉ [.x10,.x11,.x12,.x16] := fun h => hr (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
      rcases h with h | h | h | h <;> simp [h])
    rw [tg r hr,gother r h4]
  · rw [tm]; exact ac.mem.trans pm
  · rw [trd]; exact ac.rd.trans prd
  · rw [twr]; exact ac.wr.trans pwr
  · rw [tsp]; change c.sp = s.sp; rw [ac.1,psp]
  · intro v hv
    rw [tvec]; change c.v v = s.v v; rw [ac.2 v hv,pvec]

end VG.Proof.Camellia.AArch64.Serial

end

/-! ### `Camellia.AArch64.Serial.Round`, which only this module used -/

section

/-! ### `Camellia.AArch64.Serial.Linear`, which only this module used -/

section

/-! # Scalar execution of Camellia's byte diffusion -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.AArch64.RegUpd
open VG.Impl.Camellia.AArch64.Serial
open VG.Proof.Camellia.Serial

theorem linear_run (s : State) :
    ∃ t, runBlock isa linear s = some t ∧
      t.gpr .x10 = linearWord (s.gpr .x10) ∧
      (∀ r, r ∉ [.x10,.x11,.x12,.x16,.x17] → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let a := s.write .x .x11 (s.read .x .x10 >>> 32)
  let b := a.write .w .x12 (a.read .w .x10 + (0 : BitVec 32))
  let c := b.write .w .x16 (b.read .w .x11 ^^^ (b.read .w .x11).rotateRight 8)
  let d := c.write .w .x16 (c.read .w .x16 ^^^ (c.read .w .x11).rotateRight 16)
  let e := d.write .w .x17 ((d.read .w .x12 ++ d.read .w .x12).extractLsb' 8 32)
  let f := e.write .w .x17 (e.read .w .x17 ^^^ (e.read .w .x12).rotateRight 16)
  let g := f.write .w .x17 (f.read .w .x17 ^^^ (f.read .w .x12).rotateRight 24)
  let h := g.write .w .x16 (g.read .w .x16 ^^^ g.read .w .x17)
  let i := h.write .w .x12 (h.read .w .x11 ^^^ (h.read .w .x11).rotateRight 24)
  let j := i.write .w .x12 (i.read .w .x12 ^^^ i.read .w .x17)
  let k := j.write .x .x10 (j.read .x .x16 <<< 32)
  let t := k.write .x .x10 (k.read .x .x10 ||| k.read .x .x12)
  refine ⟨t,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · rfl
  · simp only [t,k,j,i,h,g,f,e,d,c,b,a,State.read,Size.bits,gpr_write,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,
      ↓reduceIte,reduceCtorEq]
    simp only [extract_self _ 8 (by decide)]
    rw [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
    simp only [BitVec.setWidth_eq]
    simp only [show ∀ x : BitVec 32, x + (0 : BitVec 32) = x from
      fun x => BitVec.add_zero x,linearWord]
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp only [t,k,j,i,h,g,f,e,d,c,b,a,gpr_write_of_ne _ _ _ hr.1,
      gpr_write_of_ne _ _ _ hr.2.1,gpr_write_of_ne _ _ _ hr.2.2.1,
      gpr_write_of_ne _ _ _ hr.2.2.2.1,gpr_write_of_ne _ _ _ hr.2.2.2.2]

end VG.Proof.Camellia.AArch64.Serial

end

end

/-! # Scalar Feistel rounds with the register substitution table -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.AArch64.RegUpd
open VG.Impl.Camellia.AArch64.Serial
open VG.Proof.Camellia.Serial

theorem mixKey_run {s : State} {a : Reg} {k : Nat}
    (ha8 : a ≠ .x8) (hk : k < 34)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 8) :
    ∃ t, runBlock isa (mixKey a k) s = some t ∧
      t.gpr .x10 = s.gpr a ^^^ rev64 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 64) ∧
      (∀ r, r ≠ .x8 → r ≠ .x10 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let u := s.write .x .x8 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 64)
  let v := u.write .x .x8 (rev64 (u.gpr .x8))
  let t := v.write .x .x10 (v.read .x a ^^^ v.read .x .x8)
  refine ⟨t,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · rw [mixKey,runBlock_cons,exec_ldr_x ⟨by omega_using [],by omega_using [hk]⟩ hr,runStep_some,
      runBlock_cons,exec_rev,runStep_some,runBlock_cons,exec_logic,runStep_some,runBlock_nil]
    rfl
  · simp only [t,v,u,gpr_write_self,State.read,Size.bits,BitVec.setWidth_eq,
      gpr_write_of_ne _ _ _ ha8]
  · intro r h8 h10
    simp only [t,v,u,gpr_write_of_ne _ _ _ h8,gpr_write_of_ne _ _ _ h10]

/-- One F application updates only the other Feistel half and its temporary registers. -/
theorem f_run {s : State} {a b : Reg} {k : Nat}
    (ha : a = .x6 ∨ a = .x7) (hb : b = .x6 ∨ b = .x7)
    (hk : k < 34) (hc : Constants s) (hm : Masks s) (ht : Table s)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 8) :
    ∃ t, runBlock isa (f a b k) s = some t ∧
      t.gpr b = s.gpr b ^^^ Spec.Camellia.f (s.gpr a)
        (rev64 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 64)) ∧
      Constants t ∧ Masks t ∧ Table t ∧
      (∀ r, r ≠ b → r ∉ [.x8,.x10,.x11,.x12,.x16,.x17] → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  have ha8 : a ≠ .x8 := by rcases ha with rfl | rfl <;> decide
  have hb8 : b ≠ .x8 := by rcases hb with rfl | rfl <;> decide
  have hb10 : b ≠ .x10 := by rcases hb with rfl | rfl <;> decide
  have hbl : b ∉ [.x10,.x11,.x12,.x16,.x17] := by
    rcases hb with rfl | rfl <;> decide
  obtain ⟨u,ue,uv,ug,um,urd,uwr,usp,uvec⟩ := mixKey_run ha8 hk hr
  have uc : Constants u := by simpa only [Constants,uvec] using hc
  have ut : Table u := by simpa only [Table,uvec] using ht
  have umat : Masks u := hm.of_regs fun r hr => ug r (by revert r; decide) (by revert r; decide)
  obtain ⟨v,ve,vv,vg,vm,vrd,vwr,vsp,vvec⟩ := substitute_run u uc umat ut
  obtain ⟨w,we,wv,wg,wm,wrd,wwr,wsp,wvec⟩ := linear_run v
  let t := w.write .x b (w.read .x b ^^^ w.read .x .x10)
  have wb : w.read .x b = s.gpr b := by
    simp only [State.read,Size.bits,BitVec.setWidth_eq,wg _ hbl,vg _ hbl,ug _ hb8 hb10]
  have val : w.read .x .x10 = Spec.Camellia.f (s.gpr a)
      (rev64 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 64)) := by
    simp only [State.read,Size.bits,BitVec.setWidth_eq,wv,vv,uv]
    exact (f_eq _ _).symm
  have other : ∀ r, r ≠ b → r ∉ [.x8,.x10,.x11,.x12,.x16,.x17] → t.gpr r = s.gpr r := by
    intro r hr hn
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    have h5 : r ∉ [.x10,.x11,.x12,.x16,.x17] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact hn.2
    rw [gpr_write_of_ne _ _ _ hr,wg _ h5,vg _ h5,ug _ hn.1 hn.2.1]
  have tv : ∀ q, q ∉ [.v0,.v1,.v2,.v3] → t.v q = s.v q := by
    intro q hq
    rw [show t.v q = w.v q from rfl,wvec,vvec _ hq,uvec]
  have tt : Table t := by
    intro j hj
    rw [VG.AArch64.Tbl.tbyte_congr' (fun i hi => tv _ (by
      have hn := VG.AArch64.Tbl.treg_ne i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1⟩)) j hj]
    exact ht j hj
  refine ⟨t,?_,?_,?_,?_,tt,other,wm.trans (vm.trans um),
    wrd.trans (vrd.trans urd),wwr.trans (vwr.trans uwr),wsp.trans (vsp.trans usp)⟩
  · rw [f,VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,
      VG.Interleave.runBlock_append,ue,Option.bind_some,ve,Option.bind_some,we,Option.bind_some]
    rfl
  · simp only [t,gpr_write_self,Size.bits,BitVec.setWidth_eq,wb,val]
  · exact ⟨(tv _ (by decide)).trans hc.1,(tv _ (by decide)).trans hc.2.1,
      (tv _ (by decide)).trans hc.2.2⟩
  · exact hm.of_regs fun r hr => other r (by rcases hb with rfl | rfl <;> (revert r; decide)) (by revert r; decide)

end VG.Proof.Camellia.AArch64.Serial

end

end

/-! ### `Camellia.AArch64.Serial.Fl`, which only this module used -/

section

/-! # The scalar FL and inverse-FL half-word transformations -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.AArch64.RegUpd
open VG.Impl.Camellia.AArch64.Serial
open VG.Proof.Camellia.Serial

theorem rotate31 (x : BitVec 32) : x.rotateRight 31 = x.rotateLeft 1 := by
  simp only [BitVec.rotateRight_def,BitVec.rotateLeft_def,Nat.reduceMod,Nat.reduceSub]
  exact BitVec.or_comm _ _

theorem flLow_run (s : State) :
    ∃ t, runBlock isa flLow s = some t ∧
      (t.gpr .x12).setWidth 32 = (s.gpr .x12).setWidth 32 ^^^
        ((s.gpr .x10).setWidth 32 &&& (s.gpr .x16).setWidth 32).rotateLeft 1 ∧
      t.gpr .x12 = ((t.gpr .x12).setWidth 32).setWidth 64 ∧
      (∀ r, r ≠ .x11 → r ≠ .x12 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let a := s.write .w .x11 (s.read .w .x10 &&& s.read .w .x16)
  let b := a.write .w .x11 ((a.read .w .x11 ++ a.read .w .x11).extractLsb' 31 32)
  let t := b.write .w .x12 (b.read .w .x12 ^^^ b.read .w .x11)
  refine ⟨t,rfl,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · simp only [t,b,a,State.read,Size.bits,gpr_write,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,
      ↓reduceIte,reduceCtorEq,extract_self _ 31 (by decide),rotate31]
  · simp only [t,gpr_write_self,Size.bits,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
  · intro r h11 h12
    simp only [t,b,a,gpr_write_of_ne _ _ _ h11,gpr_write_of_ne _ _ _ h12]

theorem flHigh_run (s : State) :
    ∃ t, runBlock isa flHigh s = some t ∧
      (t.gpr .x10).setWidth 32 = (s.gpr .x10).setWidth 32 ^^^
        ((s.gpr .x12).setWidth 32 ||| (s.gpr .x8).setWidth 32) ∧
      t.gpr .x10 = ((t.gpr .x10).setWidth 32).setWidth 64 ∧
      (∀ r, r ≠ .x10 → r ≠ .x11 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let a := s.write .w .x11 (s.read .w .x12 ||| s.read .w .x8)
  let t := a.write .w .x10 (a.read .w .x10 ^^^ a.read .w .x11)
  refine ⟨t,rfl,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · simp only [t,a,State.read,Size.bits,gpr_write,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,
      ↓reduceIte,reduceCtorEq]
  · simp only [t,gpr_write_self,Size.bits,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
  · intro r h10 h11
    simp only [t,a,gpr_write_of_ne _ _ _ h10,gpr_write_of_ne _ _ _ h11]

theorem flInput_run {s : State} {r : Reg} {k : Nat}
    (hr : r = .x6 ∨ r = .x7) (hk : k < 34)
    (hread : InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 8) :
    ∃ t, runBlock isa (flInput r k) s = some t ∧
      t.gpr .x8 = rev64 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 64) ∧
      (t.gpr .x10).setWidth 32 = (s.gpr r >>> 32).setWidth 32 ∧
      (t.gpr .x12).setWidth 32 = (s.gpr r).setWidth 32 ∧
      (t.gpr .x16).setWidth 32 = (t.gpr .x8 >>> 32).setWidth 32 ∧
      (∀ q, q ∉ [.x8,.x10,.x12,.x16] → t.gpr q = s.gpr q) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let a := s.write .x .x8 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 64)
  let b := a.write .x .x8 (rev64 (a.read .x .x8))
  let c := b.write .x .x10 (b.read .x r >>> 32)
  let d := c.write .w .x12 (c.read .w r + (0 : BitVec 32))
  let t := d.write .x .x16 (d.read .x .x8 >>> 32)
  refine ⟨t,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · rw [flInput,runBlock_cons,exec_ldr_x ⟨by omega_using [],by omega_using [hk]⟩ hread,runStep_some]
    rfl
  · simp only [t,d,c,b,a,gpr_write,State.read,Size.bits,BitVec.setWidth_eq,
      ↓reduceIte,reduceCtorEq]
  · rcases hr with rfl | rfl <;>
      simp only [t,d,c,b,a,gpr_write,State.read,Size.bits,BitVec.setWidth_eq,
        ↓reduceIte,reduceCtorEq]
  · rcases hr with rfl | rfl <;>
      simp only [t,d,c,b,a,gpr_write,State.read,Size.bits,BitVec.setWidth_eq,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
        show ∀ x : BitVec 32, x + (0 : BitVec 32) = x from fun x => BitVec.add_zero x,
        ↓reduceIte,reduceCtorEq]
  · simp only [t,d,c,b,a,gpr_write,State.read,Size.bits,BitVec.setWidth_eq,
      ↓reduceIte,reduceCtorEq]
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hq
    simp only [t,d,c,b,a,gpr_write_of_ne _ _ _ hq.1,
      gpr_write_of_ne _ _ _ hq.2.1,gpr_write_of_ne _ _ _ hq.2.2.1,
      gpr_write_of_ne _ _ _ hq.2.2.2]

theorem joinHalves_run {s : State} {r : Reg} (hr : r ≠ .x12)
    (hi : s.gpr .x10 = ((s.gpr .x10).setWidth 32).setWidth 64)
    (hl : s.gpr .x12 = ((s.gpr .x12).setWidth 32).setWidth 64) :
    ∃ t, runBlock isa (joinHalves r) s = some t ∧
      t.gpr r = (s.gpr .x10).setWidth 32 ++ (s.gpr .x12).setWidth 32 ∧
      (∀ q, q ≠ r → t.gpr q = s.gpr q) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let a := s.write .x r (s.read .x .x10 <<< 32)
  let t := a.write .x r (a.read .x r ||| a.read .x .x12)
  refine ⟨t,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · simp only [t,a,gpr_write_self,State.read,Size.bits,BitVec.setWidth_eq,
      gpr_write_of_ne _ _ _ hr.symm]
    rw [hi,hl,← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
    simp only [BitVec.setWidth_eq,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  · intro q hq
    simp only [t,a,gpr_write_of_ne _ _ _ hq]

theorem fl_run {s : State} {r : Reg} {k : Nat} (inv : Bool)
    (hr : r = .x6 ∨ r = .x7) (hk : k < 34)
    (hread : InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 8) :
    ∃ t, runBlock isa (fl r k inv) s = some t ∧
      t.gpr r = (if inv then Spec.Camellia.flinv else Spec.Camellia.fl) (s.gpr r)
        (rev64 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 64)) ∧
      (∀ q, q ≠ r → q ∉ [.x8,.x10,.x11,.x12,.x16] → t.gpr q = s.gpr q) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  obtain ⟨u,ue,u8,u10,u12,u16,ug,um,urd,uwr,usp,uvec⟩ := flInput_run hr hk hread
  have hr12 : r ≠ .x12 := by rcases hr with rfl | rfl <;> decide
  cases inv
  case false =>
    obtain ⟨v,ve,vl,vzero,vg,vm,vrd,vwr,vsp,vvec⟩ := flLow_run u
    obtain ⟨w,we,wh,wzero,wg,wm,wrd,wwr,wsp,wvec⟩ := flHigh_run v
    have wlow : w.gpr .x12 = ((w.gpr .x12).setWidth 32).setWidth 64 := by
      rw [wg _ (by decide) (by decide)]
      exact vzero
    obtain ⟨t,te,tr,tg,tm,trd,twr,tsp,tvec⟩ := joinHalves_run hr12 wzero wlow
    have vl' : (v.gpr .x12).setWidth 32 = (s.gpr r).setWidth 32 ^^^
        ((s.gpr r >>> 32).setWidth 32 &&&
          (rev64 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 64) >>> 32).setWidth 32).rotateLeft 1 := by
      rw [vl,u12,u10,u16,u8]
    have wh' : (w.gpr .x10).setWidth 32 = (s.gpr r >>> 32).setWidth 32 ^^^
        ((v.gpr .x12).setWidth 32 |||
          (rev64 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 64)).setWidth 32) := by
      rw [wh,vg .x10 (by decide) (by decide),vg .x8 (by decide) (by decide),u10,u8]
    refine ⟨t,?_,?_,?_,tm.trans (wm.trans (vm.trans um)),
      trd.trans (wrd.trans (vrd.trans urd)),twr.trans (wwr.trans (vwr.trans uwr)),
      tsp.trans (wsp.trans (vsp.trans usp)),tvec.trans (wvec.trans (vvec.trans uvec))⟩
    · change runBlock isa (flInput r k ++ (flLow ++ flHigh) ++ joinHalves r) s = some t
      rw [VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,ue,Option.bind_some,
        VG.Interleave.runBlock_append,ve,Option.bind_some,we,Option.bind_some,te]
    · rw [tr,wh',wg _ (by decide) (by decide),vl']
      rfl
    · intro q hqr hn
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
      rw [tg _ hqr,wg _ hn.2.1 hn.2.2.1,vg _ hn.2.2.1 hn.2.2.2.1,
        ug _ (by
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
          exact ⟨hn.1,hn.2.1,hn.2.2.2⟩)]
  case true =>
    obtain ⟨v,ve,vh,vzero,vg,vm,vrd,vwr,vsp,vvec⟩ := flHigh_run u
    obtain ⟨w,we,wl,wzero,wg,wm,wrd,wwr,wsp,wvec⟩ := flLow_run v
    have whigh : w.gpr .x10 = ((w.gpr .x10).setWidth 32).setWidth 64 := by
      rw [wg _ (by decide) (by decide)]
      exact vzero
    obtain ⟨t,te,tr,tg,tm,trd,twr,tsp,tvec⟩ := joinHalves_run hr12 whigh wzero
    have vh' : (v.gpr .x10).setWidth 32 = (s.gpr r >>> 32).setWidth 32 ^^^
        ((s.gpr r).setWidth 32 |||
          (rev64 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 64)).setWidth 32) := by
      rw [vh,u10,u12,u8]
    have wl' : (w.gpr .x12).setWidth 32 = (s.gpr r).setWidth 32 ^^^
        ((v.gpr .x10).setWidth 32 &&&
          (rev64 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*k)) 64) >>> 32).setWidth 32).rotateLeft 1 := by
      rw [wl,vg .x12 (by decide) (by decide),vg .x16 (by decide) (by decide),u12,u16,u8]
    refine ⟨t,?_,?_,?_,tm.trans (wm.trans (vm.trans um)),
      trd.trans (wrd.trans (vrd.trans urd)),twr.trans (wwr.trans (vwr.trans uwr)),
      tsp.trans (wsp.trans (vsp.trans usp)),tvec.trans (wvec.trans (vvec.trans uvec))⟩
    · change runBlock isa (flInput r k ++ (flHigh ++ flLow) ++ joinHalves r) s = some t
      rw [VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,ue,Option.bind_some,
        VG.Interleave.runBlock_append,ve,Option.bind_some,we,Option.bind_some,te]
    · rw [tr,wl',wg _ (by decide) (by decide),vh']
      rfl
    · intro q hqr hn
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
      rw [tg _ hqr,wg _ hn.2.2.1 hn.2.2.2.1,vg _ hn.2.1 hn.2.2.1,
        ug _ (by
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
          exact ⟨hn.1,hn.2.1,hn.2.2.2⟩)]

end VG.Proof.Camellia.AArch64.Serial

end

end

/-! # Six-round groups using the existing word-oriented Camellia model -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64
open VG.Impl.Camellia.AArch64.Serial

def written : List Reg := [.x6,.x7,.x8,.x10,.x11,.x12,.x16,.x17]

def halves (s : State) : BitVec 64 × BitVec 64 := (s.gpr .x6,s.gpr .x7)

def keyWord (s : State) (j : Nat) : BitVec 64 :=
  rev64 (s.mem.readW (s.gpr .x2 + BitVec.ofNat 64 (256+8*j)) 64)

theorem pair_run (s : State) (k : Nat) (hk : k+1 < 34)
    (hc : Constants s) (hm : Masks s) (ht : Table s)
    (hr : ∀ j < 34, InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 (256+8*j)) 8) :
    ∃ t, runBlock isa (roundPair k) s = some t ∧
      halves t = VG.Proof.Camellia.pair (keyWord s k) (keyWord s (k+1)) (halves s) ∧
      Constants t ∧ Masks t ∧ Table t ∧
      (∀ r, r ∉ written → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  obtain ⟨u,ue,uv,uc,um,ut,ug,umem,urd,uwr,usp⟩ :=
    f_run (a := .x6) (b := .x7) (Or.inl rfl) (Or.inr rfl) (by omega_using [hk]) hc hm ht (hr k (by omega_using [hk]))
  have ur : InRegions (u.rd ++ u.wr) (u.gpr .x2 + BitVec.ofNat 64 (256+8*(k+1))) 8 := by
    rw [urd,uwr,ug .x2 (by decide) (by decide)]
    exact hr (k+1) hk
  obtain ⟨v,ve,vv,vc,vm,vt,vg,vmem,vrd,vwr,vsp⟩ :=
    f_run (a := .x7) (b := .x6) (Or.inr rfl) (Or.inl rfl) hk uc um ut ur
  refine ⟨v,?_,?_,vc,vm,vt,?_,vmem.trans umem,vrd.trans urd,vwr.trans uwr,vsp.trans usp⟩
  · rw [roundPair,VG.Interleave.runBlock_append,ue,Option.bind_some,ve]
  · simp only [halves,VG.Proof.Camellia.pair,keyWord]
    rw [vv,vg .x7 (by decide) (by decide),uv,ug .x6 (by decide) (by decide),
      umem,ug .x2 (by decide) (by decide)]
  · intro r hr
    have h6 : r ≠ .x6 := fun h => hr (h ▸ (by decide : Reg.x6 ∈ written))
    have h7 : r ≠ .x7 := fun h => hr (h ▸ (by decide : Reg.x7 ∈ written))
    have hrest : r ∉ [.x8,.x10,.x11,.x12,.x16,.x17] := by
      intro h
      apply hr
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (vg r h6 hrest).trans (ug r h7 hrest)

def pairs (K : Nat → BitVec 64) (k n : Nat) (d : BitVec 64 × BitVec 64) :
    BitVec 64 × BitVec 64 :=
  (List.range n).foldl (fun d i => VG.Proof.Camellia.pair (K (k+2*i)) (K (k+2*i+1)) d) d

theorem pairs_succ (K : Nat → BitVec 64) (k n : Nat) (d : BitVec 64 × BitVec 64) :
    pairs K k (n+1) d = VG.Proof.Camellia.pair (K (k+2*n)) (K (k+2*n+1)) (pairs K k n d) := by
  simp only [pairs,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem pairs_run (s : State) (k n : Nat) (hk : k+2*n ≤ 34)
    (hc : Constants s) (hm : Masks s) (ht : Table s)
    (hr : ∀ j < 34, InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 (256+8*j)) 8) :
    ∃ t, runBlock isa ((List.range n).flatMap fun j => roundPair (k+2*j)) s = some t ∧
      halves t = pairs (keyWord s) k n (halves s) ∧
      Constants t ∧ Masks t ∧ Table t ∧
      (∀ r, r ∉ written → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  induction n with
  | zero => exact ⟨s,rfl,rfl,hc,hm,ht,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,ue,uv,uc,um,ut,ug,umem,urd,uwr,usp⟩ := ih (by omega_using [hk])
    have ur : ∀ j < 34, InRegions (u.rd ++ u.wr) (u.gpr .x2 + BitVec.ofNat 64 (256+8*j)) 8 := by
      intro j hj
      rw [urd,uwr,ug .x2 (by decide)]
      exact hr j hj
    obtain ⟨v,ve,vv,vc,vm,vt,vg,vmem,vrd,vwr,vsp⟩ := pair_run u (k+2*n) (by omega_using [hk]) uc um ut ur
    refine ⟨v,?_,?_,vc,vm,vt,fun r h => (vg r h).trans (ug r h),
      vmem.trans umem,vrd.trans urd,vwr.trans uwr,vsp.trans usp⟩
    · rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        VG.Interleave.runBlock_append,ue,Option.bind_some,ve]
    · rw [vv,pairs_succ,uv]
      simp only [keyWord,umem,ug .x2 (by decide),Nat.add_assoc]

theorem six_run (s : State) (k : Nat) (hk : k+6 ≤ 34)
    (hc : Constants s) (hm : Masks s) (ht : Table s)
    (hr : ∀ j < 34, InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 (256+8*j)) 8) :
    ∃ t, runBlock isa (six k) s = some t ∧
      halves t = pairs (keyWord s) k 3 (halves s) ∧
      Constants t ∧ Masks t ∧ Table t ∧
      (∀ r, r ∉ written → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp :=
  pairs_run s k 3 hk hc hm ht hr

theorem flPair_run (s : State) (k : Nat) (hk : k+1 < 34)
    (hc : Constants s) (hm : Masks s) (ht : Table s)
    (hr : ∀ j < 34, InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 (256+8*j)) 8) :
    ∃ t, runBlock isa (flPair k) s = some t ∧
      halves t = (Spec.Camellia.fl (s.gpr .x6) (keyWord s k),
        Spec.Camellia.flinv (s.gpr .x7) (keyWord s (k+1))) ∧
      Constants t ∧ Masks t ∧ Table t ∧
      (∀ r, r ∉ written → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  obtain ⟨u,ue,uv,ug,umem,urd,uwr,usp,uvec⟩ :=
    fl_run false (r := .x6) (Or.inl rfl) (by omega_using [hk]) (hr k (by omega_using [hk]))
  have ur : InRegions (u.rd ++ u.wr) (u.gpr .x2 + BitVec.ofNat 64 (256+8*(k+1))) 8 := by
    rw [urd,uwr,ug .x2 (by decide) (by decide)]
    exact hr (k+1) hk
  obtain ⟨v,ve,vv,vg,vmem,vrd,vwr,vsp,vvec⟩ :=
    fl_run true (r := .x7) (Or.inr rfl) hk ur
  have other : ∀ r, r ∉ written → v.gpr r = s.gpr r := by
    intro r hr
    have h6 : r ≠ .x6 := fun h => hr (h ▸ (by decide : Reg.x6 ∈ written))
    have h7 : r ≠ .x7 := fun h => hr (h ▸ (by decide : Reg.x7 ∈ written))
    have hrest : r ∉ [.x8,.x10,.x11,.x12,.x16] := by
      simp only [written,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1⟩
    exact (vg r h7 hrest).trans (ug r h6 hrest)
  have tv : v.v = s.v := vvec.trans uvec
  refine ⟨v,?_,?_,?_,?_,?_,other,vmem.trans umem,vrd.trans urd,vwr.trans uwr,vsp.trans usp⟩
  · rw [flPair,VG.Interleave.runBlock_append,ue,Option.bind_some,ve]
  · simp only [halves]
    rw [vg .x6 (by decide) (by decide),uv,vv,ug .x7 (by decide) (by decide),
      umem,ug .x2 (by decide) (by decide)]
    rfl
  · simpa only [Constants,tv] using hc
  · exact hm.of_regs fun r hr => other r (by revert r; decide)
  · simpa only [Table,tv] using ht

end VG.Proof.Camellia.AArch64.Serial
