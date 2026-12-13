module

public import VerifiedGarbage.Impl.Rsa.X86_64.CrtIfma
public import VerifiedGarbage.Proof.Bignum.Amm52
public import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.ESym
public import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd


/-! ## Bignum.X86_64.Ifma.CarryMask -/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.Ifma

variable {w : Nat}

def carryBit (g p : BitVec w) : Nat → Bool
  | 0 => false
  | i + 1 => g.getLsbD i || (p.getLsbD i && carryBit g p i)

private theorem shifted_succ (g : BitVec w) {i : Nat} (hi : i + 1 < w) :
    (g <<< 1).getLsbD (i + 1) = g.getLsbD i := by
  have h : ¬ i + 1 < 1 := by omega
  simp only [BitVec.getLsbD_shiftLeft, hi, h, decide_true, decide_false, Bool.not_false,
    Bool.true_and, Nat.add_sub_cancel]

private theorem addCarry (g p : BitVec w) {i : Nat} (hi : i < w)
    (disjoint : ∀ j < i, (g.getLsbD j && p.getLsbD j) = false) :
    (((g <<< 1).getLsbD i && BitVec.carry i p (g <<< 1) false) = false) ∧
    ((g <<< 1).getLsbD i || BitVec.carry i p (g <<< 1) false) = carryBit g p i := by
  induction i with
  | zero => simp [carryBit]
  | succ i ih =>
    obtain ⟨h, e⟩ := ih (Nat.lt_trans (Nat.lt_succ_self _) hi) (fun j hj => disjoint j (by omega))
    rw [shifted_succ g hi, BitVec.carry_succ, carryBit, ← e]
    have key : ∀ g p b c : Bool, (b && c) = false → (g && p) = false →
        ((g && Bool.atLeastTwo p b c) = false) ∧ (g || Bool.atLeastTwo p b c) = (g || (p && (b || c))) := by decide
    exact key _ _ _ _ h (disjoint i (Nat.lt_succ_self i))

theorem getLsbD_carryMask (g p : BitVec w) {i : Nat} (hi : i < w)
    (disjoint : ∀ j < i, (g.getLsbD j && p.getLsbD j) = false) :
    ((p + (g <<< 1)) ^^^ p).getLsbD i = carryBit g p i := by
  obtain ⟨h, e⟩ := addCarry g p hi disjoint
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi, ← e]
  have key : ∀ p b c : Bool, (b && c) = false → ((p ^^ (b ^^ c)) ^^ p) = (b || c) := by decide
  exact key _ _ _ h

open VG.Proof.Bignum.Amm52

/-- The preceding limb's high bits, or zero at the first limb. -/
def priorHigh (L : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => L j / 2 ^ 52

/-- Add each high part to the following low part, in parallel. -/
def provisional (L : Nat → Nat) (j : Nat) : Nat := L j % 2 ^ 52 + priorHigh L j

/-- One-bit carries of the provisional limbs. -/
def extraCarry (L : Nat → Nat) : Nat → Bool
  | 0 => false
  | j + 1 => decide (2 ^ 52 ≤ provisional L j) ||
      (decide (provisional L j = 2 ^ 52 - 1) && extraCarry L j)

theorem carryIn_eq_high_add (L : Nat → Nat) (j : Nat) (hL : ∀ i < j, L i < 2 ^ 63) :
    carryIn L j = priorHigh L j + (extraCarry L j).toNat := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [carryIn, ih (fun i hi => hL i (by omega)), priorHigh, extraCarry]
    have hp : priorHigh L j < 2048 := by
      cases j with
      | zero => simp [priorHigh]
      | succ j =>
        change L j / 4503599627370496 < 2048
        have h := hL j (by omega)
        omega
    have hm := Nat.mod_lt (L j) (show 0 < 2 ^ 52 by decide)
    have h := Nat.mod_add_div (L j) (2 ^ 52)
    simp only [provisional]
    cases hc : extraCarry L j <;> by_cases hg : 2 ^ 52 ≤ L j % 2 ^ 52 + priorHigh L j <;>
      by_cases he : L j % 2 ^ 52 + priorHigh L j = 2 ^ 52 - 1 <;>
      simp [hg, he] <;> omega

theorem carried_eq_provisional (L : Nat → Nat) (j : Nat) (hL : ∀ i < j, L i < 2 ^ 63) :
    carried L j = (provisional L j + (extraCarry L j).toNat) % 2 ^ 52 := by
  rw [carried, carryIn_eq_high_add L j hL]
  simp only [provisional]
  omega

/-- Use the generate and propagate masks to recover the one-bit carry
into any represented limb. -/
theorem carryMask_eq_extraCarry (L : Nat → Nat) (g p : BitVec w) {i : Nat} (hi : i < w)
    (hg : ∀ j < i, g.getLsbD j = decide (2 ^ 52 ≤ provisional L j))
    (hp : ∀ j < i, p.getLsbD j = decide (provisional L j = 2 ^ 52 - 1)) :
    ((p + (g <<< 1)) ^^^ p).getLsbD i = extraCarry L i := by
  have hd : ∀ j < i, (g.getLsbD j && p.getLsbD j) = false := by
    intro j hj
    rw [hg j hj, hp j hj]
    by_cases h : provisional L j = 2 ^ 52 - 1 <;> simp [h]
  rw [getLsbD_carryMask g p hi hd]
  clear hd
  induction i with
  | zero => rfl
  | succ j ih =>
    have hj : j < w := by omega
    rw [carryBit, extraCarry, hg j (by omega), hp j (by omega), ih hj
      (fun k hk => hg k (by omega)) (fun k hk => hp k (by omega))]

private theorem carryMaskByte_test (i : Nat) (hi : i < 64) :
    (0x01010101 : BitVec 64).getLsbD i = decide (i = 0 ∨ i = 8 ∨ i = 16 ∨ i = 24) := by
  exact (show ∀ j : Fin 64, (0x01010101 : BitVec 64).getLsbD j.val =
    decide (j.val = 0 ∨ j.val = 8 ∨ j.val = 16 ∨ j.val = 24) from by decide) ⟨i, hi⟩

/-- Extract the four bits one byte apart and pack them into the low nibble. -/
theorem compactCarryBits_bit (x : BitVec 64) {j : Nat} (hj : j < 4) :
    (((((x &&& 0x01010101) * 0x01020408) >>> 24) &&& 15).getLsbD j) = x.getLsbD (8 * j) := by
  let a0 := x.getLsbD 0
  let a1 := x.getLsbD 8
  let a2 := x.getLsbD 16
  let a3 := x.getLsbD 24
  let placed := fun (b0 b1 b2 b3 : Bool) =>
    BitVec.ofNat 64 (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)
  have hb : ∀ (b0 b1 b2 b3 : Bool) (i : Fin 64),
      (placed b0 b1 b2 b3).getLsbD i.val =
        (if i.val = 0 then b0 else if i.val = 8 then b1 else if i.val = 16 then b2
          else if i.val = 24 then b3 else false) := by decide +kernel
  have hp : x &&& 0x01010101 = placed a0 a1 a2 a3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, carryMaskByte_test i hi, hb _ _ _ _ ⟨i, hi⟩]
    by_cases h0 : i = 0
    · subst h0; exact Bool.and_true _
    by_cases h1 : i = 8
    · subst h1; exact Bool.and_true _
    by_cases h2 : i = 16
    · subst h2; exact Bool.and_true _
    by_cases h3 : i = 24
    · subst h3; exact Bool.and_true _
    simp only [h0, h1, h2, h3, or_false, decide_false, Bool.and_false, ↓reduceIte]
  have hc : ∀ (b0 b1 b2 b3 : Bool) (i : Fin 4),
      (((((placed b0 b1 b2 b3) * 0x01020408) >>> 24) &&& 15).getLsbD i.val) =
        (if i.val = 0 then b0 else if i.val = 1 then b1 else if i.val = 2 then b2 else b3) := by decide +kernel
  rw [hp, hc _ _ _ _ ⟨j, hj⟩]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

/-- The spread row occupies bits `row + 8 * lane` and no others. -/
theorem spreadCarryMask_shifted (x : BitVec 32) (hx : x.toNat < 16)
    {row i : Nat} (hr : row < 8) (hi : i < 32) :
    ((((x * 0x00204081) &&& 0x01010101) <<< row).getLsbD i) =
      (decide (i % 8 = row) && x.getLsbD (i / 8)) := by
  have h : ∀ (a : Fin 16) (r : Fin 8) (k : Fin 32),
      ((((BitVec.ofNat 32 a.val * 0x00204081) &&& 0x01010101) <<< r.val).getLsbD k.val) =
        (decide (k.val % 8 = r.val) && (BitVec.ofNat 32 a.val).getLsbD (k.val / 8)) := by
    decide +kernel
  have e : BitVec.ofNat 32 x.toNat = x := by simp
  simpa only [e] using h ⟨x.toNat, hx⟩ ⟨row, hr⟩ ⟨i, hi⟩

/-- A carry out of the final limb is one bit. Disjoint masks and
zero bits above the 32 limbs exclude a second carry at bit 33. -/
theorem carryMask_high_word (g p : BitVec 64)
    (hg : ∀ i ≥ 32, g.getLsbD i = false) (hp : ∀ i ≥ 32, p.getLsbD i = false)
    (hd : ∀ i < 32, (g.getLsbD i && p.getLsbD i) = false) :
    (((p + (g <<< 1)) ^^^ p) >>> 32) =
      (BitVec.ofBool (((p + (g <<< 1)) ^^^ p).getLsbD 32)).setWidth 64 := by
  have hh := (addCarry g p (i := 32) (by decide) hd).1
  have hg' (i : Nat) (hi : 33 ≤ i) : (g <<< 1).getLsbD i = false := by
    simp only [BitVec.getLsbD_shiftLeft, hg (i - 1) (by omega), Bool.and_false]
  have h33 : BitVec.carry 33 p (g <<< 1) false = false := by
    rw [show 33 = 32 + 1 by decide, BitVec.carry_succ, hp 32 (by decide)]
    simpa only [Bool.atLeastTwo_false_left] using hh
  have hz (i : Nat) : BitVec.carry (i + 33) p (g <<< 1) false = false := by
    induction i with
    | zero => exact h33
    | succ i ih =>
      rw [show i + 1 + 33 = (i + 33) + 1 by omega, BitVec.carry_succ,
        hp _ (by omega), hg' _ (by omega), ih]
      rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h0 : i = 0
  · subst i
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool, Nat.add_zero,
      Nat.reduceLT, decide_true, Bool.true_and]
  · have hz' : BitVec.carry (32 + i) p (g <<< 1) false = false := by
      rw [show 32 + i = (i - 1) + 33 by omega]
      exact hz _
    have hb : ((p + (g <<< 1)) ^^^ p).getLsbD (32 + i) = false := by
      by_cases hj : 32 + i < 64
      · rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hj, hp _ (by omega), hg' _ (by omega), hz']
        rfl
      · exact BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [BitVec.getLsbD_ushiftRight, hb, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool, h0,
      decide_false, Bool.false_and, Bool.and_false]

end VG.Proof.Bignum.X86_64.Ifma

end

/-! ## Bignum.X86_64.Ifma.CarryRegs -/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.Ifma

open VG VG.X86_64 VG.Impl.Rsa.X86_64.CrtIfma

/-- Vector and scalar constants that are live across both carry passes. -/
def carrySetup (s : State) : State :=
  let s := s.setReg .r12 mask52
  let s := (EOp.vmovq (vreg 24) .r12).exec s
  let s := (EOp.vpbroadcastq (vreg 24) (vreg 24)).exec s
  let s := s.setReg32 .rax 1
  let s := (EOp.vmovq (vreg 25) .rax).exec s
  let s := (EOp.vpbroadcastq (vreg 25) (vreg 25)).exec s
  let s := (EOp.bin .vpxorq (vreg 26) (vreg 26) (vreg 26)).exec s
  s.setReg32 .rsi carryRowMask

theorem initialize3072Carry_run (s : State) :
    runBlock isa initialize3072Carry s = some (carrySetup s) := by
  simp only [initialize3072Carry, runBlock_cons, runStep_some, runBlock_nil, exec,
    readSrc32, Option.map_some]
  rfl

/-- The initialized constants occupy only high vector registers, so all
sixteen accumulator rows retain their values. -/
theorem carrySetup_lo (s : State) (r : XReg) :
    (carrySetup s).vy (.lo r) = s.vy (.lo r) := rfl

theorem carrySetup_mask (s : State) :
    (carrySetup s).vy (vreg 24) = mask52 ++ mask52 ++ mask52 ++ mask52 := by
  have h : ((0 : BitVec 192) ++ mask52).extractLsb' 0 64 = mask52 :=
    qword256_low mask52 (k := 0) (by decide)
  simp [carrySetup, EOp.exec, vreg, State.setReg32, State.setReg, State.vy, State.setVy, qword256]
  let q := ((0 : BitVec 192) ++ mask52).extractLsb' 0 64
  change q ++ q ++ q ++ q = mask52 ++ mask52 ++ mask52 ++ mask52
  rw [show q = mask52 from h]

theorem carrySetup_one (s : State) :
    (carrySetup s).vy (vreg 25) = (1#64) ++ (1#64) ++ (1#64) ++ (1#64) := by
  simp [carrySetup, EOp.exec, vreg, State.setReg32, State.setReg, State.vy, State.setVy, qword256]

theorem carrySetup_zero (s : State) :
    (carrySetup s).vy (vreg 26) = 0 := by
  simp [carrySetup, EOp.exec, EBinOp.sse, lanes256, XBinOp.eval, vreg, State.vy, State.setVy,
    lane256, State.setReg32, State.setReg]

open VG.Proof.Poly1305.X86_64.Avx2 (qword_and qword_psrlq)

/-- Actual instruction semantics for the split of one stride row. -/
theorem split3072Row_run (s : State) (r high : VReg) (hr : r ≠ high) (hm : vreg 24 ≠ high)
    (hmask : ∀ k < 4, qv s (vreg 24) k = mask52) :
    ∃ t, runBlock isa (split3072Row r high) s = some t ∧
      (∀ k < 4, qv t r k = qv s r k &&& mask52) ∧
      (∀ k < 4, qv t high k = qv s r k >>> 52) ∧
      (∀ v k, v ≠ high → v ≠ r → qv t v k = qv s v k) := by
  let mid := (EOp.shift .vpsrlq high r 52).exec s
  let t := (EOp.bin .vpandq r r (vreg 24)).exec mid
  refine ⟨t, rfl, ?_, ?_, ?_⟩
  · intro k hk
    change qv (mid.setVy r (lanes256 XBinOp.pand.eval (mid.vy r) (mid.vy (vreg 24)))) r k = _
    rw [qv_setVy, ite_eq_left rfl, qword256_lanes _ _ _ hk]
    simp only [XBinOp.eval]
    rw [qword_and, qword_lane256, qword_lane256]
    change qv mid r k &&& qv mid (vreg 24) k = _
    change qv (s.setVy high _) r k &&& qv (s.setVy high _) (vreg 24) k = _
    rw [qv_setVy, ite_eq_right hr, qv_setVy, ite_eq_right hm]
    rw [hmask k hk]
  · intro k hk
    change qv (mid.setVy r _) high k = _
    rw [qv_setVy, ite_eq_right (Ne.symm hr)]
    change qv (s.setVy high _) high k = _
    rw [qv_setVy, ite_eq_left rfl, qword256_lanes _ _ _ hk]
    simp only [ZShiftOp.sse]
    rw [qword_psrlq _ (by decide) (Nat.mod_lt _ (by decide)), qword_lane256]
    rfl
  · intro v k hh hr
    change qv (mid.setVy r _) v k = _
    rw [qv_setVy, ite_eq_right hr]
    change qv (s.setVy high _) v k = _
    rw [qv_setVy, ite_eq_right hh]

open VG.Proof.Poly1305.X86_64.Avx2 (qword256_cat cases4)

/-- The register mask controls each result quadword independently. -/
theorem qword256_maskAddQ (mask : BitVec 64) (d a b : BitVec 256) {j : Nat} (hj : j < 4) :
    qword256 (maskAddQ mask d a b) j =
      if mask.getLsbD j then qword256 a j + qword256 b j else qword256 d j := by
  rw [maskAddQ, qword256_cat _ _ _ _ hj]
  rcases cases4 hj with rfl | rfl | rfl | rfl <;> rfl

/-- Bit `j` of the compare result is the selected comparison in lane `j`. -/
theorem cmpUqMask_bit (gt : Bool) (a b : BitVec 256) {j : Nat} (hj : j < 4) :
    (cmpUqMask gt a b).getLsbD j =
      if gt then decide ((qword256 b j).toNat < (qword256 a j).toNat)
      else decide (qword256 a j = qword256 b j) := by
  let test := fun k => if gt then decide ((qword256 b k).toNat < (qword256 a k).toNat)
    else decide (qword256 a k = qword256 b k)
  have h : ∀ (a0 a1 a2 a3 : Bool) (k : Fin 4),
      (BitVec.ofNat 32 (a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat)).getLsbD k.val =
        (if k.val = 0 then a0 else if k.val = 1 then a1 else if k.val = 2 then a2 else a3) := by decide
  have he : cmpUqMask gt a b = BitVec.ofNat 32
      ((test 0).toNat + 2 * (test 1).toNat + 4 * (test 2).toNat + 8 * (test 3).toNat) := by
    have ha (c : Prop) [Decidable c] (u n : Nat) :
        (if c then u + n else u) = u + n * (decide c).toNat := by
      by_cases h : c <;> simp [h]
    cases gt <;> simp [cmpUqMask, test, qword256, List.range_succ, ha] <;> rfl
  rw [he, h _ _ _ _ ⟨j, hj⟩]
  rcases cases4 hj with rfl | rfl | rfl | rfl <;> rfl

private theorem carry_runBlock_append (a b : List Instr) (s : State) :
    runBlock isa (a ++ b) s = (runBlock isa a s).bind (runBlock isa b) := by
  induction a generalizing s with
  | nil => rw [List.nil_append, runBlock_nil]; rfl
  | cons i is ih =>
    show (isa.exec i s).bind _ = ((isa.exec i s).bind _).bind _
    cases isa.exec i s with
    | none => rfl
    | some t => exact ih t

private theorem carryAcc3072_index :
    ∀ (p : Fin 2) (j : Fin 8), vi (carryAcc3072 p.val j.val) = 8 * p.val + (j.val + 6) % 8 := by decide

private theorem carryHigh3072_index :
    ∀ (j : Fin 8), vi (carryHigh3072 j.val) = 16 + j.val := by decide

private theorem carryAcc3072_ne (p q i j : Nat) (hp : p < 2) (hq : q < 2) (hi : i < 8) (hj : j < 8)
    (h : p ≠ q ∨ i ≠ j) : carryAcc3072 p i ≠ carryAcc3072 q j := by
  intro he
  have e := congrArg vi he
  rw [carryAcc3072_index ⟨p, hp⟩ ⟨i, hi⟩, carryAcc3072_index ⟨q, hq⟩ ⟨j, hj⟩] at e
  change 8 * p + (i + 6) % 8 = 8 * q + (j + 6) % 8 at e
  have ep : p = q := by omega
  have ei : i = j := by omega
  exact h.elim (fun h => h ep) (fun h => h ei)

private theorem carryHigh3072_ne (i j : Nat) (hi : i < 8) (hj : j < 8) (h : i ≠ j) :
    carryHigh3072 i ≠ carryHigh3072 j := by
  intro he
  have e := congrArg vi he
  rw [carryHigh3072_index ⟨i, hi⟩, carryHigh3072_index ⟨j, hj⟩] at e
  exact h (Nat.add_left_cancel e)

private theorem carryAcc3072_ne_high (p i j : Nat) (hp : p < 2) (hi : i < 8) (hj : j < 8) :
    carryAcc3072 p i ≠ carryHigh3072 j := by
  intro he
  have e := congrArg vi he
  rw [carryAcc3072_index ⟨p, hp⟩ ⟨i, hi⟩, carryHigh3072_index ⟨j, hj⟩] at e
  omega

private theorem mask_ne_carry (p j : Nat) (hp : p < 2) (hj : j < 8) :
    vreg 24 ≠ carryAcc3072 p j ∧ vreg 24 ≠ carryHigh3072 j := by
  constructor
  · intro he
    have e := congrArg vi he
    rw [vi_vreg _ (by decide), carryAcc3072_index ⟨p, hp⟩ ⟨j, hj⟩] at e
    omega
  · intro he
    have e := congrArg vi he
    rw [vi_vreg _ (by decide), carryHigh3072_index ⟨j, hj⟩] at e
    omega

private theorem split3072Rows_join (s u t : State) (p n : Nat)
    (h₁ : runBlock isa (split3072Rows p n) s = some u)
    (h₂ : runBlock isa (split3072Row (carryAcc3072 p n) (carryHigh3072 n)) u = some t) :
    runBlock isa (split3072Rows p (n + 1)) s = some t := by
  have h : split3072Rows p (n + 1) = split3072Rows p n ++
      split3072Row (carryAcc3072 p n) (carryHigh3072 n) := by
    simp only [split3072Rows, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  rw [h, carry_runBlock_append, h₁, Option.bind_some, h₂]

/-- The split phase converts each row to high and low parts without changing
the other prime's accumulator registers or the carry constants. -/
theorem split3072Rows_run (s : State) (p n : Nat) (hp : p < 2) (hn : n ≤ 8)
    (hm : ∀ k < 4, qv s (vreg 24) k = mask52) :
    ∃ t, runBlock isa (split3072Rows p n) s = some t ∧
      (∀ j < n, ∀ k < 4, qv t (carryAcc3072 p j) k = qv s (carryAcc3072 p j) k &&& mask52) ∧
      (∀ j < n, ∀ k < 4, qv t (carryHigh3072 j) k = qv s (carryAcc3072 p j) k >>> 52) ∧
      (∀ v k, (∀ j < n, v ≠ carryHigh3072 j ∧ v ≠ carryAcc3072 p j) → qv t v k = qv s v k) := by
  induction n with
  | zero =>
    refine ⟨s, runBlock_nil, ?_, ?_, fun _ _ _ => rfl⟩ <;> simp
  | succ n ih =>
    have h8 : n < 8 := by omega
    obtain ⟨u, hu, hlo, hhi, hkeep⟩ := ih (by omega)
    have hmu : ∀ k < 4, qv u (vreg 24) k = mask52 := by
      intro k hk
      rw [hkeep _ _ (fun j hj => ⟨(mask_ne_carry p j hp (by omega)).2, (mask_ne_carry p j hp (by omega)).1⟩), hm k hk]
    have hnew : ∀ k, qv u (carryAcc3072 p n) k = qv s (carryAcc3072 p n) k := by
      intro k
      apply hkeep
      intro j hj
      exact ⟨carryAcc3072_ne_high p n j hp h8 (by omega),
        carryAcc3072_ne p p n j hp hp h8 (by omega) (.inr (by omega))⟩
    obtain ⟨t, ht, tl, th, tk⟩ := split3072Row_run u _ _
      (carryAcc3072_ne_high p n n hp h8 h8) (mask_ne_carry p n hp h8).2 hmu
    refine ⟨t, split3072Rows_join s u t p n hu ht, ?_, ?_, ?_⟩
    · intro j hj k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · rw [tk _ _ (carryAcc3072_ne_high p j n hp (by omega) h8)
          (carryAcc3072_ne p p j n hp hp (by omega) h8 (.inr (by omega))), hlo j h k hk]
      · rw [tl k hk, hnew k]
    · intro j hj k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · rw [tk _ _ (carryHigh3072_ne j n (by omega) h8 (by omega))
          (Ne.symm (carryAcc3072_ne_high p n j hp h8 (by omega))), hhi j h k hk]
      · rw [th k hk, hnew k]
    · intro v k h
      rw [tk _ _ (h n (by omega)).1 (h n (by omega)).2, hkeep _ _ (fun j hj => h j (by omega))]

open VG.Proof.Poly1305.X86_64.Avx2 (qword_paddq)

/-- A vector addition computes the provisional limbs independently. -/
theorem qv_add_row (s : State) (d a b : VReg) {k : Nat} (hk : k < 4) :
    qv ((EOp.bin .vpaddq d a b).exec s) d k = qv s a k + qv s b k := by
  change qv (s.setVy d (lanes256 XBinOp.paddq.eval (s.vy a) (s.vy b))) d k = _
  rw [qv_setVy, ite_eq_left rfl, qword256_lanes _ _ _ hk,
    qword_paddq _ _ (Nat.mod_lt _ (by decide)), qword_lane256, qword_lane256]
  rfl

/-- The first stride row uses zero for limb zero, and the high word of the
preceding row group for each subsequent limb. -/
theorem qv_align_row (s : State) {k : Nat} (hk : k < 4) :
    qv ((EOp.valignq (vreg 27) (carryHigh3072 7) (vreg 26) 3).exec s) (vreg 27) k =
      if k = 0 then qv s (vreg 26) 3 else qv s (carryHigh3072 7) (k - 1) := by
  change qv (s.setVy (vreg 27) (alignQwords (s.vy (carryHigh3072 7)) (s.vy (vreg 26)) 3)) (vreg 27) k = _
  rw [qv_setVy, ite_eq_left rfl, qword256_align _ _ _ hk (by decide)]
  rw [show (3 : BitVec 8).toNat = 3 from rfl]
  by_cases h : k = 0
  · rw [ite_eq_left h, ite_eq_left (show k + 3 < 4 by omega), h]; rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ k + 3 < 4 by omega), show k + 3 - 4 = k - 1 by omega]; rfl

end VG.Proof.Bignum.X86_64.Ifma

end

@[expose] public section

namespace VG.Proof.Bignum.X86_64.Ifma

open VG VG.X86_64 VG.Impl.Rsa.X86_64.CrtIfma

/-- The scalar operations map the four lane mask bits to their positions
in the 32-bit generate or propagate mask, then OR into the accumulator. -/
def addCarryRowBits (gt : Bool) (r : VReg) (j : Nat) (s : State) : BitVec 32 :=
  let cmp := (cmpUqMask gt (s.vy r) (s.vy (vreg 24))).setWidth 64
  let bits := ((cmp * 0x00204081) &&& s.gpr .rsi).setWidth 32
  (s.gpr (if gt then .rax else .rcx)).setWidth 32 ||| (bits <<< j)

theorem spreadCarryMask_run (gt : Bool) (r : VReg) (j : Nat) (hj : j < 8) (s : State) :
    ∃ t, runBlock isa (spreadCarryMask gt r j) s = some t ∧
      t.gpr (if gt then .rax else .rcx) = (addCarryRowBits gt r j s).setWidth 64 ∧
      (∀ v, t.vy v = s.vy v) ∧
      (∀ q, q ≠ .rdx → q ≠ (if gt then .rax else .rcx) → t.gpr q = s.gpr q) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.mxcsr = s.mxcsr := by
  have h := (show j = 0 ∨ 1 ≤ j ∧ j ≤ 31 by omega)
  rcases h with rfl | ⟨h1, h2⟩
  · cases gt <;> simp [spreadCarryMask, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
      execAlu32, readSrc, readSrc32, addCarryRowBits,
      State.setReg32,
      execImul3, State.setReg, State.setK, arithFlags, State.setFlags, BitVec.ofInt_mul, -BitVec.toInt_setWidth] <;>
      (try constructor) <;> (try intro q hq hd) <;> (try simp [hq, hd]) <;>
      (try intro v; cases v <;> rfl)
  · have h0 : j ≠ 0 := by omega
    cases gt <;> simp [spreadCarryMask, h0, h1, h2, runBlock_cons, runStep_some, runBlock_nil, exec,
      execAlu, execAlu32, execShift32, readSrc, readSrc32, addCarryRowBits,
      State.setReg32,
      execImul3, State.setReg, State.setK, arithFlags, State.setFlags, BitVec.ofInt_mul, -BitVec.toInt_setWidth] <;>
      (try constructor) <;> (try intro q hq hd) <;> (try simp [hq, hd]) <;>
      (try intro v; cases v <;> rfl)

/-- Move every eighth bit of the aligned carry mask into a four-bit mask. -/
def compactCarryBits (s : State) : BitVec 64 :=
  ((((s.gpr .rax &&& s.gpr .rsi) * 0x01020408) >>> 24) &&& 15)

/-- The value written to memory by a carry row. -/
def normalizedCarryRow (s : State) (r : VReg) : BitVec 256 :=
  lanes256 XBinOp.pand.eval (maskAddQ (compactCarryBits s) (s.vy r) (s.vy r) (s.vy (vreg 25)))
    (s.vy (vreg 24))

section
variable (s : State) (k : KReg) (x : BitVec 64)
private theorem setK_gpr' : (s.setK k x).gpr = s.gpr := rfl
private theorem setK_mem' : (s.setK k x).mem = s.mem := rfl
private theorem setK_rd' : (s.setK k x).rd = s.rd := rfl
private theorem setK_wr' : (s.setK k x).wr = s.wr := rfl
private theorem setK_mxcsr' : (s.setK k x).mxcsr = s.mxcsr := rfl
private theorem setK_ea' (m : MemOp) : (s.setK k x).ea m = s.ea m := rfl
private theorem setK_vy' (r : VReg) : (s.setK k x).vy r = s.vy r := by cases r <;> rfl
private theorem setK_xmm' : (s.setK k x).xmm = s.xmm := rfl
private theorem setK_ymmHi' : (s.setK k x).ymmHi = s.ymmHi := rfl
private theorem setK_ymmH' : (s.setK k x).ymmH = s.ymmH := rfl
end

private theorem vy_setVy_same (s : State) (r : VReg) (x : BitVec 256) :
    (s.setVy r x).vy r = x := by
  cases r with
  | hi r => simp [State.setVy, State.vy]
  | lo r =>
    simp [State.setVy, State.vy, State.setV, State.ymm]
    exact extract_cat x

private theorem vy_setVy_other (s : State) (r v : VReg) (x : BitVec 256) (h : v ≠ r) :
    (s.setVy r x).vy v = s.vy v := by
  cases r <;> cases v <;> simp_all [State.setVy, State.vy, State.setV, State.ymm]

private theorem setVy_frames (s : State) (r : VReg) (x : BitVec 256) :
    (s.setVy r x).gpr = s.gpr ∧ (s.setVy r x).mem = s.mem ∧
      (s.setVy r x).rd = s.rd ∧ (s.setVy r x).wr = s.wr ∧ (s.setVy r x).mxcsr = s.mxcsr := by
  cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem vy_scalar (s : State) (r : Reg) (b : BitVec 64) (v : VReg)
    (c o z f : Option Bool) :
    ((s.setFlags c o z f).setReg r b).vy v = s.vy v := by
  cases v <;> rfl

/-- The store phase performs one write of the normalized row. -/
theorem store3072Row_run (s : State) (r : VReg) (o : Nat) (hm : vreg 24 ≠ r)
    (hw : InRegions s.wr (s.ea (at_ .r11 o)) 32) :
    ∃ t, runBlock isa (store3072Row r o) s = some t ∧
      t.mem = s.mem.writeW (s.ea (at_ .r11 o)) (normalizedCarryRow s r) ∧
      (∀ v, v ≠ r → t.vy v = s.vy v) ∧
      (∀ q, q ≠ .rdx → t.gpr q = s.gpr q) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.mxcsr = s.mxcsr := by
  have hh : 1 ≤ (24 : Nat) ∧ 24 ≤ 63 := by decide
  have he : s.ea (at_ .r11 o) = s.gpr .r11 + BitVec.ofInt 64 (Int.ofNat o) := rfl
  rw [he] at hw
  change InRegions s.wr (s.gpr .r11 + BitVec.ofNat 64 o) 32 at hw
  simp [store3072Row, runBlock_cons, runStep_some, exec, execAlu,
    execShift, hh, readSrc, execImul3, BitVec.ofInt_mul, arithFlags, State.setFlags, State.setReg, setK_gpr', setK_mem', setK_rd', setK_wr',
    setK_vy', setK_mxcsr', EOp.exec, EBinOp.sse, State.store256, State.ea, at_, normalizedCarryRow, compactCarryBits,
    vy_setVy_same, vy_setVy_other, setVy_frames, hm, -BitVec.toInt_and]
  rw [ite_eq_left hw]
  simp only [runStep_some, runBlock_nil, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ?_, trivial, trivial, trivial⟩
  · cases r <;> rfl
  · intro v h
    cases r <;> cases v <;> simp_all only [setK_xmm', setK_ymmHi', setK_ymmH', State.setVy, State.vy, State.setV, State.ymm,
      reduceCtorEq, VReg.lo.injEq, VReg.hi.injEq, ite_false]
  · intro q h
    simp [h]

/-- Compute the carry-in mask from the two masks accumulated by the row loop. -/
theorem carryMask_run (s : State) :
    ∃ t, runBlock isa
        [.shift .shl .rax 1, .alu .add .rax (.reg .rcx), .alu .xor .rax (.reg .rcx)] s = some t ∧
      t.gpr .rax = ((s.gpr .rcx + (s.gpr .rax <<< 1)) ^^^ s.gpr .rcx) ∧
      (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ (∀ v, t.vy v = s.vy v) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.mxcsr = s.mxcsr := by
  simp [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, execShift,
    readSrc, State.setReg, arithFlags, State.setFlags]
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.add_comm]
  · intro r hr
    simp [hr]
  · intro v
    cases v <;> rfl

end VG.Proof.Bignum.X86_64.Ifma
