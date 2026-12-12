module

public import VerifiedGarbage.Impl.X25519.X86_64.Ifma
public import VerifiedGarbage.Proof.Poly1305.X86_64.Avx2.Bound
public import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Sym
public import VerifiedGarbage.Proof.X25519.X86_64.Small
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.X25519.Field
import VerifiedGarbage.Proof.X25519.X86_64.Env


/-! ### `X25519.X86_64.Ifma.Bound`, which this module and modules that import it used -/

section

/-!
# X25519 on x86-64 with AVX512_IFMA: terms as numbers

The limbs the ladder computes stay below `2⁶⁴`, and its differences never go
negative, so its additions, subtractions, multiply-adds and shifts never wrap.
`T.bnd` and `T.lb` bound each term from above and below, from bounds on the
registers and memory a block starts from; `T.ok` checks that nothing wraps
under those bounds (and that every blend picks whole quadwords); and `T.nat`
is its value as a number, with the reductions modulo `2⁶⁴` left out. `nat_ok`
proves that a term is `T.nat` and within its bounds where the kernel evaluates
`T.ok` of concrete terms to `true`, so the number a block computes is `nat` of
its term, which unfolds to the arithmetic of the ladder by definition.
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG VG.X86_64
open VG.Proof.Poly1305.X86_64.Avx2 (xr xi xr_xi qw pick2 sel4 sel4_lt capW capW_ge orB orB_ge)

/-- Bounds on what a block starts from: the quadwords of each vector register
(`v`), each general-purpose register (`g`), and each quadword of the 32
bytes at each offset of the working space, from above (`m`) and below
(`ml`). -/
structure Bnds where
  v : Nat → Nat
  g : Reg → Nat
  m : Nat → Nat
  ml : Nat → Nat
  /-- The quadwords of `ymm (16 + r)`. -/
  h : Nat → Nat

/-- The values a block starts from, as numbers. -/
structure Env where
  v : Nat → Nat → Nat
  g : Reg → Nat
  m : Nat → Nat → Nat
  h : Nat → Nat → Nat

def envOf (s₀ : State) : Env :=
  ⟨fun r k => (qw s₀ (xr r) k).toNat, fun g => (s₀.gpr g).toNat,
    fun d k => (s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (d + 8 * k)) 64).toNat,
    fun r k => (qwH s₀ (hr r) k).toNat⟩

/-- Whether `vpblendd`'s selector takes quadword `k` from its second source
(`some true`), its first (`some false`), or doublewords of both (`none`). -/
def selQ (sel k : Nat) : Option Bool :=
  match sel.testBit (2 * k), sel.testBit (2 * k + 1) with
  | true, true => some true
  | false, false => some false
  | _, _ => none

/-- The bound on the low 52 bits of a product. -/
def loB (a b : Nat) : Nat := min (2 ^ 52 - 1) (min a (2 ^ 52 - 1) * min b (2 ^ 52 - 1))
/-- The bound on the high 52 bits of a product. -/
def hiB (a b : Nat) : Nat := min a (2 ^ 52 - 1) * min b (2 ^ 52 - 1) / 2 ^ 52

def T.bnd (B : Bnds) : T → Nat → Nat
  | .reg r, _ => min (B.v r) (2 ^ 64 - 1)
  | .gpr g, _ => min (B.g g) (2 ^ 64 - 1)
  | .zero, _ => 0
  | .lane0 a, k => if k = 0 then a.bnd B 0 else 0
  | .bc a, _ => a.bnd B 0
  | .ld d, _ => min (B.m d) (2 ^ 64 - 1)
  | .add a b, k => capW (a.bnd B k + b.bnd B k)
  | .sub a _, k => a.bnd B k
  | .and a b, k => min (a.bnd B k) (b.bnd B k)
  | .xor _ _, _ => 2 ^ 64 - 1
  | .or a b, k => orB (a.bnd B k) (b.bnd B k)
  | .shl a n, k => capW (a.bnd B k * 2 ^ n)
  | .shr a n, k => a.bnd B k / 2 ^ n
  | .unpl a b, k => if k % 2 = 0 then a.bnd B k else b.bnd B (k - 1)
  | .unph a b, k => if k % 2 = 0 then a.bnd B (k + 1) else b.bnd B k
  | .perm a o, k => a.bnd B (sel4 o k)
  | .blend a b sel, k => match selQ sel k with
    | some true => b.bnd B k
    | some false => a.bnd B k
    | none => 2 ^ 64 - 1
  | .mad false c a b, k => capW (c.bnd B k + loB (a.bnd B k) (b.bnd B k))
  | .mad true c a b, k => capW (c.bnd B k + hiB (a.bnd B k) (b.bnd B k))
  | .p2 a b hi, k => if k < 2 then a.bnd B (if hi then k + 2 else k) else b.bnd B (if hi then k else k - 2)
  | .low a, k => if k < 2 then a.bnd B k else 0
  | .hreg r, _ => min (B.h r) (2 ^ 64 - 1)
  | .pd _ _, _ => 2 ^ 64 - 1

/-- A lower bound. -/
def T.lb (B : Bnds) : T → Nat → Nat
  | .ld d, _ => B.ml d
  | .add a b, k => a.lb B k + b.lb B k
  | .sub a b, k => a.lb B k - b.bnd B k
  | .perm a o, k => a.lb B (sel4 o k)
  | .blend a b sel, k => match selQ sel k with
    | some true => b.lb B k
    | some false => a.lb B k
    | none => 0
  | .mad _ c _ _, k => c.lb B k
  | .bc a, _ => a.lb B 0
  | _, _ => 0

/-- The value of a term as a number, with no reductions modulo `2⁶⁴`: what
the code computes where `T.ok` holds. -/
def T.nat (E : Env) : T → Nat → Nat
  | .reg r, k => E.v r k
  | .gpr g, _ => E.g g
  | .zero, _ => 0
  | .lane0 a, k => if k = 0 then a.nat E 0 else 0
  | .bc a, _ => a.nat E 0
  | .ld d, k => E.m d k
  | .add a b, k => a.nat E k + b.nat E k
  | .sub a b, k => a.nat E k - b.nat E k
  | .and a b, k => a.nat E k &&& b.nat E k
  | .xor a b, k => a.nat E k ^^^ b.nat E k
  | .or a b, k => a.nat E k ||| b.nat E k
  | .shl a n, k => a.nat E k * 2 ^ n
  | .shr a n, k => a.nat E k / 2 ^ n
  | .unpl a b, k => if k % 2 = 0 then a.nat E k else b.nat E (k - 1)
  | .unph a b, k => if k % 2 = 0 then a.nat E (k + 1) else b.nat E k
  | .perm a o, k => a.nat E (sel4 o k)
  | .blend a b sel, k => match selQ sel k with
    | some true => b.nat E k
    | _ => a.nat E k
  | .mad false c a b, k => c.nat E k + a.nat E k % 2 ^ 52 * (b.nat E k % 2 ^ 52) % 2 ^ 52
  | .mad true c a b, k => c.nat E k + a.nat E k % 2 ^ 52 * (b.nat E k % 2 ^ 52) / 2 ^ 52
  | .p2 a b hi, k => if k < 2 then a.nat E (if hi then k + 2 else k) else b.nat E (if hi then k else k - 2)
  | .low a, k => if k < 2 then a.nat E k else 0
  | .hreg r, k => E.h r k
  | .pd _ _, _ => 0

/-- Nothing in `t` wraps, by the bounds `B`, and every blend picks whole
quadwords. -/
def T.ok (B : Bnds) : T → Nat → Bool
  | .reg _, _ | .gpr _, _ | .ld _, _ | .zero, _ | .hreg _, _ => true
  | .lane0 a, k => if k = 0 then a.ok B 0 else true
  | .bc a, _ => a.ok B 0
  | .add a b, k => a.bnd B k + b.bnd B k < 2 ^ 64 && a.ok B k && b.ok B k
  | .sub a b, k => b.bnd B k ≤ a.lb B k && a.ok B k && b.ok B k
  | .and a b, k | .xor a b, k | .or a b, k => a.ok B k && b.ok B k
  | .shl a n, k => a.bnd B k * 2 ^ n < 2 ^ 64 && a.ok B k
  | .shr a _, k => a.ok B k
  | .unpl a b, k => if k % 2 = 0 then a.ok B k else b.ok B (k - 1)
  | .unph a b, k => if k % 2 = 0 then a.ok B (k + 1) else b.ok B k
  | .perm a o, k => a.ok B (sel4 o k)
  | .blend a b sel, k => (selQ sel k).isSome && a.ok B k && b.ok B k
  | .mad false c a b, k => c.bnd B k + loB (a.bnd B k) (b.bnd B k) < 2 ^ 64 && c.ok B k && a.ok B k && b.ok B k
  | .mad true c a b, k => c.bnd B k + hiB (a.bnd B k) (b.bnd B k) < 2 ^ 64 && c.ok B k && a.ok B k && b.ok B k
  | .p2 a b hi, k => if k < 2 then a.ok B (if hi then k + 2 else k) else b.ok B (if hi then k else k - 2)
  | .low a, k => if k < 2 then a.ok B k else true
  | .pd _ _, _ => false

/-- What a block starts from is within `B`. -/
structure EnvOK (s₀ : State) (B : Bnds) : Prop where
  v : ∀ r k, k < 4 → (qw s₀ (xr r) k).toNat ≤ B.v r
  g : ∀ g, (s₀.gpr g).toNat ≤ B.g g
  m : ∀ d k, k < 4 → (s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (d + 8 * k)) 64).toNat ≤ B.m d
  ml : ∀ d k, k < 4 → B.ml d ≤ (s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (d + 8 * k)) 64).toNat
  h : ∀ r k, k < 4 → (qwH s₀ (hr r) k).toNat ≤ B.h r

theorem pick2_tt (a b : BitVec 64) : pick2 a b true true = b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [pick2, ite_true, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 32
  · simp [h]
  · simp only [h, decide_false, ite_false, decide_eq_true (show j - 32 < 32 by omega_arith), Bool.true_and]
    exact congrArg _ (by omega_arith)

theorem pick2_ff (a b : BitVec 64) : pick2 a b false false = a := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [pick2, Bool.false_eq_true, ite_false, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 32
  · simp [h]
  · simp only [h, decide_false, ite_false, decide_eq_true (show j - 32 < 32 by omega_arith), Bool.true_and]
    exact congrArg _ (by omega_arith)

theorem pick2_sel (a b : BitVec 64) (sel k : Nat) (hs : (selQ sel k).isSome = true) :
    pick2 a b (sel.testBit (2 * k)) (sel.testBit (2 * k + 1)) = if selQ sel k = some true then b else a := by
  unfold selQ at hs ⊢
  split at hs <;> simp only [Option.isSome_some, Option.isSome_none, reduceCtorEq] at hs
  · rename_i h1 h2
    rw [h1, h2, ite_eq_left rfl, pick2_tt]
  · rename_i h1 h2
    rw [h1, h2, ite_eq_right (by simp), pick2_ff]

theorem loB_ge {x y a b : Nat} (hx : x ≤ a) (hy : y ≤ b) :
    x % 2 ^ 52 * (y % 2 ^ 52) % 2 ^ 52 ≤ loB a b := by
  unfold loB
  have h1 : x % 2 ^ 52 ≤ min a (2 ^ 52 - 1) := Nat.le_min.2 ⟨Nat.le_trans (Nat.mod_le _ _) hx,
    Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))⟩
  have h2 : y % 2 ^ 52 ≤ min b (2 ^ 52 - 1) := Nat.le_min.2 ⟨Nat.le_trans (Nat.mod_le _ _) hy,
    Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))⟩
  exact Nat.le_min.2 ⟨Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide)),
    Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul h1 h2)⟩

theorem hiB_ge {x y a b : Nat} (hx : x ≤ a) (hy : y ≤ b) :
    x % 2 ^ 52 * (y % 2 ^ 52) / 2 ^ 52 ≤ hiB a b := by
  unfold hiB
  have h1 : x % 2 ^ 52 ≤ min a (2 ^ 52 - 1) := Nat.le_min.2 ⟨Nat.le_trans (Nat.mod_le _ _) hx,
    Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))⟩
  have h2 : y % 2 ^ 52 ≤ min b (2 ^ 52 - 1) := Nat.le_min.2 ⟨Nat.le_trans (Nat.mod_le _ _) hy,
    Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))⟩
  exact Nat.div_le_div_right (Nat.mul_le_mul h1 h2)

theorem nat_ok {s₀ : State} {B : Bnds} (hE : EnvOK s₀ B) :
    ∀ (t : T) {k : Nat}, k < 4 → t.ok B k = true →
      (t.eval s₀ k).toNat = t.nat (envOf s₀) k ∧ (t.eval s₀ k).toNat ≤ t.bnd B k ∧
        t.lb B k ≤ (t.eval s₀ k).toNat := by
  intro t
  induction t with
  | reg r =>
    intro k hk _
    exact ⟨by simp only [T.eval, T.nat, envOf], Nat.le_min.2 ⟨hE.v r k hk, Nat.le_sub_one_of_lt (BitVec.isLt _)⟩,
      Nat.zero_le _⟩
  | gpr g =>
    intro k _ _
    exact ⟨rfl, Nat.le_min.2 ⟨hE.g g, Nat.le_sub_one_of_lt (BitVec.isLt _)⟩, Nat.zero_le _⟩
  | hreg r =>
    intro k hk _
    exact ⟨rfl, Nat.le_min.2 ⟨hE.h r k hk, Nat.le_sub_one_of_lt (BitVec.isLt _)⟩, Nat.zero_le _⟩
  | zero => intro k _ _; exact ⟨rfl, by simp [T.eval, T.bnd], Nat.zero_le _⟩
  | lane0 a ih =>
    intro k _ ho
    simp only [T.eval, T.nat, T.bnd, T.ok, T.lb] at ho ⊢
    split
    · rename_i h; rw [ite_eq_left h] at ho; exact ⟨(ih (by decide) ho).1, (ih (by decide) ho).2.1, Nat.zero_le _⟩
    · simp
  | bc a ih =>
    intro k _ ho
    exact ih (by decide) ho
  | ld d =>
    intro k hk _
    exact ⟨rfl, Nat.le_min.2 ⟨hE.m d k hk, Nat.le_sub_one_of_lt (BitVec.isLt _)⟩, hE.ml d k hk⟩
  | add a b iha ihb =>
    intro k hk ho
    simp only [T.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨hs, oa⟩, ob⟩ := ho
    obtain ⟨ea, ba, la⟩ := iha hk oa
    obtain ⟨eb, bb, lb⟩ := ihb hk ob
    simp only [T.eval, T.nat, T.bnd, T.lb, BitVec.toNat_add]
    rw [← ea, ← eb]
    have := BitVec.isLt (a.eval s₀ k + b.eval s₀ k)
    rw [BitVec.toNat_add] at this
    refine ⟨Nat.mod_eq_of_lt (by omega_arith), capW_ge (by rw [Nat.mod_eq_of_lt (by omega_arith)]; omega_arith) this, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega_arith)]; omega_arith
  | sub a b iha ihb =>
    intro k hk ho
    simp only [T.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨hs, oa⟩, ob⟩ := ho
    obtain ⟨ea, ba, la⟩ := iha hk oa
    obtain ⟨eb, bb, lb⟩ := ihb hk ob
    have hle : (b.eval s₀ k).toNat ≤ (a.eval s₀ k).toNat := by omega_arith
    simp only [T.eval, T.nat, T.bnd, T.lb]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hle), ← ea, ← eb]
    exact ⟨rfl, by omega_arith, by omega_arith⟩
  | and a b iha ihb =>
    intro k hk ho
    simp only [T.ok, Bool.and_eq_true] at ho
    obtain ⟨ea, ba, _⟩ := iha hk ho.1
    obtain ⟨eb, bb, _⟩ := ihb hk ho.2
    simp only [T.eval, T.nat, T.bnd, T.lb, BitVec.toNat_and]
    rw [← ea, ← eb]
    exact ⟨rfl, Nat.le_min.2 ⟨Nat.le_trans Nat.and_le_left ba, Nat.le_trans Nat.and_le_right bb⟩,
      Nat.zero_le _⟩
  | xor a b iha ihb =>
    intro k hk ho
    simp only [T.ok, Bool.and_eq_true] at ho
    obtain ⟨ea, ba, _⟩ := iha hk ho.1
    obtain ⟨eb, bb, _⟩ := ihb hk ho.2
    have := BitVec.isLt (a.eval s₀ k ^^^ b.eval s₀ k)
    simp only [T.eval, T.nat, T.bnd, T.lb, BitVec.toNat_xor] at this ⊢
    rw [← ea, ← eb]
    exact ⟨rfl, Nat.le_sub_one_of_lt this, Nat.zero_le _⟩
  | or a b iha ihb =>
    intro k hk ho
    simp only [T.ok, Bool.and_eq_true] at ho
    obtain ⟨ea, ba, _⟩ := iha hk ho.1
    obtain ⟨eb, bb, _⟩ := ihb hk ho.2
    have := BitVec.isLt (a.eval s₀ k ||| b.eval s₀ k)
    simp only [T.eval, T.nat, T.bnd, T.lb, BitVec.toNat_or] at this ⊢
    rw [← ea, ← eb]
    exact ⟨rfl, orB_ge ba bb this, Nat.zero_le _⟩
  | shl a n ih =>
    intro k hk ho
    simp only [T.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨ea, ba, _⟩ := ih hk ho.2
    have := BitVec.isLt (a.eval s₀ k <<< n)
    simp only [T.eval, T.nat, T.bnd, T.lb, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at this ⊢
    rw [← ea]
    have hm := Nat.mul_le_mul_right (2 ^ n) ba
    exact ⟨Nat.mod_eq_of_lt (by omega), capW_ge (by rw [Nat.mod_eq_of_lt (by omega)]; omega_using [hm]) this,
      Nat.zero_le _⟩
  | shr a n ih =>
    intro k hk ho
    obtain ⟨ea, ba, _⟩ := ih hk ho
    simp only [T.eval, T.nat, T.bnd, T.lb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [← ea]
    exact ⟨rfl, Nat.div_le_div_right ba, Nat.zero_le _⟩
  | unpl a b iha ihb =>
    intro k hk ho
    simp only [T.eval, T.nat, T.bnd, T.ok, T.lb] at ho ⊢
    split
    · rename_i h; rw [ite_eq_left h] at ho; exact ⟨(iha hk ho).1, (iha hk ho).2.1, Nat.zero_le _⟩
    · rename_i h; rw [ite_eq_right h] at ho
      exact ⟨(ihb (by omega_arith) ho).1, (ihb (by omega_arith) ho).2.1, Nat.zero_le _⟩
  | unph a b iha ihb =>
    intro k hk ho
    simp only [T.eval, T.nat, T.bnd, T.ok, T.lb] at ho ⊢
    split
    · rename_i h; rw [ite_eq_left h] at ho
      exact ⟨(iha (by omega_arith) ho).1, (iha (by omega_arith) ho).2.1, Nat.zero_le _⟩
    · rename_i h; rw [ite_eq_right h] at ho; exact ⟨(ihb hk ho).1, (ihb hk ho).2.1, Nat.zero_le _⟩
  | perm a o ih =>
    intro k _ ho
    exact ih (sel4_lt _ _) ho
  | blend a b sel iha ihb =>
    intro k hk ho
    simp only [T.ok, Bool.and_eq_true] at ho
    obtain ⟨⟨hs, oa⟩, ob⟩ := ho
    obtain ⟨ea, ba, la⟩ := iha hk oa
    obtain ⟨eb, bb, lb⟩ := ihb hk ob
    simp only [T.eval, T.nat, T.bnd, T.lb]
    rw [pick2_sel _ _ _ _ hs]
    rcases hq : selQ sel k with _ | c
    · rw [hq] at hs; cases hs
    · cases c
      · exact ⟨ea, ba, la⟩
      · simp only [ite_true]; exact ⟨eb, bb, lb⟩
  | mad h c a b ihc iha ihb =>
    intro k hk ho
    have ha := BitVec.isLt (a.eval s₀ k)
    have hb := BitVec.isLt (b.eval s₀ k)
    cases h
    · simp only [T.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
      obtain ⟨⟨⟨hs, oc⟩, oa⟩, ob⟩ := ho
      obtain ⟨ec, bc, lc⟩ := ihc hk oc
      obtain ⟨ea, ba, _⟩ := iha hk oa
      obtain ⟨eb, bb, _⟩ := ihb hk ob
      have hl := loB_ge ba bb
      simp only [T.eval, T.nat, T.bnd, T.lb]
      rw [mad52_toNat]
      simp only [Bool.false_eq_true, ite_false]
      rw [← ec, ← ea, ← eb, Nat.mod_eq_of_lt (by omega_arith)]
      exact ⟨rfl, capW_ge (by omega_arith) (by omega_arith), by omega_arith⟩
    · simp only [T.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
      obtain ⟨⟨⟨hs, oc⟩, oa⟩, ob⟩ := ho
      obtain ⟨ec, bc, lc⟩ := ihc hk oc
      obtain ⟨ea, ba, _⟩ := iha hk oa
      obtain ⟨eb, bb, _⟩ := ihb hk ob
      have hl := hiB_ge ba bb (x := (a.eval s₀ k).toNat) (y := (b.eval s₀ k).toNat)
      simp only [T.eval, T.nat, T.bnd, T.lb]
      rw [mad52_toNat]
      simp only [ite_true]
      rw [← ec, ← ea, ← eb, Nat.mod_eq_of_lt (by omega_arith)]
      exact ⟨rfl, capW_ge (by omega_arith) (by omega_arith), by omega_arith⟩
  | p2 a b hi iha ihb =>
    intro k hk ho
    simp only [T.eval, T.nat, T.bnd, T.ok, T.lb] at ho ⊢
    split
    · rename_i h; rw [ite_eq_left h] at ho
      exact ⟨(iha (by split <;> omega_arith) ho).1, (iha (by split <;> omega_arith) ho).2.1, Nat.zero_le _⟩
    · rename_i h; rw [ite_eq_right h] at ho
      exact ⟨(ihb (by split <;> omega_arith) ho).1, (ihb (by split <;> omega_arith) ho).2.1, Nat.zero_le _⟩
  | low a ih =>
    intro k hk ho
    simp only [T.eval, T.nat, T.bnd, T.ok, T.lb] at ho ⊢
    split
    · rename_i h; rw [ite_eq_left h] at ho; exact ⟨(ih hk ho).1, (ih hk ho).2.1, Nat.zero_le _⟩
    · simp
  | pd i a _ _ =>
    intro k _ ho
    simp only [T.ok, Bool.false_eq_true] at ho

theorem SRel.nat {σ : Sym} {s₀ s : State} (h : SRel σ s₀ s) {B : Bnds} (hE : EnvOK s₀ B) {r : XReg}
    {k : Nat} (hk : k < 4) (ho : (σ.reg (xi r)).ok B k = true) :
    (qw s r k).toNat = (σ.reg (xi r)).nat (envOf s₀) k ∧ (qw s r k).toNat ≤ (σ.reg (xi r)).bnd B k := by
  rw [h.reg r k hk]; exact ⟨(nat_ok hE _ hk ho).1, (nat_ok hE _ hk ho).2.1⟩

end VG.Proof.X25519.X86_64.Ifma

end

end

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG VG.X86_64 VG.Impl.X25519.X86_64 VG.Impl.X25519.X86_64.Ifma
open VG.Proof.Poly1305.X86_64.Avx2 (xr xi xr_xi qw)

/-- The low halves of the products `a_i b_j` with `i + j = c`, summed as the
code does. -/
def accLo (a b : Nat → Nat) (c : Nat) : Nat :=
  (List.range 5).foldl (fun acc i =>
    if i ≤ c ∧ c - i < 5 then acc + a i % 2 ^ 52 * (b (c - i) % 2 ^ 52) % 2 ^ 52 else acc) 0

/-- The high halves of the products `a_i b_j` with `i + j + 1 = c`. -/
def accHi (a b : Nat → Nat) (c : Nat) : Nat :=
  (List.range 5).foldl (fun acc i =>
    if i + 1 ≤ c ∧ c - (i + 1) < 5 then acc + a i % 2 ^ 52 * (b (c - (i + 1)) % 2 ^ 52) / 2 ^ 52
    else acc) 0

/-- Limb `k` of `mul4`: column `k` plus 19 times column `k + 5`. -/
def mulNat (a b : Nat → Nat) (k : Nat) : Nat :=
  accLo a b k + accHi a b k * 2 ^ 1 + (accLo a b (k + 5) + accHi a b (k + 5) * 2 ^ 1) +
    (accLo a b (k + 5) + accHi a b (k + 5) * 2 ^ 1) * 2 ^ 1 +
    (accLo a b (k + 5) + accHi a b (k + 5) * 2 ^ 1) * 2 ^ 4

def mulS (a : Nat) (h : (Sym.init.run (mul4 a)).isSome := by decide +kernel) : Sym :=
  (Sym.init.run (mul4 a)).get h

def mulB (a : Nat) : Bnds :=
  ⟨fun r => if 5 ≤ r ∧ r < 10 then 2 ^ 52 - 1 else 2 ^ 64 - 1, fun _ => 2 ^ 64 - 1,
    fun d => if a ≤ d ∧ d < a + 160 ∧ d % 32 = 0 then 2 ^ 52 - 1 else 2 ^ 64 - 1, fun _ => 0,
    fun _ => 2 ^ 64 - 1⟩

theorem mulS_eq (a : Nat) (h : (Sym.init.run (mul4 a)).isSome) :
    Sym.init.run (mul4 a) = some (mulS a h) := (Option.some_get _).symm

def mulL : Sym := mulS OPL

theorem mulL_nat (E : Env) (l : Nat) : ∀ k < 5, (mulL.reg k).nat E l =
    mulNat (fun i => E.m (OPL + 32 * i) l) (fun j => E.v (5 + j) l) k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

theorem mulL_ok : ∀ k < 5, ∀ l < 4, (mulL.reg k).ok (mulB OPL) l = true ∧
    (mulL.reg k).bnd (mulB OPL) l < 2 ^ 61 := by decide +kernel

theorem mulL_keep : ∀ r < 16, 5 ≤ r → r < 10 ∨ r = 15 → mulL.reg r = .reg r := by decide +kernel
theorem mulL_st : mulL.st = [] := by decide +kernel

def mulV : Sym := mulS OPV

theorem mulV_nat (E : Env) (l : Nat) : ∀ k < 5, (mulV.reg k).nat E l =
    mulNat (fun i => E.m (OPV + 32 * i) l) (fun j => E.v (5 + j) l) k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

theorem mulV_ok : ∀ k < 5, ∀ l < 4, (mulV.reg k).ok (mulB OPV) l = true ∧
    (mulV.reg k).bnd (mulB OPV) l < 2 ^ 61 := by decide +kernel

theorem mulV_keep : ∀ r < 16, 5 ≤ r → r < 10 ∨ r = 15 → mulV.reg r = .reg r := by decide +kernel
theorem mulV_st : mulV.st = [] := by decide +kernel

/-! ## The ladder's products (`mulG`) -/

/-- The low halves of the products `a_i b_j` with `i + j = c`, summed onto
`acc` in `mulG`'s order: `a_0`'s last. -/
def gLoN (a b : Nat → Nat) (c acc : Nat) : Nat :=
  [1, 2, 3, 4, 0].foldl (fun acc i =>
    if i ≤ c ∧ c - i < 5 then acc + a i % 2 ^ 52 * (b (c - i) % 2 ^ 52) % 2 ^ 52 else acc) acc

/-- The high halves of the products `a_i b_j` with `i + j + 1 = c`, likewise. -/
def gHiN (a b : Nat → Nat) (c : Nat) : Nat :=
  [1, 2, 3, 4, 0].foldl (fun acc i =>
    if i + 1 ≤ c ∧ c - (i + 1) < 5 then acc + a i % 2 ^ 52 * (b (c - (i + 1)) % 2 ^ 52) / 2 ^ 52
    else acc) 0

/-- Column `c + 5` of `mulG`: its low halves and twice its high halves. -/
def gColH (a b : Nat → Nat) (k : Nat) : Nat := gLoN a b (k + 5) 0 + (gHiN a b (k + 5) + gHiN a b (k + 5))

/-- Limb `k` of `mulG`, as the code sums it: column `k`, from `p`, plus 19
times column `k + 5`. -/
def mulNatG (p : Nat) (a b : Nat → Nat) (k : Nat) : Nat :=
  gLoN a b k p + (gHiN a b k + gHiN a b k) + gColH a b k + (gColH a b k + gColH a b k) + gColH a b k * 2 ^ 4

def mulGS (pre : Bool) (h : (Sym.init.run (mulG pre)).isSome := by decide +kernel) : Sym :=
  (Sym.init.run (mulG pre)).get h

theorem mulGS_eq (pre : Bool) (h : (Sym.init.run (mulG pre)).isSome) :
    Sym.init.run (mulG pre) = some (mulGS pre h) := (Option.some_get _).symm

/-- The product with nothing added. -/
def mulG0 : Sym := mulGS false
/-- The product added to lanes 0 and 1 of what `ymm0–ymm4` held. -/
def mulG1 : Sym := mulGS true

theorem mulG0_eq : Sym.init.run (mulG false) = some mulG0 := mulGS_eq false _
theorem mulG1_eq : Sym.init.run (mulG true) = some mulG1 := mulGS_eq true _

/-- The bounds a product starts from: limbs below `2⁵²` in `ymm5–ymm14`, and
below `2⁶¹` in `ymm0–ymm4`. -/
def mulGB : Bnds :=
  ⟨fun r => if 5 ≤ r ∧ r < 15 then 2 ^ 52 - 1 else if r < 5 then 2 ^ 61 - 1 else 2 ^ 64 - 1, fun _ => 2 ^ 64 - 1,
    fun _ => 2 ^ 64 - 1, fun _ => 0, fun _ => 2 ^ 64 - 1⟩

theorem mulG0_nat (E : Env) (l : Nat) : ∀ k < 5, (mulG0.reg k).nat E l =
    mulNatG 0 (fun i => E.v (10 + i) l) (fun j => E.v (5 + j) l) k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

theorem mulG1_nat (E : Env) : ∀ l < 4, ∀ k < 5, (mulG1.reg k).nat E l =
    mulNatG (if l < 2 then E.v k l else 0) (fun i => E.v (10 + i) l) (fun j => E.v (5 + j) l) k := by
  intro l hl k hk
  rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega_using [hl] : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- The bounds of a product's operands alone. -/
def mulG0B : Bnds :=
  ⟨fun r => if 5 ≤ r ∧ r < 15 then 2 ^ 52 - 1 else 2 ^ 64 - 1, fun _ => 2 ^ 64 - 1,
    fun _ => 2 ^ 64 - 1, fun _ => 0, fun _ => 2 ^ 64 - 1⟩

theorem mulG0_ok : ∀ k < 5, ∀ l < 4, (mulG0.reg k).ok mulG0B l = true ∧
    (mulG0.reg k).bnd mulG0B l < 2 ^ 61 := by decide +kernel

theorem mulG1_ok : ∀ k < 5, ∀ l < 4, (mulG1.reg k).ok mulGB l = true ∧
    (mulG1.reg k).bnd mulGB l < 2 ^ 62 := by decide +kernel

theorem mulG0_keep : ∀ r < 16, 5 ≤ r → mulG0.reg r = .reg r := by decide +kernel
theorem mulG1_keep : ∀ r < 15, 5 ≤ r → mulG1.reg r = .reg r := by decide +kernel
theorem mulG0_st : mulG0.st = [] := by decide +kernel
theorem mulG1_st : mulG1.st = [] := by decide +kernel

end VG.Proof.X25519.X86_64.Ifma

end

/-!
# X25519 on x86-64 with AVX512_IFMA: the arithmetic of the lanes

A field element is five limbs `x₀ + 2⁵¹ x₁ + … + 2²⁰⁴ x₄` (`lv`), standing for
its residue modulo `p`. The identities between limbs are polynomial identities
in `R = 2⁵¹` (`2⁵² = 2R`, `2²⁵⁵ = R⁵`), proved as such.
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG.Proof.X25519 VG.Spec.X25519

/-- The number five limbs stand for. -/
def lv (x : Nat → Nat) : Nat := x 0 + 2 ^ 51 * x 1 + 2 ^ 102 * x 2 + 2 ^ 153 * x 3 + 2 ^ 204 * x 4

/-- `lv` in `R = 2⁵¹`. -/
def lvR (R : Nat) (x : Nat → Nat) : Nat := x 0 + R * x 1 + R ^ 2 * x 2 + R ^ 3 * x 3 + R ^ 4 * x 4

theorem lv_eq (x : Nat → Nat) : lv x = lvR (2 ^ 51) x := by
  simp only [lv, lvR, ← Nat.pow_mul]

/-- The columns `c` of a product `x · y` (of numbers below `2R`, here `2⁵²`),
as `accLo` and `accHi` sum them: the low halves of the products `x_i y_j`
with `i + j = c` and the high halves with `i + j + 1 = c`. -/
def colR (R : Nat) (x y : Nat → Nat) (c : Nat) : Nat :=
  (List.range 5).foldl (fun acc i =>
    if i ≤ c ∧ c - i < 5 then acc + x i * y (c - i) % (2 * R) else acc) 0 +
  (List.range 5).foldl (fun acc i =>
    if i + 1 ≤ c ∧ c - (i + 1) < 5 then acc + x i * y (c - (i + 1)) / (2 * R) else acc) 0 * 2

/-- The product identity: `Σ_c col_c Rᶜ = x · y`, with columns `5–9`
separated (`lo + R⁵ hi`). -/
theorem colR_eq (R : Nat) (x y : Nat → Nat) :
    (colR R x y 0 + R * colR R x y 1 + R ^ 2 * colR R x y 2 + R ^ 3 * colR R x y 3 +
      R ^ 4 * colR R x y 4) +
    R ^ 5 * (colR R x y 5 + R * colR R x y 6 + R ^ 2 * colR R x y 7 + R ^ 3 * colR R x y 8 +
      R ^ 4 * colR R x y 9) = lvR R x * lvR R y := by
  have e : lvR R x * lvR R y =
      (x 0 * y 0) +
      R * (x 0 * y 1) +
      R ^ 2 * (x 0 * y 2) +
      R ^ 3 * (x 0 * y 3) +
      R ^ 4 * (x 0 * y 4) +
      R * (x 1 * y 0) +
      R ^ 2 * (x 1 * y 1) +
      R ^ 3 * (x 1 * y 2) +
      R ^ 4 * (x 1 * y 3) +
      R ^ 5 * (x 1 * y 4) +
      R ^ 2 * (x 2 * y 0) +
      R ^ 3 * (x 2 * y 1) +
      R ^ 4 * (x 2 * y 2) +
      R ^ 5 * (x 2 * y 3) +
      R ^ 6 * (x 2 * y 4) +
      R ^ 3 * (x 3 * y 0) +
      R ^ 4 * (x 3 * y 1) +
      R ^ 5 * (x 3 * y 2) +
      R ^ 6 * (x 3 * y 3) +
      R ^ 7 * (x 3 * y 4) +
      R ^ 4 * (x 4 * y 0) +
      R ^ 5 * (x 4 * y 1) +
      R ^ 6 * (x 4 * y 2) +
      R ^ 7 * (x 4 * y 3) +
      R ^ 8 * (x 4 * y 4) := by
    simp only [lvR]; grind
  have h00 := Nat.mod_add_div (x 0 * y 0) (2 * R)
  have h01 := Nat.mod_add_div (x 0 * y 1) (2 * R)
  have h02 := Nat.mod_add_div (x 0 * y 2) (2 * R)
  have h03 := Nat.mod_add_div (x 0 * y 3) (2 * R)
  have h04 := Nat.mod_add_div (x 0 * y 4) (2 * R)
  have h10 := Nat.mod_add_div (x 1 * y 0) (2 * R)
  have h11 := Nat.mod_add_div (x 1 * y 1) (2 * R)
  have h12 := Nat.mod_add_div (x 1 * y 2) (2 * R)
  have h13 := Nat.mod_add_div (x 1 * y 3) (2 * R)
  have h14 := Nat.mod_add_div (x 1 * y 4) (2 * R)
  have h20 := Nat.mod_add_div (x 2 * y 0) (2 * R)
  have h21 := Nat.mod_add_div (x 2 * y 1) (2 * R)
  have h22 := Nat.mod_add_div (x 2 * y 2) (2 * R)
  have h23 := Nat.mod_add_div (x 2 * y 3) (2 * R)
  have h24 := Nat.mod_add_div (x 2 * y 4) (2 * R)
  have h30 := Nat.mod_add_div (x 3 * y 0) (2 * R)
  have h31 := Nat.mod_add_div (x 3 * y 1) (2 * R)
  have h32 := Nat.mod_add_div (x 3 * y 2) (2 * R)
  have h33 := Nat.mod_add_div (x 3 * y 3) (2 * R)
  have h34 := Nat.mod_add_div (x 3 * y 4) (2 * R)
  have h40 := Nat.mod_add_div (x 4 * y 0) (2 * R)
  have h41 := Nat.mod_add_div (x 4 * y 1) (2 * R)
  have h42 := Nat.mod_add_div (x 4 * y 2) (2 * R)
  have h43 := Nat.mod_add_div (x 4 * y 3) (2 * R)
  have h44 := Nat.mod_add_div (x 4 * y 4) (2 * R)
  rw [e, ← h00, ← h01, ← h02, ← h03, ← h04, ← h10, ← h11, ← h12, ← h13, ← h14, ← h20, ← h21, ← h22, ← h23, ← h24, ← h30, ← h31, ← h32, ← h33, ← h34, ← h40, ← h41, ← h42, ← h43, ← h44]
  clear e h00 h01 h02 h03 h04 h10 h11 h12 h13 h14 h20 h21 h22 h23 h24 h30 h31 h32 h33 h34 h40 h41 h42 h43 h44
  simp only [colR, List.range, List.range.loop, List.foldl]
  simp (config := {decide := true}) only [Nat.zero_add, ite_true, ite_false]
  generalize x 0 * y 0 % (2 * R) = l00
  generalize x 0 * y 0 / (2 * R) = d00
  generalize x 0 * y 1 % (2 * R) = l01
  generalize x 0 * y 1 / (2 * R) = d01
  generalize x 0 * y 2 % (2 * R) = l02
  generalize x 0 * y 2 / (2 * R) = d02
  generalize x 0 * y 3 % (2 * R) = l03
  generalize x 0 * y 3 / (2 * R) = d03
  generalize x 0 * y 4 % (2 * R) = l04
  generalize x 0 * y 4 / (2 * R) = d04
  generalize x 1 * y 0 % (2 * R) = l10
  generalize x 1 * y 0 / (2 * R) = d10
  generalize x 1 * y 1 % (2 * R) = l11
  generalize x 1 * y 1 / (2 * R) = d11
  generalize x 1 * y 2 % (2 * R) = l12
  generalize x 1 * y 2 / (2 * R) = d12
  generalize x 1 * y 3 % (2 * R) = l13
  generalize x 1 * y 3 / (2 * R) = d13
  generalize x 1 * y 4 % (2 * R) = l14
  generalize x 1 * y 4 / (2 * R) = d14
  generalize x 2 * y 0 % (2 * R) = l20
  generalize x 2 * y 0 / (2 * R) = d20
  generalize x 2 * y 1 % (2 * R) = l21
  generalize x 2 * y 1 / (2 * R) = d21
  generalize x 2 * y 2 % (2 * R) = l22
  generalize x 2 * y 2 / (2 * R) = d22
  generalize x 2 * y 3 % (2 * R) = l23
  generalize x 2 * y 3 / (2 * R) = d23
  generalize x 2 * y 4 % (2 * R) = l24
  generalize x 2 * y 4 / (2 * R) = d24
  generalize x 3 * y 0 % (2 * R) = l30
  generalize x 3 * y 0 / (2 * R) = d30
  generalize x 3 * y 1 % (2 * R) = l31
  generalize x 3 * y 1 / (2 * R) = d31
  generalize x 3 * y 2 % (2 * R) = l32
  generalize x 3 * y 2 / (2 * R) = d32
  generalize x 3 * y 3 % (2 * R) = l33
  generalize x 3 * y 3 / (2 * R) = d33
  generalize x 3 * y 4 % (2 * R) = l34
  generalize x 3 * y 4 / (2 * R) = d34
  generalize x 4 * y 0 % (2 * R) = l40
  generalize x 4 * y 0 / (2 * R) = d40
  generalize x 4 * y 1 % (2 * R) = l41
  generalize x 4 * y 1 / (2 * R) = d41
  generalize x 4 * y 2 % (2 * R) = l42
  generalize x 4 * y 2 / (2 * R) = d42
  generalize x 4 * y 3 % (2 * R) = l43
  generalize x 4 * y 3 / (2 * R) = d43
  generalize x 4 * y 4 % (2 * R) = l44
  generalize x 4 * y 4 / (2 * R) = d44
  grind

theorem accLo_eq (a b : Nat → Nat) (c : Nat) :
    accLo a b c = (List.range 5).foldl (fun acc i =>
      if i ≤ c ∧ c - i < 5 then acc + a i % 2 ^ 52 * (b (c - i) % 2 ^ 52) % (2 * 2 ^ 51) else acc) 0 := rfl

theorem accHi_eq (a b : Nat → Nat) (c : Nat) :
    accHi a b c = (List.range 5).foldl (fun acc i =>
      if i + 1 ≤ c ∧ c - (i + 1) < 5 then acc + a i % 2 ^ 52 * (b (c - (i + 1)) % 2 ^ 52) / (2 * 2 ^ 51)
      else acc) 0 := rfl

theorem mulNat_col (a b : Nat → Nat) (k : Nat) :
    mulNat a b k = colR (2 ^ 51) (fun i => a i % 2 ^ 52) (fun j => b j % 2 ^ 52) k +
      19 * colR (2 ^ 51) (fun i => a i % 2 ^ 52) (fun j => b j % 2 ^ 52) (k + 5) := by
  simp only [mulNat, colR, accLo_eq, accHi_eq]
  omega_using []

/-- `mul4`'s limbs stand for the product of the low 52 bits of the limbs, modulo `p`. -/
theorem mulNat_mod (a b : Nat → Nat) :
    lv (mulNat a b) % P = lv (fun i => a i % 2 ^ 52) * lv (fun j => b j % 2 ^ 52) % P := by
  have e := colR_eq (2 ^ 51) (fun i => a i % 2 ^ 52) (fun j => b j % 2 ^ 52)
  rw [lv_eq, lv_eq, lv_eq, ← e, show (2 ^ 51 : Nat) ^ 5 = 2 ^ 255 by rfl, fold255]
  simp only [lvR, mulNat_col, Nat.zero_add, Nat.reduceAdd]
  refine congrArg (· % P) ?_
  omega_using []

/-- `mulG`'s limbs are `mul4`'s, summed in another order, plus what it starts from. -/
theorem mulNatG_eq (p : Nat) (a b : Nat → Nat) : ∀ k < 5, mulNatG p a b k = p + mulNat a b k := by
  intro k hk
  rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [mulNatG, gColH, gLoN, gHiN, mulNat, accLo, accHi, List.range, List.range.loop, List.foldl,
      Nat.zero_add, Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceLT, Nat.reduceAdd, and_self, and_true, and_false,
      false_and, ↓reduceIte] <;>
    omega_using []

end VG.Proof.X25519.X86_64.Ifma

end

/-! ### `X25519.X86_64.Ifma.Lanes`, which this module and modules that import it used -/

section

/-! ### `X25519.X86_64.Ifma.Phase`, which this module and modules that import it used -/

section

/-! ### `X25519.X86_64.Ifma.Carry`, which only this module used -/

section

/-!
# X25519 on x86-64 with AVX512_IFMA: carries

`carry r` leaves each limb's low 51 bits plus the bits from 51 up of the limb
below (of the top limb, times 19, for the lowest): the same number modulo `p`
(`carryNat_mod`), in limbs below `2⁵²` if they were below `2⁶³`.
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG VG.X86_64 VG.Impl.X25519.X86_64 VG.Impl.X25519.X86_64.Ifma VG.Proof.X25519 VG.Spec.X25519

/-- The limbs `carry` leaves, with the mask `m` and the constant `k19`. -/
def carryNat (m k19 : Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => (x 0 &&& m) + x 4 / 2 ^ 51 % 2 ^ 52 * (k19 % 2 ^ 52) % 2 ^ 52
  | 1 => (x 1 &&& m) + x 0 / 2 ^ 51
  | 2 => (x 2 &&& m) + x 1 / 2 ^ 51
  | 3 => (x 3 &&& m) + x 2 / 2 ^ 51
  | _ => (x 4 &&& m) + x 3 / 2 ^ 51

theorem carryNat_mod (x : Nat → Nat) (h4 : x 4 < 2 ^ 63) :
    lv (carryNat (2 ^ 51 - 1) 19 x) % P = lv x % P := by
  have e : lv (carryNat (2 ^ 51 - 1) 19 x) + 2 ^ 255 * (x 4 / 2 ^ 51) = lv x + 19 * (x 4 / 2 ^ 51) := by
    simp only [lv, carryNat, Nat.and_two_pow_sub_one_eq_mod]
    omega_using [h4]
  have := fold255 (lv (carryNat (2 ^ 51 - 1) 19 x)) (x 4 / 2 ^ 51)
  rw [e] at this
  simp only [P] at this ⊢
  omega_using [e]

/-- `carry r` run from its start. -/
def carryS (r : Nat → Nat) (h : (Sym.init.run (carry r)).isSome := by decide +kernel) : Sym :=
  (Sym.init.run (carry r)).get h

theorem carryS_eq (r : Nat → Nat) (h : (Sym.init.run (carry r)).isSome) :
    Sym.init.run (carry r) = some (carryS r h) := (Option.some_get _).symm

def carryI : Sym := carryS id
def carryF : Sym := carryS (5 + ·)

theorem carryI_nat (E : Env) (l : Nat) : ∀ k < 5,
    (carryI.reg k).nat E l = carryNat (E.m KM l) (E.m K19 l) (fun i => E.v i l) k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

theorem carryF_nat (E : Env) (l : Nat) : ∀ k < 5,
    (carryF.reg (5 + k)).nat E l = carryNat (E.m KM l) (E.m K19 l) (fun i => E.v (5 + i) l) k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

/-- The bounds `carry r` needs: limbs below `2⁶³`, and the constants. -/
def carryB (r : Nat → Nat) : Bnds :=
  ⟨fun i => if i = r 0 ∨ i = r 1 ∨ i = r 2 ∨ i = r 3 ∨ i = r 4 then 2 ^ 63 - 1 else 2 ^ 64 - 1,
    fun _ => 2 ^ 64 - 1, fun d => if d = KM then 2 ^ 51 - 1 else if d = K19 then 19 else 2 ^ 64 - 1,
    fun _ => 0, fun _ => 2 ^ 64 - 1⟩

theorem carryI_ok : ∀ k < 5, ∀ l < 4, (carryI.reg k).ok (carryB id) l = true ∧
    (carryI.reg k).bnd (carryB id) l < 2 ^ 52 := by decide +kernel

theorem carryF_ok : ∀ k < 5, ∀ l < 4, (carryF.reg (5 + k)).ok (carryB (5 + ·)) l = true ∧
    (carryF.reg (5 + k)).bnd (carryB (5 + ·)) l < 2 ^ 52 := by decide +kernel

theorem carryI_keep : ∀ r < 16, ¬ (r < 5 ∨ (10 ≤ r ∧ r < 13)) → carryI.reg r = .reg r := by
  decide +kernel

theorem carryF_keep : ∀ r < 16, ¬ ((5 ≤ r ∧ r < 13)) → carryF.reg r = .reg r := by
  decide +kernel

theorem carryI_st : carryI.st = [] := by decide +kernel
theorem carryF_st : carryF.st = [] := by decide +kernel

/-! ## The carries of stages 2 and 3 (`carryT`) -/

/-- Stage 2's carry, of its first operand in `ymm10–ymm14`. -/
def carryU : Sym := (Sym.init.run (carryT (10 + ·) 15 5 6)).get (by decide +kernel)
/-- Stage 3's carry, of stage 2's product in `ymm0–ymm4`. -/
def carryR : Sym := (Sym.init.run (carryT id 15 5 6)).get (by decide +kernel)

theorem carryU_eq : Sym.init.run (carryT (10 + ·) 15 5 6) = some carryU := (Option.some_get _).symm
theorem carryR_eq : Sym.init.run (carryT id 15 5 6) = some carryR := (Option.some_get _).symm

theorem carryU_nat (E : Env) (l : Nat) : ∀ k < 5,
    (carryU.reg (10 + k)).nat E l = carryNat (E.m KM l) (E.m K19 l) (fun i => E.v (10 + i) l) k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

theorem carryR_nat (E : Env) (l : Nat) : ∀ k < 5,
    (carryR.reg k).nat E l = carryNat (E.m KM l) (E.m K19 l) (fun i => E.v i l) k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

theorem carryU_ok : ∀ k < 5, ∀ l < 4, (carryU.reg (10 + k)).ok (carryB (10 + ·)) l = true ∧
    (carryU.reg (10 + k)).bnd (carryB (10 + ·)) l < 2 ^ 52 := by decide +kernel

theorem carryR_ok : ∀ k < 5, ∀ l < 4, (carryR.reg k).ok (carryB id) l = true ∧
    (carryR.reg k).bnd (carryB id) l < 2 ^ 52 := by decide +kernel

theorem carryU_keep : ∀ r < 16, ¬ ((5 ≤ r ∧ r < 7) ∨ 10 ≤ r) → carryU.reg r = .reg r := by decide +kernel
theorem carryR_keep : ∀ r < 16, ¬ (r < 7 ∨ r = 15) → carryR.reg r = .reg r := by decide +kernel

theorem carryU_st : carryU.st = [] := by decide +kernel
theorem carryR_st : carryR.st = [] := by decide +kernel

end VG.Proof.X25519.X86_64.Ifma

end

end

/-! ### `X25519.X86_64.Ifma.Block`, which only this module used -/

section

/-!
# X25519 on x86-64 with AVX512_IFMA: what a block leaves in memory

After a block whose stores (`Sym.st`) are 32-byte slots apart, each quadword
of a slot it stored is its term, and every quadword it did not store is as
before.
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG VG.X86_64

/-- The quadword at `base + d`. -/
def mq (m : Mem) (base : Addr) (d : Nat) : BitVec 64 := m.readW (base + BitVec.ofNat 64 d) 64

theorem val_extract (s₀ : State) (t : T) {l : Nat} (hl : l < 4) :
    (t.val s₀).extractLsb' (8 * (8 * l)) (8 * 8) = t.eval s₀ l := by
  have := VG.Proof.Poly1305.X86_64.Avx2.qword256_cat (t.eval s₀ 3) (t.eval s₀ 2) (t.eval s₀ 1)
    (t.eval s₀ 0) hl
  rw [show 8 * (8 * l) = 64 * l by omega_using []]
  refine this.trans ?_
  rcases VG.X86_64.cases4 hl with rfl | rfl | rfl | rfl <;> rfl

/-- Slots 32 bytes apart. -/
def Apart (st : List (Nat × T)) : Prop := st.Pairwise fun x y => x.1 + 32 ≤ y.1 ∨ y.1 + 32 ≤ x.1

instance (st : List (Nat × T)) : Decidable (Apart st) := by unfold Apart; infer_instance

/-- A quadword of a stored slot. -/
theorem stores_mq (s₀ : State) (base : Addr) (m : Mem) :
    ∀ (st : List (Nat × T)) {e : Nat} {t : T} {l : Nat}, (e, t) ∈ st → l < 4 →
      (∀ x ∈ st, x.1 < 2 ^ 62) → Apart st → mq (stores s₀ base st m) base (e + 8 * l) = t.eval s₀ l
  | [], _, _, _, h, _, _, _ => by cases h
  | (e₀, t₀) :: st, e, t, l, h, hl, hs, ha => by
    simp only [Apart, List.pairwise_cons] at ha
    simp only [stores]
    rcases List.mem_cons.1 h with h | h
    · cases h
      rw [mq, BitVec.ofNat_add, ← BitVec.add_assoc,
        readW_writeW_inside _ _ _ (k := 8 * l) (n := 8) (by omega_using [hl]) (by decide), val_extract _ _ hl]
    · have h₀ := ha.1 _ h
      have e1 := readW_writeW_off (stores s₀ base st m) base (t₀.val s₀) (d := e + 8 * l) (e := e₀) (n := 8)
        (by have := hs _ (List.mem_cons_of_mem _ h); simp at this; omega_using [hl, this])
        (by have := hs _ (List.mem_cons_self ..); simp at this; omega_using [this])
        (by simp at h₀; omega_using [hl, h₀])
      exact e1.trans (stores_mq s₀ base m st h hl (fun x hx => hs x (List.mem_cons_of_mem _ hx)) ha.2)

end VG.Proof.X25519.X86_64.Ifma

end

end

/-! ### `X25519.X86_64.Ifma.Stage`, which only this module used -/

section

/-!
# X25519 on x86-64 with AVX512_IFMA: the stages' operands

The blocks between the carries and the products of an iteration, run
symbolically: each output limb, lane by lane, as a number (`rfl`), and its
bounds (`decide`).
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG VG.X86_64 VG.Impl.X25519.X86_64 VG.Impl.X25519.X86_64.Ifma VG.Proof.X25519 VG.Spec.X25519

/-- A block run from its start. -/
def symOf (is : List Instr) (h : (Sym.init.run is).isSome := by decide +kernel) : Sym :=
  (Sym.init.run is).get h

theorem symOf_eq (is : List Instr) (h : (Sym.init.run is).isSome) :
    Sym.init.run is = some (symOf is h) := (Option.some_get _).symm

/-! ## Stage 1 -/

def s1a : Sym := symOf stage1a

/-- `(x₂ + bias - z₂, x₂ + z₂, x₃ + bias - z₃, x₃ + z₃)`, limb `j`. -/
def s1aNat (E : Env) (j : Nat) : Nat → Nat
  | 0 => E.v j 0 + (E.m (kb j) 0 - E.v j 1)
  | 1 => E.v j 0 + E.v j 1
  | 2 => E.v j 2 + (E.m (kb j) 2 - E.v j 3)
  | _ => E.v j 2 + E.v j 3

theorem s1a_nat (E : Env) : ∀ j < 5, ∀ l < 4, (s1a.reg j).nat E l = s1aNat E j l := by
  intro j hj l hl
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases VG.X86_64.cases4 hl with rfl | rfl | rfl | rfl <;> rfl

/-- Bounds: limbs below `2⁶¹`, and the bias. -/
def s1aB : Bnds :=
  ⟨fun i => if i < 5 then 2 ^ 61 - 1 else 2 ^ 64 - 1, fun _ => 2 ^ 64 - 1,
    fun d => if d = KB0 then 2 ^ 62 - 38912 else if d = KB1 then 2 ^ 62 - 2048 else 2 ^ 64 - 1,
    fun d => if d = KB0 then 2 ^ 62 - 38912 else if d = KB1 then 2 ^ 62 - 2048 else 0, fun _ => 2 ^ 64 - 1⟩

theorem s1a_ok : ∀ j < 5, ∀ l < 4, (s1a.reg j).ok s1aB l = true ∧ (s1a.reg j).bnd s1aB l < 2 ^ 63 := by
  decide +kernel

theorem s1a_keep : ∀ r < 16, 5 ≤ r → ¬ (10 ≤ r ∧ r < 13) → s1a.reg r = .reg r := by decide +kernel
theorem s1a_st : s1a.st = [] := by decide +kernel

def s1b : Sym := symOf stage1b

/-- `vidx`'s index of the first operand, a quadword: the mask's doublewords
below 4, by `K4D`, onto `KIU`'s. -/
def idxU : T := .xor (.and (.reg 15) (.ld K4D)) (.ld KIU)
/-- The second operand's, onto `KIV`'s. -/
def idxV : T := .xor (.and (.reg 15) (.ld K4D)) (.ld KIV)

theorem s1b_regsU : ∀ j < 5, s1b.reg (10 + j) = .pd idxU (.reg j) := by decide +kernel
theorem s1b_regsV : ∀ j < 5, s1b.reg (5 + j) = .pd idxV (.reg j) := by decide +kernel
theorem s1b_st : s1b.st = [] := by decide +kernel
theorem s1b_keep : ∀ r < 5, s1b.reg r = .reg r := by decide +kernel

/-! ## Stage 2 -/

def s2a : Sym := symOf stage2a

/-- `(AA, AA + bias - BB, DA + CB, DA + bias - CB)` from `(BB, AA, CB, DA)`, limb `j`. -/
def s2aU (E : Env) (j : Nat) : Nat → Nat
  | 0 => E.v j 1
  | 1 => E.v j 1 + (E.m (kb j) 1 - E.v j 0)
  | 2 => E.v j 3 + E.v j 2
  | _ => E.v j 3 + (E.m (kb j) 3 - E.v j 2)

theorem s2a_nat (E : Env) : ∀ j < 5, ∀ l < 4, (s2a.reg (10 + j)).nat E l = s2aU E j l := by
  intro j hj l hl
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases VG.X86_64.cases4 hl with rfl | rfl | rfl | rfl <;> rfl

theorem s2a_ok : ∀ j < 5, ∀ l < 4, (s2a.reg (10 + j)).ok s1aB l = true ∧
    (s2a.reg (10 + j)).bnd s1aB l < 2 ^ 63 := by
  decide +kernel

theorem s2a_keep : ∀ r < 5, s2a.reg r = .reg r := by decide +kernel
theorem s2a_st : s2a.st = [] := by decide +kernel

def s2b : Sym := symOf stage2b

/-- No bounds: for the blocks that only move quadwords. -/
def topB : Bnds := ⟨fun _ => 2 ^ 64 - 1, fun _ => 2 ^ 64 - 1, fun _ => 2 ^ 64 - 1, fun _ => 0, fun _ => 2 ^ 64 - 1⟩

theorem s2b_nat (E : Env) : ∀ j < 5, ∀ l < 4, (s2b.reg (5 + j)).nat E l =
    if l < 2 then E.m (KA24 + 32 * j) l else E.v (10 + j) l := by
  intro j hj l hl
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases VG.X86_64.cases4 hl with rfl | rfl | rfl | rfl <;> rfl
theorem s2b_ok : ∀ j < 5, ∀ l < 4, (s2b.reg (5 + j)).ok topB l = true := by decide +kernel
theorem s2b_st : s2b.st = [] := by decide +kernel
theorem s2b_keep : ∀ r < 16, (r < 5 ∨ 10 ≤ r) → s2b.reg r = .reg r := by decide +kernel

/-! ## Stage 3 -/

def s3b : Sym := symOf stage3b

theorem s3b_nat (E : Env) : ∀ j < 5, ∀ l < 4,
    (s3b.reg (10 + j)).nat E l = (if l < 2 then E.v (10 + j) l else E.v j l) ∧
    (s3b.reg (5 + j)).nat E l = (if l < 2 then E.v j l else E.m (KX1 + 32 * j) l) := by
  intro j hj l hl
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases VG.X86_64.cases4 hl with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
theorem s3b_ok : ∀ j < 5, ∀ l < 4, (s3b.reg (10 + j)).ok topB l = true ∧ (s3b.reg (5 + j)).ok topB l = true := by
  decide +kernel
theorem s3b_st : s3b.st = [] := by decide +kernel

/-! ## The mask -/

def mkS : Sym := symOf vmask

theorem mkS_reg : mkS.reg 15 = .bc (.lane0 (.gpr .rcx)) := by decide +kernel
theorem mkS_keep : ∀ r < 15, mkS.reg r = .reg r := by decide +kernel
theorem mkS_st : mkS.st = [] := by decide +kernel

end VG.Proof.X25519.X86_64.Ifma

end

end

/-!
# X25519 on x86-64 with AVX512_IFMA: the blocks of an iteration

Each block of `vstep` as a fact about states: the limbs it leaves in registers
and slots (`lanes`, `slotv`), as numbers, from those it starts with, and what
it keeps.
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG VG.X86_64 VG.Impl.X25519.X86_64 VG.Impl.X25519.X86_64.Ifma VG.Proof.X25519 VG.Spec.X25519
open VG.Proof.Poly1305.X86_64.Avx2 (xr xi qw sel4)

theorem xi_xr : ∀ r < 16, xi (xr r) = r := by decide

/-- Limb `i` of lane `l` of the registers from `r` up. -/
def lanes (s : State) (r l i : Nat) : Nat := (qw s (xr (r + i)) l).toNat

/-- Limb `i` of lane `l` of the slot at `d`. -/
def slotv (m : Mem) (base : Addr) (d l i : Nat) : Nat := (mq m base (d + 32 * i + 8 * l)).toNat

/-- The quadword of `vpermd`'s indices of the doublewords of lane `q`. -/
def kq (q : Nat) : BitVec 64 := BitVec.ofNat 64 (2 * q + (2 * q + 1) * 2 ^ 32)
/-- The quadwords of `vidx`'s indices: `KIU`'s, of the lanes `(0, 1, 3, 2)`,
and `KIV`'s, of the lanes `(0, 1, 0, 1)`. -/
def kiu (l : Nat) : BitVec 64 := kq (if l < 2 then l else 5 - l)
def kiv (l : Nat) : BitVec 64 := kq (l % 2)

/-- The constants of the working space, with `x₁`'s limbs. -/
structure Consts (m : Mem) (base : Addr) (x1 : Nat → Nat) : Prop where
  km : ∀ l < 4, (mq m base (KM + 8 * l)).toNat = 2 ^ 51 - 1
  k19 : ∀ l < 4, (mq m base (K19 + 8 * l)).toNat = 19
  kb0 : ∀ l < 4, (mq m base (KB0 + 8 * l)).toNat = 2 ^ 62 - 38912
  kb1 : ∀ l < 4, (mq m base (KB1 + 8 * l)).toNat = 2 ^ 62 - 2048
  a24 : ∀ i < 5, ∀ l < 4, slotv m base KA24 l i = if i = 0 ∧ l = 1 then 121665 else 0
  kx1 : ∀ i < 5, ∀ l < 4, slotv m base KX1 l i = if l = 3 then x1 i else if i = 0 ∧ l ≠ 1 then 1 else 0
  x1 : ∀ i < 5, x1 i < 2 ^ 52
  k13 : ∀ l < 4, (mq m base (K13 + 8 * l)).toNat = 2 ^ 13 - 1
  k26 : ∀ l < 4, (mq m base (K26 + 8 * l)).toNat = 2 ^ 26 - 1
  k39 : ∀ l < 4, (mq m base (K39 + 8 * l)).toNat = 2 ^ 39 - 1
  k4d : ∀ l < 4, mq m base (K4D + 8 * l) = 0x0000000400000004
  kiu : ∀ l < 4, mq m base (KIU + 8 * l) = kiu l
  kiv : ∀ l < 4, mq m base (KIV + 8 * l) = kiv l

/-- The constants the carries and the differences read. -/
structure CConsts (m : Mem) (base : Addr) : Prop where
  km : ∀ l < 4, (mq m base (KM + 8 * l)).toNat = 2 ^ 51 - 1
  k19 : ∀ l < 4, (mq m base (K19 + 8 * l)).toNat = 19
  kb0 : ∀ l < 4, (mq m base (KB0 + 8 * l)).toNat = 2 ^ 62 - 38912
  kb1 : ∀ l < 4, (mq m base (KB1 + 8 * l)).toNat = 2 ^ 62 - 2048

theorem Consts.c {m : Mem} {base : Addr} {x1 : Nat → Nat} (hk : Consts m base x1) : CConsts m base :=
  ⟨hk.km, hk.k19, hk.kb0, hk.kb1⟩

theorem envOf_m {s : State} {base : Addr} (hs : s.gpr .rdi = base) (d l : Nat) :
    (envOf s).m d l = (mq s.mem base (d + 8 * l)).toNat := by
  simp only [envOf, mq, hs]

theorem envOf_v (s : State) (r l : Nat) : (envOf s).v r l = (qw s (xr r) l).toNat := rfl

/-- The environment's bounds, from the registers and memory. -/
theorem envOK_of {s : State} {base : Addr} (hs : s.gpr .rdi = base) {B : Bnds}
    (hv : ∀ r l, l < 4 → (qw s (xr r) l).toNat ≤ B.v r) (hg : ∀ g, B.g g = 2 ^ 64 - 1)
    (hm : ∀ d l, l < 4 → (mq s.mem base (d + 8 * l)).toNat ≤ B.m d)
    (hml : ∀ d l, l < 4 → B.ml d ≤ (mq s.mem base (d + 8 * l)).toNat)
    (hh : ∀ r l, l < 4 → (qwH s (hr r) l).toNat ≤ B.h r := by intros; exact Nat.le_sub_one_of_lt (BitVec.isLt _)) :
    EnvOK s B :=
  ⟨hv, fun g => by rw [hg]; exact Nat.le_sub_one_of_lt (BitVec.isLt _),
    fun d k hk => by have := hm d k hk; simpa only [mq, hs] using this,
    fun d k hk => by have := hml d k hk; simpa only [mq, hs] using this, hh⟩

theorem lt64 (x : BitVec 64) : x.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt x.isLt

/-- What a block run symbolically leaves in a register. -/
theorem SRel.out {σ : Sym} {s₀ s : State} (h : SRel σ s₀ s) {B : Bnds} (hE : EnvOK s₀ B) {r l : Nat}
    (hr : r < 16) (hl : l < 4) (ho : (σ.reg r).ok B l = true) :
    (qw s (xr r) l).toNat = (σ.reg r).nat (envOf s₀) l ∧ (qw s (xr r) l).toNat ≤ (σ.reg r).bnd B l := by
  have := h.nat hE (r := xr r) hl (by rw [xi_xr r hr]; exact ho)
  rwa [xi_xr r hr] at this

theorem SRel.keep {σ : Sym} {s₀ s : State} (h : SRel σ s₀ s) {r l : Nat} (hr : r < 16) (hl : l < 4)
    (hk : σ.reg r = .reg r) : qw s (xr r) l = qw s₀ (xr r) l := by
  rw [h.reg _ l hl, xi_xr r hr, hk]; rfl

/-- Limb `i` of lane `l` of `ymm (16 + i)`, as a number. -/
def hlanes (s : State) (l i : Nat) : Nat := (qwH s (hr i) l).toNat

theorem hidx_hr : ∀ r < 16, hidx (hr r) = r := by decide

/-- The term a block run symbolically leaves in `ymm (16 + r)`. -/
theorem SRel.hterm {σ : Sym} {s₀ s : State} (h : SRel σ s₀ s) {r l : Nat} (hr16 : r < 16) (hl : l < 4) :
    qwH s (hr r) l = (σ.hreg r).eval s₀ l := by
  rw [h.hreg _ l hl, hidx_hr r hr16]

/-! ## Carries -/

theorem kx1_le {m : Mem} {base : Addr} {x1 : Nat → Nat} (hk : Consts m base x1) {i l : Nat} (hi : i < 5)
    (hl : l < 4) : slotv m base KX1 l i < 2 ^ 52 := by
  rw [hk.kx1 i hi l hl]; have := hk.x1 i hi; split <;> [omega_arith; split <;> omega_arith]

/-- What `carry r` leaves: limbs `r0` to `r0 + 4` carried. -/
def CarryPost (r0 : Nat) (s s' : State) : Prop :=
  vm s s' = s' ∧ s'.mem = s.mem ∧
    (∀ l < 4, ∀ i < 5, lanes s' r0 l i = carryNat (2 ^ 51 - 1) 19 (lanes s r0 l) i ∧
      lanes s' r0 l i < 2 ^ 52) ∧
    (∀ r < 16, ¬ (r0 ≤ r ∧ r < r0 + 5) → ¬ (10 ≤ r ∧ r < 13) → ∀ l < 4, qw s' (xr r) l = qw s (xr r) l)

theorem carry_env {r : Nat → Nat} {r0 : Nat} (hr : ∀ i, r i = r0 + i) {s : State} {base : Addr}
    (hs : s.gpr .rdi = base) (hk : CConsts s.mem base)
    (hx : ∀ l < 4, ∀ i < 5, lanes s r0 l i < 2 ^ 63) : EnvOK s (carryB r) := by
  refine envOK_of hs (fun r' l hl => ?_) (fun _ => rfl) (fun d l hl => ?_) (fun _ _ _ => Nat.zero_le _)
  · simp only [carryB, hr]
    split
    · rename_i h
      have : ∃ i < 5, r' = r0 + i := by rcases h with h | h | h | h | h <;> exact ⟨_, by omega_arith, h⟩
      obtain ⟨i, hi, rfl⟩ := this
      exact Nat.le_sub_one_of_lt (hx l hl i hi)
    · exact lt64 _
  · simp only [carryB]
    split
    · subst_vars; rw [hk.km l hl]
    · split
      · subst_vars; rw [hk.k19 l hl]
      · exact lt64 _

theorem carryI_wp {s : State} {base : Addr}
    (hs : s.gpr .rdi = base) (hc : Ctx s) (hk : CConsts s.mem base)
    (hx : ∀ l < 4, ∀ i < 5, lanes s 0 l i < 2 ^ 63) :
    WP isa (.block (carry id)) s (CarryPost 0 s) := by
  have hE := carry_env (r := id) (fun i => (Nat.zero_add i).symm) hs hk hx
  have e : Sym.init.run (carry id) = some carryI := carryS_eq id _
  refine WP.mono (run_ok hc e) fun s' h => ?_
  refine ⟨h.eq, by rw [h.mem, carryI_st]; rfl, fun l hl i hi => ?_, fun r hr h1 h2 l hl => ?_⟩
  · obtain ⟨o, b⟩ := carryI_ok i hi l hl
    obtain ⟨e, be⟩ := h.out hE (by omega_arith) hl o
    have hs' : (fun j => lanes s 0 l j) = fun j => (envOf s).v j l := by
      funext j; simp only [lanes, Nat.zero_add, envOf_v]
    refine ⟨?_, by simp only [lanes, Nat.zero_add]; omega_arith⟩
    simp only [lanes, Nat.zero_add] at e ⊢
    rw [e, carryI_nat _ _ i hi, envOf_m hs, envOf_m hs, hk.km l hl, hk.k19 l hl, ← hs']
  · exact h.keep hr hl (carryI_keep r hr (by omega_arith))

theorem carryF_wp {s : State} {base : Addr}
    (hs : s.gpr .rdi = base) (hc : Ctx s) (hk : CConsts s.mem base)
    (hx : ∀ l < 4, ∀ i < 5, lanes s 5 l i < 2 ^ 63) :
    WP isa (.block (carry (5 + ·))) s (CarryPost 5 s) := by
  have hE := carry_env (r := (5 + ·)) (fun i => rfl) hs hk hx
  have e : Sym.init.run (carry (5 + ·)) = some carryF := carryS_eq (5 + ·) _
  refine WP.mono (run_ok hc e) fun s' h => ?_
  refine ⟨h.eq, by rw [h.mem, carryF_st]; rfl, fun l hl i hi => ?_, fun r hr h1 h2 l hl => ?_⟩
  · obtain ⟨o, b⟩ := carryF_ok i hi l hl
    obtain ⟨e, be⟩ := h.out hE (by omega_arith) hl o
    have hs' : (fun j => lanes s 5 l j) = fun j => (envOf s).v (5 + j) l := by
      funext j; simp only [lanes, envOf_v]
    refine ⟨?_, by simp only [lanes]; omega_arith⟩
    simp only [lanes] at e ⊢
    rw [e, carryF_nat _ _ i hi, envOf_m hs, envOf_m hs, hk.km l hl, hk.k19 l hl, ← hs']
  · exact h.keep hr hl (carryF_keep r hr (by omega_arith))

/-! ## Memory -/

open VG.Proof.X25519.X86_64 (Outside ofs word off) in
/-- Stores to slots in `[o, o + n)` change nothing outside it. -/
theorem stores_outside (s₀ : State) (base : Addr) (m : Mem) {o n : Nat} (hn : o + n < 2 ^ 63) :
    ∀ st : List (Nat × T), (∀ e ∈ st, o ≤ e.1 ∧ e.1 + 32 ≤ o + n) →
      Outside base o n m (stores s₀ base st m)
  | [], _ => fun _ _ => rfl
  | (e, t) :: st, h => by
    intro x hx
    have h₀ := h _ (List.mem_cons_self ..)
    simp only at h₀
    simp only [stores]
    rw [writeW_byte_off _ _ _ _ ?_]
    · exact stores_outside s₀ base m hn st (fun x hx => h x (List.mem_cons_of_mem _ hx)) x hx
    · show 256 / 8 ≤ (x - (base + BitVec.ofNat 64 e)).toNat
      rw [Offset.sub_add_eq, Offset.toNat_sub_ofNat]
      simp only [ofs] at hx
      have := (x - base).isLt
      rw [Nat.mod_eq_of_lt (show e < 2 ^ 64 by omega_arith)]
      omega_arith

theorem mq_eq_word (m : Mem) (base : Addr) (d : Nat) : mq m base d = word m base d := rfl

/-! ## Products -/

/-- What `mul4 a` leaves: the product of the slot `a` and `ymm5–ymm9`, lane by
lane, in `ymm0–ymm4`. -/
def MulPost (base : Addr) (a : Nat) (s s' : State) : Prop :=
  vm s s' = s' ∧ s'.mem = s.mem ∧
    (∀ l < 4, ∀ i < 5, lanes s' 0 l i = mulNat (slotv s.mem base a l) (lanes s 5 l) i ∧
      lanes s' 0 l i < 2 ^ 61) ∧
    (∀ r < 16, 5 ≤ r → r < 10 ∨ r = 15 → ∀ l < 4, qw s' (xr r) l = qw s (xr r) l)

theorem mul4_wp {a : Nat} (ha : a % 32 = 0) {σ : Sym}
    (he : Sym.init.run (mul4 a) = some σ)
    (hnat : ∀ E l, ∀ k < 5, (σ.reg k).nat E l = mulNat (fun i => E.m (a + 32 * i) l) (fun j => E.v (5 + j) l) k)
    (hok : ∀ k < 5, ∀ l < 4, (σ.reg k).ok (mulB a) l = true ∧ (σ.reg k).bnd (mulB a) l < 2 ^ 61)
    (hkeep : ∀ r < 16, 5 ≤ r → r < 10 ∨ r = 15 → σ.reg r = .reg r) (hst : σ.st = [])
    {s : State} {base : Addr} (hs : s.gpr .rdi = base) (hc : Ctx s)
    (hx : ∀ l < 4, ∀ i < 5, slotv s.mem base a l i < 2 ^ 52)
    (hy : ∀ l < 4, ∀ i < 5, lanes s 5 l i < 2 ^ 52) :
    WP isa (.block (mul4 a)) s (MulPost base a s) := by
  have hE : EnvOK s (mulB a) := by
    refine envOK_of hs (fun r l hl => ?_) (fun _ => rfl) (fun d l hl => ?_) (fun _ _ _ => Nat.zero_le _)
    · simp only [mulB]
      split
      · rename_i h
        have := hy l hl (r - 5) (by omega_arith)
        simp only [lanes, show 5 + (r - 5) = r by omega_arith] at this
        omega_arith
      · exact lt64 _
    · simp only [mulB]
      split
      · rename_i h
        obtain ⟨i, hi, rfl⟩ : ∃ i < 5, d = a + 32 * i := ⟨(d - a) / 32, by omega_arith, by omega_arith⟩
        have := hx l hl i hi
        simp only [slotv] at this
        omega_arith
      · exact lt64 _
  refine WP.mono (run_ok hc he) fun s' h => ?_
  refine ⟨h.eq, by rw [h.mem, hst]; rfl, fun l hl i hi => ?_, fun r hr h1 h2 l hl => h.keep hr hl (hkeep r hr h1 h2)⟩
  obtain ⟨o, b⟩ := hok i hi l hl
  obtain ⟨e, be⟩ := h.out hE (by omega_arith) hl o
  simp only [lanes, Nat.zero_add] at e ⊢
  refine ⟨?_, by omega_arith⟩
  have hf : (fun i => (envOf s).m (a + 32 * i) l) = slotv s.mem base a l :=
    funext fun j => by rw [envOf_m hs, slotv]
  have hg : (fun j => (envOf s).v (5 + j) l) = lanes s 5 l := funext fun j => rfl
  rw [e, hnat _ _ i hi, hf, hg]

/-- What `mulG` leaves: the product of `ymm10–ymm14` and `ymm5–ymm9`, lane by
lane, in `ymm0–ymm4`, added with `pre` to lanes 0 and 1 of what they held. -/
def MulPostG (pre : Bool) (s s' : State) : Prop :=
  vm s s' = s' ∧ s'.mem = s.mem ∧
    (∀ l < 4, ∀ i < 5, lanes s' 0 l i =
        (if pre = true ∧ l < 2 then lanes s 0 l i else 0) + mulNat (lanes s 10 l) (lanes s 5 l) i ∧
      lanes s' 0 l i < 2 ^ 62 ∧ (pre = false → lanes s' 0 l i < 2 ^ 61)) ∧
    (∀ r < 15, 5 ≤ r → ∀ l < 4, qw s' (xr r) l = qw s (xr r) l)

theorem mulGB_env {s : State} {base : Addr} (hs : s.gpr .rdi = base)
    (hp : ∀ l < 4, ∀ i < 5, lanes s 0 l i < 2 ^ 61)
    (hx : ∀ l < 4, ∀ i < 5, lanes s 10 l i < 2 ^ 52)
    (hy : ∀ l < 4, ∀ i < 5, lanes s 5 l i < 2 ^ 52) : EnvOK s mulGB := by
  refine envOK_of hs (fun r l hl => ?_) (fun _ => rfl) (fun _ _ _ => lt64 _) (fun _ _ _ => Nat.zero_le _)
  simp only [mulGB]
  split
  · rename_i h
    rcases (by omega_arith : r < 10 ∨ 10 ≤ r) with h' | h'
    · have := hy l hl (r - 5) (by omega_arith)
      simp only [lanes, show 5 + (r - 5) = r by omega_arith] at this
      omega_arith
    · have := hx l hl (r - 10) (by omega_arith)
      simp only [lanes, show 10 + (r - 10) = r by omega_arith] at this
      omega_arith
  · split
    · have := hp l hl r (by omega_arith); simp only [lanes, Nat.zero_add] at this; omega_arith
    · exact lt64 _

theorem mulG0_wp {s : State} {base : Addr} (hs : s.gpr .rdi = base) (hc : Ctx s)
    (hx : ∀ l < 4, ∀ i < 5, lanes s 10 l i < 2 ^ 52)
    (hy : ∀ l < 4, ∀ i < 5, lanes s 5 l i < 2 ^ 52) :
    WP isa (.block (mulG false)) s fun s' => MulPostG false s s' ∧
      ∀ l < 4, qw s' (xr 15) l = qw s (xr 15) l := by
  have hE : EnvOK s mulG0B := by
    refine envOK_of hs (fun r l hl => ?_) (fun _ => rfl) (fun _ _ _ => lt64 _) (fun _ _ _ => Nat.zero_le _)
    simp only [mulG0B]
    split
    · rename_i h
      rcases (by omega_arith : r < 10 ∨ 10 ≤ r) with h' | h'
      · have := hy l hl (r - 5) (by omega_arith)
        simp only [lanes, show 5 + (r - 5) = r by omega_arith] at this
        omega_arith
      · have := hx l hl (r - 10) (by omega_arith)
        simp only [lanes, show 10 + (r - 10) = r by omega_arith] at this
        omega_arith
    · exact lt64 _
  refine WP.mono (run_ok hc mulG0_eq) fun s' h => ?_
  refine ⟨⟨h.eq, by rw [h.mem]; exact congrArg (fun st => stores s (s.gpr .rdi) st s.mem) mulG0_st,
    fun l hl i hi => ?_, fun r hr h1 l hl => h.keep (by omega_arith) hl (mulG0_keep r (by omega_arith) h1)⟩,
    fun l hl => h.keep (by decide) hl (mulG0_keep 15 (by decide) (by decide))⟩
  obtain ⟨o, b⟩ := mulG0_ok i hi l hl
  obtain ⟨e, be⟩ := h.out hE (by omega_arith) hl o
  simp only [lanes, Nat.zero_add] at e ⊢
  refine ⟨?_, by omega_arith, fun _ => by omega_arith⟩
  have hf : (fun i => (envOf s).v (10 + i) l) = lanes s 10 l := funext fun j => rfl
  have hg : (fun j => (envOf s).v (5 + j) l) = lanes s 5 l := funext fun j => rfl
  rw [e]
  show (mulG0.reg i).nat (envOf s) l = _
  rw [mulG0_nat _ _ i hi, hf, hg, mulNatG_eq _ _ _ i hi]
  simp

theorem mulG1_wp {s : State} {base : Addr} (hs : s.gpr .rdi = base) (hc : Ctx s)
    (hp : ∀ l < 4, ∀ i < 5, lanes s 0 l i < 2 ^ 61)
    (hx : ∀ l < 4, ∀ i < 5, lanes s 10 l i < 2 ^ 52)
    (hy : ∀ l < 4, ∀ i < 5, lanes s 5 l i < 2 ^ 52) :
    WP isa (.block (mulG true)) s (MulPostG true s) := by
  have hE := mulGB_env hs hp hx hy
  refine WP.mono (run_ok hc mulG1_eq) fun s' h => ?_
  refine ⟨h.eq, by rw [h.mem]; exact congrArg (fun st => stores s (s.gpr .rdi) st s.mem) mulG1_st,
    fun l hl i hi => ?_, fun r hr h1 l hl => h.keep (by omega_arith) hl (mulG1_keep r hr h1)⟩
  obtain ⟨o, b⟩ := mulG1_ok i hi l hl
  obtain ⟨e, be⟩ := h.out hE (by omega_arith) hl o
  simp only [lanes, Nat.zero_add] at e ⊢
  refine ⟨?_, by omega_arith, fun h => by cases h⟩
  have hf : (fun i => (envOf s).v (10 + i) l) = lanes s 10 l := funext fun j => rfl
  have hg : (fun j => (envOf s).v (5 + j) l) = lanes s 5 l := funext fun j => rfl
  rw [e]
  show (mulG1.reg i).nat (envOf s) l = _
  rw [mulG1_nat _ l hl i hi, hf, hg, mulNatG_eq _ _ _ i hi]
  simp only [true_and, envOf_v]

/-! ## The carries of stages 2 and 3 -/

/-- What stage 2's carry leaves: `ymm10–ymm14` carried. -/
theorem carryU_wp {s : State} {base : Addr}
    (hs : s.gpr .rdi = base) (hc : Ctx s) (hk : CConsts s.mem base)
    (hx : ∀ l < 4, ∀ i < 5, lanes s 10 l i < 2 ^ 63) :
    WP isa (.block (carryT (10 + ·) 15 5 6)) s fun s' => vm s s' = s' ∧ s'.mem = s.mem ∧
      (∀ l < 4, ∀ i < 5, lanes s' 10 l i = carryNat (2 ^ 51 - 1) 19 (lanes s 10 l) i ∧
        lanes s' 10 l i < 2 ^ 52) ∧
      (∀ r < 5, ∀ l < 4, qw s' (xr r) l = qw s (xr r) l) := by
  have hE := carry_env (r := (10 + ·)) (fun i => rfl) hs hk hx
  refine WP.mono (run_ok hc carryU_eq) fun s' h => ?_
  refine ⟨h.eq, by rw [h.mem, carryU_st]; rfl, fun l hl i hi => ?_,
    fun r hr l hl => h.keep (by omega_arith) hl (carryU_keep r (by omega_arith) (by omega_arith))⟩
  obtain ⟨o, b⟩ := carryU_ok i hi l hl
  obtain ⟨e, be⟩ := h.out hE (by omega_arith) hl o
  have hs' : (fun j => lanes s 10 l j) = fun j => (envOf s).v (10 + j) l := by
    funext j; simp only [lanes, envOf_v]
  refine ⟨?_, by simp only [lanes]; omega_arith⟩
  simp only [lanes] at e ⊢
  rw [e, carryU_nat _ _ i hi, envOf_m hs, envOf_m hs, hk.km l hl, hk.k19 l hl, ← hs']

/-- What stage 3's carry leaves: `ymm0–ymm4` carried, and `ymm10–ymm14` as they were. -/
theorem carryR_wp {s : State} {base : Addr}
    (hs : s.gpr .rdi = base) (hc : Ctx s) (hk : CConsts s.mem base)
    (hx : ∀ l < 4, ∀ i < 5, lanes s 0 l i < 2 ^ 63) :
    WP isa (.block (carryT id 15 5 6)) s fun s' => vm s s' = s' ∧ s'.mem = s.mem ∧
      (∀ l < 4, ∀ i < 5, lanes s' 0 l i = carryNat (2 ^ 51 - 1) 19 (lanes s 0 l) i ∧
        lanes s' 0 l i < 2 ^ 52) ∧
      (∀ r < 15, 10 ≤ r → ∀ l < 4, qw s' (xr r) l = qw s (xr r) l) := by
  have hE := carry_env (r := id) (fun i => (Nat.zero_add i).symm) hs hk hx
  refine WP.mono (run_ok hc carryR_eq) fun s' h => ?_
  refine ⟨h.eq, by rw [h.mem, carryR_st]; rfl, fun l hl i hi => ?_,
    fun r hr h1 l hl => h.keep (by omega_arith) hl (carryR_keep r (by omega_arith) (by omega_arith))⟩
  obtain ⟨o, b⟩ := carryR_ok i hi l hl
  obtain ⟨e, be⟩ := h.out hE (by omega_arith) hl o
  have hs' : (fun j => lanes s 0 l j) = fun j => (envOf s).v j l := by
    funext j; simp only [lanes, Nat.zero_add, envOf_v]
  refine ⟨?_, by simp only [lanes, Nat.zero_add]; omega_arith⟩
  simp only [lanes, Nat.zero_add] at e ⊢
  rw [e, carryR_nat _ _ i hi, envOf_m hs, envOf_m hs, hk.km l hl, hk.k19 l hl, ← hs']

/-! ## The stages -/

/-- The bias's limb `j`. -/
def kbv (j : Nat) : Nat := if j = 0 then 2 ^ 62 - 38912 else 2 ^ 62 - 2048

theorem kb_m {m : Mem} {base : Addr} (hk : CConsts m base) {j l : Nat} (hl : l < 4) :
    (mq m base (kb j + 8 * l)).toNat = kbv j := by
  simp only [kb, kbv]; split
  · exact hk.kb0 l hl
  · exact hk.kb1 l hl

/-- The environment of a block that reads products below `2⁶¹` in `ymm0–ymm4`
and the bias. -/
theorem s1aB_env {s : State} {base : Addr} (hs : s.gpr .rdi = base) (hk : CConsts s.mem base)
    (hx : ∀ l < 4, ∀ i < 5, lanes s 0 l i < 2 ^ 61) : EnvOK s s1aB := by
  refine envOK_of hs (fun r l hl => ?_) (fun _ => rfl) (fun d l hl => ?_) (fun d l hl => ?_)
  · simp only [s1aB]
    split
    · have := hx l hl r (by omega_arith); simp only [lanes, Nat.zero_add] at this; omega_arith
    · exact lt64 _
  · simp only [s1aB]
    split
    · subst_vars; rw [hk.kb0 l hl]
    · split
      · subst_vars; rw [hk.kb1 l hl]
      · exact lt64 _
  · simp only [s1aB]
    split
    · subst_vars; rw [hk.kb0 l hl]
    · split
      · subst_vars; rw [hk.kb1 l hl]
      · exact Nat.zero_le _

/-- Stage 1's differences and sums, limb `i` of lane `l`, from the lanes `x`
(`x l i`), `(x₂, z₂, x₃, z₃)`: `(B, A, D, C)`. -/
def sumDiff (x : Nat → Nat → Nat) (l i : Nat) : Nat :=
  match l with
  | 0 => x 0 i + (kbv i - x 1 i)
  | 1 => x 0 i + x 1 i
  | 2 => x 2 i + (kbv i - x 3 i)
  | _ => x 2 i + x 3 i

theorem s1a_wp {s : State} {base : Addr} (hs : s.gpr .rdi = base) (hc : Ctx s)
    (hk : CConsts s.mem base) (hx : ∀ l < 4, ∀ i < 5, lanes s 0 l i < 2 ^ 61) :
    WP isa (.block stage1a) s fun s' => vm s s' = s' ∧ s'.mem = s.mem ∧
      (∀ l < 4, ∀ i < 5, lanes s' 0 l i = sumDiff (lanes s 0) l i ∧ lanes s' 0 l i < 2 ^ 63) ∧
      (∀ r < 16, 5 ≤ r → ¬ (10 ≤ r ∧ r < 13) → ∀ l < 4, qw s' (xr r) l = qw s (xr r) l) := by
  have hE := s1aB_env hs hk hx
  have e : Sym.init.run stage1a = some s1a := symOf_eq _ _
  refine WP.mono (run_ok hc e) fun s' h => ?_
  refine ⟨h.eq, by rw [h.mem, s1a_st]; rfl, fun l hl i hi => ?_,
    fun r hr h1 h2 l hl => h.keep hr hl (s1a_keep r hr h1 h2)⟩
  obtain ⟨o, b⟩ := s1a_ok i hi l hl
  obtain ⟨e, be⟩ := h.out hE (by omega_arith) hl o
  simp only [lanes, Nat.zero_add] at e ⊢
  refine ⟨?_, by omega_arith⟩
  rw [e, s1a_nat _ i hi l hl]
  have kbe : (envOf s).m (kb i) = fun l => (mq s.mem base (kb i + 8 * l)).toNat := by
    funext l; rw [envOf_m hs]
  rcases VG.X86_64.cases4 hl with rfl | rfl | rfl | rfl <;>
    simp only [s1aNat, sumDiff, lanes, Nat.zero_add, envOf_v, kbe, kb_m hk (show 0 < 4 by decide),
      kb_m hk (show 2 < 4 by decide)]

/-! ### The mask and the swap -/

theorem mk_wp {s : State} (hc : Ctx s) :
    WP isa (.block vmask) s fun s' => vm s s' = s' ∧ s'.mem = s.mem ∧
      (∀ l < 4, qw s' (xr 15) l = s.gpr .rcx) ∧
      (∀ r < 15, ∀ l < 4, qw s' (xr r) l = qw s (xr r) l) := by
  have e : Sym.init.run vmask = some mkS := symOf_eq _ _
  refine WP.mono (run_ok hc e) fun s' h => ?_
  refine ⟨h.eq, by rw [h.mem, mkS_st]; rfl, fun l hl => ?_,
    fun r hr l hl => h.keep (by omega_arith) hl (mkS_keep r hr)⟩
  rw [h.reg _ l hl, xi_xr _ (by decide), mkS_reg]
  simp only [T.eval, ite_true]

theorem xor_mask (x y : BitVec 64) (b : Bool) :
    x ^^^ ((y ^^^ x) &&& VG.Proof.X25519.X86_64.mask b) = if b then y else x := by
  cases b
  · simp [VG.Proof.X25519.X86_64.mask]
  · simp only [VG.Proof.X25519.X86_64.mask, ite_true, BitVec.and_allOnes]
    rw [BitVec.xor_comm y x, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem cat_halves (x : BitVec 64) : x.extractLsb' 32 32 ++ x.extractLsb' 0 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : j < 32
  · simp [h]
  · simp only [h, decide_false, ite_false, Bool.false_and, decide_eq_true (show j - 32 < 32 by omega_arith),
      Bool.true_and]
    exact congrArg _ (by omega_arith)

/-- `vpermd`'s quadword with the indices of the two doublewords of quadword `q`. -/
theorem pdq_pair (f : Nat → BitVec 64) (i : BitVec 64) (q : Nat) (h0 : (i.extractLsb' 0 3).toNat = 2 * q)
    (h1 : (i.extractLsb' 32 3).toNat = 2 * q + 1) : pdq i f = f q := by
  rw [pdq, h0, h1, dsel, dsel, show (2 * q + 1) / 2 = q by omega_arith, show 2 * q / 2 = q by omega_arith,
    show (2 * q + 1) % 2 = 1 by omega_arith, show 2 * q % 2 = 0 by omega_arith]
  exact cat_halves _

/-- The lane of `(B, A, D, C)` in lane `l` of stage 1's first operand,
`(B, A, C, D)`, or with the swap `(D, C, A, B)`; and of its second,
`(B, A, B, A)`, or with the swap `(D, C, D, C)`. -/
def pu (b : Bool) (l : Nat) : Nat := (if l < 2 then l else 5 - l) ^^^ (if b then 2 else 0)
def pv (b : Bool) (l : Nat) : Nat := l % 2 ^^^ (if b then 2 else 0)

theorem idx_lo (b : Bool) : ∀ l < 4,
    ((((VG.Proof.X25519.X86_64.mask b &&& 0x0000000400000004) ^^^ kiu l).extractLsb' 0 3).toNat = 2 * pu b l ∧
      (((VG.Proof.X25519.X86_64.mask b &&& 0x0000000400000004) ^^^ kiu l).extractLsb' 32 3).toNat =
        2 * pu b l + 1) ∧
    ((((VG.Proof.X25519.X86_64.mask b &&& 0x0000000400000004) ^^^ kiv l).extractLsb' 0 3).toNat = 2 * pv b l ∧
      (((VG.Proof.X25519.X86_64.mask b &&& 0x0000000400000004) ^^^ kiv l).extractLsb' 32 3).toNat =
        2 * pv b l + 1) := by
  cases b <;> decide

/-- What `stage1b` leaves, with the mask of the swap `b` in `ymm15`:
`(B, A, C, D)` in `ymm10–ymm14` and `(B, A, B, A)` in `ymm5–ymm9`, of the
pairs swapped if `b`. -/
theorem s1b_wp {s : State} {base : Addr} {x1 : Nat → Nat} (hs : s.gpr .rdi = base) (hc : Ctx s)
    (hk : Consts s.mem base x1) {b : Bool} (hm : ∀ l < 4, qw s (xr 15) l = VG.Proof.X25519.X86_64.mask b) :
    WP isa (.block stage1b) s fun s' => vm s s' = s' ∧ s'.mem = s.mem ∧
      (∀ l < 4, ∀ i < 5, lanes s' 10 l i = lanes s 0 (pu b l) i ∧
        lanes s' 5 l i = lanes s 0 (pv b l) i) := by
  have e : Sym.init.run stage1b = some s1b := symOf_eq _ _
  refine WP.mono (run_ok hc e) fun s' h => ?_
  have ld : ∀ d l, (T.ld d).eval s l = mq s.mem base (d + 8 * l) := fun d l => by
    simp only [T.eval, mq, hs]
  refine ⟨h.eq, by rw [h.mem, s1b_st]; rfl, fun l hl i hi => ⟨?_, ?_⟩⟩
  · have := h.reg (xr (10 + i)) l hl
    rw [xi_xr _ (by omega_arith), s1b_regsU i hi] at this
    simp only [lanes, this]
    simp only [T.eval, idxU, mq, hs] at ld ⊢
    rw [hm l hl]
    have k4 := hk.k4d l hl; have ku := hk.kiu l hl
    simp only [mq] at k4 ku
    rw [k4, ku, pdq_pair _ _ _ (idx_lo b l hl).1.1 (idx_lo b l hl).1.2, Nat.zero_add]
  · have := h.reg (xr (5 + i)) l hl
    rw [xi_xr _ (by omega_arith), s1b_regsV i hi] at this
    simp only [lanes, this]
    simp only [T.eval, idxV, mq, hs] at ld ⊢
    rw [hm l hl]
    have k4 := hk.k4d l hl; have kv := hk.kiv l hl
    simp only [mq] at k4 kv
    rw [k4, kv, pdq_pair _ _ _ (idx_lo b l hl).2.1 (idx_lo b l hl).2.2, Nat.zero_add]

/-! ### Stage 2 -/

/-- Stage 2's first operand from `(BB, AA, CB, DA)` (`x l i`):
`(AA, AA + bias - BB, DA + CB, DA + bias - CB)`. -/
def opU (x : Nat → Nat → Nat) (l i : Nat) : Nat :=
  match l with
  | 0 => x 1 i
  | 1 => x 1 i + (kbv i - x 0 i)
  | 2 => x 3 i + x 2 i
  | _ => x 3 i + (kbv i - x 2 i)

theorem s2a_wp {s : State} {base : Addr} (hs : s.gpr .rdi = base) (hc : Ctx s)
    (hk : CConsts s.mem base) (hx : ∀ l < 4, ∀ i < 5, lanes s 0 l i < 2 ^ 61) :
    WP isa (.block stage2a) s fun s' => vm s s' = s' ∧ s'.mem = s.mem ∧
      (∀ l < 4, ∀ i < 5, lanes s' 10 l i = opU (lanes s 0) l i ∧ lanes s' 10 l i < 2 ^ 63) ∧
      (∀ r < 5, ∀ l < 4, qw s' (xr r) l = qw s (xr r) l) := by
  have hE := s1aB_env hs hk hx
  have e : Sym.init.run stage2a = some s2a := symOf_eq _ _
  refine WP.mono (run_ok hc e) fun s' h => ?_
  refine ⟨h.eq, by rw [h.mem, s2a_st]; rfl, fun l hl i hi => ?_,
    fun r hr l hl => h.keep (by omega_arith) hl (s2a_keep r hr)⟩
  obtain ⟨o, b⟩ := s2a_ok i hi l hl
  obtain ⟨e, be⟩ := h.out hE (by omega_arith) hl o
  simp only [lanes] at e ⊢
  refine ⟨?_, by omega_arith⟩
  rw [e, s2a_nat _ i hi l hl]
  have kbe : (envOf s).m (kb i) = fun l => (mq s.mem base (kb i + 8 * l)).toNat := by
    funext l; rw [envOf_m hs]
  rcases VG.X86_64.cases4 hl with rfl | rfl | rfl | rfl <;>
    simp only [s2aU, opU, lanes, Nat.zero_add, envOf_v, kbe, kb_m hk (show 1 < 4 by decide),
      kb_m hk (show 3 < 4 by decide)]

theorem topB_env (s : State) : EnvOK s topB :=
  ⟨fun _ _ _ => lt64 _, fun _ => lt64 _, fun _ _ _ => lt64 _, fun _ _ _ => Nat.zero_le _, fun _ _ _ => lt64 _⟩

/-- What `stage2b` leaves: `(0, a24, …)` and lanes 2 and 3 of the first operand in `ymm5–ymm9`. -/
theorem s2b_wp {s : State} {base : Addr} {x1 : Nat → Nat} (hs : s.gpr .rdi = base) (hc : Ctx s)
    (hk : Consts s.mem base x1) :
    WP isa (.block stage2b) s fun s' => vm s s' = s' ∧ s'.mem = s.mem ∧
      (∀ l < 4, ∀ i < 5, lanes s' 5 l i =
        if l < 2 then (if i = 0 ∧ l = 1 then 121665 else 0) else lanes s 10 l i) ∧
      (∀ r < 16, (r < 5 ∨ 10 ≤ r) → ∀ l < 4, qw s' (xr r) l = qw s (xr r) l) := by
  have e : Sym.init.run stage2b = some s2b := symOf_eq _ _
  refine WP.mono (run_ok hc e) fun s' h => ?_
  refine ⟨h.eq, by rw [h.mem, s2b_st]; rfl, fun l hl i hi => ?_,
    fun r hr h1 l hl => h.keep hr hl (s2b_keep r hr h1)⟩
  obtain ⟨e, _⟩ := h.out (topB_env s) (by omega_arith) hl (s2b_ok i hi l hl)
  have ka := hk.a24 i hi l hl
  simp only [slotv] at ka
  simp only [lanes] at e ⊢
  rw [e, s2b_nat _ i hi l hl, envOf_m hs, ka]
  rfl

/-- What `stage3b` leaves: lanes 0 and 1 of `ymm10–ymm14` with lanes 2 and 3 of
`ymm0–ymm4` in `ymm10–ymm14`, and lanes 0 and 1 of `ymm0–ymm4` with `(1, x₁)`
in `ymm5–ymm9`. -/
theorem s3b_wp {s : State} {base : Addr} {x1 : Nat → Nat} (hs : s.gpr .rdi = base) (hc : Ctx s)
    (hk : Consts s.mem base x1) :
    WP isa (.block stage3b) s fun s' => vm s s' = s' ∧ s'.mem = s.mem ∧
      (∀ l < 4, ∀ i < 5,
        lanes s' 10 l i = (if l < 2 then lanes s 10 l i else lanes s 0 l i) ∧
        lanes s' 5 l i = (if l < 2 then lanes s 0 l i else if l = 3 then x1 i else if i = 0 then 1 else 0)) := by
  have e : Sym.init.run stage3b = some s3b := symOf_eq _ _
  refine WP.mono (run_ok hc e) fun s' h => ?_
  refine ⟨h.eq, by rw [h.mem, s3b_st]; rfl, fun l hl i hi => ?_⟩
  obtain ⟨o1, o2⟩ := s3b_ok i hi l hl
  obtain ⟨e1, _⟩ := h.out (topB_env s) (by omega_arith) hl o1
  obtain ⟨e2, _⟩ := h.out (topB_env s) (by omega_arith) hl o2
  obtain ⟨n1, n2⟩ := s3b_nat (envOf s) i hi l hl
  have kx := hk.kx1 i hi l hl
  simp only [slotv] at kx
  simp only [lanes, Nat.zero_add] at e1 e2 ⊢
  rw [e1, n1, e2, n2, envOf_m hs, kx]
  refine ⟨rfl, ?_⟩
  rcases VG.X86_64.cases4 hl with rfl | rfl | rfl | rfl <;> simp [envOf_v]

end VG.Proof.X25519.X86_64.Ifma

end

end

/-!
# X25519 on x86-64 with AVX512_IFMA: limbs as field elements

Five limbs stand for an element of `GF(p)` (`fe5`); the sums, differences
(with the bias `2¹¹ p`), carries and products of the stages are the field's
operations on them.
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG.Proof.X25519 VG.Spec.X25519

/-- The element of `GF(p)` five limbs stand for. -/
def fe5 (x : Nat → Nat) : Fe := toFe (lv x)

theorem lv_congr {x y : Nat → Nat} (h : ∀ i < 5, x i = y i) : lv x = lv y := by
  simp only [lv, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]

theorem fe5_congr {x y : Nat → Nat} (h : ∀ i < 5, x i = y i) : fe5 x = fe5 y := by
  rw [fe5, fe5, lv_congr h]

theorem fe5_add {x y z : Nat → Nat} (h : ∀ i < 5, z i = x i + y i) : fe5 z = fe5 x + fe5 y := by
  refine toFe_add (congrArg (· % P) ?_)
  simp only [lv, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  omega_using []

theorem lv_kbv : lv kbv = 2 ^ 11 * P := by decide

theorem fe5_sub {x y z : Nat → Nat} (h : ∀ i < 5, z i = x i + (kbv i - y i)) (hy : ∀ i < 5, y i ≤ kbv i) :
    fe5 z = fe5 x - fe5 y := by
  refine toFe_sub ?_
  have e : lv z + lv y = lv x + P * 2 ^ 11 := by
    rw [Nat.mul_comm, ← lv_kbv]
    have h0 := hy 0 (by decide); have h1 := hy 1 (by decide); have h2 := hy 2 (by decide)
    have h3 := hy 3 (by decide); have h4 := hy 4 (by decide)
    simp only [lv, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
    simp only [kbv] at h0 h1 h2 h3 h4 ⊢
    omega_using [h1, h2, h3, h4, h0]
  rw [e, Nat.add_mul_mod_self_left]

theorem fe5_carry (x : Nat → Nat) (h4 : x 4 < 2 ^ 63) : fe5 (carryNat (2 ^ 51 - 1) 19 x) = fe5 x :=
  toFe_congr (carryNat_mod x h4)

theorem fe5_mul {a b : Nat → Nat} (ha : ∀ i < 5, a i < 2 ^ 52) (hb : ∀ i < 5, b i < 2 ^ 52) :
    fe5 (fun k => mulNat a b k) = fe5 a * fe5 b := by
  refine toFe_mul ?_
  rw [show (fun k => mulNat a b k) = mulNat a b from rfl, mulNat_mod,
    lv_congr (x := fun i => a i % 2 ^ 52) (y := a) (fun i hi => Nat.mod_eq_of_lt (ha i hi)),
    lv_congr (x := fun i => b i % 2 ^ 52) (y := b) (fun i hi => Nat.mod_eq_of_lt (hb i hi))]

theorem fe5_one : fe5 (fun i => if i = 0 then 1 else 0) = 1 := rfl

theorem fe5_a24 : fe5 (fun i => if i = 0 then 121665 else 0) = a24 := rfl

end VG.Proof.X25519.X86_64.Ifma

end

end

/-!
# X25519 on x86-64 with AVX512_IFMA: stage 1 of an iteration

From `(x₂, z₂, x₃, z₃)` in the lanes of `ymm0–ymm4` and the mask of the swap
in `ymm15`, stage 1 and its product leave `(BB, AA, CB, DA)` there, of the
swapped pairs.
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Ifma

open VG VG.X86_64 VG.Impl.X25519.X86_64 VG.Impl.X25519.X86_64.Ifma VG.Proof.X25519 VG.Spec.X25519
open VG.Proof.X25519.X86_64 (Scr Outside Outside.mono contains_sc)
open VG.Proof.Poly1305.X86_64.Avx2 (xr qw sel4)

theorem scr_ctx {s : State} {base : Addr} (hs : Scr s base) : Ctx s := fun d hd => by
  rw [hs.rdi]; exact ⟨_, hs.wr, contains_sc hd⟩

theorem vm_gpr {s s' : State} (h : vm s s' = s') : s'.gpr = s.gpr := by rw [← h]; rfl
theorem vm_rd {s s' : State} (h : vm s s' = s') : s'.rd = s.rd := by rw [← h]; rfl
theorem vm_wr {s s' : State} (h : vm s s' = s') : s'.wr = s.wr := by rw [← h]; rfl

theorem scr_of {s s' : State} {base : Addr} (hs : Scr s base) (hg : s'.gpr = s.gpr)
    (hw : s'.wr = s.wr) : Scr s' base := ⟨by rw [hg]; exact hs.rdi, by rw [hw]; exact hs.wr, hs.nowrap⟩

/-- What a part of an iteration keeps. -/
structure Kept (base : Addr) (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  mem : Outside base 1024 480 s.mem s'.mem

theorem Kept.trans {base : Addr} {s₁ s₂ s₃ : State} (h₁ : Kept base s₁ s₂) (h₂ : Kept base s₂ s₃) :
    Kept base s₁ s₃ :=
  ⟨h₂.gpr.trans h₁.gpr, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₁.mem.trans h₂.mem⟩

theorem Kept.vm {base : Addr} {s s' : State} (h : vm s s' = s') (hm : s'.mem = s.mem) : Kept base s s' :=
  ⟨vm_gpr h, vm_rd h, vm_wr h, by rw [hm]; exact Outside.refl _ _ _ _⟩

theorem lanes_keep {s s' : State} {r0 : Nat} (h : ∀ r < 16, r0 ≤ r → r < r0 + 5 → ∀ l < 4, qw s' (xr r) l = qw s (xr r) l)
    (hr : r0 + 5 ≤ 16) : ∀ l < 4, ∀ i < 5, lanes s' r0 l i = lanes s r0 l i := fun l hl i hi => by
  simp only [lanes]; rw [h (r0 + i) (by omega_using [hr, hi]) (by omega_using []) (by omega_using [hi]) l hl]

theorem le_kbv {x : Nat} (i : Nat) (h : x < 2 ^ 61) : x ≤ kbv i := by simp only [kbv]; split <;> omega_using [h]

theorem pu_lt (b : Bool) {l : Nat} (hl : l < 4) : pu b l < 4 := by
  cases b <;> rcases (by omega_using [hl] : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide

theorem pv_lt (b : Bool) {l : Nat} (hl : l < 4) : pv b l < 4 := by
  cases b <;> rcases (by omega_using [hl] : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide

/-- The lane of the ladder's state that the swap `b` puts in lane `l`. -/
def swl (b : Bool) (l : Nat) : Nat := if b then l ^^^ 2 else l

/-- Stage 1 and its product, with the mask of the swap `b` in `ymm15`: from
`(x₂, z₂, x₃, z₃)`, swapped if `b`, `(BB, AA, CB, DA)`. -/
theorem part1_ok {s : State} {base : Addr} {x1 : Nat → Nat} (hs : Scr s base) (hk : Consts s.mem base x1)
    (hy : ∀ l < 4, ∀ i < 5, lanes s 0 l i < 2 ^ 61) {b : Bool}
    (hm : ∀ l < 4, qw s (xr 15) l = VG.Proof.X25519.X86_64.mask b) :
    WP isa (.block (stage1 ++ mulG false)) s fun s' => Kept base s s' ∧
      (∀ l < 4, ∀ i < 5, lanes s' 0 l i < 2 ^ 61) ∧
      fe5 (lanes s' 0 0) = (fe5 (lanes s 0 (swl b 0)) - fe5 (lanes s 0 (swl b 1))) *
        (fe5 (lanes s 0 (swl b 0)) - fe5 (lanes s 0 (swl b 1))) ∧
      fe5 (lanes s' 0 1) = (fe5 (lanes s 0 (swl b 0)) + fe5 (lanes s 0 (swl b 1))) *
        (fe5 (lanes s 0 (swl b 0)) + fe5 (lanes s 0 (swl b 1))) ∧
      fe5 (lanes s' 0 2) = (fe5 (lanes s 0 (swl b 2)) + fe5 (lanes s 0 (swl b 3))) *
        (fe5 (lanes s 0 (swl b 0)) - fe5 (lanes s 0 (swl b 1))) ∧
      fe5 (lanes s' 0 3) = (fe5 (lanes s 0 (swl b 2)) - fe5 (lanes s 0 (swl b 3))) *
        (fe5 (lanes s 0 (swl b 0)) + fe5 (lanes s 0 (swl b 1))) := by
  have hr := hs.rdi
  simp only [stage1, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (s1a_wp hr (scr_ctx hs) hk.c hy) fun s₁ ⟨v₁, m₁, u₁, k₁⟩ => ?_
  have hs₁ := scr_of hs (vm_gpr v₁) (vm_wr v₁)
  have hk₁ : Consts s₁.mem base x1 := by rw [m₁]; exact hk
  have hm₁ : ∀ l < 4, qw s₁ (xr 15) l = VG.Proof.X25519.X86_64.mask b := fun l hl => by
    rw [k₁ 15 (by decide) (by decide) (by decide) l hl]; exact hm l hl
  rw [WP.block_append_iff]
  refine WP.mono (carryI_wp hs₁.rdi (scr_ctx hs₁) hk₁.c fun l hl i hi => (u₁ l hl i hi).2) fun s₂ ⟨v₂, m₂, u₂, k₂⟩ => ?_
  have hs₂ := scr_of hs₁ (vm_gpr v₂) (vm_wr v₂)
  have hk₂ : Consts s₂.mem base x1 := by rw [m₂]; exact hk₁
  have hm₂ : ∀ l < 4, qw s₂ (xr 15) l = VG.Proof.X25519.X86_64.mask b := fun l hl => by
    rw [k₂ 15 (by decide) (by decide) (by decide) l hl]; exact hm₁ l hl
  rw [WP.block_append_iff]
  refine WP.mono (s1b_wp hs₂.rdi (scr_ctx hs₂) hk₂ hm₂) fun s₃ ⟨v₃, m₃, u₃⟩ => ?_
  have hs₃ := scr_of hs₂ (vm_gpr v₃) (vm_wr v₃)
  have bU : ∀ l < 4, ∀ i < 5, lanes s₃ 10 l i < 2 ^ 52 := fun l hl i hi => by
    rw [(u₃ l hl i hi).1]; exact (u₂ _ (pu_lt b hl) i hi).2
  have bV : ∀ l < 4, ∀ i < 5, lanes s₃ 5 l i < 2 ^ 52 := fun l hl i hi => by
    rw [(u₃ l hl i hi).2]; exact (u₂ _ (pv_lt b hl) i hi).2
  refine WP.mono (mulG0_wp hs₃.rdi (scr_ctx hs₃) bU bV) fun s₄ ⟨⟨v₄, m₄, u₄, _⟩, _⟩ => ?_
  have K : Kept base s s₄ :=
    (((Kept.vm v₁ m₁).trans (Kept.vm v₂ m₂)).trans (Kept.vm v₃ m₃)).trans (Kept.vm v₄ m₄)
  -- the values of the lanes
  have fU : ∀ l < 4, fe5 (lanes s₂ 0 l) = fe5 (fun i => sumDiff (lanes s 0) l i) := fun l hl => by
    rw [fe5_congr (fun i hi => (u₂ l hl i hi).1), fe5_carry _ (by have := (u₁ l hl 4 (by decide)).2; omega_using [this])]
    exact fe5_congr fun i hi => (u₁ l hl i hi).1
  have hle : ∀ l < 4, ∀ i < 5, lanes s 0 l i ≤ kbv i := fun l hl i hi => le_kbv i (hy l hl i hi)
  have f0 : fe5 (fun i => sumDiff (lanes s 0) 0 i) = fe5 (lanes s 0 0) - fe5 (lanes s 0 1) :=
    fe5_sub (fun i _ => rfl) (hle 1 (by decide))
  have f1 : fe5 (fun i => sumDiff (lanes s 0) 1 i) = fe5 (lanes s 0 0) + fe5 (lanes s 0 1) :=
    fe5_add fun i _ => rfl
  have f2 : fe5 (fun i => sumDiff (lanes s 0) 2 i) = fe5 (lanes s 0 2) - fe5 (lanes s 0 3) :=
    fe5_sub (fun i _ => rfl) (hle 3 (by decide))
  have f3 : fe5 (fun i => sumDiff (lanes s 0) 3 i) = fe5 (lanes s 0 2) + fe5 (lanes s 0 3) :=
    fe5_add fun i _ => rfl
  have fM : ∀ l < 4, fe5 (lanes s₄ 0 l) = fe5 (lanes s₂ 0 (pu b l)) * fe5 (lanes s₂ 0 (pv b l)) :=
    fun l hl => by
      have e4 : ∀ i < 5, lanes s₄ 0 l i = mulNat (lanes s₃ 10 l) (lanes s₃ 5 l) i := fun i hi => by
        rw [(u₄ l hl i hi).1]; simp
      rw [fe5_congr e4, fe5_mul (bU l hl) (bV l hl), fe5_congr (fun i hi => (u₃ l hl i hi).1),
        fe5_congr (fun i hi => (u₃ l hl i hi).2)]
  refine ⟨K, fun l hl i hi => (u₄ l hl i hi).2.2 rfl, ?_, ?_, ?_, ?_⟩
  · rw [fM 0 (by decide)]; cases b <;> simp only [pu, pv, swl, Nat.reduceLT, ↓reduceIte, Nat.reduceMod, Nat.reduceXor, Bool.false_eq_true, Nat.xor_zero] <;>
      first | rw [fU 0 (by decide), f0] | rw [fU 2 (by decide), f2]
  · rw [fM 1 (by decide)]; cases b <;> simp only [pu, pv, swl, Nat.reduceLT, ↓reduceIte, Nat.reduceMod, Nat.reduceXor, Bool.false_eq_true, Nat.xor_zero] <;>
      first | rw [fU 1 (by decide), f1] | rw [fU 3 (by decide), f3]
  · rw [fM 2 (by decide)]; cases b <;> simp only [pu, pv, swl, Nat.reduceLT, ↓reduceIte, Nat.reduceSub, Nat.reduceMod, Nat.reduceXor, Bool.false_eq_true, Nat.xor_zero] <;>
      first | rw [fU 3 (by decide), fU 0 (by decide), f3, f0] | rw [fU 1 (by decide), fU 2 (by decide), f1, f2]
  · rw [fM 3 (by decide)]; cases b <;> simp only [pu, pv, swl, Nat.reduceLT, ↓reduceIte, Nat.reduceSub, Nat.reduceMod, Nat.reduceXor, Bool.false_eq_true, Nat.xor_zero] <;>
      first | rw [fU 2 (by decide), fU 1 (by decide), f2, f1] | rw [fU 0 (by decide), fU 3 (by decide), f0, f3]

end VG.Proof.X25519.X86_64.Ifma
