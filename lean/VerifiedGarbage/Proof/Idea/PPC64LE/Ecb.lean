module

public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Spec.Idea.Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Idea.Memory
import VerifiedGarbage.Proof.Idea.Memory32
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Idea.PPC64LE.Lit
public import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
public import VerifiedGarbage.Proof.Framework.PPC64LE.CallAny
public import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
public import VerifiedGarbage.Proof.Framework.PPC64LE.Step
meta import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
meta import VerifiedGarbage.Proof.Framework.PPC64LE.CallAny
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Spec.Idea.Contract
meta import VerifiedGarbage.TCB.PPC64LE.Target
meta import VerifiedGarbage.Proof.Idea.Memory
meta import VerifiedGarbage.Proof.Idea.Memory32
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Idea.PPC64LE.Lit
public import VerifiedGarbage.Proof.Idea.Arith
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Impl.Idea.PPC64LE
public import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
public import VerifiedGarbage.Proof.Framework.PPC64LE.Run
public import VerifiedGarbage.Spec.Idea
public import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.TCB.PPC64LE.Isa
import VerifiedGarbage.Proof.Framework.PPC64LE.RunR
meta import VerifiedGarbage.Proof.Framework.PPC64LE.RunR
meta import VerifiedGarbage.Proof.Idea.Arith
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Impl.Idea.PPC64LE
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Run
meta import VerifiedGarbage.Spec.Idea
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
meta import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.TCB.PPC64LE.Isa

/-! ### `Idea.PPC64LE.Block`, which this module and modules that import it used -/

section

/-! ### `Idea.PPC64LE.Mul`, which only this module used -/

section

/-!
# IDEA on PPC64LE: ⊙ without branches

`mul_ok`: `mulCode` leaves `r11 ⊙ r12` (of their low 16 bits) in `r12`,
with the mask `0xffff` in `r0`, and changes nothing but `r11` and `r12`.
The arithmetic is the shared `prep_toNat` (the operands' residues) and
`reduce` (the product modulo 2¹⁶ + 1 from its halves, corrected by the sign
of their difference).
-/

@[expose] public section

namespace VG.Proof.Idea.PPC64LE

open VG VG.PPC64LE VG.Impl.Idea.PPC64LE

/-- A product of 64-bit values that does not wrap around. -/
theorem mul_ofNat (a b : BitVec 64) (_h : a.toNat * b.toNat < 2 ^ 64) :
    a * b = BitVec.ofNat 64 (a.toNat * b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]

theorem mul_ok (s : State) (h0 : s.gpr .r0 = 65535) :
    WP isa (.block mulCode) s fun t =>
      t.gpr .r12 = (Spec.Idea.mul ((s.gpr .r11).setWidth 16) ((s.gpr .r12).setWidth 16)).setWidth 64 ∧
      t.mem = s.mem := by
  unfold mulCode
  crunr [h0]
  have hA : ((s.gpr .r11 - 1#64 &&& 65535#64) + 1#64).toNat =
      Spec.Idea.residue ((s.gpr .r11).setWidth 16) := prep_toNat _ 65535#64 rfl
  have hB : ((s.gpr .r12 - 1#64 &&& 65535#64) + 1#64).toNat =
      Spec.Idea.residue ((s.gpr .r12).setWidth 16) := prep_toNat _ 65535#64 rfl
  have hp := Nat.mul_le_mul (residue_le ((s.gpr .r11).setWidth 16)) (residue_le ((s.gpr .r12).setWidth 16))
  rw [mul_ofNat _ _ (by rw [hA, hB]; exact Nat.lt_of_le_of_lt hp (by decide)), hA, hB, mul_toNat]
  exact reduce _ (Nat.le_trans hp (by decide)) 65535#64 rfl

end VG.Proof.Idea.PPC64LE

end

end

/-! ### `Idea.PPC64LE.Round`, which this module and modules that import it used -/

section

/-!
# IDEA on PPC64LE: a round

`round_ok`: the code of a round (`Impl.Idea.PPC64LE.round`) maps the state
words in `r6`–`r9` (`Holds`) to `Spec.Idea.round` of them under subkeys
`6j … 6j + 5` where `r3` points to subkey `6j` of the schedule (`KeyAt`). It is
composed of its pieces: ⊙ and ⊞ with a subkey (`mulKey_ok`, `addKey_ok`),
and the multiplication–addition structure.
-/

@[expose] public section

namespace VG.Proof.Idea.PPC64LE

open VG VG.PPC64LE VG.Impl.Idea.PPC64LE

theorem read_one (m : Mem) (a : Addr) : (m.read a 1 : BitVec 8) = m a := by
  simp only [Mem.read]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append]
  simp

theorem read_four (m : Mem) (a : Addr) : m.read a 4 = m.readW a 32 := by
  simp only [Mem.readW, BitVec.setWidth_eq]

theorem write_eight (m : Mem) (a : Addr) (v : BitVec 64) : m.write a 8 v = m.writeW a v := by
  simp only [Mem.writeW, BitVec.setWidth_eq]

/-- Steps a block of the IDEA code, keeping 32-bit loads and 64-bit stores as
`Mem.readW` and `Mem.writeW`, and byte loads as the byte. -/
syntax "irun" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| irun) => `(tactic| irun [])
  | `(tactic| irun [$ls,*]) => `(tactic|
      crun [List.cons_append, List.nil_append, ↓read_one, ↓read_four, write_eight, false_implies,
        $ls,*])

/-- The state words are in `r6`–`r9`, zero-extended. -/
structure Holds (x : Spec.Idea.State) (s : State) : Prop where
  r6 : s.gpr .r6 = (x.getD 0 0).setWidth 64
  r7 : s.gpr .r7 = (x.getD 1 0).setWidth 64
  r8 : s.gpr .r8 = (x.getD 2 0).setWidth 64
  r9 : s.gpr .r9 = (x.getD 3 0).setWidth 64

/-- Subkey `k` of `z` (`k ≤ 50`) is the low 16 bits of the word at
`r3 + 2k`, which can be loaded, and subkey 51 the high 16 bits of the word
at `r3 + 100`; and `r0` holds the mask. -/
structure KeyOk (z : Spec.Idea.Schedule) (s : State) : Prop where
  low : ∀ k ≤ 50, InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 (2 * k)) 4 ∧
    (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 (2 * k)) 32).setWidth 16 = z.getD k 0
  last : ((s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 100) 32) >>> 16).setWidth 16 = z.getD 51 0
  mask : s.gpr .r0 = 65535

theorem KeyOk.keep {z : Spec.Idea.Schedule} {rs : List Reg} {s s' : State} (h : KeyOk z s)
    (hk : Keep rs s s') (hm : s'.mem = s.mem) (h3 : .r3 ∉ rs) (h0 : .r0 ∉ rs) : KeyOk z s' := by
  refine ⟨fun k hk' => ?_, ?_, ?_⟩
  · rw [hk.gpr h3, hk.2.1, hk.2.2, hm]
    exact h.low k hk'
  · rw [hk.gpr h3, hm]
    exact h.last
  · rw [hk.gpr h0]
    exact h.mask

theorem KeyOk.congr {z : Spec.Idea.Schedule} {s s' : State} (h : KeyOk z s) (h3 : s'.gpr .r3 = s.gpr .r3)
    (h0 : s'.gpr .r0 = 65535) (hm : s'.mem = s.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : KeyOk z s' := by
  refine ⟨fun k hk => ?_, ?_, h0⟩
  · rw [h3, hrd, hwr, hm]; exact h.low k hk
  · rw [h3, hm]; exact h.last

/-- `KeyOk` for a round: with `r3` at subkey `6 j` of `z`, subkey `6 j + i`
(up to 50) is the low 16 bits of the word at `r3 + 2 i`, and after the rounds
subkey 51 the high 16 bits of the word at `r3 + 4`. -/
structure KeyAt (z : Spec.Idea.Schedule) (j : Nat) (s : State) : Prop where
  low : ∀ i, 6 * j + i ≤ 50 → InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 (2 * i)) 4 ∧
    (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 (2 * i)) 32).setWidth 16 = z.getD (6 * j + i) 0
  last : j = 8 → ((s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 4) 32) >>> 16).setWidth 16 = z.getD 51 0
  mask : s.gpr .r0 = 65535

theorem KeyAt.keep {z : Spec.Idea.Schedule} {j : Nat} {rs : List Reg} {s s' : State} (h : KeyAt z j s)
    (hk : Keep rs s s') (hm : s'.mem = s.mem) (h3 : .r3 ∉ rs) (h0 : .r0 ∉ rs) : KeyAt z j s' := by
  refine ⟨fun k hk' => ?_, fun hj => ?_, ?_⟩
  · rw [hk.gpr h3, hk.2.1, hk.2.2, hm]
    exact h.low k hk'
  · rw [hk.gpr h3, hm]
    exact h.last hj
  · rw [hk.gpr h0]
    exact h.mask

/-- `r3` moved on by `j` rounds. -/
theorem KeyOk.at {z : Spec.Idea.Schedule} {s s' : State} (h : KeyOk z s) {j : Nat}
    (h3 : s'.gpr .r3 = s.gpr .r3 + BitVec.ofNat 64 (12 * j)) (h0 : s'.gpr .r0 = s.gpr .r0) (hm : s'.mem = s.mem)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : KeyAt z j s' := by
  refine ⟨fun i hi => ?_, fun hj => ?_, h0.trans h.mask⟩
  · rw [h3, hrd, hwr, hm, Offset.add_ofNat_add_ofNat, show 12 * j + 2 * i = 2 * (6 * j + i) by omega_using []]
    exact h.low _ hi
  · subst hj
    rw [h3, hm, Offset.add_ofNat_add_ofNat]
    exact h.last

theorem lo16 (x : BitVec 32) : (x.setWidth 64).setWidth 16 = x.setWidth 16 :=
  BitVec.setWidth_setWidth_of_le _ (by decide)

/-- `writesOnly` of a block, by evaluation with the destination registers
of its instructions as variables. -/
macro "writes_only" : term => `(by simp [writesOnly, Code.allInstrs_eq, instrs, mulKey, addKey,
  mulCode, mov, dstOf])

/-- `r := r ⊙ [r3 + d]`. -/
theorem mulKey_ok (r : Reg) (d : Nat) (hd : d < 2 ^ 15) (s : State)
    (h0 : s.gpr .r0 = 65535) (hk : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 d) 4) :
    WP isa (.block (mulKey r d)) s fun t =>
      t.gpr r = (Spec.Idea.mul ((s.gpr r).setWidth 16)
        ((s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 d) 32).setWidth 16)).setWidth 64 ∧
      t.mem = s.mem ∧ Keep [.r11, .r12, r] s t := by
  refine WP.mono (WP.keep (c := .block (mulKey r d)) [.r11, .r12, r] (Q := fun t =>
      t.gpr r = (Spec.Idea.mul ((s.gpr r).setWidth 16)
        ((s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 d) 32).setWidth 16)).setWidth 64 ∧
      t.mem = s.mem) ?_ writes_only rfl) fun t ⟨⟨h1, h2⟩, hk⟩ => ⟨h1, h2, hk⟩
  simp only [mulKey, List.append_assoc]
  rw [WP.block_append_iff]
  obtain h1 : WP isa (.block [mov .r11 r, .load .w .r12 .r3 d]) s fun u =>
      u.gpr .r11 = s.gpr r ∧
      u.gpr .r12 = (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 d) 32).setWidth 64 ∧
      u.gpr .r0 = 65535 ∧ u.mem = s.mem := by
    unfold mov
    irun [hk, hd, h0, BitVec.or_self]
  refine WP.mono h1 fun u ⟨u11, u12, u0, um⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mul_ok u u0) fun v ⟨v12, vm⟩ => ?_
  unfold mov
  irun [v12, vm, um, u11, u12, BitVec.or_self, lo16]

/-- `r := r ⊞ [r3 + d]`, zero-extended. -/
theorem addKey_ok {r : Reg} (hr : r ≠ .r12 ∧ r ≠ .r0) (d : Nat) (hd : d < 2 ^ 15) (s : State)
    (x : BitVec 16) (hx : s.gpr r = x.setWidth 64) (h0 : s.gpr .r0 = 65535)
    (hk : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 d) 4) :
    WP isa (.block (addKey r d)) s fun t =>
      t.gpr r = (x + (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 d) 32).setWidth 16).setWidth 64 ∧
      t.mem = s.mem ∧ Keep [.r12, r] s t := by
  refine WP.mono (WP.keep (c := .block (addKey r d)) [.r12, r] (Q := fun t =>
      t.gpr r = (x + (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 d) 32).setWidth 16).setWidth 64 ∧
      t.mem = s.mem) ?_ writes_only rfl) fun t ⟨⟨h1, h2⟩, hk⟩ => ⟨h1, h2, hk⟩
  unfold addKey
  irun [hk, hd, h0, hx, hr.1, hr.2, Ne.symm hr.2]
  exact (add_mask x _).trans (by rw [lo16])

/-- The registers a round writes. -/
abbrev roundWrites : List Reg := [.r6, .r7, .r8, .r9, .r10, .r11, .r12]

theorem mul_keep (s : State) (h0 : s.gpr .r0 = 65535) :
    WP isa (.block mulCode) s fun t =>
      t.gpr .r12 = (Spec.Idea.mul ((s.gpr .r11).setWidth 16) ((s.gpr .r12).setWidth 16)).setWidth 64 ∧
      t.mem = s.mem ∧ Keep [.r11, .r12] s t :=
  WP.mono (WP.keep [.r11, .r12] (mul_ok s h0) (by decide)) fun _ ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩

theorem p6_ok (s : State) (d : Nat) (hd : d < 2 ^ 15)
    (hk : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 d) 4) :
    WP isa (.block [mov .r10 .r12, .logic .xor .r11 .r7 .r9, .add .r11 .r11 .r10,
        .load .w .r12 .r3 d]) s fun t =>
      t.gpr .r10 = s.gpr .r12 ∧ t.gpr .r11 = (s.gpr .r7 ^^^ s.gpr .r9) + s.gpr .r12 ∧
      t.gpr .r12 = (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 d) 32).setWidth 64 ∧
      t.mem = s.mem ∧ Keep [.r10, .r11, .r12] s t := by
  refine WP.mono (WP.keep (c := .block [mov .r10 .r12, .logic .xor .r11 .r7 .r9,
      .add .r11 .r11 .r10, .load .w .r12 .r3 d]) [.r10, .r11, .r12] (Q := fun t =>
      t.gpr .r10 = s.gpr .r12 ∧ t.gpr .r11 = (s.gpr .r7 ^^^ s.gpr .r9) + s.gpr .r12 ∧
      t.gpr .r12 = (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 d) 32).setWidth 64 ∧
      t.mem = s.mem) ?_ writes_only rfl) fun t ⟨⟨a, b, c, d⟩, e⟩ => ⟨a, b, c, d, e⟩
  unfold mov
  irun [hk, hd, BitVec.or_self]

theorem p7_ok (s : State) (h0 : s.gpr .r0 = 65535) :
    WP isa (.block [.add .r10 .r10 .r12, .logic .and .r10 .r10 .r0,
        .logic .xor .r6 .r6 .r12, .logic .xor .r8 .r8 .r12,
        .logic .xor .r7 .r7 .r10, .logic .xor .r9 .r9 .r10,
        mov .r11 .r7, mov .r7 .r8, mov .r8 .r11]) s fun t =>
      t.gpr .r6 = s.gpr .r6 ^^^ s.gpr .r12 ∧
      t.gpr .r7 = s.gpr .r8 ^^^ s.gpr .r12 ∧
      t.gpr .r8 = s.gpr .r7 ^^^ ((s.gpr .r10 + s.gpr .r12) &&& 65535) ∧
      t.gpr .r9 = s.gpr .r9 ^^^ ((s.gpr .r10 + s.gpr .r12) &&& 65535) ∧
      t.mem = s.mem ∧ Keep roundWrites s t := by
  refine WP.mono (WP.keep [.r6, .r7, .r8, .r9, .r10, .r11, .r12] (Q := fun t =>
      t.gpr .r6 = s.gpr .r6 ^^^ s.gpr .r12 ∧
      t.gpr .r7 = s.gpr .r8 ^^^ s.gpr .r12 ∧
      t.gpr .r8 = s.gpr .r7 ^^^ ((s.gpr .r10 + s.gpr .r12) &&& 65535) ∧
      t.gpr .r9 = s.gpr .r9 ^^^ ((s.gpr .r10 + s.gpr .r12) &&& 65535) ∧
      t.mem = s.mem) ?_ (by decide) rfl) fun t ⟨⟨a, b, c, d, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩
  unfold mov
  irun [h0, BitVec.or_self]

theorem round_ok (j : Nat) (hj : j < 8) (z : Spec.Idea.Schedule) (x : Spec.Idea.State)
    (s : State) (hx : Holds x s) (hk : KeyAt z j s) :
    WP isa (.block round) s fun t =>
      Holds (Spec.Idea.round (z.getD (6 * j) 0) (z.getD (6 * j + 1) 0) (z.getD (6 * j + 2) 0)
        (z.getD (6 * j + 3) 0) (z.getD (6 * j + 4) 0) (z.getD (6 * j + 5) 0) x) t ∧
      t.mem = s.mem ∧ Keep roundWrites s t := by
  simp only [round, List.append_assoc]
  obtain k0 := hk.low 0 (by omega_using [hj])
  simp only [Nat.mul_zero, Nat.add_zero] at k0
  rw [WP.block_append_iff]
  refine WP.mono (mulKey_ok .r6 0 (by decide) s hk.mask k0.1) fun s₁ ⟨v₁, m₁, e₁⟩ => ?_
  rw [hx.r6, setWidth_setWidth16, k0.2] at v₁
  obtain hk₁ := hk.keep e₁ m₁ (by decide) (by decide)
  obtain k3 := hk₁.low 3 (by omega_using [hj])
  simp only [Nat.reduceMul] at k3
  rw [WP.block_append_iff]
  refine WP.mono (mulKey_ok .r9 6 (by decide) s₁ hk₁.mask k3.1) fun s₂ ⟨v₂, m₂, e₂⟩ => ?_
  rw [e₁.gpr (by decide), hx.r9, setWidth_setWidth16, k3.2] at v₂
  obtain hk₂ := hk₁.keep e₂ m₂ (by decide) (by decide)
  obtain k1 := hk₂.low 1 (by omega_using [hj])
  simp only [Nat.mul_one] at k1
  rw [WP.block_append_iff]
  refine WP.mono (addKey_ok (r := .r7) (by decide) 2 (by decide) s₂ (x.getD 1 0)
    ((e₂.gpr (by decide)).trans ((e₁.gpr (by decide)).trans hx.r7)) hk₂.mask k1.1)
    fun s₃ ⟨v₃, m₃, e₃⟩ => ?_
  rw [k1.2] at v₃
  obtain hk₃ := hk₂.keep e₃ m₃ (by decide) (by decide)
  obtain k2 := hk₃.low 2 (by omega_using [hj])
  simp only [Nat.reduceMul] at k2
  rw [WP.block_append_iff]
  refine WP.mono (addKey_ok (r := .r8) (by decide) 4 (by decide) s₃ (x.getD 2 0)
    ((e₃.gpr (by decide)).trans ((e₂.gpr (by decide)).trans ((e₁.gpr (by decide)).trans hx.r8)))
    hk₃.mask k2.1) fun s₄ ⟨v₄, m₄, e₄⟩ => ?_
  rw [k2.2] at v₄
  obtain hk₄ := hk₃.keep e₄ m₄ (by decide) (by decide)
  obtain k4 := hk₄.low 4 (by omega_using [hj])
  obtain k5 := hk₄.low 5 (by omega_using [hj])
  simp only [Nat.reduceMul] at k4 k5
  -- The words through the pieces.
  obtain r6₄ : s₄.gpr .r6 = (Spec.Idea.mul (x.getD 0 0) (z.getD (6 * j) 0)).setWidth 64 :=
    (e₄.gpr (by decide)).trans ((e₃.gpr (by decide)).trans ((e₂.gpr (by decide)).trans v₁))
  obtain r9₄ : s₄.gpr .r9 = (Spec.Idea.mul (x.getD 3 0) (z.getD (6 * j + 3) 0)).setWidth 64 :=
    (e₄.gpr (by decide)).trans ((e₃.gpr (by decide)).trans v₂)
  obtain r7₄ : s₄.gpr .r7 = (x.getD 1 0 + z.getD (6 * j + 1) 0).setWidth 64 :=
    (e₄.gpr (by decide)).trans v₃
  have r8₄ : s₄.gpr .r8 = (x.getD 2 0 + z.getD (6 * j + 2) 0).setWidth 64 := v₄
  rw [WP.block_append_iff]
  obtain h5 : WP isa (.block [.logic .xor .r11 .r6 .r8, .load .w .r12 .r3 8]) s₄ fun u =>
      u.gpr .r11 = s₄.gpr .r6 ^^^ s₄.gpr .r8 ∧
      u.gpr .r12 = (s₄.mem.readW (s₄.gpr .r3 + BitVec.ofNat 64 8) 32).setWidth 64 ∧
      u.mem = s₄.mem ∧ Keep [.r11, .r12] s₄ u := by
    refine WP.mono (WP.keep (c := .block [.logic .xor .r11 .r6 .r8, .load .w .r12 .r3 8])
      [.r11, .r12] (Q := fun u => u.gpr .r11 = s₄.gpr .r6 ^^^ s₄.gpr .r8 ∧
      u.gpr .r12 = (s₄.mem.readW (s₄.gpr .r3 + BitVec.ofNat 64 8) 32).setWidth 64 ∧
      u.mem = s₄.mem) ?_ writes_only rfl) fun u ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩
    irun [k4.1]
  refine WP.mono h5 fun s₅ ⟨a₅, d₅, m₅, e₅⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mul_keep s₅ ((e₅.gpr (by decide)).trans hk₄.mask)) fun s₆ ⟨v₆, m₆, e₆⟩ => ?_
  obtain hm₆ : s₆.mem = s₄.mem := m₆.trans m₅
  obtain t₀ : s₆.gpr .r12 = (Spec.Idea.mul (Spec.Idea.mul (x.getD 0 0) (z.getD (6 * j) 0) ^^^
      (x.getD 2 0 + z.getD (6 * j + 2) 0)) (z.getD (6 * j + 4) 0)).setWidth 64 := by
    rw [v₆, a₅, d₅, r6₄, r8₄, xor_setWidth, setWidth_setWidth16, lo16, k4.2]
  obtain e₄₆ : Keep [.r11, .r12] s₄ s₆ := (e₅.trans e₆).mono (by decide)
  obtain hk₆ : KeyAt z j s₆ := hk₄.keep e₄₆ hm₆ (by decide) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (p6_ok s₆ 10 (by decide) (by
    rw [e₄₆.2.1, e₄₆.2.2, e₄₆.gpr (by decide)]; exact k5.1)) fun s₇ ⟨b₇, a₇, d₇, m₇, e₇⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mul_keep s₇ ((e₇.gpr (by decide)).trans hk₆.mask)) fun s₈ ⟨v₈, m₈, e₈⟩ => ?_
  obtain t₁ : s₈.gpr .r12 = (Spec.Idea.mul (((x.getD 1 0 + z.getD (6 * j + 1) 0) ^^^
      Spec.Idea.mul (x.getD 3 0) (z.getD (6 * j + 3) 0)) +
      Spec.Idea.mul (Spec.Idea.mul (x.getD 0 0) (z.getD (6 * j) 0) ^^^
        (x.getD 2 0 + z.getD (6 * j + 2) 0)) (z.getD (6 * j + 4) 0))
      (z.getD (6 * j + 5) 0)).setWidth 64 := by
    rw [v₈, a₇, d₇, e₄₆.gpr (by decide), e₄₆.gpr (by decide), r7₄, r9₄, t₀, xor_setWidth,
      add_setWidth, lo16, e₄₆.gpr (by decide), hm₆, k5.2]
  obtain e₆₈ : Keep [.r10, .r11, .r12] s₆ s₈ := (e₇.trans e₈).mono (by decide)
  obtain r10₈ : s₈.gpr .r10 = (Spec.Idea.mul (Spec.Idea.mul (x.getD 0 0) (z.getD (6 * j) 0) ^^^
      (x.getD 2 0 + z.getD (6 * j + 2) 0)) (z.getD (6 * j + 4) 0)).setWidth 64 := by
    rw [e₈.gpr (by decide), b₇, t₀]
  obtain g₈ : ∀ r ∈ [Reg.r6, .r7, .r8, .r9], s₈.gpr r = s₄.gpr r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (e₆₈.gpr (by decide)).trans (e₄₆.gpr (by decide))
  refine WP.mono (p7_ok s₈ ((e₆₈.gpr (by decide)).trans hk₆.mask)) fun s₉ ⟨r6₉, r7₉, r8₉, r9₉, m₉, e₉⟩ => ?_
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [r6₉, g₈ .r6 (by simp), r6₄, t₁, xor_setWidth]; rfl
  · rw [r7₉, g₈ .r8 (by simp), r8₄, t₁, xor_setWidth]; rfl
  · rw [r8₉, g₈ .r7 (by simp), r7₄, r10₈, t₁, add_mask, setWidth_setWidth16, xor_setWidth]; rfl
  · rw [r9₉, g₈ .r9 (by simp), r9₄, r10₈, t₁, add_mask, setWidth_setWidth16, xor_setWidth]; rfl
  · rw [m₉, m₈, m₇, hm₆, m₄, m₃, m₂, m₁]
  · exact (((((e₁.trans e₂).trans e₃).trans e₄).trans e₄₆).trans e₆₈ |>.trans e₉).mono (by decide)

end VG.Proof.Idea.PPC64LE

end

end

/-!
# IDEA on PPC64LE: a block

`cryptBlock_ok`: `Impl.Idea.PPC64LE.cryptBlock` replaces the block at `r4`
with `Spec.Idea.cryptBlock` of it under the subkeys at `r3`: the block's
words are loaded a byte at a time (`load_ok`), run through the rounds, a loop
that moves `r3` on (`rounds_ok`), and the output transformation (`output_ok`), and stored a
byte at a time (`store_ok`).
-/

@[expose] public section

namespace VG.Proof.Idea.PPC64LE

open VG VG.PPC64LE VG.Impl.Idea.PPC64LE

/-! ## Loading -/

theorem loadWord_ok {r : Reg} (hr : r ≠ .r11 ∧ r ≠ .r4) (k : Nat) (hk : k < 4) (s : State) {a : Addr}
    (ha : s.gpr .r4 = a)
    (h0 : InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 (2 * k)) 1)
    (h1 : InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 (2 * k + 1)) 1) :
    WP isa (.block (loadWord r k)) s fun t =>
      t.gpr r = (s.mem (a + BitVec.ofNat 64 (2 * k)) ++ s.mem (a + BitVec.ofNat 64 (2 * k + 1))).setWidth 64 ∧
      t.mem = s.mem ∧ Keep [.r11, r] s t := by
  refine WP.mono (WP.keep (c := .block (loadWord r k)) [.r11, r] (Q := fun t =>
      t.gpr r = (s.mem (a + BitVec.ofNat 64 (2 * k)) ++
        s.mem (a + BitVec.ofNat 64 (2 * k + 1))).setWidth 64 ∧
      t.mem = s.mem) ?_ (by simp [writesOnly, Code.allInstrs_eq, instrs, loadWord, dstOf]) rfl)
    fun t ⟨⟨h₁, h₂⟩, hk⟩ => ⟨h₁, h₂, hk⟩
  unfold loadWord
  irun [ha, h0, h1, hr.1, Ne.symm hr.1, hr.2, Ne.symm hr.2, show 2 * k < 2 ^ 15 by omega_using [hk], show 2 * k + 1 < 2 ^ 15 by omega_using [hk]]
  exact bytes16 _ _

/-- The bytes of the block at `a` can be read. -/
def BlockRead (s : State) (a : Addr) : Prop :=
  ∀ i < 8, InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 i) 1

theorem BlockRead.keep {rs : List Reg} {s s' : State} {a : Addr} (h : BlockRead s a)
    (hk : Keep rs s s') : BlockRead s' a := by
  intro i hi; rw [hk.2.1, hk.2.2]; exact h i hi

theorem load_ok (s : State) {a : Addr} (ha : s.gpr .r4 = a) (hb : BlockRead s a) :
    WP isa (.block load) s fun t =>
      Holds (Spec.Idea.decodeBlock (Spec.Idea.blockAt s.mem a)) t ∧ t.mem = s.mem ∧
      Keep [.r11, .r6, .r7, .r8, .r9] s t := by
  have w (k : Nat) (hk : k < 4) := decodeBlock_blockAt s.mem a hk
  simp only [load, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (loadWord_ok (r := .r6) (by decide) 0 (by decide) s ha (hb _ (by decide))
    (hb _ (by decide))) fun s₁ ⟨v₁, m₁, e₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadWord_ok (r := .r7) (by decide) 1 (by decide) s₁ ((e₁.gpr (by decide)).trans ha)
    ((hb.keep e₁) _ (by decide)) ((hb.keep e₁) _ (by decide))) fun s₂ ⟨v₂, m₂, e₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadWord_ok (r := .r8) (by decide) 2 (by decide) s₂
    ((e₂.gpr (by decide)).trans ((e₁.gpr (by decide)).trans ha))
    ((hb.keep e₁ |>.keep e₂) _ (by decide)) ((hb.keep e₁ |>.keep e₂) _ (by decide)))
    fun s₃ ⟨v₃, m₃, e₃⟩ => ?_
  refine WP.mono (loadWord_ok (r := .r9) (by decide) 3 (by decide) s₃
    ((e₃.gpr (by decide)).trans ((e₂.gpr (by decide)).trans ((e₁.gpr (by decide)).trans ha)))
    ((hb.keep e₁ |>.keep e₂ |>.keep e₃) _ (by decide)) ((hb.keep e₁ |>.keep e₂ |>.keep e₃) _ (by decide)))
    fun s₄ ⟨v₄, m₄, e₄⟩ => ?_
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by rw [m₄, m₃, m₂, m₁], (((e₁.trans e₂).trans e₃).trans e₄).mono (by decide)⟩
  · rw [e₄.gpr (by decide), e₃.gpr (by decide), e₂.gpr (by decide), v₁, w 0 (by decide)]
  · rw [e₄.gpr (by decide), e₃.gpr (by decide), v₂, m₁, w 1 (by decide)]
  · rw [e₄.gpr (by decide), v₃, m₂, m₁, w 2 (by decide)]
  · rw [v₄, m₃, m₂, m₁, w 3 (by decide)]

/-! ## The rounds -/

/-- The last value of a loop's count: one less, and whether the loop goes on. -/
theorem count_next {r : Reg} {c : Nat} (h1 : 1 ≤ c) (h2 : c < 2 ^ 64) {t : State}
    (h : t.gpr r = BitVec.ofNat 64 c - 1#64) :
    t.gpr r = BitVec.ofNat 64 (c - 1) ∧ isa.eval (.nonzero .d r) t = some (decide (c ≠ 1)) := by
  have e : BitVec.ofNat 64 c - 1#64 = BitVec.ofNat 64 (c - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega_using [h1, h2]
  refine ⟨h.trans e, ?_⟩
  simp only [eval, State.read, BitVec.setWidth_eq, h, e, Option.some.injEq]
  by_cases hc : c = 1
  · subst hc; rfl
  · have h : (BitVec.ofNat 64 (c - 1) == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, toNat_zero] at this
      omega_using [this, h1, h2, hc]
    rw [bne, h]; simp [hc]

/-- `c` rounds are left, from the state `s₀` before the first. -/
structure RoundInv (z : Spec.Idea.Schedule) (x : Spec.Idea.State) (s₀ : State) (c : Nat) (t : State) : Prop where
  pos : 1 ≤ c
  le : c ≤ 8
  r5 : t.gpr .r5 = BitVec.ofNat 64 c
  r3 : t.gpr .r3 = s₀.gpr .r3 + BitVec.ofNat 64 (12 * (8 - c))
  holds : Holds (roundsSpec z (8 - c) x) t
  mem : t.mem = s₀.mem
  keep : Keep (.r3 :: .r5 :: roundWrites) s₀ t

theorem next_ok (s : State) :
    WP isa (.block [.addi .r3 .r3 12, .subi .r5 .r5 1]) s fun t =>
      t.gpr .r3 = s.gpr .r3 + 12#64 ∧ t.gpr .r5 = s.gpr .r5 - 1#64 ∧ t.mem = s.mem ∧ Keep [.r3, .r5] s t := by
  refine WP.mono (WP.keep [.r3, .r5] (Q := fun t =>
      t.gpr .r3 = s.gpr .r3 + 12#64 ∧ t.gpr .r5 = s.gpr .r5 - 1#64 ∧ t.mem = s.mem) ?_ (by decide) rfl)
    fun t ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩
  irun

theorem rounds_ok (z : Spec.Idea.Schedule) (x : Spec.Idea.State) (s : State) (hx : Holds x s) (hk : KeyOk z s)
    (h5 : s.gpr .r5 = BitVec.ofNat 64 8) :
    WP isa rounds s fun t => Holds (roundsSpec z 8 x) t ∧ KeyAt z 8 t ∧
      t.gpr .r3 = s.gpr .r3 + BitVec.ofNat 64 96 ∧ t.mem = s.mem ∧ Keep (.r3 :: .r5 :: roundWrites) s t := by
  refine WP.loop (M := isa) (RoundInv z x s) (fun c t hi => ?_) 8 s ⟨by decide, by decide, h5, by simp, hx, rfl,
    Keep.refl _ _⟩
  have hpos := hi.pos
  have hle := hi.le
  have key : ∀ {u : State} {j : Nat}, Keep (.r3 :: .r5 :: roundWrites) s u → u.mem = s.mem →
      u.gpr .r3 = s.gpr .r3 + BitVec.ofNat 64 (12 * j) → KeyAt z j u := fun e m h3 =>
    hk.at h3 (e.gpr (by decide)) m e.2.1 e.2.2
  rw [WP.block_append_iff]
  refine WP.mono (round_ok (8 - c) (by omega_using [hpos]) z _ t hi.holds (key hi.keep hi.mem hi.r3))
    fun t₁ ⟨x₁, m₁, e₁⟩ => ?_
  refine WP.mono (next_ok t₁) fun t₂ ⟨r3₂, r5₂, m₂, e₂⟩ => ?_
  have x₂ : Holds (roundsSpec z (8 - c + 1) x) t₂ := by
    simp only [roundsSpec, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨(e₂.gpr (by decide)).trans x₁.r6, (e₂.gpr (by decide)).trans x₁.r7, (e₂.gpr (by decide)).trans x₁.r8,
      (e₂.gpr (by decide)).trans x₁.r9⟩
  have k₂ : Keep (.r3 :: .r5 :: roundWrites) s t₂ := ((hi.keep.trans e₁).trans e₂).mono (by decide)
  have hm : t₂.mem = s.mem := m₂.trans (m₁.trans hi.mem)
  have h3 : t₂.gpr .r3 = s.gpr .r3 + BitVec.ofNat 64 (12 * (8 - c + 1)) := by
    rw [r3₂, e₁.gpr (by decide), hi.r3, show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
      Offset.add_ofNat_add_ofNat]
    rfl
  obtain ⟨r5', ev⟩ := count_next hpos (by omega_using [hle]) (r5₂.trans (by rw [e₁.gpr (by decide), hi.r5]))
  by_cases hc : c = 1
  · subst hc
    exact Or.inl ⟨ev, x₂, key k₂ hm h3, h3, hm, k₂⟩
  · have e : 8 - c + 1 = 8 - (c - 1) := by omega_using [hpos, hle, hc]
    rw [e] at x₂ h3
    exact Or.inr ⟨by rw [ev]; simp [hc], c - 1, by omega_using [hpos], by omega_using [hpos, hc], by omega_using [hle],
      r5', h3, x₂, hm, k₂⟩

/-! ## The output transformation -/

/-- The output words: `Y₁` in `r6`, `Y₂` in `r8`, `Y₃` in `r7`, `Y₄` in `r9`. -/
structure OutHolds (y : Spec.Idea.State) (s : State) : Prop where
  r6 : s.gpr .r6 = (y.getD 0 0).setWidth 64
  r8 : s.gpr .r8 = (y.getD 1 0).setWidth 64
  r7 : s.gpr .r7 = (y.getD 2 0).setWidth 64
  r9 : s.gpr .r9 = (y.getD 3 0).setWidth 64

theorem hi16 (x : BitVec 32) : ((x.setWidth 64 >>> 16).setWidth 16) = (x >>> 16).setWidth 16 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega_using [] : x.toNat < 2 ^ 64)]

theorem out1_ok (s : State) (hk : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 4) 4) :
    WP isa (.block [mov .r11 .r9, .load .w .r12 .r3 4, .lsr .d .r12 .r12 16]) s fun t =>
      t.gpr .r11 = s.gpr .r9 ∧
      t.gpr .r12 = (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 4) 32).setWidth 64 >>> 16 ∧
      t.mem = s.mem ∧ Keep [.r11, .r12] s t := by
  refine WP.mono (WP.keep [.r11, .r12] (Q := fun t =>
      t.gpr .r11 = s.gpr .r9 ∧
      t.gpr .r12 = (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 4) 32).setWidth 64 >>> 16 ∧
      t.mem = s.mem) ?_ (by decide) rfl) fun t ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩
  unfold mov
  irun [hk, BitVec.or_self]

theorem output_ok (z : Spec.Idea.Schedule) (x : Spec.Idea.State) (s : State) (hx : Holds x s)
    (hk : KeyAt z 8 s) :
    WP isa (.block output) s fun t =>
      OutHolds (Spec.Idea.output (z.getD 48 0) (z.getD 49 0) (z.getD 50 0) (z.getD 51 0) x) t ∧
      t.mem = s.mem ∧ Keep roundWrites s t := by
  simp only [output, List.append_assoc]
  have k48 := hk.low 0 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd] at k48
  rw [WP.block_append_iff]
  refine WP.mono (mulKey_ok .r6 0 (by decide) s hk.mask k48.1) fun s₁ ⟨v₁, m₁, e₁⟩ => ?_
  rw [hx.r6, setWidth_setWidth16, k48.2] at v₁
  have hk₁ := hk.keep e₁ m₁ (by decide) (by decide)
  have k₁ := hk₁.low 2 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd] at k₁
  rw [WP.block_append_iff]
  refine WP.mono (out1_ok s₁ k₁.1) fun s₂ ⟨a₂, d₂, m₂, e₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mul_keep s₂ ((e₂.gpr (by decide)).trans hk₁.mask)) fun s₃ ⟨v₃, m₃, e₃⟩ => ?_
  have e₁₃ : Keep [.r11, .r12] s₁ s₃ := (e₂.trans e₃).mono (by decide)
  have hm₃ : s₃.mem = s₁.mem := m₃.trans m₂
  have hk₃ := hk₁.keep e₁₃ hm₃ (by decide) (by decide)
  rw [WP.block_append_iff]
  have h4 : WP isa (.block [mov .r9 .r12]) s₃ fun t => t.gpr .r9 = s₃.gpr .r12 ∧ t.mem = s₃.mem ∧
      Keep [.r9] s₃ t := by
    refine WP.mono (WP.keep [.r9] (Q := fun t => t.gpr .r9 = s₃.gpr .r12 ∧ t.mem = s₃.mem) ?_
      (by decide) rfl) fun t ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩
    unfold mov
    irun [BitVec.or_self]
  refine WP.mono h4 fun s₄ ⟨v₄, m₄, e₄⟩ => ?_
  have hk₄ := hk₃.keep e₄ m₄ (by decide) (by decide)
  have k49 := hk₄.low 1 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd] at k49
  rw [WP.block_append_iff]
  refine WP.mono (addKey_ok (r := .r8) (by decide) 2 (by decide) s₄ (x.getD 2 0)
    ((e₄.gpr (by decide)).trans ((e₁₃.gpr (by decide)).trans ((e₁.gpr (by decide)).trans hx.r8)))
    hk₄.mask k49.1) fun s₅ ⟨v₅, m₅, e₅⟩ => ?_
  have hk₅ := hk₄.keep e₅ m₅ (by decide) (by decide)
  have k50 := hk₅.low 2 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd] at k50
  refine WP.mono (addKey_ok (r := .r7) (by decide) 4 (by decide) s₅ (x.getD 1 0)
    ((e₅.gpr (by decide)).trans ((e₄.gpr (by decide)).trans ((e₁₃.gpr (by decide)).trans
      ((e₁.gpr (by decide)).trans hx.r7)))) hk₅.mask k50.1) fun s₆ ⟨v₆, m₆, e₆⟩ => ?_
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by rw [m₆, m₅, m₄, hm₃, m₁], ((((e₁.trans e₁₃).trans e₄).trans e₅).trans e₆).mono (by decide)⟩
  · rw [e₆.gpr (by decide), e₅.gpr (by decide), e₄.gpr (by decide), e₁₃.gpr (by decide), v₁,
      output_getD0]
  · rw [e₆.gpr (by decide), v₅, k49.2, output_getD1]
  · rw [v₆, k50.2, output_getD2]
  · rw [e₆.gpr (by decide), e₅.gpr (by decide), v₄, v₃, a₂, d₂, e₁.gpr (by decide), hx.r9,
      setWidth_setWidth16, hi16, hk₁.last rfl, output_getD3]

/-! ## Storing -/

theorem storeWord_ok (r : Reg) (k : Nat) (hk : k < 4) (s : State) {a : Addr}
    (ha : s.gpr .r4 = a)
    (h1 : InRegions s.wr (a + BitVec.ofNat 64 (2 * k + 1)) 1)
    (h0 : InRegions s.wr (a + BitVec.ofNat 64 (2 * k)) 1) :
    WP isa (.block (storeWord r k)) s fun t =>
      t.mem = (s.mem.write (a + BitVec.ofNat 64 (2 * k + 1)) 1 ((s.gpr r).setWidth 8)).write
        (a + BitVec.ofNat 64 (2 * k)) 1 ((s.gpr r >>> 8).setWidth 8) ∧
      Keep [.r11] s t := by
  refine WP.mono (WP.keep (c := .block (storeWord r k)) [.r11] (Q := fun t =>
      t.mem = (s.mem.write (a + BitVec.ofNat 64 (2 * k + 1)) 1 ((s.gpr r).setWidth 8)).write
        (a + BitVec.ofNat 64 (2 * k)) 1 ((s.gpr r >>> 8).setWidth 8)) ?_
      (by rfl) rfl)
    fun t ⟨h, hk⟩ => ⟨h, hk⟩
  unfold storeWord
  irun [ha, h0, h1, show 2 * k < 2 ^ 15 by omega_using [hk],
    show 2 * k + 1 < 2 ^ 15 by omega_using [hk]]

/-- The bytes of the block at `a` can be written. -/
def BlockWrite (s : State) (a : Addr) : Prop :=
  ∀ i < 8, InRegions s.wr (a + BitVec.ofNat 64 i) 1

theorem frame_write1 {a : Addr} {m m' : Mem} {j : Nat} (v : BitVec 8) (hj : j < 8)
    (h : Frame [⟨a, 8⟩] m m') : Frame [⟨a, 8⟩] m (m'.write (a + BitVec.ofNat 64 j) 1 v) :=
  h.write (List.mem_singleton_self _) (n := 1) v (Offset.contains_base a (by omega_using [hj]) (by omega_using [hj]))

theorem store_ok (y : Spec.Idea.State) (s : State) {a : Addr} (ha : s.gpr .r4 = a)
    (hw : BlockWrite s a) (hy : OutHolds y s) :
    WP isa (.block store) s fun t =>
      Spec.Idea.blockAt t.mem a = Spec.Idea.encodeBlock y ∧
      Frame [⟨a, 8⟩] s.mem t.mem ∧ Keep [.r11] s t := by
  simp only [store, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (storeWord_ok .r6 0 (by decide) s ha (hw _ (by decide))
    (hw _ (by decide))) fun s₁ ⟨m₁, e₁⟩ => ?_
  have ha₁ : s₁.gpr .r4 = a := (e₁.gpr (by decide)).trans ha
  have hw₁ : BlockWrite s₁ a := fun i hi => e₁.2.2 ▸ hw i hi
  rw [WP.block_append_iff]
  refine WP.mono (storeWord_ok .r8 1 (by decide) s₁ ha₁ (hw₁ _ (by decide))
    (hw₁ _ (by decide))) fun s₂ ⟨m₂, e₂⟩ => ?_
  have ha₂ : s₂.gpr .r4 = a := (e₂.gpr (by decide)).trans ha₁
  have hw₂ : BlockWrite s₂ a := fun i hi => e₂.2.2 ▸ hw₁ i hi
  rw [WP.block_append_iff]
  refine WP.mono (storeWord_ok .r7 2 (by decide) s₂ ha₂ (hw₂ _ (by decide))
    (hw₂ _ (by decide))) fun s₃ ⟨m₃, e₃⟩ => ?_
  have ha₃ : s₃.gpr .r4 = a := (e₃.gpr (by decide)).trans ha₂
  have hw₃ : BlockWrite s₃ a := fun i hi => e₃.2.2 ▸ hw₂ i hi
  refine WP.mono (storeWord_ok .r9 3 (by decide) s₃ ha₃ (hw₃ _ (by decide))
    (hw₃ _ (by decide))) fun s₄ ⟨m₄, e₄⟩ => ?_
  have v8 : s₁.gpr .r8 = (y.getD 1 0).setWidth 64 := (e₁.gpr (by decide)).trans hy.r8
  have v7 : s₂.gpr .r7 = (y.getD 2 0).setWidth 64 :=
    (e₂.gpr (by decide)).trans ((e₁.gpr (by decide)).trans hy.r7)
  have v9 : s₃.gpr .r9 = (y.getD 3 0).setWidth 64 :=
    (e₃.gpr (by decide)).trans ((e₂.gpr (by decide)).trans ((e₁.gpr (by decide)).trans hy.r9))
  rw [v9] at m₄
  rw [v7] at m₃
  rw [v8] at m₂
  rw [hy.r6] at m₁
  rw [m₃, m₂, m₁] at m₄
  refine ⟨?_, ?_, (((e₁.trans e₂).trans e₃).trans e₄).mono (by decide)⟩
  · apply Vector.ext
    intro i hi
    simp only [Spec.Idea.blockAt, Vector.getElem_ofFn, m₄, encodeBlock_get _ hi]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ i = 6 ∨ i = 7 := by omega_using [hi]
    all_goals simp (disch := decide) only [write1_apply, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceMod, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte, lo8, hi8, BitVec.ushiftRight_zero]
  · rw [m₄]
    repeat' apply frame_write1 _ (by decide)
    exact Frame.refl _ _

/-! ## A block -/

/-- The registers the block's code writes, but for `r3`, which it restores. -/
abbrev cryptWrites : List Reg := [.r0, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12]

theorem cryptBlock_ok (z : Spec.Idea.Schedule) (s : State) {a : Addr} (ha : s.gpr .r4 = a)
    (hb : BlockRead s a) (hw : BlockWrite s a) (hk : KeyOk z s) :
    WP isa cryptBlock s fun t =>
      Spec.Idea.blockAt t.mem a = Spec.Idea.cryptBlock z (Spec.Idea.blockAt s.mem a) ∧
      Frame [⟨a, 8⟩] s.mem t.mem ∧ Keep (.r5 :: roundWrites) s t := by
  unfold cryptBlock
  apply WP.seq
  rw [WP.block_append_iff]
  refine WP.mono (load_ok s ha hb) fun s₀ ⟨x₀, m₀, e₀⟩ => ?_
  have h1 : WP isa (.block [.li .r5 8]) s₀ fun t => (t.gpr .r5 = BitVec.ofNat 64 8 ∧ t.mem = s₀.mem) ∧ Keep [.r5] s₀ t :=
    WP.keep [.r5] (by irun) (by decide) rfl
  refine WP.mono h1 fun s₁ ⟨⟨c₁, m₁'⟩, e₁'⟩ => ?_
  have e₁ : Keep (.r5 :: roundWrites) s s₁ := (e₀.trans e₁').mono (by decide)
  have m₁ : s₁.mem = s.mem := m₁'.trans m₀
  have k₁ := hk.keep e₁ m₁ (by decide) (by decide)
  apply WP.seq
  refine WP.mono (rounds_ok z _ s₁ ⟨(e₁'.gpr (by decide)).trans x₀.r6, (e₁'.gpr (by decide)).trans x₀.r7,
    (e₁'.gpr (by decide)).trans x₀.r8, (e₁'.gpr (by decide)).trans x₀.r9⟩ k₁ c₁) fun s₂ ⟨x₂, k₂, p₂, m₂, e₂⟩ => ?_
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (output_ok z _ s₂ x₂ k₂) fun s₃ ⟨x₃, m₃, e₃⟩ => ?_
  have e₁₃ : Keep (.r3 :: .r5 :: roundWrites) s s₃ := ((e₁.trans e₂).trans e₃).mono (by decide)
  have m₁₃ : s₃.mem = s.mem := m₃.trans (m₂.trans m₁)
  rw [WP.block_append_iff]
  refine WP.mono (store_ok _ s₃ ((e₁₃.gpr (by decide)).trans ha)
    (fun i hi => e₁₃.2.2 ▸ hw i hi) x₃) fun s₄ ⟨b₄, f₄, e₄⟩ => ?_
  have h5 : WP isa (.block [.subi .r3 .r3 96]) s₄ fun t =>
      (t.gpr .r3 = s₄.gpr .r3 - BitVec.ofNat 64 96 ∧ t.mem = s₄.mem) ∧ Keep [.r3] s₄ t :=
    WP.keep [.r3] (by irun) (by decide) rfl
  refine WP.mono h5 fun s₅ ⟨⟨p₅, m₅⟩, e₅⟩ => ?_
  have e₁₅ : Keep (.r3 :: .r5 :: roundWrites) s s₅ := ((e₁₃.trans e₄).trans e₅).mono (by decide)
  have p : s₅.gpr .r3 = s.gpr .r3 := by
    rw [p₅, e₄.gpr (by decide), e₃.gpr (by decide), p₂, e₁.gpr (by decide), BitVec.add_sub_cancel]
  refine ⟨?_, ?_, fun r hr => ?_, e₁₅.2⟩
  · rw [m₅, b₄, Spec.Idea.cryptBlock, crypt_eq]
  · rw [m₅, ← m₁₃]; exact f₄
  · by_cases h3 : r = .r3
    · rw [h3, p]
    · exact e₁₅.gpr fun h => (List.mem_cons.mp h).elim h3 hr

end VG.Proof.Idea.PPC64LE

end

end

/-!
# IDEA ECB on PPC64LE

`ecb_verified`: `Impl.Idea.PPC64LE.ecb` meets the shared ECB contract. The
blocks are transformed in a loop (`loop_ok`) whose invariant (`LoopInv`)
says how many remain, that the ones before are transformed and the ones
after not yet; each iteration is a call of the block's code (`cryptCall_ok`).
The loop runs in two frames, which save `r30` and `r31` (`ecb_wp`).
-/

@[expose] public section

namespace VG.Proof.Idea.PPC64LE

open VG VG.PPC64LE VG.Impl.Idea.PPC64LE

/-- `KeyOk` of the schedule in a readable region at `r3`, with the mask in `r0`. -/
theorem keyOk_of (s : State) (hr : ⟨s.gpr .r3, 104⟩ ∈ s.rd ++ s.wr) (h0 : s.gpr .r0 = 65535) :
    KeyOk (Spec.Idea.scheduleAt s.mem (s.gpr .r3)) s :=
  ⟨fun k hk => ⟨⟨_, hr, Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])⟩, subkey_lo32 _ _ (by omega_using [hk])⟩,
    subkey_hi32 _ _, h0⟩

/-! ## The block's code, called -/

theorem setMask_ok (s : State) :
    WP isa (.block setMask) s fun t => t.gpr .r0 = 65535 ∧ t.mem = s.mem ∧ Keep [.r0] s t := by
  refine WP.mono (WP.keep [.r0] (Q := fun t => t.gpr .r0 = 65535 ∧ t.mem = s.mem) ?_
    (by decide) rfl) fun t ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩
  unfold setMask
  irun
  rfl

/-- The block's code never writes the link register. -/
theorem cryptFn_lrSafe : lrSafe cryptFn = true := by lit_decide

/-- `vg_idea_crypt_block`, called: the block at `r4` encrypted in place under the
schedule at `r3`. -/
theorem cryptCall_ok (s : State) {a : Addr} (ha : s.gpr .r4 = a) (hb : BlockRead s a) (hw : BlockWrite s a)
    (hk : ⟨s.gpr .r3, 104⟩ ∈ s.rd ++ s.wr) :
    WP isa (.call cryptName cryptFn) s fun t =>
      Spec.Idea.blockAt t.mem a =
        Spec.Idea.cryptBlock (Spec.Idea.scheduleAt s.mem (s.gpr .r3)) (Spec.Idea.blockAt s.mem a) ∧
      Frame [⟨a, 8⟩] s.mem t.mem ∧ Keep cryptWrites s t := by
  have e₀ : Keep linkRegs s s.callEntry := ⟨fun r hr => State.callEntry_gpr s hr, rfl, rfl⟩
  refine WP.callSafe cryptFn_lrSafe (WP.seq (WP.mono (setMask_ok s.callEntry) fun s₁ ⟨h0₁, m₁, e₁⟩ => ?_))
  have k₁ : Keep linkRegs s s₁ := (e₀.trans e₁).mono (by decide)
  have m : s₁.mem = s.mem := m₁
  have h := keyOk_of s₁ (by rw [k₁.gpr (by decide), k₁.2.1, k₁.2.2]; exact hk) h0₁
  rw [m, k₁.gpr (by decide)] at h
  refine WP.mono (cryptBlock_ok _ s₁ ((k₁.gpr (by decide)).trans ha) (hb.keep k₁)
    (fun i hi => by rw [k₁.2.2]; exact hw i hi) h) fun t ⟨b, f, e⟩ => ?_
  rw [m] at b f
  exact ⟨b, f, (k₁.trans e).mono (by decide)⟩

/-! ## The loop -/

/-- The registers the loop writes. -/
abbrev loopWrites : List Reg := [.r0, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12, .r31]

/-- The facts about the state `o` before the loop that the loop relies on:
the schedule `z` at `r3`, readable, and `n` blocks at `a`,
writable, apart from it and not wrapping around. -/
structure LoopCtx (z : Spec.Idea.Schedule) (a : Addr) (n : Nat) (o : State) : Prop where
  sched : ⟨o.gpr .r3, 104⟩ ∈ o.rd ++ o.wr
  data : ⟨a, 8 * n⟩ ∈ o.wr
  z : Spec.Idea.scheduleAt o.mem (o.gpr .r3) = z
  sep : (⟨o.gpr .r3, 104⟩ : Region).Disjoint ⟨a, 8 * n⟩
  bound : 8 * n ≤ 2 ^ 64

/-- `r` blocks remain, at `a + 8 (n - r)` on: the ones before are transformed. -/
structure LoopInv (z : Spec.Idea.Schedule) (a : Addr) (n : Nat) (m₀ : Mem) (o : State) (r : Nat)
    (t : State) : Prop where
  pos : 1 ≤ r
  le : r ≤ n
  r4 : t.gpr .r4 = a + BitVec.ofNat 64 (8 * (n - r))
  r31 : t.gpr .r31 = BitVec.ofNat 64 r
  keep : Keep loopWrites o t
  frame : Frame [⟨a, 8 * n⟩] o.mem t.mem
  done : ∀ j < n - r, Spec.Idea.blockAt t.mem (a + BitVec.ofNat 64 (8 * j)) =
    Spec.Idea.cryptBlock z (Spec.Idea.blockAt m₀ (a + BitVec.ofNat 64 (8 * j)))
  todo : ∀ j, n - r ≤ j → j < n → Spec.Idea.blockAt t.mem (a + BitVec.ofNat 64 (8 * j)) =
    Spec.Idea.blockAt m₀ (a + BitVec.ofNat 64 (8 * j))

/-- After the loop: every block transformed. -/
structure LoopPost (z : Spec.Idea.Schedule) (a : Addr) (n : Nat) (m₀ : Mem) (o : State)
    (t : State) : Prop where
  keep : Keep loopWrites o t
  frame : Frame [⟨a, 8 * n⟩] o.mem t.mem
  done : ∀ j < n, Spec.Idea.blockAt t.mem (a + BitVec.ofNat 64 (8 * j)) =
    Spec.Idea.cryptBlock z (Spec.Idea.blockAt m₀ (a + BitVec.ofNat 64 (8 * j)))

theorem tail_ok (s : State) :
    WP isa (.block [.addi .r4 .r4 8, .subi .r31 .r31 1]) s fun t =>
      t.gpr .r4 = s.gpr .r4 + 8#64 ∧ t.gpr .r31 = s.gpr .r31 - 1#64 ∧ t.mem = s.mem ∧
      Keep [.r4, .r31] s t := by
  refine WP.mono (WP.keep [.r4, .r31] (Q := fun t =>
      t.gpr .r4 = s.gpr .r4 + 8#64 ∧ t.gpr .r31 = s.gpr .r31 - 1#64 ∧ t.mem = s.mem) ?_ (by decide) rfl)
    fun t ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩
  irun

theorem step_ok {z : Spec.Idea.Schedule} {a : Addr} {n : Nat} {m₀ : Mem} {o : State}
    (hc : LoopCtx z a n o) (r : Nat) (t : State) (hi : LoopInv z a n m₀ o r t) :
    WP isa (.seq (.call cryptName cryptFn) (.block [.addi .r4 .r4 8, .subi .r31 .r31 1])) t
      (fun t' => (isa.eval (.nonzero .d .r31) t' = some false ∧ LoopPost z a n m₀ o t') ∨
        (isa.eval (.nonzero .d .r31) t' = some true ∧ ∃ r' < r, LoopInv z a n m₀ o r' t')) := by
  have hrd : t.rd = o.rd := hi.keep.2.1
  have hwr : t.wr = o.wr := hi.keep.2.2
  have hr3 : t.gpr .r3 = o.gpr .r3 := hi.keep.gpr (by decide)
  have hj : n - r < n := by have := hi.pos; have := hi.le; omega_arith
  have hread : BlockRead t (a + BitVec.ofNat 64 (8 * (n - r))) := fun i hi' =>
    ⟨_, by rw [hrd, hwr]; exact List.mem_append_right _ hc.data, block_contains hj (by omega_using [hi']) (by decide) hc.bound⟩
  have hwrite : BlockWrite t (a + BitVec.ofNat 64 (8 * (n - r))) := fun i hi' =>
    ⟨_, by rw [hwr]; exact hc.data, block_contains hj (by omega_using [hi']) (by decide) hc.bound⟩
  have hz : Spec.Idea.scheduleAt t.mem (t.gpr .r3) = z := by
    rw [hr3, ← hc.z]
    exact scheduleAt_congr (frame_bytes hi.frame (by simpa using hc.sep) (by decide))
  refine WP.seq (WP.mono (cryptCall_ok t hi.r4 hread hwrite (by rw [hr3, hrd, hwr]; exact hc.sched))
    fun t₁ ⟨b₁, f₁, e₁⟩ => ?_)
  rw [hz] at b₁
  refine WP.mono (tail_ok t₁) fun t₂ ⟨r4₂, r31₂, m₂, e₂⟩ => ?_
  have keep₂ : Keep loopWrites o t₂ := ((hi.keep.trans e₁).trans e₂).mono (by decide)
  have frame₂ : Frame [⟨a, 8 * n⟩] o.mem t₂.mem := by
    rw [m₂]
    refine hi.frame.trans (f₁.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.sub_base a (by omega_using [hj])
  have other (j : Nat) (hjn : j < n) (hne : j ≠ n - r) :
      Spec.Idea.blockAt t₂.mem (a + BitVec.ofNat 64 (8 * j)) =
        Spec.Idea.blockAt t.mem (a + BitVec.ofNat 64 (8 * j)) := by
    rw [m₂]
    exact blockAt_congr (frame_bytes f₁ (by
      intro q hq; simp only [List.mem_singleton] at hq; subst hq
      exact blocks_disjoint hj hjn (Ne.symm hne) hc.bound) (by decide))
  have done₂ : ∀ j < n - (r - 1), Spec.Idea.blockAt t₂.mem (a + BitVec.ofNat 64 (8 * j)) =
      Spec.Idea.cryptBlock z (Spec.Idea.blockAt m₀ (a + BitVec.ofNat 64 (8 * j))) := by
    intro j hjr
    by_cases he : j = n - r
    · subst he
      rw [m₂, b₁, hi.todo _ (Nat.le_refl _) hj]
    · rw [other j (by omega_using [hjr]) he]
      exact hi.done j (by have := hi.pos; omega_using [hjr, he])
  obtain ⟨hr31, ev⟩ := count_next (r := .r31) (t := t₂) hi.pos (by have := hi.le; have := hc.bound; omega_arith)
    (by rw [r31₂, e₁.gpr (by decide), hi.r31])
  by_cases hlast : r = 1
  · subst hlast
    exact Or.inl ⟨ev, keep₂, frame₂, fun j hjn => done₂ j (by omega_using [hjn])⟩
  · right
    refine ⟨by rw [ev]; simp [hlast], r - 1, by have := hi.pos; omega_using [hj], ?_⟩
    refine ⟨by have := hi.pos; omega_using [hj, hlast], by have := hi.le; omega_using [this], ?_, hr31, keep₂, frame₂, done₂, ?_⟩
    · rw [r4₂, e₁.gpr (by decide), hi.r4, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        Offset.add_ofNat_add_ofNat]
      congr 2
      have := hi.pos; have := hi.le
      omega_using [hj, this]
    · intro j hj₁ hj₂
      have := hi.pos
      have := hi.le
      have hne : j ≠ n - r := by omega_using [hj, hj₁, this]
      rw [other j hj₂ hne]
      exact hi.todo j (by omega_using [hj₁]) hj₂

theorem loop_ok {z : Spec.Idea.Schedule} {a : Addr} {n : Nat} {m₀ : Mem} {o : State}
    (hc : LoopCtx z a n o) (hn : 1 ≤ n) (ho : o.gpr .r4 = a) (hr31 : o.gpr .r31 = BitVec.ofNat 64 n)
    (htodo : ∀ j < n, Spec.Idea.blockAt o.mem (a + BitVec.ofNat 64 (8 * j)) =
      Spec.Idea.blockAt m₀ (a + BitVec.ofNat 64 (8 * j))) :
    WP isa (.loop (.seq (.call cryptName cryptFn) (.block [.addi .r4 .r4 8, .subi .r31 .r31 1]))
      (.nonzero .d .r31)) o (LoopPost z a n m₀ o) := by
  refine WP.loop (M := isa) (LoopInv z a n m₀ o) (fun r t hi => step_ok hc r t hi) n o ⟨hn, Nat.le_refl _, ?_,
    hr31, Keep.refl _ _, Frame.refl _ _, fun j hj => by omega, fun j _ hj => htodo j hj⟩
  rw [Nat.sub_self, Nat.mul_zero, ho]; exact (BitVec.add_zero a).symm

/-! ## The function -/

/-- The ECB contract on PPC64LE. -/
def contract : Contract isa where
  pre s :=
    let sched : Region := ⟨s.gpr .r3, 104⟩
    let data : Region := ⟨s.gpr .r4, 8 * (s.gpr .r5).toNat⟩
    96 ≤ s.sp.toNat ∧ s.rd = [sched] ∧ s.wr = [data] ∧ sched.Disjoint data ∧
      (below s.sp 96).Disjoint sched ∧ (below s.sp 96).Disjoint data ∧
      (s.gpr .r4).toNat + 8 * (s.gpr .r5).toNat ≤ 2 ^ 64
  post s s' := Spec.Idea.blocksAt s'.mem (s.gpr .r4) (s.gpr .r5).toNat =
    Spec.Idea.ecb (Spec.Idea.scheduleAt s.mem (s.gpr .r3))
      (Spec.Idea.blocksAt s.mem (s.gpr .r4) (s.gpr .r5).toNat)
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
    s₁.sp = s₂.sp

/-- The two frames' slots, and the frames, lie in the 96 bytes below the stack pointer. -/
theorem slot_sub (sp : Addr) {a : Nat} (ha : a = 48 ∨ a = 96) :
    Region.Sub ⟨sp - BitVec.ofNat 64 a + 32, 16⟩ (below sp 96) := by
  rcases ha with rfl | rfl <;> exact fun x hx => by simp only [Region.Contains] at hx ⊢; bv_omega

theorem frame_sub (sp : Addr) {a : Nat} (ha : a = 48 ∨ a = 96) :
    Region.Sub ⟨sp - BitVec.ofNat 64 a, 48⟩ (below sp 96) := by
  rcases ha with rfl | rfl <;> exact fun x hx => by simp only [Region.Contains] at hx ⊢; bv_omega

/-- What the pushes write lies there too. -/
theorem pushes_frame (s : State) :
    Frame [below s.sp 96] s.mem (framed .r31 (framed .r30 s)).mem := by
  show Frame _ s.mem ((((s.mem.write (s.sp - 48) 8 s.sp).write (s.sp - 48 + 32) 8 (s.gpr .r30)).write
    (s.sp - 48 - 48) 8 (s.sp - 48)).write (s.sp - 48 - 48 + 32) 8 (s.gpr .r31))
  have c : ∀ d : Nat, d + 8 ≤ 96 → (below s.sp 96).Contains (s.sp - 96 + BitVec.ofNat 64 d) 8 := fun d hd =>
    Offset.contains_base _ hd (by omega_using [hd])
  rw [show s.sp - 48 - 48 + 32 = s.sp - 96 + BitVec.ofNat 64 32 by bv_omega,
    show s.sp - 48 - 48 = s.sp - 96 + BitVec.ofNat 64 0 by bv_omega,
    show s.sp - 48 + 32 = s.sp - 96 + BitVec.ofNat 64 80 by bv_omega,
    show s.sp - 48 = s.sp - 96 + BitVec.ofNat 64 48 by bv_omega]
  exact ((((Frame.refl _ _).write (List.mem_singleton_self _) _ (c 48 (by decide))).write
    (List.mem_singleton_self _) _ (c 80 (by decide))).write (List.mem_singleton_self _) _ (c 0 (by decide))).write
    (List.mem_singleton_self _) _ (c 32 (by decide))

/-- Every block of the data is transformed. -/
def Done (s : State) (m : Mem) : Prop :=
  ∀ j < (s.gpr .r5).toNat, Spec.Idea.blockAt m (s.gpr .r4 + BitVec.ofNat 64 (8 * j)) =
    Spec.Idea.cryptBlock (Spec.Idea.scheduleAt s.mem (s.gpr .r3))
      (Spec.Idea.blockAt s.mem (s.gpr .r4 + BitVec.ofNat 64 (8 * j)))

theorem block_apart {s : State} (hs : contract.pre s) {j : Nat} (hj : j < (s.gpr .r5).toNat) :
    ∀ r ∈ [below s.sp 96], (⟨s.gpr .r4 + BitVec.ofNat 64 (8 * j), 8⟩ : Region).Disjoint r := fun r hr => by
  obtain ⟨-, -, -, -, -, hd, hb⟩ := hs
  simp only [List.mem_singleton] at hr; subst hr
  exact (hd.sub_right (Offset.sub_base _ (by omega_using [hj]))).symm

theorem Done.frame {s : State} (hs : contract.pre s) {m m' : Mem} (h : Done s m) (hf : Frame [below s.sp 96] m m') :
    Done s m' := fun j hj =>
  (blockAt_congr (frame_bytes hf (block_apart hs hj) (by decide))).trans (h j hj)

theorem ecbBlocks_wp {s o : State} (hs : contract.pre s) (h0 : (s.gpr .r5).toNat ≠ 0) (hg : o.gpr = s.gpr)
    (hrd : o.rd = s.rd) (hwr : o.wr = s.wr) (hf : Frame [below s.sp 96] s.mem o.mem) :
    WP isa ecbBlocks o fun t => Keep (.r30 :: loopWrites) o t ∧ t.lr = o.lr ∧ Done s t.mem := by
  have hs' := hs
  obtain ⟨-, rd, wr, dSched, sSched, -, hbound⟩ := hs
  unfold ecbBlocks
  apply WP.seq
  have h1 : WP isa (.block [.mflr .r30, mov .r31 .r5]) o fun t =>
      (t.gpr .r30 = o.lr ∧ t.gpr .r31 = o.gpr .r5 ∧ t.mem = o.mem) ∧ Keep [.r30, .r31] o t :=
    WP.keep [.r30, .r31] (by unfold mov; irun [BitVec.or_self]) (by decide) rfl
  refine WP.mono h1 fun s₁ ⟨⟨l₁, c₁, m₁⟩, e₁⟩ => ?_
  have g : ∀ r, r ∉ [Reg.r30, .r31] → s₁.gpr r = s.gpr r := fun r hr => (e₁.gpr hr).trans (congrFun hg r)
  have ctx : LoopCtx (Spec.Idea.scheduleAt s.mem (s.gpr .r3)) (s.gpr .r4) (s.gpr .r5).toNat s₁ := by
    refine ⟨?_, ?_, ?_, ?_, by omega_using [hbound]⟩
    · rw [g _ (by decide), e₁.2.1, e₁.2.2, hrd, rd]; simp
    · rw [e₁.2.2, hwr, wr]; simp
    · rw [g _ (by decide), m₁]
      exact scheduleAt_congr (frame_bytes hf (by simpa using sSched.symm) (by decide))
    · rw [g _ (by decide)]; exact dSched
  apply WP.seq
  refine WP.mono (loop_ok ctx (Nat.pos_of_ne_zero h0) (g _ (by decide)) (by rw [c₁, hg, ofNat_toNat64]) (m₀ := s.mem)
    (fun j hj => by rw [m₁]; exact blockAt_congr (frame_bytes hf (block_apart hs' hj) (by decide)))) fun t ht => ?_
  refine WP.cons exec_mtlr (WP.block_nil ⟨(e₁.trans ht.keep).mono (by decide), ?_, ht.done⟩)
  exact (ht.keep.gpr (by decide)).trans l₁

theorem ecb_wp (s : State) (hs : contract.pre s) :
    WP isa ecb s fun s' => abiPreserved s s' ∧ contract.post s s' := by
  have hs' := hs
  obtain ⟨hsp, -, wr, -, -, hd, -⟩ := hs
  have hdw : ∀ R ∈ s.wr, (below s.sp 96).Disjoint R := by rw [wr]; simpa using hd
  unfold ecb
  refine WP.ite ((s.gpr .r5) == 0) (by simp only [eval, State.read, BitVec.setWidth_eq]) (fun h0 => ?_) (fun h0 => ?_)
  · -- No blocks.
    have hn : s.gpr .r5 = 0 := beq_iff_eq.mp h0
    refine WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, ?_⟩
    show Spec.Idea.blocksAt s.mem _ _ = _
    rw [hn]; rfl
  · have hn : (s.gpr .r5).toNat ≠ 0 := fun h =>
      (beq_eq_false_iff_ne.mp h0) (BitVec.eq_of_toNat_eq h)
    have hsp1 : 48 ≤ (s.sp - 48).toNat := by bv_omega
    have e : (framed .r30 s).sp - 48 = s.sp - BitVec.ofNat 64 96 := by
      show s.sp - 48 - 48 = _; bv_omega
    refine WP.frameRegAny (r := .r30) (by omega_using [hsp]) (fun R hR => (hdw R hR).sub_left (slot_sub s.sp (.inl rfl)))
      ?_ (by lit_decide)
    refine WP.frameRegAny (r := .r31) hsp1 (fun R hR => ?_)
      (WP.mono (ecbBlocks_wp (o := framed .r31 (framed .r30 s)) hs' hn rfl rfl rfl (pushes_frame s))
        fun s' ⟨hk, hlr, hP⟩ m₂ u₂ f₂ m₁ u₁ f₁ => ?_) (by lit_decide)
    · rw [e]; exact (hdw R hR).sub_left (slot_sub s.sp (.inr rfl))
    · -- The pops lose the frames' bytes, which are apart from the data.
      rw [e] at f₂
      have hP₁ : Done s m₁ := (hP.frame hs' (f₂.sub fun r hr => ⟨_, List.mem_singleton_self _, by
        rw [List.mem_singleton.mp hr]; exact frame_sub s.sp (.inr rfl)⟩)).frame hs'
        (f₁.sub fun r hr => ⟨_, List.mem_singleton_self _, by
          rw [List.mem_singleton.mp hr]; exact frame_sub s.sp (a := 48) (.inl rfl)⟩)
      refine ⟨⟨fun r hr => ?_, rfl, hlr⟩, blocksAt_eq _ _ _ _ _ hP₁⟩
      simp only [State.write]
      by_cases h30 : r = .r30
      · subst h30; simp
      · by_cases h31 : r = .r31
        · subst h31; simp [framed]
        · simp only [h30, h31, ite_false]
          exact hk.gpr (by revert hr h30 h31; decide +revert)

theorem ecb_correct (s : State) (hs : contract.pre s) :
    ∃ t s', Exec isa ecb s t s' ∧ abiPreserved s s' ∧ contract.post s s' := ecb_wp s hs

theorem ecb_ct : ConstantTime isa contract.pre contract.pub ecb := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.r3, .r4, .r5]) ?_ (by taint_decide)
  intro s₁ s₂ _ _ h
  refine ⟨h.2.2.2, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

def ecbSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 1 | _ => 0
  lr := 0
  sp := 0x4000
  mem _ := 0
  rd := [⟨0x1000, 104⟩]
  wr := [⟨0x2000, 8⟩]

theorem ecb_verified : Verified target ecb (Spec.Idea.ecbContract abi 96) :=
  Verified.of_correct ecb_correct ecb_ct (by
    sig_implies [Spec.Idea.ecbContract, Spec.Idea.ecbSig, Spec.Idea.ecbPost, abi, argRegs, contract]
      [ecbSat] using ecbSat)

end VG.Proof.Idea.PPC64LE
