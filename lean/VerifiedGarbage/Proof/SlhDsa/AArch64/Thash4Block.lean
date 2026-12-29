module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Correct
public import VerifiedGarbage.Proof.Sha3.AArch64.Hybrid.Half
public import VerifiedGarbage.Proof.Sha3.AArch64.Sha3.Boundary
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

-- separate module: the constant-time proof uses its invariants.

/-!
# SLH-DSA on AArch64: `thash4` for messages of one block, correctness

`Thash4Block.code n` computes what `Thash4.general` does (`code_ok`), for `n` 16 or 32 and messages of
`short n` or `long n` words. Word `i` of a lane's block, the message with its padding, is `word f w i`,
which each step puts into the lane's registers. `correct` is `thash4`'s correctness, whichever
of the two it runs.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Thash4Block

open VG VG.AArch64
open VG.Impl.SlhDsa.AArch64.Thash4Block
open VG.Impl.Sha3.AArch64.Scalar (lreg pend loadLane storeLane keptReg)
open VG.Impl.Sha3.AArch64.Sha3.Vector (vreg)
open VG.Proof.Sha3 (byteOf xorAt byteOf_xorAt byteOf_xorByte rep_append rep_nil ext_bytes getElem!_eq)
open VG.Proof.Sha3.AArch64 (Upd Mupd wp_addImm wp_subImm wp_movz wp_add wp_ldr wp_str wp_nil wp_ror eval_zero)
open VG.Proof.Sha3.AArch64.Scalar (lreg_inj lreg_ne pend_lt rotr_zero rotr_back)
open VG.Proof.Sha3.AArch64.Neon (vreg_inj)
open VG.Proof.Sha3.AArch64.Sha3.Vector (SavedV dwords)
open VG.Proof.Sha3.AArch64.Hybrid.X3 (readable one)
open VG.Proof.Sha3.AArch64.Hybrid.Half (go winR Win In Out call_ok go_halves base bOf saveG_ok restoreG_ok keptReg_ne)
open VG.Proof.SlhDsa (finalState)
open VG.Proof.SlhDsa.AArch64 (Thash4Pre msg outAt thash4Changes workLen workUsed)
open VG.Proof.SlhDsa.AArch64.Thash4
open VG.Spec.Sha3 (bytesAt keccakF)

/-! ## The block -/

/-- Word `i` of the block of a message of `w` words `f`. -/
def word (f : Nat → BitVec 64) (w i : Nat) : BitVec 64 := if i < w then f i else padWord w i

/-- The block, as a state. -/
def blk (f : Nat → BitVec 64) (w : Nat) : KState := Vector.ofFn fun i : Fin 25 => word f w i

theorem blk_get (f : Nat → BitVec 64) (w : Nat) {i : Nat} (hi : i < 25) : (blk f w)[i]! = word f w i := by
  rw [getElem!_eq _ hi]; simp only [blk, Vector.getElem_ofFn]

theorem padWord_byte (w i : Nat) {d : Nat} (hd : d < 8) : (padWord w i).extractLsb' (8 * d) 8 =
    (if i = w ∧ d = 0 then (0x1f : Byte) else 0) ^^^ (if i = 16 ∧ d = 7 then 0x80 else 0) := by
  have h : ∀ a b : Bool, ((if a then (0x1f : BitVec 64) else 0) ^^^ (if b then 0x8000000000000000 else 0)).extractLsb' (8 * d) 8 =
      (if a ∧ d = 0 then (0x1f : Byte) else 0) ^^^ (if b ∧ d = 7 then 0x80 else 0) := by revert d; decide
  simpa only [decide_eq_true_eq, padWord] using h (decide (i = w)) (decide (i = 16))

/-- The block is the state that SHAKE256 permutes for its output. -/
theorem final_blk {M : List Byte} {f : Nat → BitVec 64} {w : Nat} (hM : M.length = 8 * w) (h0 : 0 < w) (hw : w ≤ 16)
    (hf : ∀ i < w, ∀ d < 8, (f i).extractLsb' (8 * d) 8 = M.getD (8 * i + d) 0) : finalState M = keccakF (blk f w) := by
  unfold finalState
  refine congrArg keccakF ?_
  have hr : Proof.Sha3.Rep 136 M = xorAt Spec.Sha3.zero 0 M := by
    have := rep_append (rate := 136) (by decide) (by decide) [] M (by omega) (by simp; omega)
    rw [List.nil_append, ite_eq_right (by simp; omega), rep_nil] at this
    exact this
  refine ext_bytes fun j hj => ?_
  rw [hr, byteOf_xorByte _ _ _ hj, byteOf_xorByte _ _ _ hj, byteOf_xorAt _ _ _ hj, byteOf_zero, byteOf, blk_get _ _ (by omega),
    word]
  by_cases c : j / 8 < w
  · rw [ite_eq_left c, hf _ c _ (by omega), show 8 * (j / 8) + j % 8 = j by omega, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_zero]
    exact BitVec.zero_xor
  · rw [ite_eq_right c, padWord_byte _ _ (by omega), ite_eq_right (c := 0 ≤ j ∧ _) (by omega)]
    have e1 : (j = M.length % 136) ↔ (j / 8 = w ∧ j % 8 = 0) := by omega
    have e2 : (j = 135) ↔ (j / 8 = 16 ∧ j % 8 = 7) := by omega
    simp only [e1, e2]
    by_cases h1 : j / 8 = w ∧ j % 8 = 0 <;> by_cases h2 : j / 8 = 16 ∧ j % 8 = 7 <;> simp [h1, h2]

/-! ## Loading lanes

Each step puts the right word into some lanes' registers, and keeps those that are right. -/

/-- Steps over a list that each keep `K` of the state, and make `G` true of the lanes `S`. -/
theorem flatMap_ok {α : Type} {K : State → State → Prop} (refl : ∀ s, K s s) (trans : ∀ {s t u}, K s t → K t u → K s u)
    {G : State → Nat → Prop} {S : α → Nat → Prop} {is : α → List Instr} {l : List α} {s₀ : State}
    (h : ∀ a ∈ l, ∀ s, K s₀ s → WP isa (.block (is a)) s fun t => K s t ∧ ∀ i < 25, S a i ∨ G s i → G t i) :
    ∀ s, K s₀ s → WP isa (.block (l.flatMap is)) s fun t => K s t ∧ ∀ i < 25, (∃ a ∈ l, S a i) ∨ G s i → G t i := by
  induction l with
  | nil => exact fun s _ => wp_nil ⟨refl s, fun i _ h => h.elim (fun ⟨_, h, _⟩ => absurd h List.not_mem_nil) id⟩
  | cons a l ih =>
    intro s hs
    rw [List.flatMap_cons, WP.block_append_iff]
    refine WP.mono (h a List.mem_cons_self s hs) fun t ⟨k, g⟩ => ?_
    refine WP.mono (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) t (trans hs k)) fun u ⟨k', g'⟩ => ⟨trans k k', fun i hi hh => ?_⟩
    rcases hh with ⟨b, hb, hS⟩ | hG
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact g' i hi (.inr (g i hi (.inl hS)))
      · exact g' i hi (.inl ⟨b, hb, hS⟩)
    · exact g' i hi (.inr (g i hi (.inr hG)))

theorem upd_trans {s t u : State} {d : Reg} {v v' : BitVec 64} (h : Upd s t d v) (g : Upd t u d v') : Upd s u d v' :=
  ⟨g.gpr, fun r hr => (g.other r hr).trans (h.other r hr), g.mem.trans h.mem, g.rd.trans h.rd, g.wr.trans h.wr,
    g.sp.trans h.sp, g.vec.trans h.vec⟩

theorem padTo_ok {d : Reg} {w i : Nat} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ t, Upd s t d (padWord w i) → WP isa (.block is) t Q) : WP isa (.block (padTo d w i ++ is)) s Q := by
  unfold padTo
  by_cases h1 : i = 16
  · rw [ite_eq_left h1]
    by_cases h2 : i = w
    · rw [ite_eq_left h2]
      refine wp_movz3 fun t u => wp_addImm (by decide) fun t' u' => k t' ?_
      have := upd_trans u u'
      rw [u.gpr] at this
      rw [padWord, ite_eq_left h2, ite_eq_left h1]; exact this
    · rw [ite_eq_right h2]
      refine wp_movz3 fun t u => k t ?_
      rw [padWord, ite_eq_right h2, ite_eq_left h1]; exact u
  · rw [ite_eq_right h1]
    refine wp_movz fun t u => k t ?_
    rw [padWord, ite_eq_right h1]
    by_cases h2 : i = w
    · rw [ite_eq_left h2] at u ⊢; exact u
    · rw [ite_eq_right h2] at u ⊢; exact u

/-- What depends on the length only through which side of it a lane is. -/
def Same (w w' i : Nat) : Prop := (i < w ∧ i < w') ∨ (w < i ∧ w' < i)

theorem Same.word {w w' i : Nat} (h : Same w w' i) (f : Nat → BitVec 64) : word f w i = word f w' i := by
  unfold Thash4Block.word padWord
  rcases h with h | h
  · rw [ite_eq_left h.1, ite_eq_left h.2]
  · rw [ite_eq_right (by omega), ite_eq_right (c := i < w') (by omega), ite_eq_right (c := i = w) (by omega),
      ite_eq_right (c := i = w') (by omega)]

/-! ### The pair -/

/-- What loading the pair keeps. -/
structure PK (s t : State) : Prop where
  gpr : ∀ r, r ≠ .x11 → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem PK.refl (s : State) : PK s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
theorem PK.trans {s t u : State} (h : PK s t) (g : PK t u) : PK s u :=
  ⟨fun r hr => (g.gpr r hr).trans (h.gpr r hr), g.mem.trans h.mem, g.rd.trans h.rd, g.wr.trans h.wr, g.sp.trans h.sp⟩
theorem PK.vupd {s t : State} {d : VReg} {x : BitVec 128} (h : Proof.MlKem.AArch64.VUpd s t d x) : PK s t :=
  ⟨fun _ _ => by rw [h.gpr], h.mem, h.rd, h.wr, h.sp⟩

/-- Lane `i` of the pair is right. -/
def PG (f g : Nat → BitVec 64) (w : Nat) (s : State) (i : Nat) : Prop := s.v (vreg i) = ofVDwords (word f w i) (word g w i)

theorem trn1_d2 (x y : BitVec 128) : VPermOp.eval .trn1 .d2 x y = ofVDwords (vdword x 0) (vdword y 0) := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes]
theorem trn2_d2 (x y : BitVec 128) : VPermOp.eval .trn2 .d2 x y = ofVDwords (vdword x 1) (vdword y 1) := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes]

/-- A message's words are at `p`, and readable. -/
structure MsgAt (p : Addr) (f : Nat → BitVec 64) (w : Nat) (s : State) : Prop where
  rd : ∀ d k, 0 < k → d + k ≤ 8 * w → InRegions s.wr (p + BitVec.ofNat 64 d) k
  val : ∀ i < w, s.mem.readW (p + BitVec.ofNat 64 (8 * i)) 64 = f i

theorem MsgAt.congr {p : Addr} {f : Nat → BitVec 64} {w : Nat} {s t : State} (h : MsgAt p f w s) (hm : t.mem = s.mem)
    (hw : t.wr = s.wr) : MsgAt p f w t := ⟨by rw [hw]; exact h.rd, by rw [hm]; exact h.val⟩

theorem pairMsg_ok {s : State} {p q : Addr} {f g : Nat → BitVec 64} {w j : Nat} (h0 : s.gpr .x0 = p) (h9 : s.gpr .x9 = q)
    (hf : MsgAt p f w s) (hg : MsgAt q g w s) (hj : 2 * j + 2 ≤ w) (hw : w ≤ 16) :
    WP isa (.block (pairMsg j)) s fun t => PK s t ∧ ∀ i < 25, (i = 2 * j ∨ i = 2 * j + 1) ∨ PG f g w s i → PG f g w t i := by
  have two : ∀ {p f}, MsgAt p f w s → s.mem.read (p + BitVec.ofNat 64 (16 * j)) 16 = ofVDwords (f (2 * j)) (f (2 * j + 1)) :=
    fun {p f} h => by
      rw [read16_dwords, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * j = 8 * (2 * j) by omega,
        show 8 * (2 * j) + 8 = 8 * (2 * j + 1) by omega, h.val _ (by omega), h.val _ (by omega)]
  refine Proof.MlKem.AArch64.wp_ldrq (a := p + BitVec.ofNat 64 (16 * j)) ⟨by omega, by omega⟩ (by rw [h0])
    (readable (hf.rd _ _ (by decide) (by omega))) fun t₁ d₁ =>
    Proof.MlKem.AArch64.wp_ldrq (a := q + BitVec.ofNat 64 (16 * j)) ⟨by omega, by omega⟩ (by rw [d₁.gpr, h9])
      (readable (by rw [d₁.wr]; exact hg.rd _ _ (by decide) (by omega))) fun t₂ d₂ =>
    Proof.MlKem.AArch64.wp_vop rfl fun t₃ d₃ => Proof.MlKem.AArch64.wp_vop rfl fun t₄ d₄ => wp_nil ?_
  have n : ∀ i < 25, ∀ k, 25 ≤ k → k < 32 → vreg k ≠ vreg i := fun i hi k h1 h2 e => by
    have := (vreg_inj k (by omega) i (by omega)).mp e; omega
  have a₂ : t₂.v .v25 = ofVDwords (f (2 * j)) (f (2 * j + 1)) := by
    rw [d₂.other _ (by decide), d₁.v, two hf]
  have b₂ : t₂.v .v26 = ofVDwords (g (2 * j)) (g (2 * j + 1)) := by rw [d₂.v, d₁.mem, two hg]
  have x : t₄.v (vreg (2 * j)) = ofVDwords (f (2 * j)) (g (2 * j)) := by
    rw [d₄.other _ fun e => by have := (vreg_inj _ (by omega) _ (by omega)).mp e; omega, d₃.v, trn1_d2, a₂, b₂, vdword_ofVDwords_0,
      vdword_ofVDwords_0]
  have y : t₄.v (vreg (2 * j + 1)) = ofVDwords (f (2 * j + 1)) (g (2 * j + 1)) := by
    rw [d₄.v, trn2_d2, d₃.other .v25 (n _ (by omega) 25 (by decide) (by decide)), d₃.other .v26 (n _ (by omega) 26 (by decide) (by decide)),
      a₂, b₂, vdword_ofVDwords_1, vdword_ofVDwords_1]
  refine ⟨(((PK.vupd d₁).trans (.vupd d₂)).trans (.vupd d₃)).trans (.vupd d₄), fun i hi h => ?_⟩
  by_cases e0 : i = 2 * j
  · subst e0; rw [PG, x, word, word, ite_eq_left (by omega), ite_eq_left (by omega)]
  by_cases e1 : i = 2 * j + 1
  · subst e1; rw [PG, y, word, word, ite_eq_left (by omega), ite_eq_left (by omega)]
  have nn : ∀ k < 25, i ≠ k → vreg i ≠ vreg k := fun k hk hne e => hne ((vreg_inj i (by omega) k (by omega)).mp e)
  rw [PG, d₄.other _ (nn _ (by omega) e1), d₃.other _ (nn _ (by omega) e0), d₂.other _ (n i hi 26 (by decide) (by decide)).symm,
    d₁.other _ (n i hi 25 (by decide) (by decide)).symm]
  exact h.resolve_left (by omega)

theorem pairPad_ok {s : State} {f g : Nat → BitVec 64} {w w' j : Nat} (hj : j < 25) (hw : w' ≤ j)
    (hs : w' = w ∨ Same w' w j) :
    WP isa (.block (pairPad w' j)) s fun t => PK s t ∧ ∀ i < 25, i = j ∨ PG f g w s i → PG f g w t i := by
  have e : padWord w' j = word f w j ∧ padWord w' j = word g w j := by
    have h : ∀ f, word f w' j = padWord w' j := fun f => by rw [word, ite_eq_right (by omega)]
    rcases hs with rfl | hs
    · exact ⟨(h f).symm, (h g).symm⟩
    · exact ⟨(h f).symm.trans (hs.word f), (h g).symm.trans (hs.word g)⟩
  refine padTo_ok fun t u => Proof.MlKem.AArch64.wp_vop rfl fun t' u' => wp_nil ⟨?_, fun i hi h => ?_⟩
  · exact (⟨u.other, u.mem, u.rd, u.wr, u.sp⟩ : PK s t).trans (.vupd u')
  · by_cases c : i = j
    · subst c
      rw [PG, u'.v, ← e.1, ← e.2, ← u.gpr]
    · rw [PG, u'.other _ fun x => c ((vreg_inj i (by omega) j (by omega)).mp x), u.vec]
      exact h.resolve_left c

/-! ### The third state -/

/-- What loading the third state keeps. -/
structure TK (s t : State) : Prop where
  gpr : ∀ r, (∀ i < 25, r ≠ lreg i) → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  v : t.v = s.v
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem TK.refl (s : State) : TK s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
theorem TK.trans {s t u : State} (h : TK s t) (g : TK t u) : TK s u :=
  ⟨fun r hr => (g.gpr r hr).trans (h.gpr r hr), g.mem.trans h.mem, g.v.trans h.v, g.wr.trans h.wr, g.sp.trans h.sp⟩
theorem TK.upd {s t : State} {i : Nat} (hi : i < 25) {x : BitVec 64} (h : Upd s t (lreg i) x) : TK s t :=
  ⟨fun r hr => h.other r (hr i hi), h.mem, h.vec, h.wr, h.sp⟩

theorem x16_ne : ∀ i < 25, Reg.x16 ≠ lreg i := by decide
theorem x17_ne : ∀ i < 25, Reg.x17 ≠ lreg i := by decide
theorem x28_ne : ∀ i < 25, Reg.x28 ≠ lreg i := by decide

/-- Lane `i` of the third state is right. -/
def TG (f : Nat → BitVec 64) (w : Nat) (s : State) (i : Nat) : Prop := s.gpr (lreg i) = (word f w i).rotateRight (pend i)

theorem lane_ok {s : State} {p : Addr} {f : Nat → BitVec 64} {w w' j : Nat} (h16 : s.gpr .x16 = p) (hf : MsgAt p f w s)
    (hj : j < 25) (hs : w' = w ∨ Same w' w j) :
    WP isa (.block (lane w' j)) s fun t => TK s t ∧ ∀ i < 25, i = j ∨ TG f w s i → TG f w t i := by
  have hw : word f w' j = word f w j := by
    rcases hs with rfl | hs
    · rfl
    · exact hs.word f
  have fin : ∀ t, Upd s t (lreg j) ((word f w j).rotateRight (pend j)) → TK s t ∧ ∀ i < 25, i = j ∨ TG f w s i → TG f w t i :=
    fun t u => ⟨.upd hj u, fun i hi h => by
      by_cases c : i = j
      · subst c; exact u.gpr
      · rw [TG, u.other _ fun e => c (lreg_inj i hi j hj e)]; exact h.resolve_left c⟩
  have rest : ∀ t, Upd s t (lreg j) (word f w j) →
      WP isa (.block (if pend j = 0 then [] else [.ror .x (lreg j) (lreg j) (pend j)])) t fun t => TK s t ∧
        ∀ i < 25, i = j ∨ TG f w s i → TG f w t i := fun t u => by
    split
    · rename_i h0
      exact wp_nil (fin t (by rw [h0, rotr_zero]; exact u))
    · exact wp_ror (pend_lt j hj) fun v d => wp_nil (fin v (by have := upd_trans u d; rw [u.gpr] at this; exact this))
  unfold lane
  by_cases c : j < w'
  · rw [ite_eq_left c]
    have hjw : j < w := by
      rcases hs with rfl | hs
      · exact c
      · rcases hs with h | h <;> omega
    refine wp_ldr (a := p + BitVec.ofNat 64 (8 * j)) ⟨by omega, by omega⟩ (by rw [h16]) (readable (hf.rd _ _ (by decide) (by omega)))
      fun t u => rest t ?_
    rw [hf.val j hjw] at u
    rw [word, ite_eq_left hjw]; exact u
  · rw [ite_eq_right c]
    refine padTo_ok fun t u => rest t ?_
    rw [← hw, word, ite_eq_right c]; exact u

/-! ## Where everything is -/

variable {n w : Nat} {σ : State}

/-- The messages' words. -/
abbrev mw (σ : State) (k i : Nat) : BitVec 64 := σ.mem.readW (laneP σ k + BitVec.ofNat 64 (8 * i)) 64

/-- The states whose first words are the hashes. -/
abbrev hashed (σ : State) (w k : Nat) : KState := keccakF (blk (mw σ k) w)

/-- Four messages of `w` words, one of the two lengths of one block. -/
structure Hyp (n w : Nat) (σ : State) : Prop where
  pre : Thash4Pre shakeFam n σ
  hn : n = 16 ∨ n = 32
  hw : w = short n ∨ w = long n
  len : L σ = 8 * w

theorem Hyp.lens (H : Hyp n w σ) : short n ≤ w ∧ w ≤ long n ∧ long n ≤ 16 ∧ short n % 2 = 0 ∧ w % 2 = 0 ∧ n ≤ 32 ∧
    n % 16 = 0 ∧ 16 ≤ n ∧ 0 < w ∧ 8 * short n = 2 * n + 32 := by
  rcases H.hn with rfl | rfl <;> rcases H.hw with rfl | rfl <;> decide

/-- Changes only in the work and the outputs `ks`. -/
abbrev Fr (σ : State) (n : Nat) (ks : List Nat) (m : Mem) : Prop :=
  Frame (⟨W σ, workUsed⟩ :: ks.map fun k => (⟨outAt σ k, n⟩ : Region)) σ.mem m

theorem lane_out (hp : Thash4Pre shakeFam n σ) {k k' d : Nat} (hk : k < 4) (hk' : k' < 4) (hne : k' ≠ k) (hd : d + 8 ≤ str σ) :
    Region.Disjoint ⟨laneP σ k + BitVec.ofNat 64 d, 8⟩ ⟨outAt σ k', n⟩ := by
  have hf := hp.out_fit
  have h1 := kstr_le (σ := σ) hk
  have h2 := kstr_le (σ := σ) hk'
  have h3 := str_lt hp
  rw [outAt_eq hp, laneP_off]
  simp only [str] at *
  refine Offset.disjoint _ ?_ (by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne hne with c | c
  · have := Nat.mul_le_mul_right (σ.gpr .x1).toNat (show k' + 1 ≤ k by omega)
    rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right (σ.gpr .x1).toNat (show k + 1 ≤ k' by omega)
    rw [Nat.succ_mul] at this; omega

theorem lane_work (hp : Thash4Pre shakeFam n σ) {k d : Nat} (hk : k < 4) (hd : d + 8 ≤ str σ) :
    Region.Disjoint ⟨laneP σ k + BitVec.ofNat 64 d, 8⟩ ⟨W σ, workUsed⟩ := by
  have h1 := kstr_le (σ := σ) hk
  rw [laneP_off]
  exact (hp.lanes_work.sub_left (Offset.sub_base _ (by simp only [str] at *; omega))).sub_right (Region.sub_prefix (by decide))

theorem msgAt (H : Hyp n w σ) {k : Nat} (hk : k < 4) {ks : List Nat} (hks : ∀ k' ∈ ks, k' < 4 ∧ k' ≠ k) {s : State}
    (hw : s.wr = σ.wr) (hf : Fr σ n ks s.mem) : MsgAt (laneP σ k) (mw σ k) w s := by
  have hle : 8 * w ≤ str σ := by rw [← H.len]; exact H.pre.len_le
  have h3 := str_lt H.pre
  have h2 := kstr_le (σ := σ) hk
  refine ⟨fun d m h0 hd => ⟨lanesR σ, by rw [hw, H.pre.wr]; simp, ?_⟩, fun i hi => readW_frame hf fun r hr => ?_⟩
  · rw [laneP_off]; exact Offset.contains_base _ (by omega) (by omega)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact lane_work H.pre hk (by omega)
    · obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hr
      exact lane_out H.pre hk (hks k' hk').1 (hks k' hk').2 (by omega)

/-- The outputs are not in the work. -/
theorem out_work (hp : Thash4Pre shakeFam n σ) {k : Nat} (hk : k < 4) : Region.Disjoint ⟨W σ, workUsed⟩ ⟨outAt σ k, n⟩ := by
  have hf := hp.out_fit
  have h2 := kstr_le (σ := σ) hk
  refine (Region.Disjoint.sub_left (hp.lanes_work.sub_left ?_).symm (Region.sub_prefix (by decide)))
  rw [outAt_eq hp]; exact Offset.sub_base _ (by simp only [str] at *; omega)

/-! ## The slots and the saved registers -/

/-- The slots, with the next lane's address `a` and the half `h`, and the callee-saved registers. -/
structure Held (σ : State) (n w : Nat) (a : Addr) (h : Nat) (m : Mem) : Prop where
  inp : m.readW (W σ + BitVec.ofNat 64 336) 64 = σ.gpr .x0
  str : m.readW (W σ + BitVec.ofNat 64 344) 64 = σ.gpr .x1
  lane : m.readW (W σ + BitVec.ofNat 64 352) 64 = a
  half : m.readW (W σ + BitVec.ofNat 64 360) 64 = BitVec.ofNat 64 h
  len : m.readW (W σ + BitVec.ofNat 64 368) 64 = BitVec.ofNat 64 (8 * w - 8 * short n)
  gpr : ∀ i < 10, m.readW (W σ + BitVec.ofNat 64 400 + BitVec.ofNat 64 (8 * i)) 64 = σ.gpr (keptReg i)
  v : SavedV σ.v m (W σ + BitVec.ofNat 64 480)

theorem Held.frame {a : Addr} {h : Nat} {m m' : Mem} (H : Held σ n w a h m) {R : Region} (f : Frame [R] m m')
    (hd : Region.Disjoint ⟨W σ + BitVec.ofNat 64 336, 672⟩ R) : Held σ n w a h m' := by
  have rd : ∀ o, 336 ≤ o → o + 8 ≤ 1008 →
      m'.readW (W σ + BitVec.ofNat 64 o) 64 = m.readW (W σ + BitVec.ofNat 64 o) 64 := fun o h1 h2 =>
    f.readW (r := ⟨W σ + BitVec.ofNat 64 336, 672⟩) (Offset.contains _ h1 (by omega) (by omega)) (one hd) (by decide)
  exact ⟨by rw [rd _ (by decide) (by decide)]; exact H.inp, by rw [rd _ (by decide) (by decide)]; exact H.str,
    by rw [rd _ (by decide) (by decide)]; exact H.lane, by rw [rd _ (by decide) (by decide)]; exact H.half,
    by rw [rd _ (by decide) (by decide)]; exact H.len,
    fun i hi => by rw [addOf, rd _ (by omega) (by omega), ← addOf]; exact H.gpr i hi,
    H.v.frame f (one (hd.sub_left (Offset.sub _ (by decide) (by decide))))⟩

theorem Held.setLane {a a' : Addr} {h : Nat} {m : Mem} (H : Held σ n w a h m) :
    Held σ n w a' h (m.writeW (W σ + BitVec.ofNat 64 352) a') := by
  have rd : ∀ o, o + 8 ≤ 1008 → o + 8 ≤ 352 ∨ 360 ≤ o → (m.writeW (W σ + BitVec.ofNat 64 352) a').readW (W σ + BitVec.ofNat 64 o) 64 =
      m.readW (W σ + BitVec.ofNat 64 o) 64 := fun o h1 h2 =>
    Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)
  exact ⟨by rw [rd _ (by decide) (by decide)]; exact H.inp, by rw [rd _ (by decide) (by decide)]; exact H.str,
    Mem.readW_writeW_self64 _ _ _, by rw [rd _ (by decide) (by decide)]; exact H.half,
    by rw [rd _ (by decide) (by decide)]; exact H.len,
    fun i hi => by rw [addOf, rd _ (by omega) (by omega), ← addOf]; exact H.gpr i hi,
    H.v.frame ((Frame.refl [⟨W σ + BitVec.ofNat 64 352, 8⟩] m).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _))
      (one (Offset.disjoint _ (by decide) (by decide) (by decide)))⟩

theorem Held.setHalf {a : Addr} {h h' : Nat} {m : Mem} (H : Held σ n w a h m) :
    Held σ n w a h' (m.writeW (W σ + BitVec.ofNat 64 360) (BitVec.ofNat 64 h')) := by
  have rd : ∀ o, o + 8 ≤ 1008 → o + 8 ≤ 360 ∨ 368 ≤ o →
      (m.writeW (W σ + BitVec.ofNat 64 360) (BitVec.ofNat 64 h')).readW (W σ + BitVec.ofNat 64 o) 64 =
      m.readW (W σ + BitVec.ofNat 64 o) 64 := fun o h1 h2 =>
    Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)
  exact ⟨by rw [rd _ (by decide) (by decide)]; exact H.inp, by rw [rd _ (by decide) (by decide)]; exact H.str,
    by rw [rd _ (by decide) (by decide)]; exact H.lane, Mem.readW_writeW_self64 _ _ _,
    by rw [rd _ (by decide) (by decide)]; exact H.len,
    fun i hi => by rw [addOf, rd _ (by omega) (by omega), ← addOf]; exact H.gpr i hi,
    H.v.frame ((Frame.refl [⟨W σ + BitVec.ofNat 64 360, 8⟩] m).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _))
      (one (Offset.disjoint _ (by decide) (by decide) (by decide)))⟩

/-! ## Before the loop -/

/-- After `pick`. -/
structure Picked (σ : State) (n w : Nat) (s : State) : Prop where
  gpr : ∀ r, r ≠ .x13 → r ≠ .x14 → s.gpr r = σ.gpr r
  x13 : s.gpr .x13 = BitVec.ofNat 64 (8 * w - 8 * short n)
  mem : s.mem = σ.mem
  v : s.v = σ.v
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp

/-- After `enter`: the lanes of the pair that do not depend on the length are right. -/
structure Entered (σ : State) (n w : Nat) (s : State) : Prop where
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  x0 : s.gpr .x0 = laneP σ 0
  x9 : s.gpr .x9 = laneP σ 1
  x4 : s.gpr .x4 = W σ
  x13 : s.gpr .x13 = BitVec.ofNat 64 (8 * w - 8 * short n)
  x28 : s.gpr .x28 = σ.gpr .x28
  held : Held σ n w (laneP σ 2) 0 s.mem
  frame : Fr σ n [] s.mem
  good : ∀ i < 25, i < short n ∨ i ∈ fixed n → PG (mw σ 0) (mw σ 1) w s i

theorem mem_fixed {n i : Nat} (h : i ∈ fixed n) : i < 25 ∧ long n < i := by
  simp only [fixed, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1⟩

theorem mem_varying {n i : Nat} (h : i ∈ varying n) : i < 25 ∧ short n ≤ i := by
  simp only [varying, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1⟩

theorem lanes_all {n i : Nat} (hn : n = 16 ∨ n = 32) (hi : i < 25) : (i < short n ∨ i ∈ fixed n) ∨ i ∈ varying n := by
  rcases hn with rfl | rfl <;> revert i <;> decide

theorem enter_eq (n : Nat) : enter n = ([.addImm .x .x16 .x4 400] : List Instr) ++ (Impl.Sha3.AArch64.Hybrid.Half.saveG ++
    (Impl.Sha3.AArch64.Sha3.Vector.save .x4 480 ++ (([.add .x .x9 .x0 .x1, .add .x .x10 .x9 .x1, .movz .x .x11 0 0,
      .str .x .x0 .x4 336, .str .x .x1 .x4 344, .str .x .x10 .x4 352, .str .x .x11 .x4 360, .str .x .x13 .x4 368] : List Instr) ++
      ((List.range (short n / 2)).flatMap pairMsg ++ (fixed n).flatMap (pairPad (long n)))))) := by
  simp only [enter, List.append_assoc]

theorem wW {s : State} (H : Hyp n w σ) (h : s.wr = σ.wr) {o k : Nat} (hk : o + k ≤ 1008) :
    InRegions s.wr (W σ + BitVec.ofNat 64 o) k := wr_work H.pre h (by simp only [workLen]; omega)

theorem enter_ok (H : Hyp n w σ) {s : State} (hs : Picked σ n w s) : WP isa (.block (enter n)) s (Entered σ n w) := by
  obtain ⟨l1, l2, l3, l4, l5, -⟩ := H.lens
  rw [enter_eq, WP.block_append_iff]
  refine wp_addImm (by decide) fun a da => wp_nil ?_
  have ga : ∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x16 → a.gpr r = σ.gpr r := fun r h1 h2 h3 => by rw [da.other r h3, hs.gpr r h1 h2]
  have wa : a.wr = σ.wr := da.wr.trans hs.wr
  rw [WP.block_append_iff]
  refine WP.mono (saveG_ok (p := W σ + BitVec.ofNat 64 400) (by rw [da.gpr, hs.gpr _ (by decide) (by decide)])
    fun i hi => by rw [addOf]; exact wW H wa (by omega)) fun b ⟨kb, fb, db⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (Proof.Sha3.AArch64.Sha3.Vector.save_ok (by decide) (by decide) (q := W σ + BitVec.ofNat 64 480)
    (by rw [db.gpr, ga _ (by decide) (by decide) (by decide)])
    fun i hi => by rw [addOf]; exact wW H (db.wr.trans wa) (by omega)) fun c ⟨dc, vc, fc⟩ => ?_
  have gc : ∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x16 → c.gpr r = σ.gpr r := fun r h1 h2 h3 => by
    rw [dc.gpr, db.gpr, ga r h1 h2 h3]
  have wc : c.wr = σ.wr := dc.wr.trans (db.wr.trans wa)
  have kc : ∀ i < 10, c.mem.readW (W σ + BitVec.ofNat 64 400 + BitVec.ofNat 64 (8 * i)) 64 = σ.gpr (keptReg i) := fun i hi => by
    rw [addOf, readW_frame fc (one (Offset.disjoint _ (by omega) (by omega) (by omega))), ← addOf, kb i hi]
    exact ga _ ((show ∀ i < 10, keptReg i ≠ .x13 by decide) i hi) ((show ∀ i < 10, keptReg i ≠ .x14 by decide) i hi) (keptReg_ne i hi).1
  have vc' : SavedV σ.v c.mem (W σ + BitVec.ofNat 64 480) := by
    have : b.v = σ.v := by rw [db.vec, da.vec, hs.v]
    rw [← this]; exact vc
  have fc' : Frame [⟨W σ, workUsed⟩] σ.mem c.mem := by
    have e : a.mem = σ.mem := by rw [da.mem, hs.mem]
    rw [← e]
    refine (fb.sub ?_).trans (fc.sub ?_) <;>
    · intro r hr; rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by decide)⟩
  rw [WP.block_append_iff]
  have x13c : c.gpr .x13 = BitVec.ofNat 64 (8 * w - 8 * short n) := by rw [dc.gpr, db.gpr, da.other _ (by decide), hs.x13]
  refine wp_add fun t₁ u₁ => wp_add fun t₂ u₂ => wp_movz fun t₃ u₃ => ?_
  have g₃ : ∀ r, r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → t₃.gpr r = c.gpr r := fun r h1 h2 h3 => by
    rw [u₃.other r h3, u₂.other r h2, u₁.other r h1]
  have x4 : t₃.gpr .x4 = W σ := by rw [g₃ _ (by decide) (by decide) (by decide), gc _ (by decide) (by decide) (by decide)]
  have x9₁ : t₁.gpr .x9 = laneP σ 1 := by
    rw [u₁.gpr, gc _ (by decide) (by decide) (by decide), gc _ (by decide) (by decide) (by decide), laneP_succ (σ := σ) 0, laneP_zero]
  have x9 : t₃.gpr .x9 = laneP σ 1 := by rw [u₃.other _ (by decide), u₂.other _ (by decide), x9₁]
  have x10 : t₃.gpr .x10 = laneP σ 2 := by
    rw [u₃.other _ (by decide), u₂.gpr, x9₁, u₁.other _ (by decide), gc _ (by decide) (by decide) (by decide), laneP_succ (σ := σ) 1]
  have m₃ : t₃.mem = c.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have w₃ : t₃.wr = σ.wr := by rw [u₃.wr, u₂.wr, u₁.wr, wc]
  have ad : ∀ {t : State} (o : Nat), t.gpr = t₃.gpr → t.gpr .x4 + BitVec.ofNat 64 o = W σ + BitVec.ofNat 64 o := fun o h => by rw [h, x4]
  refine wp_str (a := W σ + BitVec.ofNat 64 336) ⟨by decide, by decide⟩ (ad _ rfl) (wW H w₃ (by decide)) fun t₄ u₄ =>
    wp_str (a := W σ + BitVec.ofNat 64 344) ⟨by decide, by decide⟩ (ad _ u₄.gpr) (wW H (u₄.wr.trans w₃) (by decide)) fun t₅ u₅ => ?_
  have g₅ := u₅.gpr.trans u₄.gpr
  have w₅ := u₅.wr.trans (u₄.wr.trans w₃)
  refine wp_str (a := W σ + BitVec.ofNat 64 352) ⟨by decide, by decide⟩ (ad _ g₅) (wW H w₅ (by decide)) fun t₆ u₆ =>
    wp_str (a := W σ + BitVec.ofNat 64 360) ⟨by decide, by decide⟩ (ad _ (u₆.gpr.trans g₅)) (wW H (u₆.wr.trans w₅) (by decide)) fun t₇ u₇ => ?_
  have g₇ := u₇.gpr.trans (u₆.gpr.trans g₅)
  have w₇ := u₇.wr.trans (u₆.wr.trans w₅)
  refine wp_str (a := W σ + BitVec.ofNat 64 368) ⟨by decide, by decide⟩ (ad _ g₇) (wW H w₇ (by decide)) fun t u₈ => wp_nil ?_
  have gt := u₈.gpr.trans g₇
  have wt := u₈.wr.trans w₇
  have mt : t.mem = ((((c.mem.writeW (W σ + BitVec.ofNat 64 336) (σ.gpr .x0)).writeW (W σ + BitVec.ofNat 64 344) (σ.gpr .x1)).writeW
      (W σ + BitVec.ofNat 64 352) (laneP σ 2)).writeW (W σ + BitVec.ofNat 64 360) (BitVec.ofNat 64 0)).writeW
      (W σ + BitVec.ofNat 64 368) (BitVec.ofNat 64 (8 * w - 8 * short n)) := by
    rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, m₃, g₇, u₆.gpr, g₅, u₄.gpr, x10, g₃ _ (by decide) (by decide) (by decide),
      gc _ (by decide) (by decide) (by decide), g₃ _ (by decide) (by decide) (by decide), gc _ (by decide) (by decide) (by decide),
      g₃ .x13 (by decide) (by decide) (by decide), x13c, u₃.gpr]
    rfl
  have fs : Frame [⟨W σ + BitVec.ofNat 64 336, 40⟩] c.mem t.mem := by
    rw [mt]
    have hc : ∀ o, 336 ≤ o → o + 8 ≤ 376 → (⟨W σ + BitVec.ofNat 64 336, 40⟩ : Region).Contains (W σ + BitVec.ofNat 64 o) (64 / 8) :=
      fun o h1 h2 => Offset.contains _ h1 (by omega) (by omega)
    exact (((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (hc _ (by decide) (by decide))).writeW (List.mem_singleton_self _) _
      (hc _ (by decide) (by decide))).writeW (List.mem_singleton_self _) _ (hc _ (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (hc _ (by decide) (by decide))).writeW (List.mem_singleton_self _) _ (hc _ (by decide) (by decide))
  have sepr : ∀ (m : Mem) o o' (x : BitVec 64), o + 8 ≤ 400 → o' + 8 ≤ 400 → o + 8 ≤ o' ∨ o' + 8 ≤ o →
      (m.writeW (W σ + BitVec.ofNat 64 o') x).readW (W σ + BitVec.ofNat 64 o) 64 = m.readW (W σ + BitVec.ofNat 64 o) 64 :=
    fun m o o' x h1 h2 h3 => Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide)
  have held : Held σ n w (laneP σ 2) 0 t.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i hi => ?_, vc'.frame fs (one (Offset.disjoint _ (by decide) (by decide) (by decide)))⟩
    · rw [mt, sepr _ _ _ _ (by decide) (by decide) (by decide), sepr _ _ _ _ (by decide) (by decide) (by decide),
        sepr _ _ _ _ (by decide) (by decide) (by decide), sepr _ _ _ _ (by decide) (by decide) (by decide)]
      exact Mem.readW_writeW_self64 _ _ _
    · rw [mt, sepr _ _ _ _ (by decide) (by decide) (by decide), sepr _ _ _ _ (by decide) (by decide) (by decide),
        sepr _ _ _ _ (by decide) (by decide) (by decide)]
      exact Mem.readW_writeW_self64 _ _ _
    · rw [mt, sepr _ _ _ _ (by decide) (by decide) (by decide), sepr _ _ _ _ (by decide) (by decide) (by decide)]
      exact Mem.readW_writeW_self64 _ _ _
    · rw [mt, sepr _ _ _ _ (by decide) (by decide) (by decide)]; exact Mem.readW_writeW_self64 _ _ _
    · rw [mt]; exact Mem.readW_writeW_self64 _ _ _
    · rw [addOf, readW_frame fs (one (Offset.disjoint _ (by omega) (by omega) (by omega))), ← addOf]; exact kc i hi
  have ft : Fr σ n [] t.mem := fc'.trans (fs.sub fun r hr => by
    rw [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (by decide)⟩)
  have x0t : t.gpr .x0 = laneP σ 0 := by
    rw [gt, g₃ _ (by decide) (by decide) (by decide), gc _ (by decide) (by decide) (by decide), laneP_zero]
  have x9t : t.gpr .x9 = laneP σ 1 := by rw [gt, x9]
  have m0 := msgAt H (k := 0) (by decide) (ks := []) (by simp) wt ft
  have m1 := msgAt H (k := 1) (by decide) (ks := []) (by simp) wt ft
  rw [WP.block_append_iff]
  refine WP.mono (flatMap_ok (S := fun j i => i = 2 * j ∨ i = 2 * j + 1) PK.refl PK.trans (l := List.range (short n / 2)) (s₀ := t)
    (G := PG (mw σ 0) (mw σ 1) w) (fun j hj s k => pairMsg_ok (by rw [k.gpr _ (by decide), x0t]) (by rw [k.gpr _ (by decide), x9t])
      (m0.congr k.mem k.wr) (m1.congr k.mem k.wr) (by have := List.mem_range.mp hj; omega) (by omega)) t (.refl t)) fun u ⟨ku, gu⟩ => ?_
  refine WP.mono (flatMap_ok (S := fun j i => i = j) PK.refl PK.trans (l := fixed n) (s₀ := u)
    (G := PG (mw σ 0) (mw σ 1) w) (fun j hj s k => pairPad_ok (mem_fixed hj).1 (Nat.le_of_lt (mem_fixed hj).2)
      (.inr (.inr ⟨(mem_fixed hj).2, by have := (mem_fixed hj).2; omega⟩))) u (.refl u)) fun v ⟨kv, gv⟩ => ?_
  have k := ku.trans kv
  refine ⟨k.wr.trans wt, ?_, by rw [k.gpr _ (by decide), x0t], by rw [k.gpr _ (by decide), x9t], by rw [k.gpr _ (by decide), gt, x4],
    by rw [k.gpr _ (by decide), gt, g₃ _ (by decide) (by decide) (by decide), x13c],
    by rw [k.gpr _ (by decide), gt, g₃ _ (by decide) (by decide) (by decide), gc _ (by decide) (by decide) (by decide)],
    by rw [k.mem]; exact held, by rw [k.mem]; exact ft, fun i hi h => gv i hi ?_⟩
  · rw [k.sp, u₈.sp, u₇.sp, u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp, dc.sp, db.sp, da.sp, hs.sp]
  · rcases h with h | h
    · exact .inr (gu i hi (.inl ⟨i / 2, List.mem_range.mpr (by omega), by omega⟩))
    · exact .inl ⟨i, h, rfl⟩

/-- `x13` tells the lengths apart. -/
theorem len_zero (H : Hyp n w σ) : (BitVec.ofNat 64 (8 * w - 8 * short n) == 0) = decide (w = short n) := by
  rcases H.hn with rfl | rfl <;> rcases H.hw with rfl | rfl <;> decide

/-- With the pair in its registers. -/
structure Loaded (σ : State) (n w : Nat) (s : State) : Prop where
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  x4 : s.gpr .x4 = W σ
  x28 : s.gpr .x28 = σ.gpr .x28
  held : Held σ n w (laneP σ 2) 0 s.mem
  frame : Fr σ n [] s.mem
  good : ∀ i < 25, PG (mw σ 0) (mw σ 1) w s i

theorem pairVarying_ok (H : Hyp n w σ) {s : State} (hs : Entered σ n w s) :
    WP isa (.block (pairVarying n w)) s (Loaded σ n w) := by
  obtain ⟨l1, l2, l3, l4, l5, -⟩ := H.lens
  have m0 := msgAt H (k := 0) (by decide) (ks := []) (by simp) hs.wr hs.frame
  have m1 := msgAt H (k := 1) (by decide) (ks := []) (by simp) hs.wr hs.frame
  unfold pairVarying
  rw [WP.block_append_iff]
  refine WP.mono (flatMap_ok (S := fun j i => i = 2 * (short n / 2 + j) ∨ i = 2 * (short n / 2 + j) + 1) PK.refl PK.trans
    (l := List.range ((w - short n) / 2)) (s₀ := s) (G := PG (mw σ 0) (mw σ 1) w) (fun j hj s' k =>
      pairMsg_ok (by rw [k.gpr _ (by decide), hs.x0]) (by rw [k.gpr _ (by decide), hs.x9])
      (m0.congr k.mem k.wr) (m1.congr k.mem k.wr) (by have := List.mem_range.mp hj; omega) (by omega)) s (.refl s)) fun u ⟨ku, gu⟩ => ?_
  refine WP.mono (flatMap_ok (S := fun j i => i = j) PK.refl PK.trans (l := (varying n).filter (w ≤ ·)) (s₀ := u)
    (G := PG (mw σ 0) (mw σ 1) w) (fun j hj s k => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hj
      exact pairPad_ok (mem_varying h1).1 (of_decide_eq_true h2) (.inl rfl)) u (.refl u)) fun v ⟨kv, gv⟩ => ?_
  have k := ku.trans kv
  refine ⟨k.wr.trans hs.wr, k.sp.trans hs.sp, by rw [k.gpr _ (by decide), hs.x4], by rw [k.gpr _ (by decide), hs.x28],
    by rw [k.mem]; exact hs.held, by rw [k.mem]; exact hs.frame, fun i hi => gv i hi ?_⟩
  rcases lanes_all H.hn hi with h | h
  · exact .inr (gu i hi (.inr (hs.good i hi h)))
  · by_cases c : w ≤ i
    · exact .inl ⟨i, List.mem_filter.mpr ⟨h, decide_eq_true c⟩, rfl⟩
    · have := (mem_varying h).2
      exact .inr (gu i hi (.inl ⟨i / 2 - short n / 2, List.mem_range.mpr (by omega), by omega⟩))

theorem pair_ok (H : Hyp n w σ) {s : State} (hs : Entered σ n w s) :
    WP isa (.ite (.zero .x .x13) (.block (pairVarying n (short n))) (.block (pairVarying n (long n)))) s (Loaded σ n w) := by
  refine WP.ite (M := isa) (b := decide (w = short n)) (by
    rw [show isa.eval (.zero .x .x13) s = _ from eval_zero s .x13, hs.x13, len_zero H]) (fun hb => ?_) fun hb => ?_
  · have e := of_decide_eq_true hb
    rw [← e]; exact pairVarying_ok H hs
  · have e := H.hw.resolve_left (of_decide_eq_false hb)
    rw [← e]; exact pairVarying_ok H hs

/-! ## The loop -/

/-- The first words of the hashes of the lanes from 2 on, before iteration `h`. -/
def done (h : Nat) : List Nat := (List.range h).map (2 + ·)

theorem mem_done {h k : Nat} : k ∈ done h ↔ 2 ≤ k ∧ k < 2 + h := by
  simp only [done, List.mem_map, List.mem_range]
  exact ⟨fun ⟨a, h1, h2⟩ => by omega, fun h => ⟨k - 2, by omega, by omega⟩⟩

/-- In iteration `h`, with `c` halves of the pair's rounds done. -/
structure Mid (σ : State) (n w h c : Nat) (s : State) : Prop where
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  x17 : s.gpr .x17 = W σ
  x28 : s.gpr .x28 = σ.gpr .x28
  held : Held σ n w (laneP σ (2 + h)) h s.mem
  frame : Fr σ n (done h) s.mem
  pairs : Proof.Sha3.AArch64.Rounds.Vec.Pairs 0 s (go 0 (12 * c) (blk (mw σ 0) w)) (go 0 (12 * c) (blk (mw σ 1) w))
  out : ∀ k ∈ done h, OutW σ n (hashed σ w) s.mem k (n / 8)

theorem pairs_of_good {f g : Nat → BitVec 64} {s : State} (h : ∀ i < 25, PG f g w s i) :
    Proof.Sha3.AArch64.Rounds.Vec.Pairs 0 s (blk f w) (blk g w) := fun i hi => by
  show vdword (s.v (vreg i)) 0 = _ ∧ vdword (s.v (vreg i)) 1 = _
  rw [h i hi, vdword_ofVDwords_0, vdword_ofVDwords_1, blk_get _ _ hi, blk_get _ _ hi]
  exact ⟨rfl, rfl⟩

theorem start_ok {s : State} (hs : Loaded σ n w s) : WP isa (.block [.addImm .x .x17 .x4 0]) s (Mid σ n w 0 0) :=
  wp_addImm (by decide) fun t u => wp_nil ⟨u.wr.trans hs.wr, u.sp.trans hs.sp, by rw [u.gpr, hs.x4]; exact BitVec.add_zero _,
    by rw [u.other _ (by decide), hs.x28], by rw [u.mem]; exact hs.held, by rw [u.mem]; exact hs.frame,
    pairs_of_good fun i hi => by rw [PG, u.vec]; exact hs.good i hi, fun k hk => by simp [done] at hk⟩

theorem Mid.keep {h c : Nat} {s t : State} (hs : Mid σ n w h c s) (hm : t.mem = s.mem) (hv : t.v = s.v) (hwr : t.wr = s.wr)
    (hsp : t.sp = s.sp) (h17 : t.gpr .x17 = s.gpr .x17) (h28 : t.gpr .x28 = s.gpr .x28) : Mid σ n w h c t :=
  ⟨hwr.trans hs.wr, hsp.trans hs.sp, h17.trans hs.x17, h28.trans hs.x28, by rw [hm]; exact hs.held, by rw [hm]; exact hs.frame,
    fun i hi => by rw [hv]; exact hs.pairs i hi, by rw [hm]; exact hs.out⟩

/-- Changes of the window only. -/
theorem Mid.window (H : Hyp n w σ) {h c c' : Nat} (hh : h ≤ 2) {s t : State} (hs : Mid σ n w h c s) (f : Frame [winR (W σ)] s.mem t.mem)
    (hv : Proof.Sha3.AArch64.Rounds.Vec.Pairs 0 t (go 0 (12 * c') (blk (mw σ 0) w)) (go 0 (12 * c') (blk (mw σ 1) w)))
    (hwr : t.wr = s.wr) (hsp : t.sp = s.sp) (h17 : t.gpr .x17 = W σ) (h28 : t.gpr .x28 = s.gpr .x28) : Mid σ n w h c' t :=
  ⟨hwr.trans hs.wr, hsp.trans hs.sp, h17, h28.trans hs.x28, hs.held.frame f (Offset.base_disjoint _ (by decide) (by decide)).symm,
    hs.frame.trans (f.sub fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self, Region.sub_prefix (by decide)⟩), hv, fun k hk i hi => by
    have hk4 := mem_done.mp hk
    rw [readW_frame f (one ((lanes_work H.pre (by omega) (by omega)).sub_right (Region.sub_prefix (by decide))))]
    exact hs.out k hk i hi⟩

/-- After `half`. -/
structure Halved (σ : State) (n w h : Nat) (s : State) : Prop where
  mid : Mid σ n w h h s
  x16 : s.gpr .x16 = laneP σ (2 + h)
  flag : s.mem.readW (W σ + BitVec.ofNat 64 32) 64 = BitVec.ofNat 64 h

theorem half_ok (H : Hyp n w σ) {h : Nat} (hh : h < 2) {s : State} (hs : Mid σ n w h h s) :
    WP isa (.block half) s (Halved σ n w h) := by
  refine wp_ldr (a := W σ + BitVec.ofNat 64 360) ⟨by decide, by decide⟩ (by rw [hs.x17]) (readable (wW H hs.wr (by decide)))
    fun a da => wp_str (a := W σ + BitVec.ofNat 64 32) ⟨by decide, by decide⟩ (by rw [da.other _ (by decide), hs.x17])
      (wW H (da.wr.trans hs.wr) (by decide)) fun b db => ?_
  have mb : b.mem = s.mem.writeW (W σ + BitVec.ofNat 64 32) (BitVec.ofNat 64 h) := by rw [db.mem, da.mem, da.gpr, hs.held.half]
  have hb : Mid σ n w h h b := hs.window H (by omega)
    (by rw [mb]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide)))
    (fun i hi => by rw [db.vec, da.vec]; exact hs.pairs i hi) (db.wr.trans da.wr) (db.sp.trans da.sp)
    (by rw [db.gpr, da.other _ (by decide), hs.x17]) (by rw [db.gpr, da.other _ (by decide)])
  refine wp_ldr (a := W σ + BitVec.ofNat 64 352) ⟨by decide, by decide⟩ (by rw [hb.x17]) (readable (wW H hb.wr (by decide)))
    fun c dc => wp_nil ⟨hb.keep dc.mem dc.vec dc.wr dc.sp (dc.other _ (by decide)) (dc.other _ (by decide)),
      by rw [dc.gpr, hb.held.lane], ?_⟩
  rw [dc.mem, mb]; exact Mem.readW_writeW_self64 _ _ _

theorem Mid.tk {h c : Nat} {s t : State} (hs : Mid σ n w h c s) (k : TK s t) : Mid σ n w h c t :=
  hs.keep k.mem k.v k.wr k.sp (k.gpr _ x17_ne) (k.gpr _ x28_ne)

/-- After `third`. -/
structure Thirded (σ : State) (n w h : Nat) (s : State) : Prop where
  mid : Mid σ n w h h s
  x16 : s.gpr .x16 = laneP σ (2 + h)
  flag : s.mem.readW (W σ + BitVec.ofNat 64 32) 64 = BitVec.ofNat 64 h
  len : s.gpr (lreg 16) = BitVec.ofNat 64 (8 * w - 8 * short n)
  good : ∀ i < 25, i < short n ∨ i ∈ fixed n → TG (mw σ (2 + h)) w s i

theorem msg2 (H : Hyp n w σ) {h c : Nat} (hh : h < 2) {s : State} (hs : Mid σ n w h c s) :
    MsgAt (laneP σ (2 + h)) (mw σ (2 + h)) w s :=
  msgAt H (by omega) (ks := done h) (fun k' hk => by have := mem_done.mp hk; omega) hs.wr hs.frame

theorem fixed_ne {n : Nat} (hn : n = 16 ∨ n = 32) {i : Nat} (h : i < short n ∨ i ∈ fixed n) : i ≠ 16 := by
  rintro rfl; revert h; rcases hn with rfl | rfl <;> decide

theorem third_ok (H : Hyp n w σ) {h : Nat} (hh : h < 2) {s : State} (hs : Halved σ n w h s) :
    WP isa (.block (third n)) s (Thirded σ n w h) := by
  obtain ⟨l1, l2, l3, l4, l5, -⟩ := H.lens
  have m := msg2 H hh hs.mid
  unfold third
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (flatMap_ok (S := fun j i => i = j) TK.refl TK.trans (l := List.range (short n)) (s₀ := s)
    (G := TG (mw σ (2 + h)) w) (fun j hj s' k => by
      have := List.mem_range.mp hj
      exact lane_ok (by rw [k.gpr _ x16_ne, hs.x16]) (m.congr k.mem k.wr) (by omega) (.inr (.inl ⟨this, by omega⟩))) s (.refl s))
    fun u ⟨ku, gu⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (flatMap_ok (S := fun j i => i = j) TK.refl TK.trans (l := fixed n) (s₀ := u)
    (G := TG (mw σ (2 + h)) w) (fun j hj s' k => by
      have := mem_fixed hj
      exact lane_ok (by rw [k.gpr _ x16_ne, ku.gpr _ x16_ne, hs.x16]) (m.congr (k.mem.trans ku.mem) (k.wr.trans ku.wr)) this.1
        (.inr (.inr ⟨this.2, by omega⟩))) u (.refl u)) fun v ⟨kv, gv⟩ => ?_
  have k := ku.trans kv
  have mv := hs.mid.tk k
  refine wp_ldr (a := W σ + BitVec.ofNat 64 368) ⟨by decide, by decide⟩ (by rw [mv.x17]) (readable (wW H mv.wr (by decide)))
    fun t u' => wp_nil ⟨mv.tk (.upd (by decide) u'), by rw [u'.other _ (x16_ne _ (by decide)), k.gpr _ x16_ne, hs.x16],
      by rw [u'.mem, k.mem]; exact hs.flag, by rw [u'.gpr, mv.held.len], fun i hi h' => ?_⟩
  rw [TG, u'.other _ fun e => fixed_ne H.hn h' (lreg_inj i hi 16 (by decide) e)]
  refine gv i hi ?_
  rcases h' with h' | h'
  · exact .inr (gu i hi (.inl ⟨i, List.mem_range.mpr h', rfl⟩))
  · exact .inl ⟨i, h', rfl⟩

/-- Before the call. -/
structure Ready (σ : State) (n w h : Nat) (s : State) : Prop where
  mid : Mid σ n w h h s
  flag : s.mem.readW (W σ + BitVec.ofNat 64 32) 64 = BitVec.ofNat 64 h
  good : ∀ i < 25, TG (mw σ (2 + h)) w s i

theorem rest_ok (H : Hyp n w σ) {h : Nat} (hh : h < 2) {s : State} (hs : Thirded σ n w h s) :
    WP isa (.block ((varying n).flatMap (lane w))) s (Ready σ n w h) := by
  have m := msg2 H hh hs.mid
  refine WP.mono (flatMap_ok (S := fun j i => i = j) TK.refl TK.trans (l := varying n) (s₀ := s)
    (G := TG (mw σ (2 + h)) w) (fun j hj s' k =>
      lane_ok (by rw [k.gpr _ x16_ne, hs.x16]) (m.congr k.mem k.wr) (mem_varying hj).1 (.inl rfl)) s (.refl s))
    fun u ⟨k, g⟩ => ⟨hs.mid.tk k, by rw [k.mem]; exact hs.flag, fun i hi => g i hi ?_⟩
  rcases lanes_all H.hn hi with h' | h'
  · exact .inr (hs.good i hi h')
  · exact .inl ⟨i, h', rfl⟩

theorem choose_ok (H : Hyp n w σ) {h : Nat} (hh : h < 2) {s : State} (hs : Thirded σ n w h s) :
    WP isa (.ite (.zero .x (lreg 16)) (.block ((varying n).flatMap (lane (short n)))) (.block ((varying n).flatMap (lane (long n))))) s
      (Ready σ n w h) := by
  refine WP.ite (M := isa) (b := decide (w = short n)) (by
    rw [show isa.eval (.zero .x (lreg 16)) s = _ from eval_zero s (lreg 16), hs.len, len_zero H]) (fun hb => ?_) fun hb => ?_
  · have e := of_decide_eq_true hb
    rw [← e]; exact rest_ok H hh hs
  · have e := H.hw.resolve_left (of_decide_eq_false hb)
    rw [← e]; exact rest_ok H hh hs

/-- After the call. -/
structure Called (σ : State) (n w h : Nat) (s : State) : Prop where
  mid : Mid σ n w h (h + 1) s
  third : ∀ i < 25, s.gpr (lreg i) = (hashed σ w (2 + h))[i]!.rotateRight (pend i)

theorem Ready.arg (H : Hyp n w σ) {h : Nat} {s : State} (hs : Ready σ n w h s) :
    In (W σ) (go 0 (12 * h) (blk (mw σ 0) w)) (go 0 (12 * h) (blk (mw σ 1) w)) (blk (mw σ (2 + h)) w) s :=
  ⟨hs.mid.x17, fun k n hk => wW H hs.mid.wr (by omega), hs.mid.pairs, fun i hi => by
    show s.gpr (lreg i) = (blk _ w)[i]!.rotateRight (pend i)
    rw [blk_get _ _ hi]; exact hs.good i hi⟩

theorem half_go {h : Nat} (hh : h < 2) (A : KState) : go (base (BitVec.ofNat 64 h)) 12 (go 0 (12 * h) A) = go 0 (12 * (h + 1)) A := by
  have : base (BitVec.ofNat 64 h) = 12 * h := by revert h; decide
  rw [this, Proof.Sha3.AArch64.Hybrid.Half.go_add, Nat.mul_succ]

theorem call_mid (H : Hyp n w σ) {h : Nat} (hh : h < 2) {s : State} (hs : Ready σ n w h s) :
    WP isa Impl.Sha3.AArch64.Hybrid.Half.call s (Called σ n w h) := by
  refine WP.mono (call_ok (hs.arg H)) fun t o => ⟨hs.mid.window H (by omega) o.frame ?_ o.wr o.sp o.x17 o.x28, o.third⟩
  have p := o.pairs
  rw [bOf, hs.flag, half_go hh, half_go hh] at p
  exact p

/-- With the lane's address in `x16`. -/
def Backed (σ : State) (n w h : Nat) (s : State) : Prop := Called σ n w h s ∧ s.gpr .x16 = laneP σ (2 + h)

theorem back_ok (H : Hyp n w σ) {h : Nat} {s : State} (hs : Called σ n w h s) : WP isa (.block back) s (Backed σ n w h) :=
  wp_ldr (a := W σ + BitVec.ofNat 64 352) ⟨by decide, by decide⟩ (by rw [hs.mid.x17]) (readable (wW H hs.mid.wr (by decide)))
    fun c dc => wp_nil ⟨⟨hs.mid.keep dc.mem dc.vec dc.wr dc.sp (dc.other _ (by decide)) (dc.other _ (by decide)),
      fun i hi => by rw [dc.other _ (x16_ne i hi).symm]; exact hs.third i hi⟩, by rw [dc.gpr, hs.mid.held.lane]⟩

theorem outW_push (H : Hyp n w σ) {F : Nat → KState} {m : Mem} {k j : Nat} (hk : k < 4) (hj : 8 * j + 8 ≤ n) (h : OutW σ n F m k j) :
    OutW σ n F (m.writeW (oaddr σ n k j) (F k)[j]!) k (j + 1) := fun i hi => by
  by_cases c : i = j
  · subst c; exact Mem.readW_writeW_self64 _ _ _
  · rw [Mem.readW_writeW_sep (out_sep H.pre hk hk (by omega) hj (.inr c)) (by decide)]
    exact h i (by omega)

theorem outW_other (H : Hyp n w σ) {F : Nat → KState} {m : Mem} {k k' j j' : Nat} {x : BitVec 64} (hk : k < 4) (hk' : k' < 4) (hne : k ≠ k')
    (hj : 8 * j ≤ n) (hj' : 8 * j' + 8 ≤ n) (h : OutW σ n F m k j) : OutW σ n F (m.writeW (oaddr σ n k' j') x) k j := fun i hi => by
  rw [Mem.readW_writeW_sep (out_sep H.pre hk hk' (by omega) hj' (.inl hne)) (by decide)]
  exact h i hi

/-- Lane `k`'s hash from the third state's registers. -/
theorem stores_ok (H : Hyp n w σ) {k : Nat} (hk : k < 4) {F : Nat → KState} {s : State} (h16 : s.gpr .x16 = laneP σ k) (hw : s.wr = σ.wr)
    (hl : ∀ i < 25, s.gpr (lreg i) = (F k)[i]!.rotateRight (pend i)) :
    ∀ j ≤ n / 8, WP isa (.block ((List.range j).flatMap fun i => storeLane .x16 i (n + 32 + 8 * i))) s fun t =>
      OutW σ n F t.mem k j ∧ Frame [⟨outAt σ k, n⟩] s.mem t.mem ∧ (∀ r, (∀ i < j, r ≠ lreg i) → t.gpr r = s.gpr r) ∧
        t.v = s.v ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  obtain ⟨-, -, -, -, -, l6, l7, -⟩ := H.lens
  intro j
  induction j with
  | zero => exact fun _ => wp_nil ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Frame.refl _ _, fun _ _ => rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    intro hj
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (ih (by omega)) fun t ⟨o, f, g, v, w', p⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlj : t.gpr (lreg j) = (F k)[j]!.rotateRight (pend j) := by
      rw [g _ fun i hi e => by have := lreg_inj _ (by omega) _ (by omega) e; omega]; exact hl j (by omega)
    have str : ∀ u : State, u.gpr (lreg j) = (F k)[j]! → (∀ r, r ≠ lreg j → u.gpr r = t.gpr r) → u.mem = t.mem → u.v = t.v →
        u.wr = t.wr → u.sp = t.sp → WP isa (.block [.str .x (lreg j) .x16 (n + 32 + 8 * j)]) u fun t =>
          OutW σ n F t.mem k (j + 1) ∧ Frame [⟨outAt σ k, n⟩] s.mem t.mem ∧ (∀ r, (∀ i < j + 1, r ≠ lreg i) → t.gpr r = s.gpr r) ∧
            t.v = s.v ∧ t.wr = s.wr ∧ t.sp = s.sp := fun u e1 e2 e3 e4 e5 e6 => by
      refine wp_str (a := oaddr σ n k j) ⟨by omega, by omega⟩
        (by rw [e2 _ (x16_ne _ (by omega)), g _ fun i hi => x16_ne _ (by omega), h16, laneP_word]) (by
          rw [e5, w', ← laneP_word]
          exact wr_lane H.pre hw hk (by have := H.pre.out_fit; simp only [Thash4.str] at *; omega)) fun x d => wp_nil ?_
      rw [e1, e3] at d
      refine ⟨by rw [d.mem]; exact outW_push H hk (by omega) o, ?_, fun r hr => ?_, by rw [d.vec, e4, v], by rw [d.wr, e5, w'],
        by rw [d.sp, e6, p]⟩
      · rw [d.mem]; exact f.writeW (List.mem_singleton_self _) _ (out_contains H.pre l6 (by omega))
      · rw [d.gpr, e2 r (hr j (by omega))]; exact g r fun i hi => hr i (by omega)
    unfold storeLane
    split
    · rename_i h0
      exact str t (by rw [hlj, h0, rotr_zero]) (fun _ _ => rfl) rfl rfl rfl rfl
    · rename_i h0
      have hp := pend_lt j (by omega)
      exact wp_ror (by omega) fun u d => str u (by rw [d.gpr, hlj, rotr_back _ hp h0]) d.other d.mem d.vec d.wr d.sp

theorem out_ok (H : Hyp n w σ) {h : Nat} (hh : h < 2) {s : State} (hs : Backed σ n w h s) :
    WP isa (.block (out n)) s fun t => Mid σ n w (h + 1) (h + 1) t ∧ t.gpr .x16 = BitVec.ofNat 64 h := by
  obtain ⟨⟨hm, hT⟩, h16⟩ := hs
  obtain ⟨-, -, -, -, -, l6, l7, -⟩ := H.lens
  have k4 : 2 + h < 4 := by omega
  unfold out
  rw [WP.block_append_iff]
  refine WP.mono (stores_ok H k4 (F := hashed σ w) h16 hm.wr hT (n / 8) (Nat.le_refl _)) fun a ⟨oa, fa, ga, va, wa, pa⟩ => ?_
  have dw : ∀ {o l : Nat}, o + l ≤ 1008 → Region.Disjoint ⟨W σ + BitVec.ofNat 64 o, l⟩ ⟨outAt σ (2 + h), n⟩ := fun hl =>
    (out_work H.pre k4).sub_left (Offset.sub_base _ hl)
  have ha := hm.held.frame fa (dw (by decide))
  have wa' := wa.trans hm.wr
  have x17a : a.gpr .x17 = W σ := by rw [ga _ fun i hi => x17_ne _ (by omega), hm.x17]
  have x16a : a.gpr .x16 = laneP σ (2 + h) := by rw [ga _ fun i hi => x16_ne _ (by omega), h16]
  refine wp_ldr (a := W σ + BitVec.ofNat 64 344) ⟨by decide, by decide⟩ (by rw [x17a]) (readable (wW H wa' (by decide)))
    fun b db => wp_add fun c dc => ?_
  have x16c : c.gpr .x16 = laneP σ (2 + (h + 1)) := by
    rw [dc.gpr, db.gpr, db.other _ (by decide), x16a, ha.str, ← laneP_succ (σ := σ)]
    rfl
  have mc : c.mem = a.mem := dc.mem.trans db.mem
  have wc : c.wr = σ.wr := dc.wr.trans (db.wr.trans wa')
  have x17c : c.gpr .x17 = W σ := by rw [dc.other _ (by decide), db.other _ (by decide), x17a]
  refine wp_str (a := W σ + BitVec.ofNat 64 352) ⟨by decide, by decide⟩ (by rw [x17c]) (wW H wc (by decide)) fun d dd => ?_
  rw [x16c, mc] at dd
  have hd : Held σ n w (laneP σ (2 + (h + 1))) h d.mem := by rw [dd.mem]; exact ha.setLane
  refine wp_ldr (a := W σ + BitVec.ofNat 64 360) ⟨by decide, by decide⟩ (by rw [dd.gpr, x17c])
    (readable (wW H (dd.wr.trans wc) (by decide))) fun e de => wp_addImm (by decide) fun f df => ?_
  have x16e : e.gpr .x16 = BitVec.ofNat 64 h := by rw [de.gpr, hd.half]
  have x5 : f.gpr .x5 = BitVec.ofNat 64 (h + 1) := by rw [df.gpr, x16e, BitVec.ofNat_add]
  refine wp_str (a := W σ + BitVec.ofNat 64 360) ⟨by decide, by decide⟩
    (by rw [df.other _ (by decide), de.other _ (by decide), dd.gpr, x17c]) (wW H (df.wr.trans (de.wr.trans (dd.wr.trans wc))) (by decide))
    fun t dt => wp_nil ?_
  rw [x5, df.mem, de.mem] at dt
  have ht : Held σ n w (laneP σ (2 + (h + 1))) (h + 1) t.mem := by rw [dt.mem]; exact hd.setHalf
  have g : ∀ r, r ≠ .x5 → r ≠ .x16 → t.gpr r = a.gpr r := fun r h5 h16 => by
    rw [dt.gpr, df.other r h5, de.other r h16, dd.gpr, dc.other r h16, db.other r h5]
  have ft : Frame [⟨W σ + BitVec.ofNat 64 352, 16⟩] a.mem t.mem := by
    rw [dt.mem, dd.mem]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (Offset.contains _ (by decide) (by decide) (by decide))
  have vt : t.v = s.v := by rw [dt.vec, df.vec, de.vec, dd.vec, dc.vec, db.vec, va]
  have keep : ∀ k < 4, ∀ {j}, j ≤ n / 8 → OutW σ n (hashed σ w) a.mem k j → OutW σ n (hashed σ w) t.mem k j := fun k hk j hj o i hi => by
    rw [readW_frame ft (one ((lanes_work H.pre hk (by omega)).sub_right (Offset.sub_base _ (by decide))))]; exact o i hi
  refine ⟨⟨by rw [dt.wr, df.wr, de.wr, dd.wr, wc], by rw [dt.sp, df.sp, de.sp, dd.sp, dc.sp, db.sp, pa, hm.sp],
    by rw [g _ (by decide) (by decide), x17a], by rw [g _ (by decide) (by decide), ga _ fun i hi => x28_ne _ (by omega), hm.x28], ht, ?_,
    fun i hi => by rw [vt]; exact hm.pairs i hi, fun k hk => ?_⟩, by rw [dt.gpr, df.other _ (by decide), x16e]⟩
  · refine ((hm.frame.sub fun r hr => ?_).trans (fa.sub fun r hr => ?_)).trans (ft.sub fun r hr => ?_)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        have := mem_done.mp hk
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, mem_done.mpr (by omega), rfl⟩), fun _ h => h⟩
    · rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨2 + h, mem_done.mpr (by omega), rfl⟩), fun _ h => h⟩
    · rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self, Offset.sub_base _ (by decide)⟩
  · have hk' := mem_done.mp hk
    refine keep k (by omega) (Nat.le_refl _) ?_
    by_cases c : k = 2 + h
    · subst c; exact oa
    · exact outW_frame H.pre (by omega) (by omega) (hm.out k (mem_done.mpr (by omega))) (ks := [2 + h]) (by simp; omega) fa

theorem step_ok (H : Hyp n w σ) {h : Nat} (hh : h < 2) {s : State} (hs : Mid σ n w h h s) :
    WP isa (step n) s fun t => Mid σ n w (h + 1) (h + 1) t ∧ t.gpr .x16 = BitVec.ofNat 64 h :=
  WP.seq (WP.mono (half_ok H hh hs) fun _ h₁ => WP.seq (WP.mono (third_ok H hh h₁) fun _ h₂ => WP.seq (WP.mono (choose_ok H hh h₂)
    fun _ h₃ => WP.seq (WP.mono (call_mid H hh h₃) fun _ h₄ => WP.seq (WP.mono (back_ok H h₄) fun _ h₅ => out_ok H hh h₅)))))

theorem again {h : Nat} (hh : h < 2) {t : State} (h16 : t.gpr .x16 = BitVec.ofNat 64 h) :
    isa.eval (.zero .x .x16) t = some (decide (h = 0)) := by
  rw [show isa.eval (.zero .x .x16) t = _ from eval_zero t .x16, h16]
  clear h16; revert h; decide

theorem loop_ok (H : Hyp n w σ) {s : State} (hs : Mid σ n w 0 0 s) : WP isa (.loop (step n) (.zero .x .x16)) s (Mid σ n w 2 2) := by
  refine WP.loop (M := isa) (fun m t => ∃ h < 2, m = 2 - h ∧ Mid σ n w h h t) ?_ 2 s ⟨0, by decide, rfl, hs⟩
  rintro _ t ⟨h, hh, rfl, ht⟩
  refine WP.mono (step_ok H hh ht) fun u ⟨hu, x16⟩ => ?_
  rw [again hh x16]
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
  · exact .inr ⟨rfl, 1, by decide, 1, by decide, rfl, hu⟩
  · exact .inl ⟨rfl, hu⟩

/-! ## After the loop -/

/-- With the first two lanes' addresses. -/
structure Laned (σ : State) (n w : Nat) (s : State) : Prop where
  mid : Mid σ n w 2 2 s
  x0 : s.gpr .x0 = laneP σ 0
  x9 : s.gpr .x9 = laneP σ 1

theorem lanes_ok (H : Hyp n w σ) {s : State} (hs : Mid σ n w 2 2 s) : WP isa (.block lanes) s (Laned σ n w) := by
  refine wp_ldr (a := W σ + BitVec.ofNat 64 336) ⟨by decide, by decide⟩ (by rw [hs.x17]) (readable (wW H hs.wr (by decide)))
    fun a da => wp_ldr (a := W σ + BitVec.ofNat 64 344) ⟨by decide, by decide⟩ (by rw [da.other _ (by decide), hs.x17])
      (readable (wW H (da.wr.trans hs.wr) (by decide))) fun b db => wp_add fun c dc => wp_nil ⟨hs.keep (by rw [dc.mem, db.mem, da.mem])
        (by rw [dc.vec, db.vec, da.vec]) (by rw [dc.wr, db.wr, da.wr]) (by rw [dc.sp, db.sp, da.sp])
        (by rw [dc.other _ (by decide), db.other _ (by decide), da.other _ (by decide)])
        (by rw [dc.other _ (by decide), db.other _ (by decide), da.other _ (by decide)]), ?_, ?_⟩
  · rw [dc.other _ (by decide), db.other _ (by decide), da.gpr, hs.held.inp, laneP_zero]
  · rw [dc.gpr, db.other _ (by decide), da.gpr, hs.held.inp, db.gpr, da.mem, hs.held.str, laneP_succ (σ := σ) 0, laneP_zero]

/-- What writing the first two lanes' hashes keeps. -/
structure OK (s t : State) : Prop where
  gpr : t.gpr = s.gpr
  v : ∀ i < 25, t.v (vreg i) = s.v (vreg i)
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem pairOuts_ok (H : Hyp n w σ) {F : Nat → KState} {s : State} (h0 : s.gpr .x0 = laneP σ 0) (h9 : s.gpr .x9 = laneP σ 1)
    (hw : s.wr = σ.wr) (hP : Proof.Sha3.AArch64.Rounds.Vec.Pairs 0 s (F 0) (F 1)) :
    ∀ j ≤ n / 16, WP isa (.block ((List.range j).flatMap (pairOut n))) s fun t => OK s t ∧ OutW σ n F t.mem 0 (2 * j) ∧
      OutW σ n F t.mem 1 (2 * j) ∧ Frame ([0, 1].map fun k => (⟨outAt σ k, n⟩ : Region)) s.mem t.mem := by
  obtain ⟨-, -, -, -, -, l6, l7, -⟩ := H.lens
  intro j
  induction j with
  | zero => exact fun _ => wp_nil ⟨⟨rfl, fun _ _ => rfl, rfl, rfl⟩, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _), Frame.refl _ _⟩
  | succ j ih =>
    intro hj
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (ih (by omega)) fun t ⟨k, o0, o1, f⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have ad : ∀ k, laneP σ k + BitVec.ofNat 64 (n + 32 + 16 * j) = oaddr σ n k (2 * j) := fun k => by
      rw [← laneP_word, show 16 * j = 8 * (2 * j) by omega]
    have ad' : ∀ k, oaddr σ n k (2 * j) + BitVec.ofNat 64 8 = oaddr σ n k (2 * j + 1) := fun k => by
      rw [addOf]; exact congrArg (fun x => inp σ + BitVec.ofNat 64 x) (by omega)
    have wrq : ∀ k < 4, InRegions σ.wr (oaddr σ n k (2 * j)) 16 := fun k hk => by
      have h1 : n + 32 + n ≤ str σ := H.pre.out_fit
      have h2 := kstr_le (σ := σ) hk
      have h3 := str_lt H.pre
      refine ⟨lanesR σ, by rw [H.pre.wr]; simp, ?_⟩
      exact Offset.contains_base _ (by omega) (by omega)
    refine Proof.MlKem.AArch64.wp_vop rfl fun a da => Proof.MlKem.AArch64.wp_vop rfl fun b db =>
      Proof.MlKem.AArch64.wp_strq (a := oaddr σ n 0 (2 * j)) ⟨by omega, by omega⟩ (by rw [db.gpr, da.gpr, k.gpr, h0, ad])
        (by rw [db.wr, da.wr, k.wr, hw]; exact wrq 0 (by decide)) fun c dc =>
      Proof.MlKem.AArch64.wp_strq (a := oaddr σ n 1 (2 * j)) ⟨by omega, by omega⟩ (by rw [dc.gpr, db.gpr, da.gpr, k.gpr, h9, ad])
        (by rw [dc.wr, db.wr, da.wr, k.wr, hw]; exact wrq 1 (by decide)) fun d dd => wp_nil ?_
    have nv : ∀ i < 25, ∀ q, 25 ≤ q → q < 32 → vreg i ≠ vreg q := fun i hi q h1 h2 e => by
      have := (vreg_inj i (by omega) q (by omega)).mp e; omega
    have va : ∀ i < 25, a.v (vreg i) = s.v (vreg i) := fun i hi => by
      rw [da.other _ (nv i hi 25 (by decide) (by decide)), k.v i hi]
    have vb : ∀ i < 25, b.v (vreg i) = s.v (vreg i) := fun i hi => by
      rw [db.other _ (nv i hi 26 (by decide) (by decide)), va i hi]
    have e : ∀ i < 25, s.v (vreg i) = ofVDwords (F 0)[i]! (F 1)[i]! := fun i hi => by
      rw [dwords (s.v (vreg i))]
      have h : vdword (s.v (vreg i)) 0 = _ ∧ vdword (s.v (vreg i)) 1 = _ := hP i hi
      rw [h.1, h.2]
    have b25 : b.v .v25 = ofVDwords (F 0)[2 * j]! (F 0)[2 * j + 1]! := by
      rw [db.other _ (by decide), da.v, trn1_d2, k.v _ (by omega), k.v _ (by omega), e _ (by omega), e _ (by omega),
        vdword_ofVDwords_0, vdword_ofVDwords_0]
    have b26 : b.v .v26 = ofVDwords (F 1)[2 * j]! (F 1)[2 * j + 1]! := by
      rw [db.v, trn2_d2, va _ (by omega), va _ (by omega), e _ (by omega), e _ (by omega), vdword_ofVDwords_1, vdword_ofVDwords_1]
    have md : d.mem = (((t.mem.writeW (oaddr σ n 0 (2 * j)) (F 0)[2 * j]!).writeW (oaddr σ n 0 (2 * j + 1)) (F 0)[2 * j + 1]!).writeW
        (oaddr σ n 1 (2 * j)) (F 1)[2 * j]!).writeW (oaddr σ n 1 (2 * j + 1)) (F 1)[2 * j + 1]! := by
      rw [dd.mem, dc.v, b26, write16_dwords, dc.mem, b25, write16_dwords, db.mem, da.mem, ad', ad']
    refine ⟨⟨by rw [dd.gpr, dc.gpr, db.gpr, da.gpr, k.gpr], fun i hi => by rw [dd.v, dc.v, vb i hi], by rw [dd.wr, dc.wr, db.wr, da.wr, k.wr],
      by rw [dd.sp, dc.sp, db.sp, da.sp, k.sp]⟩, ?_, ?_, ?_⟩
    · rw [md]
      exact outW_other H (by decide) (by decide) (by decide) (by omega) (by omega) (outW_other H (by decide) (by decide) (by decide)
        (by omega) (by omega) (outW_push H (by decide) (by omega) (outW_push H (by decide) (by omega) o0)))
    · rw [md]
      exact outW_push H (by decide) (by omega) (outW_push H (by decide) (by omega) (outW_other H (by decide) (by decide) (by decide)
        (by omega) (by omega) (outW_other H (by decide) (by decide) (by decide) (by omega) (by omega) o1)))
    · rw [md]
      have c : ∀ k i, 8 * i + 8 ≤ n → (⟨outAt σ k, n⟩ : Region).Contains (oaddr σ n k i) (64 / 8) := fun k i hi =>
        out_contains H.pre l6 hi
      exact (((f.writeW List.mem_cons_self _ (c 0 _ (by omega))).writeW List.mem_cons_self _ (c 0 _ (by omega))).writeW
        (List.mem_cons_of_mem _ List.mem_cons_self) _ (c 1 _ (by omega))).writeW (List.mem_cons_of_mem _ List.mem_cons_self) _
        (c 1 _ (by omega))

/-- What `thash4` promises. -/
def Post (n : Nat) (σ s : State) : Prop := abiPreserved σ s ∧
  (∀ k < 4, bytesAt s.mem (outAt σ k) n = shakeFam.th (key σ n) (msg σ k) n) ∧ Frame (thash4Changes n σ) σ.mem s.mem

theorem hashed_eq (H : Hyp n w σ) (k : Nat) : hashed σ w k = finalState (msg σ k) := by
  obtain ⟨-, l2, l3, -, -, -, -, -, l9, -⟩ := H.lens
  refine (final_blk (by rw [length_msg, H.len]) l9 (by omega) fun i hi d hd => ?_).symm
  rw [msg_byte k (by rw [H.len]; omega), ← addOf]
  exact (byte_readW _ _ hd).symm

theorem leave_ok (H : Hyp n w σ) {s : State} (hs : Laned σ n w s) : WP isa (.block (leave n)) s (Post n σ) := by
  obtain ⟨-, -, -, -, -, l6, l7, -⟩ := H.lens
  have M := hs.mid
  unfold leave
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  have hP : Proof.Sha3.AArch64.Rounds.Vec.Pairs 0 s (hashed σ w 0) (hashed σ w 1) := by
    have p := M.pairs
    rw [show 12 * 2 = 24 from rfl, Proof.Sha3.AArch64.Hybrid.Half.go_all, Proof.Sha3.AArch64.Hybrid.Half.go_all] at p
    exact p
  refine WP.mono (pairOuts_ok H (F := hashed σ w) hs.x0 hs.x9 M.wr hP (n / 16) (Nat.le_refl _)) fun a ⟨k, o0, o1, f⟩ => ?_
  rw [show 2 * (n / 16) = n / 8 by omega] at o0 o1
  have ha : Held σ n w (laneP σ (2 + 2)) 2 a.mem := by
    have hd : ∀ k < 4, Region.Disjoint ⟨W σ + BitVec.ofNat 64 336, 672⟩ ⟨outAt σ k, n⟩ := fun k hk =>
      (out_work H.pre hk).sub_left (Offset.sub_base _ (by decide))
    have rd : ∀ o, 336 ≤ o → o + 8 ≤ 1008 →
        a.mem.readW (W σ + BitVec.ofNat 64 o) 64 = s.mem.readW (W σ + BitVec.ofNat 64 o) 64 := fun o h1 h2 =>
      readW_frame f fun r hr => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        exact (hd k (by simp at hk; omega)).sub_left (Offset.sub _ h1 (by omega))
    have h := M.held
    exact ⟨by rw [rd _ (by decide) (by decide)]; exact h.inp, by rw [rd _ (by decide) (by decide)]; exact h.str,
      by rw [rd _ (by decide) (by decide)]; exact h.lane, by rw [rd _ (by decide) (by decide)]; exact h.half,
      by rw [rd _ (by decide) (by decide)]; exact h.len,
      fun i hi => by rw [addOf, rd _ (by omega) (by omega), ← addOf]; exact h.gpr i hi,
      h.v.frame f fun r hr => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        exact (hd k (by simp at hk; omega)).sub_left (Offset.sub _ (by decide) (by decide))⟩
  have wa := k.wr.trans M.wr
  rw [WP.block_append_iff]
  refine wp_addImm (by decide) fun b db => wp_nil ?_
  have wb := db.wr.trans wa
  rw [WP.block_append_iff]
  refine WP.mono (restoreG_ok (e := σ) (p := W σ + BitVec.ofNat 64 400) (by rw [db.gpr, k.gpr, M.x17])
    (fun i hi => readable (by rw [addOf]; exact wW H wb (by omega))) (by rw [db.mem]; exact ha.gpr)) fun c ⟨rc, gc, mc, vc, ec⟩ => ?_
  refine WP.mono (Proof.Sha3.AArch64.Sha3.Vector.restore_ok (v := σ.v) (by decide) (by decide) (q := W σ + BitVec.ofNat 64 480)
    (by rw [gc _ fun i hi => (keptReg_ne i hi).2.1.symm, db.other _ (by decide), k.gpr, M.x17])
    (fun i hi => readable (by rw [addOf, ec.wr]; exact wW H wb (by omega))) (by rw [mc, db.mem]; exact ha.v)) fun t ⟨dt, vt⟩ => ?_
  have mt : t.mem = a.mem := by rw [dt.mem, mc, db.mem]
  refine ⟨⟨fun r hr => ?_, by rw [dt.sp, ec.sp, db.sp, k.sp, M.sp], fun r hr => by rw [vt r hr]⟩, fun j hj => ?_, ?_⟩
  · rw [dt.gpr]
    by_cases c : r = .x28
    · subst c; rw [gc _ fun i hi => (keptReg_ne i hi).2.2.symm, db.other _ (by decide), k.gpr, M.x28]
    · obtain ⟨i, hi, rfl⟩ := Proof.Sha3.AArch64.Scalar.keptReg_all r hr c
      exact rc i hi
  · rw [mt]
    refine bytes_out H.pre l6 (F := hashed σ w) ?_ (by omega) _ (hashed_eq H j)
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | h2
    · exact o0
    · exact o1
    · exact outW_frame H.pre hj (by omega) (M.out j (mem_done.mpr (by omega))) (ks := [0, 1]) (by simp; omega) f
  · rw [mt]
    refine (M.frame.mono fun r hr => ?_).trans (f.mono fun r hr => ?_)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_right _ List.mem_cons_self
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        exact List.mem_append_left _ (out_mem (by have := mem_done.mp hj; omega))
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      exact List.mem_append_left _ (out_mem (by simp at hj; omega))

theorem code_ok (H : Hyp n w σ) {s : State} (hs : Picked σ n w s) : WP isa (code n) s (Post n σ) :=
  WP.seq (WP.mono (enter_ok H hs) fun _ h => WP.seq (WP.mono (pair_ok H h) fun _ h => WP.seq (WP.mono (start_ok h) fun _ h =>
    WP.seq (WP.mono (loop_ok H h) fun _ h => WP.seq (WP.mono (lanes_ok H h) fun _ h => leave_ok H h)))))

/-! ## Which way -/

theorem wp_bic {d m k : Reg} {is : List Instr} {s : State} {Q : State → Prop}
    (h : ∀ t, Upd s t d (s.gpr m &&& ~~~s.gpr k) → WP isa (.block is) t Q) : WP isa (.block (.bicRor .x d m k 0 :: is)) s Q :=
  Proof.Sha3.AArch64.WP.cons (s' := s.write .x d (s.gpr m &&& ~~~s.gpr k)) (by
    simp only [exec, Size.bits, show (0 : Nat) < 64 by decide, ite_true, State.read]
    exact congrArg (fun x => some (s.write .x d (s.gpr m &&& ~~~x))) (rotr_zero _)) (h _ (Upd.write64 _ _ _))

theorem bic_zero {y : BitVec 64} {i : Nat} (h : y &&& ~~~BitVec.twoPow 64 i = 0) : y = 0 ∨ y = BitVec.twoPow 64 i := by
  have e : y = y &&& BitVec.twoPow 64 i := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have := congrArg (·.getLsbD j) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true, Bool.true_and] at this ⊢
    revert this
    cases y.getLsbD j <;> cases (BitVec.twoPow 64 i).getLsbD j <;> simp
  rw [BitVec.and_twoPow] at e
  split at e
  · exact .inr e
  · exact .inl e

/-- After `pick`, with what `x14` says. -/
structure Chosen (σ : State) (n : Nat) (s : State) : Prop where
  gpr : ∀ r, r ≠ .x13 → r ≠ .x14 → s.gpr r = σ.gpr r
  mem : s.mem = σ.mem
  v : s.v = σ.v
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  x14 : s.gpr .x14 = (σ.gpr .x2 - BitVec.ofNat 64 (2 * n + 32)) &&& ~~~BitVec.ofNat 64 n
  block : s.gpr .x14 = 0 → ∃ w, Hyp n w σ ∧ Picked σ n w s

theorem pick_ok (hp : Thash4Pre shakeFam n σ) (hn : n = 16 ∨ n = 32) : WP isa (.block (pick n)) σ (Chosen σ n) := by
  have h2 : 2 * n + 32 < 4096 := by omega
  have hz : ((BitVec.ofNat 16 n).setWidth 64) = BitVec.ofNat 64 n := by rcases hn with rfl | rfl <;> rfl
  refine wp_subImm h2 fun a da => wp_movz fun b db => wp_bic fun c dc => wp_nil ?_
  have g : ∀ r, r ≠ .x13 → r ≠ .x14 → c.gpr r = σ.gpr r := fun r h1 h2 => by rw [dc.other r h2, db.other r h2, da.other r h1]
  have x13 : c.gpr .x13 = σ.gpr .x2 - BitVec.ofNat 64 (2 * n + 32) := by
    rw [dc.other _ (by decide), db.other _ (by decide), da.gpr]
  have x14 : c.gpr .x14 = (σ.gpr .x2 - BitVec.ofNat 64 (2 * n + 32)) &&& ~~~BitVec.ofNat 64 n := by
    rw [dc.gpr, db.gpr, db.other _ (by decide), da.gpr, hz]
  have m : c.mem = σ.mem := by rw [dc.mem, db.mem, da.mem]
  have v : c.v = σ.v := by rw [dc.vec, db.vec, da.vec]
  have w' : c.wr = σ.wr := by rw [dc.wr, db.wr, da.wr]
  have p : c.sp = σ.sp := by rw [dc.sp, db.sp, da.sp]
  refine ⟨g, m, v, by rw [dc.rd, db.rd, da.rd], w', p, x14, fun h0 => ?_⟩
  rw [x14] at h0
  have fin : ∀ w, w = short n ∨ w = long n → σ.gpr .x2 - BitVec.ofNat 64 (2 * n + 32) = BitVec.ofNat 64 (8 * w - 8 * short n) →
      ∃ w, Hyp n w σ ∧ Picked σ n w c := fun w hw e => by
    refine ⟨w, ⟨hp, hn, hw, ?_⟩, ⟨g, x13.trans e, m, v, w', p⟩⟩
    have e' : σ.gpr .x2 = BitVec.ofNat 64 (8 * w) := by
      rw [← BitVec.sub_add_cancel (σ.gpr .x2) (BitVec.ofNat 64 (2 * n + 32)), e]
      rcases hn with rfl | rfl <;> rcases hw with rfl | rfl <;> decide
    show (σ.gpr .x2).toNat = _
    rw [e']
    rcases hn with rfl | rfl <;> rcases hw with rfl | rfl <;> decide
  have t : BitVec.ofNat 64 n = BitVec.twoPow 64 (if n = 16 then 4 else 5) := by rcases hn with rfl | rfl <;> decide
  rw [t] at h0
  rcases bic_zero h0 with e | e
  · exact fin (short n) (.inl rfl) (by rw [e, Nat.sub_self]; rfl)
  · refine fin (long n) (.inr rfl) (by rw [e, ← t]; rcases hn with rfl | rfl <;> decide)

theorem Chosen.pre {s : State} (h : Chosen σ n s) (hp : Thash4Pre shakeFam n σ) : Thash4Pre shakeFam n s := by
  have g : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4], s.gpr r = σ.gpr r := fun r hr => h.gpr r
    ((show ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4], r ≠ .x13 by decide) r hr)
    ((show ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4], r ≠ .x14 by decide) r hr)
  have x0 := g .x0 (by decide)
  have x1 := g .x1 (by decide)
  have x2 := g .x2 (by decide)
  have x3 := g .x3 (by decide)
  have x4 := g .x4 (by decide)
  obtain ⟨a, b, c, d, e, f, i, j, k, l, m, o, p, q, r⟩ := hp
  constructor <;> simp only [x0, x1, x2, x3, x4, h.sp, h.wr, h.rd] <;> with_reducible assumption

/-- What a run from after `pick` promises. -/
theorem Chosen.post {s t : State} (h : Chosen σ n s) (ht : Post n s t) : Post n σ t := by
  obtain ⟨⟨a, b, c⟩, o, f⟩ := ht
  have x0 := h.gpr .x0 (by decide) (by decide)
  have x1 := h.gpr .x1 (by decide) (by decide)
  have x2 := h.gpr .x2 (by decide) (by decide)
  have x3 := h.gpr .x3 (by decide) (by decide)
  have x4 := h.gpr .x4 (by decide) (by decide)
  refine ⟨⟨fun r hr => (a r hr).trans (h.gpr r ((show ∀ r ∈ preserved, r ≠ .x13 by decide) r hr)
    ((show ∀ r ∈ preserved, r ≠ .x14 by decide) r hr)), b.trans h.sp, fun r hr => by rw [c r hr, h.v]⟩, fun k hk => ?_, ?_⟩
  · have := o k hk
    simpa only [outAt, key, msg, x0, x1, x2, x3, h.mem] using this
  · simpa only [thash4Changes, outAt, x1, x3, x4, h.sp, h.mem] using f

theorem general_post (hp : Thash4Pre shakeFam n σ) (hn : n = 16 ∨ n = 32) (sha3 apple : Bool) :
    WP isa (Impl.SlhDsa.AArch64.Thash4.general n sha3 apple) σ (Post n σ) :=
  WP.mono (general_ok false hp (by omega) (by omega) sha3 apple) fun _ ⟨a, o, f⟩ => ⟨a, fun k hk => o k hk (.inl rfl), f⟩

theorem oneBlock_iff {sha3 apple two : Bool} (hn : n = 16 ∨ n = 24 ∨ n = 32)
    (h : Impl.SlhDsa.AArch64.Thash4.oneBlock n sha3 apple two = true) : sha3 = true ∧ apple = false ∧ two = false ∧ (n = 16 ∨ n = 32) := by
  simp only [Impl.SlhDsa.AArch64.Thash4.oneBlock, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, by omega⟩

theorem correct (two : Bool) (hp : Thash4Pre shakeFam n σ) (hn : n = 16 ∨ n = 24 ∨ n = 32) (sha3 apple : Bool) :
    WP isa (Impl.SlhDsa.AArch64.Thash4.thash4 n sha3 apple two) σ fun s' => abiPreserved σ s' ∧
      (∀ k < 4, two = false ∨ k < 2 → bytesAt s'.mem (outAt σ k) n = shakeFam.th (key σ n) (msg σ k) n) ∧
      Frame (thash4Changes n σ) σ.mem s'.mem := by
  unfold Impl.SlhDsa.AArch64.Thash4.thash4
  split
  · rename_i h
    obtain ⟨rfl, rfl, rfl, hn'⟩ := oneBlock_iff hn h
    suffices g : WP isa _ σ (Post n σ) from WP.mono g fun _ ⟨a, o, f⟩ => ⟨a, fun k hk _ => o k hk, f⟩
    refine WP.seq (WP.mono (pick_ok hp hn') fun s hs => WP.ite (M := isa) (b := s.gpr .x14 == 0) (eval_zero s .x14) (fun hb => ?_) fun _ => ?_)
    · obtain ⟨w, H, P⟩ := hs.block (by simpa using hb)
      exact code_ok H P
    · exact WP.mono (general_post (hs.pre hp) hn' true false) fun _ ht => hs.post ht
  · exact general_ok two hp (by omega) (by omega) sha3 apple

end VG.Proof.SlhDsa.AArch64.Thash4Block
