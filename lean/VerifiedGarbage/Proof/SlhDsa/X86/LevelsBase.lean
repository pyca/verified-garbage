module

public import VerifiedGarbage.Proof.MlKem.X86.Piece
public import VerifiedGarbage.Proof.Framework.X86.Wp
public import VerifiedGarbage.Impl.SlhDsa.X86.Layout
public import VerifiedGarbage.Spec.Sha3
public import VerifiedGarbage.Spec.SlhDsa
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.SseDword
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on x86 (32-bit), `levels`: pieces of code and bytes

Generic facts the proof of `levels` (`Impl/SlhDsa/X86/Tree.lean`) uses: a
block as two pieces (`Piece.append`), a piece proven for each value of a
public function of the entry state (`Piece.split`), rules for the
instruction forms `Proof/Framework/X86/Wp.lean` has none for, the bytes of a
doubleword store (`byte_write4`) and of a store after `bswap` (`bswap_byte`),
the mask of a comparison (`mask_eq`), and the word loops of the code: a copy
(`copy_ok`), and the XOR of a masked source into a destination
(`maskXor_ok`, `xorInto_ok`).
-/

-- separate module: generic lemmas (pieces, masks, bytes), rebuilt without the context's definitions.

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Levels

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece)
open VG.Spec.Sha3 (bytesAt)

/-! ## Pieces -/

theorem exec_block_append {l₁ l₂ : List Instr} {s s' : State} {t : List Leak}
    (h : Exec isa (.block (l₁ ++ l₂)) s t s') : Exec isa (.seq (.block l₁) (.block l₂)) s t s' := by
  rw [Exec.block_iff, execBlock_append] at h
  cases h₁ : execBlock isa l₁ s with
  | none => rw [h₁] at h; cases h
  | some q =>
    rw [h₁] at h
    simp only [Option.bind_some] at h
    cases h₂ : execBlock isa l₂ q.1 with
    | none => rw [h₂] at h; cases h
    | some r =>
      rw [h₂] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .seq (.block h₁) (.block h₂)

namespace Piece

variable {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop}

/-- A block, as its two parts. -/
theorem append {l₁ l₂ : List Instr} (h : Piece Pre Pub A B (.seq (.block l₁) (.block l₂))) :
    Piece Pre Pub A B (.block (l₁ ++ l₂)) where
  wp s₀ s h₀ ha := by
    obtain ⟨t, s', he, hb⟩ := h.wp s₀ s h₀ ha
    cases he with
    | seq e₁ e₂ => exact WP.block_append ⟨_, _, e₁, _, _, e₂, hb⟩
  ct s₀ s₀' h₀ h₀' hp := fun _ _ _ _ _ _ hP e₁ e₂ =>
    h.ct s₀ s₀' h₀ h₀' hp _ _ _ _ _ _ hP (exec_block_append e₁) (exec_block_append e₂)

/-- A piece proven for each value of a function of the entry state that is
the same in two runs. -/
theorem split {α : Sort _} {c : Prog isa} (f : State → α)
    (hf : ∀ s₀ s₀', Pre s₀ → Pre s₀' → Pub s₀ s₀' → f s₀ = f s₀')
    (h : ∀ a, Piece (fun s₀ => Pre s₀ ∧ f s₀ = a) Pub A B c) : Piece Pre Pub A B c where
  wp s₀ s h₀ ha := (h (f s₀)).wp s₀ s ⟨h₀, rfl⟩ ha
  ct s₀ s₀' h₀ h₀' hp := (h (f s₀)).ct s₀ s₀' ⟨h₀, rfl⟩ ⟨h₀', (hf _ _ h₀ h₀' hp).symm⟩ hp

/-- A block whose two parts the taint analysis checks, each from registers
that correctness determines from public data at its start. -/
theorem taint2 {l₁ l₂ : List Instr} (R₁ R₂ : List Reg) (M : State → State → Prop)
    (hw : ∀ s₀ s, Pre s₀ → A s₀ s → WP isa (.block l₁) s (fun s' => M s₀ s' ∧ WP isa (.block l₂) s' (B s₀)))
    (hR₁ : ∀ s₀ s₀' s s', Pre s₀ → Pre s₀' → Pub s₀ s₀' → A s₀ s → A s₀' s' → ∀ r ∈ R₁, s.gpr r = s'.gpr r)
    (hR₂ : ∀ s₀ s₀' s s', Pre s₀ → Pre s₀' → Pub s₀ s₀' → M s₀ s → M s₀' s' → ∀ r ∈ R₂, s.gpr r = s'.gpr r)
    (h₁ : ∃ hc, (VG.X86.taint.check (τr R₁) (.block l₁) hc).isSome = true)
    (h₂ : ∃ hc, (VG.X86.taint.check (τr R₂) (.block l₂) hc).isSome = true) :
    Piece Pre Pub A B (.block (l₁ ++ l₂)) := by
  obtain ⟨_, h₁⟩ := h₁
  obtain ⟨_, h₂⟩ := h₂
  exact append (Piece.seq (B := fun s₀ s => M s₀ s ∧ WP isa (.block l₂) s (B s₀))
    (Piece.taint R₁ hw hR₁ h₁)
    (Piece.taint R₂ (fun _ _ _ h => h.2) (fun s₀ s₀' s s' h₀ h₀' hp a a' => hR₂ s₀ s₀' s s' h₀ h₀' hp a.1 a'.1) h₂))

end Piece

/-- Running `f 0, …, f (K - 1)`, one instruction each. -/
theorem wp_rangeMap {f : Nat → Instr} {P : Nat → State → Prop} :
    ∀ (K : Nat) {s : State}, P 0 s → (∀ j < K, ∀ t, P j t → WP isa (.block [f j]) t (P (j + 1))) →
      WP isa (.block ((List.range K).map f)) s (P K)
  | 0, _, h0, _ => WP.block_nil h0
  | K + 1, _, h0, hs => by
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact WP.block_append (WP.mono (wp_rangeMap K h0 fun j hj => hs j (by omega_using [hj]))
      fun t ht => hs K (by omega_using []) t ht)

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_xori {d : Reg} {v : BitVec 32} (k : ∀ s', Upd s s' d (s.gpr d ^^^ v) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .xor d (.imm v) :: is)) s Q :=
  cons rfl (k _ (Upd.flags _ _ _ _ _ _))

/-- `sub d, [b + o]` -/
theorem wp_subm {d b : Reg} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hin : InRegions (s.rd ++ s.wr) (addr B o) 4)
    (k : ∀ s', Upd s s' d (s.gpr d - s.mem.readW (addr B o) 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.mem ⟨b, o⟩) :: is)) s Q :=
  cons (by simp [reduceExec, execAlu, readSrc_mem hb hin]; rfl) (k _ (Upd.flags _ _ _ _ _ _))

end

/-! ## Values -/

/-- The mask of `x = 0` for `x < 2³¹`: `-((x - 1) ≫ 31)`. -/
theorem mask_eq {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (0 : BitVec 32) - (x - 1) >>> 31 = if x = 0 then BitVec.allOnes 32 else 0 := by
  by_cases h : x = 0
  · subst h; decide
  · rw [ite_eq_right h]
    have h1 : 1 ≤ x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with e | e
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) h
      · exact e
    have hl := x.isLt
    have e : (x - 1).toNat = x.toNat - 1 := by
      rw [BitVec.toNat_sub, show (1 : BitVec 32).toNat = 1 from rfl]; omega_using [h1, hl]
    have : (x - 1) >>> 31 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow, show (0 : BitVec 32).toNat = 0 from rfl]
      exact Nat.div_eq_of_lt (by omega_using [hx])
    rw [this]; rfl

/-- A masked word: all of it, or nothing. -/
theorem and_mask (v : BitVec 32) (c : Prop) [Decidable c] :
    v &&& (if c then BitVec.allOnes 32 else 0) = if c then v else 0 := by
  split
  · exact BitVec.and_allOnes
  · exact BitVec.and_zero

/-- Byte `j` of a 32-bit value after `bswap`: byte `j` of `v` big-endian. -/
theorem bswap_byte (v : BitVec 32) {j : Nat} (hj : j < 4) :
    (bswap v).extractLsb' (8 * j) 8 = BitVec.ofNat 8 (v.toNat / 256 ^ (3 - j)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h256 : ∀ k, (256 : Nat) ^ k = 2 ^ (8 * k) := fun k => by rw [Nat.pow_mul]
  rw [h256]
  unfold bswap
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    Nat.testBit_div_two_pow, BitVec.testBit_toNat, Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    decide_true, Bool.true_and, ↓reduceIte]

theorem extractLsb'_xor (a b : BitVec 32) (i : Nat) :
    (a ^^^ b).extractLsb' (8 * i) 8 = a.extractLsb' (8 * i) 8 ^^^ b.extractLsb' (8 * i) 8 := by
  ext j hj
  simp [BitVec.getElem_extractLsb']

/-! ## Bytes -/

theorem add_add (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- A byte after a doubleword store at `p + o`. -/
theorem byte_write4 (m : Mem) (p : Addr) {o q : Nat} (ho : o + 4 ≤ 2 ^ 64) (hq : q < 2 ^ 64) (v : BitVec 32) :
    (m.writeW (p + BitVec.ofNat 64 o) v) (p + BitVec.ofNat 64 q) =
      if o ≤ q ∧ q < o + 4 then v.extractLsb' (8 * (q - o)) 8 else m (p + BitVec.ofNat 64 q) := by
  split
  · rename_i h
    rw [show p + BitVec.ofNat 64 q = p + BitVec.ofNat 64 o + BitVec.ofNat 64 (q - o) by
        rw [add_add, show o + (q - o) = q by omega_using [h]],
      VG.X86.writeW_byte _ _ _ (by omega_using [h]) (by decide)]
  · rename_i h
    refine VG.X86.writeW_byte_off _ _ _ _ ?_
    rw [Offset.sub_toNat' _ (by omega_using [ho]) hq]
    split <;> rename_i hs <;> omega_using [h, hs, ho, hq]

/-- A doubleword, from its bytes. -/
theorem readW_bytes (m : Mem) (p : Addr) (o : Nat) {j : Nat} (hj : j < 4) :
    (m.readW (p + BitVec.ofNat 64 o) 32).extractLsb' (8 * j) 8 = m (p + BitVec.ofNat 64 (o + j)) := by
  rw [VG.X86.byte_readW _ _ (by omega_using [hj]), add_add]

/-- Byte `i` of `bytesAt`. -/
theorem getD_bytesAt (m : Mem) (a : Addr) {L i : Nat} (hi : i < L) :
    (bytesAt m a L).getD i 0 = m (a + BitVec.ofNat 64 i) := by
  simp [bytesAt, List.getD_eq_getElem?_getD, hi]

/-- The `L` bytes at `a` are `l` if each is. -/
theorem bytesAt_eq {m : Mem} {a : Addr} {L : Nat} {l : List Byte} (hl : l.length = L)
    (h : ∀ i < L, m (a + BitVec.ofNat 64 i) = l.getD i 0) : bytesAt m a L = l :=
  Proof.SlhDsa.ext_getD (by simp [bytesAt, hl]) fun i hi => by
    simp only [bytesAt, List.length_map, List.length_range] at hi
    rw [getD_bytesAt _ _ hi, h i hi]

theorem bytesAt_congr {m m' : Mem} {a : Addr} {L : Nat}
    (h : ∀ i < L, m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) : bytesAt m a L = bytesAt m' a L :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem bytesAt_add (m : Mem) (a : Addr) (x y : Nat) :
    bytesAt m a (x + y) = bytesAt m a x ++ bytesAt m (a + BitVec.ofNat 64 x) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem length_bytesAt (m : Mem) (a : Addr) (L : Nat) : (bytesAt m a L).length = L := by
  simp [bytesAt]

/-- An access within an access within a region. -/
theorem contains_sub {r : Region} {a : Addr} {m k n : Nat} (h : r.Contains a m) (hk : k + n ≤ m) :
    r.Contains (a + BitVec.ofNat 64 k) n := by
  simp only [Region.Contains] at h ⊢
  rw [Offset.add_sub_comm, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (a - r.base).isLt
  rcases Nat.lt_or_ge ((a - r.base).toNat + k % 2 ^ 64) (2 ^ 64) with e | e
  · rw [Nat.mod_eq_of_lt e]; omega_using [h, hk, Nat.mod_le k (2 ^ 64)]
  · rw [Nat.mod_eq_sub_mod e, Nat.mod_eq_of_lt (by omega_using [this, Nat.mod_lt k (show 0 < 2 ^ 64 by decide)])]
    omega_using [h, hk, Nat.mod_le k (2 ^ 64)]

/-- A prefix of an access within a region. -/
theorem contains_prefix {r : Region} {a : Addr} {m n : Nat} (h : r.Contains a m) (hn : n ≤ m) :
    r.Contains a n := by
  simp only [Region.Contains] at h ⊢; omega_using [h, hn]

/-- The 32-bit pointer `X` plus `d`, as a 64-bit address. -/
theorem addr_of {X : BitVec 32} {d : Nat} (h : X.toNat + d < 2 ^ 32) :
    addr X d = X.setWidth 64 + BitVec.ofNat 64 d := addr_eq h

/-! ## Word loops -/

/-- `w` doublewords copied from `[sr + d₁]` to `[t + d₂]` through `eax`, the
two ranges apart. -/
theorem copy_ok {t sr : Reg} (ht : t ≠ .eax) (hsr : sr ≠ .eax) {T Sr : BitVec 32} {d₁ d₂ : Nat} :
    ∀ (w : Nat) (s : State), s.gpr t = T → s.gpr sr = Sr →
      T.toNat + d₂ + 4 * w ≤ 2 ^ 32 → Sr.toNat + d₁ + 4 * w ≤ 2 ^ 32 →
      (∃ r ∈ s.rd ++ s.wr, r.Contains (Sr.setWidth 64 + BitVec.ofNat 64 d₁) (4 * w)) →
      (∃ r ∈ s.wr, r.Contains (T.setWidth 64 + BitVec.ofNat 64 d₂) (4 * w)) →
      Region.Disjoint ⟨Sr.setWidth 64 + BitVec.ofNat 64 d₁, 4 * w⟩ ⟨T.setWidth 64 + BitVec.ofNat 64 d₂, 4 * w⟩ →
      WP isa (.block (Impl.SlhDsa.X86.copyWords t d₂ sr d₁ w)) s (fun s' =>
        (∀ g, g ≠ .eax → s'.gpr g = s.gpr g) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
        (∀ i < 4 * w, s'.mem (T.setWidth 64 + BitVec.ofNat 64 d₂ + BitVec.ofNat 64 i) =
          s.mem (Sr.setWidth 64 + BitVec.ofNat 64 d₁ + BitVec.ofNat 64 i)) ∧
        Frame [⟨T.setWidth 64 + BitVec.ofNat 64 d₂, 4 * w⟩] s.mem s'.mem) := by
  intro w
  induction w with
  | zero =>
    intro s _ _ _ _ _ _ _
    exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, fun i hi => absurd hi (by omega_using []), Frame.refl _ _⟩
  | succ w ih =>
    intro s h₁ h₂ hT hS ⟨rs, hrs, hcs⟩ ⟨rt, hrt, hct⟩ hd
    have e : Impl.SlhDsa.X86.copyWords t d₂ sr d₁ (w + 1) = Impl.SlhDsa.X86.copyWords t d₂ sr d₁ w ++
        ([.mov .eax (.mem (Impl.MlKem.X86.at_ sr (d₁ + 4 * w))), .store (Impl.MlKem.X86.at_ t (d₂ + 4 * w)) .eax] :
          List Instr) := by
      simp [Impl.SlhDsa.X86.copyWords, List.range_succ, List.flatMap_append]
    rw [e]
    refine WP.block_append (WP.mono (ih s h₁ h₂ (by omega_using [hT]) (by omega_using [hS])
      ⟨rs, hrs, contains_prefix hcs (by omega_using [])⟩
      ⟨rt, hrt, contains_prefix hct (by omega_using [])⟩
      (hd.sub_left (Region.sub_prefix (by omega_using [])) |>.sub_right (Region.sub_prefix (by omega_using []))))
      fun s₁ ⟨g₁, r₁, w₁, c₁, f₁⟩ => ?_)
    have aS : addr Sr (d₁ + 4 * w) = Sr.setWidth 64 + BitVec.ofNat 64 d₁ + BitVec.ofNat 64 (4 * w) := by
      rw [addr_of (by omega_using [hS]), add_add]
    have aT : addr T (d₂ + 4 * w) = T.setWidth 64 + BitVec.ofNat 64 d₂ + BitVec.ofNat 64 (4 * w) := by
      rw [addr_of (by omega_using [hT]), add_add]
    refine wp_ldm (b := sr) (B := Sr) (o := d₁ + 4 * w) (by rw [g₁ _ hsr, h₂])
      (by rw [r₁, w₁, aS]; exact ⟨rs, hrs, contains_sub hcs (by omega_using [])⟩) fun s₂ u₂ => ?_
    refine wp_stm (b := t) (B := T) (o := d₂ + 4 * w) (by rw [u₂.other _ ht, g₁ _ ht, h₁])
      (by rw [u₂.wr, w₁, aT]; exact ⟨rt, hrt, contains_sub hct (by omega_using [])⟩) fun s₃ u₃ => WP.block_nil ?_
    have hsrc : ∀ i < 4 * (w + 1), s₁.mem (Sr.setWidth 64 + BitVec.ofNat 64 d₁ + BitVec.ofNat 64 i) =
        s.mem (Sr.setWidth 64 + BitVec.ofNat 64 d₁ + BitVec.ofNat 64 i) := fun i hi =>
      Frame.bytes (R := ⟨Sr.setWidth 64 + BitVec.ofNat 64 d₁, 4 * (w + 1)⟩) f₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hd.sub_right (Region.sub_prefix (by omega_using []))) (show 4 * (w + 1) ≤ 2 ^ 64 by omega_using [hS]) hi
    refine ⟨fun g hg => by rw [u₃.gpr, u₂.other _ hg, g₁ _ hg], by rw [u₃.rd, u₂.rd, r₁],
      by rw [u₃.wr, u₂.wr, w₁], fun i hi => ?_, ?_⟩
    · rw [u₃.mem, u₂.mem, u₂.gpr, aT, aS, byte_write4 _ _ (by omega_using [hT]) (by omega_using [hT, hi])]
      split
      · rename_i h
        rw [readW_bytes _ _ _ (by omega_using [h]), show 4 * w + (i - 4 * w) = i by omega_using [h], hsrc i hi]
      · rename_i h
        rw [c₁ i (by omega_using [h, hi])]
    · rw [u₃.mem, u₂.mem]
      have hsub : Frame [⟨T.setWidth 64 + BitVec.ofNat 64 d₂, 4 * (w + 1)⟩] s.mem s₁.mem := Frame.sub f₁ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_using [])⟩
      rw [aT]
      exact hsub.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using []) (by omega_using [hT]))

/-- The masked XOR of `W` doublewords (`scanBody`'s last part): the `4W`
bytes at `ebx + o` XORed with those at `edx` if the mask in `ecx` is all
ones (`c`), and kept if it is zero. -/
theorem maskXor_ok {c : Prop} [Decidable c] {Nd Sb : BitVec 32} {o : Nat} :
    ∀ (W : Nat) (s : State), s.gpr .edx = Nd → s.gpr .ebx = Sb → s.gpr .ecx = (if c then BitVec.allOnes 32 else 0) →
      Nd.toNat + 4 * W ≤ 2 ^ 32 → Sb.toNat + o + 4 * W ≤ 2 ^ 32 →
      (∃ r ∈ s.rd ++ s.wr, r.Contains (Nd.setWidth 64) (4 * W)) →
      (∃ r ∈ s.wr, r.Contains (Sb.setWidth 64 + BitVec.ofNat 64 o) (4 * W)) →
      Region.Disjoint ⟨Nd.setWidth 64, 4 * W⟩ ⟨Sb.setWidth 64 + BitVec.ofNat 64 o, 4 * W⟩ →
      WP isa (.block ((List.range W).flatMap fun w =>
          [.mov .eax (.mem (Impl.MlKem.X86.at_ .edx (4 * w))), .alu .and .eax (.reg .ecx),
            .alu .xor .eax (.mem (Impl.MlKem.X86.at_ .ebx (o + 4 * w))), .store (Impl.MlKem.X86.at_ .ebx (o + 4 * w)) .eax]))
        s (fun s' => (∀ g, g ≠ .eax → s'.gpr g = s.gpr g) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
          (∀ j < 4 * W, s'.mem (Sb.setWidth 64 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
            (if c then s.mem (Nd.setWidth 64 + BitVec.ofNat 64 j) else 0) ^^^
              s.mem (Sb.setWidth 64 + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) ∧
          Frame [⟨Sb.setWidth 64 + BitVec.ofNat 64 o, 4 * W⟩] s.mem s'.mem) := by
  intro W
  induction W with
  | zero =>
    intro s _ _ _ _ _ _ _ _
    exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, fun j hj => absurd hj (by omega_using []), Frame.refl _ _⟩
  | succ W ih =>
    intro s h₁ h₂ h₃ hN hS ⟨rs, hrs, hcs⟩ ⟨rt, hrt, hct⟩ hd
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih s h₁ h₂ h₃ (by omega_using [hN]) (by omega_using [hS])
      ⟨rs, hrs, contains_prefix hcs (by omega_using [])⟩ ⟨rt, hrt, contains_prefix hct (by omega_using [])⟩
      (hd.sub_left (Region.sub_prefix (by omega_using [])) |>.sub_right (Region.sub_prefix (by omega_using []))))
      fun s₁ ⟨g₁, r₁, w₁, c₁, f₁⟩ => ?_)
    have aN : addr Nd (4 * W) = Nd.setWidth 64 + BitVec.ofNat 64 (4 * W) := addr_of (by omega_using [hN])
    have aS : addr Sb (o + 4 * W) = Sb.setWidth 64 + BitVec.ofNat 64 o + BitVec.ofNat 64 (4 * W) := by
      rw [addr_of (by omega_using [hS]), add_add]
    refine wp_ldm (b := .edx) (B := Nd) (o := 4 * W) (by rw [g₁ _ (by decide), h₁])
      (by rw [r₁, w₁, aN]; exact ⟨rs, hrs, contains_sub hcs (by omega_using [])⟩) fun s₂ u₂ => ?_
    refine wp_and fun s₃ u₃ => ?_
    refine wp_xorm (b := .ebx) (B := Sb) (o := o + 4 * W)
      (by rw [u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by decide), h₂])
      (by
        rw [u₃.rd, u₃.wr, u₂.rd, u₂.wr, r₁, w₁, aS]
        exact ⟨rt, List.mem_append_right _ hrt, contains_sub hct (by omega_using [])⟩) fun s₄ u₄ => ?_
    refine wp_stm (b := .ebx) (B := Sb) (o := o + 4 * W)
      (by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by decide), h₂])
      (by rw [u₄.wr, u₃.wr, u₂.wr, w₁, aS]; exact ⟨rt, hrt, contains_sub hct (by omega_using [])⟩)
      fun s₅ u₅ => WP.block_nil ?_
    have hm : s₄.mem = s₁.mem := by rw [u₄.mem, u₃.mem, u₂.mem]
    have hecx : s₂.gpr .ecx = (if c then BitVec.allOnes 32 else 0) := by
      rw [u₂.other _ (by decide), g₁ _ (by decide), h₃]
    have hnd : ∀ j < 4 * (W + 1), s₁.mem (Nd.setWidth 64 + BitVec.ofNat 64 j) = s.mem (Nd.setWidth 64 + BitVec.ofNat 64 j) :=
      fun j hj => Frame.bytes (R := ⟨Nd.setWidth 64, 4 * (W + 1)⟩) f₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hd.sub_right (Region.sub_prefix (by omega_using []))) (show 4 * (W + 1) ≤ 2 ^ 64 by omega_using [hN]) hj
    have hau : ∀ j, 4 * W ≤ j → j < 4 * (W + 1) →
        s₁.mem (Sb.setWidth 64 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
          s.mem (Sb.setWidth 64 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
      intro j h1 h2
      refine f₁ _ fun r hr hc => ?_
      simp only [List.mem_singleton] at hr; subst hr
      simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt (by omega_using [hS, h2])] at hc
      omega_using [hc, h1]
    refine ⟨fun g hg => by rw [u₅.gpr, u₄.other _ hg, u₃.other _ hg, u₂.other _ hg, g₁ _ hg],
      by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, r₁], by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, w₁], fun j hj => ?_, ?_⟩
    · rw [u₅.mem, hm, aS, byte_write4 _ _ (by omega_using [hS]) (by omega_using [hS, hj])]
      split
      · rename_i h
        have hm3 : s₃.mem = s₁.mem := by rw [u₃.mem, u₂.mem]
        have e1 : 4 * W + (j - 4 * W) = j := by omega_using [h]
        rw [u₄.gpr, u₃.gpr, u₂.gpr, hecx, and_mask, extractLsb'_xor, hm3, aS, readW_bytes _ _ _ (by omega_using [h]), e1,
          hau j h.1 h.2]
        by_cases hc : c
        · rw [ite_eq_left hc, ite_eq_left hc, aN, readW_bytes _ _ _ (by omega_using [h]), e1, hnd j hj]
        · rw [ite_eq_right hc, ite_eq_right hc]; simp
      · rename_i h
        rw [c₁ j (by omega_using [h, hj])]
    · rw [u₅.mem, hm]
      have hsub : Frame [⟨Sb.setWidth 64 + BitVec.ofNat 64 o, 4 * (W + 1)⟩] s.mem s₁.mem := Frame.sub f₁ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_using [])⟩
      rw [aS]
      exact hsub.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using []) (by omega_using [hS]))

/-- The XOR of `W` doublewords at `ebx + o` into those at `edx` (`toPath`). -/
theorem xorInto_ok {Au Sb : BitVec 32} {o : Nat} :
    ∀ (W : Nat) (s : State), s.gpr .edx = Au → s.gpr .ebx = Sb →
      Au.toNat + 4 * W ≤ 2 ^ 32 → Sb.toNat + o + 4 * W ≤ 2 ^ 32 →
      (∃ r ∈ s.wr, r.Contains (Au.setWidth 64) (4 * W)) →
      (∃ r ∈ s.rd ++ s.wr, r.Contains (Sb.setWidth 64 + BitVec.ofNat 64 o) (4 * W)) →
      Region.Disjoint ⟨Au.setWidth 64, 4 * W⟩ ⟨Sb.setWidth 64 + BitVec.ofNat 64 o, 4 * W⟩ →
      WP isa (.block ((List.range W).flatMap fun w =>
          [.mov .eax (.mem (Impl.MlKem.X86.at_ .ebx (o + 4 * w))), .alu .xor .eax (.mem (Impl.MlKem.X86.at_ .edx (4 * w))),
            .store (Impl.MlKem.X86.at_ .edx (4 * w)) .eax]))
        s (fun s' => (∀ g, g ≠ .eax → s'.gpr g = s.gpr g) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
          (∀ j < 4 * W, s'.mem (Au.setWidth 64 + BitVec.ofNat 64 j) =
            s.mem (Sb.setWidth 64 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ^^^ s.mem (Au.setWidth 64 + BitVec.ofNat 64 j)) ∧
          Frame [⟨Au.setWidth 64, 4 * W⟩] s.mem s'.mem) := by
  intro W
  induction W with
  | zero =>
    intro s _ _ _ _ _ _ _
    exact WP.block_nil ⟨fun _ _ => rfl, rfl, rfl, fun j hj => absurd hj (by omega_using []), Frame.refl _ _⟩
  | succ W ih =>
    intro s h₁ h₂ hA hS ⟨rt, hrt, hct⟩ ⟨rs, hrs, hcs⟩ hd
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (ih s h₁ h₂ (by omega_using [hA]) (by omega_using [hS])
      ⟨rt, hrt, contains_prefix hct (by omega_using [])⟩ ⟨rs, hrs, contains_prefix hcs (by omega_using [])⟩
      (hd.sub_left (Region.sub_prefix (by omega_using [])) |>.sub_right (Region.sub_prefix (by omega_using []))))
      fun s₁ ⟨g₁, r₁, w₁, c₁, f₁⟩ => ?_)
    have aA : addr Au (4 * W) = Au.setWidth 64 + BitVec.ofNat 64 (4 * W) := addr_of (by omega_using [hA])
    have aS : addr Sb (o + 4 * W) = Sb.setWidth 64 + BitVec.ofNat 64 o + BitVec.ofNat 64 (4 * W) := by
      rw [addr_of (by omega_using [hS]), add_add]
    refine wp_ldm (b := .ebx) (B := Sb) (o := o + 4 * W) (by rw [g₁ _ (by decide), h₂])
      (by rw [r₁, w₁, aS]; exact ⟨rs, hrs, contains_sub hcs (by omega_using [])⟩) fun s₂ u₂ => ?_
    refine wp_xorm (b := .edx) (B := Au) (o := 4 * W) (by rw [u₂.other _ (by decide), g₁ _ (by decide), h₁])
      (by
        rw [u₂.rd, u₂.wr, r₁, w₁, aA]
        exact ⟨rt, List.mem_append_right _ hrt, contains_sub hct (by omega_using [])⟩) fun s₃ u₃ => ?_
    refine wp_stm (b := .edx) (B := Au) (o := 4 * W)
      (by rw [u₃.other _ (by decide), u₂.other _ (by decide), g₁ _ (by decide), h₁])
      (by rw [u₃.wr, u₂.wr, w₁, aA]; exact ⟨rt, hrt, contains_sub hct (by omega_using [])⟩)
      fun s₄ u₄ => WP.block_nil ?_
    have hm : s₃.mem = s₁.mem := by rw [u₃.mem, u₂.mem]
    have hsrc : ∀ j < 4 * (W + 1), s₁.mem (Sb.setWidth 64 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        s.mem (Sb.setWidth 64 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
      fun j hj => Frame.bytes (R := ⟨Sb.setWidth 64 + BitVec.ofNat 64 o, 4 * (W + 1)⟩) f₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hd.symm.sub_right (Region.sub_prefix (by omega_using []))) (show 4 * (W + 1) ≤ 2 ^ 64 by omega_using [hS]) hj
    have hau : ∀ j, 4 * W ≤ j → j < 4 * (W + 1) →
        s₁.mem (Au.setWidth 64 + BitVec.ofNat 64 j) = s.mem (Au.setWidth 64 + BitVec.ofNat 64 j) := by
      intro j h1 h2
      refine f₁ _ fun r hr hc => ?_
      simp only [List.mem_singleton] at hr; subst hr
      simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt (by omega_using [hA, h2])] at hc
      omega_using [hc, h1]
    refine ⟨fun g hg => by rw [u₄.gpr, u₃.other _ hg, u₂.other _ hg, g₁ _ hg],
      by rw [u₄.rd, u₃.rd, u₂.rd, r₁], by rw [u₄.wr, u₃.wr, u₂.wr, w₁], fun j hj => ?_, ?_⟩
    · rw [u₄.mem, hm, aA, byte_write4 _ _ (by omega_using [hA]) (by omega_using [hA, hj])]
      split
      · rename_i h
        have e1 : 4 * W + (j - 4 * W) = j := by omega_using [h]
        rw [u₃.gpr, u₂.gpr, u₂.mem, extractLsb'_xor, aS, aA, readW_bytes _ _ _ (by omega_using [h]),
          readW_bytes _ _ _ (by omega_using [h]), e1, hsrc j hj, hau j h.1 h.2]
      · rename_i h
        rw [c₁ j (by omega_using [h, hj])]
    · rw [u₄.mem, hm]
      have hsub : Frame [⟨Au.setWidth 64, 4 * (W + 1)⟩] s.mem s₁.mem := Frame.sub f₁ fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by omega_using [])⟩
      rw [aA]
      exact hsub.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using []) (by omega_using [hA]))

end VG.Proof.SlhDsa.X86.Levels
