module

public import VerifiedGarbage.Proof.MlDsa.SmallContract
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlDsa.Pack.Bits
import VerifiedGarbage.Proof.MlDsa.Arith.Zq
import VerifiedGarbage.Proof.Mont.Read
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.Mem

/-!
# ML-DSA: the arithmetic of the products by a challenge without the NTT

What the proofs of `vg_mldsa_windows` and `vg_mldsa_small_table{2,4}` need on
every target: the offsets of the windows, eight coefficients spread to the bytes
of a 64-bit register, and the bytes of the table.
-/

@[expose] public section

namespace VG.Proof.MlDsa.SmallBits

open VG VG.Proof.MlDsa.Arith
open VG.Spec.MlDsa (q)
open VG.Proof.MlKem (digits)

theorem ifp {α : Sort _} {p : Prop} [Decidable p] (h : p) (a b : α) : (if p then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)
theorem ifn {α : Sort _} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) : (if p then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

/-- Byte `k` of a write. -/
theorem writeW_byte (m : Mem) (a : Addr) (v : BitVec 64) {k : Nat} (h : k < 8) : (m.writeW a v) (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  have e : (a + BitVec.ofNat 64 k - a).toNat = k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega_using [h]
  simp only [Mem.writeW, Mem.write, e, show k < 64 / 8 from h, ite_true]
  exact congrArg (BitVec.extractLsb' _ _) (BitVec.setWidth_eq v)

/-- A byte outside a write. -/
theorem writeW_byte_off (m : Mem) (a : Addr) (v : BitVec 64) (x : Addr) (h : 8 ≤ (x - a).toNat) : (m.writeW a v) x = m x := by
  simp only [Mem.writeW, Mem.write, show ¬ (x - a).toNat < 64 / 8 by omega_using [h], ite_false]

theorem ofs_mono (c : Nat → Nat) (n : Nat) : ∀ k, (winOffs c n).length ≤ (winOffs c (n + k)).length
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (ofs_mono c n k) (by rw [← Nat.add_assoc, winOffs, List.length_append]; exact Nat.le_add_right _ _)

theorem ofs_skip (c : Nat → Nat) (n : Nat) : ∀ k, (∀ i, n ≤ i → i < n + k → c i = 0) → winOffs c (n + k) = winOffs c n
  | 0, _ => rfl
  | k + 1, h => by
    rw [← Nat.add_assoc, winOffs, ifp (h (n + k) (Nat.le_add_right _ _) (Nat.lt_succ_self _)), List.append_nil]
    exact ofs_skip c n k fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2)

/-- Clearing the lowest bit. -/
theorem clear_low {x : BitVec 64} (hx : x ≠ 0) {i : Nat} (hi : i < 64) :
    (x &&& (x + BitVec.ofInt 64 (-1))).getLsbD i = (x.getLsbD i && decide (i ≠ x.ctz.toNat)) := by
  have h1 := BitVec.getLsbD_true_ctz_of_ne_zero hx
  have h0 : ∀ j < x.ctz.toNat, x.getLsbD j = false := fun j hj => BitVec.getLsbD_false_of_lt_ctz hj
  generalize x.ctz.toNat = t at h0 h1 ⊢
  have hm : x.toNat % 2 ^ t = 0 := Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases h : j < t
    · rw [decide_eq_true h, Bool.true_and, BitVec.testBit_toNat, h0 j h]
    · rw [decide_eq_false h, Bool.false_and]
  have hd : x.toNat / 2 ^ t % 2 = 1 := by
    have := h1
    rwa [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at this
  have hp := Nat.two_pow_pos t
  have e : x.toNat = 2 ^ t * (2 * (x.toNat / 2 ^ t / 2) + 1) + 0 := by
    have a := Nat.div_add_mod x.toNat (2 ^ t)
    have b := Nat.div_add_mod (x.toNat / 2 ^ t) 2
    rw [hd] at b; rw [b, ← hm, a]
  generalize x.toNat / 2 ^ t / 2 = y at e
  have e' : (x + BitVec.ofInt 64 (-1)).toNat = 2 ^ t * (2 * y) + (2 ^ t - 1) := by
    have hl := x.isLt
    rw [BitVec.toNat_add, show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 from rfl]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_zero] at e
    generalize 2 ^ t * (2 * y) = u at e ⊢
    omega_using [e, hl, hp]
  rw [← BitVec.testBit_toNat, BitVec.toNat_and, Nat.testBit_and, e', Nat.testBit_two_pow_mul_add _ (Nat.sub_lt hp Nat.one_pos), ← BitVec.testBit_toNat, e,
    Nat.testBit_two_pow_mul_add _ hp]
  by_cases h : i < t
  · rw [ifp h, ifp h, Nat.zero_testBit, Bool.false_and, Bool.false_and]
  · rw [ifn h, ifn h]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt h) with rfl | h
    · rw [Nat.sub_self, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_mod_right, decide_eq_false (fun h : t ≠ t => h rfl), Bool.and_false]; exact Bool.and_false _
    · obtain ⟨k, hk⟩ : ∃ k, i - t = k + 1 := ⟨i - t - 1, by omega_using [h]⟩
      rw [hk, Nat.testBit_succ, Nat.testBit_succ, show (2 * y + 1) / 2 = y by omega_using [], show 2 * y / 2 = y by omega_using [], Bool.and_self,
        decide_eq_true (Nat.ne_of_gt h), Bool.and_true]

/-- What the code computes of a coefficient: the offset, and by how much `rsi` moves. -/
theorem off_val {x : BitVec 32} (hx : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = q - 1) {i : Nat} (hi : i < 256) :
    ((x.setWidth 64 >>> 14 &&& 256) + BitVec.ofNat 64 (256 - i)).toNat = 256 - i + (if x.toNat = 1 ∨ x.toNat = 0 then 0 else 256) ∧
    (x.setWidth 64 + 0xffffffff) >>> 30 &&& 4 = if x.toNat = 0 then 0 else 4 := by
  have e : x = 0 ∨ x = 1 ∨ x = 8380416 := by
    rcases hx with h | h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
    · exact .inr (.inr (BitVec.eq_of_toNat_eq h))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases e with rfl | rfl | rfl
  · refine ⟨?_, by decide⟩
    rw [show (BitVec.setWidth 64 (0 : BitVec 32) >>> 14 &&& 256).toNat = 0 by decide, ifp (by decide)]; omega_using [hi]
  · refine ⟨?_, by decide⟩
    rw [show (BitVec.setWidth 64 (1 : BitVec 32) >>> 14 &&& 256).toNat = 0 by decide, ifp (by decide)]; omega_using [hi]
  · refine ⟨?_, by decide⟩
    rw [show (BitVec.setWidth 64 (8380416 : BitVec 32) >>> 14 &&& 256).toNat = 256 by decide, ifn (by decide)]; omega_using [hi]

theorem coeffAt_zero (p : Addr) (i : Nat) : coeffAt (fun _ => 0) p i = 0 := by
  simp only [coeffAt, Mem.readW, Mem.read]; decide

theorem winOffs_zero : ∀ n, winOffs (fun _ => 0) n = []
  | 0 => rfl
  | n + 1 => by rw [winOffs, winOffs_zero n]; rfl

/-- Bits `i` of `r` with `p i` are bits `f i` of `x`, the others 0. -/
def Bits (p : Nat → Bool) (f : Nat → Nat) (r x : BitVec 64) : Prop := ∀ i < 64, r.getLsbD i = (p i && x.getLsbD (f i))

/-- What `spr n` does to the bits. -/
def sprOk (n : Nat) (M : BitVec 64) (p p' : Nat → Bool) (f f' : Nat → Nat) : Bool := (List.range 64).all fun i =>
  let a := p i; let b := decide (n ≤ i) && p (i - n)
  if M.getLsbD i then (a && !b && p' i && f' i == f i) || (!a && b && p' i && f' i == f (i - n)) || (!a && !b && !p' i) else !p' i

theorem spr_bits {n : Nat} {M r x : BitVec 64} {p p' : Nat → Bool} {f f' : Nat → Nat} (h : Bits p f r x) (hc : sprOk n M p p' f f' = true) :
    Bits p' f' ((r ||| r <<< n) &&& M) x := fun i hi => by
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, h i hi, decide_eq_true hi, Bool.true_and]
  have hs : (!decide (i < n) && r.getLsbD (i - n)) = (decide (n ≤ i) && p (i - n) && x.getLsbD (f (i - n))) := by
    rw [h (i - n) (by omega_using [hi]), Bool.and_assoc]
    by_cases e : i < n <;> simp [e, Nat.not_le.mpr, Nat.le_of_not_lt]
  rw [hs]
  dsimp only at hc
  generalize (decide (n ≤ i) && p (i - n)) = b at hc ⊢
  cases hM : M.getLsbD i <;> cases ha : p i <;> cases b <;> cases hp : p' i <;> simp_all

/-- `d` bits from each `W`, of `x`'s bits in order. -/
abbrev fp (d W : Nat) (i : Nat) : Bool := decide (i % W < d * W / 8)
@[inherit_doc fp] abbrev ff (d W : Nat) (i : Nat) : Nat := d * W / 8 * (i / W) + i % W

/-- The bytes of a register with such bits. -/
theorem fp_byte {d : Nat} (hd : d ≤ 8) {r x : BitVec 64} (h : Bits (fp d 8) (ff d 8) r x) {k : Nat} (hk : k < 8) :
    (r.extractLsb' (8 * k) 8).toNat = x.toNat / 2 ^ (d * k) % 2 ^ d := by
  have : r.extractLsb' (8 * k) 8 = (x.extractLsb' (d * k) d).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', h _ (by omega_using [hk, hi]), BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', decide_eq_true hi]
    simp only [fp, ff, Bool.true_and, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_div_cancel _ (show 0 < 8 by decide), Nat.mul_add_div (show 0 < 8 by decide),
      Nat.div_eq_of_lt hi, Nat.add_zero]
  rw [this, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos d)) (Nat.pow_le_pow_right (by decide) hd))

theorem byte_toNat (x : BitVec 64) (k : Nat) : (x.extractLsb' (8 * k) 8).toNat = x.toNat / 2 ^ (8 * k) % 256 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- A number from its bytes. -/
theorem bytes8 {X : Nat} (hX : X < 2 ^ 64) : ∃ a : Nat → Nat, (∀ k < 8, X / 2 ^ (8 * k) % 256 = a k) ∧ X = a 0 + 256 * (a 1 + 256 * (a 2 + 256 * (a 3 + 256 *
    (a 4 + 256 * (a 5 + 256 * (a 6 + 256 * a 7)))))) :=
  ⟨fun k => X / 2 ^ (8 * k) % 256, fun _ _ => rfl, by simp only [Nat.reduceMul, Nat.reducePow]; omega_using [hX]⟩

theorem of_bytes {a : Nat → Nat} (h : ∀ k < 8, a k < 256) : ∀ k < 8, (a 0 + 256 * (a 1 + 256 * (a 2 + 256 * (a 3 + 256 *
    (a 4 + 256 * (a 5 + 256 * (a 6 + 256 * a 7))))))) / 2 ^ (8 * k) % 256 = a k := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  intro k hk
  rcases (by omega_using [hk] : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals omega_using [h0, h1, h2, h3, h4, h5, h6, h7]

/-- `c` in every byte. -/
abbrev rep (c : Nat) : Nat := c + 256 * (c + 256 * (c + 256 * (c + 256 * (c + 256 * (c + 256 * (c + 256 * c))))))

theorem add_bytes {x C : BitVec 64} {c : Nat} (hC : C.toNat = rep c) (h : ∀ k < 8, (x.extractLsb' (8 * k) 8).toNat + c < 256) :
    ∀ k < 8, ((x + C).extractLsb' (8 * k) 8).toNat = (x.extractLsb' (8 * k) 8).toNat + c := fun k hk => by
  unfold rep at hC
  obtain ⟨a, ha, hX⟩ := bytes8 x.isLt
  have h' : ∀ k < 8, a k + c < 256 := fun k hk => by rw [← ha k hk, ← byte_toNat]; exact h k hk
  rw [byte_toNat, byte_toNat, ha k hk, BitVec.toNat_add, hC, hX]
  refine Eq.trans ?_ (of_bytes h' k hk)
  have h0 := h' 0 (by decide); have h1 := h' 1 (by decide); have h2 := h' 2 (by decide); have h3 := h' 3 (by decide)
  have h4 := h' 4 (by decide); have h5 := h' 5 (by decide); have h6 := h' 6 (by decide); have h7 := h' 7 (by decide)
  exact congrArg (· / 2 ^ (8 * k) % 256) (by omega_using [h0, h1, h2, h3, h4, h5, h6, h7])

theorem sub_bytes {x C : BitVec 64} {c : Nat} (hc : c < 256) (hC : C.toNat = rep c) (h : ∀ k < 8, (x.extractLsb' (8 * k) 8).toNat ≤ c) :
    ∀ k < 8, ((C - x).extractLsb' (8 * k) 8).toNat = c - (x.extractLsb' (8 * k) 8).toNat := fun k hk => by
  unfold rep at hC
  obtain ⟨a, ha, hX⟩ := bytes8 x.isLt
  have h' : ∀ k < 8, a k ≤ c := fun k hk => by rw [← ha k hk, ← byte_toNat]; exact h k hk
  rw [byte_toNat, byte_toNat, ha k hk, BitVec.toNat_sub, hC, hX]
  refine Eq.trans ?_ (of_bytes (a := fun k => c - a k) (fun k hk => Nat.lt_of_le_of_lt (Nat.sub_le _ _) hc) k hk)
  have h0 := h' 0 (by decide); have h1 := h' 1 (by decide); have h2 := h' 2 (by decide); have h3 := h' 3 (by decide)
  have h4 := h' 4 (by decide); have h5 := h' 5 (by decide); have h6 := h' 6 (by decide); have h7 := h' 7 (by decide)
  exact congrArg (· / 2 ^ (8 * k) % 256) (by omega_using [hc, h0, h1, h2, h3, h4, h5, h6, h7])

/-- The number of the `n` bytes at `a`. -/
abbrev num (m : Mem) (a : Addr) (n : Nat) : Nat := digits 8 ((Spec.Sha3.bytesAt m a n).map (·.toNat))

theorem num_succ (m : Mem) (a : Addr) (n : Nat) : num m a (n + 1) = (m a).toNat + 2 ^ 8 * num m (a + 1) n := by
  unfold num Spec.Sha3.bytesAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_cons, MlKem.digits_cons, BitVec.add_zero, List.map_map, List.map_map, List.map_map]
  refine congrArg (fun f => _ + 2 ^ 8 * digits 8 (List.map f _)) (funext fun i => ?_)
  show (m (a + BitVec.ofNat 64 (i + 1))).toNat = (m (a + 1 + BitVec.ofNat 64 i)).toNat
  rw [BitVec.add_assoc, Nat.add_comm i 1, BitVec.ofNat_add]; rfl

theorem num_read (m : Mem) : ∀ (n : Nat) (a : Addr), num m a n = (m.read a n).toNat
  | 0, _ => rfl
  | n + 1, a => by rw [Mont.read_toNat_succ, ← num_read m n, num_succ]

theorem num3 (m : Mem) (a : Addr) : num m a 3 = (m.read a 2).toNat + 2 ^ 16 * (m (a + 2)).toNat := by
  rw [← num_read, num_succ, num_succ, num_succ, num_succ, num_succ, show a + 1 + 1 = a + 2 by rw [BitVec.add_assoc]; rfl]
  show _ + 2 ^ 8 * (_ + 2 ^ 8 * (_ + 2 ^ 8 * 0)) = _ + 2 ^ 8 * (_ + 2 ^ 8 * 0) + _
  omega_using []

theorem num4 (m : Mem) (a : Addr) : num m a 4 = (m.read a 4).toNat := num_read m 4 a

theorem num_lt (m : Mem) (a : Addr) (n : Nat) : num m a n < 2 ^ (8 * n) := by rw [num_read]; exact BitVec.isLt _

/-- The bits of a coefficient, which are also the bytes of eight coefficients. -/
abbrev dd (η : Nat) : Nat := Spec.MlDsa.bitlen (η + η)

theorem bits_start {d : Nat} {x : BitVec 64} (h : x.toNat < 2 ^ (8 * d)) : Bits (fp d 64) (ff d 64) x x := fun i hi => by
  simp only [fp, ff, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.mul_zero, Nat.zero_add]
  by_cases e : i < d * 64 / 8
  · rw [decide_eq_true e, Bool.true_and]
  · rw [decide_eq_false e, Bool.false_and]
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega_using [e])))

/-- The bytes of group `g`. -/
theorem group_val {η : Nat} (m : Mem) (v : Addr) {g k : Nat} (hg : g < 32) (hk : k < 8) :
    (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt m v (32 * dd η)) η η)[8 * g + k]! =
      η - (num m (v + BitVec.ofNat 64 (dd η * g)) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η : Nat) := by
  have hdg : dd η * g + dd η ≤ 32 * dd η := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hg
  rw [getElem!_pos _ _ (by rw [n_eq]; omega_using [hg, hk]), Pack.bitUnpack_get _ _ _ (by rw [n_eq]; omega_using [hg, hk]),
    ← Pack.digits_group (c := 8) (nb := dd η) (Nat.mul_comm _ _) (fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact b.isLt) hk, ← List.map_drop, ← List.map_take, MlKem.bytesAt_slice m v hdg]

theorem tabB_cases {η : Nat} (hη : η = 2 ∨ η = 4) : (η = 2 ∧ dd η = 3 ∧ tabB η = 5) ∨ (η = 4 ∧ dd η = 4 ∧ tabB η = 11) := by
  rcases hη with rfl | rfl
  · exact .inl ⟨rfl, by decide, rfl⟩
  · exact .inr ⟨rfl, by decide, rfl⟩

/-- The four stores. -/
def put4 (m : Mem) (e : Addr) (A B : BitVec 64) : Mem :=
  (((m.writeW e A).writeW (e + BitVec.ofNat 64 256) B).writeW (e + BitVec.ofNat 64 512) A).writeW (e + BitVec.ofNat 64 768) B

theorem put1 (m : Mem) (e : Addr) (v : BitVec 64) {o i : Nat} (ho : o < 1024) (hi : i < 1024) :
    (m.writeW (e + BitVec.ofNat 64 o) v) (e + BitVec.ofNat 64 i) =
      if o ≤ i ∧ i < o + 8 then v.extractLsb' (8 * (i - o)) 8 else m (e + BitVec.ofNat 64 i) := by
  split
  · rename_i h
    rw [show e + BitVec.ofNat 64 i = e + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o) by rw [Offset.add_add, Nat.add_sub_cancel' h.1]]
    exact writeW_byte _ _ _ (by omega_using [h])
  · rename_i h
    refine writeW_byte_off _ _ _ _ ?_
    have e1 : e + BitVec.ofNat 64 i - (e + BitVec.ofNat 64 o) = BitVec.ofNat 64 i - BitVec.ofNat 64 o := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using []
    rw [e1, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [h, ho, hi]

/-- The bytes after the four stores. -/
theorem put4_get (m : Mem) (e : Addr) (A B : BitVec 64) {g i : Nat} (hg : g < 32) (hi : i < 1024) :
    (put4 m (e + BitVec.ofNat 64 (8 * g)) A B) (e + BitVec.ofNat 64 i) =
      if 8 * g ≤ i % 256 ∧ i % 256 < 8 * g + 8 then (if i / 256 % 2 = 0 then A else B).extractLsb' (8 * (i % 256 - 8 * g)) 8
      else m (e + BitVec.ofNat 64 i) := by
  rw [put4, Offset.add_add, Offset.add_add, Offset.add_add, put1 _ _ _ (by omega_using [hg]) hi, put1 _ _ _ (by omega_using [hg]) hi,
    put1 _ _ _ (by omega_using [hg]) hi, put1 _ _ _ (by omega_using [hg]) hi]
  rcases (by omega_using [hi] : i / 256 = 0 ∨ i / 256 = 1 ∨ i / 256 = 2 ∨ i / 256 = 3) with h | h | h | h
  all_goals
    have hd := Nat.div_add_mod i 256
    have hj := Nat.mod_lt i (show 0 < 256 by decide)
    rw [h] at hd ⊢
    generalize i % 256 = j at hd hj ⊢
    subst hd
    by_cases c : 8 * g ≤ j ∧ j < 8 * g + 8
    · simp (disch := omega_using [c, hg, hj]) only [ifp, ifn]
      exact congrArg (fun t => BitVec.extractLsb' (8 * t) 8 _) (by omega_using [c])
    · simp (disch := omega_using [c, hg, hj]) only [ifp, ifn]

/-- What byte `i` of the table of the polynomial packed at `v` is. -/
abbrev tv (η : Nat) (m : Mem) (v : Addr) (i : Nat) : Int :=
  tabB η + if i / 256 % 2 = 0 then -(Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt m v (32 * dd η)) η η)[i % 256]!
    else (Spec.MlDsa.bitUnpack (Spec.Sha3.bytesAt m v (32 * dd η)) η η)[i % 256]!

/-- The bytes that are stored, from the bits `x` of eight coefficients. -/
theorem stored {η : Nat} (hη : η = 2 ∨ η = 4) {x a b : BitVec 64} (ha : a = bif η == 2 then 0x0303030303030303 else 0x0707070707070707)
    (hb : b = bif η == 2 then 0x0707070707070707 else 0x0f0f0f0f0f0f0f0f) {F : Nat → Nat} (h : ∀ k < 8, (x.extractLsb' (8 * k) 8).toNat = F k)
    (hF : ∀ k < 8, F k < 2 ^ dd η) {k : Nat} (hk : k < 8) :
    (((x + a).extractLsb' (8 * k) 8).toNat : Int) = tabB η + (F k - η) ∧ (((b - x).extractLsb' (8 * k) 8).toNat : Int) = tabB η - (F k - η) := by
  rcases hη with rfl | rfl
  · have hF : ∀ k < 8, F k < 8 := hF
    have hk' := hF k hk
    rw [add_bytes (c := 3) (by rw [ha]; rfl) (fun k hk => by rw [h k hk]; have := hF k hk; omega_using [this]) k hk,
      sub_bytes (c := 7) (by decide) (by rw [hb]; rfl) (fun k hk => by rw [h k hk]; have := hF k hk; omega_using [this]) k hk, h k hk, show tabB 2 = 5 from rfl]
    constructor <;> omega_using [hk']
  · have hF : ∀ k < 8, F k < 16 := hF
    have hk' := hF k hk
    rw [add_bytes (c := 7) (by rw [ha]; rfl) (fun k hk => by rw [h k hk]; have := hF k hk; omega_using [this]) k hk,
      sub_bytes (c := 15) (by decide) (by rw [hb]; rfl) (fun k hk => by rw [h k hk]; have := hF k hk; omega_using [this]) k hk, h k hk, show tabB 4 = 11 from rfl]
    constructor <;> omega_using [hk']

/-- The stores of group `g` of a table. -/
theorem table_next {η : Nat} (hη : η = 2 ∨ η = 4) {m₀ m : Mem} {v e : Addr} {g : Nat} (hg : g < 32) {x a b : BitVec 64}
    (ha : a = bif η == 2 then 0x0303030303030303 else 0x0707070707070707) (hb : b = bif η == 2 then 0x0707070707070707 else 0x0f0f0f0f0f0f0f0f)
    (hx : ∀ k < 8, (x.extractLsb' (8 * k) 8).toNat = num m₀ (v + BitVec.ofNat 64 (dd η * g)) (dd η) / 2 ^ (dd η * k) % 2 ^ dd η)
    (h : ∀ i < 1024, i % 256 < 8 * g → ((m (e + BitVec.ofNat 64 i)).toNat : Int) = tv η m₀ v i) :
    ∀ i < 1024, i % 256 < 8 * (g + 1) → (((put4 m (e + BitVec.ofNat 64 (8 * g)) (x + a) (b - x)) (e + BitVec.ofNat 64 i)).toNat : Int) = tv η m₀ v i := fun i hi hj => by
  rw [put4_get _ _ _ _ hg hi]
  split
  · rename_i c
    have ek : i % 256 = 8 * g + (i % 256 - 8 * g) := (Nat.add_sub_cancel' c.1).symm
    have hv := group_val (η := η) m₀ v hg (show i % 256 - 8 * g < 8 by omega_using [c])
    rw [← ek] at hv
    have hs := stored hη ha hb hx (fun k _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (show i % 256 - 8 * g < 8 by omega_using [c])
    simp only [tv]
    rw [hv]
    split
    · rw [hs.1, Int.neg_sub]
    · rw [hs.2, Int.sub_eq_add_neg, Int.neg_sub]
  · rename_i c
    exact h i hi (by omega_using [c, hj])

theorem put4_frame {m₀ m : Mem} {e : Addr} {g : Nat} (hg : g < 32) (h : Frame [⟨e, 1024⟩] m₀ m) (A B : BitVec 64) :
    Frame [⟨e, 1024⟩] m₀ (put4 m (e + BitVec.ofNat 64 (8 * g)) A B) := by
  have hct (o : Nat) (ho : o ≤ 768) : Region.Contains ⟨e, 1024⟩ (e + BitVec.ofNat 64 (8 * g) + BitVec.ofNat 64 o) (64 / 8) := by
    rw [Offset.add_add]; exact Offset.contains_base _ (by omega_using [ho, hg]) (by omega_using [ho, hg])
  exact (((h.writeW (List.mem_singleton_self _) _ (by have := hct 0 (by decide); rwa [BitVec.add_zero] at this)).writeW (List.mem_singleton_self _) _
    (hct 256 (by decide))).writeW (List.mem_singleton_self _) _ (hct 512 (by decide))).writeW (List.mem_singleton_self _) _ (hct 768 (by decide))

theorem contains_off {r : Region} {a : Addr} {N k n : Nat} (h : r.Contains a N) (hk : k + n ≤ N) : r.Contains (a + BitVec.ofNat 64 k) n := by
  unfold Region.Contains at h ⊢
  rw [show a + BitVec.ofNat 64 k - r.base = a - r.base + BitVec.ofNat 64 k by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k), ← BitVec.add_assoc],
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := Nat.mod_le ((a - r.base).toNat + k % 2 ^ 64) (2 ^ 64)
  have := Nat.mod_le k (2 ^ 64)
  omega_using [h, hk]

/-! ## The windows that have `-s` at a coefficient

From the sums of the bytes of a challenge up to each coefficient: `sg c` is a coefficient (`0`, `1` or `q - 1`) as a
signed byte, and `ng c` is -1 for `q - 1`. -/

/-- The sum of the first `n` of the bytes `f`. -/
def sumB (f : Nat → BitVec 8) : Nat → BitVec 8
  | 0 => 0
  | n + 1 => sumB f n + f n

theorem sumB_congr {f g : Nat → BitVec 8} : ∀ {n}, (∀ i < n, f i = g i) → sumB f n = sumB g n
  | 0, _ => rfl
  | n + 1, h => by rw [sumB, sumB, sumB_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem sumB_add (f : Nat → BitVec 8) (a : Nat) : ∀ b, sumB f (a + b) = sumB f a + sumB (fun i => f (a + i)) b
  | 0 => (BitVec.add_zero _).symm
  | b + 1 => by rw [← Nat.add_assoc, sumB, sumB_add f a b, sumB, BitVec.add_assoc]

theorem sumB_map2 (f g : Nat → BitVec 8) : ∀ n, sumB (fun i => f i + g i) n = sumB f n + sumB g n
  | 0 => rfl
  | n + 1 => by rw [sumB, sumB, sumB, sumB_map2 f g n]; ac_rfl

/-- A coefficient as a signed byte, and -1 for `q - 1`. -/
def sg (c : Nat) : BitVec 8 := if c = 0 then 0 else if c = 1 then 1 else 255
@[inherit_doc sg] def ng (c : Nat) : BitVec 8 := if c = 0 then 0 else if c = 1 then 0 else 255

/-- What the bytes give of the sums that the windows start from. -/
theorem flips_byte (c : Nat → Nat) (j : Nat) : ∀ n, BitVec.ofNat 8 (flips c j n) = sumB (fun i => sg (c i)) (min n (j + 1)) - sumB (fun i => ng (c i)) n
  | 0 => by rw [Nat.zero_min, flips, sumB, sumB]; decide
  | n + 1 => by
    rw [flips, BitVec.ofNat_add, flips_byte c j n, sumB]
    have h0 : c n = 0 ∨ c n = 1 ∨ (c n ≠ 0 ∧ c n ≠ 1) := by omega_using []
    by_cases h : n ≤ j
    · rw [Nat.min_eq_left (Nat.le_succ_of_le h), Nat.min_eq_left (Nat.succ_le_succ h), sumB]
      generalize sumB (fun i => sg (c i)) n = a
      generalize sumB (fun i => ng (c i)) n = b
      have key : BitVec.ofNat 8 (if c n = 0 then 0 else if (c n = 1) = (n ≤ j) then 1 else 0) = sg (c n) - ng (c n) := by
        rcases h0 with e | e | ⟨e, e'⟩
        · rw [ifp e, sg, ng, ifp e, ifp e]; rfl
        · rw [e, ifn (by decide), ifp (propext ⟨fun _ => h, fun _ => rfl⟩)]; rfl
        · rw [ifn e, ifn (fun k : (c n = 1) = (n ≤ j) => e' (cast k.symm h)), sg, ng, ifn e, ifn e, ifn e', ifn e']; rfl
      rw [key, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
      ac_rfl
    · rw [Nat.min_eq_right (by omega_using [h]), Nat.min_eq_right (by omega_using [h])]
      generalize sumB (fun i => sg (c i)) (j + 1) = a
      generalize sumB (fun i => ng (c i)) n = b
      have key : BitVec.ofNat 8 (if c n = 0 then 0 else if (c n = 1) = (n ≤ j) then 1 else 0) = -ng (c n) := by
        rcases h0 with e | e | ⟨e, e'⟩
        · rw [ifp e, ng, ifp e]; rfl
        · rw [e, ifn (by decide), ifn (fun k : (1 = 1) = (n ≤ j) => h (cast k rfl))]; rfl
        · rw [ifn e, ifp (propext ⟨fun k => absurd k e', fun k => absurd k h⟩), ng, ifn e, ifn e']; rfl
      rw [key, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
      ac_rfl

theorem flips_le (c : Nat → Nat) (j : Nat) : ∀ n, flips c j n ≤ (winOffs c n).length
  | 0 => Nat.le_refl 0
  | n + 1 => by
    rw [flips, winOffs, List.length_append]
    refine Nat.add_le_add (flips_le c j n) ?_
    split
    · exact Nat.zero_le _
    · show _ ≤ 1; split <;> decide

/-- `f`, and `f` before it `n` bytes further on. -/
def pf (n : Nat) (f : Nat → BitVec 8) (e : Nat) : BitVec 8 := f e + if e < n then 0 else f (e - n)

theorem pf_sum {f g : Nat → BitVec 8} {n : Nat} (h : ∀ e < 16, g e = sumB f (e + 1) - sumB f (e + 1 - n)) :
    ∀ e < 16, pf n g e = sumB f (e + 1) - sumB f (e + 1 - (n + n)) := fun e he => by
  rw [pf, h e he]
  by_cases c : e < n
  · rw [ite_eq_left c, show e + 1 - n = 0 by omega_using [c], show e + 1 - (n + n) = 0 by omega_using [c]]; exact BitVec.add_zero _
  · rw [ite_eq_right c, h _ (by omega_using [he]), show e - n + 1 = e + 1 - n by omega_using [c], show e + 1 - n - n = e + 1 - (n + n) by omega_using []]
    generalize sumB f (e + 1) = x; generalize sumB f (e + 1 - n) = y; generalize sumB f (e + 1 - (n + n)) = z
    bv_omega

/-- The sums up to each byte. -/
theorem pf_all (f : Nat → BitVec 8) : ∀ e < 16, pf 8 (pf 4 (pf 2 (pf 1 f))) e = sumB f (e + 1) := fun e he => by
  have h := pf_sum (pf_sum (pf_sum (pf_sum (f := f) (g := f) (n := 1) fun e _ => by
    show _ = sumB f e + f e - sumB f e
    generalize sumB f e = x; generalize f e = y; bv_omega))) e he
  rw [h, show e + 1 - (1 + 1 + (1 + 1) + (1 + 1 + (1 + 1)) + (1 + 1 + (1 + 1) + (1 + 1 + (1 + 1)))) = 0 by omega_using [he]]
  exact BitVec.sub_zero _

end VG.Proof.MlDsa.SmallBits
