module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.HambDigits
public import VerifiedGarbage.Proof.Fe58.AArch64.Model
public import VerifiedGarbage.Proof.Weierstrass.Hamburg
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-!
# Hamburg's comb in one accumulator on AArch64: the digits' proof

The words `Impl/Weierstrass/AArch64/HambDigits.lean` writes, for `B = k + c₀`
and teeth of `7` bits: digit `d` is `hW` (`prog_ok`), the entry's number
`hIdx` and, at bit `7`, a clear top tooth `hTop`, with the bits of the first
position of a round at `8` and of its comb at `16`.

* `rvl`: the registers `Bs` as one number; `shift_ok`: `shift` halves it.
* `word_ok`: the word of position `x`, from the teeth at the bits
  `(c t + j) s` of `Bs` (`gather_ok`).
* `round_ok`, `loop_step`: a round of the loop, with `Bs = ⌊B / 2^r⌋`.
* `addC_ok`, `loadK_ok`: `B = k + c₀` into `Bs`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.HambDigits

open VG VG.AArch64 VG.Impl.Weierstrass.AArch64.HambDigits
open VG.Proof.Fe58.AArch64 (T M Area Ar Fr look ex run Kp nW look_set ix_atN)
open VG.Proof.Weierstrass

/-! ## Registers as a number -/

/-- The registers `rs` as one number, the first the lowest word. -/
def rvl (g : Reg → BitVec 64) : List Reg → Nat
  | [] => 0
  | r :: rs => (g r).toNat + 2 ^ 64 * rvl g rs

theorem rvl_lt (g : Reg → BitVec 64) : ∀ rs : List Reg, rvl g rs < 2 ^ (64 * rs.length)
  | [] => Nat.one_pos
  | r :: rs => by
    have h1 := rvl_lt g rs
    have := (g r).isLt
    rw [rvl, List.length_cons, Nat.mul_succ, Nat.pow_add]
    have h : 2 ^ 64 * rvl g rs + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * rs.length) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    rw [Nat.mul_comm (2 ^ (64 * rs.length))]; omega_using [h]

theorem rvl_congr {g g' : Reg → BitVec 64} : ∀ {rs : List Reg}, (∀ r ∈ rs, g' r = g r) → rvl g' rs = rvl g rs
  | [], _ => rfl
  | r :: rs, h => by rw [rvl, rvl, h r List.mem_cons_self, rvl_congr fun r' hr => h r' (List.mem_cons_of_mem _ hr)]

theorem testBit_rvl (g : Reg → BitVec 64) : ∀ (rs : List Reg) (q : Nat), q < 64 * rs.length →
    (rvl g rs).testBit q = (g (rs.getD (q / 64) .x0)).toNat.testBit (q % 64)
  | [], _, h => absurd h (by simp)
  | r :: rs, q, h => by
    rw [rvl, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (g r).isLt]
    by_cases hq : q < 64
    · rw [ite_eq_left hq, Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]; rfl
    · rw [ite_eq_right hq]
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 64 := ⟨q - 64, by omega_using [hq]⟩
      rw [Nat.add_sub_cancel, testBit_rvl g rs q' (by simp at h; omega_using [h]),
        show (q' + 64) / 64 = q' / 64 + 1 by omega_using [], Nat.add_mod_right]
      rfl

/-! ## Instructions the model lacks -/

/-- A logical operation. -/
def lop (op : LogicOp) (a b : BitVec 64) : BitVec 64 :=
  match op with | .and => a &&& b | .orr => a ||| b | .eor => a ^^^ b

/-- An instruction the model lacks, which writes `f` of the registers to `d`. -/
theorem T.step {b : Area} {i : Instr} {d : Reg} {f : (Reg → BitVec 64) → BitVec 64} {is : List Instr} {m : M} {Q : M → Prop}
    (hx : ∀ s : State, exec i s = some (s.write .x d (f s.gpr))) (h : T b (.block is) (m.set d (f m.g)) Q) :
    T b (.block (i :: is)) m Q := fun s hs hm => by
  have hl : look b (s.write .x d (f s.gpr)) = m.set d (f m.g) := by rw [look_set, ← hm]; rfl
  have hf : Fr b s (s.write .x d (f s.gpr)) := ⟨rfl, rfl, rfl, Unch.refl _ _ _⟩
  exact WP.block_cons_iff.mpr ⟨_, hx s, WP.mono (h _ (hs.of hf) hl) fun _ ⟨r, k⟩ => ⟨r, hf.trans k⟩⟩

/-- A logical operation with a rotated operand. -/
theorem T.ror {b : Area} {op : LogicOp} {d n k : Reg} {sh : Nat} {is : List Instr} {m : M} {Q : M → Prop} (hsh : sh < 64)
    (h : T b (.block is) (m.set d (lop op (m.g n) ((m.g k).rotateRight sh))) Q) :
    T b (.block (.logicRor op .x d n k sh :: is)) m Q :=
  T.step (f := fun g => lop op (g n) ((g k).rotateRight sh)) (fun s => by
    unfold exec
    simp only [State.read, BitVec.setWidth_eq, Size.bits]
    rw [ite_eq_left hsh]
    cases op <;> rfl) h

/-- `movk` at any of the four positions. -/
theorem T.movk {b : Area} {d : Reg} {imm : BitVec 16} {hw : Nat} {is : List Instr} {m : M} {Q : M → Prop} (hh : 16 * hw < 64)
    (h : T b (.block is) (m.set d ((m.g d &&& ~~~((0xFFFF : BitVec 64) <<< (16 * hw))) ||| imm.setWidth 64 <<< (16 * hw))) Q) :
    T b (.block (.movk .x d imm hw :: is)) m Q :=
  T.step (f := fun g => (g d &&& ~~~((0xFFFF : BitVec 64) <<< (16 * hw))) ||| imm.setWidth 64 <<< (16 * hw)) (fun s => by
    unfold exec
    simp only [State.read, BitVec.setWidth_eq, Size.bits]
    rw [ite_eq_left hh]) h

/-! ## The shift -/

theorem kp_set (m : M) (r : Reg) (x : BitVec 64) : Kp [r] nW m (m.set r x) :=
  ⟨fun r' h => ite_eq_right fun e => h (by rw [e]; exact List.mem_singleton_self _), rfl, fun _ _ => rfl⟩

theorem extr_one (a b : BitVec 64) : ((b ++ a).extractLsb' 1 64).toNat = a.toNat / 2 + 2 ^ 63 * (b.toNat % 2) := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append_eq_mul_add]
  have ha := a.isLt
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega_using [ha]

/-- `shift` halves the registers' number. -/
theorem shift_ok {b : Area} : ∀ (rs : List Reg) (m : M), rs.Nodup →
    T b (.block (shift rs)) m fun m' => rvl m'.g rs = rvl m.g rs / 2 ∧ Kp rs nW m m'
  | [], m, _ => T.nil ⟨by simp [rvl], Kp.refl _ _ _⟩
  | [r], m, _ => T.cons (m' := m.set r (m.g r >>> 1)) rfl (T.nil ⟨by
      simp only [rvl, M.set, ite_true, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.add_zero],
      kp_set m r _⟩)
  | r :: r' :: rs, m, hd => by
    have hr : r ∉ r' :: rs := (List.nodup_cons.1 hd).1
    have hd' : (r' :: rs).Nodup := (List.nodup_cons.1 hd).2
    refine T.cons (m' := m.set r ((m.g r' ++ m.g r).extractLsb' 1 64)) rfl ?_
    refine T.mono (shift_ok (r' :: rs) _ hd') fun m' ⟨e, k⟩ => ⟨?_,
      ((kp_set m r _).mono (rs' := r :: r' :: rs) (fun x hx => by rw [List.mem_singleton.1 hx]; exact List.mem_cons_self)
        fun _ h => h).trans k (fun x hx => List.mem_cons_of_mem _ hx) fun _ h => h⟩
    have e1 : rvl (m.set r ((m.g r' ++ m.g r).extractLsb' 1 64)).g (r' :: rs) = rvl m.g (r' :: rs) :=
      rvl_congr fun x hx => ite_eq_right fun h => hr (by rw [← h]; exact hx)
    have e2 : m'.g r = (m.g r' ++ m.g r).extractLsb' 1 64 := (k.g r hr).trans (ite_eq_left rfl)
    rw [e1] at e
    have h2 : (m.g r').toNat % 2 = (rvl m.g (r' :: rs)) % 2 := by rw [rvl]; omega_using []
    have ha := (m.g r).isLt
    rw [rvl, e, e2, extr_one, show rvl m.g (r :: r' :: rs) = (m.g r).toNat + 2 ^ 64 * rvl m.g (r' :: rs) from rfl]
    generalize rvl m.g (r' :: rs) = X at h2
    omega_using [h2, ha]

/-! ## Bits -/

theorem dbm1 : ∀ r : Fin 64, decodeBitMask 1 r.val 0 = 1#64 <<< ((64 - r.val) % 64) := by decide
theorem dbmv : ∀ r : Fin 64, decodeBitMaskValid 1 r.val 0 = true := by decide

theorem and_bit (R : BitVec 64) {p : Nat} (hp : p < 64) : R &&& 1#64 <<< p = if R.getLsbD p then 1#64 <<< p else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i = p
  · subst h; cases e : R.getLsbD i <;> simp [hi, e] <;> rwa [BitVec.getLsbD_eq_getElem hi] at e
  · cases R.getLsbD p <;> simp [hi] <;> omega

theorem rot_bit : ∀ p : Fin 64, ∀ j : Fin 64, (1#64 <<< p.val).rotateRight ((p.val + 64 - j.val) % 64) = 1#64 <<< j.val := by decide

/-- Bit `p` of `R` moved to bit `j`. -/
theorem gather (R : BitVec 64) {p j : Nat} (hp : p < 64) (hj : j < 64) :
    (R &&& decodeBitMask 1 ((64 - p) % 64) 0).rotateRight ((p + 64 - j) % 64) = if R.getLsbD p then 1#64 <<< j else 0#64 := by
  have e : (64 - (64 - p) % 64) % 64 = p := by omega
  rw [dbm1 ⟨_, Nat.mod_lt _ (by decide)⟩, e, and_bit R hp]
  cases R.getLsbD p
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_rotateRight]
  · exact rot_bit ⟨p, hp⟩ ⟨j, hj⟩

theorem or_lo {k v x : Nat} (hv : v < 2 ^ k) (h : v + 2 ^ k * x < 2 ^ 64) :
    BitVec.ofNat 64 v ||| BitVec.ofNat 64 (2 ^ k * x) = BitVec.ofNat 64 (v + 2 ^ k * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ k * x) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hv, Nat.add_comm]

theorem shl_one : ∀ j : Fin 64, 1#64 <<< j.val = BitVec.ofNat 64 (2 ^ j.val * 1) := by decide

/-- The sign and the entry's number, from the teeth `H` of `7` bits. -/
def idxN (H : Nat) : Nat := (if H / 64 = 1 then H % 64 else 63 - H % 64) + 128 * (1 - H / 64)

theorem fin_ok : ∀ H : Fin 128,
    ((BitVec.ofNat 64 H.val ^^^ ((BitVec.ofNat 64 H.val >>> 6) - BitVec.ofNat 64 1)) &&& decodeBitMask 1 0 5) |||
      (((BitVec.ofNat 64 H.val >>> 6) - BitVec.ofNat 64 1) &&& decodeBitMask 1 0 0).rotateRight 57 = BitVec.ofNat 64 (idxN H.val) := by
  unfold idxN; decide

theorem idxN_lt : ∀ H : Fin 128, idxN H.val < 2 ^ 8 := by unfold idxN; decide

theorem rot1 : ((1 : BitVec 16).setWidth 64).rotateRight 56 = BitVec.ofNat 64 (2 ^ 8 * 1) := by decide
theorem rotc : ∀ c : Fin 16, ((BitVec.ofNat 16 c.val).setWidth 64).rotateRight 48 = BitVec.ofNat 64 (2 ^ 16 * c.val) := by decide

theorem hornerS_snoc (v : Nat → Nat) (s : Nat) : ∀ k d, hornerS v s d (k + 1) = hornerS v s d k + 2 ^ k * v (d + k * s)
  | 0, d => by simp [hornerS]
  | k + 1, d => by
    rw [hornerS, hornerS_snoc v s k (d + s), hornerS]
    rw [show d + s + k * s = d + (k + 1) * s by rw [Nat.succ_mul]; omega, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc 2,
      Nat.mul_add]
    omega

/-! ## A word -/

section
variable {b : Area}

theorem kp_put (m : M) (i : Nat) (x : BitVec 64) : Kp [] (fun j => j = i) m (m.put i x) :=
  ⟨fun _ _ => rfl, rfl, fun _ h => ite_eq_right h⟩

/-- The teeth `(c t + j) s` of `V`, `j < k`, by Horner's rule. -/
abbrev teethN (V s q : Nat) (k : Nat) : Nat := hornerS (hBitN V) s q k

theorem teeth_lt (V s q k : Nat) : teethN V s q k < 2 ^ k := hornerS_lt (hBitN_le V) s q k

/-- The teeth of comb `c` gathered into `acc`. -/
theorem gather_ok {Bs : List Reg} {tmp acc : Reg} {s c : Nat} (hta : tmp ≠ acc) (hB : tmp ∉ Bs ∧ acc ∉ Bs)
    (hq : (c * 7 + 6) * s < 64 * Bs.length) : ∀ k ≤ 7, ∀ m : M,
    T b (.block ((List.range k).flatMap fun j =>
      [.andImm tmp (Bs.getD ((c * 7 + j) * s / 64) .x0) 1 ((64 - (c * 7 + j) * s % 64) % 64) 0,
       .logicRor .orr .x acc acc tmp (((c * 7 + j) * s % 64 + 64 - j) % 64)])) (m.set acc 0#64)
      fun m' => m'.g acc = BitVec.ofNat 64 (teethN (rvl m.g Bs) s (c * 7 * s) k) ∧ Kp [tmp, acc] nW m m'
  | 0, _, m => T.nil ⟨by simp [M.set, hornerS], (kp_set m acc 0#64).mono (by simp) fun _ h => h⟩
  | k + 1, hk, m => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine T.app (T.mono (gather_ok hta hB hq k (by omega) m) fun m1 ⟨e1, k1⟩ => ?_)
    have hq' : (c * 7 + k) * s < 64 * Bs.length := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hq
    generalize hQ : (c * 7 + k) * s = q at *
    have hp : q % 64 < 64 := Nat.mod_lt _ (by decide)
    have hv := dbmv ⟨(64 - q % 64) % 64, Nat.mod_lt _ (by decide)⟩
    generalize hR : m1.g (Bs.getD (q / 64) .x0) = R
    refine T.cons (m' := m1.set tmp (R &&& decodeBitMask 1 ((64 - q % 64) % 64) 0)) (by simp only [ex, hv, ite_true, hR]) ?_
    refine T.ror (by omega) (T.nil ⟨?_, ?_⟩)
    · simp only [M.set, ite_true, lop]
      have hRb : R.getLsbD (q % 64) = (rvl m.g Bs).testBit q := by
        have e := rvl_congr (rs := Bs) (g := m.g) (g' := m1.g) fun r hr => k1.g r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨fun e => hB.1 (e ▸ hr), fun e => hB.2 (e ▸ hr)⟩)
        rw [← e, testBit_rvl m1.g Bs q hq', hR]; rfl
      unfold teethN at e1 ⊢
      rw [gather R hp (by omega), ite_eq_right (fun h : acc = tmp => hta h.symm), e1, hornerS_snoc, show c * 7 * s + k * s = q by rw [← hQ, Nat.add_mul], hBitN, ← hRb]
      have hl : hornerS (hBitN (rvl m.g Bs)) s (c * 7 * s) k < 2 ^ k := hornerS_lt (hBitN_le _) s _ k
      have h2 : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
      cases R.getLsbD (q % 64)
      · simp only [Bool.false_eq_true, ite_false, BitVec.or_zero, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
      · simp only [ite_true, Bool.toNat_true]
        rw [show 1#64 <<< k = BitVec.ofNat 64 (2 ^ k * 1) from shl_one ⟨k, by omega⟩]
        exact or_lo hl (by omega)
    · exact k1.trans (((kp_set m1 tmp _).mono (rs' := [tmp, acc]) (by simp) fun _ h => h).trans (kp_set _ acc _) (by simp) fun _ h => h)
        (fun _ h => h) fun _ h => h

/-- The word of position `x`, comb `c`, from the round's bits `V`. -/
def wordN (V s c x : Nat) : Nat := idxN (teethN V s (c * 7 * s) 7) + (if x = 0 then 2 ^ 8 * 1 else 2 ^ 16 * c)

theorem v15 : decodeBitMaskValid 1 0 5 = true := by decide
theorem v10 : decodeBitMaskValid 1 0 0 = true := by decide

/-- The word of position `x`. -/
theorem word_ok {Bs : List Reg} {tmp acc t2 ptr : Reg} {s : Nat} {ord : List Nat} {x u : Nat} {m : M}
    (hta : tmp ≠ acc) (hat : acc ≠ t2) (hB : tmp ∉ Bs ∧ acc ∉ Bs) (hp : ptr ≠ tmp ∧ ptr ≠ acc ∧ ptr ≠ t2)
    (hc : ord.getD x 0 < 16) (hq : (ord.getD x 0 * 7 + 6) * s < 64 * Bs.length)
    (hu : m.g ptr = b.base + BitVec.ofNat 64 (8 * u)) (hn : u + x < b.n) :
    T b (.block (word Bs tmp acc t2 ptr 7 s ord x)) m fun m' =>
      m'.w (u + x) = BitVec.ofNat 64 (wordN (rvl m.g Bs) s (ord.getD x 0) x) ∧ Kp [tmp, acc, t2] (fun j => j = u + x) m m' := by
  unfold word
  generalize ord.getD x 0 = c at *
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine T.cons rfl (T.app (T.mono (gather_ok hta hB hq 7 (Nat.le_refl _) m) fun m1 ⟨e1, k1⟩ => ?_))
  have hH := teeth_lt (rvl m.g Bs) s (c * 7 * s) 7
  generalize hHd : teethN (rvl m.g Bs) s (c * 7 * s) 7 = H at *
  have F := fin_ok ⟨H, hH⟩
  have hI := idxN_lt ⟨H, hH⟩
  simp only at F hI
  have g1 : m1.g ptr = b.base + BitVec.ofNat 64 (8 * u) := (k1.g ptr (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hp.1, hp.2.1⟩)).trans hu
  refine T.cons rfl (T.cons rfl (T.cons rfl (T.cons rfl (T.cons rfl
    (T.ror (by decide) ?_)))))
  by_cases hx : x = 0
  · simp only [hx, ite_true, List.cons_append, List.nil_append]
    refine T.cons rfl (T.ror (by decide) (T.cons (by
      simp only [ex]; rw [ix_atN (by simp only [M.set, hp.2.1, hp.2.2, ite_false]; exact g1) 0 rfl (by omega)]; rfl) (T.nil ⟨?_, ?_⟩)))
    · simp only [M.put, M.set, ite_true, hat, Ne.symm hat, ite_false, lop, Nat.reduceSub, e1, F, rot1, wordN, hHd]
      exact or_lo (k := 8) (x := 1) hI (by omega)
    · refine ⟨fun r hr => ?_, k1.v, fun j hj => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [M.put, M.set, hr.2.1, hr.2.2, ite_false]
        exact k1.g r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.1, hr.2.1⟩)
      · simp only [M.put, M.set, hj, ite_false]
        exact k1.w j id
  · simp only [hx, ite_false, List.cons_append, List.nil_append]
    refine T.cons rfl (T.ror (by decide) (T.cons (by
      simp only [ex]; rw [ix_atN (by simp only [M.set, hp.2.1, hp.2.2, ite_false]; exact g1) x rfl hn]; rfl) (T.nil ⟨?_, ?_⟩)))
    · simp only [M.put, M.set, ite_true, hat, Ne.symm hat, ite_false, lop, Nat.reduceSub, e1, F, rotc ⟨c, hc⟩, wordN, hx, hHd]
      exact or_lo (k := 16) (x := c) (Nat.lt_of_lt_of_le hI (by decide)) (by omega)
    · refine ⟨fun r hr => ?_, k1.v, fun j hj => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [M.put, M.set, hr.2.1, hr.2.2, ite_false]
        exact k1.g r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.1, hr.2.1⟩)
      · simp only [M.put, M.set, hj, ite_false]
        exact k1.w j id

/-- What the words need of the registers. -/
structure Regs (Bs : List Reg) (tmp acc t2 ptr ctr : Reg) : Prop where
  nd : (tmp :: acc :: t2 :: ptr :: ctr :: Bs).Nodup

theorem Regs.ne {Bs : List Reg} {tmp acc t2 ptr ctr : Reg} (h : Regs Bs tmp acc t2 ptr ctr) :
    tmp ≠ acc ∧ tmp ≠ t2 ∧ tmp ≠ ptr ∧ tmp ≠ ctr ∧ acc ≠ t2 ∧ acc ≠ ptr ∧ acc ≠ ctr ∧ t2 ≠ ptr ∧ t2 ≠ ctr ∧ ptr ≠ ctr ∧
      tmp ∉ Bs ∧ acc ∉ Bs ∧ t2 ∉ Bs ∧ ptr ∉ Bs ∧ ctr ∉ Bs ∧ Bs.Nodup := by
  have h := h.nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.2.1.1, h.2.1.2.1, h.2.1.2.2.1, h.2.2.1.1, h.2.2.1.2.1, h.2.2.2.1.1,
    h.1.2.2.2.2, h.2.1.2.2.2, h.2.2.1.2.2, h.2.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The combs' bits are in `Bs`. -/
def Fits (Bs : List Reg) (s nc : Nat) (ord : List Nat) : Prop :=
  ∀ x < nc, ord.getD x 0 < 16 ∧ (ord.getD x 0 * 7 + 6) * s < 64 * Bs.length

/-- The words of positions `x < k`. -/
theorem words_ok {Bs : List Reg} {tmp acc t2 ptr ctr : Reg} {s nc : Nat} {ord : List Nat} {u : Nat}
    (R : Regs Bs tmp acc t2 ptr ctr) (hF : Fits Bs s nc ord) (hn : u + nc ≤ b.n) : ∀ k ≤ nc, ∀ m : M,
    m.g ptr = b.base + BitVec.ofNat 64 (8 * u) →
    T b (.block ((List.range k).flatMap (word Bs tmp acc t2 ptr 7 s ord))) m fun m' =>
      (∀ x < k, m'.w (u + x) = BitVec.ofNat 64 (wordN (rvl m.g Bs) s (ord.getD x 0) x)) ∧
      Kp [tmp, acc, t2] (fun j => u ≤ j ∧ j < u + k) m m'
  | 0, _, m, _ => T.nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Kp.refl _ _ _⟩
  | k + 1, hk, m, hp => by
    obtain ⟨hta, -, htp, -, hat, hap, -, h2p, -, -, htB, haB, h2B, -, -, -⟩ := R.ne
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine T.app (T.mono (words_ok R hF hn k (by omega) m hp) fun m1 ⟨e1, k1⟩ => ?_)
    have hp1 : m1.g ptr = b.base + BitVec.ofNat 64 (8 * u) :=
      (k1.g ptr (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨htp.symm, hap.symm, h2p.symm⟩)).trans hp
    have hV : rvl m1.g Bs = rvl m.g Bs := rvl_congr fun r hr => k1.g r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => htB (e ▸ hr), fun e => haB (e ▸ hr), fun e => h2B (e ▸ hr)⟩)
    refine T.mono (word_ok hta hat ⟨htB, haB⟩ ⟨htp.symm, hap.symm, h2p.symm⟩ (hF k (by omega)).1 (hF k (by omega)).2 hp1 (by omega))
      fun m2 ⟨e2, k2⟩ => ⟨fun x hx => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
      · rw [k2.w _ (by omega), e1 x hx]
      · rw [e2, hV]
    · exact (k1.mono (fun _ h => h) fun j hj => ⟨hj.1, by omega⟩).trans k2 (fun _ h => h) fun j hj => by omega

/-- `ptr` less `8 d`. -/
theorem ptr_sub {base : Addr} {u d : Nat} (h : d ≤ u) :
    base + BitVec.ofNat 64 (8 * u) - BitVec.ofNat 64 (8 * d) = base + BitVec.ofNat 64 (8 * (u - d)) := by
  rw [show 8 * u = 8 * (u - d) + 8 * d by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem ctr_sub (i : Nat) : BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- A round of the loop. -/
theorem round_ok {Bs : List Reg} {tmp acc t2 ptr ctr : Reg} {s nc : Nat} {ord : List Nat} {u i : Nat} {m : M}
    (R : Regs Bs tmp acc t2 ptr ctr) (hF : Fits Bs s nc ord) (hn : u + nc ≤ b.n) (h8 : 8 * nc < 4096)
    (hp : m.g ptr = b.base + BitVec.ofNat 64 (8 * u)) (hc : m.g ctr = BitVec.ofNat 64 (i + 1)) :
    T b (.block (body Bs tmp acc t2 ptr ctr nc 7 s ord)) m fun m' =>
      (∀ x < nc, m'.w (u + x) = BitVec.ofNat 64 (wordN (rvl m.g Bs) s (ord.getD x 0) x)) ∧ rvl m'.g Bs = rvl m.g Bs / 2 ∧
      (nc ≤ u → m'.g ptr = b.base + BitVec.ofNat 64 (8 * (u - nc))) ∧ m'.g ctr = BitVec.ofNat 64 i ∧
      Kp (tmp :: acc :: t2 :: ptr :: ctr :: Bs) (fun j => u ≤ j ∧ j < u + nc) m m' := by
  obtain ⟨-, -, htp, htc, -, hap, hac, h2p, h2c, hpc, htB, haB, h2B, hpB, hcB, hnd⟩ := R.ne
  unfold body
  rw [List.append_assoc]
  refine T.app (T.mono (words_ok R hF hn nc (Nat.le_refl _) m hp) fun m1 ⟨e1, k1⟩ => ?_)
  have nB (r : Reg) (hr : r ∈ Bs) : r ∉ [tmp, acc, t2] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => htB (e ▸ hr), fun e => haB (e ▸ hr), fun e => h2B (e ▸ hr)⟩
  have hV : rvl m1.g Bs = rvl m.g Bs := rvl_congr fun r hr => k1.g r (nB r hr)
  have g1 (r : Reg) (h1 : r ≠ tmp) (h2 : r ≠ acc) (h3 : r ≠ t2) : m1.g r = m.g r :=
    k1.g r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h1, h2, h3⟩)
  refine T.app (T.mono (shift_ok Bs m1 hnd) fun m2 ⟨e2, k2⟩ => ?_)
  have g2 (r : Reg) (h : r ∉ Bs) : m2.g r = m1.g r := k2.g r h
  refine T.cons (m' := m2.set ptr (m2.g ptr - BitVec.ofNat 64 (8 * nc))) (by simp only [ex, h8, ite_true])
    (T.cons rfl (T.nil ⟨fun x hx => ?_, ?_, fun hu => ?_, ?_, ?_⟩))
  · simp only [M.set]; rw [k2.w _ id, e1 x hx]
  · refine (rvl_congr fun r hr => ?_).trans (e2.trans (congrArg (· / 2) hV))
    have h1 : r ≠ ctr := fun e => hcB (e ▸ hr)
    have h2 : r ≠ ptr := fun e => hpB (e ▸ hr)
    simp only [M.set, h1, h2, ite_false]
  · simp only [M.set, hpc, ite_true, ite_false]
    rw [g2 ptr hpB, g1 ptr htp.symm hap.symm h2p.symm, hp, ptr_sub hu]
  · simp only [M.set, Ne.symm hpc, ite_true, ite_false]
    rw [g2 ctr hcB, g1 ctr htc.symm hac.symm h2c.symm, hc, ctr_sub i]
  · refine ⟨fun r hr => ?_, k2.v.trans k1.v, fun j hj => (k2.w j id).trans (k1.w j hj)⟩
    simp only [List.mem_cons, not_or] at hr
    simp only [M.set, hr.2.2.2.2.1, hr.2.2.2.1, ite_false]
    rw [g2 r hr.2.2.2.2.2, g1 r hr.1 hr.2.1 hr.2.2.1]

/-! ## `B` -/

theorem cw_val (w : Nat) :
    ((((((BitVec.ofNat 16 w).setWidth 64) &&& ~~~((0xFFFF : BitVec 64) <<< (16 * 1))) |||
      (BitVec.ofNat 16 (w / 2 ^ 16)).setWidth 64 <<< (16 * 1)) &&& ~~~((0xFFFF : BitVec 64) <<< (16 * 2))) |||
      (BitVec.ofNat 16 (w / 2 ^ 32)).setWidth 64 <<< (16 * 2)) &&& 0xFFFFFFFFFFFF |||
      (BitVec.ofNat 16 (w / 2 ^ 48)).setWidth 64 <<< 48 = BitVec.ofNat 64 w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, hi, decide_true, Bool.true_and]
  have hA : ∀ j, BitVec.getLsbD (65535 : BitVec 64) j = decide (j < 16) := by
    intro j
    rw [show (65535 : BitVec 64) = BitVec.ofNat 64 (2 ^ 16 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : j < 16 <;> simp [h] <;> omega
  have hB : ∀ j, (BitVec.ofNat 64 281474976710655).getLsbD j = decide (j < 48 ∧ j < 64) := by
    intro j
    rw [show (281474976710655 : Nat) = 2 ^ 48 - 1 from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : j < 48 <;> simp [h] <;> omega
  have hC : (281474976710655#64).getLsbD i = decide (i < 48) := by rw [hB]; simp [hi]
  simp only [hA, Nat.mul_one]
  rcases (by omega : i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 48) ∨ 48 ≤ i) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · simp [h, show i < 32 by omega, show i < 48 by omega, hC]
  · simp [h2, show ¬ i < 16 by omega, show i < 48 by omega, show i - 16 < 16 by omega, show i - 16 + 16 = i by omega, hC,
      show i - 16 < 64 by omega]
  · simp [h2, show ¬ i < 16 by omega, show ¬ i < 32 by omega, show i - 16 < 64 by omega, show i - 32 < 16 by omega,
      show i - 32 + 32 = i by omega, hC, show i - 32 < 64 by omega]
  · simp [show ¬ i < 16 by omega, show ¬ i < 32 by omega, show ¬ i < 48 by omega, show ¬ i - 16 < 16 by omega,
      show ¬ i - 32 < 16 by omega, show i - 48 < 16 by omega, show i - 48 + 48 = i by omega, hi, show i - 48 < 64 by omega]

/-- The constant `w` into `r`. -/
theorem cw_ok {r : Reg} {w : Nat} {is : List Instr} {m : M} {Q : M → Prop}
    (h : T b (.block is) (m.set r (BitVec.ofNat 64 w)) Q) : T b (.block (cw r w ++ is)) m Q := by
  refine T.cons rfl (T.movk (by decide) (T.movk (by decide) (T.cons rfl ?_)))
  have e : ∀ (m' : M) (x y : BitVec 64), ((m'.set r x).set r y) = m'.set r y := fun m' x y => by
    simp only [M.set]; congr; funext q; split <;> rfl
  have g : ∀ (m' : M) (x : BitVec 64), (m'.set r x).g r = x := fun _ _ => ite_eq_left rfl
  simp only [e, g]
  rw [cw_val]
  exact h

/-- The registers `rs` as words of the area from `u`. -/
def wvl (w : Nat → BitVec 64) (u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (w u).toNat + 2 ^ 64 * wvl w (u + 1) k

theorem awc_val (x y : BitVec 64) (c : Bool) :
    (x + y + BitVec.ofNat 64 c.toNat).toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 ∧
      (decide (2 ^ 64 ≤ x.toNat + y.toNat + c.toNat)).toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := by
  have hx := x.isLt
  have hy := y.isLt
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := c.toNat) (by omega), Nat.mod_add_mod]
  · by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat + c.toNat
    · simp only [h, decide_true, Bool.toNat_true]; omega
    · simp only [h, decide_false, Bool.toNat_false]; omega

theorem mod_split (a t c' L : Nat) :
    a % 2 ^ 64 + 2 ^ 64 * ((t + c' + a / 2 ^ 64) % 2 ^ (64 * L)) = (a + 2 ^ 64 * (t + c')) % 2 ^ (64 * (L + 1)) := by
  rw [show 64 * (L + 1) = 64 + 64 * L by omega, Nat.pow_add, Nat.mod_mul, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.add_comm (a / 2 ^ 64)]

/-- `c` added to `rs`, with the carry in for `cf`. -/
theorem addC_ok {tmp : Reg} : ∀ (rs : List Reg) (c : Nat) (cf : Bool) (m : M), rs.Nodup → tmp ∉ rs →
    T b (.block (addC tmp rs c cf)) m fun m' =>
      rvl m'.g rs = (rvl m.g rs + c + (if cf then m.c.toNat else 0)) % 2 ^ (64 * rs.length) ∧ Kp (tmp :: rs) nW m m'
  | [], _, _, m, _, _ => T.nil ⟨by rw [List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]; rfl, Kp.refl _ _ _⟩
  | r :: rs, c, cf, m, hd, ht => by
    have hr : r ∉ rs := (List.nodup_cons.1 hd).1
    have htr : tmp ≠ r := fun e => ht (e ▸ List.mem_cons_self)
    have ht' : tmp ∉ rs := fun h => ht (List.mem_cons_of_mem _ h)
    unfold addC
    rw [List.append_assoc]
    refine cw_ok (T.cons (m' := (m.set tmp (BitVec.ofNat 64 (c % 2 ^ 64))).awc r ((m.set tmp (BitVec.ofNat 64 (c % 2 ^ 64))).g r)
      ((m.set tmp (BitVec.ofNat 64 (c % 2 ^ 64))).g tmp) (if cf then m.c else false)) (by cases cf <;> rfl) ?_)
    have s1 : (m.set tmp (BitVec.ofNat 64 (c % 2 ^ 64))).g r = m.g r := ite_eq_right fun e => htr e.symm
    have s2 : (m.set tmp (BitVec.ofNat 64 (c % 2 ^ 64))).g tmp = BitVec.ofNat 64 (c % 2 ^ 64) := ite_eq_left rfl
    rw [s1, s2]
    refine T.mono (addC_ok rs (c / 2 ^ 64) true _ (List.nodup_cons.1 hd).2 ht') fun m' ⟨e, k⟩ => ⟨?_, ?_⟩
    · have gr : m'.g r = m.g r + BitVec.ofNat 64 (c % 2 ^ 64) + BitVec.ofNat 64 (if cf then m.c else false).toNat := by
        rw [k.g r (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm htr, hr⟩)]
        simp only [M.awc, M.set, ite_true]
      have et : rvl ((m.set tmp (BitVec.ofNat 64 (c % 2 ^ 64))).awc r (m.g r) (BitVec.ofNat 64 (c % 2 ^ 64))
          (if cf then m.c else false)).g rs = rvl m.g rs :=
        rvl_congr fun q hq => by
          simp only [M.awc, M.set]
          rw [ite_eq_right fun e : q = r => hr (e ▸ hq), ite_eq_right fun e : q = tmp => ht' (e ▸ hq)]
      have ec : ((m.set tmp (BitVec.ofNat 64 (c % 2 ^ 64))).awc r (m.g r) (BitVec.ofNat 64 (c % 2 ^ 64))
          (if cf then m.c else false)).c = decide (2 ^ 64 ≤ (m.g r).toNat + (BitVec.ofNat 64 (c % 2 ^ 64)).toNat +
            (if cf then m.c else false).toNat) := rfl
      rw [et, ec] at e
      simp only [↓reduceIte] at e
      obtain ⟨a1, a2⟩ := awc_val (m.g r) (BitVec.ofNat 64 (c % 2 ^ 64)) (if cf then m.c else false)
      rw [rvl, e, gr, a1, a2, rvl, List.length_cons, BitVec.toNat_ofNat, Nat.mod_mod]
      have ecf : (if cf then m.c else false).toNat = if cf then m.c.toNat else 0 := by cases cf <;> rfl
      rw [ecf, mod_split]
      congr 1
      have := Nat.mod_add_div c (2 ^ 64)
      omega
    · refine ⟨fun q hq => ?_, k.v, fun j _ => k.w j id⟩
      simp only [List.mem_cons, not_or] at hq
      rw [k.g q (by simp only [List.mem_cons, not_or]; exact ⟨hq.1, hq.2.2⟩)]
      simp only [M.awc, M.set, hq.1, hq.2.1, ite_false]

/-- The words from `u` of the area. -/
theorem loadK_ok : ∀ (rs : List Reg) (n o : Nat) (m : M), m.g .x0 = b.base → .x0 ∉ rs → rs.Nodup → n ≤ rs.length →
    o % 8 = 0 → (n = 0 ∨ o / 8 + n ≤ b.n) →
    T b (.block (loadK rs n o)) m fun m' => rvl m'.g rs = wvl m.w (o / 8) n ∧ Kp rs nW m m'
  | [], n, _, _, _, _, _, hn, _, _ => T.nil ⟨by rw [show n = 0 by simpa using hn]; rfl, Kp.refl _ _ _⟩
  | r :: rs, n, o, m, h0, h0r, hd, hn, ho, hb => by
    have hr : r ∉ rs := (List.nodup_cons.1 hd).1
    have h0' : Reg.x0 ∉ rs := fun h => h0r (List.mem_cons_of_mem _ h)
    have hx0 : r ≠ .x0 := fun e => h0r (e ▸ List.mem_cons_self)
    unfold loadK
    by_cases hz : n = 0
    · subst hz
      simp only [ite_true]
      refine T.cons rfl (T.mono (loadK_ok rs 0 (o + 8) _ (by simp only [M.set, Ne.symm hx0, ite_false]; exact h0) h0' (List.nodup_cons.1 hd).2 (Nat.zero_le _) (by omega) (by omega))
        fun m' ⟨e, k⟩ => ⟨?_, ?_⟩)
      · rw [rvl, e, k.g r hr]; simp [M.set, wvl]
      · exact ((kp_set m r _).mono (by simp) fun _ h => h).trans k (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h
    · simp only [hz, ite_false]
      have hix : m.ix b .x0 o = some (0 + o / 8) := ix_atN (by rw [h0, Nat.mul_zero]; exact (BitVec.add_zero _).symm) _ (by omega) (by omega)
      refine T.cons (m' := m.set r (m.w (o / 8))) (by simp only [ex, hix, Option.map_some, Nat.zero_add])
        (T.mono (loadK_ok rs (n - 1) (o + 8) _ (by simp only [M.set, Ne.symm hx0, ite_false]; exact h0) h0' (List.nodup_cons.1 hd).2 (by simp at hn; omega) (by omega) (by omega))
        fun m' ⟨e, k⟩ => ⟨?_, ?_⟩)
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [rvl, e, k.g r hr, wvl, show (o + 8) / 8 = o / 8 + 1 by omega, Nat.add_sub_cancel]
        simp only [M.set, ite_true]
      · exact ((kp_set m r _).mono (by simp) fun _ h => h).trans k (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h

/-! ## The words as digits -/

theorem teeth_hamb (B s c r : Nat) :
    teethN (B / 2 ^ r) s (c * 7 * s) 7 = hLow B 7 s c r + 2 ^ 6 * (hTop B 7 s c r).toNat := by
  unfold teethN hLow hTop
  rw [hornerS_snoc]
  congr 1
  · exact hornerS_congr fun j _ => by unfold hBitN; rw [Nat.testBit_div_two_pow, show c * 7 * s + j * s + r = c * 7 * s + r + j * s by omega]
  · unfold hBitN; rw [Nat.testBit_div_two_pow, show c * 7 * s + 6 * s + r = c * 7 * s + r + (7 - 1) * s by omega]

theorem wordN_eq (B s c r x : Nat) :
    wordN (B / 2 ^ r) s c x = hIdx B 7 s c r + 128 * (if hTop B 7 s c r then 0 else 1) + (if x = 0 then 2 ^ 8 * 1 else 2 ^ 16 * c) := by
  unfold wordN
  rw [teeth_hamb]
  congr 1
  have hl := hLow_lt B 7 s c r
  unfold idxN hIdx
  cases hTop B 7 s c r
  · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Bool.false_eq_true, ite_false]
    rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]
    simp only [Nat.zero_ne_one, ite_false, Nat.sub_zero, Nat.reduceSub, Nat.reducePow]
  · simp only [Bool.toNat_true, Nat.mul_one, ite_true]
    rw [show (hLow B 7 s c r + 2 ^ 6) / 64 = 1 by omega, show (hLow B 7 s c r + 2 ^ 6) % 64 = hLow B 7 s c r by omega]
    simp

/-- The word of digit `d`: the entry's number, a clear top tooth at bit `7`, whether to double first at bit `8`, the comb
at bits `16` on. -/
def hW (B s nc : Nat) (ord : List Nat) (d : Nat) : Nat :=
  hIdx B 7 s (ord.getD (d % nc) 0) (s - 1 - d / nc) + 128 * (if hTop B 7 s (ord.getD (d % nc) 0) (s - 1 - d / nc) then 0 else 1) +
    (if d % nc = 0 then (if d = 0 then 0 else 2 ^ 8 * 1) else 2 ^ 16 * ord.getD (d % nc) 0)

theorem xor_lo : ∀ v : Fin 128, BitVec.ofNat 64 (v.val + 2 ^ 8 * 1) ^^^ BitVec.ofNat 64 (2 ^ 8 * 1) = BitVec.ofNat 64 v.val ∧
    BitVec.ofNat 64 (v.val + 128 + 2 ^ 8 * 1) ^^^ BitVec.ofNat 64 (2 ^ 8 * 1) = BitVec.ofNat 64 (v.val + 128) := by decide

theorem xor8 {v : Nat} (hv : v < 256) : BitVec.ofNat 64 (v + 2 ^ 8 * 1) ^^^ BitVec.ofNat 64 (2 ^ 8 * 1) = BitVec.ofNat 64 v := by
  by_cases h : v < 128
  · exact (xor_lo ⟨v, h⟩).1
  · have := (xor_lo ⟨v - 128, by omega⟩).2
    simp only [Nat.sub_add_cancel (show 128 ≤ v by omega)] at this
    exact this

abbrev regsOf (Bs : List Reg) (tmp acc t2 ptr ctr : Reg) : List Reg := tmp :: acc :: t2 :: ptr :: ctr :: Bs

/-- The loop's state with `i` rounds left. -/
structure LI (Bs : List Reg) (tmp acc t2 ptr ctr : Reg) (B s nc DW : Nat) (ord : List Nat) (m₀ : M) (i : Nat) (m : M) : Prop where
  hi : i ≤ s
  c : m.g ctr = BitVec.ofNat 64 i
  v : rvl m.g Bs = B / 2 ^ (s - i)
  p : 0 < i → m.g ptr = b.base + BitVec.ofNat 64 (8 * (DW / 8 + (i - 1) * nc))
  w : ∀ r < s - i, ∀ x < nc, m.w (DW / 8 + (s - 1 - r) * nc + x) = BitVec.ofNat 64 (wordN (B / 2 ^ r) s (ord.getD x 0) x)
  k : Kp (regsOf Bs tmp acc t2 ptr ctr) (fun j => DW / 8 ≤ j ∧ j < DW / 8 + s * nc) m₀ m

theorem loop_step {Bs : List Reg} {tmp acc t2 ptr ctr : Reg} {B s nc DW : Nat} {ord : List Nat} {m₀ : M}
    (R : Regs Bs tmp acc t2 ptr ctr) (hF : Fits Bs s nc ord) (hDb : DW / 8 + s * nc ≤ b.n) (h8 : 8 * nc < 4096)
    (hs : s < 2 ^ 64) {i : Nat} {m : M} (I : LI (b := b) Bs tmp acc t2 ptr ctr B s nc DW ord m₀ (i + 1) m) :
    T b (.block (body Bs tmp acc t2 ptr ctr nc 7 s ord)) m fun m' =>
      LI (b := b) Bs tmp acc t2 ptr ctr B s nc DW ord m₀ i m' ∧ (m'.g ctr = 0 ↔ i = 0) := by
  have hi := I.hi
  have hu : DW / 8 + i * nc + nc ≤ b.n := by
    have : i * nc + nc ≤ s * nc := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    omega
  refine T.mono (round_ok R hF hu h8 (I.p (by omega)) I.c) fun m' ⟨e, hv, hp, hc, k⟩ => ⟨⟨by omega, hc, ?_, fun h => ?_, fun r hr x hx => ?_, ?_⟩, ?_⟩
  · rw [hv, I.v, Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (s - (i + 1)).succ = s - i by omega]
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [hp (by rw [Nat.succ_mul]; omega), show DW / 8 + (i' + 1) * nc - nc = DW / 8 + (i' + 1 - 1) * nc by
      rw [Nat.succ_mul, Nat.add_sub_cancel]; omega]
  · by_cases hr' : r < s - (i + 1)
    · have h1 : (s - 1 - r) * nc ≥ (i + 1) * nc := Nat.mul_le_mul_right _ (by omega)
      rw [k.w _ (by rw [Nat.succ_mul] at h1; omega), I.w r hr' x hx]
    · have er : s - 1 - r = i := by omega
      rw [er, e x hx, I.v, show s - (i + 1) = r by omega]
  · exact I.k.trans k (fun _ h => h) fun j hj => ⟨by omega, by
      have : i * nc + nc ≤ s * nc := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      omega⟩
  · rw [hc]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro h; rw [h]; rfl

theorem setW16 {x : Nat} (h : x < 2 ^ 16) : (BitVec.ofNat 16 x).setWidth 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

/-- The digits' words of `B = k + c₀`, for `k`'s `n` words at `[x0 + kat]`, at `DW`, and a word of zero after them. -/
theorem prog_ok {Bs : List Reg} {tmp acc t2 ptr ctr : Reg} {n kat c0 nc s DW : Nat} {ord : List Nat} {m : M}
    (R : Regs Bs tmp acc t2 ptr ctr) (hx0 : Reg.x0 ∉ regsOf Bs tmp acc t2 ptr ctr) (hF : Fits Bs s nc ord)
    (h0 : m.g .x0 = b.base) (hn : n ≤ Bs.length) (hk8 : kat % 8 = 0) (hkb : kat / 8 + n ≤ b.n)
    (hB : wvl m.w (kat / 8) n + c0 < 2 ^ (64 * Bs.length))
    (hD8 : DW % 8 = 0) (hDb : DW / 8 + nc * s < b.n) (hDi : DW + 8 * ((s - 1) * nc) < 4096) (h8 : 8 * nc < 4096)
    (hs : 1 ≤ s) (hs16 : s < 2 ^ 16) (hnc : 1 ≤ nc) :
    T b (prog Bs tmp acc t2 ptr ctr n kat c0 nc 7 s DW ord) m fun m' =>
      (∀ d < nc * s, m'.w (DW / 8 + d) = BitVec.ofNat 64 (hW (wvl m.w (kat / 8) n + c0) s nc ord d)) ∧
      m'.w (DW / 8 + nc * s) = 0 ∧
      Kp (regsOf Bs tmp acc t2 ptr ctr) (fun j => DW / 8 ≤ j ∧ j ≤ DW / 8 + nc * s) m m' := by
  obtain ⟨-, -, htp, htc, hat, hap, hac, h2p, h2c, hpc, htB, haB, h2B, hpB, hcB, hnd⟩ := R.ne
  have hx := hx0
  simp only [regsOf, List.mem_cons, not_or] at hx
  obtain ⟨xt, xa, x2, xp, xc, xB⟩ := hx
  generalize hBv : wvl m.w (kat / 8) n + c0 = B at hB
  unfold prog pre
  refine T.seq ?_
  rw [List.append_assoc]
  refine T.app (T.mono (loadK_ok Bs n kat m h0 xB hnd hn hk8 (.inr hkb)) fun m1 ⟨e1, k1⟩ => ?_)
  refine T.app (T.mono (addC_ok Bs c0 false m1 hnd htB) fun m2 ⟨e2, k2⟩ => ?_)
  have g2 (r : Reg) (hr : r ∉ tmp :: Bs) : m2.g r = m.g r := (k2.g r hr).trans (k1.g r fun h => hr (List.mem_cons_of_mem _ h))
  have x02 : m2.g .x0 = b.base := (g2 .x0 (by simp only [List.mem_cons, not_or]; exact ⟨xt, xB⟩)).trans h0
  refine T.cons (m' := m2.set ptr (m2.g .x0 + BitVec.ofNat 64 (DW + 8 * ((s - 1) * nc)))) (by simp only [ex, hDi, ite_true])
    (T.cons rfl (T.nil ?_))
  rw [setW16 hs16]
  refine T.seq (T.mono (T.loop (LI (b := b) Bs tmp acc t2 ptr ctr B s nc DW ord m) (n := s - 1)
    (fun i m' I => loop_step R hF (by rw [Nat.mul_comm]; omega) h8 (by omega) I) (fun _ h => h) ?_) fun m4 I4 => ?_)
  · rw [show s - 1 + 1 = s by omega]
    refine ⟨Nat.le_refl _, by simp only [M.set, ite_true], ?_, fun _ => ?_, fun r hr => absurd hr (by omega), ?_⟩
    · rw [Nat.sub_self, Nat.pow_zero, Nat.div_one]
      refine (rvl_congr (g := m2.g) fun r hr => ?_).trans ?_
      · exact (ite_eq_right fun e : r = ctr => hcB (e ▸ hr)).trans (ite_eq_right fun e : r = ptr => hpB (e ▸ hr))
      · rw [e2, e1, ← hBv]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact Nat.mod_eq_of_lt (hBv ▸ hB)
    · simp only [M.set, hpc, ite_true, ite_false, x02]
      rw [show DW + 8 * ((s - 1) * nc) = 8 * (DW / 8 + (s - 1) * nc) by omega]
    · refine ⟨fun r hr => ?_, k2.v.trans k1.v, fun j _ => (k2.w j id).trans (k1.w j id)⟩
      simp only [regsOf, List.mem_cons, not_or] at hr
      simp only [M.set, hr.2.2.2.2.1, hr.2.2.2.1, ite_false]
      exact g2 r (by simp only [List.mem_cons, not_or]; exact ⟨hr.1, hr.2.2.2.2.2⟩)
  · have x04 : m4.g .x0 = b.base := (I4.k.g .x0 hx0).trans h0
    have ix1 : m4.ix b .x0 DW = some (0 + DW / 8) := ix_atN (by rw [x04, Nat.mul_zero]; exact (BitVec.add_zero _).symm) _ (by omega) (by omega)
    unfold post
    refine T.cons (m' := m4.set acc (m4.w (DW / 8))) (by simp only [ex, ix1, Option.map_some, Nat.zero_add])
      (T.cons rfl (T.ror (by decide) (T.cons (by
        simp only [ex]; rw [ix_atN (u := 0) (by simp only [M.set, xa, x2, ite_false]; rw [x04, Nat.mul_zero]; exact (BitVec.add_zero _).symm) (DW / 8) (by omega) (by omega)]; rfl)
      (T.cons rfl (T.cons (by
        simp only [ex]; rw [ix_atN (u := 0) (by simp only [M.set, M.put, xa, x2, ite_false]; rw [x04, Nat.mul_zero]; exact (BitVec.add_zero _).symm) (DW / 8 + nc * s) (by omega) (by omega)]; rfl)
      (T.nil ⟨fun d hd => ?_, ?_, ?_⟩))))))
    · have hne : DW / 8 + d ≠ DW / 8 + nc * s := by omega
      have hds : d / nc < s := Nat.div_lt_of_lt_mul (Nat.mul_comm nc s ▸ hd)
      have hW8 : ∀ c r, hIdx B 7 s c r + 128 * (if hTop B 7 s c r then 0 else 1) < 256 := fun c r => by
        have := hIdx_lt B 7 s c r
        split <;> simp only [Nat.reducePow, Nat.reduceSub] at this <;> omega
      by_cases hd0 : d = 0
      · subst hd0
        have w0 := I4.w (s - 1) (by omega) 0 hnc
        rw [show DW / 8 + (s - 1 - (s - 1)) * nc + 0 = DW / 8 by simp, wordN_eq] at w0
        have hne' : DW / 8 ≠ DW / 8 + nc * s := by have := Nat.mul_pos hnc hs; omega
        simp only [M.put, M.set, Nat.zero_add, ite_true, ite_false, hat, Ne.symm hat, lop, w0, rot1]
        rw [xor8 (hW8 _ _)]
        simp only [hW, Nat.zero_mod, Nat.zero_div, Nat.sub_zero, ite_true, Nat.add_zero]
        exact ite_eq_right hne'
      · have hx : d % nc < nc := Nat.mod_lt _ hnc
        have w0 := I4.w (s - 1 - d / nc) (by omega) (d % nc) hx
        rw [show DW / 8 + (s - 1 - (s - 1 - d / nc)) * nc + d % nc = DW / 8 + d by
          rw [show s - 1 - (s - 1 - d / nc) = d / nc by omega, Nat.add_assoc, Nat.div_add_mod'], wordN_eq] at w0
        have hne0 : DW / 8 + d ≠ DW / 8 := by omega
        simp only [M.put, M.set, Nat.zero_add, hne, hne0, ite_false, w0, hW, hd0]
    · simp only [M.put, M.set, Nat.zero_add, ite_true]; rfl
    · refine ⟨fun r hr => ?_, I4.k.v, fun j hj => ?_⟩
      · simp only [regsOf, List.mem_cons, not_or] at hr
        simp only [M.put, M.set, hr.2.1, hr.2.2.1, ite_false]
        exact I4.k.g r (by simp only [regsOf, List.mem_cons, not_or]; exact hr)
      · have h1 : j ≠ DW / 8 + nc * s := by omega
        have h2 : j ≠ DW / 8 := by omega
        simp only [M.put, M.set, Nat.zero_add, h1, h2, ite_false]
        exact I4.k.w j (by rw [Nat.mul_comm s nc]; omega)
end


/-! ## Words of the entry and the sign alone (`progS`) -/

section
variable {b : Area}

/-- `wordN` without bit `8` and the comb. -/
def wordNS (V s c : Nat) : Nat := idxN (teethN V s (c * 7 * s) 7)

/-- The word of position `x`, of `wordS`. -/
theorem wordS_ok {Bs : List Reg} {tmp acc t2 ptr : Reg} {s : Nat} {ord : List Nat} {x u : Nat} {m : M}
    (hta : tmp ≠ acc) (hat : acc ≠ t2) (hB : tmp ∉ Bs ∧ acc ∉ Bs) (hp : ptr ≠ tmp ∧ ptr ≠ acc ∧ ptr ≠ t2)
    (hq : (ord.getD x 0 * 7 + 6) * s < 64 * Bs.length)
    (hu : m.g ptr = b.base + BitVec.ofNat 64 (8 * u)) (hn : u + x < b.n) :
    T b (.block (wordS Bs tmp acc t2 ptr 7 s ord x)) m fun m' =>
      m'.w (u + x) = BitVec.ofNat 64 (wordNS (rvl m.g Bs) s (ord.getD x 0)) ∧ Kp [tmp, acc, t2] (fun j => j = u + x) m m' := by
  unfold wordS
  generalize ord.getD x 0 = c at *
  simp only [List.cons_append, List.nil_append]
  refine T.cons rfl (T.app (T.mono (gather_ok hta hB hq 7 (Nat.le_refl _) m) fun m1 ⟨e1, k1⟩ => ?_))
  have hH := teeth_lt (rvl m.g Bs) s (c * 7 * s) 7
  generalize hHd : teethN (rvl m.g Bs) s (c * 7 * s) 7 = H at *
  have F := fin_ok ⟨H, hH⟩
  simp only at F
  have g1 : m1.g ptr = b.base + BitVec.ofNat 64 (8 * u) := (k1.g ptr (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hp.1, hp.2.1⟩)).trans hu
  refine T.cons rfl (T.cons rfl (T.cons rfl (T.cons rfl (T.cons rfl
    (T.ror (by decide) (T.cons (by
      simp only [ex]; rw [ix_atN (by simp only [M.set, hp.2.1, hp.2.2, ite_false]; exact g1) x rfl hn]; rfl) (T.nil ⟨?_, ?_⟩)))))))
  · simp only [M.put, M.set, ite_true, hat, Ne.symm hat, ite_false, lop, Nat.reduceSub, e1, F, wordNS, hHd]
  · refine ⟨fun r hr => ?_, k1.v, fun j hj => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.put, M.set, hr.2.1, hr.2.2, ite_false]
      exact k1.g r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.1, hr.2.1⟩)
    · simp only [M.put, M.set, hj, ite_false]
      exact k1.w j id

/-- The combs' bits are in `Bs` (`Fits` without the comb's bound). -/
def FitsS (Bs : List Reg) (s nc : Nat) (ord : List Nat) : Prop :=
  ∀ x < nc, (ord.getD x 0 * 7 + 6) * s < 64 * Bs.length

/-- The words of positions `x < k`, of `wordS`. -/
theorem wordsS_ok {Bs : List Reg} {tmp acc t2 ptr ctr : Reg} {s nc : Nat} {ord : List Nat} {u : Nat}
    (R : Regs Bs tmp acc t2 ptr ctr) (hF : FitsS Bs s nc ord) (hn : u + nc ≤ b.n) : ∀ k ≤ nc, ∀ m : M,
    m.g ptr = b.base + BitVec.ofNat 64 (8 * u) →
    T b (.block ((List.range k).flatMap (wordS Bs tmp acc t2 ptr 7 s ord))) m fun m' =>
      (∀ x < k, m'.w (u + x) = BitVec.ofNat 64 (wordNS (rvl m.g Bs) s (ord.getD x 0))) ∧
      Kp [tmp, acc, t2] (fun j => u ≤ j ∧ j < u + k) m m'
  | 0, _, m, _ => T.nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Kp.refl _ _ _⟩
  | k + 1, hk, m, hp => by
    obtain ⟨hta, -, htp, -, hat, hap, -, h2p, -, -, htB, haB, h2B, -, -, -⟩ := R.ne
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine T.app (T.mono (wordsS_ok R hF hn k (by omega) m hp) fun m1 ⟨e1, k1⟩ => ?_)
    have hp1 : m1.g ptr = b.base + BitVec.ofNat 64 (8 * u) :=
      (k1.g ptr (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨htp.symm, hap.symm, h2p.symm⟩)).trans hp
    have hV : rvl m1.g Bs = rvl m.g Bs := rvl_congr fun r hr => k1.g r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => htB (e ▸ hr), fun e => haB (e ▸ hr), fun e => h2B (e ▸ hr)⟩)
    refine T.mono (wordS_ok hta hat ⟨htB, haB⟩ ⟨htp.symm, hap.symm, h2p.symm⟩ (hF k (by omega)) hp1 (by omega))
      fun m2 ⟨e2, k2⟩ => ⟨fun x hx => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
      · rw [k2.w _ (by omega), e1 x hx]
      · rw [e2, hV]
    · exact (k1.mono (fun _ h => h) fun j hj => ⟨hj.1, by omega⟩).trans k2 (fun _ h => h) fun j hj => by omega

/-- A round of the loop, of `bodyS`. -/
theorem roundS_ok {Bs : List Reg} {tmp acc t2 ptr ctr : Reg} {s nc : Nat} {ord : List Nat} {u i : Nat} {m : M}
    (R : Regs Bs tmp acc t2 ptr ctr) (hF : FitsS Bs s nc ord) (hn : u + nc ≤ b.n) (h8 : 8 * nc < 4096)
    (hp : m.g ptr = b.base + BitVec.ofNat 64 (8 * u)) (hc : m.g ctr = BitVec.ofNat 64 (i + 1)) :
    T b (.block (bodyS Bs tmp acc t2 ptr ctr nc 7 s ord)) m fun m' =>
      (∀ x < nc, m'.w (u + x) = BitVec.ofNat 64 (wordNS (rvl m.g Bs) s (ord.getD x 0))) ∧ rvl m'.g Bs = rvl m.g Bs / 2 ∧
      (nc ≤ u → m'.g ptr = b.base + BitVec.ofNat 64 (8 * (u - nc))) ∧ m'.g ctr = BitVec.ofNat 64 i ∧
      Kp (tmp :: acc :: t2 :: ptr :: ctr :: Bs) (fun j => u ≤ j ∧ j < u + nc) m m' := by
  obtain ⟨-, -, htp, htc, -, hap, hac, h2p, h2c, hpc, htB, haB, h2B, hpB, hcB, hnd⟩ := R.ne
  unfold bodyS
  rw [List.append_assoc]
  refine T.app (T.mono (wordsS_ok R hF hn nc (Nat.le_refl _) m hp) fun m1 ⟨e1, k1⟩ => ?_)
  have nB (r : Reg) (hr : r ∈ Bs) : r ∉ [tmp, acc, t2] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun e => htB (e ▸ hr), fun e => haB (e ▸ hr), fun e => h2B (e ▸ hr)⟩
  have hV : rvl m1.g Bs = rvl m.g Bs := rvl_congr fun r hr => k1.g r (nB r hr)
  have g1 (r : Reg) (h1 : r ≠ tmp) (h2 : r ≠ acc) (h3 : r ≠ t2) : m1.g r = m.g r :=
    k1.g r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h1, h2, h3⟩)
  refine T.app (T.mono (shift_ok Bs m1 hnd) fun m2 ⟨e2, k2⟩ => ?_)
  have g2 (r : Reg) (h : r ∉ Bs) : m2.g r = m1.g r := k2.g r h
  refine T.cons (m' := m2.set ptr (m2.g ptr - BitVec.ofNat 64 (8 * nc))) (by simp only [ex, h8, ite_true])
    (T.cons rfl (T.nil ⟨fun x hx => ?_, ?_, fun hu => ?_, ?_, ?_⟩))
  · simp only [M.set]; rw [k2.w _ id, e1 x hx]
  · refine (rvl_congr fun r hr => ?_).trans (e2.trans (congrArg (· / 2) hV))
    have h1 : r ≠ ctr := fun e => hcB (e ▸ hr)
    have h2 : r ≠ ptr := fun e => hpB (e ▸ hr)
    simp only [M.set, h1, h2, ite_false]
  · simp only [M.set, hpc, ite_true, ite_false]
    rw [g2 ptr hpB, g1 ptr htp.symm hap.symm h2p.symm, hp, ptr_sub hu]
  · simp only [M.set, Ne.symm hpc, ite_true, ite_false]
    rw [g2 ctr hcB, g1 ctr htc.symm hac.symm h2c.symm, hc, ctr_sub i]
  · refine ⟨fun r hr => ?_, k2.v.trans k1.v, fun j hj => (k2.w j id).trans (k1.w j hj)⟩
    simp only [List.mem_cons, not_or] at hr
    simp only [M.set, hr.2.2.2.2.1, hr.2.2.2.1, ite_false]
    rw [g2 r hr.2.2.2.2.2, g1 r hr.1 hr.2.1 hr.2.2.1]

theorem wordNS_eq (B s c r : Nat) :
    wordNS (B / 2 ^ r) s c = hIdx B 7 s c r + 128 * (if hTop B 7 s c r then 0 else 1) := by
  have h := wordN_eq B s c r 1
  simp only [wordN, Nat.one_ne_zero, ite_false] at h
  unfold wordNS
  omega

/-- The word of digit `d` of `progS`: the entry's number, and a clear top tooth at bit `7`. -/
def hWS (B s nc : Nat) (ord : List Nat) (d : Nat) : Nat :=
  hIdx B 7 s (ord.getD (d % nc) 0) (s - 1 - d / nc) + 128 * (if hTop B 7 s (ord.getD (d % nc) 0) (s - 1 - d / nc) then 0 else 1)

/-- The loop's state with `i` rounds left, of `bodyS`. -/
structure LIS (Bs : List Reg) (tmp acc t2 ptr ctr : Reg) (B s nc DW : Nat) (ord : List Nat) (m₀ : M) (i : Nat) (m : M) : Prop where
  hi : i ≤ s
  c : m.g ctr = BitVec.ofNat 64 i
  v : rvl m.g Bs = B / 2 ^ (s - i)
  p : 0 < i → m.g ptr = b.base + BitVec.ofNat 64 (8 * (DW / 8 + (i - 1) * nc))
  w : ∀ r < s - i, ∀ x < nc, m.w (DW / 8 + (s - 1 - r) * nc + x) = BitVec.ofNat 64 (wordNS (B / 2 ^ r) s (ord.getD x 0))
  k : Kp (regsOf Bs tmp acc t2 ptr ctr) (fun j => DW / 8 ≤ j ∧ j < DW / 8 + s * nc) m₀ m

theorem loopS_step {Bs : List Reg} {tmp acc t2 ptr ctr : Reg} {B s nc DW : Nat} {ord : List Nat} {m₀ : M}
    (R : Regs Bs tmp acc t2 ptr ctr) (hF : FitsS Bs s nc ord) (hDb : DW / 8 + s * nc ≤ b.n) (h8 : 8 * nc < 4096)
    (hs : s < 2 ^ 64) {i : Nat} {m : M} (I : LIS (b := b) Bs tmp acc t2 ptr ctr B s nc DW ord m₀ (i + 1) m) :
    T b (.block (bodyS Bs tmp acc t2 ptr ctr nc 7 s ord)) m fun m' =>
      LIS (b := b) Bs tmp acc t2 ptr ctr B s nc DW ord m₀ i m' ∧ (m'.g ctr = 0 ↔ i = 0) := by
  have hi := I.hi
  have hu : DW / 8 + i * nc + nc ≤ b.n := by
    have : i * nc + nc ≤ s * nc := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    omega
  refine T.mono (roundS_ok R hF hu h8 (I.p (by omega)) I.c) fun m' ⟨e, hv, hp, hc, k⟩ => ⟨⟨by omega, hc, ?_, fun h => ?_, fun r hr x hx => ?_, ?_⟩, ?_⟩
  · rw [hv, I.v, Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (s - (i + 1)).succ = s - i by omega]
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [hp (by rw [Nat.succ_mul]; omega), show DW / 8 + (i' + 1) * nc - nc = DW / 8 + (i' + 1 - 1) * nc by
      rw [Nat.succ_mul, Nat.add_sub_cancel]; omega]
  · by_cases hr' : r < s - (i + 1)
    · have h1 : (s - 1 - r) * nc ≥ (i + 1) * nc := Nat.mul_le_mul_right _ (by omega)
      rw [k.w _ (by rw [Nat.succ_mul] at h1; omega), I.w r hr' x hx]
    · have er : s - 1 - r = i := by omega
      rw [er, e x hx, I.v, show s - (i + 1) = r by omega]
  · exact I.k.trans k (fun _ h => h) fun j hj => ⟨by omega, by
      have : i * nc + nc ≤ s * nc := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      omega⟩
  · rw [hc]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro h; rw [h]; rfl

/-- The digits' words of `B = k + c₀` by `progS`, for `k`'s `n` words at `[x0 + kat]`, at `DW`, and a word of zero after
them. -/
theorem progS_ok {Bs : List Reg} {tmp acc t2 ptr ctr : Reg} {n kat c0 nc s DW : Nat} {ord : List Nat} {m : M}
    (R : Regs Bs tmp acc t2 ptr ctr) (hx0 : Reg.x0 ∉ regsOf Bs tmp acc t2 ptr ctr) (hF : FitsS Bs s nc ord)
    (h0 : m.g .x0 = b.base) (hn : n ≤ Bs.length) (hk8 : kat % 8 = 0) (hkb : kat / 8 + n ≤ b.n)
    (hB : wvl m.w (kat / 8) n + c0 < 2 ^ (64 * Bs.length))
    (hD8 : DW % 8 = 0) (hDb : DW / 8 + nc * s < b.n) (hDi : DW + 8 * ((s - 1) * nc) < 4096) (h8 : 8 * nc < 4096)
    (hs : 1 ≤ s) (hs16 : s < 2 ^ 16) :
    T b (progS Bs tmp acc t2 ptr ctr n kat c0 nc 7 s DW ord) m fun m' =>
      (∀ d < nc * s, m'.w (DW / 8 + d) = BitVec.ofNat 64 (hWS (wvl m.w (kat / 8) n + c0) s nc ord d)) ∧
      m'.w (DW / 8 + nc * s) = 0 ∧
      Kp (regsOf Bs tmp acc t2 ptr ctr) (fun j => DW / 8 ≤ j ∧ j ≤ DW / 8 + nc * s) m m' := by
  obtain ⟨-, -, htp, htc, hat, hap, hac, h2p, h2c, hpc, htB, haB, h2B, hpB, hcB, hnd⟩ := R.ne
  have hx := hx0
  simp only [regsOf, List.mem_cons, not_or] at hx
  obtain ⟨xt, xa, x2, xp, xc, xB⟩ := hx
  generalize hBv : wvl m.w (kat / 8) n + c0 = B at hB
  unfold progS pre
  refine T.seq ?_
  rw [List.append_assoc]
  refine T.app (T.mono (loadK_ok Bs n kat m h0 xB hnd hn hk8 (.inr hkb)) fun m1 ⟨e1, k1⟩ => ?_)
  refine T.app (T.mono (addC_ok Bs c0 false m1 hnd htB) fun m2 ⟨e2, k2⟩ => ?_)
  have g2 (r : Reg) (hr : r ∉ tmp :: Bs) : m2.g r = m.g r := (k2.g r hr).trans (k1.g r fun h => hr (List.mem_cons_of_mem _ h))
  have x02 : m2.g .x0 = b.base := (g2 .x0 (by simp only [List.mem_cons, not_or]; exact ⟨xt, xB⟩)).trans h0
  refine T.cons (m' := m2.set ptr (m2.g .x0 + BitVec.ofNat 64 (DW + 8 * ((s - 1) * nc)))) (by simp only [ex, hDi, ite_true])
    (T.cons rfl (T.nil ?_))
  rw [setW16 hs16]
  refine T.seq (T.mono (T.loop (LIS (b := b) Bs tmp acc t2 ptr ctr B s nc DW ord m) (n := s - 1)
    (fun i m' I => loopS_step R hF (by rw [Nat.mul_comm]; omega) h8 (by omega) I) (fun _ h => h) ?_) fun m4 I4 => ?_)
  · rw [show s - 1 + 1 = s by omega]
    refine ⟨Nat.le_refl _, by simp only [M.set, ite_true], ?_, fun _ => ?_, fun r hr => absurd hr (by omega), ?_⟩
    · rw [Nat.sub_self, Nat.pow_zero, Nat.div_one]
      refine (rvl_congr (g := m2.g) fun r hr => ?_).trans ?_
      · exact (ite_eq_right fun e : r = ctr => hcB (e ▸ hr)).trans (ite_eq_right fun e : r = ptr => hpB (e ▸ hr))
      · rw [e2, e1, ← hBv]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact Nat.mod_eq_of_lt (hBv ▸ hB)
    · simp only [M.set, hpc, ite_true, ite_false, x02]
      rw [show DW + 8 * ((s - 1) * nc) = 8 * (DW / 8 + (s - 1) * nc) by omega]
    · refine ⟨fun r hr => ?_, k2.v.trans k1.v, fun j _ => (k2.w j id).trans (k1.w j id)⟩
      simp only [regsOf, List.mem_cons, not_or] at hr
      simp only [M.set, hr.2.2.2.2.1, hr.2.2.2.1, ite_false]
      exact g2 r (by simp only [List.mem_cons, not_or]; exact ⟨hr.1, hr.2.2.2.2.2⟩)
  · have x04 : m4.g .x0 = b.base := (I4.k.g .x0 hx0).trans h0
    refine T.cons rfl (T.cons (by
        simp only [ex]; rw [ix_atN (u := 0) (by simp only [M.set, xa, ite_false]; rw [x04, Nat.mul_zero]; exact (BitVec.add_zero _).symm) (DW / 8 + nc * s) (by omega) (by omega)]; rfl)
      (T.nil ⟨fun d hd => ?_, ?_, ?_⟩))
    · have hne : DW / 8 + d ≠ DW / 8 + nc * s := by omega
      have hds : d / nc < s := Nat.div_lt_of_lt_mul (Nat.mul_comm nc s ▸ hd)
      have hnc : 0 < nc := Nat.pos_of_ne_zero fun h => by subst h; simp at hd
      have hx : d % nc < nc := Nat.mod_lt _ hnc
      have w0 := I4.w (s - 1 - d / nc) (by omega) (d % nc) hx
      rw [show DW / 8 + (s - 1 - (s - 1 - d / nc)) * nc + d % nc = DW / 8 + d by
        rw [show s - 1 - (s - 1 - d / nc) = d / nc by omega, Nat.add_assoc, Nat.div_add_mod'], wordNS_eq] at w0
      simp only [M.put, M.set, Nat.zero_add, hne, ite_false, w0, hWS]
    · simp only [M.put, M.set, Nat.zero_add, ite_true]; rfl
    · refine ⟨fun r hr => ?_, I4.k.v, fun j hj => ?_⟩
      · simp only [regsOf, List.mem_cons, not_or] at hr
        simp only [M.put, M.set, hr.2.1, ite_false]
        exact I4.k.g r (by simp only [regsOf, List.mem_cons, not_or]; exact hr)
      · have h1 : j ≠ DW / 8 + nc * s := by omega
        simp only [M.put, M.set, Nat.zero_add, h1, ite_false]
        exact I4.k.w j (by rw [Nat.mul_comm s nc]; omega)

end

/-! ## Reading the words -/

theorem T.ldr {b : Area} {t n : Reg} {o i : Nat} {is : List Instr} {m : M} {Q : M → Prop} (h : m.ix b n o = some i)
    (k : T b (.block is) (m.set t (m.w i)) Q) : T b (.block (.ldr .x t n o :: is)) m Q :=
  T.cons (by simp only [ex, h, Option.map_some]) k

theorem T.str {b : Area} {t n : Reg} {o i : Nat} {is : List Instr} {m : M} {Q : M → Prop} (h : m.ix b n o = some i)
    (k : T b (.block is) (m.put i (m.g t)) Q) : T b (.block (.str .x t n o :: is)) m Q :=
  T.cons (by simp only [ex, h, Option.map_some]) k

/-- A branch on a register. -/
theorem T.iteZ {b : Area} {r : Reg} {c d : Prog isa} {m : M} {Q : M → Prop} (hc : m.g r = 0 → T b c m Q) (hd : m.g r ≠ 0 → T b d m Q) :
    T b (.ite (.zero .x r) c d) m Q := fun s hs hm => by
  have hv : isa.eval (.zero .x r) s = some (s.gpr r == 0) := congrArg (fun x : BitVec 64 => some (x == 0)) (BitVec.setWidth_eq _)
  have e : m.g r = s.gpr r := by rw [← hm]; rfl
  refine WP.ite _ hv (fun h => hc (e.trans (beq_iff_eq.mp h)) s hs hm) (fun h => hd (fun h' => ?_) s hs hm)
  rw [e] at h'
  rw [h', beq_self_eq_true] at h
  exact absurd h (by decide)

/-- A word's fields: its low byte, its bit `8` and its bits from `16`. -/
theorem dec_w {v f c : Nat} (hv : v < 256) (hf : f < 2) (hc : c < 2 ^ 16) :
    BitVec.ofNat 64 (v + 256 * (f + 256 * c)) &&& 255#64 = BitVec.ofNat 64 v ∧
    BitVec.ofNat 64 (v + 256 * (f + 256 * c)) &&& 63#64 = BitVec.ofNat 64 (v % 64) ∧
    BitVec.ofNat 64 (v + 256 * (f + 256 * c)) >>> 8 &&& 1#64 = BitVec.ofNat 64 f ∧
    BitVec.ofNat 64 (v + 256 * (f + 256 * c)) >>> 16 = BitVec.ofNat 64 c := by
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_and, show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega

/-- Whether to double before digit `d`. -/
def hDf (nc d : Nat) : Nat := if d % nc = 0 ∧ d ≠ 0 then 1 else 0

/-- Digit `d`'s word, as its fields. -/
theorem hW_split (B s nc : Nat) (ord : List Nat) (d : Nat) (h0 : ord.getD 0 0 = 0) :
    hW B s nc ord d = (hIdx B 7 s (ord.getD (d % nc) 0) (s - 1 - d / nc) + 128 * (if hTop B 7 s (ord.getD (d % nc) 0) (s - 1 - d / nc) then 0 else 1)) +
      256 * (hDf nc d + 256 * ord.getD (d % nc) 0) := by
  unfold hW hDf
  by_cases hx : d % nc = 0
  · rw [hx, h0]
    by_cases hd : d = 0 <;> simp [hd]
  · simp only [hx, ite_false, false_and]
    omega

theorem hW_v_lt (B s c r : Nat) : hIdx B 7 s c r + 128 * (if hTop B 7 s c r then 0 else 1) < 256 := by
  have := hIdx_lt B 7 s c r
  split <;> simp only [Nat.reducePow, Nat.reduceSub] at this <;> omega

theorem hW_v_idx (B s c r : Nat) : (hIdx B 7 s c r + 128 * (if hTop B 7 s c r then 0 else 1)) % 64 = hIdx B 7 s c r := by
  have := hIdx_lt B 7 s c r
  split <;> simp only [Nat.reducePow, Nat.reduceSub] at this <;> omega

theorem hW_v_neg (B s c r : Nat) : ((hIdx B 7 s c r + 128 * (if hTop B 7 s c r then 0 else 1)) / 128 = 1) ↔ hTop B 7 s c r = false := by
  have := hIdx_lt B 7 s c r
  cases hTop B 7 s c r <;> simp only [Nat.reducePow, Nat.reduceSub, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, iff_true, iff_false] at this ⊢ <;> omega

theorem hDf_lt (nc d : Nat) : hDf nc d < 2 := by unfold hDf; split <;> omega

end VG.Proof.Weierstrass.AArch64.HambDigits
