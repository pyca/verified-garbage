module

public import VerifiedGarbage.Proof.Fe48.X86_64.DuoSym
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import all Init.Data.Nat.Bitwise.Basic

-- separate module: the checker's soundness holds for any program, and the kernel's checks of one (`P521DuoVal`) build after it

/-!
# Straight-line code on 512-bit vectors of two field elements: the checker is right

What `symRun` says of a program's quadwords, and what it records at the cuts, holds of every run (`symRun_ok`), the
atoms' values being what the registers held (`Run`); and what `eqChk` accepts holds of elements modulo `p`
(`eqChk_ok`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.Duo

open VG.Impl.Fe48.X86_64.Duo

/-! ## Keys -/

theorem key_lt {i j : Nat} (n h : Nat) (hn : n < 64) (hh : h < 2) :
    key i j n h / 128 = (if j ≤ i then 1048576 * i + j else 1048576 * j + i) ∧ key i j n h % 128 / 2 = n ∧ key i j n h % 2 = h := by
  unfold key
  cases e : Nat.ble j i
  · have : ¬ j ≤ i := fun h => by rw [Nat.ble_eq_true_of_le h] at e; cases e
    simp only [Bool.cond_false, this, ↓reduceIte]; omega
  · have := Nat.le_of_ble_eq_true e
    simp only [Bool.cond_true, this, ↓reduceIte]; omega

theorem pv_key (A : Nat → Nat) {i j n h : Nat} (hi : i < 1048576) (hj : j < 1048576) (hn : n < 64) (hh : h < 2) :
    pv A (key i j n h / 128) = av A i * av A j := by
  rw [(key_lt n h hn hh).1]
  unfold pv
  split
  · rw [show (1048576 * i + j) / 1048576 = i by omega, show (1048576 * i + j) % 1048576 = j by omega]
  · rw [show (1048576 * j + i) / 1048576 = j by omega, show (1048576 * j + i) % 1048576 = i by omega, Nat.mul_comm]

theorem kv_key (A : Nat → Nat) {i j n h : Nat} (hi : i < 1048576) (hj : j < 1048576) (hn : n < 64) (hh : h < 2) :
    kv A (key i j n h) = if n = 0 then av A i * av A j
      else if h = 1 then av A i * av A j / 2 ^ n else av A i * av A j % 2 ^ n := by
  unfold kv
  rw [pv_key A hi hj hn hh, (key_lt n h hn hh).2.1, (key_lt n h hn hh).2.2]

theorem av_one (A : Nat → Nat) : av A one = 1 := by simp [av]

theorem kv_plain (A : Nat → Nat) {i : Nat} (hi : i < 1048576) : kv A (key i one 0 0) = av A i := by
  rw [kv_key A hi (by decide) (by decide) (by decide), ite_eq_left_iff.2 (fun h => absurd rfl h), av_one, Nat.mul_one]

/-- What is added to both sides goes. -/
theorem mod_cancel {a b w p : Nat} (h : (a + w) % p = (b + w) % p) : a % p = b % p := by
  have go : ∀ {a b : Nat}, b ≤ a → (a + w) % p = (b + w) % p → a % p = b % p := by
    intro a b hab h
    have h := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [Nat.add_sub_add_right] at h
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
    rw [show a = b + p * q by omega, Nat.add_mul_mod_self_left]
  rcases Nat.le_total b a with h' | h'
  · exact go h' h
  · exact (go h' h.symm).symm

/-! ## Quadwords -/

section
variable {p : Nat} {A : Nat → Nat}

theorem good_c (c : Nat) : Good p A (.c c) c := by
  have e : ev A (bif Nat.beq c 0 then [] else [(key one one 0 0, c)]) = c := by
    cases h : Nat.beq c 0
    · simp only [Bool.cond_false, ev, kv_plain A (show one < 1048576 by decide), av_one]; omega
    · simp only [Bool.cond_true, ev]; exact (Nat.eq_of_beq_eq_true h).symm
  exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => e.symm, by rw [e]⟩

theorem good_ex {lo hi v : Nat} {f : List (Nat × Nat)} (h1 : lo ≤ v) (h2 : v ≤ hi) (h : v = ev A f) (ex : Bool) :
    Good p A (.sv lo hi ex f) v := ⟨h1, h2, fun _ => h, by rw [← h]⟩

theorem good_add {x y : Q} {v w : BitVec 64} (hx : Good p A x v.toNat) (hy : Good p A y w.toNat) :
    Good p A (x.add y) (v + w).toNat := by
  match x, y with
  | .top, _ => trivial
  | .sv .., .top => trivial
  | .sv l h e f, .sv l' h' e' f' =>
    simp only [Q.add]
    cases hb : Nat.ble (h + h' + 1) 18446744073709551616
    · trivial
    · have hb := Nat.le_of_ble_eq_true hb
      obtain ⟨a1, a2, a3, a4⟩ := hx
      obtain ⟨b1, b2, b3, b4⟩ := hy
      have hv : (v + w).toNat = v.toNat + w.toNat := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [Bool.cond_true, Good, ev_merge, hv]
      refine ⟨by omega, by omega, fun h => ?_, by rw [Nat.add_mod, a4, b4, ← Nat.add_mod]⟩
      rw [Bool.and_eq_true] at h
      rw [a3 h.1, b3 h.2]

theorem good_sub (hp : 0 < p) {x y : Q} {v w : BitVec 64} (hx : Good p A x v.toNat) (hy : Good p A y w.toNat) :
    Good p A (x.sub p y) (v - w).toNat := by
  match x, y with
  | .top, _ => trivial
  | .sv .., .top => trivial
  | .sv l h e f, .sv l' h' e' f' =>
    simp only [Q.sub]
    cases hb : Nat.ble h' l
    · trivial
    · have hb := Nat.le_of_ble_eq_true hb
      obtain ⟨a1, a2, a3, a4⟩ := hx
      obtain ⟨b1, b2, b3, b4⟩ := hy
      have hv : (v - w).toNat = v.toNat - w.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 (by omega))
      simp only [Bool.cond_true, Good, ev_merge, hv]
      refine ⟨by omega, by omega, fun h => Bool.noConfusion h, ?_⟩
      have hn := ev_neg A hp f'
      -- `(v - w) + w ≡ f`, and `neg f' + f' ≡ 0`
      have e1 : (v.toNat - w.toNat + w.toNat) % p = ev A f % p := by rw [Nat.sub_add_cancel (by omega), a4]
      have e2 : (ev A f + ev A (mapC (neg p) f') + w.toNat) % p = ev A f % p := by
        rw [Nat.add_assoc, Nat.add_mod, Nat.add_mod (ev A (mapC (neg p) f')), b4, ← Nat.add_mod (ev A (mapC (neg p) f')),
          hn, Nat.add_zero, Nat.mod_mod]
      exact mod_cancel (e1.trans e2.symm)

theorem good_shl {x : Q} {v : BitVec 64} {n : Nat} (hx : Good p A x v.toNat) : Good p A (x.shl n) (v <<< n).toNat := by
  match x with
  | .top => trivial
  | .sv l h e f =>
    simp only [Q.shl]
    cases h0 : Nat.beq n 0
    · cases hb : Nat.ble (h * 2 ^ n + 1) 18446744073709551616
      · trivial
      · have hb := Nat.le_of_ble_eq_true hb
        obtain ⟨a1, a2, a3, a4⟩ := hx
        have hm : v.toNat * 2 ^ n ≤ h * 2 ^ n := Nat.mul_le_mul_right _ a2
        have hv : (v <<< n).toNat = v.toNat * 2 ^ n := by
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
        simp only [Bool.cond_true, Bool.cond_false, Good, ev_mul, hv]
        exact ⟨Nat.mul_le_mul_right _ a1, hm, fun h => by rw [← a3 h, Nat.mul_comm],
          by rw [Nat.mul_comm, Nat.mul_mod, a4, ← Nat.mul_mod]⟩
    · have := Nat.eq_of_beq_eq_true h0; subst this
      simpa using hx

theorem mono_ok {f : List (Nat × Nat)} {i c : Nat} (h : mono f = some (i, c)) : ev A f = c * av A i ∧ i < 1048576 := by
  match f with
  | [] => cases h
  | _ :: _ :: _ => cases h
  | [(k, d)] =>
    simp only [mono] at h
    cases hb : Nat.beq k (key (k / 134217728) one 0 0) && Nat.ble (k / 134217728) one
    · rw [hb] at h
      cases hb' : Nat.beq k (key (k / 128 % 1048576) one 0 0)
      · rw [hb'] at h; cases h
      · rw [hb'] at h
        simp only [Bool.cond_true, Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hi : k / 128 % 1048576 < 1048576 := Nat.mod_lt _ (by decide)
        refine ⟨?_, hi⟩
        have := Nat.eq_of_beq_eq_true hb'
        rw [ev, ev, this, kv_plain A hi, ← this, Nat.add_zero]
    · rw [hb] at h
      simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Bool.and_eq_true] at hb
      have he := Nat.eq_of_beq_eq_true hb.1
      have hi : k / 134217728 < 1048576 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hb.2)
      refine ⟨?_, hi⟩
      rw [ev, ev, Nat.add_zero]; congr 1; exact (congrArg _ he).trans (kv_plain A hi)

theorem divs_ok {m : Nat} {f : List (Nat × Nat)} (h : divs m f = true) :
    ev A f = m * ev A (mapC (fun c => c / m) f) := by
  induction f with
  | nil => simp [ev, mapC]
  | cons a t ih =>
    obtain ⟨k, c⟩ := a
    simp only [divs] at h
    cases hb : Nat.beq (c % m) 0
    · rw [hb] at h; cases h
    · rw [hb] at h
      have hc := Nat.eq_of_beq_eq_true hb
      simp only [ev, mapC, ih h, Nat.mul_add, ← Nat.mul_assoc]
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc)]

theorem good_shr {x : Q} {v : BitVec 64} {n : Nat} (hx : Good p A x v.toNat) : Good p A (x.shr n) (v >>> n).toNat := by
  match x with
  | .top => trivial
  | .sv l h e f =>
    simp only [Q.shr]
    have hv : (v >>> n).toNat = v.toNat / 2 ^ n := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    cases h0 : Nat.beq n 0
    · cases e
      · trivial
      obtain ⟨a1, a2, a3, a4⟩ := hx
      have a3 := a3 rfl
      have hl := Nat.div_le_div_right (c := 2 ^ n) a1
      have hh := Nat.div_le_div_right (c := 2 ^ n) a2
      rw [hv]
      cases hd : divs (2 ^ n) f
      · simp only [Bool.not_true, Bool.cond_false]
        cases hm : mono f with
        | none => trivial
        | some ic =>
          obtain ⟨i, c⟩ := ic
          simp only
          cases hb : Nat.beq c 1 && Nat.ble n 63
          · trivial
          · rw [Bool.and_eq_true] at hb
            obtain ⟨e1, e2⟩ := hb
            have e1 := Nat.eq_of_beq_eq_true e1; subst e1
            have e2 := Nat.le_of_ble_eq_true e2
            obtain ⟨m1, m2⟩ := mono_ok (A := A) hm
            refine good_ex hl hh ?_ true
            have hn : n ≠ 0 := fun h => by subst h; cases h0
            rw [ev, ev, kv_key A m2 (by decide) (by omega) (by decide), ite_eq_right_iff.2 (fun h => absurd h hn),
              ite_eq_left_iff.2 (fun h => absurd rfl h), av_one, a3, m1]
            simp
      · simp only [Bool.not_true, Bool.cond_false, Bool.cond_true]
        refine good_ex hl hh ?_ true
        rw [a3, divs_ok hd, Nat.mul_div_cancel_left _ (Nat.two_pow_pos n)]
    · have := Nat.eq_of_beq_eq_true h0; subst this
      simpa using hx

theorem cst_ok {x : Q} {c v : Nat} (h : x.cst = some c) (hx : Good p A x v) : v = c := by
  match x with
  | .top => cases h
  | .sv l h' e f =>
    simp only [Q.cst] at h
    cases hb : Nat.beq l h'
    · rw [hb] at h; cases h
    · rw [hb] at h
      simp only [Bool.cond_true, Option.some.injEq] at h
      have := Nat.eq_of_beq_eq_true hb
      have h1 := hx.1; have h2 := hx.2.1; omega

theorem low_ok {x m y : Q} {n : Nat} {v w : BitVec 64} (h : x.low m = some (n, y)) (hx : Good p A x v.toNat)
    (hm : Good p A m w.toNat) :
    Good p A y (v.toNat % 2 ^ n) ∧ (v &&& w).toNat = v.toNat % 2 ^ n ∧ n ≤ 63 := by
  unfold Q.low at h
  cases hc : m.cst with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    simp only at h
    have hw := cst_ok hc hm
    revert h
    generalize Nat.log2 (c + 1) = k
    intro h
    cases hb : Nat.beq (2 ^ k) (c + 1) && (Nat.ble 1 k && Nat.ble k 63)
    · rw [hb] at h; cases h
    rw [hb] at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at hb
    obtain ⟨e1, e2, e3⟩ := hb
    have e1 := Nat.eq_of_beq_eq_true e1
    have e2 := Nat.le_of_ble_eq_true e2
    have e3 := Nat.le_of_ble_eq_true e3
    simp only [Bool.cond_true] at h
    split at h
    · rename_i l hh f
      cases hf : mono f with
      | none => rw [hf] at h; cases h
      | some ic =>
        obtain ⟨i, d⟩ := ic
        rw [hf] at h
        simp only at h
        cases hd : Nat.beq d 1
        · rw [hd] at h; cases h
        rw [hd] at h
        have hd := Nat.eq_of_beq_eq_true hd; subst hd
        simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨m1, m2⟩ := mono_ok (A := A) hf
        have hv := hx.2.2.1 rfl
        have hlt := Nat.mod_lt v.toNat (Nat.two_pow_pos k)
        refine ⟨good_ex (Nat.zero_le _) (by omega) ?_ true, ?_, e3⟩
        · rw [ev, ev, kv_key A m2 (by decide) (by omega) (by decide), ite_eq_right_iff.2 (fun h => by omega),
            ite_eq_right_iff.2 (fun h => by cases h), av_one, hv, m1]
          simp
        · rw [BitVec.toNat_and, hw, show c = 2 ^ k - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]
    · cases h

theorem good_andor {m x c : Q} {vm v vc : BitVec 64} (hm : Good p A m vm.toNat) (hx : Good p A x v.toNat)
    (hc : Good p A c vc.toNat) : Good p A (m.andor x c) ((vm &&& v) ||| vc).toNat := by
  unfold Q.andor
  cases hl : x.low m with
  | none => trivial
  | some ny =>
    obtain ⟨n, y⟩ := ny
    cases hcc : c.cst with
    | none => trivial
    | some k =>
      simp only
      cases hb : Nat.beq (k % 2 ^ n) 0
      · trivial
      · have hb := Nat.eq_of_beq_eq_true hb
        obtain ⟨g, e, hn⟩ := low_ok hl hx hm
        have hk := cst_ok hcc hc
        have hlt := Nat.mod_lt v.toNat (Nat.two_pow_pos n)
        have e' : (vm &&& v) ||| vc = (v &&& vm) + vc := by
          rw [BitVec.and_comm]
          apply BitVec.eq_of_toNat_eq
          have ho : (v &&& vm).toNat ||| vc.toNat = (v &&& vm).toNat + vc.toNat := by
            rw [e, hk]
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hb
            rw [hq, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hlt, Nat.add_comm]
          have := (v &&& vm ||| vc).isLt
          rw [BitVec.toNat_or, ho] at this
          rw [BitVec.toNat_or, ho, BitVec.toNat_add, Nat.mod_eq_of_lt this]
        simp only [Bool.cond_true]
        rw [e']
        refine good_add (by rw [e]; exact g) (by rw [hk]; exact good_c k)

theorem good_cons {x : Q} {v w : BitVec 64} {h k c : Nat} (hx : Good p A x v.toNat)
    (hy : Good p A (.sv 0 h true [(k, c)]) w.toNat) : Good p A (x.cons h k c) (v + w).toNat := by
  match x with
  | .top => trivial
  | .sv l h' e f =>
    simp only [Q.cons]
    cases hb : Nat.ble (h' + h + 1) 18446744073709551616
    · trivial
    · have hb := Nat.le_of_ble_eq_true hb
      obtain ⟨a1, a2, a3, a4⟩ := hx
      obtain ⟨_, b2, b3, b4⟩ := hy
      have hv : (v + w).toNat = v.toNat + w.toNat := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have hw : w.toNat = c * kv A k := by rw [b3 rfl, ev, ev, Nat.add_zero]
      simp only [Bool.cond_true, Good, ev, hv]
      refine ⟨by omega, by omega, fun h => ?_, by rw [hw, Nat.add_mod, a4, ← Nat.add_mod, Nat.add_comm]⟩
      rw [a3 h, hw, Nat.add_comm]

theorem good_madd {hi : Bool} {d x y : Q} {vd v w : BitVec 64} (hd : Good p A d vd.toNat) (hx : Good p A x v.toNat)
    (hy : Good p A y w.toNat) : Good p A (Q.madd hi d x y) (maddQ hi vd v w).toNat := by
  unfold Q.madd
  split
  · rename_i l h f l' h' f'
    cases hf : mono f with
    | none => trivial
    | some ic =>
      cases hf' : mono f' with
      | none => trivial
      | some jc =>
        obtain ⟨i, c⟩ := ic
        obtain ⟨j, c'⟩ := jc
        obtain ⟨m1, m2⟩ := mono_ok (A := A) hf
        obtain ⟨n1, n2⟩ := mono_ok (A := A) hf'
        have hv := hx.2.2.1 rfl
        have hw := hy.2.2.1 rfl
        have hv' := hx.2.1
        have hw' := hy.2.1
        simp only
        generalize Nat.log2 (c * c') = s
        cases hb : Nat.beq (2 ^ s) (c * c') && Nat.ble s 8 && Nat.ble h 4503599627370495 && Nat.ble h' 4503599627370495
        · trivial
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hb
        obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hb
        have e1 := Nat.eq_of_beq_eq_true e1
        have e2 := Nat.le_of_ble_eq_true e2
        have e3 := Nat.le_of_ble_eq_true e3
        have e4 := Nat.le_of_ble_eq_true e4
        have hP : v.toNat * w.toNat = 2 ^ s * (av A i * av A j) := by rw [hv, hw, m1, n1, e1]; ac_rfl
        have h52 : (2 : Nat) ^ 52 = 2 ^ s * 2 ^ (52 - s) := by rw [← Nat.pow_add]; congr 1; omega
        have hs := Nat.two_pow_pos s
        have mv : v.toNat % 2 ^ 52 = v.toNat := Nat.mod_eq_of_lt (by omega)
        have mw : w.toNat % 2 ^ 52 = w.toNat := Nat.mod_eq_of_lt (by omega)
        have hle : v.toNat * w.toNat ≤ h * h' := Nat.mul_le_mul hv' hw'
        have hle' : h * h' ≤ 4503599627370495 * 4503599627370495 := Nat.mul_le_mul e3 e4
        cases hi
        · simp only [Bool.cond_true, Bool.cond_false, maddQ, Bool.false_eq_true, ↓reduceIte, mv, mw]
          refine good_cons hd ?_
          have hlt := Nat.mod_lt (v.toNat * w.toNat) (Nat.two_pow_pos 52)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          refine good_ex (Nat.zero_le _) (by omega) ?_ true
          rw [ev, ev, kv_key A m2 n2 (by omega) (by decide), ite_eq_right_iff.2 (fun h => by omega),
            ite_eq_right_iff.2 (fun h => by cases h), hP, h52, Nat.mul_mod_mul_left, e1, Nat.add_zero]
        · simp only [Bool.cond_true, maddQ, ↓reduceIte, mv, mw]
          refine good_cons hd ?_
          have hdv : v.toNat * w.toNat / 2 ^ 52 ≤ h * h' / 4503599627370496 := Nat.div_le_div_right hle
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          refine good_ex (Nat.zero_le _) hdv ?_ true
          rw [ev, ev, kv_key A m2 n2 (by omega) (by decide), ite_eq_right_iff.2 (fun h => by omega),
            ite_eq_left_iff.2 (fun h => absurd rfl h), hP, h52, Nat.mul_div_mul_left _ _ hs, Nat.one_mul, Nat.add_zero]
  · trivial

end

/-! ## Programs -/

theorem nth_len {α : Type} (d : α) : ∀ (l : List α) (n : Nat), l.length ≤ n → nth d l n = d
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | _ :: l, n + 1, h => nth_len d l n (by simpa using h)

theorem nth_set {α : Type} (d : α) (l : List α) (i : Nat) (v : α) (n : Nat) (h : n < l.length ∨ n ≠ i) :
    nth d (l.set i v) n = if n = i then v else nth d l n := by
  induction l generalizing i n with
  | nil => rcases h with h | h
           · cases h
           · simp [nth, h]
  | cons a l ih =>
    cases i <;> cases n
    · simp [nth]
    · simp [nth]
    · simp [nth]
    · rename_i i n
      simp only [List.set_cons_succ, nth, Nat.add_right_cancel_iff]
      exact ih i n (by simpa using h)

theorem nth_l8 (f : Nat → Q) {j : Nat} (hj : j < 8) : nth .top (l8 f) j = f j := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem nth_atoms (l : List Q) (a j : Nat) : nth .top (atoms a l) j = atomQ (a + j) (nth .top l j) := by
  induction l generalizing a j with
  | nil => rfl
  | cons x l ih =>
    cases j with
    | zero => rfl
    | succ j => simp only [atoms, nth, ih]; congr 1; omega

section
variable {p : Nat} {A : Nat → Nat}

/-- What is known of quadwords holds. -/
def GoodL (p : Nat) (A : Nat → Nat) (l : List (List Q)) (f : Nat → Nat → BitVec 64) : Prop :=
  ∀ a j, j < 8 → Good p A (SS.q l a j) (f a j).toNat

/-- What was recorded holds of the atoms. -/
def GoodD (p : Nat) (A : Nat → Nat) (D : Defs) : Prop := ∀ d ∈ D, ∀ j < 8, Good p A (nth .top d.2 j) (A (d.1 + j))

theorem GoodL.set {l : List (List Q)} {f : Nat → Nat → BitVec 64} (h : GoodL p A l f) (i : Nat) (v : List Q)
    {w : Nat → BitVec 64} (hv : ∀ j < 8, Good p A (nth .top v j) (w j).toNat) : GoodL p A (l.set i v) (upd f i w) := by
  intro a j hj
  unfold SS.q upd
  by_cases ha : a < l.length ∨ a ≠ i
  · rw [nth_set _ _ _ _ _ ha]
    split
    · exact hv j hj
    · exact h a j hj
  · rw [nth_len _ (l.set i v) a (by rw [List.length_set]; omega)]
    exact trivial

/-- The quadwords an instruction names are there. -/
def bcOk : DI → Bool
  | .bc2 _ _ l => decide (l < 4)
  | .bc1 _ _ q => decide (q < 8)
  | .align _ _ _ n => decide (n < 8)
  | _ => true

/-- An instruction's quadwords and register are there. -/
def diOk (i : DI × Bool) : Bool := bcOk i.1 && (match i.1 with | .st .. => true | j => decide (dst j < 32))

/-- The constant vectors, as numbers. -/
def ConstsQ (C : Nat → Nat → BitVec 64) (K : List (List Nat)) : Prop :=
  ∀ c j, j < 8 → (C c j).toNat = nth 0 (nth [] K c) j

theorem good_val (hp : 0 < p) {C : Nat → Nat → BitVec 64} {K : List (List Nat)} (hC : ConstsQ C K) {s : SS} {u : MS}
    (hr : GoodL p A s.r u.r) (hm : GoodL p A s.m u.m) (i : DI)
    (hi : ∀ r a, i ≠ .st r a) {j : Nat} (hj : j < 8) (hbc : bcOk i = true) :
    Good p A (symVal p K s i j) (val C u i j).toNat := by
  have h4 : j % 4 < 4 := Nat.mod_lt _ (by decide)
  have hmask : ∀ (o : Bool) {x y : Q} {v w : BitVec 64}, Good p A x v.toNat → Good p A y w.toNat →
      Good p A (bif isM o j then x else y) (if isM o j then v else w).toNat := by
    intro o x y v w hx hy
    cases isM o j
    · exact hy
    · exact hx
  have hcst : ∀ c, Good p A (.c (nth 0 (nth [] K c) j)) (C c j).toNat := fun c => by rw [hC c j hj]; exact good_c _
  cases i with
  | mov d a => exact hr a j hj
  | zero d => exact good_c 0
  | add d a b => exact good_add (hr a j hj) (hr b j hj)
  | sub d a b => exact good_sub hp (hr a j hj) (hr b j hj)
  | addM o d a b => exact hmask o (good_add (hr a j hj) (hr b j hj)) (hr d j hj)
  | subM o d a b => exact hmask o (good_sub hp (hr a j hj) (hr b j hj)) (hr d j hj)
  | blend o d a b => exact hmask o (hr b j hj) (hr a j hj)
  | perm d a n => exact hr a _ (by have := Nat.mod_lt (n / 4 ^ (j % 4)) (show 4 > 0 by decide); omega)
  | perm2 d a b =>
    simp only [symVal, val]
    cases hc : (SS.q s.r d j).cst with
    | none => trivial
    | some x =>
      have hx := cst_ok hc (hr d j hj)
      rw [hx]
      simp only
      cases hb : Nat.ble (x % 16 + 1) 8
      · have : ¬ x % 16 < 8 := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; cases hb
        rw [ite_eq_right this]; exact hr b _ (by omega)
      · have := Nat.le_of_ble_eq_true hb
        rw [ite_eq_left (show _ < _ from this)]; exact hr a _ (by omega)
  | align d a b n =>
    simp only [symVal, val]
    simp only [bcOk, decide_eq_true_eq] at hbc
    cases hb : Nat.ble (j + n + 1) 8
    · have : ¬ j + n < 8 := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; cases hb
      rw [ite_eq_right this]; exact hr a _ (by omega)
    · have := Nat.le_of_ble_eq_true hb
      rw [ite_eq_left (show _ < _ from this)]; exact hr b _ (by omega)
  | andor d a b => exact good_andor (hr d j hj) (hr a j hj) (hr b j hj)
  | madd h d a b => exact good_madd (hr d j hj) (hr a j hj) (hr b j hj)
  | shl d a n => exact good_shl (hr a j hj)
  | shr d a n => exact good_shr (hr a j hj)
  | shlv d a b =>
    simp only [symVal, val]
    cases hc : (SS.q s.r b j).cst with
    | none => trivial
    | some x => rw [cst_ok hc (hr b j hj)]; exact good_shl (hr a j hj)
  | shrv d a b =>
    simp only [symVal, val]
    cases hc : (SS.q s.r b j).cst with
    | none => trivial
    | some x => rw [cst_ok hc (hr b j hj)]; exact good_shr (hr a j hj)
  | ldc d c => exact hcst c
  | addc d a c => exact good_add (hr a j hj) (hcst c)
  | andc d a c =>
    simp only [symVal, val]
    cases hc : (SS.q s.r a j).low (.c (nth 0 (nth [] K c) j)) with
    | none => trivial
    | some ny =>
      obtain ⟨n, y⟩ := ny
      obtain ⟨g, e, _⟩ := low_ok hc (hr a j hj) (hcst c)
      simp only; rw [e]; exact g
  | st r a => exact absurd rfl (hi r a)
  | ld d r => exact hm r j hj
  | bc2 d r l =>
    simp only [bcOk, decide_eq_true_eq] at hbc
    exact hm r _ (by omega)
  | bc1 d r q =>
    simp only [bcOk, decide_eq_true_eq] at hbc
    exact hm r _ hbc

theorem good_maddV {hi : Bool} : ∀ {D X Y : List Q} {j : Nat} {vd v w : BitVec 64}, Good p A (nth .top D j) vd.toNat →
    Good p A (nth .top X j) v.toNat → Good p A (nth .top Y j) w.toNat →
    Good p A (nth .top (maddV hi D X Y) j) (maddQ hi vd v w).toNat
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _, _, _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, 0, _, _, _, hd, hx, hy => good_madd hd hx hy
  | _ :: D, _ :: X, _ :: Y, j + 1, _, _, _, hd, hx, hy => good_maddV (D := D) (X := X) (Y := Y) (j := j) hd hx hy

theorem good_addV : ∀ {X Y : List Q} {j : Nat} {v w : BitVec 64}, Good p A (nth .top X j) v.toNat →
    Good p A (nth .top Y j) w.toNat → Good p A (nth .top (addV X Y) j) (v + w).toNat
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _, _ => trivial
  | _ :: _, _ :: _, 0, _, _, hx, hy => good_add hx hy
  | _ :: X, _ :: Y, j + 1, _, _, hx, hy => good_addV (X := X) (Y := Y) (j := j) hx hy

theorem good_vec (hp : 0 < p) {C : Nat → Nat → BitVec 64} {K : List (List Nat)} (hC : ConstsQ C K) {s : SS} {u : MS}
    (hr : GoodL p A s.r u.r) (hm : GoodL p A s.m u.m) (i : DI)
    (hi : ∀ r a, i ≠ .st r a) {j : Nat} (hj : j < 8) (hbc : bcOk i = true) :
    Good p A (nth .top (symVec p K s i) j) (val C u i j).toNat := by
  unfold symVec
  split
  · rename_i h d a b
    exact good_maddV (hr d j hj) (hr a j hj) (hr b j hj)
  · rename_i d a b
    exact good_addV (hr a j hj) (hr b j hj)
  · rw [nth_l8 _ hj]; exact good_val hp hC hr hm _ hi hj hbc

theorem good_atomQ {x : Q} {v a : Nat} (ha : a < one) (hx : Good p A x v) (hv : A a = v) : Good p A (atomQ a x) v := by
  cases x with
  | top => trivial
  | sv l h e f =>
    refine good_ex hx.1 hx.2.1 ?_ true
    rw [ev, ev, kv_plain A (Nat.lt_succ_of_lt ha), av, ite_eq_right (Nat.ne_of_lt ha), hv, Nat.one_mul, Nat.add_zero]

theorem symRun_ok (hp : 0 < p) {C : Nat → Nat → BitVec 64} {K : List (List Nat)} (hC : ConstsQ C K) :
    ∀ (is : List (DI × Bool)) (t : Nat) (s : SS) (D : Defs) (u : MS), is.all diOk = true → t + is.length ≤ 4095 →
      GoodL p A s.r u.r → GoodL p A s.m u.m → GoodD p A D →
      (∀ k < is.length, ∀ r < 32, ∀ j < 8,
        A (256 * (t + k) + 8 * r + j) = ((trace C u (is.map Prod.fst) k).r r j).toNat) →
      GoodL p A (symRun p K t s D is).1.r (run C u (is.map Prod.fst)).r ∧
        GoodL p A (symRun p K t s D is).1.m (run C u (is.map Prod.fst)).m ∧ GoodD p A (symRun p K t s D is).2
  | [], _, _, _, _, _, _, hr, hm, hD, _ => ⟨hr, hm, hD⟩
  | (i, cut) :: is, t, s, D, u, hok, ht, hr, hm, hD, hA => by
    rw [List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨h1, hok⟩ := hok
    rw [List.length_cons] at ht
    have hA' : ∀ k < is.length, ∀ r < 32, ∀ j < 8,
        A (256 * (t + 1 + k) + 8 * r + j) = ((trace C (step C u i) (is.map Prod.fst) k).r r j).toNat := by
      intro k hk r h j hj
      have := hA (k + 1) (by rw [List.length_cons]; omega) r h j hj
      rw [show t + 1 + k = t + (k + 1) by omega]; exact this
    have hA0 : ∀ r < 32, ∀ j < 8, A (256 * t + 8 * r + j) = ((step C u i).r r j).toNat := by
      intro r h j hj
      have := hA 0 (by rw [List.length_cons]; omega) r h j hj
      rwa [Nat.add_zero] at this
    have next : ∀ (s' : SS) (D' : Defs), symStep p K t s D (i, cut) = (s', D') → GoodL p A s'.r (step C u i).r →
        GoodL p A s'.m (step C u i).m → GoodD p A D' → GoodL p A (symRun p K t s D ((i, cut) :: is)).1.r
          (run C u (((i, cut) :: is).map Prod.fst)).r ∧ GoodL p A (symRun p K t s D ((i, cut) :: is)).1.m
          (run C u (((i, cut) :: is).map Prod.fst)).m ∧ GoodD p A (symRun p K t s D ((i, cut) :: is)).2 := by
      intro s' D' e hr' hm' hD'
      simp only [symRun, e, List.map_cons, run, List.foldl_cons]
      exact symRun_ok hp hC is (t + 1) s' D' _ hok (by omega) hr' hm' hD' hA'
    unfold diOk at h1
    rw [Bool.and_eq_true] at h1
    obtain ⟨hbc, hds⟩ := h1
    by_cases hst : ∃ r a, i = .st r a
    · obtain ⟨r, a, rfl⟩ := hst
      exact next _ _ rfl hr (hm.set r _ fun j hj => hr a j hj) hD
    · have hst : ∀ r a, i ≠ .st r a := fun r a h => hst ⟨r, a, h⟩
      have hd : dst i < 32 := by
        cases i <;> first | exact of_decide_eq_true hds | exact absurd rfl (hst _ _)
      have e : step C u i = { u with r := upd u.r (dst i) (val C u i) } := by
        cases i <;> first | rfl | exact absurd rfl (hst _ _)
      have hv : ∀ j < 8, Good p A (nth .top (symVec p K s i) j) (val C u i j).toNat := fun j hj =>
        good_vec hp hC hr hm i hst hj hbc
      have es : symStep p K t s D (i, cut) =
          bif cut then ({ s with r := s.r.set (dst i) (atoms (256 * t + 8 * dst i) (symVec p K s i)) },
            (256 * t + 8 * dst i, symVec p K s i) :: D)
          else ({ s with r := s.r.set (dst i) (symVec p K s i) }, D) := by
        cases i <;> first | rfl | exact absurd rfl (hst _ _)
      have hAv : ∀ j < 8, A (256 * t + 8 * dst i + j) = (val C u i j).toNat := fun j hj => by
        rw [hA0 _ hd j hj, e]; simp only [upd, ↓reduceIte]
      cases cut
      · exact next _ _ es (by rw [e]; exact hr.set _ _ hv) (by rw [e]; exact hm) hD
      · refine next _ _ es (by
          rw [e]
          refine hr.set _ _ fun j hj => ?_
          rw [nth_atoms]
          exact good_atomQ (by unfold one; omega) (hv j hj) (hAv j hj)) (by rw [e]; exact hm) ?_
        intro d hd' j hj
        rcases List.mem_cons.1 hd' with rfl | hd'
        · rw [hAv j hj]; exact hv j hj
        · exact hD d hd' j hj

/-! ## The atoms of a run -/

/-- The atoms' values in a run of the program `is` from `u`: number `8 r + j` is quadword `j` of register `r` at the
start, `256 (k + 1) + 8 r + j` after instruction `k`, and `524288 + 8 r + j` of row `r` at the start. -/
def atomsOf (C : Nat → Nat → BitVec 64) (u : MS) (is : List DI) (x : Nat) : Nat :=
  if x < 256 then (u.r (x / 8) (x % 8)).toNat
  else if x < 524288 then ((trace C u is (x / 256 - 1)).r (x / 8 % 32) (x % 8)).toNat
  else (u.m ((x - 524288) / 8) (x % 8)).toNat

/-- The quadwords with bounds are in them. -/
def InB (L : List (List (Option (Nat × Nat)))) (f : Nat → Nat → BitVec 64) : Prop :=
  ∀ a j b, j < 8 → nth none (nth [] L a) j = some b → b.1 ≤ (f a j).toNat ∧ (f a j).toNat ≤ b.2

theorem good_start {L : List (List (Option (Nat × Nat)))} {f : Nat → Nat → BitVec 64} (h : InB L f) (a : Nat)
    (ha : a + 8 * L.length ≤ one) (hA : ∀ r < L.length, ∀ j < 8, A (a + 8 * r + j) = (f r j).toNat) :
    GoodL p A (start a L) f := by
  induction L generalizing a f with
  | nil => intro r j _; exact trivial
  | cons l L ih =>
    rw [List.length_cons] at ha
    intro r j hj
    cases r with
    | zero =>
      show Good p A (nth .top (atoms a _) j) _
      rw [nth_atoms]
      have hm : ∀ (l : List (Option (Nat × Nat))) (j : Nat), nth .top (l.map bdQ) j = bdQ (nth none l j) := by
        intro l
        induction l with
        | nil => intro j; rfl
        | cons x l ih => intro j; cases j with
          | zero => rfl
          | succ j => exact ih j
      rw [hm]
      cases hb : nth none l j with
      | none => trivial
      | some b =>
        obtain ⟨h1, h2⟩ := h 0 j b hj hb
        have := hA 0 (by simp) j hj
        refine good_ex h1 h2 ?_ true
        rw [ev, ev, kv_plain A (by unfold one at ha; omega), av, ite_eq_right (by unfold one at ha ⊢; omega)]
        simp only [Nat.mul_zero, Nat.add_zero] at this
        omega
    | succ r =>
      exact ih (f := fun r => f (r + 1)) (fun a j b hj hb => h (a + 1) j b hj hb) (a + 8) (by omega)
        (fun r hr j hj => by rw [← hA (r + 1) (by rw [List.length_cons]; omega) j hj]; congr 1; omega) r j hj

/-- What the checker says of a run. -/
theorem run_sym (hp : 0 < p) {C : Nat → Nat → BitVec 64} {K : List (List Nat)} (hC : ConstsQ C K)
    {is : List (DI × Bool)} (hok : is.all diOk = true) (hl : is.length ≤ 2046) {u : MS}
    {R M : List (List (Option (Nat × Nat)))} (hR : R.length ≤ 32) (hM : M.length ≤ 1024) (hr : InB R u.r)
    (hm : InB M u.m) :
    let A := atomsOf C u (is.map Prod.fst)
    let S := symRun p K 1 ⟨start 0 R, start 524288 M⟩ [] is
    GoodL p A S.1.r (run C u (is.map Prod.fst)).r ∧ GoodL p A S.1.m (run C u (is.map Prod.fst)).m ∧ GoodD p A S.2 := by
  intro A S
  refine symRun_ok hp hC is 1 _ [] u hok (by omega) ?_ ?_ (fun d h => by cases h) ?_
  · refine good_start hr 0 (by unfold one; omega) fun r h j hj => ?_
    show atomsOf .. = _
    unfold atomsOf
    rw [ite_eq_left (by omega), show (0 + 8 * r + j) / 8 = r by omega, show (0 + 8 * r + j) % 8 = j by omega]
  · refine good_start hm 524288 (by unfold one; omega) fun r h j hj => ?_
    show atomsOf .. = _
    unfold atomsOf
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show (524288 + 8 * r + j - 524288) / 8 = r by omega,
      show (524288 + 8 * r + j) % 8 = j by omega]
  · intro k hk r h j hj
    show atomsOf .. = _
    unfold atomsOf
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (256 * (1 + k) + 8 * r + j) / 256 - 1 = k by omega,
      show (256 * (1 + k) + 8 * r + j) / 8 % 32 = r by omega, show (256 * (1 + k) + 8 * r + j) % 8 = j by omega]

/-! ## Elements -/

theorem ev_lin (w a : Nat) (W l : List Nat) (ha : a < one) :
    ev A (lin (w :: W) (a :: l)) = 2 ^ w * A a + ev A (lin W l) := by
  rw [lin, ev_merge, ev, ev, kv_plain A (Nat.lt_succ_of_lt ha), av, ite_eq_right (Nat.ne_of_lt ha), Nat.add_zero]

theorem ev_row (w a : Nat) (ha : a < one) : ∀ (W l : List Nat), l.all (fun b => decide (b < one)) = true →
    ev A (row w a W l) = 2 ^ w * A a * ev A (lin W l)
  | [], _, _ => by simp [row, lin, ev]
  | _ :: _, [], _ => by simp [row, lin, ev]
  | w' :: W, b :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have hb := of_decide_eq_true h.1
    rw [ev_lin _ _ _ _ hb, row, ev_merge, ev, ev, ev_row w a ha W l h.2,
      kv_key A (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb) (by decide) (by decide), ite_eq_left rfl, av, av,
      ite_eq_right (Nat.ne_of_lt ha), ite_eq_right (Nat.ne_of_lt hb), Nat.pow_add, Nat.mul_add, Nat.add_zero]
    congr 1; ac_rfl

theorem ev_prods (V m : List Nat) (hm : m.all (fun b => decide (b < one)) = true) :
    ∀ (W l : List Nat), l.all (fun b => decide (b < one)) = true →
      ev A (prods V m W l) = ev A (lin W l) * ev A (lin V m)
  | [], _, _ => by simp [prods, lin, ev]
  | _ :: _, [], _ => by simp [prods, lin, ev]
  | w :: W, a :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ha := of_decide_eq_true h.1
    rw [prods, ev_merge, ev_row w a ha V m hm, ev_prods V m hm W l h.2, ev_lin _ _ _ _ ha, Nat.add_mul]

theorem zchk_ok (hp : 0 < p) : ∀ (n : Nat) (l : List (Nat × Nat)) (q c : Nat), l.length ≤ n → zchk p q c l = true →
    (c * pv A q + ev A l) % p = 0
  | n, [], q, c, _, h => by
    have := Nat.eq_of_beq_eq_true h
    rw [ev, Nat.add_zero, Nat.mul_mod, this, Nat.zero_mul, Nat.zero_mod]
  | 0, _ :: _, _, _, h, _ => absurd h (by simp)
  | n + 1, (k, d) :: t, q, c, hn, h => by
    rw [List.length_cons] at hn
    -- what is left from before, as a multiple of this product
    have hc : ∃ c', (c * pv A q) % p = (c' * pv A (k / 128)) % p ∧
        (bif Nat.beq (k % 128 / 2) 0 then zchk p (k / 128) (c' + d) t
        else match (generalizing := false) t with
          | [] => false
          | (l, d') :: t =>
            bif Nat.beq (k % 2) 0 && Nat.beq l (k + 1) && Nat.beq (d' % p) (d * 2 ^ (k % 128 / 2) % p) then
              zchk p (k / 128) (c' + d) t
            else false) = true := by
      rw [zchk.eq_def] at h
      simp only at h
      cases h1 : Nat.beq (k / 128) q
      · rw [h1] at h
        cases h2 : Nat.beq (c % p) 0
        · rw [h2] at h; cases h
        · rw [h2] at h
          refine ⟨0, ?_, h⟩
          rw [Nat.mul_mod, Nat.eq_of_beq_eq_true h2, Nat.zero_mul, Nat.zero_mul]
      · rw [h1] at h
        exact ⟨c, by rw [Nat.eq_of_beq_eq_true h1], h⟩
    obtain ⟨c', e, h⟩ := hc
    have go : ∀ x, (c' * pv A (k / 128) + x) % p = 0 → (c * pv A q + x) % p = 0 := fun x hx => by
      rw [Nat.add_mod, e, ← Nat.add_mod]; exact hx
    apply go
    cases h0 : Nat.beq (k % 128 / 2) 0
    · rw [h0] at h
      cases t with
      | nil => cases h
      | cons a t =>
        obtain ⟨l, d'⟩ := a
        simp only [Bool.cond_false] at h
        cases hb : Nat.beq (k % 2) 0 && Nat.beq l (k + 1) && Nat.beq (d' % p) (d * 2 ^ (k % 128 / 2) % p)
        · rw [hb] at h; cases h
        rw [hb] at h
        rw [Bool.and_eq_true, Bool.and_eq_true] at hb
        obtain ⟨⟨e1, e2⟩, e3⟩ := hb
        have e1 := Nat.eq_of_beq_eq_true e1
        have e2 := Nat.eq_of_beq_eq_true e2
        have e3 := Nat.eq_of_beq_eq_true e3
        have hz : ¬ k % 128 / 2 = 0 := fun h => by rw [h] at h0; cases h0
        have ih := zchk_ok hp n t (k / 128) (c' + d) (by rw [List.length_cons] at hn; omega) h
        have k1 : kv A k = pv A (k / 128) % 2 ^ (k % 128 / 2) := by
          rw [kv, ite_eq_right hz, ite_eq_right (by omega)]
        have k2 : kv A l = pv A (k / 128) / 2 ^ (k % 128 / 2) := by
          rw [e2, kv, show (k + 1) % 128 / 2 = k % 128 / 2 by omega, show (k + 1) / 128 = k / 128 by omega,
            ite_eq_right hz, ite_eq_left (by omega)]
        rw [ev, ev, k1, k2]
        have hP := Nat.mod_add_div (pv A (k / 128)) (2 ^ (k % 128 / 2))
        generalize pv A (k / 128) / 2 ^ (k % 128 / 2) = H at hP ⊢
        generalize pv A (k / 128) % 2 ^ (k % 128 / 2) = L at hP ⊢
        have e4 : (d' * H) % p = (d * 2 ^ (k % 128 / 2) * H) % p := by rw [Nat.mul_mod, e3, ← Nat.mul_mod]
        have e5 : (c' * pv A (k / 128) + (d * L + (d' * H + ev A t))) % p =
            (c' * pv A (k / 128) + (d * L + (d * 2 ^ (k % 128 / 2) * H + ev A t))) % p := by
          rw [show c' * pv A (k / 128) + (d * L + (d' * H + ev A t)) = d' * H + (c' * pv A (k / 128) + d * L + ev A t) by omega,
            show c' * pv A (k / 128) + (d * L + (d * 2 ^ (k % 128 / 2) * H + ev A t)) =
              d * 2 ^ (k % 128 / 2) * H + (c' * pv A (k / 128) + d * L + ev A t) by omega, Nat.add_mod, e4, ← Nat.add_mod]
        rw [e5, ← ih, Nat.add_mul]
        congr 1
        have : d * pv A (k / 128) = d * L + d * 2 ^ (k % 128 / 2) * H := by rw [← hP, Nat.mul_add, Nat.mul_assoc]
        omega
    · rw [h0] at h
      have ih := zchk_ok hp n t (k / 128) (c' + d) (by omega) h
      rw [ev, kv, ite_eq_left (Nat.eq_of_beq_eq_true h0), ← Nat.add_assoc, ← Nat.add_mul]
      exact ih

theorem find_ok {a : Nat} {D : Defs} (hD : GoodD p A D) : find a D ≠ .top → Good p A (find a D) (A a) ∧ a < one := by
  have hB : ∀ (b j : Nat) (D : Defs), GoodD p A D → j < 8 → Good p A (nth .top (findB b D) j) (A (b + j)) := by
    intro b j D hD hj
    induction D with
    | nil => exact trivial
    | cons d D ih =>
      rw [findB]
      cases hb : Nat.beq d.1 b
      · exact ih fun d hd => hD d (List.mem_cons_of_mem _ hd)
      · have := hD d List.mem_cons_self j hj
        rwa [Nat.eq_of_beq_eq_true hb] at this
  unfold find
  cases h : Nat.ble (a + 1) one
  · intro h; exact absurd rfl h
  · intro _
    have := hB (a / 8 * 8) (a % 8) D hD (Nat.mod_lt _ (by decide))
    rw [Nat.mul_comm, Nat.div_add_mod] at this
    rw [Nat.mul_comm]
    exact ⟨this, Nat.le_of_ble_eq_true h⟩

theorem forms_ok {D : Defs} (hD : GoodD p A D) : ∀ (W l : List Nat) (f : List (Nat × Nat)), forms D W l = some f →
    ev A (lin W l) % p = ev A f % p
  | [], _, f, h => by simp only [forms, Option.some.injEq] at h; subst h; rfl
  | _ :: _, [], f, h => by simp only [forms, Option.some.injEq] at h; subst h; rfl
  | w :: W, a :: l, f, h => by
    rw [forms] at h
    split at h
    · rename_i lo hi ex g f' e1 e2
      obtain ⟨g1, g2⟩ := find_ok hD (a := a) (by rw [e1]; exact Q.noConfusion)
      rw [e1] at g1
      simp only [Option.some.injEq] at h
      subst h
      rw [ev_lin _ _ _ _ g2, ev_merge, ev_mul, Nat.add_mod, Nat.mul_mod, g1.2.2.2, ← Nat.mul_mod,
        forms_ok hD W l f' e2, ← Nat.add_mod]
    · cases h

/-- A term's value. -/
def ETm.val (W : List Nat) (A : Nat → Nat) : ETm → Nat
  | .el _ x => x.val W A
  | .mul _ x y => x.val W A * y.val W A
  | .all _ n => n * sumW W
  | .num _ n => n

/-- The value of the terms subtracted (`s`), or of those added. -/
def tv (W : List Nat) (A : Nat → Nat) (s : Bool) : List ETm → Nat
  | [] => 0
  | t :: l => (if t.sub = s then t.val W A else 0) + tv W A s l

theorem ETm.form_ok (W : List Nat) {t : ETm} (h : t.ok = true) : ev A (t.form W) = t.val W A := by
  cases t with
  | el s x => rfl
  | mul s x y =>
    simp only [ETm.ok, Bool.and_eq_true] at h
    exact ev_prods W _ h.2 W _ h.1
  | all s n =>
    rw [form, ev, ev, kv_plain A (by decide), av_one, Nat.mul_one, Nat.add_zero]; rfl
  | num s n =>
    rw [form, ev, ev, kv_plain A (by decide), av_one, Nat.mul_one, Nat.add_zero]; rfl

theorem tms_ok (hp : 0 < p) (W : List Nat) : ∀ l : List ETm, l.all ETm.ok = true →
    (ev A (tms p W l) + tv W A false l) % p = tv W A true l % p
  | [], _ => rfl
  | t :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ih := tms_ok hp W l h.2
    have ht := ETm.form_ok (A := A) W h.1
    rw [tms, ev_merge, tv, tv]
    cases hs : t.sub
    · have hn := ev_neg A hp (t.form W)
      rw [ht] at hn
      simp only [Bool.cond_false, ↓reduceIte, Bool.false_eq_true]
      rw [show ev A (mapC (neg p) (t.form W)) + ev A (tms p W l) + (t.val W A + tv W A false l) =
        (ev A (mapC (neg p) (t.form W)) + t.val W A) + (ev A (tms p W l) + tv W A false l) by omega, Nat.add_mod, hn,
        Nat.zero_add, Nat.mod_mod, ih, Nat.zero_add]
    · simp only [Bool.cond_true, ↓reduceIte, Bool.true_eq_false, ht]
      rw [show t.val W A + ev A (tms p W l) + (0 + tv W A false l) =
        t.val W A + (ev A (tms p W l) + tv W A false l) by omega, Nat.add_mod, ih, ← Nat.add_mod]

/-- What `eqChk` accepts holds: the element and the terms subtracted are the terms added, modulo `p`. -/
theorem eqChk_ok (hp : 0 < p) {W : List Nat} {D : Defs} (hD : GoodD p A D) {e : El × List ETm}
    (h : eqChk p W D e = true) (hok : e.2.all ETm.ok = true) :
    (e.1.val W A + tv W A true e.2) % p = tv W A false e.2 % p := by
  unfold eqChk at h
  cases hf : forms D W e.1.at with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    have hz := zchk_ok (A := A) hp _ _ _ _ (Nat.le_refl _) h
    rw [Nat.zero_mul, Nat.zero_add, ev_merge] at hz
    have h1 := forms_ok hD W _ f hf
    have h2 := tms_ok (A := A) hp W e.2 hok
    show (ev A (lin W e.1.at) + _) % p = _
    rw [Nat.add_mod, h1, ← h2, ← Nat.add_mod, ← Nat.add_assoc, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod]

/-! ## Products of elements -/

/-- `F 0 * V 0 + … + F (n - 1) * V (n - 1)`. -/
def sm : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n + 1, F, V => F 0 * V 0 + sm n (fun i => F (i + 1)) fun i => V (i + 1)

theorem sm_zero : ∀ (n : Nat) (V : Nat → Nat), sm n (fun _ => 0) V = 0
  | 0, _ => rfl
  | n + 1, V => by rw [sm, sm_zero n, Nat.zero_mul]

theorem sm_add : ∀ (n : Nat) (F G V : Nat → Nat), sm n (fun i => F i + G i) V = sm n F V + sm n G V
  | 0, _, _, _ => rfl
  | n + 1, F, G, V => by rw [sm, sm, sm, sm_add n (fun i => F (i + 1)), Nat.add_mul]; omega

theorem sm_mul (m : Nat) : ∀ (n : Nat) (F V : Nat → Nat), sm n (fun i => m * F i) V = m * sm n F V
  | 0, _, _ => rfl
  | n + 1, F, V => by rw [sm, sm, sm_mul m n fun i => F (i + 1), Nat.mul_add, Nat.mul_assoc]

theorem sm_one (c : Nat) : ∀ (n q : Nat) (V : Nat → Nat), q < n → sm n (fun i => if i = q then c else 0) V = c * V q
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, V, _ => by
    rw [sm, show (fun i => if i + 1 = 0 then c else 0) = fun _ => 0 from funext fun i => ite_eq_right (Nat.succ_ne_zero i),
      sm_zero, ite_eq_left rfl, Nat.add_zero]
  | n + 1, q + 1, V, h => by
    rw [sm, ite_eq_right (Nat.succ_ne_zero q).symm, Nat.zero_mul, Nat.zero_add,
      show (fun i => if i + 1 = q + 1 then c else 0) = fun i => if i = q then c else 0 from
        funext fun i => by simp only [Nat.add_right_cancel_iff],
      sm_one c n q (fun i => V (i + 1)) (Nat.lt_of_succ_lt_succ h)]

theorem sm_shift (B : Nat) : ∀ (n : Nat) (F V : Nat → Nat), sm n F (fun i => V i * B) = B * sm n F V
  | 0, _, _ => rfl
  | n + 1, F, V => by rw [sm, sm, sm_shift B n _ fun i => V (i + 1), Nat.mul_add]; congr 1; ac_rfl

/-- A number of digits `F`, first digit first. -/
theorem sm_pow (B n : Nat) (F : Nat → Nat) : sm (n + 1) F (B ^ ·) = F 0 + B * sm n (fun i => F (i + 1)) (B ^ ·) := by
  rw [sm, Nat.pow_zero, Nat.mul_one, ← sm_shift]; rfl

theorem sm_lt {B : Nat} : ∀ (n : Nat) (F : Nat → Nat), (∀ i, F i < B) → sm n F (B ^ ·) < B ^ n
  | 0, _, _ => Nat.one_pos
  | n + 1, F, h => by
    have h1 := sm_lt n (fun i => F (i + 1)) fun i => h (i + 1)
    have h2 := h 0
    rw [sm_pow, Nat.pow_succ, Nat.mul_comm (B ^ n)]
    calc F 0 + B * sm n (fun i => F (i + 1)) (B ^ ·) < B * (sm n (fun i => F (i + 1)) (B ^ ·) + 1) := by
          rw [Nat.mul_add]; omega
      _ ≤ B * B ^ n := Nat.mul_le_mul_left _ h1

/-- `x` is a number with digits below `n + 1` that are at most `C`, and `C` above them; and `v` is what they make of `V`. -/
def Dg (B n : Nat) (V : Nat → Nat) (x v C : Nat) : Prop :=
  ∃ F : Nat → Nat, x = B ^ (n + 1) * C + sm (n + 1) F (B ^ ·) ∧ (∀ i, F i ≤ C) ∧ v = sm (n + 1) F V

theorem Dg.zero {B : Nat} (n : Nat) (V : Nat → Nat) : Dg B n V 0 0 0 :=
  ⟨fun _ => 0, by rw [sm_zero, Nat.mul_zero], fun _ => Nat.le_refl _, (sm_zero _ _).symm⟩

theorem Dg.add {B n x v C x' v' C' : Nat} {V : Nat → Nat} (h : Dg B n V x v C) (h' : Dg B n V x' v' C') :
    Dg B n V (x + x') (v + v') (C + C') := by
  obtain ⟨F, rfl, h2, rfl⟩ := h
  obtain ⟨G, rfl, g2, rfl⟩ := h'
  refine ⟨fun i => F i + G i, ?_, fun i => Nat.add_le_add (h2 i) (g2 i), (sm_add _ _ _ _).symm⟩
  rw [sm_add, Nat.mul_add]; omega

theorem Dg.mul {B n x v C : Nat} {V : Nat → Nat} (m : Nat) (h : Dg B n V x v C) : Dg B n V (m * x) (m * v) (m * C) := by
  obtain ⟨F, rfl, h2, rfl⟩ := h
  refine ⟨fun i => m * F i, ?_, fun i => Nat.mul_le_mul_left _ (h2 i), (sm_mul _ _ _ _).symm⟩
  rw [sm_mul, Nat.mul_add, Nat.mul_left_comm]

theorem Dg.one {B n q : Nat} (c : Nat) (V : Nat → Nat) (h : q ≤ n) : Dg B n V (c * (B ^ (n + 1) + B ^ q)) (c * V q) c := by
  refine ⟨fun i => if i = q then c else 0, ?_, fun i => ?_, (sm_one c _ q V (Nat.lt_succ_of_le h)).symm⟩
  · rw [sm_one c _ q _ (Nat.lt_succ_of_le h), Nat.mul_add, Nat.mul_comm c]
  · show (if i = q then c else 0) ≤ c
    split <;> omega

/-- The values that the digits are multiples of: the parts of the products `l`, and 1. -/
def vals (A : Nat → Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => 1
  | x :: _, 0 => kv A (2 * x.2)
  | x :: _, 1 => kv A (2 * x.2 + 1)
  | _ :: l, i + 2 => vals A l i

theorem vals_len (A : Nat → Nat) : ∀ l : List (Nat × Nat), vals A l (2 * l.length) = 1
  | [] => rfl
  | _ :: l => vals_len A l

/-- The products' keys fit, and their low parts have some bits. -/
def SlOk (l : List (Nat × Nat)) : Prop := ∀ x ∈ l, x.2 + 1 < 281474976710656 ∧ 0 < x.2 % 64

theorem pkS_ok (A : Nat → Nat) {k h : Nat} (hh : h < 2) : ∀ {l : List (Nat × Nat)} {s : Nat}, SlOk l →
    pkS l / 2 ^ (48 * s) % 281474976710656 = k + 1 → 2 * s + h ≤ 2 * l.length ∧ vals A l (2 * s + h) = kv A (2 * k + h)
  | [], s, _, e => by rw [pkS, Nat.zero_div] at e; exact absurd e (by simp)
  | (t, k') :: l, 0, hl, e => by
    have := (hl _ List.mem_cons_self).1
    rw [pkS, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this] at e
    obtain rfl : k' = k := Nat.succ.inj e
    refine ⟨by rw [List.length_cons]; omega, ?_⟩
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> rfl
  | (t, k') :: l, s + 1, hl, e => by
    have := (hl _ List.mem_cons_self).1
    rw [pkS, Nat.mul_add, Nat.add_comm (48 * s), Nat.pow_add, ← Nat.div_div_eq_div_mul,
      show (2 : Nat) ^ (48 * 1) = 281474976710656 from rfl, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt this, Nat.zero_add] at e
    obtain ⟨h1, h2⟩ := pkS_ok A hh (fun x hx => hl x (List.mem_cons_of_mem _ hx)) e
    refine ⟨by rw [List.length_cons]; omega, ?_⟩
    rw [show 2 * (s + 1) + h = 2 * s + h + 2 by omega]; exact h2

theorem mulAcc_ok {B : Nat} {sl : List (Nat × Nat)} (hs : SlOk sl) (T T' : Nat) : ∀ f : List (Nat × Nat),
    mulAcc B T T' (pkS sl) (2 * sl.length) f < B ^ (2 * sl.length + 1) * B →
      ∃ C, Dg B (2 * sl.length) (vals A sl) (mulAcc B T T' (pkS sl) (2 * sl.length) f) (ev A f) C
  | [], _ => ⟨0, Dg.zero _ _⟩
  | (k, c) :: f, h => by
    simp only [mulAcc] at h ⊢
    generalize T / 2 ^ (8 * (k / 134217728 % 309)) % 256 + T' / 2 ^ (8 * (k / 128 % 1048576 % 309)) % 256 = s at h ⊢
    cases h1 : Nat.beq (pkS sl / 2 ^ (48 * s) % 281474976710656) (k / 2 + 1)
    · rw [h1] at h
      cases h2 : Nat.beq k (key one one 0 0)
      · rw [h2] at h
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h) (Nat.lt_irrefl _)
      · rw [h2] at h
        obtain ⟨C, hC⟩ := mulAcc_ok hs T T' f (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)
        have := (Dg.one c (vals A sl) (Nat.le_refl (2 * sl.length))).add hC
        rw [vals_len] at this
        refine ⟨c + C, ?_⟩
        rw [ev, Nat.eq_of_beq_eq_true h2, kv_plain A (by decide), av_one]
        exact this
    · rw [h1] at h
      obtain ⟨C, hC⟩ := mulAcc_ok hs T T' f (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)
      obtain ⟨g1, g2⟩ := pkS_ok A (Nat.mod_lt k (show 0 < 2 by decide)) hs (Nat.eq_of_beq_eq_true h1)
      have := (Dg.one c (vals A sl) g1).add hC
      rw [g2, Nat.div_add_mod] at this
      exact ⟨_, this⟩

theorem mulSum_ok {B : Nat} {D : Defs} (hD : GoodD p A D) {sl : List (Nat × Nat)} (hs : SlOk sl) (T T' : Nat) : ∀ W a : List Nat,
    mulSum B T T' (pkS sl) (2 * sl.length) D W a < B ^ (2 * sl.length + 1) * B →
      ∃ v C, Dg B (2 * sl.length) (vals A sl) (mulSum B T T' (pkS sl) (2 * sl.length) D W a) v C ∧ v % p = ev A (lin W a) % p
  | [], _, _ => ⟨0, 0, Dg.zero _ _, rfl⟩
  | _ :: _, [], _ => ⟨0, 0, Dg.zero _ _, rfl⟩
  | w :: W, a :: l, h => by
    rw [mulSum] at h ⊢
    have h2 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
    have h1 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos w)) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
    obtain ⟨v, C, hv, e⟩ := mulSum_ok hD hs T T' W l h2
    split at h1
    · rename_i lo hi ex f e1
      obtain ⟨C', hf⟩ := mulAcc_ok (A := A) hs T T' f h1
      obtain ⟨g1, g2⟩ := find_ok hD (a := a) (by rw [e1]; exact Q.noConfusion)
      rw [e1] at g1
      refine ⟨_, _, (hf.mul (2 ^ w)).add hv, ?_⟩
      rw [ev_lin _ _ _ _ g2, Nat.add_mod, Nat.mul_mod, ← g1.2.2.2, ← Nat.mul_mod, e, ← Nat.add_mod]
    · exact absurd h1 (Nat.lt_irrefl _)

/-- The sum of the products `l`. -/
def slv (A : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (t, k) :: l => 2 ^ t * pv A (k / 64) + slv A l

theorem vals_mul (A : Nat → Nat) {x : Nat × Nat} (l : List (Nat × Nat)) (h : 0 < x.2 % 64) :
    vals A (x :: l) 0 + 2 ^ (x.2 % 64) * vals A (x :: l) 1 = pv A (x.2 / 64) := by
  show kv A (2 * x.2) + 2 ^ (x.2 % 64) * kv A (2 * x.2 + 1) = _
  unfold kv
  rw [show 2 * x.2 % 128 / 2 = x.2 % 64 by omega, show (2 * x.2 + 1) % 128 / 2 = x.2 % 64 by omega,
    show 2 * x.2 / 128 = x.2 / 64 by omega, show (2 * x.2 + 1) / 128 = x.2 / 64 by omega,
    ite_eq_right (Nat.ne_of_gt h), ite_eq_right (Nat.ne_of_gt h), ite_eq_right (by omega), ite_eq_left (by omega)]
  exact Nat.mod_add_div _ _

theorem digs_ok {B r : Nat} : ∀ {l : List (Nat × Nat)} {N : Nat} {F : Nat → Nat}, SlOk l → (∀ i, F i < B) →
    N = sm (2 * l.length + 1) F (B ^ ·) → digs B p r l N = true →
      (sm (2 * l.length + 1) F (vals A l) + r) % p = slv A l % p
  | [], N, F, _, _, e, h => by
    have h := Nat.eq_of_beq_eq_true h
    rw [e] at h
    show (F 0 * 1 + 0 + r) % p = 0 % p
    rw [Nat.zero_mod]; exact h
  | (t, k) :: l, N, F, hl, hF, e, h => by
    have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (hF 0)
    rw [show 2 * ((t, k) :: l).length + 1 = 2 * l.length + 1 + 1 + 1 by rw [List.length_cons]; omega] at e ⊢
    rw [sm_pow, sm_pow] at e
    have e0 : N % B = F 0 := by rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hF 0)]
    have e1 : N / B = F 1 + B * sm (2 * l.length + 1) (fun i => F (i + 2)) (B ^ ·) := by
      rw [e, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hF 0), Nat.zero_add]
    have e2 : N / B % B = F 1 := by rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hF 1)]
    have e3 : N / B / B = sm (2 * l.length + 1) (fun i => F (i + 2)) (B ^ ·) := by
      rw [e1, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hF 1), Nat.zero_add]
    rw [digs, e0, e2] at h
    cases hc : Nat.beq (F 0 % p) (2 ^ t % p) && Nat.beq (F 1 % p) (2 ^ (t + k % 64) % p)
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [Bool.and_eq_true] at hc
      have ih := digs_ok (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun i => hF (i + 2)) e3 h
      have hv := vals_mul A l (hl _ List.mem_cons_self).2
      rw [sm, sm, slv]
      show (F 0 * vals A ((t, k) :: l) 0 + (F 1 * vals A ((t, k) :: l) 1 + sm (2 * l.length + 1) (fun i => F (i + 2)) (vals A l)) + r) % p = _
      have hm : (F 0 * vals A ((t, k) :: l) 0 + F 1 * vals A ((t, k) :: l) 1) % p = 2 ^ t * pv A (k / 64) % p := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.eq_of_beq_eq_true hc.1, ← Nat.mul_mod, Nat.mul_mod (F 1),
          Nat.eq_of_beq_eq_true hc.2, ← Nat.mul_mod, ← Nat.add_mod, Nat.pow_add, Nat.mul_assoc, ← Nat.mul_add, ← hv]
      rw [show ∀ a b c d : Nat, a + (b + c) + d = (a + b) + (c + d) by intros; omega, Nat.add_mod, hm, ih, ← Nat.add_mod]

theorem mulChk_ok {B : Nat} {D : Defs} (hD : GoodD p A D) {r T T' : Nat} {W a : List Nat} {sl : List (Nat × Nat)} (hs : SlOk sl)
    (h : mulChk B p r T T' W D sl a = true) : (ev A (lin W a) + r) % p = slv A sl % p := by
  simp only [mulChk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h1 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (Nat.lt_of_lt_of_le (Nat.succ_pos _) h1))).1 h1
  rw [Nat.mul_comm B (B ^ _)] at h1
  obtain ⟨v, C, ⟨F, e1, e2, rfl⟩, e⟩ := mulSum_ok hD hs T T' W a h1
  rw [e1] at h1 h2
  have hC : C < B := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1)
  have hF : ∀ i, F i < B := fun i => Nat.lt_of_le_of_lt (e2 i) hC
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (sm_lt _ F hF)] at h2
  rw [Nat.add_mod, ← e, ← Nat.add_mod]
  exact digs_ok hs hF rfl h2

/-- The value of an element's limbs. -/
def linP (A : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w, a) :: l => 2 ^ w * A a + linP A l

theorem lin_zip (A : Nat → Nat) : ∀ W l : List Nat, l.all (fun b => decide (b < one)) = true →
    ev A (lin W l) = linP A (W.zip l) ∧ ∀ x ∈ W.zip l, x.2 < one
  | [], _, _ => ⟨rfl, fun _ h => by cases h⟩
  | _ :: _, [], _ => ⟨rfl, fun _ h => by cases h⟩
  | w :: W, a :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ha := of_decide_eq_true h.1
    obtain ⟨h1, h2⟩ := lin_zip A W l h.2
    refine ⟨by rw [ev_lin _ _ _ _ ha, h1]; rfl, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact h2 x hx

theorem insD_ok (A : Nat → Nat) (x : Nat × Nat) : ∀ l : List (Nat × Nat), (∀ y ∈ l, y.2 < one) → x.2 < one →
    linP A (insD x l) = linP A (x :: l) ∧ ∀ y ∈ insD x l, y.2 < one
  | [], _, hx => ⟨rfl, fun y hy => by rw [List.mem_singleton.1 hy]; exact hx⟩
  | y :: l, h, hx => by
    obtain ⟨h1, h2⟩ := insD_ok A x l (fun z hz => h z (List.mem_cons_of_mem _ hz)) hx
    rw [insD]
    cases Nat.ble y.2 x.2
    · refine ⟨?_, fun z hz => ?_⟩
      · show 2 ^ y.1 * A y.2 + linP A (insD x l) = 2 ^ x.1 * A x.2 + (2 ^ y.1 * A y.2 + linP A l)
        rw [h1]
        show _ + (2 ^ x.1 * A x.2 + linP A l) = _
        omega
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact h _ List.mem_cons_self
        · exact h2 z hz
    · refine ⟨rfl, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hx
      · exact h z hz

theorem sortD_ok (A : Nat → Nat) : ∀ l : List (Nat × Nat), (∀ y ∈ l, y.2 < one) →
    linP A (sortD l) = linP A l ∧ ∀ y ∈ sortD l, y.2 < one
  | [], h => ⟨rfl, h⟩
  | x :: l, h => by
    obtain ⟨h1, h2⟩ := sortD_ok A l fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨g1, g2⟩ := insD_ok A x (sortD l) h2 (h _ List.mem_cons_self)
    refine ⟨?_, g2⟩
    show linP A (insD x (sortD l)) = _
    rw [g1]
    show 2 ^ x.1 * A x.2 + linP A (sortD l) = 2 ^ x.1 * A x.2 + linP A l
    rw [h1]

/-- The products' keys have no bits for the low parts yet. -/
def Raw (l : List (Nat × Nat)) : Prop := ∀ x ∈ l, x.2 + 64 < 281474976710656 ∧ x.2 % 64 = 0

theorem slRow_ok (A : Nat → Nat) (d w : Nat) {a : Nat} (ha : a < one) {r : List (Nat × Nat)} (hr : Raw r) :
    ∀ l : List (Nat × Nat), (∀ y ∈ l, y.2 < one) →
      slv A (slRow d w a l r) = 2 ^ d * (2 ^ w * A a * linP A l) + slv A r ∧ Raw (slRow d w a l r)
  | [], _ => ⟨by rw [slRow, linP, Nat.mul_zero, Nat.mul_zero, Nat.zero_add], hr⟩
  | (w', b) :: l, h => by
    have hb : b < one := h _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := slRow_ok A d w ha hr l fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hk : key a b 0 0 / 2 / 64 = key a b 0 0 / 128 := Nat.div_div_eq_div_mul _ _ _
    refine ⟨?_, fun x hx => ?_⟩
    · rw [slRow, slv, h1, hk, pv_key A (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb) (by decide) (by decide), av, av,
        ite_eq_right (Nat.ne_of_lt ha), ite_eq_right (Nat.ne_of_lt hb), linP, Nat.pow_add, Nat.pow_add, Nat.mul_add,
        Nat.mul_add, Nat.add_assoc]
      congr 1; ac_rfl
    · rcases List.mem_cons.1 hx with rfl | hx
      · show key a b 0 0 / 2 + 64 < _ ∧ key a b 0 0 / 2 % 64 = 0
        unfold one at ha hb
        unfold key
        cases Nat.ble b a <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
      · exact h2 x hx

theorem slMul_ok (A : Nat → Nat) {y : List (Nat × Nat)} (hy : ∀ z ∈ y, z.2 < one) :
    ∀ l : List (Nat × Nat), (∀ z ∈ l, z.2 < one) → slv A (slMul y l) = linP A l * linP A y ∧ Raw (slMul y l)
  | [], _ => ⟨(Nat.zero_mul _).symm, fun _ h => by cases h⟩
  | (w, a) :: l, h => by
    obtain ⟨h1, h2⟩ := slMul_ok A hy l fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨g1, g2⟩ := slRow_ok A 0 w (h _ List.mem_cons_self) h2 y hy
    exact ⟨by rw [slMul, g1, h1, linP, Nat.add_mul, Nat.pow_zero, Nat.one_mul], g2⟩

theorem slSq_ok (A : Nat → Nat) : ∀ l : List (Nat × Nat), (∀ z ∈ l, z.2 < one) →
    slv A (slSq l) = linP A l * linP A l ∧ Raw (slSq l)
  | [], _ => ⟨rfl, fun _ h => by cases h⟩
  | (w, a) :: l, h => by
    have ha : a < one := h _ List.mem_cons_self
    have hl : ∀ z ∈ l, z.2 < one := fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨h1, h2⟩ := slSq_ok A l hl
    obtain ⟨g1, g2⟩ := slRow_ok A 1 w ha h2 l hl
    obtain ⟨k1, k2⟩ := slRow_ok A 0 w ha g2 [(w, a)] fun z hz => by rw [List.mem_singleton.1 hz]; exact ha
    refine ⟨?_, k2⟩
    rw [slSq, k1, g1, h1, linP, linP, linP, Nat.pow_zero, Nat.pow_one]
    generalize 2 ^ w * A a = x
    simp only [Nat.mul_add, Nat.add_mul, Nat.add_zero, Nat.one_mul, Nat.two_mul, Nat.mul_comm (linP A l) x]
    omega

theorem slN_ok (A : Nat → Nat) : ∀ (S : Nat) (l : List (Nat × Nat)), Raw l → slv A (slN S l) = slv A l ∧ SlOk (slN S l)
  | _, [], _ => ⟨rfl, fun _ h => by cases h⟩
  | S, (t, k) :: l, h => by
    obtain ⟨h1, h2⟩ := slN_ok A (S / 4) l fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨k1, k2⟩ := h _ List.mem_cons_self
    simp only at k1 k2
    refine ⟨by rw [slN, slv, slv, h1, show (k + (49 + S % 4)) / 64 = k / 64 by omega], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only; omega
    · exact h2 x hx

theorem csts_ok {W : List Nat} : ∀ {l : List ETm} {r : Nat}, csts p W l = some r → ev A (tms p W l) = r
  | [], r, h => Option.some.inj h
  | t :: l, r, h => by
    rw [csts] at h
    cases hl : csts p W l with
    | none => rw [hl] at h; cases h
    | some r' =>
      have ih := csts_ok hl
      rw [hl] at h
      cases t with
      | el => cases h
      | mul => cases h
      | all s n =>
        cases Option.some.inj h
        rw [tms, ev_merge, ih]
        cases s <;> simp only [ETm.sub, ETm.form, Bool.cond_true, Bool.cond_false, mapC, ev,
          kv_plain A (show one < 1048576 by decide), av_one, Nat.mul_one, Nat.add_zero]
      | num s n =>
        cases Option.some.inj h
        rw [tms, ev_merge, ih]
        cases s <;> simp only [ETm.sub, ETm.form, Bool.cond_true, Bool.cond_false, mapC, ev,
          kv_plain A (show one < 1048576 by decide), av_one, Nat.mul_one, Nat.add_zero]

/-- What `eqnChk` accepts holds, as for `eqChk`. -/
theorem eqnChk_ok (hp : 0 < p) {S : Nat} {S' : List Nat} {W : List Nat} {D : Defs} (hD : GoodD p A D) {e : El × List ETm}
    (h : eqnChk S S' p W D e = true) (hok : e.2.all ETm.ok = true) :
    (e.1.val W A + tv W A true e.2) % p = tv W A false e.2 % p := by
  unfold eqnChk at h
  split at h
  · rename_i x y l he
    rw [he, List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨hxy, hok⟩ := hok
    simp only [ETm.ok, Bool.and_eq_true] at hxy
    split at h
    · rename_i r hr
      obtain ⟨x1, x2⟩ := lin_zip A W x.at hxy.1
      obtain ⟨y1, y2⟩ := lin_zip A W y.at hxy.2
      have key : (e.1.val W A + r) % p = x.val W A * y.val W A % p := by
        cases hb : Nat.beq x.b0 y.b0 && Nat.beq x.b1 y.b1 && Nat.beq x.b2 y.b2 && Nat.beq x.e y.e
        · rw [hb, Bool.cond_false] at h
          obtain ⟨g1, g2⟩ := slMul_ok A y2 _ x2
          obtain ⟨k1, k2⟩ := slN_ok A S _ g2
          have := mulChk_ok hD k2 h
          rw [k1, g1, ← x1, ← y1] at this
          exact this
        · rw [hb] at h
          simp only [Bool.and_eq_true] at hb
          obtain rfl : x = y := by
            obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hb
            cases x; cases y
            rw [El.mk.injEq]
            exact ⟨Nat.eq_of_beq_eq_true b1, Nat.eq_of_beq_eq_true b2, Nat.eq_of_beq_eq_true b3, Nat.eq_of_beq_eq_true b4⟩
          obtain ⟨s1, s2⟩ := sortD_ok A _ x2
          obtain ⟨g1, g2⟩ := slSq_ok A _ s2
          have h : S'.any (fun S => mulChk (2 ^ 640) p r _ _ W D (slN S (slSq (sortD (W.zip x.at)))) e.1.at) = true := h
          obtain ⟨S, _, h⟩ := List.any_eq_true.1 h
          obtain ⟨k1, k2⟩ := slN_ok A S _ g2
          have := mulChk_ok hD k2 h
          rw [k1, g1, s1, ← x1] at this
          exact this
      have ht := tms_ok (A := A) hp W l hok
      rw [csts_ok hr] at ht
      rw [he, tv, tv, ETm.sub, ETm.val, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, Nat.zero_add, Nat.add_mod, ← ht,
        ← Nat.add_mod, ← Nat.add_assoc, Nat.add_mod, key, ← Nat.add_mod]
    · cases h
  · exact eqChk_ok hp hD h hok

/-! ## Values in the field -/

section
variable [NeZero p]

/-- An element's value in the field. -/
def fe (W : List Nat) (A : Nat → Nat) (x : El) : Fin p := Fin.ofNat p (x.val W A)

/-- What the terms add up to. -/
def ft (W : List Nat) (A : Nat → Nat) : List ETm → Fin p
  | [] => 0
  | t :: l =>
    let v : Fin p := match t with
      | .el _ x => fe W A x
      | .mul _ x y => fe W A x * fe W A y
      | .all _ n => Fin.ofNat p n * Fin.ofNat p (sumW W)
      | .num _ n => Fin.ofNat p n
    (if t.sub = true then -v else v) + ft W A l

theorem ft_eq (W : List Nat) : ∀ l : List ETm, (ft W A l : Fin p) + Fin.ofNat p (tv W A true l) = Fin.ofNat p (tv W A false l)
  | [] => by rw [ft, tv, tv]; exact Fin.zero_add _
  | t :: l => by
    have ih := ft_eq W l
    have ha : ∀ a b : Nat, Fin.ofNat p (a + b) = Fin.ofNat p a + Fin.ofNat p b := fun a b => by
      apply Fin.ext; simp [Fin.val_add]
    have hm : ∀ a b : Nat, Fin.ofNat p (a * b) = Fin.ofNat p a * Fin.ofNat p b := fun a b => by
      apply Fin.ext; simp [Fin.val_mul, Nat.mul_mod]
    have h0 : Fin.ofNat p 0 = 0 := rfl
    rw [tv, tv, ha, ha, ← ih]
    cases t <;> rename_i s _ <;> cases s <;>
      simp only [ft, ETm.sub, ETm.val, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, h0, hm, fe] <;> grind
end

/-- A quadword's bounds and value. -/
def OutIs (p : Nat) (A : Nat → Nat) (u : MS) (o : QOut) : Prop :=
  let v := ((bif o.row then u.m else u.r) o.r o.j).toNat
  o.lo ≤ v ∧ v ≤ o.hi ∧ v % p = A o.a % p ∧ o.a < one

/-- What `runChk` accepts holds, of the atoms `A` of the run. -/
theorem runChk_ok [NeZero p] {C : Nat → Nat → BitVec 64} {K : List (List Nat)} (hC : ConstsQ C K)
    {is : List (DI × Bool)} (hok : is.all diOk = true) (hl : is.length ≤ 2046) {u : MS}
    {R M : List (List (Option (Nat × Nat)))} (hR : R.length ≤ 32) (hM : M.length ≤ 1024) (hr : InB R u.r)
    (hm : InB M u.m) {S : Nat} {S' : List Nat} {W : List Nat} {eqs : List (El × List ETm)} {outs : List QOut} (h : runChk S S' p K W R M is eqs outs = true) :
    let A := atomsOf C u (is.map Prod.fst)
    (∀ e ∈ eqs, (fe W A e.1 : Fin p) = ft W A e.2) ∧ ∀ o ∈ outs, OutIs p A (run C u (is.map Prod.fst)) o := by
  intro A
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨g1, g2, g3⟩ := run_sym hp hC hok hl hR hM hr hm
  unfold runChk at h
  rcases hS : symRun p K 1 ⟨start 0 R, start 524288 M⟩ [] is with ⟨σ, D⟩
  rw [hS] at h g1 g2 g3
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨fun e he => ?_, fun o ho => ?_⟩
  · have := h.1 e he
    rw [Bool.and_eq_true] at this
    have hx := eqnChk_ok hp g3 this.1 this.2
    have h2 := ft_eq (p := p) (A := A) W e.2
    have h3 : Fin.ofNat p (e.1.val W A) + Fin.ofNat p (tv W A true e.2) = Fin.ofNat p (tv W A false e.2) := by
      apply Fin.ext; simpa [Fin.val_add] using hx
    rw [← h2] at h3
    unfold fe
    grind
  · have := h.2 o ho
    have g : o.j < 8 → Good p A (nth .top (nth [] (bif o.row then σ.m else σ.r) o.r) o.j)
        ((bif o.row then (run C u (is.map Prod.fst)).m else (run C u (is.map Prod.fst)).r) o.r o.j).toNat := by
      intro hj
      cases o.row
      · exact g1 _ _ hj
      · exact g2 _ _ hj
    unfold outOk at this
    split at this
    · rename_i lo hi _ k c e
      rw [e] at g
      simp only [Bool.and_eq_true] at this
      obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := this
      replace g := g (Nat.le_of_ble_eq_true a6)
      have a5 := Nat.le_of_ble_eq_true a5
      refine ⟨Nat.le_trans (Nat.le_of_ble_eq_true a1) g.1, Nat.le_trans g.2.1 (Nat.le_of_ble_eq_true a2), ?_, a5⟩
      rw [g.2.2.2, ev, ev, Nat.eq_of_beq_eq_true a3, Nat.eq_of_beq_eq_true a4, Nat.one_mul, Nat.add_zero,
        kv_plain A (Nat.lt_succ_of_lt a5), av, ite_eq_right (Nat.ne_of_lt a5)]
    · cases this

end

end VG.Proof.Fe48.X86_64.Duo
