module

public import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Block
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Hybrid
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Lit

/-!
# The addition's product

`vg_p521_mulfin58` makes a product and finishes another one, wherever they are. It is checked once for each kind of bounds,
with a region for each of its pointers, and `call_ok` places the regions in the area.
-/

-- separate module: the kernel's checks of the shared functions, which build beside that of `Double`
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Hyb

open VG VG.AArch64 VG.Impl.Fe58.AArch64.Hyb VG.Proof.Fe58.AArch64 VG.Spec.Weierstrass Lean.Grind

/-! ## The checks -/

def lptr : List (Reg × Nat × Nat) := [(.x23, 1, 0), (.x22, 2, 0), (.x24, 3, 0), (.x25, 4, 0), (.x26, 5, 0)]
def lrd : List (Nat × Nat) := [(512, 538), (1024, 1034), (1536, 1572), (2048, 2084), (2560, 2586)]
def lreg : List (Nat × Nat) := [(4096, 4112), (4128, 4148), (4201, 4223), (4227, 4228)]

/-- The shift by `c`. -/
def sh (c : Nat) : Sp := ⟨kK [(c, 0), (c, 0)], 4148, []⟩
/-- The addend, of limbs from `-300 (c + 1) 2^50` up to `(ab - 300 (c + 1)) 2^50`. -/
def adn (c ab : Nat) : Sp := ⟨kF (300 * 2 ^ 50 * (c + 1)), 4096, bd 9 (ab - 300 * (c + 1))⟩

/-- `L R`, and `2^c I` with the addend, for a right factor up to `rR 2^50` and an `I` made with one up to `rI 2^50`. -/
def lchk (c rI rR ab : Nat) : Bool :=
  chk [cs, sh c, ⟨kE, 512, bd 9 cc⟩, ⟨kR, 1024, bd 9 rR⟩, ⟨kM, 2048, bd 9 cc ++ bd 9 rI⟩, adn c ab] lptr lrd ((1536, 1572) :: (2560, 2586) :: lreg) mulFc
    [⟨⟨kM, 1536, bd 9 cc ++ bd 9 rR⟩, .f 2 3, .c (mk2 3 4) 1 0 .nil⟩, ⟨⟨kE, 2560, bd 9 cc⟩, .w 8, .c (1024 * 5) (2 ^ c) 0 (.c (1024 * 6) 1 0 .nil)⟩]

kernel_fn lchk

theorem lchk_0 : lchk 0 cc cc 3712 = true := by lit_decide
theorem lchk_1 : lchk 0 771 cc 1152 = true := by lit_decide
theorem lchk_2 : lchk 1 cc cc 5778 = true := by lit_decide
theorem lchk_3 : lchk 0 cc 771 3712 = true := by lit_decide
/-- The product alone, where nothing is known of the one to finish. -/
theorem lchk_n : chk [cs, ⟨kE, 512, bd 9 cc⟩, ⟨kR, 1024, bd 9 cc⟩] lptr lrd ((1536, 1572) :: (2560, 2586) :: lreg) mulFc
    [⟨⟨kM, 1536, bd 9 cc ++ bd 9 cc⟩, .f 1 2, .c (mk2 2 3) 1 0 .nil⟩] = true := by lit_decide
/-- Finishing alone. -/
theorem fchk : chk [cs, sh 0, ⟨kM, 2048, bd 9 cc ++ bd 9 cc⟩, adn 0 3712] [(.x25, 4, 0), (.x26, 5, 0)] lrd ((1536, 1572) :: (2560, 2586) :: lreg) (vec finF regsF)
    [⟨⟨kE, 2560, bd 9 cc⟩, .w 8, .c (1024 * 3) 1 0 (.c (1024 * 4) 1 0 .nil)⟩] = true := by lit_decide

/-! ## Places -/

variable {b : Tall} {C : Curve}

/-- Where the regions are. -/
def sg (l r o i t : Nat) (q : Nat) : Nat := match q with
  | 1 => l | 2 => r | 3 => o | 4 => i | 5 => t | _ => 0

/-- The results' places are apart from all else, and all is below word 464. -/
def apart (l r o i t : Nat) : Bool :=
  let f := fun a n => (Nat.ble (o + 36) a || Nat.ble (a + n) o) && (Nat.ble (t + 26) a || Nat.ble (a + n) t)
  f l 26 && f r 10 && f i 36 && (Nat.ble (o + 36) t || Nat.ble (t + 26) o) && Nat.ble (l + 26) 464 && Nat.ble (r + 10) 464 && Nat.ble (o + 36) 464 &&
    Nat.ble (i + 36) 464 && Nat.ble (t + 26) 464

theorem apart_ok {l r o i t : Nat} (h : apart l r o i t = true) :
    ((o + 36 ≤ l ∨ l + 26 ≤ o) ∧ (t + 26 ≤ l ∨ l + 26 ≤ t)) ∧ ((o + 36 ≤ r ∨ r + 10 ≤ o) ∧ (t + 26 ≤ r ∨ r + 10 ≤ t)) ∧
    ((o + 36 ≤ i ∨ i + 36 ≤ o) ∧ (t + 26 ≤ i ∨ i + 36 ≤ t)) ∧ (o + 36 ≤ t ∨ t + 26 ≤ o) ∧ l + 26 ≤ 464 ∧ r + 10 ≤ 464 ∧ o + 36 ≤ 464 ∧ i + 36 ≤ 464 ∧ t + 26 ≤ 464 := by
  simp only [apart, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem lwr_ix {k : Nat} (hk : k < 4096) (h : inR ((1536, 1572) :: (2560, 2586) :: lreg) k = true) : ∃ j, k = 512 * 3 + j ∧ j < 36 ∨ k = 512 * 5 + j ∧ j < 26 := by
  simp only [inR, lreg, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.or_false, Nat.blt_eq] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨k - 1536, .inl (by omega)⟩
  · exact ⟨k - 2560, .inr (by omega)⟩
  all_goals exact absurd h.1 (by omega)

theorem lrd_ix {k : Nat} (hk : k < 4096) (h : (inR lrd k || inR ((1536, 1572) :: (2560, 2586) :: lreg) k) = true) :
    ∃ j, k = 512 * 1 + j ∧ j < 26 ∨ k = 512 * 2 + j ∧ j < 10 ∨ k = 512 * 3 + j ∧ j < 36 ∨ k = 512 * 4 + j ∧ j < 36 ∨ k = 512 * 5 + j ∧ j < 26 := by
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [inR, lrd, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.or_false, Nat.blt_eq] at h
    rcases h with h | h | h | h | h
    · exact ⟨k - 512, by omega⟩
    · exact ⟨k - 1024, by omega⟩
    · exact ⟨k - 1536, by omega⟩
    · exact ⟨k - 2048, by omega⟩
    · exact ⟨k - 2560, by omega⟩
  · obtain ⟨j, h⟩ := lwr_ix hk h
    exact ⟨j, by omega⟩

theorem sg_ix {σ : Nat → Nat} {q j k : Nat} (h : k = 512 * q + j) (hj : j < 512) : σ (k / 512) + k % 512 = σ q + j := by
  rw [show k / 512 = q by omega, show k % 512 = j by omega]

theorem lpk {l r o i t : Nat} (h : apart l r o i t = true) (bd : List (Nat × Nat)) : Pk b (sg l r o i t) ⟨bd, lrd, (1536, 1572) :: (2560, 2586) :: lreg⟩ := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8, h9, h10, h11, h12⟩ := apart_ok h
  have hb := b.tall
  refine ⟨fun k hk => ?_, fun k hk h => ?_, fun k k' hk hk' h h' => ?_⟩
  · simp only [inR, lreg, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.or_false, Nat.blt_eq] at hk
    omega
  · obtain ⟨j, h | h | h | h | h⟩ := lrd_ix hk h <;> (rw [sg_ix h.1 (by omega)]; simp only [sg]; omega)
  · obtain ⟨j, h⟩ := lwr_ix hk h
    obtain ⟨j', h'⟩ := lrd_ix hk' h'
    rcases h with h | h <;> rcases h' with h' | h' | h' | h' | h' <;>
      (rw [sg_ix h.1 (by omega), sg_ix h'.1 (by omega)]; simp only [sg]; intro e; omega)

theorem Hs.mv {σ : Nat → Nat} {m : M} {k : Kind} {bd : List (Nat × Nat)} {q a : Nat} {v : Int} (hk : (k.ws.all fun x => Nat.blt x.1 36) = true) (hq : q < 8) (ha : a + 36 ≤ 4096 ∧ σ q = a) :
    Hs σ₀ m ⟨k, a, bd⟩ v ↔ Hs σ m ⟨k, 512 * q, bd⟩ v := by
  have e : ∀ x ∈ k.ws, loc σ₀ m (a + x.1) = loc σ m (512 * q + x.1) := fun x hx => by
    have : x.1 < 36 := Nat.le_of_ble_eq_true (List.all_eq_true.mp hk x hx)
    rw [loc_w _ _ (by omega), loc_w _ _ (by omega), σ₀_ix, sg_ix rfl (by omega), ha.2]
  exact ⟨Hs.congr rfl rfl fun x hx => (e x hx).symm, Hs.congr rfl rfl fun x hx => e x hx⟩

theorem Hs.rg {σ σ' : Nat → Nat} {m : M} {s : Sp} {v : Int} (h : 4096 ≤ s.at_) : Hs σ m s v → Hs σ' m s v :=
  Hs.congr rfl rfl fun x _ => by unfold loc; rw [ite_eq_right (show ¬ s.at_ + x.1 < 4096 by omega), ite_eq_right (show ¬ s.at_ + x.1 < 4096 by omega)]

/-- What the product's function writes. -/
def lwr (o t : Nat) : List (Nat × Nat) := (o, o + 36) :: (t, t + 26) :: (4216, 4218) :: (4230, 4231) :: lreg

theorem lkw {l r o i t : Nat} (h0 : apart l r o i t = true) {bd : List (Nat × Nat)} {m m' : M} (K : Kf (sg l r o i t) ⟨bd, lrd, (1536, 1572) :: (2560, 2586) :: lreg⟩ m m') : Kw (lwr o t) m m' := by
  have a {k : Nat} (h4 : 4096 ≤ k) (h : inR (lwr o t) k = false) : inR ((1536, 1572) :: (2560, 2586) :: lreg) k = false := by
    simp only [inR, lwr, lreg, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at h ⊢
    exact ⟨by rw [show Nat.blt k 1572 = false from Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega, Bool.and_false],
      by rw [show Nat.blt k 2586 = false from Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega, Bool.and_false], h.2.2.2.2⟩
  refine ⟨fun x hx => K.g x (a (Nat.le_trans (by decide) (rk_ge x).1) hx), fun x hx => K.v x (a (by rw [(vk_eq x).1]; exact Nat.le_add_right _ _) hx), fun j hj => K.w j fun k hk hw => ?_⟩
  obtain ⟨n, h⟩ := lwr_ix hk hw
  obtain ⟨-, -, -, -, -, -, ho, -, ht⟩ := apart_ok h0
  have hj : 4096 ≤ j ∨ ¬ (o ≤ j ∧ j < o + 36) ∧ ¬ (t ≤ j ∧ j < t + 26) := hj.imp id fun hj =>
    ⟨fun c => Bool.false_ne_true (hj.symm.trans (List.any_eq_true.mpr ⟨(o, o + 36), .head _, (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le c.1, Nat.ble_eq_true_of_le c.2⟩⟩)),
     fun c => Bool.false_ne_true (hj.symm.trans (List.any_eq_true.mpr ⟨(t, t + 26), .tail _ (.head _), (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le c.1, Nat.ble_eq_true_of_le c.2⟩⟩))⟩
  rcases h with h | h <;> (rw [sg_ix h.1 (by omega)]; simp only [sg]; omega)

/-- The registers that point to the places, by their words. -/
structure Ptr (b : Area) (m : M) (l r o i t : Nat) : Prop where
  l : m.g .x23 = b.base + BitVec.ofNat 64 (8 * l)
  r : m.g .x22 = b.base + BitVec.ofNat 64 (8 * r)
  o : m.g .x24 = b.base + BitVec.ofNat 64 (8 * o)
  i : m.g .x25 = b.base + BitVec.ofNat 64 (8 * i)
  t : m.g .x26 = b.base + BitVec.ofNat 64 (8 * t)

theorem Ptr.lp {m : M} {l r o i t : Nat} (h : Ptr b m l r o i t) :
    ∀ x ∈ lptr, m.g x.1 = b.base + BitVec.ofNat 64 (8 * sg l r o i t x.2.1) + BitVec.ofNat 64 x.2.2 := fun x hx => by
  simp only [lptr, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> refine Eq.trans ?_ (BitVec.add_zero _).symm
  exacts [h.l, h.r, h.o, h.i, h.t]

/-- What a call may change at its entry. -/
def cwr : List (Nat × Nat) := [(4216, 4218), (4230, 4231)]

/-- A call of checked code, in a state `n` that is the caller's but for the registers of a call. -/
theorem callH {name : String} {c : Prog isa} {m : M} {Q : M → Prop} (h : ∀ n : M, Kw cwr m n → (∀ r, r ≠ .x30 → r ≠ .x16 → r ≠ .x17 → n.g r = m.g r) →
    T b c n fun m' => m'.g .x30 = n.g .x30 ∧ Q m') : T b (.call name c) m Q :=
  T.call fun n gn vn wn => h n ⟨fun r hr => gn r (fun e => by rw [e] at hr; exact absurd hr (by decide)) (fun e => by rw [e] at hr; exact absurd hr (by decide))
    fun e => by rw [e] at hr; exact absurd hr (by decide), fun r _ => by rw [vn], fun i _ => by rw [wn]⟩ gn

theorem Ptr.call {m n : M} {l r o i t : Nat} (h : Ptr b m l r o i t) (gn : ∀ r, r ≠ .x30 → r ≠ .x16 → r ≠ .x17 → n.g r = m.g r) : Ptr b n l r o i t :=
  ⟨(gn _ (by decide) (by decide) (by decide)).trans h.l, (gn _ (by decide) (by decide) (by decide)).trans h.r, (gn _ (by decide) (by decide) (by decide)).trans h.o,
    (gn _ (by decide) (by decide) (by decide)).trans h.i, (gn _ (by decide) (by decide) (by decide)).trans h.t⟩

theorem kE_lt : (kE.ws.all fun x => Nat.blt x.1 36) = true := by decide
theorem kR_lt : (kR.ws.all fun x => Nat.blt x.1 36) = true := by decide
theorem kM_lt : (kM.ws.all fun x => Nat.blt x.1 36) = true := by decide +kernel

theorem off_c {k : Kind} {bd : List (Nat × Nat)} {a : Nat} (hk : (k.ws.all fun x => Nat.blt x.1 36) = true) (ha : a + 36 ≤ 4096) : Sp.off cwr ⟨k, a, bd⟩ = true :=
  List.all_eq_true.mpr fun x hx => by
    have : x.1 < 36 := Nat.le_of_ble_eq_true (List.all_eq_true.mp hk x hx)
    rw [show Nat.blt (a + x.1) 4096 = true from Nat.ble_eq_true_of_le (by omega), Bool.cond_true, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun h => by
      simp only [inR, cwr, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.or_false] at h
      omega
theorem off_r {k : Kind} {bd : List (Nat × Nat)} (h : (k.ws.all fun x => Nat.blt x.1 10) = true) {a : Nat} (ha : 4096 ≤ a ∧ a ≤ 4148) : Sp.off cwr ⟨k, a, bd⟩ = true :=
  List.all_eq_true.mpr fun x hx => by
    have : x.1 < 10 := Nat.le_of_ble_eq_true (List.all_eq_true.mp h x hx)
    rw [show Nat.blt (a + x.1) 4096 = false from Bool.eq_false_iff.mpr fun h => by rw [Nat.blt_eq] at h; omega, Bool.cond_false,
      show Nat.blt (a + x.1) 4160 = true from Nat.ble_eq_true_of_le (by omega), Bool.true_and, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun h => by
      simp only [inR, cwr, List.any_cons, List.any_nil, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.or_false] at h
      omega

theorem kwc {o t : Nat} {m n m' : M} (h : Kw cwr m n) (k : Kw (lwr o t) n m') : Kw (lwr o t) m m' := by
  have a {j : Nat} (h : inR (lwr o t) j = false) : inR cwr j = false := by
    simp only [inR, lwr, cwr, List.any_cons, List.any_nil, Bool.or_eq_false_iff, Bool.or_false] at h ⊢
    exact ⟨h.2.2.1, h.2.2.2.1⟩
  exact ⟨fun r hr => (k.g r hr).trans (h.g r (a hr)), fun r hr => (k.v r hr).trans (h.v r (a hr)), fun i hi => (k.w i hi).trans (h.w i (hi.imp id a))⟩

/-- The product and what it finishes, for bounds that are checked. -/
theorem mulF_ok {c rI rR ab : Nat} (h : lchk c rI rR ab = true) {l r o i t : Nat} (ha : apart l r o i t = true) {m : M} (P : Ptr b m l r o i t)
    (hc : Hf C m cs 0) (hs : Hf C m (sh c) 0) {x y z a : Fe C} (hl : Hf C m ⟨kE, l, bd 9 cc⟩ x) (hr : Hf C m ⟨kR, r, bd 9 rR⟩ y)
    (hi : Hf C m ⟨kM, i, bd 9 cc ++ bd 9 rI⟩ z) (hd : Hf C m (adn c ab) a) :
    T b mulF m fun m' => Hf C m' ⟨kM, o, bd 9 cc ++ bd 9 rR⟩ (x * y) ∧ Hf C m' ⟨kE, t, bd 9 cc⟩ (Semiring.natCast.natCast (2 ^ c) * z + a) ∧ Kw (lwr o t) m m' := by
  refine callH fun n kn gn => ?_
  obtain ⟨-, -, -, -, bl, br, bo, bi, bt⟩ := apart_ok ha
  obtain ⟨_, h1, h2⟩ := hc.keep kn (by decide)
  obtain ⟨_, h3, h4⟩ := hs.keep kn (off_r rfl ⟨by decide, by decide⟩)
  obtain ⟨_, h5, h6⟩ := hl.keep kn (off_c kE_lt (by omega))
  obtain ⟨_, h7, h8⟩ := hr.keep kn (off_c kR_lt (by omega))
  obtain ⟨_, h9, h10⟩ := hi.keep kn (off_c kM_lt (by omega))
  obtain ⟨_, h11, h12⟩ := hd.keep kn (off_r rfl ⟨by decide, by decide⟩)
  obtain ⟨m', e1, e2, e3⟩ := chk_f (xs := [0, 0, x, y, z, a]) h (lpk ha _) (P.call gn).lp (fun j s hs => match j, hs with
    | 0, hs => by cases hs; exact ⟨_, h1.rg (by decide), h2⟩
    | 1, hs => by cases hs; exact ⟨_, h3.rg (Nat.le_of_ble_eq_true rfl), h4⟩
    | 2, hs => by cases hs; exact ⟨_, (Hs.mv (q := 1) (a := l) kE_lt (by decide) ⟨by omega, rfl⟩).mp h5, h6⟩
    | 3, hs => by cases hs; exact ⟨_, (Hs.mv (q := 2) (a := r) kR_lt (by decide) ⟨by omega, rfl⟩).mp h7, h8⟩
    | 4, hs => by cases hs; exact ⟨_, (Hs.mv (q := 4) (a := i) kM_lt (by decide) ⟨by omega, rfl⟩).mp h9, h10⟩
    | 5, hs => by cases hs; exact ⟨_, h11.rg (Nat.le_of_ble_eq_true rfl), h12⟩) rfl
  have K := lkw ha e2
  refine T.run e1 ⟨e2.g _ rfl, ?_, ?_, kwc kn K⟩
  · obtain ⟨_, f1, f2⟩ := e3 _ (.head _)
    exact ⟨_, (Hs.mv (q := 3) (a := o) kM_lt (by decide) ⟨by omega, rfl⟩).mpr f1, f2.trans (show (Semiring.natCast.natCast 1 - Semiring.natCast.natCast 0) * y * x + 0 = x * y by grind)⟩
  · obtain ⟨_, f1, f2⟩ := e3 _ (.tail _ (.head _))
    exact ⟨_, (Hs.mv (q := 5) (a := t) kE_lt (by decide) ⟨by omega, rfl⟩).mpr f1,
      f2.trans (show (Semiring.natCast.natCast (2 ^ c) - Semiring.natCast.natCast 0) * z * 1 + ((Semiring.natCast.natCast 1 - Semiring.natCast.natCast 0) * a * 1 + 0) = _ by grind)⟩

/-- The product alone. -/
theorem mulF_n {l r o i t : Nat} (ha : apart l r o i t = true) {m : M} (P : Ptr b m l r o i t) (hc : Hf C m cs 0) {x y : Fe C} (hl : Hf C m ⟨kE, l, bd 9 cc⟩ x)
    (hr : Hf C m ⟨kR, r, bd 9 cc⟩ y) : T b mulF m fun m' => Hf C m' ⟨kM, o, bd 9 cc ++ bd 9 cc⟩ (x * y) ∧ Kw (lwr o t) m m' := by
  refine callH fun n kn gn => ?_
  obtain ⟨-, -, -, -, bl, br, bo, bi, bt⟩ := apart_ok ha
  obtain ⟨_, h1, h2⟩ := hc.keep kn (by decide)
  obtain ⟨_, h5, h6⟩ := hl.keep kn (off_c kE_lt (by omega))
  obtain ⟨_, h7, h8⟩ := hr.keep kn (off_c kR_lt (by omega))
  obtain ⟨m', e1, e2, e3⟩ := chk_f (xs := [0, x, y]) lchk_n (lpk ha _) (P.call gn).lp (fun j s hs => match j, hs with
    | 0, hs => by cases hs; exact ⟨_, h1.rg (by decide), h2⟩
    | 1, hs => by cases hs; exact ⟨_, (Hs.mv (q := 1) (a := l) kE_lt (by decide) ⟨by omega, rfl⟩).mp h5, h6⟩
    | 2, hs => by cases hs; exact ⟨_, (Hs.mv (q := 2) (a := r) kR_lt (by decide) ⟨by omega, rfl⟩).mp h7, h8⟩) rfl
  refine T.run e1 ⟨e2.g _ (by decide), ?_, kwc kn (lkw ha e2)⟩
  obtain ⟨_, f1, f2⟩ := e3 _ (.head _)
  exact ⟨_, (Hs.mv (q := 3) (a := o) kM_lt (by decide) ⟨by omega, rfl⟩).mpr f1, f2.trans (show (Semiring.natCast.natCast 1 - Semiring.natCast.natCast 0) * y * x + 0 = x * y by grind)⟩

/-- Finishing alone, with a place `o` of which nothing is known then. -/
theorem fin_ok {o i t : Nat} (ha : apart i i o i t = true) {m : M} (pi : m.g .x25 = b.base + BitVec.ofNat 64 (8 * i)) (pt : m.g .x26 = b.base + BitVec.ofNat 64 (8 * t))
    (hc : Hf C m cs 0) (hs : Hf C m (sh 0) 0) {z a : Fe C} (hi : Hf C m ⟨kM, i, bd 9 cc ++ bd 9 cc⟩ z) (hd : Hf C m (adn 0 3712) a) :
    T b finFn m fun m' => Hf C m' ⟨kE, t, bd 9 cc⟩ (z + a) ∧ Kw (lwr o t) m m' := by
  refine callH fun n kn gn => ?_
  obtain ⟨-, -, -, -, bl, br, bo, bi, bt⟩ := apart_ok ha
  obtain ⟨_, h1, h2⟩ := hc.keep kn (by decide)
  obtain ⟨_, h3, h4⟩ := hs.keep kn (off_r rfl ⟨by decide, by decide⟩)
  obtain ⟨_, h9, h10⟩ := hi.keep kn (off_c kM_lt (by omega))
  obtain ⟨_, h11, h12⟩ := hd.keep kn (off_r rfl ⟨by decide, by decide⟩)
  obtain ⟨m', e1, e2, e3⟩ := chk_f (xs := [0, 0, z, a]) fchk (lpk ha _) (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> refine Eq.trans ?_ (BitVec.add_zero _).symm
    exacts [(gn _ (by decide) (by decide) (by decide)).trans pi, (gn _ (by decide) (by decide) (by decide)).trans pt]) (fun j s hs => match j, hs with
    | 0, hs => by cases hs; exact ⟨_, h1.rg (by decide), h2⟩
    | 1, hs => by cases hs; exact ⟨_, h3.rg (Nat.le_of_ble_eq_true rfl), h4⟩
    | 2, hs => by cases hs; exact ⟨_, (Hs.mv (q := 4) (a := i) kM_lt (by decide) ⟨by omega, rfl⟩).mp h9, h10⟩
    | 3, hs => by cases hs; exact ⟨_, h11.rg (Nat.le_of_ble_eq_true rfl), h12⟩) rfl
  refine T.run e1 ⟨e2.g _ (by decide), ?_, kwc kn (lkw ha e2)⟩
  obtain ⟨_, f1, f2⟩ := e3 _ (.head _)
  exact ⟨_, (Hs.mv (q := 5) (a := t) kE_lt (by decide) ⟨by omega, rfl⟩).mpr f1,
    f2.trans (show (Semiring.natCast.natCast 1 - Semiring.natCast.natCast 0) * z * 1 + ((Semiring.natCast.natCast 1 - Semiring.natCast.natCast 0) * a * 1 + 0) = _ by grind)⟩

end VG.Proof.Fe58.AArch64.Hyb
