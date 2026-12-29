module

public import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Leaf
public import VerifiedGarbage.Proof.Fe58.AArch64.Hyb.Double
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
public import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# The addition

`maddC` from its fourteen products, with the sums between them checked one by one.
-/

-- separate module: the kernel's checks of the addition, which a change to the loop does not rebuild
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Hyb

open VG VG.AArch64 VG.Impl.Fe58.AArch64.Hyb VG.Proof.Fe58.AArch64 VG.Spec.Weierstrass VG.Proof.Weierstrass Lean.Grind

/-! ## The sums -/

/-- The registers that the sums write. -/
def greg : List (Nat × Nat) := [(4096, 4112), (4128, 4150), (4201, 4224)]

/-- A check of sums, which write `wr`. -/
def gchk (c : List Instr) (pre : List Sp) (wr : List (Nat × Nat)) (post : List Out) : Bool :=
  chk (csts ++ pre) [(.x0, 0, 0)] [(0, 350)] (wr ++ greg) c post

kernel_fn gchk

/-- An addend, and its shift. -/
def ao (c ab : Nat) (e : P) : List Out := [⟨adn c ab, .w 1 (300 * 2 ^ 50 * (c + 1)), e⟩, ⟨sh c, .no, .nil⟩]
/-- Limbs in a slot, up to `m 2^50`. -/
def Ls (n m : Nat) : Sp := ⟨kL, 9 * n, bd 9 m⟩

theorem ent_chk : gchk (entH ++ scale 3 pZ pU) [Ls 13 512, Ls 14 1024, El kE pZ cc] [(0, 10), (36, 46), (282, 292)]
    [⟨El kR e4 cc, .w 8, x1 1⟩, ⟨El kR pG cc, .w 8, x1 2⟩, ⟨El kR pU cc, .w 8, x1 3 3⟩] = true := by lit_decide
theorem add0_chk : gchk (add0) [El kE pZ cc] [] (⟨adn 0 1152, .w 1 (300 * 2 ^ 50), .nil⟩ :: ao 0 3712 .nil) = true := by lit_decide
theorem add0t_chk : gchk (add0 true) [El kE pZ cc] [] (ao 1 5778 .nil) = true := by lit_decide
theorem subX_chk : gchk (addend 1 [(true, 1, pX)] false) [El kE pX cc] [] (ao 0 3712 ((x1 1).scl 0 1)) = true := by lit_decide
theorem h3_chk : gchk (maddC.h3 ++ add0) [El kE e2 cc] [(282, 292)] (⟨El kR e4 771, .w 8, x1 1 3⟩ :: ao 0 3712 .nil) = true := by lit_decide
theorem n9_chk : gchk (addend 0 [(false, 9, pN)] true) [El kR pN cc] [] (ao 1 5778 (x1 1 9)) = true := by lit_decide
theorem ew_chk : gchk (addend 1 [(true, 4, e1), (true, 8, e3)] false) [El kE e1 cc, El kE e3 cc] [] (ao 0 3712 (((x1 1 4).add (x1 2 8)).scl 0 1)) = true := by
  lit_decide
theorem dT_chk : gchk (maddC.diffT ++ add0) [El kE e3 cc, El kE pX cc] [(0, 10)] (⟨El kR pU cc, .w 8, (x1 1 4).sub (x1 2)⟩ :: ao 0 3712 .nil) = true := by
  lit_decide
theorem q72_chk : gchk (scale 4 e1 pU ++ addend 0 [(false, 18, pU)] true) [El kE e1 cc] [(0, 10)] (⟨El kR pU cc, .w 8, x1 1 4⟩ :: ao 1 5778 (x1 1 72)) = true := by
  lit_decide
theorem cpN_chk : gchk (cpR e3 pN ++ add0) [El kE e3 cc] [(46, 56)] (⟨El kR pN cc, .w 8, x1 1⟩ :: ao 0 3712 .nil) = true := by lit_decide

theorem start_chk : dchk startR [El kR pN cc, El kR pX cc, El kR pV cc] [(0, 10), (10, 36), (144, 170), (196, 216), (216, 226)]
    [⟨El kS pS cc, .f 4 0, x2 1 1⟩, ⟨El kR pU 520, .w 8, (x1 2).add (x1 3)⟩, ⟨El kE pV cc, .w 8, (x1 2 3).sub (x1 3 3)⟩, ⟨El kE pX cc, .w 8, x1 2 3⟩,
      ⟨Fr pF 5200, .w 1, x2 1 1⟩] = true := by lit_decide

/-! ## The steps -/

variable {b : Tall} {C : Curve}

/-- What a check of sums gives. -/
theorem glue {c : List Instr} {pre : List Sp} {wr : List (Nat × Nat)} {post : List Out} (h : gchk c pre wr post = true)
    (o : (below 350 (((0, 350) :: wr) ++ greg) && (wr ++ greg).all (fun x => Nat.ble x.2 4299) && csts.all (·.off (wr ++ greg)) && !inR (wr ++ greg) 4200) = true) {m : M}
    (hp : m.g .x0 = b.base) (K : Cst C m) {xs : List (Fe C)} (hl : pre.length = xs.length) (h0 : pre ≠ []) (A : Pre C m pre xs) :
    T b (.block c) m fun m' => Pst C m' (vl (0 :: 0 :: 0 :: 0 :: xs)) post ∧ Kw (wr ++ greg) m m' ∧ Cst C m' ∧ m'.g .x0 = b.base := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at o
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := o
  refine T.mono (chk_T (n := 350) (ptr := [(.x0, 0)]) (Nat.le_trans (by decide) b.tall) h (by rw [Bool.and_eq_true]; exact ⟨o1, o2⟩) (fun x hx => ?_) _
    (by rw [List.length_append, hl]; exact Nat.add_comm 4 _) (K.pre A h0)) fun m' ⟨h1, h2⟩ => ⟨h1, h2, K.keep h2 o3, (h2.g .x0 o4).trans hp⟩
  rw [List.mem_singleton.mp hx]
  exact hp.trans (BitVec.add_zero _).symm

/-- An element is a right factor too. -/
theorem Hf.r {m : M} {a : Nat} {bd : List (Nat × Nat)} {x : Fe C} (h : Hf C m ⟨kE, a, bd⟩ x) : Hf C m ⟨kR, a, bd⟩ x := by
  obtain ⟨v, ⟨y, h1, h2, h3, h4⟩, h5⟩ := h
  exact ⟨v, ⟨y, h1, h2, fun x hx => h3 x (List.mem_append_left _ hx), h4⟩, h5⟩

/-- The registers of the places. -/
def pwr : List (Nat × Nat) := [(4222, 4227)]

theorem ptrs_ok {m : M} (h0 : m.g .x0 = b.base) {L R O I t : Nat}
    (h : (Nat.blt L 4096 && Nat.blt R 4096 && Nat.blt O 4096 && Nat.blt I 4096 && Nat.blt t 4096 && [L, R, O, I, t].all fun a => Nat.beq (8 * (a / 8)) a) = true) :
    T b (.block (ptrs [(.x23, L), (.x22, R), (.x24, O), (.x25, I), (.x26, t)])) m fun m' => Ptr b m' (L / 8) (R / 8) (O / 8) (I / 8) (t / 8) ∧ Kw pwr m m' := by
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, and_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, e1, e2, e3, e4, e5⟩ := h
  refine T.run (m' := ((((m.set .x23 (m.g .x0 + BitVec.ofNat 64 L)).set .x22 (m.g .x0 + BitVec.ofNat 64 R)).set .x24 (m.g .x0 + BitVec.ofNat 64 O)).set .x25
    (m.g .x0 + BitVec.ofNat 64 I)).set .x26 (m.g .x0 + BitVec.ofNat 64 t)) ?_ ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun r hr => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · simp only [ptrs, List.map_cons, List.map_nil, run, ex, h1, h2, h3, h4, h5, ite_true, Option.bind_some, M.set, show (Reg.x0 = .x23) = False by decide,
      show (Reg.x0 = .x22) = False by decide, show (Reg.x0 = .x24) = False by decide, show (Reg.x0 = .x25) = False by decide, ite_false]
  · rw [e1, ← h0]; rfl
  · rw [e2, ← h0]; rfl
  · rw [e3, ← h0]; rfl
  · rw [e4, ← h0]; rfl
  · rw [e5, ← h0]; rfl
  · have a {d : Reg} (hd : inR pwr (rk d) = true) : r ≠ d := fun e => Bool.false_ne_true (hr.symm.trans (e ▸ hd))
    simp only [M.set, a (d := .x23) (by decide), a (d := .x22) (by decide), a (d := .x24) (by decide), a (d := .x25) (by decide), a (d := .x26) (by decide), ite_false]

theorem mulP_T {c : List Instr} {L R O I t : Nat}
    (h : (Nat.blt L 4096 && Nat.blt R 4096 && Nat.blt O 4096 && Nat.blt I 4096 && Nat.blt t 4096 && [L, R, O, I, t].all fun a => Nat.beq (8 * (a / 8)) a) = true) {m : M}
    {Q : M → Prop} (H : T b (.block c) m fun m1 => m1.g .x0 = b.base ∧ ∀ m2, Kw pwr m1 m2 → Ptr b m2 (L / 8) (R / 8) (O / 8) (I / 8) (t / 8) → T b mulF m2 Q) :
    T b (mulP c L R O I t) m Q :=
  T.seq (T.app (T.mono H fun _ ⟨h0, k⟩ => T.mono (ptrs_ok h0 h) fun m2 ⟨p, kw⟩ => k m2 kw p))

theorem nc_o {R : Type} [CommRing R] (u : R) : Semiring.natCast.natCast (2 ^ 0) * u = u := by grind
theorem nc_t {R : Type} [CommRing R] (u : R) : Semiring.natCast.natCast (2 ^ 1) * u = 2 * u := by grind

theorem ptr2_ok {m : M} (h0 : m.g .x0 = b.base) {I t : Nat} (h : (Nat.blt I 4096 && Nat.blt t 4096 && Nat.beq (8 * (I / 8)) I && Nat.beq (8 * (t / 8)) t) = true) :
    T b (.block (ptrs [(.x25, I), (.x26, t)])) m fun m' => m'.g .x25 = b.base + BitVec.ofNat 64 (8 * (I / 8)) ∧ m'.g .x26 = b.base + BitVec.ofNat 64 (8 * (t / 8)) ∧ Kw pwr m m' := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, e1⟩, e2⟩ := h
  refine T.run (m' := (m.set .x25 (m.g .x0 + BitVec.ofNat 64 I)).set .x26 (m.g .x0 + BitVec.ofNat 64 t)) ?_ ⟨?_, ?_, fun r hr => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · simp only [ptrs, List.map_cons, List.map_nil, run, ex, h1, h2, ite_true, Option.bind_some, M.set, show (Reg.x0 = .x25) = False by decide, ite_false]
  · rw [e1, ← h0]; rfl
  · rw [e2, ← h0]; rfl
  · have a {d : Reg} (hd : inR pwr (rk d) = true) : r ≠ d := fun e => Bool.false_ne_true (hr.symm.trans (e ▸ hd))
    simp only [M.set, a (d := .x25) (by decide), a (d := .x26) (by decide), ite_false]

/-- What an addition writes. -/
def addR : List (Nat × Nat) := [(0, 56), (62, 134), (144, 226), (256, 308), (4096, 4112), (4128, 4150), (4201, 4228), (4230, 4231)]

theorem bases_ok {m : M} (h0 : m.g .x0 = b.base) : T b (.block bases) m fun m' => (∀ x ∈ dptr, m'.g x.1 = b.base + BitVec.ofNat 64 x.2) ∧ Kw [(4224, 4227)] m m' := by
  refine T.run (m' := ((m.set .x24 (m.g .x0 + 512#64)).set .x25 (m.g .x0 + 1024#64)).set .x26 (m.g .x0 + 1536#64)) rfl ⟨fun x hx => ?_, fun r hr => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · simp only [dptr, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h0.trans (BitVec.add_zero _).symm
    all_goals rw [← h0]; rfl
  · have a {d : Reg} (hd : inR [(4224, 4227)] (rk d) = true) : r ≠ d := fun e => Bool.false_ne_true (hr.symm.trans (e ▸ hd))
    simp only [M.set, a (d := .x24) (by decide), a (d := .x25) (by decide), a (d := .x26) (by decide), ite_false]

/-- What the start writes. -/
def strR : List (Nat × Nat) := [(0, 36), (144, 170), (196, 226), (4096, 4112), (4128, 4150), (4201, 4227), (4230, 4231)]

theorem start_ok {m : M} (p : m.g .x0 = b.base) (K : Cst C m) {n x a : Fe C} (hN : Hf C m (El kR pN cc) n) (hX : Hf C m (El kR pX cc) x) (hA : Hf C m (El kR pV cc) a) :
    T b startF m fun m' => (Hf C m' (El kE pX cc) (3 * x) ∧ Hf C m' (El kR pN cc) n ∧ Hf C m' (El kS pS cc) (n * n) ∧ Hf C m' (El kR pU 520) (x + a) ∧
      Hf C m' (El kE pV cc) (3 * x - 3 * a) ∧ Hf C m' (Fr pF 5200) (n * n)) ∧ Kw strR m m' ∧ Cst C m' ∧ m'.g .x0 = b.base := by
  refine callH fun m1 k1 g1 => ?_
  have K1 := K.keep k1 (by decide)
  have p1 := (k1.g .x0 (by decide)).trans p
  unfold startH
  refine T.app (T.mono (bases_ok p1) fun m2 ⟨p2, k2⟩ => ?_)
  refine T.mono (seg start_chk (by decide) p2 (K1.keep k2 (by decide)) (xs := [_, _, _]) rfl (by decide)
    ⟨(hN.keep k1 (by decide)).keep k2 (by decide), (hX.keep k1 (by decide)).keep k2 (by decide), (hA.keep k1 (by decide)).keep k2 (by decide)⟩)
    fun m3 ⟨⟨hS, hU, hV, hX, hF⟩, k3, K3, p3⟩ => ?_
  have k := (k1.trans k2).trans k3
  exact ⟨(k3.g .x30 (by decide)).trans (k2.g .x30 (by decide)), ⟨hX.to (by ev_f), hN.keep k (by decide), hS.to (by ev_f), hU.to (by ev_f), hV.to (by ev_f), hF.to (by ev_f)⟩,
    k.mono (by decide), K3, (p3 _ (.head _)).trans (BitVec.add_zero _)⟩

/-- The sum's coordinates are the usual ones, with a `Z` that is 18 times as large. -/
theorem madd_id {R : Type} [CommRing R] {x y z x₂ y₂ z3 zz a xa b3 h h3 c0 b yb c w0 r zh w ch Z' rr d q0 X' t s q : R} (ez3 : z3 = 3 * z) (ezz : zz = z * z3) (ea : a = zz + 0)
    (exa : xa = a * x₂) (eb3 : b3 = a * z3) (eh : h = xa + -(3 * x)) (eh3 : h3 = 3 * h) (ec0 : c0 = h * h3) (eb : b = b3 + 0) (eyb : yb = b * y₂) (ec : c = c0 + 0)
    (ew0 : w0 = 3 * x * c) (er : r = 2 * yb + 18 * y) (ezh : zh = h * z3) (ew : w = w0 + 0) (ech : ch = h * c) (eZ : Z' = 2 * zh + 0) (err : rr = r * r) (ed : d = ch + 0)
    (eq0 : q0 = d * (2 * y)) (eX : X' = rr + -(4 * d + 8 * w)) (et : t = 4 * w - X') (es : s = r * t) (eq : q = q0 + 0) :
    X' = 324 * ((y₂ * (z * (z * z)) + y) * (y₂ * (z * (z * z)) + y) - (x₂ * (z * z) - x) * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x)) -
      2 * (x * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x)))) ∧
    s + 36 * q = 5832 * ((y₂ * (z * (z * z)) + y) * (x * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x)) - ((y₂ * (z * (z * z)) + y) * (y₂ * (z * (z * z)) + y) -
      (x₂ * (z * z) - x) * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x)) - 2 * (x * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x))))) +
      y * ((x₂ * (z * z) - x) * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x)))) ∧
    Z' = 18 * (z * (x₂ * (z * z) - x)) := by
  obtain ⟨e, he⟩ : ∃ e, e = x₂ * (z * z) - x := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = y₂ * (z * (z * z)) + y := ⟨_, rfl⟩
  have h1 : h = 3 * e := by rw [eh, exa, ea, ezz, ez3, he]; grind
  have h2 : c = 27 * (e * e) := by rw [ec, ec0, eh3, h1]; grind
  have h3' : r = 18 * f := by rw [er, eyb, eb, eb3, ea, ezz, ez3, hf]; grind
  have h4 : w = 81 * (x * (e * e)) := by rw [ew, ew0, h2]; grind
  have h5 : d = 81 * (e * (e * e)) := by rw [ed, ech, h1, h2]; grind
  have h6 : X' = 324 * (f * f - e * (e * e) - 2 * (x * (e * e))) := by rw [eX, err, h3', h4, h5]; grind
  rw [← he, ← hf]
  refine ⟨h6, ?_, ?_⟩
  · rw [es, et, eq, eq0, h3', h4, h5, h6]; grind
  · rw [eZ, ezh, h1, ez3]; grind

theorem st_id {R : Type} [CommRing R] (x z n : R) : (x + z * z) * (3 * x - 3 * (z * z)) - n * n + n * n = 3 * (x * x - z * z * (z * z)) := by grind
theorem mj_1 {p : Nat} [NeZero p] (x y z x₂ y₂ : Fin p) : 18 * 18 * (maddJF x (-y) z x₂ y₂).1 = 324 * ((y₂ * (z * (z * z)) + y) * (y₂ * (z * (z * z)) + y) -
    (x₂ * (z * z) - x) * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x)) - 2 * (x * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x)))) := by
  simp only [maddJF]; grind
theorem mj_2 {p : Nat} [NeZero p] (x y z x₂ y₂ : Fin p) : 18 * 18 * 18 * (maddJF x (-y) z x₂ y₂).2.1 =
    5832 * ((y₂ * (z * (z * z)) + y) * (x * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x)) - ((y₂ * (z * (z * z)) + y) * (y₂ * (z * (z * z)) + y) -
      (x₂ * (z * z) - x) * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x)) - 2 * (x * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x))))) +
      y * ((x₂ * (z * z) - x) * ((x₂ * (z * z) - x) * (x₂ * (z * z) - x)))) := by
  simp only [maddJF]; grind

/-- What an addition gives from `(X, -Y, Z)` and `(x₂, y₂)`: the sum's coordinates, with 18 times the usual `Z`. -/
def Sm18 (C : Curve) (x y z x₂ y₂ x' y' z' : Fe C) : Prop :=
  x' = 18 * 18 * (maddJF x (-y) z x₂ y₂).1 ∧ y' = 18 * 18 * 18 * (maddJF x (-y) z x₂ y₂).2.1 ∧ z' = 18 * (maddJF x (-y) z x₂ y₂).2.2

theorem madd_ok {m : M} (p : m.g .x0 = b.base) (K : Cst C m) {x y z x₂ y₂ : Fe C} (hX : Hf C m (El kE pX cc) (3 * x)) (hN : Hf C m (El kR pN cc) (2 * y))
    (hZ : Hf C m (El kE pZ cc) z) (h13 : Hf C m (Ls 13 512) x₂) (h14 : Hf C m (Ls 14 1024) y₂) :
    T b maddC m fun m' => (∃ x' y' z', DSt C m' x' y' z' ∧ Sm18 C x y z x₂ y₂ x' y' z') ∧ Kw addR m m' ∧ Cst C m' ∧ m'.g .x0 = b.base := by
  have W : Kw addR m m := Kw.refl _ _
  -- 1
  refine T.seq (mulP_T (by decide) (T.mono (glue ent_chk (by decide) p K (xs := [_, _, _]) rfl (by decide) ⟨h13, h14, hZ⟩) fun m1 ⟨⟨hex, hey, hz3⟩, k1, K1, p1⟩ => ⟨p1, fun m2 k2 P => ?_⟩))
  have hex := (hex.to (y := x₂) (by ev_f)).keep k2 (by decide)
  have hey := (hey.to (y := y₂) (by ev_f)).keep k2 (by decide)
  obtain ⟨z3, ez3⟩ : ∃ v, v = 3 * z := ⟨_, rfl⟩
  have hz3 := (hz3.to (y := z3) (by ev_f)).keep k2 (by decide)
  refine (T.mono (mulF_n (by decide) P (K1.keep k2 (by decide)).1 ((hZ.keep k1 (by decide)).keep k2 (by decide)) hz3) fun m3 ⟨hO, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hN := hN.keep k (by decide)
  have hX := hX.keep k (by decide)
  have hZ := hZ.keep k (by decide)
  have hex := hex.keep k3 (by decide)
  have hey := hey.keep k3 (by decide)
  have hz3 := hz3.keep k3 (by decide)
  obtain ⟨zz, ezz⟩ : ∃ v, v = z * z3 := ⟨_, rfl⟩
  have hzz := hO.to (y := zz) (by rw [ezz])
  -- 2
  refine T.seq (T.app (T.mono (glue add0_chk (by decide) p K (xs := [_]) rfl (by decide) hZ) fun m4 ⟨⟨_, hA, hS⟩, k1, K1, p1⟩ => T.mono (ptr2_ok p1 (by decide)) fun m5 ⟨p3, p4, k2⟩ => ?_))
  refine T.seq (T.mono (fin_ok (o := pB / 8) (by decide) p3 p4 ((K1.keep k2 (by decide)).1) (hS.keep k2 (by decide)) ((hzz.keep k1 (by decide)).keep k2 (by decide)) ((hA.to (y := 0) rfl).keep k2 (by decide))) fun m6 ⟨hT, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hN := hN.keep k (by decide)
  have hX := hX.keep k (by decide)
  have hZ := hZ.keep k (by decide)
  have hex := hex.keep k (by decide)
  have hey := hey.keep k (by decide)
  have hz3 := hz3.keep k (by decide)
  obtain ⟨a, ea⟩ : ∃ v, v = zz + 0 := ⟨_, rfl⟩
  have ha := hT.to (y := a) (by rw [ea])
  -- 3
  refine T.seq (mulP_T (by decide) (T.nil ⟨p, fun m8 k2 P => ?_⟩))
  refine (T.mono (mulF_n (by decide) P (K.keep k2 (by decide)).1 (ha.keep k2 (by decide)) (hex.keep k2 (by decide))) fun m9 ⟨hO, k3⟩ => ?_)
  have k := k2.trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hN := hN.keep k (by decide)
  have hX := hX.keep k (by decide)
  have hZ := hZ.keep k (by decide)
  have ha := ha.keep k (by decide)
  have hey := hey.keep k (by decide)
  have hz3 := hz3.keep k (by decide)
  obtain ⟨xa, exa⟩ : ∃ v, v = a * x₂ := ⟨_, rfl⟩
  have hxa := hO.to (y := xa) (by rw [exa])
  -- 4
  refine T.seq (mulP_T (by decide) (T.mono (glue subX_chk (by decide) p K (xs := [_]) rfl (by decide) hX) fun m10 ⟨⟨hA, hS⟩, k1, K1, p1⟩ => ⟨p1, fun m11 k2 P => ?_⟩))
  have hA := (hA.to (y := -(3 * x)) (by ev_f)).keep k2 (by decide)
  have hS := hS.keep k2 (by decide)
  refine (T.mono (mulF_ok lchk_0 (by decide) P (K1.keep k2 (by decide)).1 hS ((ha.keep k1 (by decide)).keep k2 (by decide)) ((hz3.keep k1 (by decide)).keep k2 (by decide)) ((hxa.keep k1 (by decide)).keep k2 (by decide)) hA) fun m12 ⟨hO, hT, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hN := hN.keep k (by decide)
  have hX := hX.keep k (by decide)
  have hZ := hZ.keep k (by decide)
  have hey := hey.keep k (by decide)
  have hz3 := hz3.keep k (by decide)
  obtain ⟨b3, eb3⟩ : ∃ v, v = a * z3 := ⟨_, rfl⟩
  have hb3 := hO.to (y := b3) (by rw [eb3])
  obtain ⟨h, eh⟩ : ∃ v, v = xa + -(3 * x) := ⟨_, rfl⟩
  have hh := hT.to (y := h) (by rw [eh, nc_o])
  -- 5
  refine T.seq (mulP_T (by decide) (T.mono (glue h3_chk (by decide) p K (xs := [_]) rfl (by decide) hh) fun m13 ⟨⟨hh3, hA, hS⟩, k1, K1, p1⟩ => ⟨p1, fun m14 k2 P => ?_⟩))
  obtain ⟨h3, eh3⟩ : ∃ v, v = 3 * h := ⟨_, rfl⟩
  have hh3 := (hh3.to (y := h3) (by ev_f)).keep k2 (by decide)
  have hA := (hA.to (y := 0) rfl).keep k2 (by decide)
  have hS := hS.keep k2 (by decide)
  refine (T.mono (mulF_ok lchk_3 (by decide) P (K1.keep k2 (by decide)).1 hS ((hh.keep k1 (by decide)).keep k2 (by decide)) hh3 ((hb3.keep k1 (by decide)).keep k2 (by decide)) hA) fun m15 ⟨hO, hT, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hN := hN.keep k (by decide)
  have hX := hX.keep k (by decide)
  have hZ := hZ.keep k (by decide)
  have hey := hey.keep k (by decide)
  have hh := hh.keep k (by decide)
  have hz3 := hz3.keep k (by decide)
  obtain ⟨c0, ec0⟩ : ∃ v, v = h * h3 := ⟨_, rfl⟩
  have hc0 := hO.to (y := c0) (by rw [ec0])
  obtain ⟨b, eb⟩ : ∃ v, v = b3 + 0 := ⟨_, rfl⟩
  have hb := hT.to (y := b) (by rw [eb, nc_o])
  -- 6
  refine T.seq (mulP_T (by decide) (T.mono (glue add0_chk (by decide) p K (xs := [_]) rfl (by decide) hZ) fun m16 ⟨⟨hA, _, hS⟩, k1, K1, p1⟩ => ⟨p1, fun m17 k2 P => ?_⟩))
  have hA := (hA.to (y := 0) rfl).keep k2 (by decide)
  have hS := hS.keep k2 (by decide)
  refine (T.mono (mulF_ok lchk_1 (by decide) P (K1.keep k2 (by decide)).1 hS ((hb.keep k1 (by decide)).keep k2 (by decide)) ((hey.keep k1 (by decide)).keep k2 (by decide)) ((hc0.keep k1 (by decide)).keep k2 (by decide)) hA) fun m18 ⟨hO, hT, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hN := hN.keep k (by decide)
  have hX := hX.keep k (by decide)
  have hZ := hZ.keep k (by decide)
  have hh := hh.keep k (by decide)
  have hz3 := hz3.keep k (by decide)
  obtain ⟨yb, eyb⟩ : ∃ v, v = b * y₂ := ⟨_, rfl⟩
  have hyb := hO.to (y := yb) (by rw [eyb])
  obtain ⟨c, ec⟩ : ∃ v, v = c0 + 0 := ⟨_, rfl⟩
  have hc := hT.to (y := c) (by rw [ec, nc_o])
  -- 7
  refine T.seq (mulP_T (by decide) (T.mono (glue n9_chk (by decide) p K (xs := [_]) rfl (by decide) hN) fun m19 ⟨⟨hA, hS⟩, k1, K1, p1⟩ => ⟨p1, fun m20 k2 P => ?_⟩))
  have hA := (hA.to (y := 18 * y) (by ev_f)).keep k2 (by decide)
  have hS := hS.keep k2 (by decide)
  refine (T.mono (mulF_ok lchk_2 (by decide) P (K1.keep k2 (by decide)).1 hS ((hX.keep k1 (by decide)).keep k2 (by decide)) ((hc.keep k1 (by decide)).keep k2 (by decide)).r ((hyb.keep k1 (by decide)).keep k2 (by decide)) hA) fun m21 ⟨hO, hT, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hN := hN.keep k (by decide)
  have hZ := hZ.keep k (by decide)
  have hc := hc.keep k (by decide)
  have hh := hh.keep k (by decide)
  have hz3 := hz3.keep k (by decide)
  obtain ⟨w0, ew0⟩ : ∃ v, v = 3 * x * c := ⟨_, rfl⟩
  have hw0 := hO.to (y := w0) (by rw [ew0])
  obtain ⟨r, er⟩ : ∃ v, v = 2 * yb + 18 * y := ⟨_, rfl⟩
  have hr := hT.to (y := r) (by rw [er, nc_t])
  -- 8
  refine T.seq (mulP_T (by decide) (T.mono (glue add0_chk (by decide) p K (xs := [_]) rfl (by decide) hZ) fun m22 ⟨⟨_, hA, hS⟩, k1, K1, p1⟩ => ⟨p1, fun m23 k2 P => ?_⟩))
  have hA := (hA.to (y := 0) rfl).keep k2 (by decide)
  have hS := hS.keep k2 (by decide)
  refine (T.mono (mulF_ok lchk_0 (by decide) P (K1.keep k2 (by decide)).1 hS ((hh.keep k1 (by decide)).keep k2 (by decide)) ((hz3.keep k1 (by decide)).keep k2 (by decide)) ((hw0.keep k1 (by decide)).keep k2 (by decide)) hA) fun m24 ⟨hO, hT, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hN := hN.keep k (by decide)
  have hZ := hZ.keep k (by decide)
  have hc := hc.keep k (by decide)
  have hh := hh.keep k (by decide)
  have hr := hr.keep k (by decide)
  obtain ⟨zh, ezh⟩ : ∃ v, v = h * z3 := ⟨_, rfl⟩
  have hzh := hO.to (y := zh) (by rw [ezh])
  obtain ⟨w, ew⟩ : ∃ v, v = w0 + 0 := ⟨_, rfl⟩
  have hw := hT.to (y := w) (by rw [ew, nc_o])
  -- 9
  refine T.seq (mulP_T (by decide) (T.mono (glue add0t_chk (by decide) p K (xs := [_]) rfl (by decide) hZ) fun m25 ⟨⟨hA, hS⟩, k1, K1, p1⟩ => ⟨p1, fun m26 k2 P => ?_⟩))
  have hA := (hA.to (y := 0) rfl).keep k2 (by decide)
  have hS := hS.keep k2 (by decide)
  refine (T.mono (mulF_ok lchk_2 (by decide) P (K1.keep k2 (by decide)).1 hS ((hh.keep k1 (by decide)).keep k2 (by decide)) ((hc.keep k1 (by decide)).keep k2 (by decide)).r ((hzh.keep k1 (by decide)).keep k2 (by decide)) hA) fun m27 ⟨hO, hT, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hN := hN.keep k (by decide)
  have hr := hr.keep k (by decide)
  have hw := hw.keep k (by decide)
  obtain ⟨ch, ech⟩ : ∃ v, v = h * c := ⟨_, rfl⟩
  have hch := hO.to (y := ch) (by rw [ech])
  obtain ⟨Z', eZ'⟩ : ∃ v, v = 2 * zh + 0 := ⟨_, rfl⟩
  have hZ := hT.to (y := Z') (by rw [eZ', nc_t])
  -- 10
  refine T.seq (mulP_T (by decide) (T.mono (glue add0_chk (by decide) p K (xs := [_]) rfl (by decide) hZ) fun m28 ⟨⟨_, hA, hS⟩, k1, K1, p1⟩ => ⟨p1, fun m29 k2 P => ?_⟩))
  have hA := (hA.to (y := 0) rfl).keep k2 (by decide)
  have hS := hS.keep k2 (by decide)
  refine (T.mono (mulF_ok lchk_0 (by decide) P (K1.keep k2 (by decide)).1 hS ((hr.keep k1 (by decide)).keep k2 (by decide)) ((hr.keep k1 (by decide)).keep k2 (by decide)).r ((hch.keep k1 (by decide)).keep k2 (by decide)) hA) fun m30 ⟨hO, hT, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hN := hN.keep k (by decide)
  have hZ := hZ.keep k (by decide)
  have hr := hr.keep k (by decide)
  have hw := hw.keep k (by decide)
  obtain ⟨rr, err⟩ : ∃ v, v = r * r := ⟨_, rfl⟩
  have hrr := hO.to (y := rr) (by rw [err])
  obtain ⟨d, ed⟩ : ∃ v, v = ch + 0 := ⟨_, rfl⟩
  have hd := hT.to (y := d) (by rw [ed, nc_o])
  -- 11
  refine T.seq (mulP_T (by decide) (T.mono (glue ew_chk (by decide) p K (xs := [_, _]) rfl (by decide) ⟨hd, hw⟩) fun m31 ⟨⟨hA, hS⟩, k1, K1, p1⟩ => ⟨p1, fun m32 k2 P => ?_⟩))
  have hA := (hA.to (y := -(4 * d + 8 * w)) (by ev_f)).keep k2 (by decide)
  have hS := hS.keep k2 (by decide)
  refine (T.mono (mulF_ok lchk_0 (by decide) P (K1.keep k2 (by decide)).1 hS ((hd.keep k1 (by decide)).keep k2 (by decide)) ((hN.keep k1 (by decide)).keep k2 (by decide)) ((hrr.keep k1 (by decide)).keep k2 (by decide)) hA) fun m33 ⟨hO, hT, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hZ := hZ.keep k (by decide)
  have hr := hr.keep k (by decide)
  have hw := hw.keep k (by decide)
  obtain ⟨q0, eq0⟩ : ∃ v, v = d * (2 * y) := ⟨_, rfl⟩
  have hq0 := hO.to (y := q0) (by rw [eq0])
  obtain ⟨X', eX'⟩ : ∃ v, v = rr + -(4 * d + 8 * w) := ⟨_, rfl⟩
  have hX := hT.to (y := X') (by rw [eX', nc_o])
  -- 12
  refine T.seq (mulP_T (by decide) (T.mono (glue dT_chk (by decide) p K (xs := [_, _]) rfl (by decide) ⟨hw, hX⟩) fun m34 ⟨⟨ht, hA, hS⟩, k1, K1, p1⟩ => ⟨p1, fun m35 k2 P => ?_⟩))
  obtain ⟨t, et⟩ : ∃ v, v = 4 * w - X' := ⟨_, rfl⟩
  have ht := (ht.to (y := t) (by ev_f)).keep k2 (by decide)
  have hA := (hA.to (y := 0) rfl).keep k2 (by decide)
  have hS := hS.keep k2 (by decide)
  refine (T.mono (mulF_ok lchk_0 (by decide) P (K1.keep k2 (by decide)).1 hS ((hr.keep k1 (by decide)).keep k2 (by decide)) ht ((hq0.keep k1 (by decide)).keep k2 (by decide)) hA) fun m36 ⟨hO, hT, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hX := hX.keep k (by decide)
  have hZ := hZ.keep k (by decide)
  obtain ⟨s, es⟩ : ∃ v, v = r * t := ⟨_, rfl⟩
  have hs := hO.to (y := s) (by rw [es])
  obtain ⟨q, eq⟩ : ∃ v, v = q0 + 0 := ⟨_, rfl⟩
  have hq := hT.to (y := q) (by rw [eq, nc_o])
  -- 13
  refine T.seq (mulP_T (by decide) (T.mono (glue q72_chk (by decide) p K (xs := [_]) rfl (by decide) hq) fun m37 ⟨⟨hq4, hA, hS⟩, k1, K1, p1⟩ => ⟨p1, fun m38 k2 P => ?_⟩))
  have hq4 := (hq4.to (y := 4 * q) (by ev_f)).keep k2 (by decide)
  have hA := (hA.to (y := 72 * q) (by ev_f)).keep k2 (by decide)
  have hS := hS.keep k2 (by decide)
  refine (T.mono (mulF_ok lchk_2 (by decide) P (K1.keep k2 (by decide)).1 hS ((hZ.keep k1 (by decide)).keep k2 (by decide)) ((hZ.keep k1 (by decide)).keep k2 (by decide)).r ((hs.keep k1 (by decide)).keep k2 (by decide)) hA) fun m39 ⟨hO, hT, k3⟩ => ?_)
  have k := (k1.trans k2).trans k3
  have W := (W.trans k).mono (wr' := addR) (by decide)
  have K := K.keep k (by decide)
  have p := (k.g .x0 (by decide)).trans p
  have hX := hX.keep k (by decide)
  have hZ := hZ.keep k (by decide)
  obtain ⟨zq, ezq⟩ : ∃ v, v = Z' * Z' := ⟨_, rfl⟩
  have hzq := hO.to (y := zq) (by rw [ezq])
  obtain ⟨n, en⟩ : ∃ v, v = 2 * s + 72 * q := ⟨_, rfl⟩
  have hn := hT.to (y := n) (by rw [en, nc_t])
  -- 14
  refine T.seq (T.app (T.mono (glue cpN_chk (by decide) p K (xs := [_]) rfl (by decide) hn) fun m40 ⟨⟨hN, hA, hS⟩, k1, K1, p1⟩ => T.mono (ptr2_ok p1 (by decide)) fun m41 ⟨p3, p4, k2⟩ => ?_))
  refine T.seq (T.mono (fin_ok (o := pA / 8) (by decide) p3 p4 ((K1.keep k2 (by decide)).1) (hS.keep k2 (by decide)) ((hzq.keep k1 (by decide)).keep k2 (by decide))
    ((hA.to (y := 0) rfl).keep k2 (by decide))) fun m42 ⟨hT, k3⟩ => ?_)
  have hN := ((hN.to (y := 2 * (s + 36 * q)) (by ev_f)).keep k2 (by decide)).keep k3 (by decide)
  have k := (k1.trans k2).trans k3
  have hA := (hT.to (y := Z' * Z') (by rw [ezq]; exact Semiring.add_zero _)).r
  refine T.mono (start_ok ((k.g .x0 (by decide)).trans p) (K.keep k (by decide)) hN (hX.keep k (by decide)).r hA) fun m43 ⟨⟨gX, gN, gS, gU, gV, gF⟩, k4, K4, p4⟩ => ?_
  obtain ⟨i1, i2, i3⟩ := madd_id ez3 ezz ea exa eb3 eh eh3 ec0 eb eyb ec ew0 er ezh ew ech eZ' err ed eq0 eX' et es eq
  refine ⟨⟨X', s + 36 * q, Z', ⟨gX, gN, (hZ.keep k (by decide)).keep k4 (by decide), gS, _, _, _, gU, gV, gF, ?_⟩, i1.trans (mj_1 ..).symm, i2.trans (mj_2 ..).symm, i3⟩,
    ((W.trans k).trans k4).mono (by decide), K4, p4⟩
  · exact st_id _ _ _

end VG.Proof.Fe58.AArch64.Hyb
