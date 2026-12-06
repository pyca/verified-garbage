module

public import VerifiedGarbage.Proof.Fe58.AArch64.Det
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Joint
public import VerifiedGarbage.Proof.Weierstrass.Joint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Impl.Fe58.AArch64.P521Joint
import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.JacAdd
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# P-521's joint multiplication in nine limbs of 58 bits (AArch64)

`Impl/Fe58/AArch64/P521Joint.lean`, whose loop is proven correct and constant time for digits that are public in one go (`D`).
-/

-- separate module: the loop's proofs, which a change to the verification does not rebuild
@[expose] public section

namespace VG.Proof.Fe58.AArch64.Joint

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Proof.Fe58.AArch64
open VG.Spec.Weierstrass VG.Proof.Weierstrass
open VG.Proof.Mont (ofs)

variable {C : Curve}

/-! ## The accumulator -/

/-- The accumulator's coordinates, if it is set. -/
abbrev Ac (C : Curve) := Option (Fe C × Fe C × Fe C)

/-- Its slots, and the word that says whether it is set. -/
def xyz : Ac C → Fe C × Fe C × Fe C
  | none => (0, 0, 0)
  | some a => a
def flag : Ac C → BitVec 64
  | none => 0
  | some _ => 1

def aDbl : Ac C → Ac C
  | none => none
  | some (X, Y, Z) => some (dblJF X Y Z)

def aAdd (e : Fe C × Fe C) : Ac C → Ac C
  | none => some (e.1, e.2, 1)
  | some (X, Y, Z) => some (maddJF X Y Z e.1 e.2)

/-- The coordinates of a point, which is not infinity. -/
def xyOf : Point C → Fe C × Fe C
  | .infinity => (0, 0)
  | .affine x y => (x, y)

/-- The entry of digit `j` of `k`, of width `w`, with the digit's sign. -/
def aEnt (P : Point C) (w k j : Nat) : Fe C × Fe C :=
  let e := xyOf (mul (FastNaf.magnitude w k j) P)
  (e.1, if FastNaf.negative w k j then -e.2 else e.2)

/-- The accumulator after digit `j` of `k`. -/
def aDig (P : Point C) (w k j : Nat) (a : Ac C) : Ac C := if FastNaf.magnitude w k j = 0 then a else aAdd (aEnt P w k j) a

def aStep (G Q : Point C) (u v j : Nat) (a : Ac C) : Ac C := aDig G 9 u j (aDig Q 5 v j (aDbl a))

/-- The accumulator where `j` digits are left. -/
def aK (G Q : Point C) (u v j : Nat) : Ac C := if j < 522 then aStep G Q u v j (aK G Q u v (j + 1)) else none
termination_by 522 - j

/-- What the accumulator stands for. One whose `Z` is zero stays so. -/
def AcPt (a : Ac C) (A : Point C) : Prop :=
  match a with
  | none => A = .infinity
  | some (X, Y, Z) => Z = 0 ∨ InvJ C X Y Z A

theorem acPt_dbl (H : Crv C) {a : Ac C} {A : Point C} (hA : onCurve C A = true) (h : AcPt a A) : AcPt (aDbl a) (add A A) := by
  match a, h with
  | none, h => exact (congrArg (fun A => add A A) (show A = .infinity from h)).trans rfl
  | some (X, Y, Z), .inl h => exact .inl ((dblJF_z X Y Z).trans (by rw [h]; grind))
  | some (X, Y, Z), .inr h => exact .inr (h.dbl H.law H.am3 hA)

theorem acPt_add (H : Crv C) {a : Ac C} {A B : Point C} {e : Fe C × Fe C} (hA : onCurve C A = true) (hB : onCurve C B = true) (h : AcPt a A)
    (he : InvJ C e.1 e.2 1 B) : AcPt (aAdd e a) (add A B) := by
  match a, h with
  | none, h =>
    have : add A B = B := by rw [show A = .infinity from h]; exact infinity_add' B
    rw [this]; exact .inr he
  | some (X, Y, Z), h =>
    by_cases hz : (maddJF X Y Z e.1 e.2).2.2 = 0
    · exact .inl hz
    rw [maddJF_z] at hz
    have hZ : Z ≠ 0 := fun h => hz (by rw [h]; grind)
    have h := h.resolve_left hZ
    cases B with
    | infinity => exact absurd ((he.z_zero_iff H.law).mpr rfl) H.law.one_ne_zero
    | affine x y =>
      obtain ⟨ex, ey⟩ := he.affine_coords H.law
      obtain rfl : x = e.1 := by rw [ex]; grind
      obtain rfl : y = e.2 := by rw [ey]; grind
      refine .inr (h.madd H.law H.am3 hA hB hZ fun hAB => hz ?_)
      subst hAB
      rw [(h.affine_coords H.law).1]; grind

theorem xy_of (H : Crv C) {x y : Fe C} {A : Point C} (h : InvJ C x y 1 A) : x = (xyOf A).1 ∧ y = (xyOf A).2 := by
  cases A with
  | infinity => exact absurd ((h.z_zero_iff H.law).mpr rfl) H.law.one_ne_zero
  | affine a b =>
    have e := h.affine_coords H.law
    exact ⟨e.1.trans (by show a * _ = a; grind), e.2.trans (by show b * _ = b; grind)⟩

theorem inv_xy (H : Crv C) {A : Point C} (h : A ≠ .infinity) : InvJ C (xyOf A).1 (xyOf A).2 1 A := by
  cases A with
  | infinity => exact absurd rfl h
  | affine x y => exact .affine H.law x y

theorem acPt_dig (H : Crv C) {a : Ac C} {A P : Point C} (hA : onCurve C A = true) (hP : onCurve C P = true) (h : AcPt a A) {w k j : Nat}
    (h0 : FastNaf.magnitude w k j ≠ 0 → mul (FastNaf.magnitude w k j) P ≠ .infinity) : AcPt (aDig P w k j a) (add A (FastNaf.point C P w k j)) := by
  unfold aDig FastNaf.point
  split
  · rename_i hm
    have hi : mul 0 P = .infinity := by rw [mul]; rfl
    rw [hm, hi, show (if FastNaf.negative w k j then negPt .infinity else .infinity : Point C) = .infinity by split <;> rfl, add_infinity]
    exact h
  · rename_i hm
    have hi := inv_xy H (h0 hm)
    refine acPt_add H hA (FastNaf.onCurve_point H.law hP w k j) h ?_
    unfold aEnt
    split
    · exact hi.negY
    · exact hi

theorem aK_pt (H : Crv C) {G Q : Point C} (hG : onCurve C G = true) (hQ : onCurve C Q = true) (hG0 : G ≠ .infinity) (hQ0 : Q ≠ .infinity) {u v : Nat} (hu : u < 2 ^ 521) (hv : v < 2 ^ 521) :
    ∀ i ≤ 522, AcPt (aK G Q u v (522 - i)) (jointPoint G Q u v (522 - i) 9)
  | 0, _ => by
    rw [aK, ite_eq_right (by decide)]
    exact jointPoint_topB G Q hu hv 9
  | i + 1, hi => by
    have ih := aK_pt H hG hQ hG0 hQ0 hu hv i (by omega)
    obtain ⟨j, hj⟩ : ∃ j, j = 522 - (i + 1) := ⟨_, rfl⟩
    rw [← hj]
    rw [show 522 - i = j + 1 by omega] at ih
    have hA := jointPoint_curve H.law hG hQ u v (j + 1) 9
    have nz {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity) {w k : Nat} (hl : FastNaf.magnitude w k j < C.n) (hm : FastNaf.magnitude w k j ≠ 0) : mul (FastNaf.magnitude w k j) P ≠ .infinity := fun e => by
      have h1 := Nat.le_of_dvd (by omega) (H.ord P hP hP0 _ e)
      omega
    have l5 : FastNaf.magnitude 5 v j < C.n := by have := FastNaf.magnitude_le (.inl rfl : FastNaf.Width 5) v j; have := H.n1; omega
    have l9 : FastNaf.magnitude 9 u j < C.n := by have : FastNaf.magnitude 9 u j ≤ 255 := FastNaf9.magnitude_le u j; have := H.n9; omega
    have h1 := acPt_dig H (H.law.onCurve_add hA hA) hQ (acPt_dbl H hA ih) (w := 5) (k := v) (j := j) (nz hQ hQ0 l5)
    have h2 := acPt_dig H (H.law.onCurve_add (H.law.onCurve_add hA hA) (FastNaf.onCurve_point H.law hQ 5 v j)) hG h1 (w := 9) (k := u) (j := j) (nz hG hG0 l9)
    rw [jointPoint_step H.law hG hQ u v j 9] at h2
    rw [aK, ite_eq_left (by omega)]
    exact h2

/-! ## The loop's states -/

/-- What an entry's slots are. -/
abbrev dW : Nat → Prop := fun i => 117 ≤ i ∧ i < 135

/-- The vector registers the loop writes: the table's selection's, and any a doubling writes. -/
abbrev jV : List VReg := lpV ++ dblV

/-- The area where `j` digits are left, with the accumulator `a`. -/
structure LM (b : Addr) (Q : Point C) (j : Nat) (a : Ac C) (m₀ m : M) : Prop where
  t : Tbl b 8 Q m
  l0 : m.ln 0 = BitVec.ofNat 64 j
  l1 : m.ln 1 = m₀.ln 1
  bd : Bd accV m
  fl : m.w 135 = flag a
  ac : (ev C.p m 4, ev C.p m 5, ev C.p m 6) = xyz a
  fr : Kv tR jV (fun j => j < 450) m₀ m

theorem Tbl.kv {b : Addr} {P : Point C} {m m' : M} (h : Tbl b 8 P m) {vs : List VReg} {W : Nat → Prop} (k : Kv stepR vs W m m') (hW : ∀ i, 234 ≤ i → ¬ W i) : Tbl b 8 P m' := by
  have s (n : Nat) (hn : 26 ≤ n) : Sm m' n m n := k.sm fun i _ => hW _ (by omega)
  refine ⟨h.cx.kv k (by decide) (by decide), fun n h1 h2 h3 => (s n h1).lt (h.tb n h1 h2 h3), fun i hi => ?_⟩
  unfold Ent
  rw [(s _ (by omega)).ev, (s _ (by omega)).ev]
  exact h.e i hi

/-- Another accumulator, after code that writes the vector registers `vs`, not `v30`, and no word of the table. -/
theorem LM.upW {b : Addr} {Q : Point C} {j : Nat} {a a' : Ac C} {m₀ m m' : M} {vs : List VReg} {W : Nat → Prop} (h : LM b Q j a m₀ m)
    (k : Kv stepR vs W m m') (hv : ∀ r ∈ vs, r ∈ jV) (h30 : VReg.v30 ∉ vs) (hW : ∀ i, W i → i < 234) (bd : Bd accV m')
    (fl : m'.w 135 = flag a') (ac : (ev C.p m' 4, ev C.p m' 5, ev C.p m' 6) = xyz a') : LM b Q j a' m₀ m' := by
  have v := k.v .v30 h30
  exact ⟨Tbl.kv h.t k fun i h hw => by have := hW i hw; omega, (congrArg (BitVec.extractLsb' (64 * 0) 64) v).trans h.l0,
    (congrArg (BitVec.extractLsb' (64 * 1) 64) v).trans h.l1, bd, fl, ac, h.fr.trans k (by decide) hv fun i hw => by have := hW i hw; omega⟩

/-- Another accumulator. -/
theorem LM.up {b : Addr} {Q : Point C} {j : Nat} {a a' : Ac C} {m₀ m m' : M} (h : LM b Q j a m₀ m) (k : Kv stepR [.v31] (fun i => i < 136) m m') (bd : Bd accV m')
    (fl : m'.w 135 = flag a') (ac : (ev C.p m' 4, ev C.p m' 5, ev C.p m' 6) = xyz a') : LM b Q j a' m₀ m' :=
  h.upW k (by decide) (by decide) (fun _ h => Nat.lt_trans h (by decide)) bd fl ac

theorem LM.kv {b : Addr} {Q : Point C} {j : Nat} {a : Ac C} {m₀ m m' : M} (h : LM b Q j a m₀ m) (k : Kv stepR [.v31] dW m m') : LM b Q j a m₀ m' := by
  have s (n : Nat) (hn : n ∈ accV) : Sm m' n m n := k.sm fun i _ => by
    have : n < 7 := (by decide : ∀ n ∈ accV, n < 7) n hn
    simp only [dW]; omega
  have v := k.v .v30 (by decide)
  refine ⟨Tbl.kv h.t k fun i h => by simp only [dW]; omega, (congrArg (BitVec.extractLsb' (64 * 0) 64) v).trans h.l0, (congrArg (BitVec.extractLsb' (64 * 1) 64) v).trans h.l1,
    fun n hn => (s n hn).lt (h.bd n hn), (k.w _ (by simp [dW])).trans h.fl, ?_, h.fr.trans k (by decide) (by decide) fun i h => by simp only [dW] at h; omega⟩
  rw [(s 4 (by decide)).ev, (s 5 (by decide)).ev, (s 6 (by decide)).ev]
  exact h.ac

/-- The digits of `k`, outside the area. -/
def Dig (b : Addr) (d w k : Nat) (s : State) : Prop :=
  ∀ j < 522, InRegions (s.rd ++ s.wr) (b - BitVec.ofNat 64 d + BitVec.ofNat 64 (j + 1)) 1 ∧ s.mem (b - BitVec.ofNat 64 d + BitVec.ofNat 64 (j + 1)) = FastNaf.byte w k j

/-- The width-nine digits of `k`, outside the area: byte `i` of them two bytes after `b - d`. -/
def DigW (b : Addr) (d k : Nat) (s : State) : Prop :=
  ∀ i < 1044, InRegions (s.rd ++ s.wr) (b - BitVec.ofNat 64 d + BitVec.ofNat 64 (i + 2)) 1 ∧ s.mem (b - BitVec.ofNat 64 d + BitVec.ofNat 64 (i + 2)) = FastNaf.wbyte k i

/-- A word of the generator's table: word `k` of entry `i`. -/
def gA (T : Addr) (i k : Nat) : Addr := T + BitVec.ofNat 64 (144 * i) + BitVec.ofNat 64 (8 * k)

/-- The generator's table, outside the area. -/
structure Gen (b T : Addr) (G : Point C) (s : State) : Prop where
  sym : s.syms "VG_P521_GTAB" = T
  rd : ∀ i < 128, ∀ k < 18, InRegions (s.rd ++ s.wr) (gA T i k) 8
  out : ∀ i < 128, ∀ k < 18, ∀ c < 8, 4096 ≤ ofs b (gA T i k + BitVec.ofNat 64 c)
  e : ∀ i < 128, ∃ x y : Fe C, InvJ C x y 1 (mul (2 * i + 1) G) ∧ Fin.ofNat C.p (wnum fun k => (s.mem.readW (gA T i k) 64).toNat) = x * R55 C ∧
    Fin.ofNat C.p (wnum fun k => (s.mem.readW (gA T i (9 + k)) 64).toNat) = y * R55 C

/-- What the loop starts from, outside the area. -/
structure Jo (b T S : Addr) (G : Point C) (u v : Nat) (s : State) : Prop where
  ar : Ar b s
  sp : s.sp = S
  q : Dig b QD 5 v s
  g : DigW b GD u s
  t : Gen b T G s

/-- The loop's states, from `s₀`. -/
structure LS (b T S : Addr) (G Q : Point C) (u v : Nat) (X : M → Prop) (j : Nat) (a : Ac C) (s₀ s : State) : Prop where
  o : Jo b T S G u v s₀
  fr : Fr b s₀ s
  sy : s.syms = s₀.syms
  l : LM b Q j a (look b s₀) (look b s)
  x : X (look b s)

section
variable {b τ S : Addr} {G Q : Point C} {u v : Nat} {X Y : M → Prop} {j j' : Nat} {a a' : Ac C} {c : Prog isa}

abbrev CT (rs : List Reg) (c : Prog isa) : Prop := CTs "VG_P521_GTAB" rs c

theorem LS.pub {s₀ s : State} (h : LS b τ S G Q u v X j a s₀ s) : s.sp = S ∧ s.syms "VG_P521_GTAB" = τ := ⟨h.fr.sp.trans h.o.sp, by rw [h.sy]; exact h.o.t.sym⟩

theorem D.st {rs : List Reg} (hc : CT rs c) (g : Reg → BitVec 64) (hg : ∀ m, m.g .x0 = b → X m → ∀ r ∈ rs, m.g r = g r)
    (h : ∀ s₀ s, LS b τ S G Q u v X j a s₀ s → Ar b s → WP isa c s fun t => (LM b Q j' a' (look b s₀) (look b t) ∧ Y (look b t)) ∧ Fr b s t) :
    D c (LS b τ S G Q u v X j a) (LS b τ S G Q u v Y j' a') :=
  D.of hc g (fun _ _ hs => ⟨hs.pub.1, hs.pub.2, hg _ hs.l.t.cx.x0 hs.x⟩) fun s₀ s hs =>
    WP.mono_syms (h s₀ s hs (hs.o.ar.of hs.fr)) fun _ ⟨⟨l, y⟩, f⟩ e => ⟨hs.o, hs.fr.trans f, e.trans hs.sy, l, y⟩

theorem D.t {rs : List Reg} (hc : CT rs c) (g : Reg → BitVec 64) (hg : ∀ m, m.g .x0 = b → X m → ∀ r ∈ rs, m.g r = g r)
    (h : ∀ m₀ m, LM b Q j a m₀ m → X m → T b c m fun m' => LM b Q j' a' m₀ m' ∧ Y m') : D c (LS b τ S G Q u v X j a) (LS b τ S G Q u v Y j' a') :=
  D.st hc g hg fun _ s hs ha => h _ _ hs.l hs.x s ha rfl

end

/-! ## A digit -/

abbrev X0 : M → Prop := fun _ => True
abbrev Xc (j : Nat) : M → Prop := fun m => m.g T0 = BitVec.ofNat 64 j
abbrev Xb (y : Nat) (a : Ac C) : M → Prop := fun m => m.g (B 0) = BitVec.ofNat 64 y ∧ m.g (B 1) = flag a
abbrev Xe (e : Fe C × Fe C) (a : Ac C) : M → Prop := fun m => Bd [13, 14] m ∧ (ev C.p m 13, ev C.p m 14) = e ∧ m.g (B 1) = flag a

section
variable {b τ S : Addr} {G Q : Point C} {u v : Nat} {j : Nat} {a : Ac C}

theorem count_D : D (.block count) (LS b τ S G Q u v X0 j a) (LS b τ S G Q u v (Xc j) j a) :=
  D.t (rs := []) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs []) (fun _ _ _ _ h => h) (by taint_decide)) (fun _ => 0) (fun _ _ _ _ h => absurd h (by simp)) fun m₀ m l _ =>
    T.run rfl ⟨l.kv (((kp_set _ _ _).mono (by decide) (W' := dW) fun _ h => absurd h id).kv [.v31]), l.l0⟩

theorem below {d : Nat} (hd : d < 4096 ∧ 522 < d) (hj : j < 522) : 0 + 4096 ≤ ofs b (b - BitVec.ofNat 64 d + BitVec.ofNat 64 (j + 1)) := by
  have e : b - BitVec.ofNat 64 d + BitVec.ofNat 64 (j + 1) - b = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 d := by grind
  rw [ofs, e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The digit's byte, and whether the accumulator is set. -/
theorem byte_D {d w k : Nat} (hd : d < 4096 ∧ 522 < d) (hj : j < 522) (hD : ∀ s, Jo b τ S G u v s → Dig b d w k s) (ht : CT [.x0, T0] (.block (byte d))) :
    D (.block (byte d)) (LS b τ S G Q u v (Xc (j + 1)) (j + 1) a) (LS b τ S G Q u v (Xb (FastNaf.byte w k j).toNat a) (j + 1) a) := by
  refine D.st ht (fun r => if r = .x0 then b else BitVec.ofNat 64 (j + 1)) (fun m h0 hc r hr => ?_) fun s₀ s hs ha => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h0
    · exact hc
  have x0 := hs.l.t.cx.x0
  have hm : T b (.block ([.movz .x T1 (BitVec.ofNat 16 d) 0, .sub .x T1 .x0 T1, .add .x T1 T1 T0] : List Instr)) (look b s) fun m' =>
      m'.g T1 = b - BitVec.ofNat 64 d + BitVec.ofNat 64 (j + 1) ∧ Kp [T1] nW (look b s) m' := by
    refine T.cons rfl (T.cons rfl (T.cons rfl (T.nil ⟨?_, (kp_set2 ..).trans (kp_set ..) (fun _ h => h) fun _ h => h⟩)))
    show (look b s).g .x0 - (BitVec.ofNat 16 d).setWidth 64 + (look b s).g T0 = _
    rw [x0, hs.x, BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]
  refine WP.block_append_iff (l₁ := [_, _, _]) (l₂ := [_, _]) |>.mpr (WP.mono (hm s ha rfl) fun s1 ⟨⟨g1, k1⟩, f1⟩ => ?_)
  have g1 : s1.gpr T1 = _ := g1
  obtain ⟨r, v'⟩ := hD _ hs.o j hj
  obtain ⟨s2, x2, l2, f2⟩ := ldrb_ok (b := b) (s := s1) (t := B 0) (n := T1) (o := 0) (by decide) (BitVec.add_zero _) (by rw [g1, f1.rd, f1.wr, hs.fr.rd, hs.fr.wr]; exact r)
  have hv : s1.mem (s1.gpr T1) = FastNaf.byte w k j := by
    rw [g1, ← v']
    have := below hd hj (b := b)
    refine (f1.mem _ ?_).trans (hs.fr.mem _ ?_) <;> exact fun w hw => List.mem_singleton.mp hw ▸ .inr this
  refine WP.block_cons_iff.mpr ⟨s2, x2, ?_⟩
  rw [hv] at l2
  have g2 : (look b s2).g .x0 = b := by rw [l2]; exact (k1.g _ (by decide)).trans x0
  have i2 := ix_at (u := 0) (g2.trans (show b = b + BitVec.ofNat 64 (8 * 0) by simp)) (o := FL) 135 rfl (by decide)
  have k2 : Kp [T1, B 0] nW (look b s) (look b s2) := by rw [l2]; exact (k1.mono (by decide) fun _ h => h).trans (kp_set ..) (by decide) fun _ h => h
  have k3 : Kp [T1, B 0, B 1] nW (look b s) ((look b s2).set (B 1) ((look b s2).w 135)) := (k2.mono (by decide) fun _ h => h).trans (kp_set ..) (by decide) fun _ h => h
  have hl : T b (.block [.ldr .x (B 1) .x0 FL]) (look b s2) fun m' => LM b Q (j + 1) a (look b s₀) m' ∧ Xb (FastNaf.byte w k j).toNat a m' := by
    refine T.cons (by simp only [VG.Proof.Fe58.AArch64.ex, i2]; rfl) (T.nil ⟨hs.l.kv ((k3.mono (by decide) (W' := dW) fun _ h => absurd h id).kv _), ?_, (k2.w _ id).trans hs.l.fl⟩)
    show (look b s2).g (B 0) = _
    rw [l2]; rfl
  exact WP.mono (hl s2 ((ha.of f1).of f2) rfl) fun t ⟨q, f3⟩ => ⟨q, (f1.trans f2).trans f3⟩

abbrev Xb9 (y z : Nat) (a : Ac C) : M → Prop := fun m => m.g (B 0) = BitVec.ofNat 64 y ∧ m.g T0 = BitVec.ofNat 64 z ∧ m.g (B 1) = flag a

theorem below2 {d i : Nat} (hd : d < 4096 ∧ 1045 < d) (hi : i < 1044) : 0 + 4096 ≤ ofs b (b - BitVec.ofNat 64 d + BitVec.ofNat 64 (i + 2)) := by
  have e : b - BitVec.ofNat 64 d + BitVec.ofNat 64 (i + 2) - b = BitVec.ofNat 64 (i + 2) - BitVec.ofNat 64 d := by grind
  rw [ofs, e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem wbyte_lo (k j : Nat) : FastNaf.wbyte k (2 * j) = FastNaf.byte 9 k j := by
  have e1 : (FastNaf.word k j).toNat = if FastNaf.negative 9 k j then 65536 - FastNaf.magnitude 9 k j else FastNaf.magnitude 9 k j := FastNaf9.word_toNat k j
  have l : FastNaf.magnitude 9 k j ≤ 255 := FastNaf9.magnitude_le k j
  have h0 := FastNaf.negative_magnitude_pos 9 k j
  apply BitVec.eq_of_toNat_eq
  rw [FastNaf.byte_toNat, FastNaf.wbyte, Nat.mul_div_cancel_left j (by decide), Nat.mul_mod_right, BitVec.extractLsb'_toNat, e1]
  cases hn : FastNaf.negative 9 k j
  · simp only [Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.shiftRight_zero]; omega
  · have := h0 hn
    simp only [ite_true, Nat.mul_zero, Nat.shiftRight_zero]; omega

theorem wbyte_hi (k j : Nat) : decide (128 ≤ (FastNaf.wbyte k (2 * j + 1)).toNat) = FastNaf.negative 9 k j := by
  have e1 : (FastNaf.word k j).toNat = if FastNaf.negative 9 k j then 65536 - FastNaf.magnitude 9 k j else FastNaf.magnitude 9 k j := FastNaf9.word_toNat k j
  have l : FastNaf.magnitude 9 k j ≤ 255 := FastNaf9.magnitude_le k j
  have h0 := FastNaf.negative_magnitude_pos 9 k j
  rw [FastNaf.wbyte, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, BitVec.extractLsb'_toNat, e1, Nat.shiftRight_eq_div_pow]
  cases hn : FastNaf.negative 9 k j
  · simp only [Bool.false_eq_true, ite_false]; exact decide_eq_false (by omega)
  · have := h0 hn
    simp only [ite_true]; exact decide_eq_true (by omega)

/-- The two bytes of a digit of width nine, and whether the accumulator is set. -/
theorem byteG_D {k : Nat} (hj : j < 522) (hD : ∀ s, Jo b τ S G u v s → DigW b GD k s) (ht : CT [.x0, T0] (.block byteG)) :
    D (.block byteG) (LS b τ S G Q u v (Xc (j + 1)) (j + 1) a) (LS b τ S G Q u v (Xb9 (FastNaf.byte 9 k j).toNat (FastNaf.wbyte k (2 * j + 1)).toNat a) (j + 1) a) := by
  refine D.st ht (fun r => if r = .x0 then b else BitVec.ofNat 64 (j + 1)) (fun m h0 hc r hr => ?_) fun s₀ s hs ha => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h0
    · exact hc
  have x0 := hs.l.t.cx.x0
  have hm : T b (.block ([.movz .x T1 (BitVec.ofNat 16 GD) 0, .sub .x T1 .x0 T1, .add .x T1 T1 T0, .add .x T1 T1 T0] : List Instr)) (look b s) fun m' =>
      m'.g T1 = b - BitVec.ofNat 64 GD + BitVec.ofNat 64 (2 * j + 2) ∧ Kp [T1] nW (look b s) m' := by
    refine T.cons rfl (T.cons rfl (T.cons rfl (T.cons rfl (T.nil ⟨?_, ((kp_set2 ..).trans (kp_set ..) (fun _ h => h) fun _ h => h).trans (kp_set ..) (fun _ h => h) fun _ h => h⟩))))
    show (look b s).g .x0 - (BitVec.ofNat 16 GD).setWidth 64 + (look b s).g T0 + (look b s).g T0 = _
    rw [x0, hs.x, BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (b - BitVec.ofNat 64 GD + BitVec.ofNat 64 ·) (by omega)
  refine WP.block_append_iff (l₁ := [_, _, _, _]) (l₂ := [_, _, _]) |>.mpr (WP.mono (hm s ha rfl) fun s1 ⟨⟨g1, k1⟩, f1⟩ => ?_)
  have g1 : s1.gpr T1 = _ := g1
  obtain ⟨r0, v0⟩ := hD _ hs.o (2 * j) (by omega)
  obtain ⟨r1, v1⟩ := hD _ hs.o (2 * j + 1) (by omega)
  have fr := hs.fr.trans f1
  obtain ⟨s2, x2, l2, f2⟩ := ldrb_ok (b := b) (s := s1) (t := B 0) (n := T1) (o := 0) (by decide) (BitVec.add_zero _) (by rw [g1, fr.rd, fr.wr]; exact r0)
  have hv : s1.mem (s1.gpr T1) = FastNaf.byte 9 k j := by
    rw [g1, ← wbyte_lo, ← v0]
    exact fr.mem _ fun w hw => List.mem_singleton.mp hw ▸ .inr (below2 (by decide) (by omega))
  refine WP.block_cons_iff.mpr ⟨s2, x2, ?_⟩
  rw [hv] at l2
  have e1 : s1.gpr T1 + BitVec.ofNat 64 1 = b - BitVec.ofNat 64 GD + BitVec.ofNat 64 (2 * j + 1 + 2) := by
    rw [g1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have g2 : s2.gpr T1 = s1.gpr T1 := by
    show (look b s2).g T1 = (look b s1).g T1
    rw [l2]; rfl
  have fr2 := fr.trans f2
  obtain ⟨s3, x3, l3, f3⟩ := ldrb_ok (b := b) (s := s2) (t := T0) (n := T1) (o := 1) (a := b - BitVec.ofNat 64 GD + BitVec.ofNat 64 (2 * j + 1 + 2)) (by decide) (by rw [g2]; exact e1) (by rw [fr2.rd, fr2.wr]; exact r1)
  have hv3 : s2.mem (b - BitVec.ofNat 64 GD + BitVec.ofNat 64 (2 * j + 1 + 2)) = FastNaf.wbyte k (2 * j + 1) := by
    rw [← v1]
    exact fr2.mem _ fun w hw => List.mem_singleton.mp hw ▸ .inr (below2 (by decide) (by omega))
  refine WP.block_cons_iff.mpr ⟨s3, x3, ?_⟩
  rw [hv3] at l3
  have g3 : (look b s3).g .x0 = b := by rw [l3, l2]; exact (k1.g _ (by decide)).trans x0
  have i3 := ix_at (u := 0) (g3.trans (show b = b + BitVec.ofNat 64 (8 * 0) by simp)) (o := FL) 135 rfl (by decide)
  have k3 : Kp [T1, B 0, T0] nW (look b s) (look b s3) := by
    rw [l3, l2]; exact ((k1.mono (by decide) fun _ h => h).trans (kp_set ..) (by decide) fun _ h => h).trans (kp_set ..) (by decide) fun _ h => h
  have k4 : Kp [T1, B 0, T0, B 1] nW (look b s) ((look b s3).set (B 1) ((look b s3).w 135)) := (k3.mono (by decide) fun _ h => h).trans (kp_set ..) (by decide) fun _ h => h
  have hl : T b (.block [.ldr .x (B 1) .x0 FL]) (look b s3) fun m' => LM b Q (j + 1) a (look b s₀) m' ∧ Xb9 (FastNaf.byte 9 k j).toNat (FastNaf.wbyte k (2 * j + 1)).toNat a m' := by
    refine T.cons (by simp only [VG.Proof.Fe58.AArch64.ex, i3]; rfl) (T.nil ⟨hs.l.kv ((k4.mono (by decide) (W' := dW) fun _ h => absurd h id).kv _), ?_, ?_, (k3.w _ id).trans hs.l.fl⟩)
    · show (look b s3).g (B 0) = _
      rw [l3, l2]; rfl
    · show (look b s3).g T0 = _
      rw [l3]; rfl
  exact WP.mono (hl s3 (((ha.of f1).of f2).of f3) rfl) fun t ⟨q, f4⟩ => ⟨q, ((f1.trans f2).trans f3).trans f4⟩

/-! ### Its entry -/

theorem mag_bv : ∀ y < 256, y % 2 = 1 →
    (BitVec.ofNat 64 y >>> 1 ^^^ (0#64 - BitVec.ofNat 64 y >>> 7)) &&& 63#64 = BitVec.ofNat 64 ((if y < 128 then y else 256 - y) / 2) ∧
      (1#64 - BitVec.ofNat 64 y >>> 7) <<< 3 = BitVec.ofNat 64 (if 128 ≤ y then 0 else 8) := by decide +kernel

theorem mag_ok {m : M} {y : Nat} (hy : y < 256 ∧ y % 2 = 1) (h : m.g (B 0) = BitVec.ofNat 64 y) :
    T b (.block mag) m fun m' => m'.g T1 = BitVec.ofNat 64 ((if y < 128 then y else 256 - y) / 2) ∧ m'.g (B 0) = BitVec.ofNat 64 (if 128 ≤ y then 0 else 8) ∧
      Kp [T0, T1, AL, B 0] nW m m' := by
  obtain ⟨e1, e2⟩ := mag_bv y hy.1 hy.2
  rw [← h] at e1 e2
  refine T.run rfl ⟨e1, e2, fun r hr => ?_, rfl, fun _ _ => rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [M.set, hr, ite_false]

theorem mag9_bv : ∀ y < 256, y % 2 = 1 → ∀ n : Bool,
    (BitVec.ofNat 64 y >>> 1 ^^^ (0#64 - if n then 1#64 else 0)) &&& 127#64 = BitVec.ofNat 64 ((if n then 256 - y else y) / 2) := by decide +kernel

theorem sgn7 : ∀ z < 256, BitVec.ofNat 64 z >>> 7 = if decide (128 ≤ z) then 1#64 else 0 := by decide +kernel

theorem mag9_ok {m : M} {y z : Nat} (hy : y < 256 ∧ y % 2 = 1) (hz : z < 256) {n : Bool} (hn : decide (128 ≤ z) = n) (h1 : m.g (B 0) = BitVec.ofNat 64 y)
    (h2 : m.g T0 = BitVec.ofNat 64 z) :
    T b (.block mag9) m fun m' => m'.g T1 = BitVec.ofNat 64 ((if n then 256 - y else y) / 2) ∧ m'.g (B 0) = BitVec.ofNat 64 (if n then 0 else 8) ∧
      Kp [T0, T1, AL, B 0] nW m m' := by
  have e2 := sgn7 z hz
  rw [← h2, hn] at e2
  have e3 : (1#64 - if n then 1#64 else 0) <<< 3 = BitVec.ofNat 64 (if n then 0 else 8) := by cases n <;> decide
  refine T.run rfl ⟨?_, ?_, fun r hr => ?_, rfl, fun _ _ => rfl⟩
  · rw [← mag9_bv y hy.1 hy.2 n, ← e2, ← h1]; rfl
  · rw [← e3, ← e2]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]

/-- What getting an entry changes. -/
abbrev eR : List Reg := T1 :: frmR A

/-- Entry `i` of `P`'s table in slots 13 and 14. -/
structure En (P : Point C) (i : Nat) (m m' : M) : Prop where
  x : ∀ i < 9, m'.sl 13 i < 2 ^ 59
  y : ∀ i < 9, m'.sl 14 i < 2 ^ 59
  e : InvJ C (ev C.p m' 13) (ev C.p m' 14) 1 (mul (2 * i + 1) P)
  k : Kp eR dW m m'

theorem entQ_ok {m : M} (h0 : m.g .x0 = b) {i : Nat} (hi : i < 8) (h : m.g T1 = BitVec.ofNat 64 i) :
    T b (.block entQ) m fun m' => Sm m' 13 m (26 + 3 * i) ∧ Sm m' 14 m (27 + 3 * i) ∧ Kp eR dW m m' := by
  unfold entQ
  rw [List.append_assoc]
  have hT : ∀ i < 8, ∀ b : BitVec 64, BitVec.ofNat 64 i * 216#64 + b + 1872#64 = b + BitVec.ofNat 64 (8 * (9 * (26 + 3 * i))) := by
    intro i hi b
    have : ∀ i < 8, BitVec.ofNat 64 (8 * (9 * (26 + 3 * i))) = BitVec.ofNat 64 i * 216#64 + 1872#64 := by decide
    rw [this i hi]; grind
  refine T.app (T.mono (T.run (Q := fun m1 => m1.g T1 = b + BitVec.ofNat 64 (8 * (9 * (26 + 3 * i))) ∧ Kp [T0, T1] nW m m1) rfl ⟨?_, fun r hr => ?_, rfl, fun _ _ => rfl⟩) fun m1 ⟨t1, k1⟩ => ?_)
  · rw [← hT i hi b, ← h, ← h0]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false]
  refine T.app (T.mono (ldT_ok (n := 13) (c := 0) ((k1.g _ (by decide)).trans h0) t1 (by decide) (by show _ ≤ 512 ∧ _; omega)) fun m2 ⟨s2, k2⟩ => ?_)
  have k12 : Kp eR dW m m2 := (k1.mono (by decide) fun _ h => absurd h id).trans k2 (by decide) fun i h => by simp only [slW] at h; simp only [dW]; omega
  refine T.mono (ldT_ok (n := 14) (c := 1) ((k12.g _ (by decide)).trans h0) ((k2.g _ (by decide)).trans t1) (by decide) (by show _ ≤ 512 ∧ _; omega)) fun m3 ⟨s3, k3⟩ => ?_
  refine ⟨(k3.sm fun i h => by simp only [slW]; omega).trans (s2.trans (k1.sm fun _ _ => id)), ?_, ?_⟩
  · have e : 26 + 3 * i + 1 = 27 + 3 * i := by omega
    rw [e] at s3
    exact s3.trans (k12.sm fun k h => by simp only [dW]; omega)
  exact k12.trans k3 (by decide) fun i h => by simp only [slW] at h; simp only [dW]; omega

/-- Nine words from outside the area. -/
theorem ldX_ok {s : State} {o : Nat} (ho : o = 0 ∨ o = 72) (hr : ∀ i < 9, InRegions (s.rd ++ s.wr) (s.gpr T1 + BitVec.ofNat 64 (o + 8 * i)) 8) :
    WP isa (.block (ld9 A T1 o)) s fun t => ((∀ i < 9, (look b t).g (A i) = s.mem.readW (s.gpr T1 + BitVec.ofNat 64 (o + 8 * i)) 64) ∧ Kp (XR A) nW (look b s) (look b t)) ∧ Fr b s t ∧ t.mem = s.mem := by
  have hT : T1 ∉ XR A := by decide
  have key : ∀ c ≤ 4, WP isa (.block ((List.range c).map (fun i => .ldp (A (2 * i)) (A (2 * i + 1)) T1 (o + 8 * (2 * i))))) s fun t =>
      ((∀ i < 2 * c, (look b t).g (A i) = s.mem.readW (s.gpr T1 + BitVec.ofNat 64 (o + 8 * i)) 64) ∧ Kp (XR A) nW (look b s) (look b t)) ∧ Fr b s t ∧ t.mem = s.mem := by
    intro c
    induction c with
    | zero => exact fun _ => WP.block_nil ⟨⟨fun i hi => absurd hi (Nat.not_lt_zero _), Kp.refl _ _ _⟩, Fr.refl _ _, rfl⟩
    | succ c ih =>
      intro hc
      rw [List.range_succ, List.map_append, WP.block_append_iff]
      refine WP.mono (ih (by omega)) fun t ⟨⟨r1, k1⟩, f1, m1⟩ => ?_
      have g1 : t.gpr T1 = s.gpr T1 := k1.g _ hT
      have e8 : s.gpr T1 + BitVec.ofNat 64 (o + 8 * (2 * c)) + 8 = s.gpr T1 + BitVec.ofNat 64 (o + 8 * (2 * c + 1)) := by
        rw [BitVec.add_assoc]; exact congrArg (s.gpr T1 + ·) (BitVec.ofNat_add_ofNat ..)
      have hx := exec_ldp (s := t) (t1 := A (2 * c)) (t2 := A (2 * c + 1)) (n := T1) (off := o + 8 * (2 * c)) (A_ne (by omega) (by omega) (by omega)) (by omega)
        (by rw [f1.rd, f1.wr, g1]; exact hr _ (by omega)) (by rw [f1.rd, f1.wr, g1, e8]; exact hr _ (by omega))
      rw [g1, m1, e8] at hx
      refine WP.block_cons_iff.mpr ⟨_, hx, WP.block_nil ⟨⟨fun i hi => ?_, ?_⟩, ⟨f1.rd, f1.wr, f1.sp, f1.mem⟩, m1⟩⟩
      · rw [look_set, look_set]
        by_cases h1 : i = 2 * c + 1
        · subst h1; exact ite_eq_left rfl
        · refine (ite_eq_right (A_ne (by omega) (by omega) h1)).trans ?_
          by_cases h2 : i = 2 * c
          · subst h2; exact ite_eq_left rfl
          · exact (ite_eq_right (A_ne (by omega) (by omega) h2)).trans (r1 i (by omega))
      · rw [look_set, look_set]
        exact (k1.trans (kp_set ..) (fun r h => List.mem_singleton.mp h ▸ mem_XR (by omega)) fun _ h => h).trans (kp_set ..) (fun r h => List.mem_singleton.mp h ▸ mem_XR (by omega)) fun _ h => h
  unfold ld9
  rw [WP.block_append_iff]
  refine WP.mono (key 4 (Nat.le_refl 4)) fun t ⟨⟨r1, k1⟩, f1, m1⟩ => ?_
  have g1 : t.gpr T1 = s.gpr T1 := k1.g _ hT
  have hx := exec_ldr_x (s := t) (t := A 8) (n := T1) (off := o + 8 * 8) (by omega) (by rw [f1.rd, f1.wr, g1]; exact hr _ (by omega))
  rw [g1, m1] at hx
  refine WP.block_cons_iff.mpr ⟨_, hx, WP.block_nil ⟨⟨fun i hi => ?_, ?_⟩, ⟨f1.rd, f1.wr, f1.sp, f1.mem⟩, m1⟩⟩
  · rw [look_set]
    by_cases h1 : i = 8
    · subst h1; simp only [M.set, ite_true]
    · exact (ite_eq_right (A_ne hi (by omega) h1)).trans (r1 i (by omega))
  · rw [look_set]
    exact k1.trans (kp_set ..) (fun r h => List.mem_singleton.mp h ▸ mem_XR (by omega)) fun _ h => h

/-- One of its numbers, as limbs. -/
theorem limX_ok (H : Crv C) {s : State} {o n : Nat} (c : Cx b (look b s)) (ha : Ar b s) (hn : n < 56) (ho : o = 0 ∨ o = 72)
    (hr : ∀ i < 9, InRegions (s.rd ++ s.wr) (s.gpr T1 + BitVec.ofNat 64 (o + 8 * i)) 8) {x : Fe C}
    (hx : Fin.ofNat C.p (wnum fun i => (s.mem.readW (s.gpr T1 + BitVec.ofNat 64 (o + 8 * i)) 64).toNat) = x * R55 C) :
    WP isa (.block (ld9 A T1 o ++ limbsA ++ sto n)) s fun t => ((∀ i < 9, (look b t).sl n i < 2 ^ 59) ∧ ev C.p (look b t) n = x ∧ Kp (frmR A) (slW n) (look b s) (look b t)) ∧ Fr b s t := by
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (ldX_ok (b := b) ho hr) fun s1 ⟨⟨r1, k1⟩, f1, _⟩ => ?_
  have c1 := c.kp k1 (by decide) (by decide)
  have hl : T b (.block (limbsA ++ sto n)) (look b s1) fun m' => (∀ i < 9, m'.sl n i = limW (fun i => (s.mem.readW (s.gpr T1 + BitVec.ofNat 64 (o + 8 * i)) 64).toNat) i) ∧ Kp (frmR A) (slW n) (look b s) m' :=
    T.app (T.mono (limbsA_ok (fun i hi => congrArg BitVec.toNat (r1 i hi)) c1.msk) fun m2 ⟨a2, k2⟩ =>
      T.mono (sto_ok ((k2.g _ (by decide)).trans c1.x0) hn) fun m3 ⟨a3, k3⟩ => ⟨fun i hi => (congrArg BitVec.toNat (a3 i hi)).trans (a2 i hi),
        (((k1.mono (by decide) fun _ h => h).trans k2 (fun _ h => h) fun _ h => h).tr k3 (by decide))⟩)
  refine WP.mono (hl s1 (ha.of f1) rfl) fun t ⟨⟨l, k⟩, f⟩ => ⟨?_, f1.trans f⟩
  -- The words as a slot of another area.
  let mw : M := { look b s with w := fun i => s.mem.readW (s.gpr T1 + BitVec.ofNat 64 (o + 8 * i)) 64 }
  have sw (i : Nat) : mw.sl 0 i = (s.mem.readW (s.gpr T1 + BitVec.ofNat 64 (o + 8 * i)) 64).toNat := by simp only [M.sl, M.l, mw, Nat.mul_zero, Nat.zero_add]
  have e := limbs_ev H (m := mw) (m' := look b t) (n := 0) (o := n) fun i hi => (l i hi).trans (congrFun (congrArg limW (funext sw)) i).symm
  refine ⟨e.2, r55 H (e.1.trans ?_), k⟩
  rw [← hx]
  exact congrArg (Fin.ofNat C.p) (wnum_congr fun i _ => sw i)

theorem entG_ok (H : Crv C) {s₀ s : State} (g : Gen b τ G s₀) (f : Fr b s₀ s) (e : s.syms = s₀.syms) (c : Cx b (look b s)) (ha : Ar b s) {i : Nat} (hi : i < 128)
    (h : (look b s).g T1 = BitVec.ofNat 64 i) : WP isa (.block entG) s fun t => En G i (look b s) (look b t) ∧ Fr b s t := by
  have h1 : T b (.block ([.movz .x T0 144 0, .mul .x T1 T1 T0] : List Instr)) (look b s) fun m' => m'.g T1 = BitVec.ofNat 64 i * 144#64 ∧ Kp [T0, T1] nW (look b s) m' :=
    T.run rfl ⟨by rw [← h]; rfl, fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [M.set, hr, ite_false], rfl, fun _ _ => rfl⟩
  have hp : WP isa (.block ([.movz .x T0 144 0, .mul .x T1 T1 T0, .adrSym T0 "VG_P521_GTAB", .add .x T1 T1 T0] : List Instr)) s fun t =>
      (t.gpr T1 = τ + BitVec.ofNat 64 (144 * i) ∧ Kp [T0, T1] nW (look b s) (look b t)) ∧ Fr b s t := by
    refine (WP.block_append_iff (l₁ := [_, _]) (l₂ := [_, _])).mpr (WP.mono_syms (h1 s ha rfl) fun s1 ⟨⟨g1, k1⟩, f1⟩ e1 => WP.block_cons_iff.mpr ⟨_, exec_adrSym, ?_⟩)
    have h2 : T b (.block [.add .x T1 T1 T0]) (look b (s1.write .x T0 (s1.syms "VG_P521_GTAB"))) fun m' => m'.g T1 = τ + BitVec.ofNat 64 (144 * i) ∧ Kp [T0, T1] nW (look b s) m' := by
      refine T.run rfl ⟨?_, ?_⟩
      · rw [look_set, e1, e, g.sym]
        show (look b s1).g T1 + τ = _
        rw [g1, BitVec.add_comm, Nat.mul_comm]
        exact congrArg (τ + ·) (BitVec.ofNat_mul ..).symm
      · rw [look_set]; exact (k1.trans (kp_set ..) (by decide) fun _ h => h).trans (kp_set ..) (by decide) fun _ h => h
    have f2 : Fr b s1 (s1.write .x T0 (s1.syms "VG_P521_GTAB")) := ⟨rfl, rfl, rfl, Weierstrass.Unch.refl _ _ _⟩
    exact WP.mono (h2 _ ((ha.of f1).of f2) rfl) fun t ⟨q, f3⟩ => ⟨q, (f1.trans f2).trans f3⟩
  unfold entG
  rw [show ∀ p a l o o' : List Instr, p ++ ld9 A T1 0 ++ l ++ o ++ a ++ l ++ o' = p ++ ((ld9 A T1 0 ++ l ++ o) ++ (a ++ l ++ o')) by intros; simp only [List.append_assoc], WP.block_append_iff]
  refine WP.mono hp fun s1 ⟨⟨t1, k1⟩, f1⟩ => ?_
  obtain ⟨x, y, hI, hx, hy⟩ := g.e i hi
  -- The table is as it was.
  have rd (u : State) (fu : Fr b s₀ u) (hu : u.gpr T1 = τ + BitVec.ofNat 64 (144 * i)) (o : Nat) (k : Nat) (hk : o + k < 18) :
      u.gpr T1 + BitVec.ofNat 64 (8 * o + 8 * k) = gA τ i (o + k) ∧ InRegions (u.rd ++ u.wr) (gA τ i (o + k)) 8 ∧ u.mem.readW (gA τ i (o + k)) 64 = s₀.mem.readW (gA τ i (o + k)) 64 :=
    ⟨by rw [hu, gA, Nat.mul_add], by rw [fu.rd, fu.wr]; exact g.rd i hi _ hk,
      Mem.readW_congr fun c hc => fu.mem _ fun w hw => List.mem_singleton.mp hw ▸ .inr (by have := g.out i hi _ hk c hc; show 0 + 4096 ≤ _; omega)⟩
  have ent (u : State) (fu : Fr b s₀ u) (hu : u.gpr T1 = τ + BitVec.ofNat 64 (144 * i)) (o : Nat) (ho : o + 8 < 18) {z : Fe C} (hz : Fin.ofNat C.p (wnum fun k => (s₀.mem.readW (gA τ i (o + k)) 64).toNat) = z * R55 C) :
      (∀ k < 9, InRegions (u.rd ++ u.wr) (u.gpr T1 + BitVec.ofNat 64 (8 * o + 8 * k)) 8) ∧ Fin.ofNat C.p (wnum fun k => (u.mem.readW (u.gpr T1 + BitVec.ofNat 64 (8 * o + 8 * k)) 64).toNat) = z * R55 C :=
    ⟨fun k hk => by rw [(rd u fu hu o k (by omega)).1]; exact (rd u fu hu o k (by omega)).2.1,
      (congrArg (Fin.ofNat C.p) (wnum_congr fun k hk => by rw [(rd u fu hu o k (by omega)).1, (rd u fu hu o k (by omega)).2.2])).trans hz⟩
  have c1 := c.kp k1 (by decide) (by decide)
  obtain ⟨r1, w1⟩ := ent s1 (f.trans f1) t1 0 (by decide) (z := x) (by simpa only [Nat.zero_add] using hx)
  rw [WP.block_append_iff]
  refine WP.mono (limX_ok H c1 (ha.of f1) (n := 13) (o := 0) (by decide) (.inl rfl) r1 w1) fun s2 ⟨⟨b2, e2, k2⟩, f2⟩ => ?_
  have c2 := c1.kp k2 (by decide) (by decide)
  obtain ⟨r2, w2⟩ := ent s2 ((f.trans f1).trans f2) ((k2.g _ (by decide)).trans t1) 9 (by decide) hy
  refine WP.mono (limX_ok H c2 ((ha.of f1).of f2) (n := 14) (o := 72) (by decide) (.inr rfl) r2 w2) fun s3 ⟨⟨b3, e3, k3⟩, f3⟩ => ⟨?_, (f1.trans f2).trans f3⟩
  have s13 : Sm (look b s3) 13 (look b s2) 13 := k3.sm fun i h => by simp only [slW]; omega
  refine ⟨s13.lt b2, b3, by rw [s13.ev, e2, e3]; exact hI, ?_⟩
  exact ((k1.mono (by decide) fun _ h => absurd h id).trans k2 (by decide) fun i h => by simp only [slW] at h; simp only [dW]; omega).trans k3 (by decide) fun i h => by simp only [slW] at h; simp only [dW]; omega

/-- A digit that isn't zero, from its byte. -/
theorem dig_y {w k j : Nat} (hw : FastNaf.Width w) (h : FastNaf.magnitude w k j ≠ 0) : ∃ y i, (FastNaf.byte w k j).toNat = y ∧ (y < 256 ∧ y % 2 = 1) ∧
    (if y < 128 then y else 256 - y) / 2 = i ∧ i < 2 ^ (w - 2) ∧ FastNaf.magnitude w k j = 2 * i + 1 ∧ FastNaf.negative w k j = decide (128 ≤ y) := by
  have h9 : w ≠ 9 := by rcases hw with rfl | rfl <;> decide
  have e1 := FastNaf.byte_magnitude w k j h9
  have e2 := FastNaf.byte_negative w k j h9
  have o := (FastNaf.magnitude_odd_or_zero w k j).resolve_left h
  have l := FastNaf.magnitude_le hw k j
  have hy := (FastNaf.byte w k j).isLt
  refine ⟨_, _, rfl, ⟨hy, ?_⟩, rfl, ?_, ?_, e2.symm⟩
  · split at e1 <;> omega
  · rw [e1]; rcases hw with rfl | rfl <;> omega
  · rw [e1]; omega

/-- A digit's entry, with its sign. -/
theorem pick_D (H : Crv C) {P : Point C} {w k : Nat} (hw : FastNaf.Width w) {ent : List Instr}
    (hE : ∀ s₀ s, LS b τ S G Q u v X0 (j + 1) a s₀ s → Ar b s → ∀ i < 2 ^ (w - 2), (look b s).g T1 = BitVec.ofNat 64 i → WP isa (.block ent) s fun t => En P i (look b s) (look b t) ∧ Fr b s t)
    (hm : FastNaf.magnitude w k j ≠ 0) (ht : CT [.x0, B 0] (.block (mag ++ ent ++ neg))) :
    D (.block (mag ++ ent ++ neg)) (LS b τ S G Q u v (Xb (FastNaf.byte w k j).toNat a) (j + 1) a) (LS b τ S G Q u v (Xe (aEnt P w k j) a) (j + 1) a) := by
  obtain ⟨y, i, hy, hy', hi, hi', em, en⟩ := dig_y hw hm
  rw [hy]
  refine D.st ht (fun r => if r = .x0 then b else BitVec.ofNat 64 y) (fun m h0 hc r hr => ?_) fun s₀ s hs ha => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h0
    · exact hc.1
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono_syms (mag_ok (b := b) hy' hs.x.1 s ha rfl) fun s1 ⟨⟨t1, b1, k1⟩, f1⟩ e1 => ?_
  rw [hi] at t1
  have l1 := hs.l.kv ((k1.mono (rs' := stepR) (W' := dW) (by decide) fun _ h => absurd h id).kv [.v31])
  rw [WP.block_append_iff]
  refine WP.mono (hE s₀ s1 ⟨hs.o, hs.fr.trans f1, e1.trans hs.sy, l1, trivial⟩ (ha.of f1) i hi' t1) fun s2 ⟨q, f2⟩ => ?_
  have l2 := l1.kv ((q.k.mono (rs' := stepR) (W' := dW) (by decide) fun _ h => h).kv [.v31])
  have g2 : (look b s2).g (B 0) = BitVec.ofNat 64 (if 128 ≤ y then 0 else 8) := (q.k.g _ (by decide)).trans b1
  refine WP.mono (neg_ok H l2.t.cx.x0 (by split <;> decide) g2 q.y s2 ((ha.of f1).of f2) rfl) fun t ⟨⟨b3, e3, k3⟩, f3⟩ => ⟨⟨?_, ?_, ?_, ?_⟩, (f1.trans f2).trans f3⟩
  · exact l2.kv ((k3.mono (rs' := stepR) (W' := dW) (by decide) fun i h => by simp only [slW] at h; simp only [dW]; omega).kv [.v31])
  · have s13 : Sm (look b t) 13 (look b s2) 13 := k3.sm fun i h => by simp only [slW]; omega
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact s13.lt q.x
    · exact b3
  · have s13 : Sm (look b t) 13 (look b s2) 13 := k3.sm fun i h => by simp only [slW]; omega
    obtain ⟨ex, ey⟩ := xy_of H q.e
    rw [s13.ev, e3, aEnt, em, en, ex, ey]
    refine Prod.ext rfl ?_
    by_cases h : 128 ≤ y
    · simp only [h, ite_true, decide_true, show ¬ 8 ≤ 0 by decide, ite_false]
    · simp only [h, ite_false, decide_false, Nat.le_refl, ite_true, Bool.false_eq_true]
  · exact (k3.g _ (by decide)).trans ((q.k.g _ (by decide)).trans ((k1.g _ (by decide)).trans hs.x.2))

/-- A digit of width nine that isn't zero, from its low byte. -/
theorem dig_y9 {k j : Nat} (h : FastNaf.magnitude 9 k j ≠ 0) : ∃ i, ((FastNaf.byte 9 k j).toNat < 256 ∧ (FastNaf.byte 9 k j).toNat % 2 = 1) ∧
    (if FastNaf.negative 9 k j then 256 - (FastNaf.byte 9 k j).toNat else (FastNaf.byte 9 k j).toNat) / 2 = i ∧ i < 128 ∧ FastNaf.magnitude 9 k j = 2 * i + 1 := by
  have e1 := FastNaf.byte_toNat 9 k j
  have o := (FastNaf.magnitude_odd_or_zero 9 k j).resolve_left h
  have l : FastNaf.magnitude 9 k j ≤ 255 := FastNaf9.magnitude_le k j
  refine ⟨_, ⟨(FastNaf.byte 9 k j).isLt, ?_⟩, rfl, ?_, ?_⟩ <;> rw [e1] <;> split <;> omega

/-- A digit's entry, with its sign, for a digit of width nine. -/
theorem pick9_D (H : Crv C) {P : Point C} {k : Nat} {z : BitVec 8} {ent : List Instr}
    (hE : ∀ s₀ s, LS b τ S G Q u v X0 (j + 1) a s₀ s → Ar b s → ∀ i < 128, (look b s).g T1 = BitVec.ofNat 64 i → WP isa (.block ent) s fun t => En P i (look b s) (look b t) ∧ Fr b s t)
    (hm : FastNaf.magnitude 9 k j ≠ 0) (hz : decide (128 ≤ z.toNat) = FastNaf.negative 9 k j) (ht : CT [.x0, B 0, T0] (.block (mag9 ++ ent ++ neg))) :
    D (.block (mag9 ++ ent ++ neg)) (LS b τ S G Q u v (Xb9 (FastNaf.byte 9 k j).toNat z.toNat a) (j + 1) a) (LS b τ S G Q u v (Xe (aEnt P 9 k j) a) (j + 1) a) := by
  obtain ⟨i, hy', hi, hi', em⟩ := dig_y9 hm
  refine D.st ht (fun r => if r = .x0 then b else if r = B 0 then BitVec.ofNat 64 (FastNaf.byte 9 k j).toNat else BitVec.ofNat 64 z.toNat) (fun m h0 hc r hr => ?_) fun s₀ s hs ha => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h0
    · exact hc.1
    · exact hc.2.1
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono_syms (mag9_ok (b := b) hy' z.isLt hz hs.x.1 hs.x.2.1 s ha rfl) fun s1 ⟨⟨t1, b1, k1⟩, f1⟩ e1 => ?_
  rw [hi] at t1
  have l1 := hs.l.kv ((k1.mono (rs' := stepR) (W' := dW) (by decide) fun _ h => absurd h id).kv [.v31])
  rw [WP.block_append_iff]
  refine WP.mono (hE s₀ s1 ⟨hs.o, hs.fr.trans f1, e1.trans hs.sy, l1, trivial⟩ (ha.of f1) i hi' t1) fun s2 ⟨q, f2⟩ => ?_
  have l2 := l1.kv ((q.k.mono (rs' := stepR) (W' := dW) (by decide) fun _ h => h).kv [.v31])
  have g2 : (look b s2).g (B 0) = BitVec.ofNat 64 (if FastNaf.negative 9 k j then 0 else 8) := (q.k.g _ (by decide)).trans b1
  refine WP.mono (neg_ok H l2.t.cx.x0 (by split <;> decide) g2 q.y s2 ((ha.of f1).of f2) rfl) fun t ⟨⟨b3, e3, k3⟩, f3⟩ => ⟨⟨?_, ?_, ?_, ?_⟩, (f1.trans f2).trans f3⟩
  · exact l2.kv ((k3.mono (rs' := stepR) (W' := dW) (by decide) fun i h => by simp only [slW] at h; simp only [dW]; omega).kv [.v31])
  · have s13 : Sm (look b t) 13 (look b s2) 13 := k3.sm fun i h => by simp only [slW]; omega
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact s13.lt q.x
    · exact b3
  · have s13 : Sm (look b t) 13 (look b s2) 13 := k3.sm fun i h => by simp only [slW]; omega
    obtain ⟨ex, ey⟩ := xy_of H q.e
    rw [s13.ev, e3, aEnt, em, ex, ey]
    refine Prod.ext rfl ?_
    cases FastNaf.negative 9 k j
    · simp only [Bool.false_eq_true, ite_false, Nat.le_refl, ite_true]
    · simp only [ite_true, show ¬ 8 ≤ 0 by decide, ite_false]
  · exact (k3.g _ (by decide)).trans ((q.k.g _ (by decide)).trans ((k1.g _ (by decide)).trans hs.x.2.2))

/-! ### The addition -/

theorem madd_D {A : Prog isa} (hA : MaddOk C b A) (hac : CT [.x0] A) {e : Fe C × Fe C × Fe C} {E : Fe C × Fe C} :
    D A (LS b τ S G Q u v (Xe E (some e)) (j + 1) (some e)) (LS b τ S G Q u v X0 (j + 1) (aAdd E (some e))) := by
  refine D.t (rs := [.x0]) hac (fun _ => b) (fun m h0 _ r hr => ?_) fun m₀ m l ⟨be, ee, ef⟩ => ?_
  · exact List.mem_singleton.mp hr ▸ h0
  refine T.mono (hA m l.t.cx ?_) fun m' ⟨_, b', e', k⟩ =>
    ⟨l.upW (a' := aAdd E (some e)) k (by decide) (by decide) (fun i h => by simp only [mdW] at h; omega) b' ?_ ?_, trivial⟩
  · intro n hn
    rcases List.mem_append.mp (show n ∈ accV ++ [13, 14] from hn) with h | h
    · exact l.bd n h
    · exact be n h
  · exact (k.w 135 (by decide)).trans l.fl
  · rw [e']
    have h := l.ac
    simp only [xyz, aAdd] at h ⊢
    rw [← h, ← ee]

/-- The scalar mixed addition's constant time. -/
theorem maddF_ct : CT [.x0] maddF :=
  VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem maddF_mok (H : Crv C) {b : Area} : MaddOk C b maddF := fun m c hB =>
  T.mono (stepsFn_ok H (maddS 13 14) c hB (by decide)) fun m' ⟨b', e', k⟩ =>
    ⟨c.kv k (by decide) (by decide), fun n hn => b' n ((by decide : ∀ n ∈ accV, n ∈ outV [4, 5, 6, 13, 14] (maddS 13 14)) n hn),
      by rw [e' 4 (by decide), e' 5 (by decide), e' 6 (by decide)]; exact maddS_ev _,
      (Kv.refl stepR dblV mdW m).trans k (fun _ h => h) (by decide) fun j hj => .inl (by simp only [stW] at hj; omega)⟩

theorem first_D (H : Crv C) {E : Fe C × Fe C} :
    D (.seq (.block (cp 13 4 ++ one 6 ++ ([.movz .x T0 1 0, .str .x T0 .x0 FL] : List Instr))) (steps [⟨5, .sc 1 14, some (.sc 1 6), .no⟩]))
      (LS b τ S G Q u v (Xe E none) (j + 1) none) (LS b τ S G Q u v X0 (j + 1) (aAdd E none)) := by
  refine D.t (rs := [.x0]) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)) (fun _ => b) (fun m h0 _ r hr => ?_) fun m₀ m l ⟨be, ee, ef⟩ => ?_
  · exact List.mem_singleton.mp hr ▸ h0
  refine T.seq ?_
  rw [List.append_assoc]
  refine T.app (T.mono (cp_ok l.t.cx.x0 (n := 13) (o := 4) (by decide) (by decide)) fun m1 ⟨s1, k1⟩ => ?_)
  have c1 := l.t.cx.kp k1 (by decide) (by decide)
  refine T.app (T.mono (one_ok c1.x0 (n := 6) (by decide)) fun m2 ⟨s2, k2⟩ => ?_)
  have c2 := c1.kp k2 (by decide) (by decide)
  obtain ⟨m3, hm⟩ : ∃ m3, (m2.set T0 1#64).put 135 1#64 = m3 := ⟨_, rfl⟩
  refine T.cons rfl (T.cons (m' := m3) ((x0s_ok (n := 15) (i := 0) (by exact c2.x0) (by decide) (by decide)).trans (congrArg some hm)) (T.nil ?_))
  have k3 : Kp [T0] (· = 135) m2 m3 := by
    rw [← hm]
    exact ⟨fun r hr => ite_eq_right fun h => hr (List.mem_singleton.mpr h), rfl, fun i hi => ite_eq_right hi⟩
  have w3 : m3.w 135 = 1#64 := by rw [← hm]; simp only [M.put, ite_true]
  clear hm
  have c3 := c2.kp k3 (by decide) (by decide)
  have a4 : Sm m3 4 m 13 := (k3.sm (by omega)).trans ((k2.sm fun i h => by simp only [slW]; omega).trans s1)
  have a6 : Sm m3 6 m2 6 := k3.sm (by omega)
  have a14 : Sm m3 14 m 14 := (k3.sm (by omega)).trans ((k2.sm fun i h => by simp only [slW]; omega).trans (k1.sm fun i h => by simp only [slW]; omega))
  have e6 : ev C.p m3 6 = 1 := a6.ev.trans ((congrArg (Fin.ofNat C.p) (num_congr s2)).trans (by rw [show num (fun i => if i = 0 then 1 else 0) = 1 by decide]; rfl))
  refine T.mono (steps_ev H.z rfl [⟨5, .sc 1 14, some (.sc 1 6), .no⟩] (V := [4, 6, 14]) c3.x0 c3.msk ?_ (by decide)) fun m' ⟨b', e', k⟩ => ⟨l.up (a' := aAdd E none) ?_ ?_ ?_ ?_, trivial⟩
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact a4.lt (be 13 (by decide))
    · exact a6.lt fun i hi => by rw [s2 i hi]; split <;> decide
    · exact a14.lt (be 14 (by decide))
  · have f := (((Kv.refl stepR [.v31] (fun i => i < 136) m).trans (k1.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega).trans (k2.kv []) (by decide) (by simp) fun j hj => by simp only [slW] at hj; omega)
    exact (f.trans (k3.kv []) (by decide) (by simp) fun j hj => by omega).trans (k.kv []) (by decide) (by simp) fun j hj => by simp only [stW] at hj; omega
  · exact fun n hn => b' n ((by decide : ∀ n ∈ accV, n ∈ outV [4, 6, 14] [⟨5, .sc 1 14, some (.sc 1 6), .no⟩]) n hn)
  · exact (k.w 135 (by decide)).trans w3
  · rw [e' 4 (by decide), e' 5 (by decide), e' 6 (by decide)]
    have o1 : Fin.ofNat C.p 1 = 1 := rfl
    simp only [evs, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1, xyz, aAdd, ← ee, a4.ev, a14.ev, e6, Prod.mk.injEq, true_and, and_true]
    grind

theorem add_D (H : Crv C) {A : Prog isa} (hA : MaddOk C b A) (hac : CT [.x0] A) {E : Fe C × Fe C} : D (addE A) (LS b τ S G Q u v (Xe E a) (j + 1) a) (LS b τ S G Q u v X0 (j + 1) (aAdd E a)) := by
  unfold addE
  refine D.ite (b := a.isSome) (fun s₀ s hs => (eval_nz _ _).trans (congrArg some ?_)) ?_
  · have : s.gpr (B 1) = flag a := hs.x.2.2
    rw [this]
    cases a <;> rfl
  · cases a with
    | none => exact first_D H
    | some e => exact madd_D hA hac

/-! ## A digit of each scalar -/

theorem digit_D (H : Crv C) {A : Prog isa} (hA : MaddOk C b A) (hac : CT [.x0] A) {P : Point C} {w k : Nat} {byt mg ent : List Instr} {Xb' : M → Prop}
    (hb : D (.block byt) (LS b τ S G Q u v (Xc (j + 1)) (j + 1) a) (LS b τ S G Q u v Xb' (j + 1) a))
    (hx : ∀ m, Xb' m → m.g (B 0) = BitVec.ofNat 64 (FastNaf.byte w k j).toNat)
    (he : FastNaf.magnitude w k j ≠ 0 → D (.block (mg ++ ent ++ neg)) (LS b τ S G Q u v Xb' (j + 1) a) (LS b τ S G Q u v (Xe (aEnt P w k j) a) (j + 1) a)) :
    D (digitE byt mg ent A) (LS b τ S G Q u v X0 (j + 1) a) (LS b τ S G Q u v X0 (j + 1) (aDig P w k j a)) := by
  refine count_D.seq (hb.seq (D.ite (b := decide (FastNaf.magnitude w k j ≠ 0)) (fun s₀ s hs => (eval_nz _ _).trans (congrArg some ?_)) ?_))
  · have e : s.gpr (B 0) = BitVec.ofNat 64 (FastNaf.byte w k j).toNat := hx _ hs.x
    have hy := (FastNaf.byte w k j).isLt
    have z := FastNaf.byte_zero_iff w k j
    rw [← BitVec.toNat_inj] at z
    rw [e, Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hy (by decide))]
    exact not_congr z
  by_cases hm : FastNaf.magnitude w k j = 0
  · simp only [hm, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, aDig, ite_true]
    exact D.nil fun _ _ h => ⟨h.o, h.fr, h.sy, h.l, trivial⟩
  · simp only [hm, ne_eq, not_false_eq_true, decide_true, ite_true, aDig, ite_false]
    exact (he hm).seq (add_D H hA hac)

/-- A doubling (`DblOk`), in constant time where `x0` is public. -/
theorem dbl_D {Dl : Prog isa} (hD : DblOk C b Dl) (hc : CT [.x0] Dl) :
    D Dl (LS b τ S G Q u v X0 (j + 1) a) (LS b τ S G Q u v X0 (j + 1) (aDbl a)) := by
  refine D.t (rs := [.x0]) hc (fun _ => b) (fun m h0 _ r hr => ?_) fun m₀ m l _ => ?_
  · exact List.mem_singleton.mp hr ▸ h0
  refine T.mono (hD m l.t.cx l.bd) fun m' ⟨_, b', e', k⟩ =>
    ⟨l.upW (a' := aDbl a) k (by decide) (by decide) (fun i h => by simp only [dblW] at h; omega) b' ?_ ?_, trivial⟩
  · exact (k.w 135 (by decide)).trans (l.fl.trans (by cases a <;> rfl))
  · have h := l.ac
    rw [Prod.mk.injEq, Prod.mk.injEq] at h
    rw [e', h.1, h.2.1, h.2.2]
    cases a with
    | none => simp only [xyz, aDbl, dblJF, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
    | some e => rfl

/-- The scalar doubling's constant time. -/
theorem dbl1_ct : CT [.x0] dbl1 :=
  VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)

theorem next_D (hj : j < 522) : D (.block next) (LS b τ S G Q u v X0 (j + 1) a) fun s₀ t => LS b τ S G Q u v X0 j a s₀ t ∧ (t.gpr T0 = 0 ↔ j = 0) := by
  refine D.of (rs := []) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs []) (fun _ _ _ _ h => h) (by taint_decide)) (fun _ => 0)
    (fun _ _ hs => ⟨hs.pub.1, hs.pub.2, fun _ h => absurd h (by simp)⟩) fun s₀ s hs => ?_
  refine WP.mono_syms (next_ok (b := b) _ hs.l.l0 (by omega) s (hs.o.ar.of hs.fr) rfl) fun t ⟨⟨n0, n1, z, k⟩, f⟩ e => ⟨⟨hs.o, hs.fr.trans f, e.trans hs.sy, ?_, trivial⟩, z⟩
  have sm (n : Nat) : Sm (look b t) n (look b s) n := k.sm fun _ _ => id
  have k' : Kv stepR [.v30] nW (look b s) (look b t) := (Kv.refl ..).trans k (by decide) (fun _ h => h) fun _ h => h
  refine ⟨Tbl.kv hs.l.t k' fun _ _ => id, n0, n1.trans hs.l.l1, fun n hn => (sm n).lt (hs.l.bd n hn), (k.w _ id).trans hs.l.fl, ?_, hs.l.fr.trans k (by decide) (by decide) fun _ h => absurd h id⟩
  rw [(sm 4).ev, (sm 5).ev, (sm 6).ev]
  exact hs.l.ac

theorem body_D (H : Crv C) {Dl : Prog isa} (hD : DblOk C b Dl) (hc : CT [.x0] Dl) {A : Prog isa} (hA : MaddOk C b A) (hac : CT [.x0] A)
    (hj : j < 522) : D (jbody Dl A) (LS b τ S G Q u v X0 (j + 1) a) fun s₀ t => LS b τ S G Q u v X0 j (aStep G Q u v j a) s₀ t ∧ (t.gpr T0 = 0 ↔ j = 0) := by
  refine (dbl_D hD hc).seq ((digit_D H hA hac (byte_D (by decide) hj (fun _ h => h.q) ?_) (fun _ h => h.1) fun hm => pick_D H (.inl rfl) (fun _ s hs ha i hi h => ?_) hm ?_).seq
    ((digit_D H hA hac (byteG_D hj (fun _ h => h.g) ?_) (fun _ h => h.1) fun hm => pick9_D H (fun _ s hs ha i hi h => ?_) hm (wbyte_hi u j) ?_).seq (next_D hj)))
  · exact VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, T0]) (fun _ _ _ _ h => h) (by taint_decide)
  · refine WP.mono (entQ_ok hs.l.t.cx.x0 hi h s ha rfl) fun t ⟨⟨s1, s2, k⟩, f⟩ => ⟨⟨s1.lt (hs.l.t.tb _ ?_ ?_ ?_), s2.lt (hs.l.t.tb _ ?_ ?_ ?_), ?_, k⟩, f⟩
    iterate 6 omega
    rw [s1.ev, s2.ev]
    exact hs.l.t.e i hi
  · exact VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, B 0]) (fun _ _ _ _ h => h) (by taint_decide)
  · exact VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, T0]) (fun _ _ _ _ h => h) (by taint_decide)
  · exact entG_ok H hs.o.t hs.fr hs.sy hs.l.t.cx ha hi h
  · exact VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0, B 0, T0]) (fun _ _ _ _ h => h) (by taint_decide)

/-! ## The whole -/

/-- The states while the loop runs. -/
def LI (b τ S : Addr) (G Q : Point C) (u v j : Nat) (s₀ s : State) : Prop := j ≤ 522 ∧ LS b τ S G Q u v X0 j (aK G Q u v j) s₀ s

theorem loop_D (H : Crv C) {Dl : Prog isa} (hD : DblOk C b Dl) (hc : CT [.x0] Dl) {A : Prog isa} (hA : MaddOk C b A) (hac : CT [.x0] A) :
    D (.loop (jbody Dl A) (.nonzero .x T0)) (LI b τ S G Q u v 522) (LI b τ S G Q u v 0) := by
  refine D.loop (I := LI b τ S G Q u v) (fun j => ?_) 521
  by_cases hj : j < 522
  · refine (body_D H hD hc hA hac hj).mono (fun _ _ h => h.2) fun s₀ t h => ⟨⟨Nat.le_of_lt hj, ?_⟩, h.2⟩
    rw [aK, ite_eq_left hj]
    exact h.1
  · exact ⟨fun _ _ h => absurd h.1 (by omega), RelCT.of_false fun _ _ ⟨⟨_, h⟩, _⟩ => absurd h.1 (by omega)⟩

/-- What the loop starts from. -/
structure J0 (b τ S : Addr) (G Q : Point C) (u v : Nat) (s₀ s : State) : Prop where
  e : s = s₀
  o : Jo b τ S G u v s₀
  t : Tbl b 8 Q (look b s₀)

theorem str_ok {m : M} (h0 : m.g .x0 = b) {i o : Nat} {t : Reg} (ho : o = 8 * i) (hi : i < 512) : ex b (.str .x t .x0 o) m = some (m.put i (m.g t)) := by
  have h1 : m.g .x0 = b + BitVec.ofNat 64 (8 * 0) := by rw [h0]; exact (BitVec.add_zero b).symm
  simp only [ex, ix_at h1 i ho (by omega), Option.map_some, Nat.zero_add]

theorem jinit_ok {m : M} (t : Tbl b 8 Q m) : T b (.block jinit) m fun m' => LM b Q 522 (none : Ac C) m m' := by
  unfold jinit
  rw [List.map_eq_flatMap, List.append_assoc]
  refine T.app (T.cons rfl (T.cons (str_ok (i := 135) (by exact t.cx.x0) (by decide) (by decide)) (T.nil ?_)))
  refine T.app (T.mono (T.each (fun i m' => (∀ k < i, m'.w (36 + k) = 0) ∧ m'.g T0 = 0 ∧ m'.w 135 = 0 ∧ Kp [T0] (fun i => i < 136) m m') (fun i hi m1 ⟨w1, t1, f1, k1⟩ =>
      T.cons (str_ok (i := 36 + i) ((k1.g _ (by decide)).trans t.cx.x0) (by omega) (by omega)) (T.nil ⟨fun k hk => ?_, t1, ?_, ?_⟩)) ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl, ?_, ?_⟩)
    fun m1 ⟨w1, _, f1, k1⟩ => T.mono (cnt_ok m1 (n := 522) (by decide)) fun m2 ⟨n0, n1, k2⟩ => ?_)
  · simp only [M.put]
    split
    · exact t1
    · exact w1 k (by omega)
  · simp only [M.put, show ¬ 135 = 36 + i by omega, ite_false, f1]
  · exact k1.trans (rs' := []) (W' := fun j => j = 36 + i) ⟨fun _ _ => rfl, rfl, fun j hj => ite_eq_right hj⟩ (by simp) fun j hj => by omega
  · simp only [M.put, ite_true]; rfl
  · exact ((kp_set m T0 _).mono (fun _ h => h) fun _ h => absurd h id).trans (rs' := []) (W' := fun j => j = 135) ⟨fun _ _ => rfl, rfl, fun j hj => ite_eq_right hj⟩ (by simp) fun j hj => by omega
  · have k : Kv stepR [.v30] (fun i => i < 136) m m2 := ((Kv.refl ..).trans (k1.kv []) (by decide) (by simp) fun _ h => h).trans k2 (by decide) (fun _ h => h) fun _ h => absurd h id
    have z (n : Nat) (h : 4 ≤ n ∧ n < 7) : ∀ i < 9, m2.sl n i = 0 := fun i hi => by
      have := w1 (9 * n + i - 36) (by omega)
      rw [show 36 + (9 * n + i - 36) = 9 * n + i by omega] at this
      show (m2.w (9 * n + i)).toNat = 0
      rw [k2.w _ id, this]; rfl
    have e (n : Nat) (h : 4 ≤ n ∧ n < 7) : ev C.p m2 n = 0 := (congrArg (Fin.ofNat C.p) (num_congr (z n h))).trans (by rw [show num (fun _ => 0) = 0 by decide]; rfl)
    refine ⟨Tbl.kv t k fun i h => by omega, n0, n1.trans (congrArg (BitVec.extractLsb' (64 * 1) 64) (congrFun k1.v _)), fun n hn i hi => ?_, (k2.w _ id).trans f1, ?_,
      (Kv.refl tR jV (fun j => j < 450) m).trans k (by decide) (by decide) fun i h => Nat.lt_trans h (by decide)⟩
    · have : 4 ≤ n ∧ n < 7 := (by decide : ∀ n ∈ accV, 4 ≤ n ∧ n < 7) n hn
      rw [z n this i hi, lm]; split <;> decide
    · rw [e 4 (by decide), e 5 (by decide), e 6 (by decide)]; rfl

/-- What the code leaves: the point's projective coordinates, each the sum of two numbers. -/
structure JR (b : Addr) (a : Ac C) (m m' : M) : Prop where
  l1 : m'.ln 1 = m.ln 1
  x : Two C m' 16 ((xyz a).1 * (xyz a).2.2)
  y : Two C m' 18 (xyz a).2.1
  z : Two C m' 20 ((xyz a).2.2 * (xyz a).2.2 * (xyz a).2.2)
  fr : Kv tR jV (fun j => j < 450) m m'

theorem out_ok (H : Crv C) {m₀ m : M} (l : LM b Q 0 a m₀ m) : T b (.seq (steps proj) (.block (words 4 16 ++ words 5 18 ++ words 6 20))) m (JR b a m₀) := by
  refine T.seq (T.mono (steps_ev H.z rfl proj (V := accV) l.t.cx.x0 l.t.cx.msk l.bd (by decide)) fun m1 ⟨b1, e1, k1⟩ => ?_)
  have c1 := l.t.cx.kp k1 (by decide) (by decide)
  rw [List.append_assoc]
  refine T.app (T.mono (words_ok c1.x0 (n := 4) (o := 16) (by decide) (by decide)) fun m2 ⟨s2, k2⟩ => ?_)
  have c2 := c1.kp k2 (by decide) (by decide)
  refine T.app (T.mono (words_ok c2.x0 (n := 5) (o := 18) (by decide) (by decide)) fun m3 ⟨s3, k3⟩ => ?_)
  have c3 := c2.kp k3 (by decide) (by decide)
  refine T.mono (words_ok c3.x0 (n := 6) (o := 20) (by decide) (by decide)) fun m4 ⟨s4, k4⟩ => ?_
  have x2 := words_ev H (b1 4 (by decide)) s2
  have t2 : Sm m2 5 m1 5 := k2.sm fun i hi => by omega
  have x3 := words_ev H (t2.lt (b1 5 (by decide))) s3
  have t3 : Sm m3 6 m1 6 := (k3.sm fun i hi => by omega).trans (k2.sm fun i hi => by omega)
  have x4 := words_ev H (t3.lt (b1 6 (by decide))) s4
  have o1 : Fin.ofNat C.p 1 = 1 := rfl
  have h := l.ac
  have hz : evs (ev C.p m) proj 4 = (xyz a).1 * (xyz a).2.2 ∧ evs (ev C.p m) proj 5 = (xyz a).2.1 ∧ evs (ev C.p m) proj 6 = (xyz a).2.2 * (xyz a).2.2 * (xyz a).2.2 := by
    rw [← h]
    simp only [evs, proj, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1]
    refine ⟨?_, trivial, ?_⟩ <;> grind
  rw [e1 4 (by decide), hz.1] at x2
  rw [t2.ev, e1 5 (by decide), hz.2.1] at x3
  rw [t3.ev, e1 6 (by decide), hz.2.2] at x4
  refine ⟨?_, ?_, ?_, x4, ?_⟩
  · exact (congrArg (BitVec.extractLsb' (64 * 1) 64) ((congrFun k4.v _).trans ((congrFun k3.v _).trans ((congrFun k2.v _).trans (congrFun k1.v _))))).trans l.l1
  · exact (x2.sm (k3.sm fun i hi => by omega) (k3.sm fun i hi => by omega)).sm (k4.sm fun i hi => by omega) (k4.sm fun i hi => by omega)
  · exact x3.sm (k4.sm fun i hi => by omega) (k4.sm fun i hi => by omega)
  · have f := (l.fr.trans (k1.kv []) (by decide) (by simp) fun j hj => by simp only [stW] at hj; omega).trans (k2.kv []) (by decide) (by simp) fun j hj => by omega
    exact (f.trans (k3.kv []) (by decide) (by simp) fun j hj => by omega).trans (k4.kv []) (by decide) (by simp) fun j hj => by omega

theorem jmult_D (H : Crv C) {Dl : Prog isa} (hD : DblOk C b Dl) (hc : CT [.x0] Dl) {A : Prog isa} (hA : MaddOk C b A) (hac : CT [.x0] A) :
    D (jmult Dl A) (J0 b τ S G Q u v) fun s₀ t => JR b (aK G Q u v 0) (look b s₀) (look b t) ∧ Fr b s₀ t := by
  have i : D (.block jinit) (J0 b τ S G Q u v) (LI b τ S G Q u v 522) := by
    refine D.of (rs := [.x0]) (S := S) (τ := τ) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)) (fun _ => b) (fun s₀ s h => ?_) fun s₀ s h => ?_
    · rw [h.e]
      exact ⟨h.o.sp, h.o.t.sym, fun r hr => List.mem_singleton.mp hr ▸ h.t.cx.x0⟩
    · rw [h.e]
      refine WP.mono_syms (jinit_ok h.t s₀ h.o.ar rfl) fun t ⟨l, f⟩ e => ⟨Nat.le_refl _, h.o, f, e, ?_, trivial⟩
      rw [aK, ite_eq_right (by decide)]
      exact l
  refine i.seq ((loop_D H hD hc hA hac).seq (D.of (rs := [.x0]) (S := S) (τ := τ) (VG.Taint.constantTime (A := taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0]) (fun _ _ _ _ h => h) (by taint_decide)) (fun _ => b) (fun s₀ s h => ?_) fun s₀ s h => ?_))
  · exact ⟨h.2.pub.1, h.2.pub.2, fun r hr => List.mem_singleton.mp hr ▸ h.2.l.t.cx.x0⟩
  · exact WP.mono (out_ok H h.2.l s (h.2.o.ar.of h.2.fr) rfl) fun t ⟨q, f⟩ => ⟨q, h.2.fr.trans f⟩

end

end VG.Proof.Fe58.AArch64.Joint
