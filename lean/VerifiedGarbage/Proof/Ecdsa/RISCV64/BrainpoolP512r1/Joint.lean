module

-- separate module: its proofs (about 7 s) cost more than its imports, and its importer's
-- changes need not re-check them

public import VerifiedGarbage.Impl.Ecdsa.RISCV64.Verify
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.Joint.Table
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.BrainpoolP512r1.MulFn
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.RISCV64.Ecdsa
public import VerifiedGarbage.Proof.Weierstrass.Joint
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.BrainpoolP512r1.Point
import VerifiedGarbage.Proof.Weierstrass.RISCV64.Ladder
public import VerifiedGarbage.Proof.Weierstrass.Law3
import VerifiedGarbage.Proof.Framework.Apart

/-!
# ECDSA verification over brainpoolP512r1 on RISC-V: the joint ladder

The pieces of the joint ladder of `Impl/Ecdsa/RISCV64/Verify.lean`, which
`JointJ.lean` puts together (`jointJ_ok`), with each step's `4 R` by Jacobian
doublings:

* `copyTo_ok`, `storePt_ok`: a point's slots to an entry of the table, through
  `a6 = s0 + JT`;
* `build_ok`: the table (`JTab`: entry `4 a + b` represents `[a]G + [b]Q`);
* `window_ok`, `select_ok`: the window's entry number `4 u_j + v_j`, its
  masks, and the entry to `E`, by the comb's tree (`tree_ok`);
-/

@[expose] public section

-- `p`, below `2^512`, is evaluated.
set_option exponentiation.threshold 1024

namespace VG.Proof.Ecdsa.RISCV64.BrainpoolP512r1.Joint

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.Mont VG.Impl.Ecdsa.RISCV64 VG.Impl.Ecdsa.RISCV64.Verify
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64 VG.Impl.Ecdh.RISCV64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Proof.Ecdsa.RISCV64.BrainpoolP512r1 (W field_ok unit)
open VG.Proof.Ecdsa.RISCV64.Joint
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Spec.Weierstrass (Point mul onCurve)
open VG.Impl.Ecdsa.RISCV64.Comb (maskReg treeRegs)

/-! ## The complete additions -/

/-- A point in the slots `p`: its coordinates below `p`, representing `P`. -/
structure PtOk (base : Addr) (s : State) (p : Pt) (P : Point W) : Prop where
  rep : Rep W (tmv W 8 base s p.x) (tmv W 8 base s p.y) (tmv W 8 base s p.z) P
  x : wordsVal s.mem base p.x 8 < W.p
  y : wordsVal s.mem base p.y 8 < W.p
  z : wordsVal s.mem base p.z 8 < W.p

/-- The slots of the joint ladder's additions. -/
abbrev jSl : List Nat :=
  [brainpoolp512r1.sl AP, brainpoolp512r1.sl B3P, brainpoolp512r1.sl T0, brainpoolp512r1.sl T1, brainpoolp512r1.sl T2, brainpoolp512r1.sl T3, brainpoolp512r1.sl T4, brainpoolp512r1.sl T5,
    brainpoolp512r1.sl RX, brainpoolp512r1.sl RY, brainpoolp512r1.sl RZ, brainpoolp512r1.sl DX, brainpoolp512r1.sl DY, brainpoolp512r1.sl DZ, brainpoolp512r1.sl TX, brainpoolp512r1.sl TY, brainpoolp512r1.sl TZ,
    brainpoolp512r1.sl GX, brainpoolp512r1.sl GY, brainpoolp512r1.sl ONEP, brainpoolp512r1.sl CPX, brainpoolp512r1.sl CPY,
    brainpoolp512r1.sl G2X, brainpoolp512r1.sl G2Y, brainpoolp512r1.sl G2Z, brainpoolp512r1.sl G3X, brainpoolp512r1.sl G3Y, brainpoolp512r1.sl G3Z,
    brainpoolp512r1.sl Q2X, brainpoolp512r1.sl Q2Y, brainpoolp512r1.sl Q2Z, brainpoolp512r1.sl brainpoolp512r1.Q3X, brainpoolp512r1.sl brainpoolp512r1.Q3Y, brainpoolp512r1.sl brainpoolp512r1.Q3Z,
    brainpoolp512r1.sl brainpoolp512r1.EX, brainpoolp512r1.sl brainpoolp512r1.EY, brainpoolp512r1.sl brainpoolp512r1.EZ]

theorem jLay : Lay brainpoolp512r1.MP' (own 8) (· ∈ jSl) :=
  ⟨by decide, fun x y hx hy => apart_of (n := 8 * 8) (l := jSl) (by decide +kernel) x hx y hy, by decide, by decide⟩

theorem jShort : Short (· ∈ jSl) := by decide

/-- What the additions write. -/
abbrev addW (o : Pt) : List (Nat × Nat) :=
  (rcbW (Cfg.rcbSlots brainpoolp512r1) o).map (fun w => (w, 8 * 8)) ++ [(own 8, 64 * 8)]


/-- `o = p + q` by the complete addition, for points in slots of `jSl`. -/
theorem addPt_ok (hL : Law W) {base : Addr} {s : State} (hw : WsReg s base)
    (hap : wordsVal s.mem base (brainpoolp512r1.sl AP) 8 = W.a * 2 ^ 512 % W.p)
    (hbp : wordsVal s.mem base (brainpoolp512r1.sl B3P) 8 = 3 * W.b * 2 ^ 512 % W.p)
    {p q o : Pt} (hA : RcbApart (Cfg.rcbSlots brainpoolp512r1) p q o)
    (hsl : ∀ x ∈ rcbW (Cfg.rcbSlots brainpoolp512r1) o ++ rcbR (Cfg.rcbSlots brainpoolp512r1) p q, x ∈ jSl)
    {P P' : Point W} (hP : onCurve W P = true) (hP' : onCurve W P' = true)
    (hp : PtOk base s p P) (hq : PtOk base s q P') :
    WP isa (Cfg.addPt brainpoolp512r1 p q o) s fun s' =>
      Kp s s' ∧ Unch base (addW o) s.mem s'.mem ∧ PtOk base s' o (Spec.Weierstrass.add P P') := by
  obtain hp0 : 0 < W.p := by decide
  rw [Cfg.addPt_gen _ rfl]
  obtain hI : Inv 8 base W.p (· ∈ jSl) (rcbR (Cfg.rcbSlots brainpoolp512r1) p q)
      (fun x => toM W.p (2 ^ (64 * 8)) (wordsVal s.mem base x 8)) s := by
    refine ⟨hw, fun x hx => hsl x (List.mem_append_right _ hx), fun x hx => ?_, fun x _ => rfl⟩
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show wordsVal _ _ (brainpoolp512r1.sl AP) 8 < _; rw [hap]; exact Nat.mod_lt _ hp0
    · show wordsVal _ _ (brainpoolp512r1.sl B3P) 8 < _; rw [hbp]; exact Nat.mod_lt _ hp0
    exacts [hp.x, hp.y, hp.z, hq.x, hq.y, hq.z]
  refine WP.mono (rcb_ok (F := brainpoolp512r1Field) field_ok rfl jLay jShort unit hA hsl hI (fun x hx => hx))
    fun s₁ ⟨k₁, I₁, t₁⟩ => ?_
  obtain ea : toM W.p (2 ^ (64 * 8)) (wordsVal s.mem base (brainpoolp512r1.sl AP) 8) = Fin.ofNat W.p W.a := by
    rw [hap, toM_mont unit]
  obtain eb : toM W.p (2 ^ (64 * 8)) (wordsVal s.mem base (brainpoolp512r1.sl B3P) 8) = Fin.ofNat W.p (3 * W.b) := by
    rw [hbp, toM_mont unit]
  generalize hE : (fun x => toM W.p (2 ^ (64 * 8)) (wordsVal s.mem base x 8)) = E at I₁ t₁
  obtain hrep := Rep.add hL hP hP' hp.rep hq.rep (X3 := runOps (rcb (Cfg.rcbSlots brainpoolp512r1) p q o) E o.x)
    (Y3 := runOps (rcb (Cfg.rcbSlots brainpoolp512r1) p q o) E o.y) (Z3 := runOps (rcb (Cfg.rcbSlots brainpoolp512r1) p q o) E o.z)
    (by
      subst hE
      show rcbAdd (Fin.ofNat W.p W.a) (Fin.ofNat W.p (3 * W.b)) _ _ _ _ _ _ = _
      rw [← ea, ← eb]
      exact t₁.1.symm)
  obtain hm : ∀ x ∈ [o.x, o.y, o.z], x ∈ rcbW (Cfg.rcbSlots brainpoolp512r1) o ++ rcbR (Cfg.rcbSlots brainpoolp512r1) p q :=
    fun x hx => List.mem_append_left _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [rcbW])
  refine ⟨k₁.kp, k₁.mem, ⟨?_, I₁.lt _ (hm _ (by simp)), I₁.lt _ (hm _ (by simp)), I₁.lt _ (hm _ (by simp))⟩⟩
  obtain vx : tmv W 8 base s₁ o.x = _ := I₁.val _ (hm _ (by simp))
  obtain vy : tmv W 8 base s₁ o.y = _ := I₁.val _ (hm _ (by simp))
  obtain vz : tmv W 8 base s₁ o.z = _ := I₁.val _ (hm _ (by simp))
  rw [vx, vy, vz]
  exact hrep

theorem PtOk.of_eq {base : Addr} {s s' : State} {p : Pt} {P : Point W} (h : PtOk base s p P)
    (hx : wordsVal s'.mem base p.x 8 = wordsVal s.mem base p.x 8)
    (hy : wordsVal s'.mem base p.y 8 = wordsVal s.mem base p.y 8)
    (hz : wordsVal s'.mem base p.z 8 = wordsVal s.mem base p.z 8) : PtOk base s' p P :=
  ⟨by simp only [tmv]; rw [hx, hy, hz]; exact h.rep, by rw [hx]; exact h.x, by rw [hy]; exact h.y, by rw [hz]; exact h.z⟩

/-- A point copied to other slots. -/
theorem PtOk.move {base : Addr} {s s' : State} {p q : Pt} {P : Point W} (h : PtOk base s p P)
    (hx : wordsVal s'.mem base q.x 8 = wordsVal s.mem base p.x 8)
    (hy : wordsVal s'.mem base q.y 8 = wordsVal s.mem base p.y 8)
    (hz : wordsVal s'.mem base q.z 8 = wordsVal s.mem base p.z 8) : PtOk base s' q P :=
  ⟨by simp only [tmv]; rw [hx, hy, hz]; exact h.rep, by rw [hx]; exact h.x, by rw [hy]; exact h.y, by rw [hz]; exact h.z⟩

/-! ## The table -/

/-- Entry `e`'s coordinates. -/
abbrev entPt (e : Nat) : Pt := ⟨4096 + 192 * e, 4096 + 192 * e + 64, 4096 + 192 * e + 128⟩

/-- Entry `e` represents `[e / 4]G + [e % 4]Q`. -/
abbrev EntOk (base : Addr) (s : State) (G Q : Point W) (e : Nat) : Prop :=
  PtOk base s (entPt e) (ent G Q (e / 4) (e % 4))

/-- What the table's construction writes. -/
abbrev buildW : List (Nat × Nat) := [(1344, 576), (3008, 768), (4096, 3072), (7680, 512)]

/-- While the table is built, from `s₀`: the entries of `L`. -/
structure BS (base : Addr) (s₀ s : State) (G Q : Point W) (L : List Nat) : Prop where
  ws : WsReg s base
  kp : Kc s₀ s
  unch : Unch base buildW s₀.mem s.mem
  ap : wordsVal s.mem base (brainpoolp512r1.sl AP) 8 = W.a * 2 ^ 512 % W.p
  bp : wordsVal s.mem base (brainpoolp512r1.sl B3P) 8 = 3 * W.b * 2 ^ 512 % W.p
  ents : ∀ e ∈ L, e < 16 ∧ EntOk base s G Q e

/-- A point to entry `e`: the entries so far are kept, and so is every slot. -/
theorem store_ok' {base : Addr} {s₀ s : State} {G Q : Point W} {L : List Nat} (h : BS base s₀ s G Q L)
    {e : Nat} (he : e < 16) {p : Pt}
    (hx : p.x % 8 = 0 ∧ p.x + 64 ≤ 4095) (hy : p.y % 8 = 0 ∧ p.y + 64 ≤ 4095)
    (hz : p.z % 8 = 0 ∧ p.z + 64 ≤ 4095) (hp : PtOk base s p (ent G Q (e / 4) (e % 4))) :
    WP isa (.block (Cfg.storePt brainpoolp512r1 e p)) s fun s' => BS base s₀ s' G Q (e :: L) ∧
      ∀ d, d + 64 ≤ 4095 → wordsVal s'.mem base d 8 = wordsVal s.mem base d 8 := by
  have hn := h.ws.nowrap
  refine WP.mono (storePt_ok brainpoolp512r1 h.ws (e := e) (by decide) (by show 4096 + 192 * e + 192 ≤ 8192; omega_using [he])
    (by show 192 * e + 192 ≤ 4095; omega_using [he]) ⟨hx.1, by show _ + 64 ≤ 4095; omega_using [hx], by show _ + 64 ≤ 4096; omega_using [hx]⟩
    ⟨hy.1, by show _ + 64 ≤ 4095; omega_using [hy], by show _ + 64 ≤ 4096; omega_using [hy]⟩
    ⟨hz.1, by show _ + 64 ≤ 4095; omega_using [hz], by show _ + 64 ≤ 4096; omega_using [hz]⟩) fun s' ⟨ex, ey, ez, r, O⟩ => ?_
  simp only [show brainpoolp512r1.jt = 4096 from rfl, show Cfg.jb brainpoolp512r1 = 192 from rfl, show brainpoolp512r1.n = 8 from rfl,
    Nat.reduceMul] at ex ey ez O
  obtain hd : ∀ d, d + 64 ≤ 4095 → wordsVal s'.mem base d 8 = wordsVal s.mem base d 8 := fun d hd =>
    O.wordsVal (by omega_using [hd]) (by omega_using [hd])
  refine ⟨⟨h.ws.of_rest r, h.kp.trans (Kc.of_rest r), ?_, ?_, ?_, ?_⟩, hd⟩
  · refine (h.unch.trans O.unch).cover fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · rw [List.mem_singleton] at hw
      subst hw
      exact ⟨(4096, 3072), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        by show 4096 ≤ 4096 + 192 * e; omega_using [], by show 4096 + 192 * e + 192 ≤ 4096 + 3072; omega_using [he]⟩
  · rw [hd (brainpoolp512r1.sl AP) (by show 448 + 64 ≤ 4095; omega_using [])]; exact h.ap
  · rw [hd (brainpoolp512r1.sl B3P) (by show 512 + 64 ≤ 4095; omega_using [])]; exact h.bp
  · intro e' he'
    simp only [List.mem_cons] at he'
    rcases he' with rfl | he'
    · exact ⟨he, hp.move ex ey ez⟩
    · obtain ⟨hlt, hok⟩ := h.ents e' he'
      by_cases hee : e' = e
      · subst hee
        exact ⟨hlt, hp.move ex ey ez⟩
      · have h1 : e' < e ∨ e < e' := by omega_using [hee]
        refine ⟨hlt, hok.of_eq ?_ ?_ ?_⟩
        · exact O.wordsVal (d := 4096 + 192 * e') (by rcases h1 with h1 | h1 <;> omega_using [hee]) (by omega_using [hlt])
        · exact O.wordsVal (d := 4096 + 192 * e' + 64) (by rcases h1 with h1 | h1 <;> omega_using [hee]) (by omega_using [hlt])
        · exact O.wordsVal (d := 4096 + 192 * e' + 128) (by rcases h1 with h1 | h1 <;> omega_using [hee]) (by omega_using [hlt])

/-- `o = p + q`, for `o` among the slots the construction writes: the
entries are kept. -/
theorem add_ok' (hL : Law W) {base : Addr} {s₀ s : State} {G Q : Point W} {L : List Nat}
    (h : BS base s₀ s G Q L) {p q o : Pt} (hA : RcbApart (Cfg.rcbSlots brainpoolp512r1) p q o)
    (hsl : ∀ x ∈ rcbW (Cfg.rcbSlots brainpoolp512r1) o ++ rcbR (Cfg.rcbSlots brainpoolp512r1) p q, x ∈ jSl)
    (hW : ∀ w ∈ addW o, ∃ w' ∈ buildW, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2)
    {P P' : Point W} (hP : onCurve W P = true) (hP' : onCurve W P' = true)
    (hp : PtOk base s p P) (hq : PtOk base s q P') :
    WP isa (Cfg.addPt brainpoolp512r1 p q o) s fun s' => BS base s₀ s' G Q L ∧
      PtOk base s' o (Spec.Weierstrass.add P P') ∧ Unch base (addW o) s.mem s'.mem ∧ Kp s s' := by
  have hn := h.ws.nowrap
  refine WP.mono (addPt_ok hL h.ws h.ap h.bp hA hsl hP hP' hp hq) fun s' ⟨K, U, ok⟩ => ?_
  obtain hd : ∀ d, (∀ w ∈ addW o, d + 64 ≤ w.1 ∨ w.1 + w.2 ≤ d) → d + 64 ≤ 8192 →
      wordsVal s'.mem base d 8 = wordsVal s.mem base d 8 := fun d h1 h2 => U.wordsVal h1 (by omega_using [h2])
  obtain hfar : ∀ d, 4096 ≤ d → d + 64 ≤ 7168 → ∀ w ∈ addW o, d + 64 ≤ w.1 ∨ w.1 + w.2 ≤ d := by
    intro d h1 h1' w hw
    obtain hsl' : ∀ x ∈ rcbW (Cfg.rcbSlots brainpoolp512r1) o, x + 64 ≤ 4095 := fun x hx =>
      (by decide : ∀ x ∈ jSl, x + 64 ≤ 4095) x (hsl x (List.mem_append_left _ hx))
    simp only [addW, List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with ⟨x, hx, rfl⟩ | rfl
    · have := hsl' x hx; right; simp only; omega_using [h1, this]
    · left; show d + 64 ≤ 7680; omega_using [h1']
  refine ⟨⟨h.ws.of_kp K, h.kp.trans K.kc, (h.unch.trans U).cover fun w hw => ?_, ?_, ?_, ?_⟩, ok, U, K⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · exact hW w hw
  · have hlow : ∀ w ∈ addW o, 1344 ≤ w.1 := fun w hw => by
      obtain ⟨w', hw', l1, l2⟩ := hW w hw
      have : 1344 ≤ w'.1 := by
        simp only [buildW, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl <;> decide
      omega_using [l1, this]
    rw [hd (brainpoolp512r1.sl AP) (fun w hw => .inl (by have := hlow w hw; show 448 + 64 ≤ w.1; omega_using [this]))
      (by show 448 + 64 ≤ 8192; omega_using [])]
    exact h.ap
  · have hfarB : ∀ w ∈ addW o, brainpoolp512r1.sl B3P + 8 * 8 ≤ w.1 ∨ w.1 + w.2 ≤ brainpoolp512r1.sl B3P := fun w hw => by
      obtain ⟨w', hw', l1, l2⟩ := hW w hw
      have : 512 + 64 ≤ w'.1 ∨ w'.1 + w'.2 ≤ 512 := by
        simp only [buildW, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl <;> decide
      show 512 + 64 ≤ w.1 ∨ w.1 + w.2 ≤ 512
      omega_using [l1, l2, this]
    rw [hd (brainpoolp512r1.sl B3P) hfarB (by show 512 + 64 ≤ 8192; omega_using [])]
    exact h.bp
  · intro e he
    obtain ⟨hlt, hok⟩ := h.ents e he
    exact ⟨hlt, hok.of_eq (hd (4096 + 192 * e) (hfar _ (by omega_using []) (by omega_using [hlt])) (by omega_using [hlt]))
      (hd (4096 + 192 * e + 64) (hfar _ (by omega_using []) (by omega_using [hlt])) (by omega_using [hlt]))
      (hd (4096 + 192 * e + 128) (hfar _ (by omega_using []) (by omega_using [hlt])) (by omega_using [hlt]))⟩

/-! ## The table's construction -/

section
variable {C : Spec.Weierstrass.Curve}

theorem mul_zero' (P : Point C) : mul 0 P = .infinity := by rw [Spec.Weierstrass.mul]; rfl

theorem add_inf (P : Point C) : Spec.Weierstrass.add P .infinity = P := by cases P <;> rfl

theorem mul_one' (P : Point C) : mul 1 P = P := by
  rw [Spec.Weierstrass.mul, ite_eq_right (by decide), show (1 : Nat) / 2 = 0 from rfl, mul_zero',
    ite_eq_right (by decide)]
  rfl

theorem mul_two' (P : Point C) : mul 2 P = Spec.Weierstrass.add P P := by
  rw [Spec.Weierstrass.mul, ite_eq_right (by decide), show (2 : Nat) / 2 = 1 from rfl, mul_one', ite_eq_left (by decide)]

theorem mul_three' (P : Point C) : mul 3 P = Spec.Weierstrass.add (mul 2 P) P := by
  rw [Spec.Weierstrass.mul, ite_eq_right (by decide), show (3 : Nat) / 2 = 1 from rfl, mul_one', ite_eq_right (by decide),
    mul_two']

theorem ent_a0 (G Q : Point C) (a : Nat) : ent G Q a 0 = mul a G := by
  rw [ent, mul_zero', add_inf]

theorem ent_0b (G Q : Point C) (b : Nat) : ent G Q 0 b = mul b Q := by
  rw [ent, mul_zero']; rfl

end

/-- What the construction reads: the constants, `G` and `Q`. -/
structure JPre (base : Addr) (s : State) (Q : Point W) : Prop where
  ws : WsReg s base
  ap : wordsVal s.mem base (brainpoolp512r1.sl AP) 8 = W.a * 2 ^ 512 % W.p
  bp : wordsVal s.mem base (brainpoolp512r1.sl B3P) 8 = 3 * W.b * 2 ^ 512 % W.p
  zero : wordsVal s.mem base (brainpoolp512r1.sl ZERO) 8 = 0
  onep : wordsVal s.mem base (brainpoolp512r1.sl ONEP) 8 = 1 * 2 ^ 512 % W.p
  gx : wordsVal s.mem base (brainpoolp512r1.sl GX) 8 = W.gx * 2 ^ 512 % W.p
  gy : wordsVal s.mem base (brainpoolp512r1.sl GY) 8 = W.gy * 2 ^ 512 % W.p
  qx : wordsVal s.mem base (brainpoolp512r1.sl CPX) 8 < W.p
  qy : wordsVal s.mem base (brainpoolp512r1.sl CPY) 8 < W.p
  q : Point.affine (tmv W 8 base s (brainpoolp512r1.sl CPX)) (tmv W 8 base s (brainpoolp512r1.sl CPY)) = Q
  on : onCurve W Q = true

/-- The coordinates of the multiples of `G` and `Q` in slots. -/
abbrev gqSl : List Nat :=
  [brainpoolp512r1.sl GX, brainpoolp512r1.sl GY, brainpoolp512r1.sl ONEP, brainpoolp512r1.sl CPX, brainpoolp512r1.sl CPY,
    brainpoolp512r1.sl G2X, brainpoolp512r1.sl G2Y, brainpoolp512r1.sl G2Z, brainpoolp512r1.sl G3X, brainpoolp512r1.sl G3Y, brainpoolp512r1.sl G3Z,
    brainpoolp512r1.sl Q2X, brainpoolp512r1.sl Q2Y, brainpoolp512r1.sl Q2Z, brainpoolp512r1.sl brainpoolp512r1.Q3X, brainpoolp512r1.sl brainpoolp512r1.Q3Y, brainpoolp512r1.sl brainpoolp512r1.Q3Z]

theorem gPt_sl : ∀ a ∈ [1, 2, 3], (Cfg.gPt brainpoolp512r1 a).x ∈ gqSl ∧ (Cfg.gPt brainpoolp512r1 a).y ∈ gqSl ∧
    (Cfg.gPt brainpoolp512r1 a).z ∈ gqSl := by decide

theorem qPt_sl : ∀ b ∈ [1, 2, 3], (Cfg.qPt brainpoolp512r1 b).x ∈ gqSl ∧ (Cfg.qPt brainpoolp512r1 b).y ∈ gqSl ∧
    (Cfg.qPt brainpoolp512r1 b).z ∈ gqSl := by decide

/-- A point in slots of `gqSl`, kept where those slots are. -/
theorem PtOk.keep {base : Addr} {s s' : State} {p : Pt} {P : Point W} (h : PtOk base s p P)
    (hk : ∀ d ∈ gqSl, wordsVal s'.mem base d 8 = wordsVal s.mem base d 8)
    (hp : p.x ∈ gqSl ∧ p.y ∈ gqSl ∧ p.z ∈ gqSl) : PtOk base s' p P :=
  h.of_eq (hk _ hp.1) (hk _ hp.2.1) (hk _ hp.2.2)

theorem keep_addT {base : Addr} {m m' : Mem} (U : Unch base (addW (brainpoolp512r1.pt TX TY TZ)) m m') :
    ∀ d ∈ gqSl, wordsVal m' base d 8 = wordsVal m base d 8 := by
  obtain h : ∀ d ∈ gqSl, ∀ w ∈ addW (brainpoolp512r1.pt TX TY TZ), d + 8 * 8 ≤ w.1 ∨ w.1 + w.2 ≤ d := by decide
  intro d hd
  exact U.wordsVal (h d hd) (by have : d < 4095 := (by decide : ∀ d ∈ gqSl, d < 4095) d hd; omega_using [this])

theorem apart_mixed' : ∀ a ∈ [1, 2, 3], ∀ b ∈ [1, 2, 3],
    ((rcbW (Cfg.rcbSlots brainpoolp512r1) (brainpoolp512r1.pt TX TY TZ)).Nodup ∧
      ∀ x ∈ rcbR (Cfg.rcbSlots brainpoolp512r1) (Cfg.gPt brainpoolp512r1 a) (Cfg.qPt brainpoolp512r1 b), x ∉ rcbW (Cfg.rcbSlots brainpoolp512r1) (brainpoolp512r1.pt TX TY TZ)) ∧
    (∀ x ∈ rcbW (Cfg.rcbSlots brainpoolp512r1) (brainpoolp512r1.pt TX TY TZ) ++ rcbR (Cfg.rcbSlots brainpoolp512r1) (Cfg.gPt brainpoolp512r1 a) (Cfg.qPt brainpoolp512r1 b), x ∈ jSl) :=
  by decide

theorem apart_mixed {a b : Nat} (ha : a ∈ [1, 2, 3]) (hb : b ∈ [1, 2, 3]) :
    RcbApart (Cfg.rcbSlots brainpoolp512r1) (Cfg.gPt brainpoolp512r1 a) (Cfg.qPt brainpoolp512r1 b) (brainpoolp512r1.pt TX TY TZ) ∧
    (∀ x ∈ rcbW (Cfg.rcbSlots brainpoolp512r1) (brainpoolp512r1.pt TX TY TZ) ++ rcbR (Cfg.rcbSlots brainpoolp512r1) (Cfg.gPt brainpoolp512r1 a) (Cfg.qPt brainpoolp512r1 b), x ∈ jSl) :=
  have h := apart_mixed' a ha b hb
  ⟨⟨h.1.1, h.1.2⟩, h.2⟩

theorem slots_mixed : ∀ x ∈ [brainpoolp512r1.sl TX, brainpoolp512r1.sl TY, brainpoolp512r1.sl TZ], x % 8 = 0 ∧ x + 64 ≤ 4095 := by decide

/-- The table: entry `e` represents `[e / 4]G + [e % 4]Q`. -/
abbrev JTab (base : Addr) (s : State) (G Q : Point W) : Prop := ∀ e < 16, EntOk base s G Q e

/-- Slots apart from what code writes are kept. -/
theorem keepU {base : Addr} {Wl : List (Nat × Nat)} {m m' : Mem} (U : Unch base Wl m m') {D : List Nat}
    (hD : ∀ d ∈ D, (∀ w ∈ Wl, d + 8 * 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) ∧ d + 64 ≤ 4095) :
    ∀ d ∈ D, wordsVal m' base d 8 = wordsVal m base d 8 := fun d hd =>
  U.wordsVal (hD d hd).1 (by have := (hD d hd).2; omega_using [this])

/-- `O`, `G` and `Q` to entries 0, 4 and 1. -/
theorem first3_ok {base : Addr} {s₀ s : State} {G Q : Point W} (h : BS base s₀ s G Q [])
    (pO : PtOk base s (brainpoolp512r1.pt ZERO ONEP ZERO) (ent G Q (0 / 4) (0 % 4)))
    (pG : PtOk base s (Cfg.gPt brainpoolp512r1 1) (ent G Q (4 / 4) (4 % 4)))
    (pQ : PtOk base s (Cfg.qPt brainpoolp512r1 1) (ent G Q (1 / 4) (1 % 4))) {rest : Prog isa} {R : State → Prop}
    (k : ∀ s', BS base s₀ s' G Q [1, 4, 0] → (∀ d, d + 64 ≤ 4095 → wordsVal s'.mem base d 8 = wordsVal s.mem base d 8) →
      WP isa rest s' R) :
    WP isa (.seq (.block (Cfg.storePt brainpoolp512r1 0 (brainpoolp512r1.pt ZERO ONEP ZERO) ++ Cfg.storePt brainpoolp512r1 4 (Cfg.gPt brainpoolp512r1 1) ++
      Cfg.storePt brainpoolp512r1 1 (Cfg.qPt brainpoolp512r1 1))) rest) s R := by
  obtain sl8 : ∀ x ∈ [brainpoolp512r1.sl ZERO, brainpoolp512r1.sl ONEP, brainpoolp512r1.sl GX, brainpoolp512r1.sl GY, brainpoolp512r1.sl CPX, brainpoolp512r1.sl CPY],
      x % 8 = 0 ∧ x + 64 ≤ 4095 := by decide
  simp only [List.append_assoc]
  refine WP.seq (WP.block_append (WP.mono (store_ok' h (e := 0) (p := brainpoolp512r1.pt ZERO ONEP ZERO) (by decide)
    (sl8 _ (by decide)) (sl8 _ (by decide)) (sl8 _ (by decide)) pO) fun s₁ ⟨h₁, k₁⟩ => ?_))
  obtain pG₁ := pG.of_eq (k₁ _ (by decide)) (k₁ _ (by decide)) (k₁ _ (by decide))
  refine WP.block_append (WP.mono (store_ok' h₁ (e := 4) (p := Cfg.gPt brainpoolp512r1 1) (by decide) (sl8 _ (by decide))
    (sl8 _ (by decide)) (sl8 _ (by decide)) pG₁) fun s₂ ⟨h₂, k₂⟩ => ?_)
  obtain pQ₂ := pQ.of_eq ((k₂ _ (by decide)).trans (k₁ _ (by decide))) ((k₂ _ (by decide)).trans (k₁ _ (by decide)))
    ((k₂ _ (by decide)).trans (k₁ _ (by decide)))
  refine WP.mono (store_ok' h₂ (e := 1) (p := Cfg.qPt brainpoolp512r1 1) (by decide) (sl8 _ (by decide)) (sl8 _ (by decide))
    (sl8 _ (by decide)) pQ₂) fun s₃ ⟨h₃, k₃⟩ => k s₃ h₃ fun d hd => ((k₃ d hd).trans (k₂ d hd)).trans (k₁ d hd)

/-- `2P` and `3P` from `P` in the slots `p₁`, to `p₂` and `p₃` and to the
entries `e₂` and `e₃`; the slots of `D` are kept. -/
theorem mult_ok (hL : Law W) {base : Addr} {s₀ s : State} {G Q P : Point W} (hP : onCurve W P = true)
    {L : List Nat} (h : BS base s₀ s G Q L) {p₁ p₂ p₃ : Pt} {e₂ e₃ : Nat} (he₂ : e₂ < 16) (he₃ : e₃ < 16)
    (hA₂ : RcbApart (Cfg.rcbSlots brainpoolp512r1) p₁ p₁ p₂) (hA₃ : RcbApart (Cfg.rcbSlots brainpoolp512r1) p₂ p₁ p₃)
    (hsl₂ : ∀ x ∈ rcbW (Cfg.rcbSlots brainpoolp512r1) p₂ ++ rcbR (Cfg.rcbSlots brainpoolp512r1) p₁ p₁, x ∈ jSl)
    (hsl₃ : ∀ x ∈ rcbW (Cfg.rcbSlots brainpoolp512r1) p₃ ++ rcbR (Cfg.rcbSlots brainpoolp512r1) p₂ p₁, x ∈ jSl)
    (hW₂ : ∀ w ∈ addW p₂, ∃ w' ∈ buildW, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2)
    (hW₃ : ∀ w ∈ addW p₃, ∃ w' ∈ buildW, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2)
    (hs₂ : ∀ x ∈ [p₂.x, p₂.y, p₂.z], x % 8 = 0 ∧ x + 64 ≤ 4095)
    (hs₃ : ∀ x ∈ [p₃.x, p₃.y, p₃.z], x % 8 = 0 ∧ x + 64 ≤ 4095)
    (hk₁ : ∀ d ∈ [p₁.x, p₁.y, p₁.z], (∀ w ∈ addW p₂ ++ addW p₃, d + 8 * 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) ∧ d + 64 ≤ 4095)
    (hk₂ : ∀ d ∈ [p₂.x, p₂.y, p₂.z], (∀ w ∈ addW p₃, d + 8 * 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) ∧ d + 64 ≤ 4095)
    {D : List Nat} (hD : ∀ d ∈ D, (∀ w ∈ addW p₂ ++ addW p₃, d + 8 * 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) ∧ d + 64 ≤ 4095)
    (e2 : ent G Q (e₂ / 4) (e₂ % 4) = mul 2 P) (e3 : ent G Q (e₃ / 4) (e₃ % 4) = mul 3 P)
    (hp₁ : PtOk base s p₁ (mul 1 P)) {rest : Prog isa} {R : State → Prop}
    (k : ∀ s', BS base s₀ s' G Q (e₃ :: e₂ :: L) → PtOk base s' p₁ (mul 1 P) → PtOk base s' p₂ (mul 2 P) →
      PtOk base s' p₃ (mul 3 P) → (∀ d ∈ D, wordsVal s'.mem base d 8 = wordsVal s.mem base d 8) → WP isa rest s' R) :
    WP isa (.seq (Cfg.addPt brainpoolp512r1 p₁ p₁ p₂) <| .seq (.block (Cfg.storePt brainpoolp512r1 e₂ p₂)) <|
      .seq (Cfg.addPt brainpoolp512r1 p₂ p₁ p₃) <| .seq (.block (Cfg.storePt brainpoolp512r1 e₃ p₃)) rest) s R := by
  obtain h1 := hL.onCurve_mul hP 1
  refine WP.seq (WP.mono (add_ok' hL h hA₂ hsl₂ hW₂ h1 h1 hp₁ hp₁) fun s₁ ⟨h₁, ok₂, U₁, _⟩ => ?_)
  rw [mul_one', ← mul_two'] at ok₂
  obtain k₁ : ∀ d ∈ [p₁.x, p₁.y, p₁.z] ++ D, wordsVal s₁.mem base d 8 = wordsVal s.mem base d 8 :=
    keepU U₁ fun d hd => by
      rcases List.mem_append.mp hd with hd | hd
      · exact ⟨fun w hw => (hk₁ d hd).1 w (List.mem_append_left _ hw), (hk₁ d hd).2⟩
      · exact ⟨fun w hw => (hD d hd).1 w (List.mem_append_left _ hw), (hD d hd).2⟩
  refine WP.seq (WP.mono (store_ok' h₁ he₂ (hs₂ _ (by simp)) (hs₂ _ (by simp)) (hs₂ _ (by simp))
    (e2.symm ▸ ok₂)) fun s₂ ⟨h₂, k₂⟩ => ?_)
  obtain p₁₂ : PtOk base s₂ p₁ (mul 1 P) :=
    hp₁.of_eq ((k₂ _ (hk₁ _ (by simp)).2).trans (k₁ _ (by simp))) ((k₂ _ (hk₁ _ (by simp)).2).trans (k₁ _ (by simp)))
      ((k₂ _ (hk₁ _ (by simp)).2).trans (k₁ _ (by simp)))
  obtain ok₂' : PtOk base s₂ p₂ (mul 2 P) :=
    ok₂.of_eq (k₂ _ (hs₂ _ (by simp)).2) (k₂ _ (hs₂ _ (by simp)).2) (k₂ _ (hs₂ _ (by simp)).2)
  refine WP.seq (WP.mono (add_ok' hL h₂ hA₃ hsl₃ hW₃ (hL.onCurve_mul hP 2) h1 ok₂' p₁₂) fun s₃ ⟨h₃, ok₃, U₃, _⟩ => ?_)
  rw [mul_one', ← mul_three'] at ok₃
  obtain k₃ : ∀ d ∈ [p₁.x, p₁.y, p₁.z] ++ [p₂.x, p₂.y, p₂.z] ++ D,
      wordsVal s₃.mem base d 8 = wordsVal s₂.mem base d 8 :=
    keepU U₃ fun d hd => by
      rcases List.mem_append.mp hd with hd | hd
      · rcases List.mem_append.mp hd with hd | hd
        · exact ⟨fun w hw => (hk₁ d hd).1 w (List.mem_append_right _ hw), (hk₁ d hd).2⟩
        · exact hk₂ d hd
      · exact ⟨fun w hw => (hD d hd).1 w (List.mem_append_right _ hw), (hD d hd).2⟩
  refine WP.seq (WP.mono (store_ok' h₃ he₃ (hs₃ _ (by simp)) (hs₃ _ (by simp)) (hs₃ _ (by simp)) (e3.symm ▸ ok₃))
    fun s₄ ⟨h₄, k₄⟩ => k s₄ h₄ ?_ ?_ ?_ ?_)
  · exact p₁₂.of_eq ((k₄ _ (hk₁ _ (by simp)).2).trans (k₃ _ (by simp))) ((k₄ _ (hk₁ _ (by simp)).2).trans
      (k₃ _ (by simp))) ((k₄ _ (hk₁ _ (by simp)).2).trans (k₃ _ (by simp)))
  · exact ok₂'.of_eq ((k₄ _ (hk₂ _ (by simp)).2).trans (k₃ _ (by simp))) ((k₄ _ (hk₂ _ (by simp)).2).trans
      (k₃ _ (by simp))) ((k₄ _ (hk₂ _ (by simp)).2).trans (k₃ _ (by simp)))
  · exact ok₃.of_eq (k₄ _ (hs₃ _ (by simp)).2) (k₄ _ (hs₃ _ (by simp)).2) (k₄ _ (hs₃ _ (by simp)).2)
  · intro d hd
    rw [k₄ d (hD d hd).2, k₃ d (List.mem_append_right _ hd), k₂ d (hD d hd).2, k₁ d (List.mem_append_right _ hd)]

/-- The loop's steps load entries to the slots of `2G` and `2Q`. -/
abbrev ldW (p : Pt) : List (Nat × Nat) := [(p.x, 64), (p.y, 64), (p.z, 64)]

/-- The entries made once the mixed entries' loop is at `s1 = j`: the seven of
the multiples, and `4 a + b` (`b ≠ 0`) from `j + 5` up. -/
abbrev Lj (j : Nat) : List Nat :=
  [3, 2, 12, 8, 1, 4, 0] ++ (List.range 16).filter fun e => decide (j + 5 ≤ e ∧ e % 4 ≠ 0)

theorem BS.sub {base : Addr} {s₀ s : State} {G Q : Point W} {L L' : List Nat} (h : BS base s₀ s G Q L)
    (hs : ∀ e ∈ L', e ∈ L) : BS base s₀ s G Q L' :=
  ⟨h.ws, h.kp, h.unch, h.ap, h.bp, fun e he => h.ents e (hs e he)⟩

/-- Registers but the preserved ones, and `s1`, written. -/
theorem BS.of_rest {base : Addr} {s₀ s s' : State} {G Q : Point W} {L : List Nat} (h : BS base s₀ s G Q L)
    {ws : List Reg} (r : Rest ws s s') (hws : ∀ r ∈ ws, r ∉ preserved ∨ r = .s1) (m : s'.mem = s.mem) :
    BS base s₀ s' G Q L :=
  ⟨h.ws.of_kc (Kc.of_rest r hws), h.kp.trans (Kc.of_rest r hws), by rw [m]; exact h.unch, by rw [m]; exact h.ap,
    by rw [m]; exact h.bp, fun e he => by
      obtain ⟨hlt, hok⟩ := h.ents e he
      exact ⟨hlt, hok.of_eq (by rw [m]) (by rw [m]) (by rw [m])⟩⟩

/-- The slots the loop loads: below the table and apart, inside what the
construction writes, and apart from the constants. -/
abbrev LdOk (p : Pt) : Prop :=
  (p.x % 8 = 0 ∧ p.x + 8 * brainpoolp512r1.n ≤ 4095 ∧ p.x + 8 * brainpoolp512r1.n ≤ 4096) ∧
  (p.y % 8 = 0 ∧ p.y + 8 * brainpoolp512r1.n ≤ 4095 ∧ p.y + 8 * brainpoolp512r1.n ≤ 4096) ∧
  (p.z % 8 = 0 ∧ p.z + 8 * brainpoolp512r1.n ≤ 4095 ∧ p.z + 8 * brainpoolp512r1.n ≤ 4096) ∧
  (p.x + 8 * brainpoolp512r1.n ≤ p.y ∨ p.y + 8 * brainpoolp512r1.n ≤ p.x) ∧
  (p.x + 8 * brainpoolp512r1.n ≤ p.z ∨ p.z + 8 * brainpoolp512r1.n ≤ p.x) ∧
  (p.y + 8 * brainpoolp512r1.n ≤ p.z ∨ p.z + 8 * brainpoolp512r1.n ≤ p.y) ∧
  (∀ w ∈ ldW p, ∃ w' ∈ buildW, w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) ∧
  (∀ d ∈ [brainpoolp512r1.sl AP, brainpoolp512r1.sl B3P], (∀ w ∈ ldW p, d + 8 * 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) ∧ d + 64 ≤ 4095)

theorem ldOk_g2 : LdOk (Cfg.gPt brainpoolp512r1 2) := by decide
theorem ldOk_q2 : LdOk (Cfg.qPt brainpoolp512r1 2) := by decide

/-- Entry `e`, numbered by `r`, to the slots `p`: the entries are kept. -/
theorem load_ok' {base : Addr} {s₀ s : State} {G Q : Point W} {L : List Nat} (h : BS base s₀ s G Q L)
    {e : Nat} (he : e ∈ L) {r : Reg} (hr : r ≠ .t1) (h1 : s.gpr r = BitVec.ofNat 64 e) {p : Pt} (hp : LdOk p)
    {is : List Instr} {R : State → Prop}
    (k : ∀ s', BS base s₀ s' G Q L → Rest [.t0, .t1, .a6] s s' → PtOk base s' p (ent G Q (e / 4) (e % 4)) →
      Unch base (ldW p) s.mem s'.mem → WP isa (.block is) s' R) :
    WP isa (.block (Cfg.entAt brainpoolp512r1 r ++ (Cfg.loadAt brainpoolp512r1 p ++ is))) s R := by
  have hn := h.ws.nowrap
  obtain ⟨hlt, hok⟩ := h.ents e he
  obtain ⟨hx, hy, hz, hxy, hxz, hyz, hW, hK⟩ := hp
  refine entAt_ok brainpoolp512r1 h.ws (by decide) (by decide) hr h1 fun s₁ r₁ h6 m₁ => ?_
  simp only [show brainpoolp512r1.jt = 4096 from rfl, show brainpoolp512r1.n = 8 from rfl, Nat.reduceMul] at h6
  obtain hw₁ := h.ws.of_rest r₁
  refine WP.block_append (WP.mono (loadAt_ok brainpoolp512r1 hw₁ (J := 4096 + 192 * e) h6 (by omega_using [])
    (by show 4096 + 192 * e + 192 ≤ 8192; omega_using [hlt]) (by decide)
    ⟨hx.1, hx.2.1, by omega_using [hx]⟩ ⟨hy.1, hy.2.1, by omega_using [hy]⟩ ⟨hz.1, hz.2.1, by omega_using [hz]⟩
    hxy hxz hyz) fun s₂ ⟨x₂, y₂, z₂, r₂, U₂⟩ => ?_)
  simp only [show brainpoolp512r1.n = 8 from rfl, Nat.reduceMul] at x₂ y₂ z₂ U₂
  rw [m₁] at x₂ y₂ z₂ U₂
  obtain r₃ : Rest [.t0, .t1, .a6] s s₂ := (r₁.mono (by simp)).trans (r₂.mono (by simp))
  obtain hfar : ∀ d, 4096 ≤ d → d + 64 ≤ 8192 → wordsVal s₂.mem base d 8 = wordsVal s.mem base d 8 := fun d h1 h2 =>
    U₂.wordsVal (fun w hw => by
      have e6 : 8 * brainpoolp512r1.n = 64 := rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · right; show p.x + 64 ≤ d; omega_using [hx, h1, e6]
      · right; show p.y + 64 ≤ d; omega_using [hy, h1, e6]
      · right; show p.z + 64 ≤ d; omega_using [hz, h1, e6]) (by omega_using [h2])
  obtain kK := keepU U₂ hK
  refine k s₂ ⟨hw₁.of_rest r₂, h.kp.trans (Kc.of_rest r₃), (h.unch.trans U₂).cover fun w hw => ?_,
    by rw [kK _ (by simp)]; exact h.ap, by rw [kK _ (by simp)]; exact h.bp, fun e' he' => ?_⟩ r₃
    (hok.move x₂ y₂ z₂) U₂
  · rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · exact hW w hw
  · obtain ⟨hlt', hok'⟩ := h.ents e' he'
    exact ⟨hlt', hok'.of_eq (hfar (4096 + 192 * e') (by omega_using []) (by omega_using [hlt']))
      (hfar (4096 + 192 * e' + 64) (by omega_using []) (by omega_using [hlt']))
      (hfar (4096 + 192 * e' + 128) (by omega_using []) (by omega_using [hlt']))⟩

/-- `T` to entry `e`, numbered by `t2`: the entries so far are kept. -/
theorem storeE_ok' {base : Addr} {s₀ s : State} {G Q : Point W} {L : List Nat} (h : BS base s₀ s G Q L)
    {e : Nat} (he : e < 16) (h1 : s.gpr .t2 = BitVec.ofNat 64 e)
    (hp : PtOk base s (brainpoolp512r1.pt TX TY TZ) (ent G Q (e / 4) (e % 4))) :
    WP isa (.block (Cfg.entAt brainpoolp512r1 .t2 ++ Window.Cfg.storeAt brainpoolp512r1 (brainpoolp512r1.pt TX TY TZ))) s
      fun s' => BS base s₀ s' G Q (e :: L) ∧ Rest [.t0, .t1, .a6] s s' := by
  have hn := h.ws.nowrap
  refine entAt_ok brainpoolp512r1 h.ws (by decide) (by decide) (by decide) h1 fun s₁ r₁ h6 m₁ => ?_
  simp only [show brainpoolp512r1.jt = 4096 from rfl, show brainpoolp512r1.n = 8 from rfl, Nat.reduceMul] at h6
  obtain hw₁ := h.ws.of_rest r₁
  obtain sl : ∀ x ∈ [brainpoolp512r1.sl TX, brainpoolp512r1.sl TY, brainpoolp512r1.sl TZ],
      x % 8 = 0 ∧ x + 8 * brainpoolp512r1.n ≤ 4095 ∧ x + 8 * brainpoolp512r1.n ≤ 4096 := by decide
  obtain sx := sl (brainpoolp512r1.sl TX) (by simp)
  obtain sy := sl (brainpoolp512r1.sl TY) (by simp)
  obtain sz := sl (brainpoolp512r1.sl TZ) (by simp)
  refine WP.mono (storeAt_ok brainpoolp512r1 hw₁ (J := 4096 + 192 * e) h6 (by omega_using [])
    (by show 4096 + 192 * e + 192 ≤ 8192; omega_using [he]) (by decide)
    ⟨sx.1, sx.2.1, by show brainpoolp512r1.sl TX + 8 * brainpoolp512r1.n ≤ 4096 + 192 * e; omega_using [sx]⟩
    ⟨sy.1, sy.2.1, by show brainpoolp512r1.sl TY + 8 * brainpoolp512r1.n ≤ 4096 + 192 * e; omega_using [sy]⟩
    ⟨sz.1, sz.2.1, by show brainpoolp512r1.sl TZ + 8 * brainpoolp512r1.n ≤ 4096 + 192 * e; omega_using [sz]⟩)
    fun s₂ ⟨ex, ey, ez, r₂, O⟩ => ?_
  simp only [show brainpoolp512r1.n = 8 from rfl, Nat.reduceMul] at ex ey ez O
  rw [m₁] at ex ey ez O
  obtain r₃ : Rest [.t0, .t1, .a6] s s₂ := (r₁.mono (by simp)).trans (r₂.mono (by simp))
  obtain hd : ∀ d, d + 64 ≤ 4095 → wordsVal s₂.mem base d 8 = wordsVal s.mem base d 8 := fun d hd =>
    O.wordsVal (by omega_using [hd]) (by omega_using [hd])
  obtain hp' : PtOk base s₂ (brainpoolp512r1.pt TX TY TZ) (ent G Q (e / 4) (e % 4)) :=
    hp.of_eq (hd _ (by decide)) (hd _ (by decide)) (hd _ (by decide))
  refine ⟨⟨hw₁.of_rest r₂, h.kp.trans (Kc.of_rest r₃), ?_, ?_, ?_, ?_⟩, r₃⟩
  · refine (h.unch.trans O.unch).cover fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · rw [List.mem_singleton] at hw
      subst hw
      exact ⟨(4096, 3072), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        by show 4096 ≤ 4096 + 192 * e; omega_using [], by show 4096 + 192 * e + 192 ≤ 4096 + 3072; omega_using [he]⟩
  · rw [hd (brainpoolp512r1.sl AP) (by decide)]; exact h.ap
  · rw [hd (brainpoolp512r1.sl B3P) (by decide)]; exact h.bp
  · intro e' he'
    simp only [List.mem_cons] at he'
    rcases he' with rfl | he'
    · exact ⟨he, hp.move ex ey ez⟩
    · obtain ⟨hlt, hok⟩ := h.ents e' he'
      by_cases hee : e' = e
      · subst hee
        exact ⟨hlt, hp.move ex ey ez⟩
      · have h1 : e' < e ∨ e < e' := by omega_using [hee]
        refine ⟨hlt, hok.of_eq ?_ ?_ ?_⟩
        · exact O.wordsVal (d := 4096 + 192 * e') (by rcases h1 with h1 | h1 <;> omega_using [hee]) (by omega_using [hlt])
        · exact O.wordsVal (d := 4096 + 192 * e' + 64) (by rcases h1 with h1 | h1 <;> omega_using [hee]) (by omega_using [hlt])
        · exact O.wordsVal (d := 4096 + 192 * e' + 128) (by rcases h1 with h1 | h1 <;> omega_using [hee]) (by omega_using [hlt])

theorem add4 (j : Nat) : BitVec.ofNat 64 j + BitVec.ofNat 64 4 = BitVec.ofNat 64 (j + 4) :=
  BitVec.ofNat_add_ofNat j 4

theorem andm4 : ∀ e < 16, BitVec.ofNat 64 e &&& BitVec.ofInt 64 (-4) = BitVec.ofNat 64 (4 * (e / 4)) := by decide

theorem and3 : ∀ e < 16, BitVec.ofNat 64 e &&& BitVec.ofInt 64 3 = BitVec.ofNat 64 (e % 4) := by decide

/-- Entry `j + 4 = 4 a + b`, from entries `4 a` and `b`. -/
theorem mixedAt_ok (hL : Law W) {base : Addr} {s₀ s : State} {G Q : Point W} (hG : onCurve W G = true)
    (hQ : onCurve W Q = true) {j : Nat} (hj : j ≤ 11)
    (h : BS base s₀ s G Q (Lj j)) (h1 : s.gpr .s1 = BitVec.ofNat 64 j) :
    WP isa (Cfg.mixedAt brainpoolp512r1) s fun s' => BS base s₀ s' G Q ((j + 4) :: Lj j) ∧
      s'.gpr .s1 = BitVec.ofNat 64 j := by
  have hn := h.ws.nowrap
  obtain ha : 4 * ((j + 4) / 4) ∈ Lj j := (by decide : ∀ j < 12, 4 * ((j + 4) / 4) ∈ Lj j) j (by omega_using [hj])
  obtain hbm : (j + 4) % 4 ∈ Lj j := (by decide : ∀ j < 12, (j + 4) % 4 ∈ Lj j) j (by omega_using [hj])
  rw [Cfg.mixedAt]
  refine WP.seq ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine wp_addi (imm := 4) (by decide) fun s₁ u₁ => wp_andi (by decide) fun s₂ u₂ => ?_
  obtain t3₂ : s₂.gpr .t3 = BitVec.ofNat 64 (4 * ((j + 4) / 4)) := by
    rw [u₂.gpr, u₁.gpr, h1, add4 j, andm4 _ (by omega_using [hj])]
  obtain h₂ : BS base s₀ s₂ G Q (Lj j) :=
    (h.of_rest (u₁.rest (ws := [.t2]) (by decide)) (by decide) u₁.mem).of_rest (u₂.rest (ws := [.t3]) (by decide))
      (by decide) u₂.mem
  obtain c₂ : s₂.gpr .s1 = BitVec.ofNat 64 j := by rw [u₂.other .s1 (by decide), u₁.other .s1 (by decide), h1]
  refine load_ok' h₂ ha (by decide) t3₂ ldOk_g2 fun s₃ h₃ r₃ pG₃ U₃ => ?_
  rw [show 4 * ((j + 4) / 4) / 4 = (j + 4) / 4 by omega_using [], show 4 * ((j + 4) / 4) % 4 = 0 by omega_using [],
    ent_a0] at pG₃
  obtain c₃ : s₃.gpr .s1 = BitVec.ofNat 64 j := by rw [r₃.gpr _ (by decide), c₂]
  refine wp_addi (imm := 4) (by decide) fun s₄ u₄ => wp_andi (by decide) fun s₅ u₅ => ?_
  obtain t3₅ : s₅.gpr .t3 = BitVec.ofNat 64 ((j + 4) % 4) := by
    rw [u₅.gpr, u₄.gpr, c₃, add4 j, and3 _ (by omega_using [hj])]
  obtain h₅ : BS base s₀ s₅ G Q (Lj j) :=
    (h₃.of_rest (u₄.rest (ws := [.t2]) (by decide)) (by decide) u₄.mem).of_rest (u₅.rest (ws := [.t3]) (by decide))
      (by decide) u₅.mem
  obtain c₅ : s₅.gpr .s1 = BitVec.ofNat 64 j := by rw [u₅.other .s1 (by decide), u₄.other .s1 (by decide), c₃]
  obtain pG₅ : PtOk base s₅ (Cfg.gPt brainpoolp512r1 2) (mul ((j + 4) / 4) G) :=
    pG₃.of_eq (by rw [u₅.mem, u₄.mem]) (by rw [u₅.mem, u₄.mem]) (by rw [u₅.mem, u₄.mem])
  rw [← List.append_nil (Cfg.loadAt brainpoolp512r1 (Cfg.qPt brainpoolp512r1 2))]
  refine load_ok' h₅ hbm (by decide) t3₅ ldOk_q2 fun s₆ h₆ r₆ pQ₆ U₆ => WP.block_nil ?_
  rw [show (j + 4) % 4 / 4 = 0 by omega_using [], Nat.mod_mod, ent_0b] at pQ₆
  obtain kG := keepU U₆ (D := [brainpoolp512r1.sl G2X, brainpoolp512r1.sl G2Y, brainpoolp512r1.sl G2Z]) (by decide)
  obtain pG₆ : PtOk base s₆ (Cfg.gPt brainpoolp512r1 2) (mul ((j + 4) / 4) G) :=
    pG₅.of_eq (kG _ (by decide)) (kG _ (by decide)) (kG _ (by decide))
  obtain c₆ : s₆.gpr .s1 = BitVec.ofNat 64 j := by rw [r₆.gpr _ (by decide), c₅]
  obtain ⟨hA, hsl⟩ := apart_mixed (a := 2) (b := 2) (by decide) (by decide)
  refine WP.seq (WP.mono (add_ok' hL h₆ hA hsl (by decide) (hL.onCurve_mul hG _) (hL.onCurve_mul hQ _) pG₆ pQ₆)
    fun s₇ ⟨h₇, ok₇, _, K₇⟩ => ?_)
  obtain c₇ : s₇.gpr .s1 = BitVec.ofNat 64 j := by rw [K₇.gpr _ (by decide), c₆]
  refine wp_addi (imm := 4) (by decide) fun s₈ u₈ => ?_
  obtain t2₈ : s₈.gpr .t2 = BitVec.ofNat 64 (j + 4) := by rw [u₈.gpr, c₇, add4 j]
  obtain h₈ : BS base s₀ s₈ G Q (Lj j) := h₇.of_rest (u₈.rest (ws := [.t2]) (by decide)) (by decide) u₈.mem
  obtain ok₈ : PtOk base s₈ (brainpoolp512r1.pt TX TY TZ) (ent G Q ((j + 4) / 4) ((j + 4) % 4)) :=
    ok₇.of_eq (by rw [u₈.mem]) (by rw [u₈.mem]) (by rw [u₈.mem])
  refine WP.mono (storeE_ok' h₈ (by omega_using [hj]) t2₈ ok₈) fun s₉ ⟨h₉, r₉⟩ => ⟨h₉, ?_⟩
  rw [r₉.gpr _ (by decide), u₈.other .s1 (by decide), c₇]

/-- One step of the loop, for `s1 = j`. -/
theorem mixStep_ok (hL : Law W) {base : Addr} {s₀ s : State} {G Q : Point W} (hG : onCurve W G = true)
    (hQ : onCurve W Q = true) {j : Nat} (hj1 : 1 ≤ j) (hj : j ≤ 11)
    (h : BS base s₀ s G Q (Lj j)) (h1 : s.gpr .s1 = BitVec.ofNat 64 j) :
    WP isa (Cfg.mixStep brainpoolp512r1) s fun s' => BS base s₀ s' G Q (Lj (j - 1)) ∧
      s'.gpr .s1 = BitVec.ofNat 64 (j - 1) := by
  rw [Cfg.mixStep]
  refine WP.seq (wp_addi (imm := 4) (by decide) fun s₁ u₁ => wp_andi (by decide) fun s₂ u₂ => WP.block_nil ?_)
  obtain t2₂ : s₂.gpr .t2 = BitVec.ofNat 64 ((j + 4) % 4) := by
    rw [u₂.gpr, u₁.gpr, h1, add4 j, and3 _ (by omega_using [hj])]
  obtain h₂ : BS base s₀ s₂ G Q (Lj j) :=
    (h.of_rest (u₁.rest (ws := [.t2]) (by decide)) (by decide) u₁.mem).of_rest (u₂.rest (ws := [.t2]) (by decide))
      (by decide) u₂.mem
  obtain c₂ : s₂.gpr .s1 = BitVec.ofNat 64 j := by rw [u₂.other .s1 (by decide), u₁.other .s1 (by decide), h1]
  refine WP.seq (WP.mono (?_ : WP isa (.ite _ _ _) s₂ fun s' => BS base s₀ s' G Q (Lj (j - 1)) ∧
      s'.gpr .s1 = BitVec.ofNat 64 j) fun s₃ ⟨h₃, c₃⟩ =>
    wp_decCounter hj1 c₃ fun s₄ u₄ => WP.block_nil ⟨h₃.of_rest (u₄.rest (ws := [.s1]) (by decide)) (by decide)
      u₄.mem, u₄.gpr⟩)
  refine WP.ite _ (eval_zero_ofNat s₂ .t2 (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)) t2₂)
    (fun hz => WP.block_nil ⟨h₂.sub fun e he => ?_, c₂⟩)
    (fun hz => WP.mono (mixedAt_ok hL hG hQ hj h₂ c₂) fun s' ⟨h', c'⟩ =>
      ⟨h'.sub fun e he => ?_, c'⟩)
  · exact (by decide : ∀ j < 12, 1 ≤ j → (j + 4) % 4 = 0 → ∀ e ∈ Lj (j - 1), e ∈ Lj j) j (by omega_using [hj]) hj1
      (of_decide_eq_true hz) e he
  · exact (by decide : ∀ j < 12, 1 ≤ j → (j + 4) % 4 ≠ 0 → ∀ e ∈ Lj (j - 1), e ∈ (j + 4) :: Lj j) j
      (by omega_using [hj]) hj1 (of_decide_eq_false hz) e he

/-- The table, from `G` and `Q` in slots. -/
theorem build_ok (hL : Law W) {base : Addr} {s : State} {Q : Point W} (hp : JPre base s Q) :
    WP isa (Cfg.buildL brainpoolp512r1) s fun s' =>
      Kc s s' ∧ Unch base buildW s.mem s'.mem ∧ JTab base s' (Spec.Weierstrass.G W) Q := by
  have hw := hp.ws
  obtain hp0 : 0 < W.p := by decide
  generalize hGG : Spec.Weierstrass.G W = G
  obtain hG : onCurve W G = true := hGG ▸ VG.Proof.BrainpoolP512r1.onCurve_G
  have hQ := hp.on
  obtain h1 : tmv W 8 base s (brainpoolp512r1.sl ONEP) = 1 := by
    simp only [tmv]; rw [hp.onep, Nat.one_mul]; exact toM_one unit
  obtain pO : PtOk base s (brainpoolp512r1.pt ZERO ONEP ZERO) (ent G Q (0 / 4) (0 % 4)) := by
    refine ⟨?_, show wordsVal _ _ (brainpoolp512r1.sl ZERO) 8 < _ by rw [hp.zero]; exact hp0,
      show wordsVal _ _ (brainpoolp512r1.sl ONEP) 8 < _ by rw [hp.onep]; exact Nat.mod_lt _ hp0,
      show wordsVal _ _ (brainpoolp512r1.sl ZERO) 8 < _ by rw [hp.zero]; exact hp0⟩
    obtain h0 : tmv W 8 base s (brainpoolp512r1.sl ZERO) = 0 := by simp only [tmv]; rw [hp.zero]; exact toM_zero _ _
    show Rep W (tmv W 8 base s (brainpoolp512r1.sl ZERO)) (tmv W 8 base s (brainpoolp512r1.sl ONEP)) (tmv W 8 base s (brainpoolp512r1.sl ZERO)) _
    rw [h0, h1, show (0 : Nat) / 4 = 0 from rfl, ent_a0, mul_zero']
    exact rep_infinity' hL
  obtain pG : PtOk base s (Cfg.gPt brainpoolp512r1 1) (mul 1 G) := by
    refine ⟨?_, show wordsVal _ _ (brainpoolp512r1.sl GX) 8 < _ by rw [hp.gx]; exact Nat.mod_lt _ hp0,
      show wordsVal _ _ (brainpoolp512r1.sl GY) 8 < _ by rw [hp.gy]; exact Nat.mod_lt _ hp0,
      show wordsVal _ _ (brainpoolp512r1.sl ONEP) 8 < _ by rw [hp.onep]; exact Nat.mod_lt _ hp0⟩
    show Rep W (tmv W 8 base s (brainpoolp512r1.sl GX)) (tmv W 8 base s (brainpoolp512r1.sl GY)) (tmv W 8 base s (brainpoolp512r1.sl ONEP)) _
    rw [h1, mul_one', ← hGG]
    obtain ex : tmv W 8 base s (brainpoolp512r1.sl GX) = Fin.ofNat W.p W.gx := by simp only [tmv]; rw [hp.gx, toM_mont unit]
    obtain ey : tmv W 8 base s (brainpoolp512r1.sl GY) = Fin.ofNat W.p W.gy := by simp only [tmv]; rw [hp.gy, toM_mont unit]
    rw [ex, ey]
    exact rep_affine' hL _ _
  obtain pQ : PtOk base s (Cfg.qPt brainpoolp512r1 1) (mul 1 Q) := by
    refine ⟨?_, hp.qx, hp.qy, show wordsVal _ _ (brainpoolp512r1.sl ONEP) 8 < _ by rw [hp.onep]; exact Nat.mod_lt _ hp0⟩
    show Rep W (tmv W 8 base s (brainpoolp512r1.sl CPX)) (tmv W 8 base s (brainpoolp512r1.sl CPY)) (tmv W 8 base s (brainpoolp512r1.sl ONEP)) _
    rw [h1, mul_one', ← hp.q]
    exact rep_affine' hL _ _
  obtain h0 : BS base s s G Q [] :=
    ⟨hw, Kc.refl s, Unch.refl _ _ _, hp.ap, hp.bp, fun _ h => absurd h (List.not_mem_nil)⟩
  rw [Cfg.buildL]
  refine first3_ok h0 pO ((ent_a0 G Q 1).symm ▸ pG) ((ent_0b G Q 1).symm ▸ pQ) fun s₃ h₃ k₃ => ?_
  obtain pG₃ := pG.of_eq (k₃ _ (by decide)) (k₃ _ (by decide)) (k₃ _ (by decide))
  obtain pQ₃ := pQ.of_eq (k₃ _ (by decide)) (k₃ _ (by decide)) (k₃ _ (by decide))
  refine mult_ok hL hG h₃ (p₁ := Cfg.gPt brainpoolp512r1 1) (p₂ := Cfg.gPt brainpoolp512r1 2) (p₃ := Cfg.gPt brainpoolp512r1 3) (e₂ := 8) (e₃ := 12)
    (by decide) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (D := [brainpoolp512r1.sl CPX, brainpoolp512r1.sl CPY, brainpoolp512r1.sl ONEP])
    (by decide) (ent_a0 G Q 2) (ent_a0 G Q 3) pG₃ fun s₇ h₇ g1 g2 g3 k₇ => ?_
  obtain pQ₇ := pQ₃.of_eq (k₇ _ (by decide)) (k₇ _ (by decide)) (k₇ _ (by decide))
  refine mult_ok hL hQ h₇ (p₁ := Cfg.qPt brainpoolp512r1 1) (p₂ := Cfg.qPt brainpoolp512r1 2) (p₃ := Cfg.qPt brainpoolp512r1 3) (e₂ := 2) (e₃ := 3)
    (by decide) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (D := [brainpoolp512r1.sl GX, brainpoolp512r1.sl GY, brainpoolp512r1.sl ONEP, brainpoolp512r1.sl G2X, brainpoolp512r1.sl G2Y, brainpoolp512r1.sl G2Z,
      brainpoolp512r1.sl G3X, brainpoolp512r1.sl G3Y, brainpoolp512r1.sl G3Z])
    (by decide) (ent_0b G Q 2) (ent_0b G Q 3) pQ₇ fun s₁₁ h₁₁ q1 q2 q3 k₁₁ => ?_
  -- The nine, by the loop.
  refine WP.seq (wp_li (imm := 11) (by decide) fun s₁₂ u₁₂ => WP.block_nil ?_)
  obtain h₁₂ : BS base s s₁₂ G Q (Lj 11) :=
    (h₁₁.of_rest (u₁₂.rest (ws := [.s1]) (by decide)) (by decide) u₁₂.mem).sub (by decide)
  refine countLoop_ok (Inv := fun j s' => BS base s s' G Q (Lj j) ∧ s'.gpr .s1 = BitVec.ofNat 64 j) (n := 11)
    (fun j s' hi => hi.2) (fun j s' h1 h2 hi => mixStep_ok hL hG hQ h1 h2 hi.1 hi.2) (fun s' hi => ?_) (by decide)
    (by decide) ⟨h₁₂, u₁₂.gpr⟩
  exact ⟨hi.1.kp, hi.1.unch, fun e he => (hi.1.ents e ((by decide : ∀ e < 16, e ∈ Lj 0) e he)).2⟩

/-- The registers `select` writes. -/
abbrev selRegs : List Reg := [.t0, .t1, .t2, .t3, .t4, .t5, .t6, .a0, .a1, .a2, .a3, .a4]

/-- The window's entry to `E`. -/
theorem select_ok {s : State} {base : Addr} (hw : WsReg s base) {j : Nat} (hj : j < 256)
    (h1 : s.gpr .s1 = BitVec.ofNat 64 j) {G Q : Point W} (hT : JTab base s G Q) :
    WP isa (.block (Cfg.select brainpoolp512r1)) s fun s' =>
      PtOk base s' (brainpoolp512r1.pt brainpoolp512r1.EX brainpoolp512r1.EY brainpoolp512r1.EZ) (ent G Q ((wordsVal s.mem base (brainpoolp512r1.sl UU) 8 >>> (2 * j)) % 4)
        ((wordsVal s.mem base (brainpoolp512r1.sl VV) 8 >>> (2 * j)) % 4)) ∧
      Outside base 3776 192 s.mem s'.mem ∧ Rest selRegs s s' := by
  have hn := hw.nowrap
  rw [Cfg.select]
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (window_ok brainpoolp512r1 hw hj (by decide) (by decide) h1) fun s₁ ⟨v₁, r₁, m₁⟩ => ?_)
  simp only [show brainpoolp512r1.n = 8 from rfl] at v₁
  generalize ha : (wordsVal s.mem base (brainpoolp512r1.sl UU) 8 >>> (2 * j)) % 4 = a at v₁
  generalize hb : (wordsVal s.mem base (brainpoolp512r1.sl VV) 8 >>> (2 * j)) % 4 = b at v₁
  obtain ha4 : a < 4 := ha ▸ Nat.mod_lt _ (by decide)
  obtain hb4 : b < 4 := hb ▸ Nat.mod_lt _ (by decide)
  obtain hw₁ := hw.of_rest r₁
  refine WP.block_append (WP.mono masks4_ok fun s₂ ⟨v₂, r₂, m₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  refine wp_addAt (by decide) fun s₄ u₄ => ?_
  obtain r₄ : Rest [.a0] s₂ s₄ := u₄.rest (by decide)
  obtain hw₄ := hw₂.of_rest r₄
  obtain h0 : s₄.gpr .a0 = base + BitVec.ofNat 64 brainpoolp512r1.jt := by
    rw [u₄.gpr, r₂.gpr _ (by decide), r₁.gpr _ (by decide), hw.s0]
  obtain hm : ∀ c < 4, s₄.gpr (maskReg c) = maskOf ((4 * a + b).testBit c) := fun c hc => by
    rw [r₄.gpr _ (by
      have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_using [hc]
      rcases this with rfl | rfl | rfl | rfl <;> decide), v₂ c hc, v₁, BitVec.getLsbD_ofNat]
    simp [show c < 64 by omega_using [hc]]
  refine WP.mono (WP.rdwr (scansJ_ok brainpoolp512r1 (by decide) (by decide) (by decide) (by decide) (by decide) 24
    (Nat.le_refl _) hw₄ h0 hm)) fun s₅ ⟨⟨v₅, O₅, k₅⟩, rd₅, wr₅, sp₅⟩ => ?_
  simp only [show brainpoolp512r1.jt = 4096 from rfl, show brainpoolp512r1.sl brainpoolp512r1.EX = 3776 from rfl, show brainpoolp512r1.n = 8 from rfl,
    Nat.reduceMul] at v₅ O₅
  obtain m₄ : s₄.mem = s.mem := by rw [u₄.mem, m₂, m₁]
  rw [m₄] at v₅ O₅
  obtain ht : (4 * a + b) % 16 = 4 * a + b := Nat.mod_eq_of_lt (by omega_using [ha, hb])
  rw [ht] at v₅
  obtain he : PtOk base s (entPt (4 * a + b)) (ent G Q ((4 * a + b) / 4) ((4 * a + b) % 4)) := hT (4 * a + b) (by omega_using [ha, hb])
  obtain e₁ : (4 * a + b) / 4 = a := by omega_using [hb]
  obtain e₂ : (4 * a + b) % 4 = b := by omega_using [hb]
  rw [e₁, e₂] at he
  obtain wv : ∀ c < 3, wordsVal s₅.mem base (3776 + 64 * c) 8 = wordsVal s.mem base (4096 + 192 * (4 * a + b) + 64 * c) 8 :=
    fun c hc => wordsVal_of_words 8 fun q hq => by
      rw [show 3776 + 64 * c + 8 * q = 3776 + 8 * (8 * c + q) by omega_using [], v₅ _ (by omega_using [hc, hq])]
      congr 1; omega_using []
  refine ⟨he.move (wv 0 (by decide)) (wv 1 (by decide)) (wv 2 (by decide)), O₅.mono (Nat.le_refl _) (by omega_using []), ?_⟩
  exact ((r₁.mono (by decide)).trans ((r₂.mono (by decide)).trans ((r₄.mono (by decide)).trans
    ⟨fun r hr => k₅.1 r (fun h => hr ((by decide : ∀ r ∈ treeRegs, r ∈ selRegs) r h)),
      rd₅, wr₅, sp₅⟩)))

/-! ## The table, kept -/

/-- The table, kept by memory unchanged there. -/
theorem JTab.of_eq {base : Addr} {s s' : State} {G Q : Point W} (h : JTab base s G Q)
    (he : ∀ d, 4096 ≤ d → d + 64 ≤ 7168 → wordsVal s'.mem base d 8 = wordsVal s.mem base d 8) : JTab base s' G Q :=
  fun e hlt => (h e hlt).of_eq (he (4096 + 192 * e) (by omega_using []) (by omega_using [hlt])) (he (4096 + 192 * e + 64) (by omega_using []) (by omega_using [hlt]))
    (he (4096 + 192 * e + 128) (by omega_using []) (by omega_using [hlt]))

end VG.Proof.Ecdsa.RISCV64.BrainpoolP512r1.Joint
