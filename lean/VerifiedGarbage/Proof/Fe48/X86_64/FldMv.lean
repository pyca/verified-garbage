module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldS
public import VerifiedGarbage.Proof.Fe48.X86_64.LimbLoop
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# Blocks through a pointer into the working space

A block whose memory operands are through a pointer `b` into the working space, `d` bytes on, does the same whatever `d` is, so its
symbolic run is checked once, from `b` as if it were `rdi` (`parV`, `mvS`, `pass_ok`): the loads of a product's factors (`ld_mv`), the
store of its result (`st_mv`), and a pass of a loop over limbs. A product through slots then has only the places of its elements to check
(`prodF`, `prodF_ok`).
-/

-- separate module: the blocks' moves, apart from the frameworks of P-384's and P-521's fields

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Bignum.X86_64.Ifma (vi vi_vreg qv)
open VG.Impl.Rsa.X86_64.CrtIfma (vreg)
open VG.Proof.Weierstrass (Unch)

/-- `u` with `rdi` `d` bytes on. -/
def mvS (u : State) (d : Nat) : State :=
  { u with gpr := fun r => if r = .rdi then u.gpr .rdi + BitVec.ofNat 64 d else u.gpr r }

/-- `win` bytes of a working space, and nothing else. -/
def parV (win al : Nat) (zs : List (Nat × Nat)) : Par := ⟨.rax, [], fun _ => 0, win, zs, al⟩

theorem mvS_rdi (u : State) (d : Nat) : (mvS u d).gpr .rdi = u.gpr .rdi + BitVec.ofNat 64 d := rfl

theorem parV_ctx {P : Par} {u : State} (hc : Ctx P u) {d win al : Nat} {zs : List (Nat × Nat)} (h : d + win ≤ P.win) :
    Ctx (parV win al zs) (mvS u d) where
  win e he := by
    have he : e + 32 ≤ win := he
    have := hc.win (d + e) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  small := by have := hc.small; show win < _; omega
  rd _ e _ _ h := absurd (show e + 32 ≤ 0 from h) (by omega)
  sep _ e _ _ h := absurd (show e + 32 ≤ 0 from h) (by omega)
  crd e h := absurd (show e + 32 ≤ 0 from h) (by omega)
  csep e h := absurd (show e + 32 ≤ 0 from h) (by omega)
  cst _ h := absurd h (Nat.not_lt_zero _)
  cb := by show Reg.rax ≠ .rdi; decide

theorem pl_mv_reg (u : State) (d al al' : Nat) {p : Nat} (hp : p < 32) (k : Nat) : pl al' (mvS u d) p k = pl al u p k := by
  unfold pl leafP
  rw [Nat.blt_eq.mpr hp]; rfl

theorem pl_mv (u : State) {d al al' q p : Nat} (hp : 32 ≤ p) (h : d + al' = al + 32 * q) (k : Nat) :
    pl al' (mvS u d) p k = pl al u (p + q) k := by
  unfold pl leafP
  rw [show Nat.blt p 32 = false from Bool.eq_false_iff.mpr fun h => by have := Nat.blt_eq.mp h; omega,
    show Nat.blt (p + q) 32 = false from Bool.eq_false_iff.mpr fun h => by have := Nat.blt_eq.mp h; omega]
  show (u.mem.readW (u.gpr .rdi + BitVec.ofNat 64 d + BitVec.ofNat 64 (al' + 32 * (p - 32) + 8 * k)) 64).toInt =
    (u.mem.readW (u.gpr .rdi + BitVec.ofNat 64 (al + 32 * (p + q - 32) + 8 * k)) 64).toInt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show d + (al' + 32 * (p - 32) + 8 * k) = al + 32 * (p + q - 32) + 8 * k by omega]

/-- Memory unchanged but in parts from `d` bytes on. -/
theorem unch_mv {base : Addr} {d : Nat} {W : List (Nat × Nat)} {m m' : Mem} (h : Unch (base + BitVec.ofNat 64 d) W m m')
    (hW : ∀ w ∈ W, d + w.1 + w.2 ≤ 2 ^ 64) : Unch base (W.map fun w => (d + w.1, w.2)) m m' := by
  intro x hx
  refine h x fun w hw => ?_
  have h1 := hx _ (List.mem_map_of_mem hw)
  have h2 := hW w hw
  unfold VG.Proof.Mont.ofs at *
  rw [VG.Offset.sub_add_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (x - base).isLt
  dsimp only at h1
  generalize (x - base).toNat = y at *
  by_cases hd : d = 2 ^ 64
  · subst hd; omega
  · rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)]; omega

/-- A block through `b`, `d` bytes into the working space, from its symbolic run as if `b` were `rdi`:
`b` is `δ` bytes from there. -/
theorem pass_okD {b : Reg} {is : List Instr} (hs : is.all (safeI b) = true) {u : State} {d win al : Nat} {δ : Int} {zs : List (Nat × Nat)}
    {km : List (KReg × Nat)} {σ : VSym} (hc : Ctx (parV win al zs) (mvS u d)) (hk : KOk km u)
    (hb : u.gpr b = u.gpr .rdi + BitVec.ofNat 64 d + BitVec.ofInt 64 δ) (hd : d + win ≤ 2 ^ 64)
    (e : VSym.init.runK' (parV win al zs) km (is.map (rbI δ)) = some σ) :
    WP isa (.block is) u fun v => Kp u v ∧ SRel (parV win al zs) σ (mvS u d) (mvS v d) ∧
      ∀ P : Par, Vs { P with zs := σ.st.map fun e => (d + e.1, 32) } u v := by
  have hw := srun_okK hc (km := km) hk (is.map (rbI δ)) (SRel.init _ (mvS u d)) e
  have h := block_rb (b := b) (δ := δ) (g := u.gpr) (c := u.cf) (z := u.zf) (sg := u.sf) (o := u.of) is hs (t := mvS u d)
    (by rw [mvS_rdi, hb]) hw
  refine WP.mono (show WP isa (.block is) u _ from h) fun v ⟨t, hq, hkp, hv⟩ => ?_
  have hvt : mvS v d = t := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hkp
    rw [hv]
    show { t with gpr := (mvS u d).gpr, cf := (mvS u d).cf, zf := (mvS u d).zf, sf := (mvS u d).sf, of := (mvS u d).of } = t
    rw [← h1, ← h2, ← h3, ← h4, ← h5]
  have hg : v.gpr = u.gpr := by rw [hv]; rfl
  rw [← hvt] at hq
  refine ⟨by rw [hv]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, hq, fun P => ⟨?_, ?_⟩⟩
  · have := congrArg (fun s : State => { s with gpr := v.gpr }) hq.eq
    rw [hg] at this
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · rw [← hg]; rfl
  · have hm : v.mem = stores (mvS u d) σ.st := hq.mem
    rw [hm]
    have := stores_unch (P := parV win al (σ.st.map fun e => (e.1, 32))) (s₀ := mvS u d) hc.small σ.st hq.al
      fun e he => List.any_eq_true.2 ⟨(e.1, 32), List.mem_map_of_mem he, by
        simp only [Bool.and_eq_true, Nat.ble_eq]; omega⟩
    have := unch_mv this fun w hw => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
      have := (hq.al e he).2
      have : e.1 + 32 ≤ win := this
      show d + e.1 + 32 ≤ _
      omega
    rw [show (parV win al (σ.st.map fun e => (e.1, 32))).zs = σ.st.map fun e => (e.1, 32) from rfl, List.map_map] at this
    exact this

/-- `pass_okD` where `b` is there. -/
theorem pass_ok {b : Reg} {is : List Instr} (hs : is.all (safeI b) = true) {u : State} {d win al : Nat} {zs : List (Nat × Nat)}
    {km : List (KReg × Nat)} {σ : VSym} (hc : Ctx (parV win al zs) (mvS u d)) (hk : KOk km u)
    (hb : u.gpr b = u.gpr .rdi + BitVec.ofNat 64 d) (hd : d + win ≤ 2 ^ 64)
    (e : VSym.init.runK' (parV win al zs) km (is.map (rbI 0)) = some σ) :
    WP isa (.block is) u fun v => Kp u v ∧ SRel (parV win al zs) σ (mvS u d) (mvS v d) ∧
      ∀ P : Par, Vs { P with zs := σ.st.map fun e => (d + e.1, 32) } u v :=
  pass_okD hs hc hk (hb.trans (BitVec.add_zero _).symm) hd e

/-- A place apart from what changed. -/
theorem pl_keep {zs : List (Nat × Nat)} {u v : State} (hr : v.gpr .rdi = u.gpr .rdi) (h : Unch (u.gpr .rdi) zs u.mem v.mem) {al p k : Nat} (hp : 32 ≤ p) (hk : k < 4)
    (h2 : al + 32 * (p - 32) + 32 ≤ 2 ^ 63) (hz : ∀ z ∈ zs, al + 32 * (p - 32) + 32 ≤ z.1 ∨ z.1 + z.2 ≤ al + 32 * (p - 32)) :
    pl al v p k = pl al u p k := by
  unfold pl leafP
  rw [show Nat.blt p 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega]
  show (v.mem.readW (v.gpr .rdi + BitVec.ofNat 64 (al + 32 * (p - 32) + 8 * k)) 64).toInt =
    (u.mem.readW (u.gpr .rdi + BitVec.ofNat 64 (al + 32 * (p - 32) + 8 * k)) 64).toInt
  rw [hr]
  congr 1
  refine Mem.readW_congr fun i hi => h _ fun w hw => ?_
  have hz := hz w hw
  rw [VG.Proof.Mont.ofs, BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat _ (by omega)]
  omega

/-! ## Loads and stores of elements -/

def T.isReg : T → Nat → Bool
  | .reg r, n => Nat.beq r n
  | _, _ => false
def T.isLd : T → Nat → Bool
  | .ld .rdi d, n => Nat.beq d n
  | _, _ => false

theorem T.isReg_ok {t : T} {n : Nat} (h : T.isReg t n = true) : t = .reg n := by
  cases t <;> first | cases h | exact congrArg _ (Nat.beq_eq.mp h)
theorem T.isLd_ok {t : T} {n : Nat} (h : T.isLd t n = true) : t = .ld .rdi n := by
  cases t <;> try cases h
  rename_i b d
  cases b <;> first | cases h | exact congrArg _ (Nat.beq_eq.mp h)

/-- Whether `is` loads the registers from `y` from the `n` vectors at its pointer, and does nothing else. -/
noncomputable def ldChk (y n : Nat) (is : List Instr) : Option Unit :=
  VSym.runKK (parV (32 * n) 0 []) [] (is.map (rbI 0)) fun t st =>
    bif st.isEmpty && allLt (fun r => t.get r fun v => bif Nat.ble y r && Nat.blt r (y + n) then T.isLd v (32 * (r - y)) else T.isReg v r) 32
    then some () else none

/-- Whether `is` stores the registers from 0 to the `n` vectors at its pointer, and does nothing else. -/
noncomputable def stChk (n : Nat) (is : List Instr) : Option Unit :=
  VSym.runKK (parV (32 * n) 0 [(0, 32 * n)]) [] (is.map (rbI 0)) fun _ st =>
    bif allLt (fun j => T.isReg (look st (32 * j)) j) n then some () else none

theorem ite_unit {b : Bool} (h : (bif b then some () else none) = some ()) : b = true := by
  cases b with
  | false => cases h
  | true => rfl

theorem ld_mvD {b : Reg} {is is' : List Instr} {δ : Int} {y n : Nat} (hs : is.all (safeI b) = true) (h : ldChk y n is' = some ()) (he : is.map (rbI δ) = is'.map (rbI 0)) {P : Par} {u : State}
    (hc : Ctx P u) (hal : P.al < 32) {a : Nat} (ha : a % 32 = P.al) (hw : a + 32 * n ≤ P.win) (hy : y + n ≤ 32)
    (hb : u.gpr b = u.gpr .rdi + BitVec.ofNat 64 a + BitVec.ofInt 64 δ) :
    WP isa (.block is) u fun v => Kp u v ∧ Vs { P with zs := [] } u v ∧
      (∀ p < 32, p < y ∨ y + n ≤ p → ∀ k < 4, pl P.al v p k = pl P.al u p k) ∧
      ∀ j < n, ∀ k < 4, pl P.al v (y + j) k = pl P.al u (a / 32 + 32 + j) k := by
  obtain ⟨σ, t, e, ht, hf⟩ := VSym.runKK_ok h
  rw [← he] at e
  have hf := ite_unit hf
  rw [Bool.and_eq_true] at hf
  have hst : σ.st = [] := List.isEmpty_iff.1 hf.1
  have hr : ∀ r < 32, (bif Nat.ble y r && Nat.blt r (y + n) then T.isLd (σ.reg r) (32 * (r - y)) else T.isReg (σ.reg r) r) = true := by
    intro r hr
    have := allLt_ok hf.2 r hr
    rwa [SymRun.Tree.get_eq 5 ht (k := r) hr] at this
  have small := hc.small
  refine WP.mono (pass_okD (d := a) hs (parV_ctx hc hw) (fun _ _ h => by cases h) hb (by omega) e) fun v ⟨kp, hq, hv⟩ => ⟨kp, ?_, ?_, ?_⟩
  · have := hv P; rwa [hst] at this
  · intro p hp hpy k hk
    have h1 := hr p hp
    rw [show (Nat.ble y p && Nat.blt p (y + n)) = false from Bool.eq_false_iff.mpr fun h => by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h; omega] at h1
    have h2 := place_ok hq (by show 32 * n < _; omega) (show 0 < 32 by decide) (p := p) hk (.inl hp)
    rw [← pl_mv_reg v a P.al 0 hp, ← pl_mv_reg u a P.al 0 hp]
    unfold pl
    rw [show leafP 0 p = leafP (parV (32 * n) 0 []).al p from rfl, h2, Nat.blt_eq.mpr hp, Bool.cond_true, T.isReg_ok h1]
    unfold leafP
    rw [Nat.blt_eq.mpr hp]; rfl
  · intro j hj k hk
    have hp : y + j < 32 := by omega
    have h1 := hr (y + j) hp
    rw [show (Nat.ble y (y + j) && Nat.blt (y + j) (y + n)) = true by rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega,
      Nat.add_sub_cancel_left] at h1
    have h2 := place_ok hq (by show 32 * n < _; omega) (show 0 < 32 by decide) (p := y + j) hk (.inl hp)
    rw [← pl_mv_reg v a P.al 0 hp, show a / 32 + 32 + j = 32 + j + a / 32 by omega,
      ← pl_mv u (d := a) (al' := 0) (by omega) (by omega)]
    unfold pl
    rw [show leafP 0 (y + j) = leafP (parV (32 * n) 0 []).al (y + j) from rfl, h2, Nat.blt_eq.mpr hp, Bool.cond_true, T.isLd_ok h1]
    unfold leafP
    rw [show Nat.blt (32 + j) 32 = false from Bool.eq_false_iff.mpr fun h => by have := Nat.blt_eq.mp h; omega, Bool.cond_false,
      show Nat.add 0 (Nat.mul 32 (Nat.sub (32 + j) 32)) = 32 * j by show 0 + 32 * (32 + j - 32) = _; omega]

theorem ld_mv {b : Reg} {is : List Instr} {y n : Nat} (hs : is.all (safeI b) = true) (h : ldChk y n is = some ()) {P : Par} {u : State}
    (hc : Ctx P u) (hal : P.al < 32) {a : Nat} (ha : a % 32 = P.al) (hw : a + 32 * n ≤ P.win) (hy : y + n ≤ 32)
    (hb : u.gpr b = u.gpr .rdi + BitVec.ofNat 64 a) :
    WP isa (.block is) u fun v => Kp u v ∧ Vs { P with zs := [] } u v ∧
      (∀ p < 32, p < y ∨ y + n ≤ p → ∀ k < 4, pl P.al v p k = pl P.al u p k) ∧
      ∀ j < n, ∀ k < 4, pl P.al v (y + j) k = pl P.al u (a / 32 + 32 + j) k :=
  ld_mvD hs h rfl hc hal ha hw hy (hb.trans (BitVec.add_zero _).symm)

theorem st_mvD {b : Reg} {is is' : List Instr} {δ : Int} {n : Nat} (hs : is.all (safeI b) = true) (h : stChk n is' = some ()) (he : is.map (rbI δ) = is'.map (rbI 0)) {P : Par} {u : State}
    (hc : Ctx P u) (hal : P.al < 32) {o : Nat} (ho : o % 32 = P.al) (hw : o + 32 * n ≤ P.win) (hn : n ≤ 32)
    (hb : u.gpr b = u.gpr .rdi + BitVec.ofNat 64 o + BitVec.ofInt 64 δ) :
    WP isa (.block is) u fun v => Kp u v ∧ Vs { P with zs := [(o, 32 * n)] } u v ∧
      ∀ j < n, ∀ k < 4, pl P.al v (o / 32 + 32 + j) k = pl P.al u j k := by
  obtain ⟨σ, t, e, ht, hf⟩ := VSym.runKK_ok h
  rw [← he] at e
  have hf := allLt_ok (ite_unit hf)
  have small := hc.small
  refine WP.mono (pass_okD (d := o) hs (parV_ctx hc hw) (fun _ _ h => by cases h) hb (by omega) e) fun v ⟨kp, hq, hv⟩ => ⟨kp, ?_, ?_⟩
  · refine ⟨(hv P).eq, Unch.cover (hv P).mem fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
    have : e.1 + 32 ≤ 32 * n := (hq.al e he).2
    show o ≤ o + e.1 ∧ o + e.1 + 32 ≤ o + 32 * n
    omega
  · intro j hj k hk
    have h2 := place_ok hq (by show 32 * n < _; omega) (show 0 < 32 by decide) (p := 32 + j) hk
      (.inr (by show 0 + 32 * (32 + j - 32) + 32 ≤ 32 * n; omega))
    rw [show o / 32 + 32 + j = 32 + j + o / 32 by omega, ← pl_mv v (d := o) (al' := 0) (by omega) (by omega),
      ← pl_mv_reg u o P.al 0 (show j < 32 by omega)]
    unfold pl
    rw [show leafP 0 (32 + j) = leafP (parV (32 * n) 0 [(0, 32 * n)]).al (32 + j) from rfl, h2,
      show Nat.blt (32 + j) 32 = false from Bool.eq_false_iff.mpr fun h => by have := Nat.blt_eq.mp h; omega, Bool.cond_false,
      show Nat.add (parV (32 * n) 0 [(0, 32 * n)]).al (Nat.mul 32 (Nat.sub (32 + j) 32)) = 32 * j by
        show 0 + 32 * (32 + j - 32) = _; omega, T.isReg_ok (hf j hj)]
    unfold leafP
    rw [Nat.blt_eq.mpr (show j < 32 by omega)]; rfl

theorem st_mv {b : Reg} {is : List Instr} {n : Nat} (hs : is.all (safeI b) = true) (h : stChk n is = some ()) {P : Par} {u : State}
    (hc : Ctx P u) (hal : P.al < 32) {o : Nat} (ho : o % 32 = P.al) (hw : o + 32 * n ≤ P.win) (hn : n ≤ 32)
    (hb : u.gpr b = u.gpr .rdi + BitVec.ofNat 64 o) :
    WP isa (.block is) u fun v => Kp u v ∧ Vs { P with zs := [(o, 32 * n)] } u v ∧
      ∀ j < n, ∀ k < 4, pl P.al v (o / 32 + 32 + j) k = pl P.al u j k :=
  st_mvD hs h rfl hc hal ho hw hn (hb.trans (BitVec.add_zero _).symm)

/-! ## Elements with bounds in units of each limb's own -/

section
variable {m : Nat} [NeZero m]

/-- The place and lane of an element hold the limbs of `x`, within its bounds. -/
structure HdW (U : Nat → Nat) (al n : Nat) (s : State) (a : EntS) (x : Fin m) : Prop where
  bd : ∀ j < n, -(a.lo * U j) ≤ pl al s (a.b + j) a.k ∧ pl al s (a.b + j) a.k ≤ a.hi * U j
  val : ofI m (numL (fun j => pl al s (a.b + j) a.k) n) = x

/-- The elements `K` are the field elements `x 0`, `x 1`, …. -/
def HoldsW (U : Nat → Nat) (al n : Nat) (s : State) (K : List EntS) (x : Nat → Fin m) : Prop :=
  ∀ i < K.length, HdW U al n s (K.getD i .zero) (x i)

theorem holdsW_iff {U al n : Nat} {s : State} {K : List EntS} {x : Nat → Fin m} :
    HoldsS U al n s K x ↔ HoldsW (fun _ => U) al n s K x :=
  ⟨fun h i hi => ⟨(h i hi).bd, (h i hi).val⟩, fun h i hi => ⟨(h i hi).bd, (h i hi).val⟩⟩

/-- An element moved from `a` (in `s`) to `e` (in `u`), with bounds at least as wide. -/
theorem hdW_mv {U : Nat → Nat} {al n : Nat} {s u : State} {a e : EntS} {x : Fin m}
    (h : ∀ j < n, pl al u (e.b + j) e.k = pl al s (a.b + j) a.k) (hhi : a.hi ≤ e.hi) (hlo : a.lo ≤ e.lo)
    (H : HdW U al n s a x) : HdW U al n u e x := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [h j hj]
    obtain ⟨l, r⟩ := H.bd j hj
    exact ⟨Int.le_trans (Int.neg_le_neg (Int.mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg _))) l,
      Int.le_trans r (Int.mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg _))⟩
  · rw [← H.val]
    exact congrArg _ (sumL_congr fun r hr => h r (List.mem_range.1 hr))

theorem HoldsW.append {U : Nat → Nat} {al n : Nat} {s : State} {K L : List EntS} {x : Nat → Fin m} :
    HoldsW U al n s (K ++ L) x ↔ HoldsW U al n s K x ∧ HoldsW U al n s L fun i => x (i + K.length) := by
  have l {i : Nat} (hi : i < K.length) : (K ++ L).getD i .zero = K.getD i .zero := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getD_eq_getElem?_getD]
  have r (i : Nat) : (K ++ L).getD (i + K.length) .zero = L.getD i .zero := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
  refine ⟨fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun ⟨h1, h2⟩ i hi => ?_⟩
  · rw [← l hi]; exact h i (by rw [List.length_append]; omega)
  · rw [← r i]; exact h (i + K.length) (by rw [List.length_append]; omega)
  · rw [List.length_append] at hi
    by_cases h : i < K.length
    · rw [l h]; exact h1 i h
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + K.length := ⟨i - K.length, by omega⟩
      rw [r j]; exact h2 j (by omega)

theorem HoldsW.drop {U : Nat → Nat} {al n c : Nat} {s : State} {K : List EntS} {x : Nat → Fin m} (h : HoldsW U al n s K x)
    (hc : c ≤ K.length) : HoldsW U al n s (K.drop c) fun i => x (i + c) := by
  have := (HoldsW.append (K := K.take c) (L := K.drop c)).1 (by rwa [List.take_append_drop]) |>.2
  rwa [List.length_take, Nat.min_eq_left hc] at this

/-- Elements in slots apart from what changed. -/
theorem HoldsW.keep {U : Nat → Nat} {P : Par} {n : Nat} {zs : List (Nat × Nat)} {s₀ s : State} {K : List EntS} {x : Nat → Fin m}
    (hv : Vs { P with zs } s₀ s) (hK : ∀ a ∈ K, Slot P.al n zs a.ent) (h : HoldsW U P.al n s₀ K x) : HoldsW U P.al n s K x := by
  intro i hi
  have hm : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨h1, h2, h3, h4⟩ := hK _ hm
  simp only [EntS.ent] at h1 h2 h3 h4
  refine hdW_mv (fun j hj => ?_) (Int.le_refl _) (Int.le_refl _) (h i hi)
  exact pl_keep (by rw [hv.gpr]) hv.mem (by omega) h4 (by omega) fun z hz => by have := h3 z hz; omega

/-! ## Products through slots -/

/-- The number of factors. -/
def cOf (s : Bool) : Nat := if s then 4 else 8

/-- Four elements in the lanes from place `p`, in `[0, Y]` units. -/
def fourW (p : Nat) (Y : Int) : List EntS := [⟨p, 0, Y, 0⟩, ⟨p, 1, Y, 0⟩, ⟨p, 2, Y, 0⟩, ⟨p, 3, Y, 0⟩]

theorem fourW_getD (p : Nat) (Y : Int) : ∀ {i : Nat}, i < 4 → (fourW p Y).getD i .zero = ⟨p, i, Y, 0⟩
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- The place of the slot at byte `a`; the register `r` where it is 0. -/
def plcO (r a : Nat) : Nat := bif Nat.beq a 0 then r else Nat.add (Nat.div a 32) 32

/-- A product's factors, four at a place within `YA` units and then four within `YB` (none of these where `s`), and `Yl` below. -/
def facW (s : Bool) (pa pb : Nat) (YA YB Yl : Int) : List EntS :=
  ⟨pa, 0, YA, Yl⟩ :: ⟨pa, 1, YA, Yl⟩ :: ⟨pa, 2, YA, Yl⟩ :: ⟨pa, 3, YA, Yl⟩ ::
    (bif s then [] else [⟨pb, 0, YB, Yl⟩, ⟨pb, 1, YB, Yl⟩, ⟨pb, 2, YB, Yl⟩, ⟨pb, 3, YB, Yl⟩])

theorem facW_length (s : Bool) (pa pb : Nat) (YA YB Yl : Int) : (facW s pa pb YA YB Yl).length = cOf s := by cases s <;> rfl

/-- Whether the first elements of `K` are where those of `F` are, within their bounds, and `k` of the others. -/
noncomputable def facF (F K : List EntS) (k : List EntS → Bool) : Bool :=
  List.rec (motive := fun _ => List EntS → Bool) k (fun f _ ih K => List.rec (motive := fun _ => Bool) false (fun e K _ =>
    bif Nat.beq e.b f.b && Nat.beq e.k f.k && decide (e.hi ≤ f.hi) && decide (e.lo ≤ f.lo) then ih K else false) K) F K

theorem facF_eq {k : List EntS → Bool} : ∀ {F K : List EntS}, facF F K k = (facF F K (fun _ => true) && k (K.drop F.length))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | f :: F, e :: K => by
    show (bif _ then facF F K k else false) = ((bif _ then facF F K (fun _ => true) else false) && k (K.drop F.length))
    rw [facF_eq]
    generalize (Nat.beq e.b f.b && Nat.beq e.k f.k && decide (e.hi ≤ f.hi) && decide (e.lo ≤ f.lo)) = b
    cases b <;> rfl

theorem facF_ok : ∀ {F K : List EntS}, facF F K (fun _ => true) = true → F.length ≤ K.length ∧
    ∀ i < F.length, (K.getD i .zero).b = (F.getD i .zero).b ∧ (K.getD i .zero).k = (F.getD i .zero).k ∧
      (K.getD i .zero).hi ≤ (F.getD i .zero).hi ∧ (K.getD i .zero).lo ≤ (F.getD i .zero).lo
  | [], _, _ => ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | f :: F, e :: K, h => by
    obtain ⟨h1, h2⟩ := bif_true (show (bif Nat.beq e.b f.b && Nat.beq e.k f.k && decide (e.hi ≤ f.hi) && decide (e.lo ≤ f.lo) then
      facF F K (fun _ => true) else false) = true from h)
    obtain ⟨h3, h4⟩ := facF_ok h2
    simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h1
    refine ⟨Nat.succ_le_succ h3, fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
    | succ i => exact h4 i (Nat.lt_of_succ_lt_succ hi)

/-- Whether the elements are in slots, none in the parts `zs`. -/
noncomputable def slotF (al n : Nat) (zs : List (Nat × Nat)) (K : List EntS) : Bool :=
  K.all fun e => Nat.ble 32 e.b && Nat.blt e.k 4 && Nat.ble (Nat.add al (Nat.mul 32 (Nat.sub (Nat.add e.b n) 32))) (2 ^ 20) &&
    zs.all fun z => Nat.ble (Nat.add al (Nat.mul 32 (Nat.sub (Nat.add e.b n) 32))) z.1 ||
      Nat.ble (Nat.add z.1 z.2) (Nat.add al (Nat.mul 32 (Nat.sub e.b 32)))

theorem slotF_ok {al n : Nat} {zs : List (Nat × Nat)} {K : List EntS} (h : slotF al n zs K = true) : ∀ a ∈ K, Slot al n zs a.ent := by
  intro a ha
  have h := List.all_eq_true.1 h a ha
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true] at h
  exact ⟨h.1.1.1, h.1.2, h.2, h.1.1.2⟩

/-- Whether `n` vectors at byte `a` are places of the working space. -/
noncomputable def adrF (P : Par) (n a : Nat) : Bool := Nat.beq (Nat.mod a 32) P.al && Nat.ble (Nat.add a (Nat.mul 32 n)) P.win

theorem adrF_ok {P : Par} {n a : Nat} (h : adrF P n a = true) : a % 32 = P.al ∧ a + 32 * n ≤ P.win := by
  rw [adrF, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h; exact h

/-- The checks of a product through slots, of the elements `K`, and `k` of those it gives: its factors are in the slots at `a` and `b`
(or the registers from 0 and `y`, where `a` is 0), `YA` and `YB` units above and `Yl` below, and the others in slots apart from
the parts `zs` and the result's slot at `o`, where the result is, `Yo` units above (in the registers from 0, where `o` is 0). -/
noncomputable def prodF (P : Par) (n y : Nat) (YA YB Yl Yo : Int) (zs : List (Nat × Nat)) (s : Bool) (a b o : Nat) (K : List EntS)
    (k : List EntS → Bool) : Bool :=
  bif (Nat.beq a 0 || (adrF P n a && (s || adrF P n b))) &&
      (Nat.beq o 0 || (adrF P n o && P.zs.any fun z => Nat.ble z.1 o && Nat.ble (Nat.add o (Nat.mul 32 n)) (Nat.add z.1 z.2))) then
    natF (plcO 0 a) fun pa => natF (bif Nat.beq a 0 then y else Nat.add (Nat.div b 32) 32) fun pb =>
      facF (facW s pa pb YA YB Yl) K fun R => bif slotF P.al n (bif Nat.beq o 0 then zs else (o, Nat.mul 32 n) :: zs) R then
        natF (plcO 0 o) fun p => intF Yo fun Yo => k (fourW p Yo ++ R) else false
  else false

/-- The elements after a product. -/
def prodE (Yo : Int) (s : Bool) (o : Nat) (K : List EntS) : List EntS := fourW (plcO 0 o) Yo ++ K.drop (cOf s)

theorem prodF_eq {P : Par} {n y : Nat} {YA YB Yl Yo : Int} {zs : List (Nat × Nat)} {s : Bool} {a b o : Nat} {K : List EntS} {k : List EntS → Bool} :
    prodF P n y YA YB Yl Yo zs s a b o K k = (prodF P n y YA YB Yl Yo zs s a b o K (fun _ => true) && k (prodE Yo s o K)) := by
  unfold prodF
  simp only [natF_eq, intF_eq]
  rw [facF_eq, facF_eq (k := fun R => bif slotF _ _ _ R then true else false), facW_length]
  unfold prodE
  generalize facF _ _ _ = c
  generalize slotF _ _ _ _ = d
  generalize ((Nat.beq a 0 || _) && _ : Bool) = e
  cases c <;> cases d <;> cases e <;> rfl

/-- The elements after a product's loads. -/
def ldK (y : Nat) (s : Bool) (K : List EntS) : List EntS :=
  ((List.range (cOf s)).map fun i => ⟨if i < 4 then 0 else y, i % 4, (K.getD i .zero).hi, (K.getD i .zero).lo⟩) ++ K.drop (cOf s)

/-- What the checks of a product say. -/
structure ProdOk (P : Par) (n y : Nat) (YA YB Yl : Int) (zs : List (Nat × Nat)) (s : Bool) (a b o : Nat) (K : List EntS) : Prop where
  ha : a ≠ 0 → a % 32 = P.al ∧ a + 32 * n ≤ P.win
  hb : a ≠ 0 → s = false → b % 32 = P.al ∧ b + 32 * n ≤ P.win
  ho : o ≠ 0 → (o % 32 = P.al ∧ o + 32 * n ≤ P.win) ∧ ∃ z ∈ P.zs, z.1 ≤ o ∧ o + 32 * n ≤ z.1 + z.2
  len : cOf s ≤ K.length
  fac : ∀ i < cOf s, (K.getD i .zero).b = (if i < 4 then plcO 0 a else if a = 0 then y else b / 32 + 32) ∧ (K.getD i .zero).k = i % 4 ∧
    (K.getD i .zero).hi ≤ (if i < 4 then YA else YB) ∧ (K.getD i .zero).lo ≤ Yl
  slot : ∀ e ∈ K.drop (cOf s), Slot P.al n zs e.ent
  slotO : o ≠ 0 → ∀ e ∈ K.drop (cOf s), Slot P.al n [(o, 32 * n)] e.ent

theorem prodF_ok {P : Par} {n y : Nat} {YA YB Yl Yo : Int} {zs : List (Nat × Nat)} {s : Bool} {a b o : Nat} {K : List EntS}
    (h : prodF P n y YA YB Yl Yo zs s a b o K (fun _ => true) = true) : ProdOk P n y YA YB Yl zs s a b o K := by
  unfold prodF at h
  obtain ⟨h1, h2⟩ := bif_true h
  simp only [natF_eq, intF_eq] at h2
  rw [facF_eq, Bool.and_eq_true, facW_length] at h2
  obtain ⟨h2, h3⟩ := h2
  have h3 := slotF_ok (bif_true h3).1
  obtain ⟨h4, h5⟩ := facF_ok h2
  rw [facW_length] at h4 h5
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h1
  have ne {x : Nat} (hx : x ≠ 0) : Nat.beq x 0 = false := Bool.eq_false_iff.mpr fun h => hx (Nat.beq_eq.mp h)
  refine ⟨fun h => ?_, fun h hs => ?_, fun h => ?_, h4, fun i hi => ?_, fun e he => ?_, fun h e he => ?_⟩
  · exact adrF_ok (h1.1.resolve_left h).1
  · refine adrF_ok ((h1.1.resolve_left h).2.resolve_left ?_)
    rw [hs]; decide
  · obtain ⟨h6, h7⟩ := h1.2.resolve_left h
    obtain ⟨z, hz, h7⟩ := List.any_eq_true.1 h7
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h7
    exact ⟨adrF_ok h6, z, hz, h7⟩
  · have := h5 i hi
    have hb : (bif Nat.beq a 0 then y else Nat.add (Nat.div b 32) 32) = if a = 0 then y else b / 32 + 32 := by
      by_cases ha : a = 0
      · subst ha; rfl
      · rw [ne ha]; simp only [ha, ↓reduceIte]; rfl
    rw [hb] at this
    have hi : i < 8 := Nat.lt_of_lt_of_le hi (by cases s <;> decide)
    generalize (if a = 0 then y else b / 32 + 32) = pb at *
    cases s
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals exact this
    · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by have : i < 4 := ‹i < cOf true›; omega
      all_goals exact this
  · obtain ⟨a1, a2, a3, a4⟩ := h3 e he
    refine ⟨a1, a2, fun z hz => a3 z ?_, a4⟩
    cases Nat.beq o 0
    · exact List.mem_cons_of_mem _ hz
    · exact hz
  · obtain ⟨a1, a2, a3, a4⟩ := h3 e he
    refine ⟨a1, a2, fun z hz => a3 z ?_, a4⟩
    rw [ne h, List.mem_singleton.1 hz]
    exact List.mem_cons_self

/-- The factors a product's core takes, after its loads. -/
theorem ProdOk.args {P : Par} {n y : Nat} {YA YB Yl : Int} {zs : List (Nat × Nat)} {s : Bool} {a b o : Nat} {K : List EntS}
    (h : ProdOk P n y YA YB Yl zs s a b o K) : cOf s ≤ (ldK y s K).length ∧
      (∀ i < cOf s, ((ldK y s K).getD i .zero).b = (if i < 4 then 0 else y) ∧ ((ldK y s K).getD i .zero).k = i % 4 ∧
        ((ldK y s K).getD i .zero).hi ≤ (if i < 4 then YA else YB) ∧ ((ldK y s K).getD i .zero).lo ≤ Yl) ∧
      (ldK y s K).drop (cOf s) = K.drop (cOf s) := by
  have hl : ((List.range (cOf s)).map fun i => (⟨if i < 4 then 0 else y, i % 4, (K.getD i .zero).hi, (K.getD i .zero).lo⟩ : EntS)).length = cOf s := by
    rw [List.length_map, List.length_range]
  refine ⟨by rw [ldK, List.length_append, hl]; exact Nat.le_add_right _ _, fun i hi => ?_, by rw [ldK, List.drop_left' hl]⟩
  have : (ldK y s K).getD i .zero = ⟨if i < 4 then 0 else y, i % 4, (K.getD i .zero).hi, (K.getD i .zero).lo⟩ := by
    rw [ldK, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; exact hi), List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [this]
  exact ⟨rfl, rfl, (h.fac i hi).2.2⟩

/-- A product's loads. -/
theorem prod_ld {U : Nat → Nat} {P : Par} {n y : Nat} {YA YB Yl : Int} {zs : List (Nat × Nat)} {s : Bool} {a b o : Nat} {K : List EntS}
    (h : ProdOk P n y YA YB Yl zs s a b o K) {iA iB : List Instr} (hA : iA.all (safeI .r8) = true) (hB : iB.all (safeI .r9) = true)
    (cA : ldChk 0 n iA = some ()) (cB : ldChk y n iB = some ()) (hy : n ≤ y) (hy' : y + n ≤ 32) (hal : P.al < 32) (hcst : 4 ≤ P.cst.length)
    {s₁ : State} (hc : Ctx P s₁)
    {x : Nat → Fin m} (hH : HoldsW U P.al n s₁ K x) (h8 : a ≠ 0 → s₁.gpr .r8 = s₁.gpr .rdi + BitVec.ofInt 64 (a : Int))
    (h9 : a ≠ 0 → s = false → s₁.gpr .r9 = s₁.gpr .rdi + BitVec.ofInt 64 (b : Int)) :
    WP isa (.block (if a = 0 then [] else iA ++ (if s then [] else iB))) s₁ fun t =>
      Vs P s₁ t ∧ Kp s₁ t ∧ HoldsW U P.al n t (ldK y s K) x := by
  have hfin : ∀ t, Vs { P with zs := [] } s₁ t → (∀ i < cOf s, ∀ j < n,
      pl P.al t ((if i < 4 then 0 else y) + j) (i % 4) = pl P.al s₁ ((K.getD i .zero).b + j) (K.getD i .zero).k) → HoldsW U P.al n t (ldK y s K) x := by
    intro t hv hp
    refine HoldsW.append.2 ⟨fun i hi => ?_, ?_⟩
    · rw [List.length_map, List.length_range] at hi
      have e : ((List.range (cOf s)).map fun i => (⟨if i < 4 then 0 else y, i % 4, (K.getD i .zero).hi, (K.getD i .zero).lo⟩ : EntS)).getD i .zero =
          ⟨if i < 4 then 0 else y, i % 4, (K.getD i .zero).hi, (K.getD i .zero).lo⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
      rw [e]
      exact hdW_mv (hp i hi) (Int.le_refl _) (Int.le_refl _) (hH i (Nat.lt_of_lt_of_le hi h.len))
    · rw [List.length_map, List.length_range]
      exact (hH.drop h.len).keep (zs := []) hv fun e he => ⟨(h.slot e he).b, (h.slot e he).e, fun _ hz => absurd hz List.not_mem_nil, (h.slot e he).k⟩
  have toP : ∀ {u v : State}, Vs { P with zs := [] } u v → Vs P u v := fun h => ⟨h.eq, h.mem.mono fun _ hw => absurd hw List.not_mem_nil⟩
  have four : ∀ i < cOf s, ¬ i < 4 → s = false := by
    intro i hi h4; cases s
    · rfl
    · exact absurd hi h4
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    refine WP.block_nil ⟨Vs.refl _ _, Kp.refl _, hfin _ (Vs.refl _ _) fun i hi j _ => ?_⟩
    obtain ⟨h1, h2, _⟩ := h.fac i hi
    rw [h1, h2, ha]
    simp only [↓reduceIte]
    rfl
  simp only [ha, ↓reduceIte]
  have pa : plcO 0 a = a / 32 + 32 := by
    unfold plcO; rw [show Nat.beq a 0 = false from Bool.eq_false_iff.mpr fun h => ha (Nat.beq_eq.mp h)]; rfl
  obtain ⟨a1, a2⟩ := h.ha ha
  rw [WP.block_append_iff]
  refine WP.mono (ld_mv hA cA hc hal a1 a2 (by omega) (by rw [h8 ha, BitVec.ofInt_natCast])) fun t ⟨kp, hv, hk, hl⟩ => ?_
  cases s
  · obtain ⟨b1, b2⟩ := h.hb ha rfl
    have hct : Ctx P t := hc.vs hcst (toP hv)
    refine WP.mono (ld_mv hB cB hct hal b1 b2 hy' (by rw [kp.1, h9 ha rfl, BitVec.ofInt_natCast])) fun t' ⟨kp', hv', hk', hl'⟩ => ?_
    refine ⟨toP (hv.trans hv'), kp.trans kp', hfin _ (hv.trans hv') fun i hi j hj => ?_⟩
    obtain ⟨h1, h2, _⟩ := h.fac i hi
    rw [h1, h2]
    have h4 : i % 4 < 4 := Nat.mod_lt _ (by decide)
    by_cases hi4 : i < 4
    · simp only [hi4, ↓reduceIte, pa]
      rw [hk' (0 + j) (by omega) (.inl (by omega)) _ h4]
      exact hl j hj _ h4
    · simp only [hi4, ha, ↓reduceIte]
      rw [hl' j hj _ h4]
      exact pl_keep (by rw [hv.gpr]) hv.mem (by omega) h4 (by have := hc.small; omega) fun _ hz => absurd hz List.not_mem_nil
  · refine WP.block_nil ⟨toP hv, kp, hfin _ hv fun i hi j hj => ?_⟩
    obtain ⟨h1, h2, _⟩ := h.fac i hi
    rw [h1, h2]
    have hi4 : i < 4 := hi
    simp only [hi4, ↓reduceIte, pa]
    rw [Nat.zero_add, ← Nat.zero_add j]
    have := hl j hj (i % 4) (Nat.mod_lt _ (by decide))
    rw [Nat.zero_add] at this ⊢
    exact this

/-- A product's store, of the four elements at place 0. -/
theorem prod_st {U : Nat → Nat} {P : Par} {n y : Nat} {YA YB Yl Yo : Int} {zs : List (Nat × Nat)} {s : Bool} {a b o : Nat} {K : List EntS}
    (h : ProdOk P n y YA YB Yl zs s a b o K) {iS : List Instr} (hS : iS.all (safeI .rdx) = true) (cS : stChk n iS = some ()) (hn : n ≤ 32)
    (hal : P.al < 32) {s₂ : State} (hc : Ctx P s₂) {x : Nat → Fin m} (hH : HoldsW U P.al n s₂ (fourW 0 Yo ++ K.drop (cOf s)) x)
    (hd : o ≠ 0 → s₂.gpr .rdx = s₂.gpr .rdi + BitVec.ofInt 64 (o : Int)) :
    WP isa (.block (if o = 0 then [] else iS)) s₂ fun t => Vs P s₂ t ∧ Kp s₂ t ∧ HoldsW U P.al n t (prodE Yo s o K) x := by
  by_cases ho : o = 0
  · simp only [ho, ↓reduceIte]
    exact WP.block_nil ⟨Vs.refl _ _, Kp.refl _, hH⟩
  simp only [ho, ↓reduceIte]
  obtain ⟨⟨o1, o2⟩, hz⟩ := h.ho ho
  have po : plcO 0 o = o / 32 + 32 := by
    unfold plcO; rw [show Nat.beq o 0 = false from Bool.eq_false_iff.mpr fun h => ho (Nat.beq_eq.mp h)]; rfl
  refine WP.mono (st_mv hS cS hc hal o1 o2 hn (by rw [hd ho, BitVec.ofInt_natCast])) fun t ⟨kp, hv, hl⟩ => ⟨⟨hv.eq, ?_⟩, kp, ?_⟩
  · exact Unch.cover hv.mem fun w hw => by rw [List.mem_singleton.1 hw]; exact hz
  · obtain ⟨h1, h2⟩ := HoldsW.append.1 hH
    refine HoldsW.append.2 ⟨fun i hi => ?_, h2.keep hv (h.slotO ho)⟩
    have H := h1 i hi
    have hi : i < 4 := hi
    have key : ∀ k < 4, ∀ j < n, pl P.al t (o / 32 + 32 + j) k = pl P.al s₂ (0 + j) k := fun k hk j hj => by
      rw [Nat.zero_add]; exact hl j hj k hk
    rw [po, fourW_getD _ _ hi]
    rw [fourW_getD _ _ hi] at H
    exact hdW_mv (a := ⟨0, i, Yo, 0⟩) (e := ⟨o / 32 + 32, i, Yo, 0⟩) (key i hi) (Int.le_refl _) (Int.le_refl _) H

end

end VG.Proof.Fe48.X86_64
