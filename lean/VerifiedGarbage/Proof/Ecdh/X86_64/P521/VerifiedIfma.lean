module

import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Spec.Ecdh.P521
public import VerifiedGarbage.Proof.Ecdh.X86_64.Main
public import VerifiedGarbage.Impl.Ecdh.P521.X86_64.Ifma
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Ecdh.X86_64.P521.Contract
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.Weierstrass.JacMadd
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Win
import VerifiedGarbage.Proof.Fe48.X86_64.P521WinAvx2
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdh.X86_64.P521.LitIfma
import VerifiedGarbage.Proof.Ecdh.X86_64.P521.Verified
import VerifiedGarbage.Proof.Weierstrass.X86_64.MxcsrInline
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdh.X86_64.P521.LitIfma
meta import VerifiedGarbage.Proof.Ecdh.X86_64.P521.Contract
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Main
meta import VerifiedGarbage.Spec.Ecdh.P521

@[expose] public section

namespace VG.Proof.Ecdh.X86_64.P521

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P521
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.Fe48.X86_64.P521 (Fr MP InvOk tabW KIn tm Cv)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

variable {A : Impl.Fe48.X86_64.Vec}

/-- The state the proof runs from: `vg_ecdh_p521`'s working space as 8 KiB, which the exchange uses, and as
16 KiB, which the window method's table extends into. -/
abbrev nw (s : State) : State :=
  s.withRegions s.rd [⟨s.gpr .rdi, 66⟩, ⟨s.gpr .rcx, 8192⟩, ⟨s.gpr .rcx, 16384⟩]

/-- `p521xi` is `p521x` but for `invIfma`. -/
theorem p521xi_ok (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) : CfgOk p521xi where
  n0 := by decide
  n10 := by decide
  onG := Proof.P521.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  minv_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  n_len := by decide +kernel
  n_bits := by decide +kernel
  nbits_le := by decide
  mask _ := ⟨by decide, by decide⟩
  sh := by
    rw [show p521xi.sh = 7 by unfold Cfg.sh; rw [show p521xi.C = p521.C from rfl]; exact p521_sh]
    decide
  comb d h := by cases h; exact ⟨by decide, by decide, by decide, by decide +kernel, by decide⟩
  inv _ := ⟨by decide, ((p521x_ok hI).inv (by decide)).2.1, InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  inv_n _ := ⟨((p521x_ok hI).inv_n (by decide)).1, InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  invI _ := ⟨Or.inr ⟨rfl, by decide +kernel, (Nat.log2_lt (by decide +kernel)).2 (by decide +kernel)⟩,
    Or.inr ⟨rfl, by decide +kernel, (Nat.log2_lt (by decide +kernel)).2 (by decide +kernel)⟩, @hII _ _ (by
    show IsPrime Spec.P521.curve.p
    rw [show Spec.P521.curve.p =
      6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151
      by decide +kernel]
    exact Proof.P521.prime_6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151),
    @hII _ p521xi.C.n_ne_zero Proof.P521.n_prime⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ _ => by unfold AM3; decide +kernel
  am3 := by unfold AM3; decide +kernel
  even _ h := absurd h (by decide)

theorem preX_of {s : State} (h : ecdhX86_64W.pre s) : EPreX p521xi [16384] (nw s) := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, -, -, h10, h11⟩ := h
  have hs : Region.Sub ⟨s.gpr .rcx, 8192⟩ ⟨s.gpr .rcx, 16384⟩ := Region.sub_prefix (by decide)
  exact ⟨h1, rfl, h3.sub_right hs, h6.sub_right hs, h7.sub_right hs, h10,
    show (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64 by omega,
    fun z hz => by rw [List.mem_singleton.mp hz]; exact h11⟩

theorem post_of_x {s s' : State} (h : EPost p521xi s s') : ecdhX86_64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhX86_64]
  revert h
  generalize hq : ex s.mem (s.gpr .rsi) (s.gpr .rdx) = q
  rw [show Spec.Ecdh.exchange p521xi.C (dk p521xi s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .rdx) (1 + 2 * p521xi.C.len)) = ex s.mem (s.gpr .rsi) (s.gpr .rdx) from rfl, hq]
  rcases q with _ | z <;> exact id

theorem mp : MP p521xi.MP' := ⟨rfl, rfl, rfl⟩

theorem n9 : p521xi.n = 9 := rfl
theorem cp : p521xi.C.p = p := rfl

/-! Between the configuration's numbers and P-521's, without evaluating them. -/

theorem one9 {n m x : Nat} (hn : n = 9) (hm : m = p) : x = 2 ^ (64 * n) % m ↔ x = 2 ^ (64 * 9) % p := by
  subst hn hm; exact Iff.rfl

theorem pow9 {n m : Nat} [NeZero m] (hn : n = 9) (hm : m = p) {a b : Nat} (h : toM m (2 ^ (64 * n)) a = toM m (2 ^ (64 * n)) b ^ (m - 2)) :
    toM p (2 ^ (64 * 9)) a = toM p (2 ^ (64 * 9)) b ^ (p - 2) := by
  subst hn hm; exact h

theorem lt9 {n x : Nat} (hn : n = 9) (h : x < 2 ^ (64 * n)) : x < 2 ^ (64 * 9) := by
  subst hn; exact h

/-- The power, as the window method takes it. -/
theorem invOk (hI : Weierstrass.X86_64.InvSounds) (base : Addr) : InvOk p521x.MP' p521x.pPow base := by
  intro s hs hM hB hO
  refine WP.mono (pPow_ok (c := p521x) (p521x_ok hI).toBaseCfgOk hs hM hB) fun t ⟨k, U, l, v⟩ => ?_
  exact ⟨k, U.cover (by decide), l, pow9 (show p521x.n = 9 from rfl) (show p521x.C.p = p from rfl) v⟩

/-- The power with the IFMA inversion (`p521xi`), as the window method takes it. -/
theorem invOkI (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (base : Addr) : InvOk p521xi.MP' p521xi.pPow base := by
  intro s hs hM hB hO
  refine WP.mono (pPow_ok (c := p521xi) (p521xi_ok hI hII).toBaseCfgOk hs hM hB) fun t ⟨k, U, l, v⟩ => ?_
  exact ⟨k, U.cover (by decide), l, pow9 n9 cp v⟩

/-- What the multiplication writes. -/
def mW : List (Nat × Nat) := (2296, 72) :: tabW 15

/-- The scalar, as an odd number: itself, or `n` less it. -/
theorem odd_ok (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) {base : Addr} {s : State} (hs : Scr s base 8192) {k : Nat} (hk : sv p521xi base s K = k) (hk8 : k < 2 ^ (8 * p521xi.C.len)) :
    WP isa (.block (Impl.Ecdh.X86_64.Cfg.maskK p521xi ++ oddScalar 9 p521xi.C.n (p521xi.sl K) Impl.Fe48.X86_64.P521.S1)) s fun t =>
      Scr t base 8192 ∧ KeepRegs [.rax, .rcx, .rdx, .r8] s t ∧ Unch base [(2296, 72), (1704, 72)] s.mem t.mem ∧
        (k < p521xi.C.n → wordsVal t.mem base 2296 9 = OddWin.oddK p521xi.C.n k) := by
  rw [WP.block_append_iff]
  refine WP.mono (maskK_ok (p521xi_ok hI hII).toBaseCfgOk hs (by rw [hk]; exact hk8)) fun a ⟨sa, ka, ea, Ua⟩ => ?_
  refine WP.mono (oddScalar_ok sa (n := 9) (nv := p521xi.C.n) (k := p521xi.sl K) (t := 1704) (by decide) (by decide) (by decide) (by decide) (lt9 n9 (p521xi_ok hI hII).n_lt)) fun t ⟨⟨tv, l, e, et⟩, kt, Ut⟩ => ?_
  refine ⟨sa.of_keepRegs kt (by decide), (ka.mono (by decide)).trans kt, (Ua.trans Ut).cover (by decide), fun hn => ?_⟩
  have e1 : wordsVal a.mem base (p521xi.sl K) 9 = k := by
    refine ea.trans ?_
    rw [hk]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (p521xi_ok hI hII).n_bits)
  rw [e1] at e et
  refine et.trans ?_
  unfold OddWin.oddK
  split
  · rfl
  · omega

/-- `R`'s `y` negated for an even scalar. -/
theorem fix_ok (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) {base : Addr} {s : State} (hs : Scr s base 8192) {g : Reg → BitVec 64} (F : Fixed p521xi base g s.mem)
    (hy : wordsVal s.mem base 1144 9 < p) {b : Bool} (hb : s.mem (off base 3304) = if b then 1 else 0) :
    WP isa (.block (Impl.Ecdh.X86_64.Cfg.fixSign p521xi)) s fun t => Scr t base 8192 ∧ KeepRegs (clob 9) s t ∧ Unch base [(2224, 72), (4024, 72), (1144, 72)] s.mem t.mem ∧
      wordsVal t.mem base 1144 9 = if b then wordsVal s.mem base 1144 9 else (0 + p - wordsVal s.mem base 1144 9) % p := by
  have hM := modP_of (p521xi_ok hI hII).toBaseCfgOk F.mp
  have hz : wordsVal s.mem base (p521xi.sl ZERO) 9 = 0 := F.zero
  simp only [Impl.Ecdh.X86_64.Cfg.fixSign, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (sub_ok hs hM (o := p521xi.sl PT) (a := p521xi.sl ZERO) (b := p521xi.sl RY) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine lt_of_eq_of_lt hz ?_; exact Nat.lt_trans Nat.zero_lt_one Fe48.X86_64.P521.one_lt_p) hy) fun a ⟨ka, ea⟩ => ?_
  have sa := ka.scr hs
  have Ua : Unch base [(2224, 72), (4024, 72)] s.mem a.mem := ka.unch
  rw [WP.block_append_iff]
  refine WP.mono (byteMask_ok sa (x := bitsAt p521xi.n 0) (b := b) (by decide) ((Ua.byte (by decide) (by decide)).trans hb)) fun c ⟨c1, kc⟩ => ?_
  have sc := sa.of_keeps kc (by decide)
  refine WP.mono (sel_ok (!b) 9 sc c1 (o := p521xi.sl RY) (a := p521xi.sl RY) (b := p521xi.sl PT) (by decide) (by decide) (by decide) (by decide) (by decide)) fun t ⟨et, kt, Ot⟩ => ?_
  refine ⟨sc.of_keepRegs kt (by decide), ?_, (Ua.trans (by rw [← kc.2.1]; exact Ot.unch)).cover (by decide), ?_⟩
  · exact (⟨ka.gpr, ka.rd, ka.wr⟩ : KeepRegs (clob 9) s a).trans (((Keeps.regs kc).mono (by decide)).trans (kt.mono (by decide)))
  · refine et.trans ?_
    rw [kc.2.1]
    have e1 : wordsVal a.mem base (p521xi.sl RY) 9 = wordsVal s.mem base 1144 9 := Ua.wordsVal (by decide) (by decide)
    have e2 : wordsVal a.mem base (p521xi.sl PT) 9 = (0 + p - wordsVal s.mem base 1144 9) % p :=
      ea.trans (congrArg (fun z => (z + p - wordsVal s.mem base 1144 9) % p) hz)
    rw [e1, e2]
    cases b <;> rfl

theorem tmv9 {C : Curve} {n : Nat} {base : Addr} {s t : State} {x : Nat} (h : wordsVal t.mem base x n = wordsVal s.mem base x n) :
    tmv C n base t x = tmv C n base s x := by
  show toM _ _ _ = toM _ _ _; rw [h]

theorem tm9 {n : Nat} (hn : n = 9) {base : Addr} {s : State} {x : Nat} : tmv Cv n base s x = tm base s.mem x := by
  subst hn; rfl

theorem tm_eq {base : Addr} {m m' : Mem} {x : Nat} (h : wordsVal m' base x 9 = wordsVal m base x 9) : tm base m' x = tm base m x := by
  unfold tm; rw [h]

/-- A point whose `Z` is one. -/
theorem of_one {C : Curve} {X Y Z : Fe C} {P : Point C} (h : Rep C X Y Z P) (hz : Z = 1) (h1 : (1 : Fe C) ≠ 0) : InvJ C X Y 1 P ∧ P ≠ .infinity := by
  subst hz
  refine ⟨InvJ.of_rep01 h (Or.inl rfl), fun e => ?_⟩
  subst e
  exact h1 h.2.2

theorem tm_one {C : Curve} (hp : C.p % 2 = 1) {n : Nat} {base : Addr} {s : State} {x : Nat} (h : wordsVal s.mem base x n = 2 ^ (64 * n) % C.p) :
    tmv C n base s x = 1 := by
  show toM _ _ _ = _
  rw [h]; exact toM_one (unitMod_pow_two hp _)

/-- The sign `fixSign` gives `R` turns the odd scalar's multiple into the scalar's. -/
theorem rep_fix {C : Curve} (hC : Law C) (hK : KilledByN C) {n : Nat} {base : Addr} {b d : State} {x y z k : Nat} {P : Point C} (hP : onCurve C P = true)
    (hx : wordsVal d.mem base x n = wordsVal b.mem base x n) (hz : wordsVal d.mem base z n = wordsVal b.mem base z n)
    (hy : wordsVal d.mem base y n = if k.testBit 0 then wordsVal b.mem base y n else (0 + C.p - wordsVal b.mem base y n) % C.p)
    (hl : wordsVal b.mem base y n < C.p) (h1 : 1 ≤ k) (hn : k < C.n)
    (hq : Rep C (tmv C n base b x) (tmv C n base b y) (tmv C n base b z) (mul (OddWin.oddK C.n k) P)) :
    Rep C (tmv C n base d x) (tmv C n base d y) (tmv C n base d z) (mul k P) := by
  rw [OddWin.mul_oddK hC hP (hK P hP) h1 (Nat.le_of_lt hn)] at hq
  rw [tmv9 hx, tmv9 hz]
  show Rep _ _ (toM _ _ _) _ _
  rw [hy, Nat.testBit_zero]
  by_cases hk2 : k % 2 = 1
  · simp only [hk2, decide_true, ↓reduceIte] at hq ⊢
    exact hq
  · simp only [hk2, decide_false, Bool.false_eq_true, ↓reduceIte] at hq ⊢
    rw [toM_sub (by omega), toM_zero]
    have := hq.negY
    rw [negPt_negPt] at this
    rw [show (0 : Fe C) - toM C.p (2 ^ (64 * n)) (wordsVal b.mem base y n) = -toM C.p (2 ^ (64 * n)) (wordsVal b.mem base y n) by grind]
    exact this

theorem pow_tm {C : Curve} {n : Nat} {base : Addr} {c d : State} {x z : Nat} (hz : wordsVal d.mem base z n = wordsVal c.mem base z n)
    (h : toM C.p (2 ^ (64 * n)) (wordsVal d.mem base x n) = toM C.p (2 ^ (64 * n)) (wordsVal c.mem base z n) ^ (C.p - 2)) :
    toM C.p (2 ^ (64 * n)) (wordsVal d.mem base x n) = tmv C n base d z ^ (C.p - 2) := by
  rw [tmv9 hz]; exact h

/-- The window method, with either instruction set. -/
theorem winP521_ok (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve) {base : Addr}
    {P : Point Cv} (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) {s : State} (hs : Scr s base 8192) (hz : Scr s base 16384)
    (hM : ModOkW p521xi.MP' 8192 p s.mem base) (hx : wordsVal s.mem base 2800 9 < p) (hy : wordsVal s.mem base 3160 9 < p)
    (hj : InvJ Cv (tm base s.mem 2800) (tm base s.mem 3160) 1 P) (hone : wordsVal s.mem base 424 9 = 2 ^ (64 * 9) % p) :
    WP isa (winP521 A (fun _ c => c) p521xi).inline s fun t => Fr base (tabW 15) s t ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (KIn (wordsVal s.mem base 2296 9) → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul (wordsVal s.mem base 2296 9) P)) := by
  have h2 : (2 : Fe Cv) ≠ 0 := by decide +kernel
  cases A
  · refine WP.mono (Fe48.X86_64.P521.vwindow_ok mp (invOkI hI hII base) hL hO (p521xi_ok hI hII).am3 h2 hP hP0 hs hz hM hx hy hj hone rfl) fun b ⟨fb, _, lb, rb⟩ => ?_
    exact ⟨fb, lb, rb⟩
  · refine WP.mono (Fe48.X86_64.P521.Avx2.vwindow_ok mp (invOkI hI hII base) hL hO (p521xi_ok hI hII).am3 h2 hP hP0 hs hz hM hx hy hj hone rfl) fun b ⟨fb, _, lb, rb⟩ => ?_
    exact ⟨⟨fb.scr, fb.keep, fb.unch.cover (by decide)⟩, lb, rb⟩

theorem mulQP521Vec_ok (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI) (hL : Law Spec.P521.curve)
    (hO : PrimeOrder Spec.P521.curve) (hK : KilledByN Spec.P521.curve) : MulOkX p521xi (mulQP521Vec A (fun _ c => c) p521xi) mW [16384] := by
  intro base s hs hZ g F hbp P hP hpx hpy hrep _ _ _ k hk hk8 ht₀ rest R h
  have hc := (p521xi_ok hI hII).toBaseCfgOk
  have h7 : p521xi.n < 10 := by decide
  have e0 : (mulQP521Vec A (fun _ c => c) p521xi).inline = .seq (.block (Impl.Ecdh.X86_64.Cfg.maskK p521xi ++ oddScalar 9 p521xi.C.n (p521xi.sl K) Impl.Fe48.X86_64.P521.S1))
      (.seq (winP521 A (fun _ c => c) p521xi).inline (.block (Impl.Ecdh.X86_64.Cfg.fixSign p521xi))) := rfl
  rw [e0]
  refine WP.seq (WP.seq (WP.mono (odd_ok hI hII hs hk hk8) fun a ⟨sa, ka, Ua, ea⟩ => ?_))
  have Fa := F.unch h7 hs.nowrap (by unfold FixedOk; decide) Ua
  have h10 : (1 : Fe Cv) ≠ 0 := by decide +kernel
  have ez : tmv Cv p521xi.n base s (p521xi.sl ONEP) = 1 := tm_one hc.p_odd F.onep
  obtain ⟨hj, hP0⟩ := of_one (C := Cv) hrep ez h10
  have ex : wordsVal a.mem base 2800 9 = wordsVal s.mem base 2800 9 := Ua.wordsVal (by decide) (by decide)
  have ey : wordsVal a.mem base 3160 9 = wordsVal s.mem base 3160 9 := Ua.wordsVal (by decide) (by decide)
  have hj' : InvJ Cv (tm base a.mem 2800) (tm base a.mem 3160) 1 P := by
    rw [tm_eq ex, tm_eq ey, ← tm9 (s := s) n9, ← tm9 (s := s) n9]; exact hj
  have za : Scr a base 16384 := ⟨sa.rdi, by rw [ka.wr]; exact (hZ _ (List.mem_singleton_self _)).wr,
    (hZ _ (List.mem_singleton_self _)).nowrap⟩
  refine WP.seq (WP.mono (winP521_ok hI hII hL hO hP hP0 sa za (modP_of hc Fa.mp)
    (by rw [ex]; exact hpx) (by rw [ey]; exact hpy) hj' ((one9 n9 cp).1 Fa.onep)) fun b ⟨fb, lb, rb⟩ => ?_)
  have Fb := Fa.unch h7 hs.nowrap (by unfold FixedOk; decide) fb.unch
  have tb : b.mem (off base 3304) = if k.testBit 0 then 1 else 0 :=
    ((fb.unch.byte (by decide) (by decide)).trans (Ua.byte (by decide) (by decide))).trans (ht₀ 0 (by decide))
  refine WP.mono (fix_ok hI hII fb.scr Fb (lb _ (by simp)) tb) fun c ⟨sc, kc, Uc, ec⟩ => ?_
  have Fc := Fb.unch h7 hs.nowrap (by unfold FixedOk; decide) Uc
  have zc : wordsVal c.mem base 1216 9 = wordsVal b.mem base 1216 9 := Uc.wordsVal (by decide) (by decide)
  have xc : wordsVal c.mem base 1072 9 = wordsVal b.mem base 1072 9 := Uc.wordsVal (by decide) (by decide)
  have rz : wordsVal c.mem base 1216 9 < p := by rw [zc]; exact lb _ (by simp)
  refine WP.seq (WP.mono (pPow_ok hc sc (modP_of hc Fc.mp) rz) fun d ⟨kd, Ud, ld, vd⟩ => h d ?_)
  have kk := ((ka.mono (by decide)).trans fb.keep).trans ((kc.mono (by decide)).trans kd)
  have xd : wordsVal d.mem base 1072 9 = wordsVal c.mem base 1072 9 := Ud.wordsVal (by decide) (by decide)
  have yd : wordsVal d.mem base 1144 9 = wordsVal c.mem base 1144 9 := Ud.wordsVal (by decide) (by decide)
  have zd : wordsVal d.mem base 1216 9 = wordsVal c.mem base 1216 9 := Ud.wordsVal (by decide) (by decide)
  refine ⟨sc.of_keepRegs kd (by decide), kk.rd, kk.wr, ((Ua.trans fb.unch).trans (Uc.trans Ud)).cover (by decide), fun h1 hn => ?_, ld, ?_, ?_⟩
  · have e := ea hn
    have q := rb (by rw [e]; exact ⟨OddWin.oddK_odd (by decide +kernel) (Nat.le_of_lt hn), (OddWin.oddK_lt h1 hn).2⟩)
    rw [e, ← tm9 (s := b) n9, ← tm9 (s := b) n9, ← tm9 (s := b) n9] at q
    exact rep_fix hL hK hP (xd.trans xc) (zd.trans zc) (yd.trans ec) (lb 1144 (by simp)) h1 hn q
  · exact pow_tm zd vd
  · exact lt_of_eq_of_lt zd rz

theorem mulW : MulW p521xi mW := ⟨by unfold FixedOk; decide, by decide, by decide⟩

/-- What the proof of `Verified` needs of an exchange's code: its calls are nested two deep (the parts that ECDH
shares with verification call the products), and inlined at every depth it is the code the proofs run. -/
structure VecCode (A : Impl.Fe48.X86_64.Vec) (code : Prog isa) : Prop where
  ok : code.InlineOkN 2 = true
  all : (code.joinCallsTo "vg_divsteps14").inlineAll = (Impl.Ecdh.X86_64.Cfg.exchangeWith p521xi (mulQP521Vec A (fun _ c => c) p521xi) true).inline
  mxcsr : code.allInstrs (fun i => !loadsMxcsr i) = true
  fp : code.allInstrs (fun i => !Taint.clobbers i .rbp) = true
  ct : ConstantTime isa ecdhX86_64W.pre ecdhX86_64W.pub code
  park : exchangeParkM (code.joinCallsTo "vg_divsteps14").inlineAll = true
  tail : exchangeTailK (code.joinCallsTo "vg_divsteps14").inlineAll = true

theorem ecdh_ct_ifma : ConstantTime isa ecdhX86_64W.pre ecdhX86_64W.pub exchangeP521Ifma := by
  refine VG.Taint.constantTime_mapBlocks (c' := exchangeErasedIfma) taintS_eraseInv
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl ?_ rfl (by taint_decide)
  intro s₁ s₂ _ _ ⟨h0, h1, h2, h3, h4⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h0

theorem vecCode_ifma : VecCode .ifma exchangeP521Ifma where
  ok := by lit_decide
  all := by kernel_rfl
  mxcsr := by lit_decide
  fp := by lit_decide
  ct := ecdh_ct_ifma
  park := by lit_decide
  tail := by lit_decide

theorem implies16 : ecdhX86_64W.Implies (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst X86_64.abi 16
    Spec.Ecdh.P521.scratchWords) :=
  impliesW.stack16_abi satW16

/-- The output is apart from the calls' return addresses. -/
theorem ecdh_patch16 (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst X86_64.abi 16 Spec.Ecdh.P521.scratchWords).pre s)
    (hp : ecdhX86_64W.post s b) : ecdhX86_64W.post s (b.patch (holeN (s.gpr .rsp) 2) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies16.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := 66)
    (by rw [hwr]; simp) (by decide)
  simpa only [ecdhX86_64W, ecdhX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

/-- The exchange's code, run from `vg_ecdh_p521`'s state, meets the contract if it meets the proof's postcondition
from the state with the working space as 8 KiB and 16 KiB (`nw`). -/
theorem ecdh_abi_ofW {code : Prog isa} {s : State}
    (h : WP isa code (nw s) fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = (nw s).gpr r) ∧ EPost p521xi (nw s) s')
    (hsp : ∀ i ∈ instrs code, Taint.clobbers i .rsp = false) (hfp : ∀ i ∈ instrs code, Taint.clobbers i .rbp = false)
    (hn : code.noCalls = true) (hm : code.allInstrs (fun i => !loadsMxcsr i) = true) (hs : ecdhX86_64W.pre s) :
    ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ ecdhX86_64W.post s s' := by
  obtain ⟨hrd, hwr, -, -, -, -, -, hro, hrs, -, -⟩ := hs
  have hc : Covers [⟨s.gpr .rdi, 66⟩, ⟨s.gpr .rcx, 8192⟩, ⟨s.gpr .rcx, 16384⟩] s.wr := by
    rw [hwr]
    refine Covers.cons (Covers.of_mem (by simp)) (Covers.cons ?_ (Covers.of_mem (by simp)))
    exact Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨⟨s.gpr .rcx, 16384⟩, by simp, 0, by simp, show 0 + 8192 ≤ 16384 by decide⟩
  obtain ⟨t, s', he, hsv, hpo⟩ := regionModel.wp_narrow (s := s) (r := s.rd)
    (w := [⟨s.gpr .rdi, 66⟩, ⟨s.gpr .rcx, 8192⟩, ⟨s.gpr .rcx, 16384⟩])
    (Q := fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s.gpr r) ∧ EPost p521xi s s') h
    ((Covers.refl _).append hc) hc (Code.noFrames_of_noCalls hn) (.inl hn) fun _ _ _ _ _ _ hp => hp
  have F := (Exec.regions he hn).2.2
  refine ⟨t, s', he, abiPreserved_of_exec hm he ⟨fun r hr => ?_, ?_⟩, post_of_x hpo⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr hfp he
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · exact hro
      · exact hrs) (by decide)

theorem ecdh_verified_vec {code : Prog isa} (h : VecCode A code) (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    Verified X86_64.target code (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst X86_64.abi 16
      Spec.Ecdh.P521.scratchWords) :=
  Verified.of_inlineAll_ct h.ok (by decide)
    (fun s hs => ecdh_abi_ofW
      (WP.same (SameRuns.of_joinCallsTo h.all) (exchangeWithK_ok (p521xi_ok hI hII).toBaseCfgOk hL (mulQP521Vec_ok hI hII hL hO hK) mulW (preX_of hs) true
        (KeepsLow.of_park (by decide) (by have k := h.all ▸ h.park; rw [exchangeWith_inline] at k; exact k)) (h.all ▸ h.tail)))
      (Code.clobbers_rsp_of_inlineOkN h.ok) (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll h.fp)) (Code.noCalls_inlineAll h.ok) (Code.allInstrs_inlineAll h.mxcsr) hs)
    h.ct implies16 (fun _ h => Sig.clearN_of_pre (d := 1) h) ecdh_patch16

/-! ## Without secret residue -/

theorem exchangeIfma_codeSp : exchangeP521Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdh_p521_ifma` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP521Ifma`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchangeIfma_scrubbed.body (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP521Ifma.body (Spec.Ecdh.P521.exchangeApi.contract X86_64.abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P521.exchangeApi)
    { code := exchangeP521Ifma
      stack := 16
      verified := ecdh_verified_vec vecCode_ifma hL hI hII hO hK
      spSafe := exchangeIfma_codeSp } .evex
      (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _ Spec.Ecdh.P521.scratchWords)

/-- `exchangeIfma_scrubbed.body` in a frame record of Go's shape. -/
theorem exchangeIfma_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP521Ifma
      (Spec.Ecdh.P521.exchangeApi.contract X86_64.abi (16 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := exchangeP521Ifma) (n := 16) (exchangeIfma_scrubbed.body hL hI hII hO hK)
    ((VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _ Spec.Ecdh.P521.scratchWords)) (exchangeIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem exchangeIfma_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP521Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdh.X86_64.Fn.exchangeP521Ifma
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdh.X86_64.Fn.exchangeP521Ifma.body
  exact X86_64.Scrub.scrubKs_spSafe exchangeIfma_codeSp

/-! ## Without BMI2 and ADX in the scalar products (`p521xNoAdx`)

The proofs above, for `p521xNoAdx`: the same code but for its scalar products. -/

namespace NoAdx

/-- `p521xNoAdx` is `p521x` but for `adx`. -/
theorem p521xNoAdx_ok (hI : Weierstrass.X86_64.InvSounds) : CfgOk p521xNoAdx where
  n0 := by decide
  n10 := by decide
  onG := Proof.P521.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  minv_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  n_len := by decide +kernel
  n_bits := by decide +kernel
  nbits_le := by decide
  mask _ := ⟨by decide, by decide⟩
  sh := by
    rw [show p521xNoAdx.sh = 7 by unfold Cfg.sh; rw [show p521xNoAdx.C = p521.C from rfl]; exact p521_sh]
    decide
  comb d h := by cases h; exact ⟨by decide, by decide, by decide, by decide +kernel, by decide⟩
  inv _ := ⟨by decide, @hI _ _ (by
    show IsPrime Spec.P521.curve.p
    rw [show Spec.P521.curve.p =
      6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151
      by decide +kernel]
    exact Proof.P521.prime_6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151),
    InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  inv_n _ := ⟨@hI _ p521xNoAdx.C.n_ne_zero Proof.P521.n_prime, InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  window_am3 := fun _ => by unfold AM3; decide +kernel
  comb_am3 := fun _ _ => by unfold AM3; decide +kernel
  am3 := by unfold AM3; decide +kernel
  even _ h := absurd h (by decide)

theorem preX_of {s : State} (h : ecdhX86_64W.pre s) : EPreX p521xNoAdx [16384] (nw s) := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, -, -, h10, h11⟩ := h
  have hs : Region.Sub ⟨s.gpr .rcx, 8192⟩ ⟨s.gpr .rcx, 16384⟩ := Region.sub_prefix (by decide)
  exact ⟨h1, rfl, h3.sub_right hs, h6.sub_right hs, h7.sub_right hs, h10,
    show (s.gpr .rcx).toNat + 8192 ≤ 2 ^ 64 by omega,
    fun z hz => by rw [List.mem_singleton.mp hz]; exact h11⟩

theorem post_of_x {s s' : State} (h : EPost p521xNoAdx s s') : ecdhX86_64.post s s' := by
  unfold EPost at h
  dsimp only [ecdhX86_64]
  revert h
  generalize hq : ex s.mem (s.gpr .rsi) (s.gpr .rdx) = q
  rw [show Spec.Ecdh.exchange p521xNoAdx.C (dk p521xNoAdx s)
      (Spec.Ecdsa.bytesAt s.mem (s.gpr .rdx) (1 + 2 * p521xNoAdx.C.len)) = ex s.mem (s.gpr .rsi) (s.gpr .rdx) from rfl, hq]
  rcases q with _ | z <;> exact id

theorem mp : MP p521xNoAdx.MP' := ⟨rfl, rfl, rfl⟩

theorem n9 : p521xNoAdx.n = 9 := rfl

theorem cp : p521xNoAdx.C.p = p := rfl

theorem invOk (hI : Weierstrass.X86_64.InvSounds) (base : Addr) : InvOk p521xNoAdx.MP' p521xNoAdx.pPow base := by
  intro s hs hM hB hO
  refine WP.mono (pPow_ok (c := p521xNoAdx) (p521xNoAdx_ok hI).toBaseCfgOk hs hM hB) fun t ⟨k, U, l, v⟩ => ?_
  exact ⟨k, U.cover (by decide), l, pow9 n9 cp v⟩

theorem odd_ok (hI : Weierstrass.X86_64.InvSounds) {base : Addr} {s : State} (hs : Scr s base 8192) {k : Nat} (hk : sv p521xNoAdx base s K = k) (hk8 : k < 2 ^ (8 * p521xNoAdx.C.len)) :
    WP isa (.block (Impl.Ecdh.X86_64.Cfg.maskK p521xNoAdx ++ oddScalar 9 p521xNoAdx.C.n (p521xNoAdx.sl K) Impl.Fe48.X86_64.P521.S1)) s fun t =>
      Scr t base 8192 ∧ KeepRegs [.rax, .rcx, .rdx, .r8] s t ∧ Unch base [(2296, 72), (1704, 72)] s.mem t.mem ∧
        (k < p521xNoAdx.C.n → wordsVal t.mem base 2296 9 = OddWin.oddK p521xNoAdx.C.n k) := by
  rw [WP.block_append_iff]
  refine WP.mono (maskK_ok (p521xNoAdx_ok hI).toBaseCfgOk hs (by rw [hk]; exact hk8)) fun a ⟨sa, ka, ea, Ua⟩ => ?_
  refine WP.mono (oddScalar_ok sa (n := 9) (nv := p521xNoAdx.C.n) (k := p521xNoAdx.sl K) (t := 1704) (by decide) (by decide) (by decide) (by decide) (lt9 n9 (p521xNoAdx_ok hI).n_lt)) fun t ⟨⟨tv, l, e, et⟩, kt, Ut⟩ => ?_
  refine ⟨sa.of_keepRegs kt (by decide), (ka.mono (by decide)).trans kt, (Ua.trans Ut).cover (by decide), fun hn => ?_⟩
  have e1 : wordsVal a.mem base (p521xNoAdx.sl K) 9 = k := by
    refine ea.trans ?_
    rw [hk]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (p521xNoAdx_ok hI).n_bits)
  rw [e1] at e et
  refine et.trans ?_
  unfold OddWin.oddK
  split
  · rfl
  · omega

theorem fix_ok (hI : Weierstrass.X86_64.InvSounds) {base : Addr} {s : State} (hs : Scr s base 8192) {g : Reg → BitVec 64} (F : Fixed p521xNoAdx base g s.mem)
    (hy : wordsVal s.mem base 1144 9 < p) {b : Bool} (hb : s.mem (off base 3304) = if b then 1 else 0) :
    WP isa (.block (Impl.Ecdh.X86_64.Cfg.fixSign p521xNoAdx)) s fun t => Scr t base 8192 ∧ KeepRegs (clob 9) s t ∧ Unch base [(2224, 72), (4024, 72), (1144, 72)] s.mem t.mem ∧
      wordsVal t.mem base 1144 9 = if b then wordsVal s.mem base 1144 9 else (0 + p - wordsVal s.mem base 1144 9) % p := by
  have hM := modP_of (p521xNoAdx_ok hI).toBaseCfgOk F.mp
  have hz : wordsVal s.mem base (p521xNoAdx.sl ZERO) 9 = 0 := F.zero
  simp only [Impl.Ecdh.X86_64.Cfg.fixSign, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (sub_ok hs hM (o := p521xNoAdx.sl PT) (a := p521xNoAdx.sl ZERO) (b := p521xNoAdx.sl RY) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by refine lt_of_eq_of_lt hz ?_; exact Nat.lt_trans Nat.zero_lt_one Fe48.X86_64.P521.one_lt_p) hy) fun a ⟨ka, ea⟩ => ?_
  have sa := ka.scr hs
  have Ua : Unch base [(2224, 72), (4024, 72)] s.mem a.mem := ka.unch
  rw [WP.block_append_iff]
  refine WP.mono (byteMask_ok sa (x := bitsAt p521xNoAdx.n 0) (b := b) (by decide) ((Ua.byte (by decide) (by decide)).trans hb)) fun c ⟨c1, kc⟩ => ?_
  have sc := sa.of_keeps kc (by decide)
  refine WP.mono (sel_ok (!b) 9 sc c1 (o := p521xNoAdx.sl RY) (a := p521xNoAdx.sl RY) (b := p521xNoAdx.sl PT) (by decide) (by decide) (by decide) (by decide) (by decide)) fun t ⟨et, kt, Ot⟩ => ?_
  refine ⟨sc.of_keepRegs kt (by decide), ?_, (Ua.trans (by rw [← kc.2.1]; exact Ot.unch)).cover (by decide), ?_⟩
  · exact (⟨ka.gpr, ka.rd, ka.wr⟩ : KeepRegs (clob 9) s a).trans (((Keeps.regs kc).mono (by decide)).trans (kt.mono (by decide)))
  · refine et.trans ?_
    rw [kc.2.1]
    have e1 : wordsVal a.mem base (p521xNoAdx.sl RY) 9 = wordsVal s.mem base 1144 9 := Ua.wordsVal (by decide) (by decide)
    have e2 : wordsVal a.mem base (p521xNoAdx.sl PT) 9 = (0 + p - wordsVal s.mem base 1144 9) % p :=
      ea.trans (congrArg (fun z => (z + p - wordsVal s.mem base 1144 9) % p) hz)
    rw [e1, e2]
    cases b <;> rfl

theorem winP521_ok (hI : Weierstrass.X86_64.InvSounds) (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve) {base : Addr}
    {P : Point Cv} (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) {s : State} (hs : Scr s base 8192) (hz : Scr s base 16384)
    (hM : ModOkW p521xNoAdx.MP' 8192 p s.mem base) (hx : wordsVal s.mem base 2800 9 < p) (hy : wordsVal s.mem base 3160 9 < p)
    (hj : InvJ Cv (tm base s.mem 2800) (tm base s.mem 3160) 1 P) (hone : wordsVal s.mem base 424 9 = 2 ^ (64 * 9) % p) :
    WP isa (winP521 A (fun _ c => c) p521xNoAdx).inline s fun t => Fr base (tabW 15) s t ∧ (∀ a ∈ [1072, 1144, 1216], wordsVal t.mem base a 9 < p) ∧
      (KIn (wordsVal s.mem base 2296 9) → Rep Cv (tm base t.mem 1072) (tm base t.mem 1144) (tm base t.mem 1216) (mul (wordsVal s.mem base 2296 9) P)) := by
  have h2 : (2 : Fe Cv) ≠ 0 := by decide +kernel
  cases A
  · refine WP.mono (Fe48.X86_64.P521.vwindow_ok mp (invOk hI base) hL hO (p521xNoAdx_ok hI).am3 h2 hP hP0 hs hz hM hx hy hj hone rfl) fun b ⟨fb, _, lb, rb⟩ => ?_
    exact ⟨fb, lb, rb⟩
  · refine WP.mono (Fe48.X86_64.P521.Avx2.vwindow_ok mp (invOk hI base) hL hO (p521xNoAdx_ok hI).am3 h2 hP hP0 hs hz hM hx hy hj hone rfl) fun b ⟨fb, _, lb, rb⟩ => ?_
    exact ⟨⟨fb.scr, fb.keep, fb.unch.cover (by decide)⟩, lb, rb⟩

theorem mulQP521Vec_ok (hI : Weierstrass.X86_64.InvSounds) (hL : Law Spec.P521.curve)
    (hO : PrimeOrder Spec.P521.curve) (hK : KilledByN Spec.P521.curve) : MulOkX p521xNoAdx (mulQP521Vec A (fun _ c => c) p521xNoAdx) mW [16384] := by
  intro base s hs hZ g F hbp P hP hpx hpy hrep _ _ _ k hk hk8 ht₀ rest R h
  have hc := (p521xNoAdx_ok hI).toBaseCfgOk
  have h7 : p521xNoAdx.n < 10 := by decide
  have e0 : (mulQP521Vec A (fun _ c => c) p521xNoAdx).inline = .seq (.block (Impl.Ecdh.X86_64.Cfg.maskK p521xNoAdx ++ oddScalar 9 p521xNoAdx.C.n (p521xNoAdx.sl K) Impl.Fe48.X86_64.P521.S1))
      (.seq (winP521 A (fun _ c => c) p521xNoAdx).inline (.block (Impl.Ecdh.X86_64.Cfg.fixSign p521xNoAdx))) := rfl
  rw [e0]
  refine WP.seq (WP.seq (WP.mono (odd_ok hI hs hk hk8) fun a ⟨sa, ka, Ua, ea⟩ => ?_))
  have Fa := F.unch h7 hs.nowrap (by unfold FixedOk; decide) Ua
  have h10 : (1 : Fe Cv) ≠ 0 := by decide +kernel
  have ez : tmv Cv p521xNoAdx.n base s (p521xNoAdx.sl ONEP) = 1 := tm_one hc.p_odd F.onep
  obtain ⟨hj, hP0⟩ := of_one (C := Cv) hrep ez h10
  have ex : wordsVal a.mem base 2800 9 = wordsVal s.mem base 2800 9 := Ua.wordsVal (by decide) (by decide)
  have ey : wordsVal a.mem base 3160 9 = wordsVal s.mem base 3160 9 := Ua.wordsVal (by decide) (by decide)
  have hj' : InvJ Cv (tm base a.mem 2800) (tm base a.mem 3160) 1 P := by
    rw [tm_eq ex, tm_eq ey, ← tm9 (s := s) n9, ← tm9 (s := s) n9]; exact hj
  have za : Scr a base 16384 := ⟨sa.rdi, by rw [ka.wr]; exact (hZ _ (List.mem_singleton_self _)).wr,
    (hZ _ (List.mem_singleton_self _)).nowrap⟩
  refine WP.seq (WP.mono (winP521_ok hI hL hO hP hP0 sa za (modP_of hc Fa.mp)
    (by rw [ex]; exact hpx) (by rw [ey]; exact hpy) hj' ((one9 n9 cp).1 Fa.onep)) fun b ⟨fb, lb, rb⟩ => ?_)
  have Fb := Fa.unch h7 hs.nowrap (by unfold FixedOk; decide) fb.unch
  have tb : b.mem (off base 3304) = if k.testBit 0 then 1 else 0 :=
    ((fb.unch.byte (by decide) (by decide)).trans (Ua.byte (by decide) (by decide))).trans (ht₀ 0 (by decide))
  refine WP.mono (fix_ok hI fb.scr Fb (lb _ (by simp)) tb) fun c ⟨sc, kc, Uc, ec⟩ => ?_
  have Fc := Fb.unch h7 hs.nowrap (by unfold FixedOk; decide) Uc
  have zc : wordsVal c.mem base 1216 9 = wordsVal b.mem base 1216 9 := Uc.wordsVal (by decide) (by decide)
  have xc : wordsVal c.mem base 1072 9 = wordsVal b.mem base 1072 9 := Uc.wordsVal (by decide) (by decide)
  have rz : wordsVal c.mem base 1216 9 < p := by rw [zc]; exact lb _ (by simp)
  refine WP.seq (WP.mono (pPow_ok hc sc (modP_of hc Fc.mp) rz) fun d ⟨kd, Ud, ld, vd⟩ => h d ?_)
  have kk := ((ka.mono (by decide)).trans fb.keep).trans ((kc.mono (by decide)).trans kd)
  have xd : wordsVal d.mem base 1072 9 = wordsVal c.mem base 1072 9 := Ud.wordsVal (by decide) (by decide)
  have yd : wordsVal d.mem base 1144 9 = wordsVal c.mem base 1144 9 := Ud.wordsVal (by decide) (by decide)
  have zd : wordsVal d.mem base 1216 9 = wordsVal c.mem base 1216 9 := Ud.wordsVal (by decide) (by decide)
  refine ⟨sc.of_keepRegs kd (by decide), kk.rd, kk.wr, ((Ua.trans fb.unch).trans (Uc.trans Ud)).cover (by decide), fun h1 hn => ?_, ld, ?_, ?_⟩
  · have e := ea hn
    have q := rb (by rw [e]; exact ⟨OddWin.oddK_odd (by decide +kernel) (Nat.le_of_lt hn), (OddWin.oddK_lt h1 hn).2⟩)
    rw [e, ← tm9 (s := b) n9, ← tm9 (s := b) n9, ← tm9 (s := b) n9] at q
    exact rep_fix hL hK hP (xd.trans xc) (zd.trans zc) (yd.trans ec) (lb 1144 (by simp)) h1 hn q
  · exact pow_tm zd vd
  · exact lt_of_eq_of_lt zd rz

theorem mulW : MulW p521xNoAdx mW := ⟨by unfold FixedOk; decide, by decide, by decide⟩

structure VecCode (A : Impl.Fe48.X86_64.Vec) (code : Prog isa) : Prop where
  ok : code.InlineOkN 2 = true
  all : (code.joinCallsTo "vg_divsteps14").inlineAll = (Impl.Ecdh.X86_64.Cfg.exchangeWith p521xNoAdx (mulQP521Vec A (fun _ c => c) p521xNoAdx) true).inline
  mxcsr : code.allInstrs (fun i => !loadsMxcsr i) = true
  fp : code.allInstrs (fun i => !Taint.clobbers i .rbp) = true
  ct : ConstantTime isa ecdhX86_64W.pre ecdhX86_64W.pub code
  park : exchangeParkM (code.joinCallsTo "vg_divsteps14").inlineAll = true
  tail : exchangeTailK (code.joinCallsTo "vg_divsteps14").inlineAll = true

theorem ecdh_abi_ofW {code : Prog isa} {s : State}
    (h : WP isa code (nw s) fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = (nw s).gpr r) ∧ EPost p521xNoAdx (nw s) s')
    (hsp : ∀ i ∈ instrs code, Taint.clobbers i .rsp = false) (hfp : ∀ i ∈ instrs code, Taint.clobbers i .rbp = false)
    (hn : code.noCalls = true) (hm : code.allInstrs (fun i => !loadsMxcsr i) = true) (hs : ecdhX86_64W.pre s) :
    ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ ecdhX86_64W.post s s' := by
  obtain ⟨hrd, hwr, -, -, -, -, -, hro, hrs, -, -⟩ := hs
  have hc : Covers [⟨s.gpr .rdi, 66⟩, ⟨s.gpr .rcx, 8192⟩, ⟨s.gpr .rcx, 16384⟩] s.wr := by
    rw [hwr]
    refine Covers.cons (Covers.of_mem (by simp)) (Covers.cons ?_ (Covers.of_mem (by simp)))
    exact Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]; exact ⟨⟨s.gpr .rcx, 16384⟩, by simp, 0, by simp, show 0 + 8192 ≤ 16384 by decide⟩
  obtain ⟨t, s', he, hsv, hpo⟩ := regionModel.wp_narrow (s := s) (r := s.rd)
    (w := [⟨s.gpr .rdi, 66⟩, ⟨s.gpr .rcx, 8192⟩, ⟨s.gpr .rcx, 16384⟩])
    (Q := fun s' => (∀ r ∈ Cfg.saved.map Prod.fst, s'.gpr r = s.gpr r) ∧ EPost p521xNoAdx s s') h
    ((Covers.refl _).append hc) hc (Code.noFrames_of_noCalls hn) (.inl hn) fun _ _ _ _ _ _ hp => hp
  have F := (Exec.regions he hn).2.2
  refine ⟨t, s', he, abiPreserved_of_exec hm he ⟨fun r hr => ?_, ?_⟩, post_of_x hpo⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr hfp he
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · exact hro
      · exact hrs) (by decide)

theorem ecdh_verified_vec {code : Prog isa} (h : VecCode A code) (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    Verified X86_64.target code (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P521.inst X86_64.abi 16
      Spec.Ecdh.P521.scratchWords) :=
  Verified.of_inlineAll_ct h.ok (by decide)
    (fun s hs => ecdh_abi_ofW
      (WP.same (SameRuns.of_joinCallsTo h.all) (exchangeWithK_ok (p521xNoAdx_ok hI).toBaseCfgOk hL (mulQP521Vec_ok hI hL hO hK) mulW (preX_of hs) true
        (KeepsLow.of_park (by decide) (by have k := h.all ▸ h.park; rw [exchangeWith_inline] at k; exact k)) (h.all ▸ h.tail)))
      (Code.clobbers_rsp_of_inlineOkN h.ok) (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll h.fp)) (Code.noCalls_inlineAll h.ok) (Code.allInstrs_inlineAll h.mxcsr) hs)
    h.ct implies16 (fun _ h => Sig.clearN_of_pre (d := 1) h) ecdh_patch16

theorem ecdh_ct_avx2 : ConstantTime isa ecdhX86_64W.pre ecdhX86_64W.pub exchangeP521Avx2NoAdx := by
  refine VG.Taint.constantTime_mapBlocks (c' := exchangeErasedAvx2NoAdx) taintS_eraseInv
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl ?_ rfl (by taint_decide)
  intro s₁ s₂ _ _ ⟨h0, h1, h2, h3, h4⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h0

theorem vecCode_avx2 : VecCode .avx2 exchangeP521Avx2NoAdx where
  ok := by lit_decide
  all := by kernel_rfl
  mxcsr := by lit_decide
  fp := by lit_decide
  ct := ecdh_ct_avx2
  park := by lit_decide
  tail := by lit_decide

theorem exchangeAvx2_codeSp : exchangeP521Avx2NoAdx.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdh_p521_avx2` without ADX as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP521Avx2NoAdx`), its cleanup
included, meets its contract in constant time and returns without secret residue. -/
theorem exchangeAvx2_scrubbed.body (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP521Avx2NoAdx.body (Spec.Ecdh.P521.exchangeApi.contract X86_64.abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P521.exchangeApi)
    { code := exchangeP521Avx2NoAdx
      stack := 16
      verified := ecdh_verified_vec vecCode_avx2 hL hI hO hK
      spSafe := exchangeAvx2_codeSp } .avx
      (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _ Spec.Ecdh.P521.scratchWords)

/-- `exchangeAvx2_scrubbed.body` in a frame record of Go's shape. -/
theorem exchangeAvx2_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve) (hK : Weierstrass.KilledByN Spec.P521.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP521Avx2NoAdx
      (Spec.Ecdh.P521.exchangeApi.contract X86_64.abi (16 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := exchangeP521Avx2NoAdx) (n := 16) (exchangeAvx2_scrubbed.body hL hI hO hK)
    ((VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _ Spec.Ecdh.P521.scratchWords)) (exchangeAvx2_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem exchangeAvx2_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP521Avx2NoAdx.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdh.X86_64.Fn.exchangeP521Avx2NoAdx
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdh.X86_64.Fn.exchangeP521Avx2NoAdx.body
  exact X86_64.Scrub.scrubKs_spSafe exchangeAvx2_codeSp

end NoAdx

end VG.Proof.Ecdh.X86_64.P521
