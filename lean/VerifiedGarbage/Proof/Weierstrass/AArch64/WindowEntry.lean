module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.WindowJ
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.WinSelect
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowSum


/-!
# The window method on AArch64: the table

The table `[1 … 8]P`: `P`, then `[m + 1]P = [m]P + P` by the complete addition (`build_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open Spec.Weierstrass

/-- The table's invariant: entries `[1 … m]P` built. -/
structure BuildInv (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (s₀ : State)
    (m : Nat) (s : State) : Prop where
  scr : Scr s base size
  keep : KeepRegs (.x19 :: clob K.M.n) s₀ s
  unch : Unch base (winW K) s₀.mem s.mem
  mod : ModOkA K.M size C.p s.mem base
  tbl : TblOk K C base P m s

theorem tblPt_slots (K : WinCfg) {m : Nat} (h1 : 1 ≤ m) (h8 : m ≤ 8) :
    ∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z], x ∈ winSlots K ∧ x ∈ winWs K := by
  intro x hx
  obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K h1 h8 x hx
  refine ⟨?_, winTbl_ws K hi⟩
  simp only [winSlots, List.mem_append]
  exact Or.inr (winTbl_mem K hi)

/-- The table's entries `[1 … m]P`, `E = [m]P`, and `x19 = 8 - m`: what holds
between the additions that build the table. -/
structure BuildInvE (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (s₀ : State)
    (m : Nat) (s : State) : Prop where
  inv : BuildInv K C base size P s₀ m s
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) (mul m P)
  x19 : s.gpr .x19 = BitVec.ofNat 64 (8 - m)

/-- `x2 = x19 - i`. -/
theorem subCounter_ok (s : State) {j i : Nat} (hi : i < 4096) (hj : j < 2 ^ 63)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa (.block [.subImm .x .x2 .x19 i]) s fun t =>
      isa.eval (.zero .x .x2) t = some (decide (j = i)) ∧ Keeps [.x2] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hi, ite_true,
    Option.some.injEq, exists_eq_left', h19]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · show some (_ == 0) = _
    congr 1
    simp only [read_x, RegUpd.gpr_write_self, BitVec.setWidth_eq, Size.bits]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega_using [hi]),
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega_using [hj])]
    change _ = 0 ↔ _
    omega_using [hi, hj]
  · simp only [List.mem_singleton] at hr
    exact RegUpd.gpr_write_of_ne _ _ _ hr

/-- The table's slots of entry `j`, apart from what a store into entry `m`,
`m ≠ j`, writes. -/
theorem tbl_apart_entry {K : WinCfg} {j m : Nat} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) (hm1 : 1 ≤ m) (hm8 : m ≤ 8)
    (hjm : j ≠ m) : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
      ∀ y ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z],
        x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := by
  intro x hx y hy
  obtain ⟨i, hi, rfl, hi₁, hi₂⟩ := tblPt_mem K hj1 hj8 x hx
  obtain ⟨i', hi', rfl, hi'₁, hi'₂⟩ := tblPt_mem K hm1 hm8 y hy
  exact winTbl_apart K (by omega_using [hjm, hi₁, hi₂, hi'₁, hi'₂])

/-- The facts a copy from `D` into entry `m` of the table needs. -/
theorem copyD_tbl {K : WinCfg} {size : Nat} (hL : WinLay K size) (hA : WinA K) {m : Nat} (hm1 : 1 ≤ m)
    (hm8 : m ≤ 8) :
    (∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z, K.D.x, K.D.y, K.D.z], x + 8 * K.M.n ≤ size) ∧
    (∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z, K.D.x, K.D.y, K.D.z], x % 8 = 0) ∧
    (∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z],
      ∀ y ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z, K.D.x, K.D.y, K.D.z], x ≠ y →
        x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x) ∧
    (∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z], x ∉ [K.D.x, K.D.y, K.D.z]) ∧
    ((K.tblPt m).x ≠ (K.tblPt m).y ∧ (K.tblPt m).x ≠ (K.tblPt m).z ∧ (K.tblPt m).y ≠ (K.tblPt m).z) := by
  obtain st := tblPt_slots K hm1 hm8
  obtain dO : ∀ y ∈ [K.D.x, K.D.y, K.D.z], y ∈ winOther K := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
  obtain sl : ∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z, K.D.x, K.D.y, K.D.z], x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z] ++
      [K.D.x, K.D.y, K.D.z] from hx) with h | h
    · exact (st x h).1
    · exact winOther_mem (dO x h)
  obtain td : ∀ x ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z], ∀ y ∈ [K.D.x, K.D.y, K.D.z],
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := by
    intro x hx y hy
    obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K hm1 hm8 x hx
    exact (hL.tbl_apart (List.mem_append_right _ (dO y hy)) hi).symm
  obtain ne : (K.tblPt m).x ≠ (K.tblPt m).y ∧ (K.tblPt m).x ≠ (K.tblPt m).z ∧ (K.tblPt m).y ≠ (K.tblPt m).z := by
    rw [tblPt_x, tblPt_y, tblPt_z]
    exact ⟨hL.tbl_ne₂ (by omega_using []), hL.tbl_ne₂ (by omega_using []), hL.tbl_ne₂ (by omega_using [])⟩
  refine ⟨fun x hx => hL.lay.le x (sl x hx), fun x hx => hA.sl x (sl x hx), fun x hx y hy hxy => ?_,
    fun x hx hy => ?_, ne⟩
  · rcases List.mem_append.mp (show y ∈ [(K.tblPt m).x, (K.tblPt m).y, (K.tblPt m).z] ++
      [K.D.x, K.D.y, K.D.z] from hy) with h | h
    · exact hL.apart₂ (st x hx).2 (st y h).2 hxy
    · exact td x hx y h
  · have := td x hx x hy
    have := hL.n0
    omega_arith

/-- The entry's address. -/
theorem entryPtr_ok {K : WinCfg} {s : State} {base : Addr} (h0 : s.gpr .x0 = base) {i : Nat} (hi : i ≤ 6)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 i) (hx : (K.tblPt 8).x < 65536) :
    WP isa (.block (WinCfg.entryPtr K)) s fun t => t.gpr .x1 = off base (K.tblPt (8 - i)).x ∧ Keeps [.x1, .x2] s t := by
  have hp : (K.tblPt 8).x = (K.tblPt (8 - i)).x + 24 * K.M.n * i := by
    show K.tbl + 24 * K.M.n * 7 = K.tbl + 24 * K.M.n * (8 - i - 1) + 24 * K.M.n * i
    rw [Nat.add_assoc, ← Nat.mul_add, show 8 - i - 1 + i = 7 by omega_using [hi]]
  have hn : 24 * K.M.n < 65536 := by
    have : K.tbl + 24 * K.M.n * 7 < 65536 := hx
    generalize 24 * K.M.n = m at *
    omega_using [this]
  apply WP.of_runBlock
  simp only [WinCfg.entryPtr, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, RegUpd.gpr_write,
    BitVec.setWidth_eq, Size.bits, show 16 * 0 < 64 from by decide,
    ite_true, ite_false, reduceCtorEq, h0, h19, Option.some.injEq, exists_eq_left']
  have v : ∀ x, x < 65536 → BitVec.setWidth 64 (BitVec.ofNat 16 x) = BitVec.ofNat 64 x := fun x hx => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_using [hx]
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [Nat.mul_zero, BitVec.shiftLeft_zero, v _ hx, v _ hn, off]
    rw [hp, ← BitVec.ofNat_mul, Nat.mul_comm i, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- `D` into entry `8 - i` of the table, for `x19 = i ≤ 6`. -/
theorem storeEntry_ok {K : WinCfg} {size : Nat} (hL : WinLay K size) (hA : WinA K) {base : Addr} {i : Nat}
    {s : State} (hi : i ≤ 6) (hs : Scr s base size) (h19 : s.gpr .x19 = BitVec.ofNat 64 i) :
      WP isa (WinCfg.storeEntry K) s fun t =>
        wordsVal t.mem base (K.tblPt (8 - i)).x K.M.n = wordsVal s.mem base K.D.x K.M.n ∧
        wordsVal t.mem base (K.tblPt (8 - i)).y K.M.n = wordsVal s.mem base K.D.y K.M.n ∧
        wordsVal t.mem base (K.tblPt (8 - i)).z K.M.n = wordsVal s.mem base K.D.z K.M.n ∧
        KeepRegs [.x1, .x2, .x4] s t ∧
        Unch base [((K.tblPt (8 - i)).x, 8 * K.M.n), ((K.tblPt (8 - i)).y, 8 * K.M.n),
          ((K.tblPt (8 - i)).z, 8 * K.M.n)] s.mem t.mem := by
  obtain ⟨le, m8, ap, nd, -⟩ := copyD_tbl hL hA (m := 8 - i) (by omega_using [hi]) (by omega_using [])
  obtain ⟨le8, -⟩ := copyD_tbl hL hA (m := 8) (by decide) (Nat.le_refl _)
  have hn := hs.nowrap
  have henc := hs.enc
  have h8 := le8 (K.tblPt 8).x (by simp)
  have ey : (K.tblPt (8 - i)).y = (K.tblPt (8 - i)).x + 8 * K.M.n := rfl
  have ez : (K.tblPt (8 - i)).z = (K.tblPt (8 - i)).x + 16 * K.M.n := rfl
  have lx := le (K.tblPt (8 - i)).x (by simp)
  have ly : (K.tblPt (8 - i)).x + 8 * K.M.n + 8 * K.M.n ≤ size := le (K.tblPt (8 - i)).y (by simp)
  have lz : (K.tblPt (8 - i)).x + 16 * K.M.n + 8 * K.M.n ≤ size := le (K.tblPt (8 - i)).z (by simp)
  have apD : ∀ x ∈ [(K.tblPt (8 - i)).x, (K.tblPt (8 - i)).y, (K.tblPt (8 - i)).z], ∀ y ∈ [K.D.x, K.D.y, K.D.z],
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := fun x hx y hy =>
    ap x hx y (List.mem_append_right [(K.tblPt (8 - i)).x, (K.tblPt (8 - i)).y, (K.tblPt (8 - i)).z] hy) fun e => nd x hx (e ▸ hy)
  have lD : ∀ y ∈ [K.D.x, K.D.y, K.D.z], y + 8 * K.M.n ≤ size ∧ y % 8 = 0 := fun y hy =>
    have h := List.mem_append_right [(K.tblPt (8 - i)).x, (K.tblPt (8 - i)).y, (K.tblPt (8 - i)).z] hy
    ⟨le y h, m8 y h⟩
  generalize hX : (K.tblPt (8 - i)).x = X at *
  rw [ey, ez] at apD ⊢
  unfold WinCfg.storeEntry WinCfg.storeWords
  rw [WP.block_append_iff]
  refine WP.mono (entryPtr_ok hs.x0 hi h19 (by omega_using [h8, henc])) fun s₁ ⟨p₁, k₁⟩ => ?_
  rw [hX] at p₁
  have hs₁ := hs.of_keeps k₁ (by decide)
  have m₁ : s₁.mem = s.mem := k₁.mem
  rw [WP.block_append_iff]
  refine WP.mono (PubNaf.stOff_ok (q := .x1) (by decide) hs₁ p₁ (o := 0) (src := K.D.x) (n := K.M.n) rfl
    (by omega_using [lx]) (lD K.D.x (by simp)).1 (lD K.D.x (by simp)).2 (by have := apD X (by simp) K.D.x (by simp); omega_using [this])
    K.M.n (Nat.le_refl _)) fun s₂ ⟨w₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  have p₂ : s₂.gpr .x1 = off base X := (k₂.gpr _ (by decide)).trans p₁
  rw [WP.block_append_iff]
  refine WP.mono (PubNaf.stOff_ok (q := .x1) (by decide) hs₂ p₂ (o := 8 * K.M.n) (src := K.D.y) (n := K.M.n) (by omega_using [])
    (by omega_using [ly]) (lD K.D.y (by simp)).1 (lD K.D.y (by simp)).2 (by have := apD (X + 8 * K.M.n) (by simp) K.D.y (by simp); omega_using [this])
    K.M.n (Nat.le_refl _)) fun s₃ ⟨w₃, k₃, O₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  have p₃ : s₃.gpr .x1 = off base X := (k₃.gpr _ (by decide)).trans p₂
  refine WP.mono (PubNaf.stOff_ok (q := .x1) (by decide) hs₃ p₃ (o := 16 * K.M.n) (src := K.D.z) (n := K.M.n) (by omega_using [])
    (by omega_using [lz]) (lD K.D.z (by simp)).1 (lD K.D.z (by simp)).2 (by have := apD (X + 16 * K.M.n) (by simp) K.D.z (by simp); omega_using [this])
    K.M.n (Nat.le_refl _)) fun s₄ ⟨w₄, k₄, O₄⟩ => ?_
  simp only [Nat.add_zero] at w₂ O₂
  have d2y : wordsVal s₂.mem base K.D.y K.M.n = wordsVal s.mem base K.D.y K.M.n := by
    rw [O₂.wordsVal (by have := apD X (by simp) K.D.y (by simp); omega_using [this]) (by have := (lD K.D.y (by simp)).1; omega_using [this, hn]), m₁]
  have d3z : wordsVal s₃.mem base K.D.z K.M.n = wordsVal s.mem base K.D.z K.M.n := by
    rw [O₃.wordsVal (by have := apD (X + 8 * K.M.n) (by simp) K.D.z (by simp); omega_using [this]) (by have := (lD K.D.z (by simp)).1; omega_using [this, hn]),
      O₂.wordsVal (by have := apD X (by simp) K.D.z (by simp); omega_using [this]) (by have := (lD K.D.z (by simp)).1; omega_using [this, hn]), m₁]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [O₄.wordsVal (by omega_using []) (by omega_using [lx, hn]), O₃.wordsVal (by omega_using []) (by omega_using [lx, hn]),
      ← m₁]
    exact wordsVal_of_words _ _ _ _ _ _ fun j hj => w₂ j hj
  · rw [O₄.wordsVal (by omega_using []) (by omega_using [ly, hn]), ← d2y]
    exact wordsVal_of_words _ _ _ _ _ _ fun j hj => w₃ j hj
  · rw [← d3z]
    exact wordsVal_of_words _ _ _ _ _ _ fun j hj => w₄ j hj
  · exact ((Keeps.regs k₁).mono (by decide)).trans ((k₂.mono (by decide)).trans ((k₃.mono (by decide)).trans (k₄.mono (by decide))))
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
    rw [O₄ x hx.2.2, O₃ x hx.2.1, O₂ x hx.1, m₁]

/-- An entry of the table: `D = E + P` (`[m + 1]P`), `E = D`, and `D` into
entry `m + 1`. -/
theorem buildStep_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (hM3 : AM3 C) {P : Point C}
    (hP : onCurve C P = true) {s₀ : State} (hF : WinFixed K C base s₀ P k) {m : Nat} (h1 : 1 ≤ m)
    (h7 : m ≤ 7) {s : State} (hI : BuildInvE K C base size P s₀ m s) {pa : Option AddFn}
    (hpa : AddOk K.M size (· ∈ winSlots K) K.S K.R K.E K.D pa)
    (hr : AddReady base K.M s₀.mem K.S pa) (hfar : AddFar K.M K.S (winW K) pa)
    {ca : Option (Prog isa)}
    (hca : ∀ a, ca = some a → ∀ t, AddAt K.M base size C.p (· ∈ winSlots K) K.S K.R K.E K.D a t) :
    WP isa (WinCfg.buildStep K pa ca) s fun s' =>
      BuildInvE K C base size P s₀ (m + 1) s' ∧ s'.gpr .x19 = BitVec.ofNat 64 (8 - (m + 1)) := by
  have hn := hI.inv.scr.nowrap
  rw [WinCfg.buildStep]
  refine WP.seq (WP.mono (decCounter_ok s (j := 8 - m) (by omega_using [h7]) (by omega_using []) hI.x19) fun s₁ ⟨x₁, k₁⟩ => ?_)
  obtain hs₁ := hI.inv.scr.of_keeps k₁ (by decide)
  have m₁ : s₁.mem = s.mem := k₁.mem
  obtain tb : tmv C K.M.n base s₁ K.S.b3 = Fin.ofNat C.p C.b := by
    show toM _ _ _ = _; rw [m₁, hL.ro_val hI.inv.unch hn (by simp [winRo])]; exact hF.b
  obtain ro_lt : ∀ x ∈ winRo K, wordsVal s₁.mem base x K.M.n < C.p := fun x hx => by
    rw [m₁, hL.ro_val hI.inv.unch hn hx]; exact hF.ro_lt x hx
  obtain tP : ∀ x ∈ [K.P.x, K.P.y, K.P.z], tmv C K.M.n base s₁ x = tmv C K.M.n base s₀ x := by
    intro x hx; show toM _ _ _ = toM _ _ _; rw [m₁, hL.ro_val hI.inv.unch hn (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [winRo])]
  obtain hLo : ∀ x ∈ rcbW K.S K.D ++ rcbR K.S K.E K.P, x ∈ winRo K ++ winOther K := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_right _ (List.mem_append_right _ hx)
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [winRo, winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
  obtain hO : ∀ x ∈ rcbW K.S K.D ++ rcbR K.S K.E K.P, x ∈ winSlots K := fun x hx =>
    List.mem_append_left _ (hLo x hx)
  obtain hlt : ∀ x ∈ rcbR K.S K.E K.P, wordsVal s₁.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ro_lt _ (by simp [winRo])
    · exact ro_lt _ (by simp [winRo])
    · rw [m₁]; exact hI.lt _ (by simp)
    · rw [m₁]; exact hI.lt _ (by simp)
    · rw [m₁]; exact hI.lt _ (by simp)
    · exact ro_lt _ (by simp [winRo])
    · exact ro_lt _ (by simp [winRo])
    · exact ro_lt _ (by simp [winRo])
  obtain hI₁ : Inv K.M base size C.p (· ∈ winSlots K) (rcbR K.S K.E K.P) (tmv C K.M.n base s₁) s₁ :=
    ⟨hs₁, by rw [m₁]; exact hI.inv.mod, fun x hx => hO x (List.mem_append_right _ hx), hlt,
      fun _ _ => rfl⟩
  obtain W : WP isa (WinCfg.addEP K pa ca) s₁ fun s₂ =>
      ProgKeep K.M base ([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D) s₁ s₂ ∧
      (∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₂.mem base x K.M.n < C.p) ∧
      (tmv C K.M.n base s₂ K.D.x, tmv C K.M.n base s₂ K.D.y, tmv C K.M.n base s₂ K.D.z) =
        VG.Proof.Weierstrass.rcbAdd3 (tmv C K.M.n base s₁ K.S.b3)
          (tmv C K.M.n base s₁ K.E.x) (tmv C K.M.n base s₁ K.E.y) (tmv C K.M.n base s₁ K.E.z)
          (tmv C K.M.n base s₁ K.P.x) (tmv C K.M.n base s₁ K.P.y) (tmv C K.M.n base s₁ K.P.z) := by
    obtain hD : ∀ (V : List Nat), ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ [K.D.x, K.D.y, K.D.z] ++ V :=
      fun _ x hx => List.mem_append_left _ hx
    obtain hr₁ : AddReady base K.M s₁.mem K.S pa := by
      rw [m₁]; exact hr.unch hpa (by simp [winSlots, winRo]) (by omega_using [hn]) hI.inv.unch hfar
    obtain W' : ∀ a : Prog isa, (∀ t : State, Unch base (winW K) s₁.mem t.mem →
        AddAt K.M base size C.p (· ∈ winSlots K) K.S K.R K.E K.D a t) →
        WP isa (.seq (.block (copyPt K.M.n K.R K.P)) a) s₁ fun s₂ =>
          ProgKeep K.M base ([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D) s₁ s₂ ∧
          (∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₂.mem base x K.M.n < C.p) ∧
          (tmv C K.M.n base s₂ K.D.x, tmv C K.M.n base s₂ K.D.y, tmv C K.M.n base s₂ K.D.z) =
            VG.Proof.Weierstrass.rcbAdd3 (tmv C K.M.n base s₁ K.S.b3)
              (tmv C K.M.n base s₁ K.E.x) (tmv C K.M.n base s₁ K.E.y) (tmv C K.M.n base s₁ K.E.z)
              (tmv C K.M.n base s₁ K.P.x) (tmv C K.M.n base s₁ K.P.y) (tmv C K.M.n base s₁ K.P.z) := by
      intro a ha
      obtain ⟨rxy, rxz, ryz, hR, -⟩ := hL.other_ne
      obtain hRo : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∈ winOther K := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
      obtain hrV : ∀ x ∈ [K.R.x, K.R.y, K.R.z], x ∉ rcbR K.S K.E K.P := by
        intro x hx hxr
        simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hxr
        rcases hxr with rfl | rfl | h | h | h | rfl | rfl | rfl
        · exact hL.ro _ (by simp [winRo]) (hRo _ hx)
        · exact hL.ro _ (by simp [winRo]) (hRo _ hx)
        · exact hR _ hx (by rw [h]; simp)
        · exact hR _ hx (by rw [h]; simp)
        · exact hR _ hx (by rw [h]; simp)
        · exact hL.ro _ (by simp [winRo]) (hRo _ hx)
        · exact hL.ro _ (by simp [winRo]) (hRo _ hx)
        · exact hL.ro _ (by simp [winRo]) (hRo _ hx)
      refine WP.mono (copyAddWith_ok hL.lay hA.al hI₁
        (fun x hx => List.mem_append_left _ (List.mem_append_right _ (hRo x hx)))
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> simp [rcbR])
        hrV ⟨rxy, rxz, ryz⟩ (fun x hx => by
          simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rcbR]) fun t U => ha t (U.mono fun w hw =>
          loopW_sub K w (List.mem_append_left _ (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl <;> exact List.mem_map_of_mem (hRo _ (by simp))))))
        fun s₂ ⟨k₂, I₂, v₂⟩ => ⟨k₂, fun x hx => I₂.lt x (hD _ x hx), ?_⟩
      obtain er := rext_r (tmv C K.M.n base s₁) K.P ⟨rxy, rxz, ryz⟩
      obtain eo : ∀ x ∈ rcbR K.S K.E K.P, rext (tmv C K.M.n base s₁) K.R K.P x = tmv C K.M.n base s₁ x :=
        fun x hx => rext_of fun h => hrV x h hx
      rw [eo K.S.b3 (by simp [rcbR]), eo K.E.x (by simp [rcbR]), eo K.E.y (by simp [rcbR]),
        eo K.E.z (by simp [rcbR]), er.1, er.2.1, er.2.2, rcbAdd3_comm] at v₂
      rw [← v₂]
      show (toM _ _ _, toM _ _ _, toM _ _ _) = _
      rw [I₂.val _ (hD _ _ (by simp)), I₂.val _ (hD _ _ (by simp)), I₂.val _ (hD _ _ (by simp))]
    match ca, hca with
    | some a, hca => exact W' a fun t _ => hca a rfl t
    | none, _ =>
      match pa, hpa, hr₁, hfar with
      | none, _, _, _ =>
        refine WP.mono (rcb3_ok (share := false) hL.lay hA.al hp hL.rcbApart_EP hO (hA.low hLo) hI₁ (fun x hx => hx))
          fun s₂ ⟨k₂, I₂, v₂⟩ => ⟨k₂.mono fun w hw => List.mem_append_right _ hw,
            fun x hx => I₂.lt x (hD _ x hx), ?_⟩
        rw [← v₂]
        show (toM _ _ _, toM _ _ _, toM _ _ _) = _
        rw [I₂.val _ (hD _ _ (by simp)), I₂.val _ (hD _ _ (by simp)), I₂.val _ (hD _ _ (by simp))]
      | some f, hc, hr₁, hfar => exact W' _ fun t U => addP_at hL hA hp hc (hr₁.unch hc (by simp [winSlots, winRo]) (by omega_using [hn]) U hfar)
  refine WP.seq (WP.mono W fun s₂ ⟨k₂, dlt, hS₀⟩ => ?_)
  -- `D` is `[m + 1]P`.
  obtain dRep : Rep C (tmv C K.M.n base s₂ K.D.x) (tmv C K.M.n base s₂ K.D.y) (tmv C K.M.n base s₂ K.D.z)
      (mul (m + 1) P) := by
    have hS := hS₀
    rw [tb, tP K.P.x (by simp), tP K.P.y (by simp), tP K.P.z (by simp)] at hS
    obtain hE : Rep C (tmv C K.M.n base s₁ K.E.x) (tmv C K.M.n base s₁ K.E.y) (tmv C K.M.n base s₁ K.E.z)
        (mul m P) := by
      show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _; rw [m₁]; exact hI.rep
    obtain hPr : Rep C (tmv C K.M.n base s₀ K.P.x) (tmv C K.M.n base s₀ K.P.y)
        (tmv C K.M.n base s₀ K.P.z) (mul 1 P) := by rw [mul_one_pt]; exact hF.pt
    obtain hR := hC.add3 hM3 (hC.onCurve_mul hP m) (hC.onCurve_mul hP 1) hE hPr hS.symm
    rw [hC.add_mul_mul hP] at hR
    exact hR
  obtain hs₂ := k₂.scr hs₁
  have U₂ := k₂.unch
  -- `E = D`.
  obtain eO : ∀ y ∈ [K.E.x, K.E.y, K.E.z, K.D.x, K.D.y, K.D.z], y ∈ winOther K := by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
  obtain ⟨-, -, -, -, exy, exz, eyz, hED, -, -⟩ := hL.other_ne
  obtain hEd : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∉ [K.D.x, K.D.y, K.D.z] := by
    intro x hx hd
    refine hED x hx (List.mem_cons_of_mem _ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [rcbW]
  refine WP.seq (WP.mono (copyPt_ok hs₂ (o := K.E) (a := K.D) (n := K.M.n)
    (fun x hx => hL.lay.le x (winOther_mem (eO x hx))) (fun x hx => hA.sl x (winOther_mem (eO x hx)))
    (fun x hx y hy hxy => hL.apart₂ (winOther_ws K x (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx)))
      (winOther_ws K y (eO y hy)) hxy) hEd ⟨exy, exz, eyz⟩) fun s₃ ⟨e1, e2, e3, k₃, U₃⟩ => ?_)
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain x₃ : s₃.gpr .x19 = BitVec.ofNat 64 (7 - m) := by
    rw [k₃.gpr _ (by decide), k₂.gpr _ (x19_not_clob _), x₁]; congr 1; omega_using []
  -- `D` into entry `m + 1`.
  refine WP.mono (storeEntry_ok hL hA (i := 7 - m) (by omega_using [h1]) hs₃ x₃)
    fun s₄ ⟨f1, f2, f3, k₄, U₄⟩ => ?_
  rw [show 8 - (7 - m) = m + 1 by omega_using [h7]] at f1 f2 f3 U₄
  obtain b64 : ∀ x ∈ winSlots K, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hL.lay.le x hx; omega_using [hn, this]
  obtain sT := tblPt_slots K (m := m + 1) (by omega_using []) (by omega_using [h7])
  -- `D` is kept by the copy into `E`, and `E` by the store.
  obtain dE : ∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₃.mem base x K.M.n = wordsVal s₂.mem base x K.M.n := by
    intro x hx
    refine U₃.wordsVal (fun w hw => ?_) (b64 x (winOther_mem (eO x (List.mem_append_right [K.E.x, K.E.y, K.E.z] hx))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hxE : ∀ y ∈ [K.E.x, K.E.y, K.E.z], x ≠ y := fun y hy hxy => hEd y hy (hxy ▸ hx)
    rcases hw with rfl | rfl | rfl <;> dsimp only <;>
      exact hL.apart₂ (winOther_ws K x (eO x (List.mem_append_right [K.E.x, K.E.y, K.E.z] hx)))
        (winOther_ws K _ (eO _ (by simp))) (hxE _ (by simp))
  obtain tE : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base x K.M.n := by
    intro x hx
    refine U₄.wordsVal (fun w hw => ?_) (b64 x (winOther_mem (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain hxo : x ∈ winRo K ++ winOther K := List.mem_append_right _ (eO x (List.mem_append_left [K.D.x, K.D.y, K.D.z] hx))
    rcases hw with rfl | rfl | rfl <;> dsimp only
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using []) (by omega_using [h7]) _ (by simp : (K.tblPt (m + 1)).x ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using []) (by omega_using [h7]) _ (by simp : (K.tblPt (m + 1)).y ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
    · obtain ⟨i, hi, e, -, -⟩ := tblPt_mem K (m := m + 1) (by omega_using []) (by omega_using [h7]) _ (by simp : (K.tblPt (m + 1)).z ∈ _)
      rw [e]; exact hL.tbl_apart hxo hi
  obtain vEx : wordsVal s₄.mem base K.E.x K.M.n = wordsVal s₂.mem base K.D.x K.M.n := by
    rw [tE _ (by simp), e1]
  obtain vEy : wordsVal s₄.mem base K.E.y K.M.n = wordsVal s₂.mem base K.D.y K.M.n := by
    rw [tE _ (by simp), e2]
  obtain vEz : wordsVal s₄.mem base K.E.z K.M.n = wordsVal s₂.mem base K.D.z K.M.n := by
    rw [tE _ (by simp), e3]
  obtain vTx : wordsVal s₄.mem base (K.tblPt (m + 1)).x K.M.n = wordsVal s₂.mem base K.D.x K.M.n := by
    rw [f1, dE _ (by simp)]
  obtain vTy : wordsVal s₄.mem base (K.tblPt (m + 1)).y K.M.n = wordsVal s₂.mem base K.D.y K.M.n := by
    rw [f2, dE _ (by simp)]
  obtain vTz : wordsVal s₄.mem base (K.tblPt (m + 1)).z K.M.n = wordsVal s₂.mem base K.D.z K.M.n := by
    rw [f3, dE _ (by simp)]
  -- What the step writes: the addition's slots and temporary area, `E` and the entry.
  obtain UU := U₂.trans (U₃.trans U₄)
  obtain L2 : ∀ w ∈ ([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)],
      w = (K.M.tmp, 8 * K.M.n) ∨ ∃ y ∈ winOther K, w = (y, 8 * K.M.n) := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      refine Or.inr ⟨y, ?_, rfl⟩
      rcases List.mem_append.mp hy with hy | hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
      · exact List.mem_append_right _ hy
    · exact Or.inl (List.mem_singleton.mp h)
  obtain L3 : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)],
      ∃ y ∈ winOther K, w = (y, 8 * K.M.n) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true], rfl⟩
    · exact ⟨_, by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true], rfl⟩
    · exact ⟨_, by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true], rfl⟩
  obtain L4 : ∀ w ∈ [((K.tblPt (m + 1)).x, 8 * K.M.n), ((K.tblPt (m + 1)).y, 8 * K.M.n),
      ((K.tblPt (m + 1)).z, 8 * K.M.n)], ∃ y ∈ [(K.tblPt (m + 1)).x, (K.tblPt (m + 1)).y,
        (K.tblPt (m + 1)).z], w = (y, 8 * K.M.n) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
    · exact ⟨_, by simp, rfl⟩
  obtain split : ∀ {Q : Nat × Nat → Prop}, (w : Nat × Nat) →
      w ∈ ([K.R.x, K.R.y, K.R.z] ++ rcbW K.S K.D).map (·, 8 * K.M.n) ++ [(K.M.tmp, 8 * K.M.n)] ++
        ([(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)] ++
          [((K.tblPt (m + 1)).x, 8 * K.M.n), ((K.tblPt (m + 1)).y, 8 * K.M.n),
            ((K.tblPt (m + 1)).z, 8 * K.M.n)]) →
      Q (K.M.tmp, 8 * K.M.n) → (∀ y ∈ winOther K, Q (y, 8 * K.M.n)) →
      (∀ y ∈ [(K.tblPt (m + 1)).x, (K.tblPt (m + 1)).y, (K.tblPt (m + 1)).z], Q (y, 8 * K.M.n)) → Q w := by
    intro Q w hw qt qo qT
    rcases List.mem_append.mp hw with h | h
    · rcases L2 w h with rfl | ⟨y, hy, rfl⟩
      · exact qt
      · exact qo y hy
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨y, hy, rfl⟩ := L3 w h; exact qo y hy
      · obtain ⟨y, hy, rfl⟩ := L4 w h; exact qT y hy
  obtain U : Unch base (winW K) s.mem s₄.mem := by
    rw [← m₁]
    refine UU.mono fun w hw => split w hw (by simp [winW])
      (fun y hy => by simp only [winW, List.mem_append, List.mem_map]; exact Or.inl ⟨y, winOther_ws K y hy, rfl⟩)
      (fun y hy => by simp only [winW, List.mem_append, List.mem_map]; exact Or.inl ⟨y, (sT y hy).2, rfl⟩)
  obtain keep : KeepRegs (.x19 :: clob K.M.n) s s₄ := by
    obtain c1 : ∀ r ∈ [Reg.x1], r ∈ Reg.x19 :: clob K.M.n := by intro r hr; simp at hr; subst hr; simp [clob]
    obtain c2 : ∀ r ∈ [Reg.x1, Reg.x2, Reg.x4], r ∈ Reg.x19 :: clob K.M.n := by
      intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> simp [clob]
    exact (((Keeps.regs k₁).mono fun r hr => by simp at hr; simp [hr]).trans
      ((⟨fun r hr => k₂.gpr r fun h => hr (List.mem_cons_of_mem _ h), k₂.rd, k₂.wr, k₂.sp⟩ :
        KeepRegs (.x19 :: clob K.M.n) s₁ s₂).trans ((k₃.mono c1).trans (k₄.mono c2))))
  refine ⟨⟨⟨hs₃.of_keepRegs k₄ (by decide), hI.inv.keep.trans keep,
    (hI.inv.unch.trans U).mono fun w hw => by rcases List.mem_append.mp hw with h | h <;> exact h,
    hI.inv.mod.unch U (winW_mo hL hI.inv.mod) hn, fun j hj1 hjm => ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge j (m + 1) with hj | hj
    · -- An entry built before keeps its numbers.
      obtain Tj := hI.inv.tbl j hj1 (by omega_using [hj])
      obtain sj := tblPt_slots K (m := j) hj1 (by omega_using [h7, hj])
      obtain e : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
          wordsVal s₄.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
        intro x hx
        rw [← m₁]
        obtain ⟨i, hi, hxi, -, -⟩ := tblPt_mem K hj1 (by omega_using [h7, hj]) x hx
        refine UU.wordsVal (fun w hw => split (Q := fun w =>
            x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x) w hw
          (by rw [hxi]; exact hL.lay.tmp _ (by
            simp only [winSlots, List.mem_append]; exact Or.inr (winTbl_mem K hi)))
          (fun y hy => by rw [hxi]; exact (hL.tbl_apart (List.mem_append_right _ hy) hi).symm)
          (fun y hy => tbl_apart_entry (K := K) hj1 (by omega_using [h7, hj]) (by omega_using []) (by omega_using [h7]) (by omega_using [hj]) x hx
            y hy)) (b64 _ (sj _ hx).1)
      refine ⟨fun x hx => by rw [e x hx]; exact Tj.1 x hx, ?_⟩
      obtain ex : ∀ x ∈ [(K.tblPt j).x, (K.tblPt j).y, (K.tblPt j).z],
          tmv C K.M.n base s₄ x = tmv C K.M.n base s x := fun x hx => by
        show toM _ _ _ = toM _ _ _; rw [e x hx]
      rw [ex _ (by simp), ex _ (by simp), ex _ (by simp)]
      exact Tj.2
    · obtain rfl : j = m + 1 := by omega_using [hjm, hj]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [vTx]; exact dlt _ (by simp)
        · rw [vTy]; exact dlt _ (by simp)
        · rw [vTz]; exact dlt _ (by simp)
      · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
        rw [vTx, vTy, vTz]; exact dRep
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vEx]; exact dlt _ (by simp)
    · rw [vEy]; exact dlt _ (by simp)
    · rw [vEz]; exact dlt _ (by simp)
  · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [vEx, vEy, vEz]; exact dRep
  · rw [k₄.gpr _ (by decide), x₃]; congr 1; omega_using []
  · rw [k₄.gpr _ (by decide), x₃]; congr 1; omega_using []

/-- The table `[1 … 8]P`. -/
theorem build_ok {K : WinCfg} {C : Curve} {base : Addr} {size k : Nat} (hL : WinLay K size)
    (hA : WinA K) (hp : UnitMod C.p (2 ^ (64 * K.M.n))) (hC : Law C) (hM3 : AM3 C) {P : Point C}
    (hP : onCurve C P = true) {s : State} (hs : Scr s base size) (hM : ModOkA K.M size C.p s.mem base)
    (hF : WinFixed K C base s P k) {pa : Option AddFn}
    (hpa : AddOk K.M size (· ∈ winSlots K) K.S K.R K.E K.D pa)
    (hr : AddReady base K.M s.mem K.S pa) (hfar : AddFar K.M K.S (winW K) pa)
    {ca : Option (Prog isa)}
    (hca : ∀ a, ca = some a → ∀ t, AddAt K.M base size C.p (· ∈ winSlots K) K.S K.R K.E K.D a t) :
    WP isa (WinCfg.build K pa ca) s (BuildInv K C base size P s 8) := by
  have hn := hs.nowrap
  obtain s1 := tblPt_slots K (m := 1) (Nat.le_refl _) (by omega_using [])
  obtain pRo : ∀ x ∈ [K.P.x, K.P.y, K.P.z], x ∈ winRo K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [winRo]
  obtain eO : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ∈ winOther K := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true]
  obtain b64 : ∀ x ∈ winSlots K, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hL.lay.le x hx; omega_using [hn, this]
  -- `[1]P = P`.
  obtain tP : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z], ∀ y ∈ [K.P.x, K.P.y, K.P.z],
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := by
    intro x hx y hy
    obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K (m := 1) (Nat.le_refl _) (by omega_using []) x hx
    exact (hL.tbl_apart (List.mem_append_left _ (pRo y hy)) hi).symm
  obtain ne1 : (K.tblPt 1).x ≠ (K.tblPt 1).y ∧ (K.tblPt 1).x ≠ (K.tblPt 1).z ∧
      (K.tblPt 1).y ≠ (K.tblPt 1).z := by
    rw [tblPt_x, tblPt_y, tblPt_z]
    exact ⟨hL.tbl_ne₂ (by omega_using []), hL.tbl_ne₂ (by omega_using []), hL.tbl_ne₂ (by omega_using [])⟩
  obtain slP : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z, K.P.x, K.P.y, K.P.z], x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z] ++
      [K.P.x, K.P.y, K.P.z] from hx) with h | h
    · exact (s1 x h).1
    · exact winRo_slots K x (pRo x h)
  rw [WinCfg.build]
  refine WP.seq ?_
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyPt_ok hs (o := K.tblPt 1) (a := K.P) (n := K.M.n)
    (fun x hx => hL.lay.le x (slP x hx)) (fun x hx => hA.sl x (slP x hx))
    (fun x hx y hy hxy => by
      rcases List.mem_append.mp (show y ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z] ++
        [K.P.x, K.P.y, K.P.z] from hy) with h | h
      · exact hL.apart₂ (s1 x hx).2 (s1 y h).2 hxy
      · exact tP x hx y h)
    (fun x hx h => by have := tP x hx x h; have := hL.n0; omega_arith) ne1) fun s₁ ⟨a1, a2, a3, k₁, U₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  -- `E = P`.
  obtain ⟨-, -, -, -, exy, exz, eyz, -⟩ := hL.other_ne
  obtain eP : ∀ x ∈ [K.E.x, K.E.y, K.E.z], ∀ y ∈ [K.P.x, K.P.y, K.P.z], x ≠ y := fun x hx y hy h =>
    hL.ro y (pRo y hy) (h ▸ eO x hx)
  obtain slE : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.P.x, K.P.y, K.P.z], x ∈ winSlots K := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ [K.E.x, K.E.y, K.E.z] ++ [K.P.x, K.P.y, K.P.z] from hx) with h | h
    · exact winOther_mem (eO x h)
    · exact winRo_slots K x (pRo x h)
  rw [WP.block_append_iff]
  refine WP.mono (copyPt_ok hs₁ (o := K.E) (a := K.P) (n := K.M.n)
    (fun x hx => hL.lay.le x (slE x hx)) (fun x hx => hA.sl x (slE x hx))
    (fun x hx y hy hxy => hL.lay.apart x y (slE x (List.mem_append_left [K.P.x, K.P.y, K.P.z] hx)) (slE y hy) hxy)
    (fun x hx h => eP x hx x h rfl) ⟨exy, exz, eyz⟩) fun s₂ ⟨c1, c2, c3, k₂, U₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (setCounter_ok s₂ (j := 7) (by decide)) fun s₃ ⟨x₃, k₃⟩ => ?_
  -- The invariant for `[1]P`.
  obtain U : Unch base (winW K) s.mem s₃.mem := by
    rw [k₃.mem]
    refine (U₁.trans U₂).mono fun w hw => ?_
    rcases List.mem_append.mp hw with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [winW, List.mem_append, List.mem_map]
      rcases h with rfl | rfl | rfl
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
      · exact Or.inl ⟨_, (s1 _ (by simp)).2, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [winW, List.mem_append, List.mem_map]
      rcases h with rfl | rfl | rfl
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
      · exact Or.inl ⟨_, winOther_ws K _ (eO _ (by simp)), rfl⟩
  have m₃ : s₃.mem = s₂.mem := k₃.mem
  -- `[1]P` is kept by the copy into `E`.
  obtain kT : ∀ x ∈ [(K.tblPt 1).x, (K.tblPt 1).y, (K.tblPt 1).z],
      wordsVal s₃.mem base x K.M.n = wordsVal s₁.mem base x K.M.n := by
    intro x hx
    rw [m₃]
    refine U₂.wordsVal (fun w hw => ?_) (b64 x (s1 x hx).1)
    obtain ⟨i, hi, rfl, -, -⟩ := tblPt_mem K (m := 1) (Nat.le_refl _) (by omega_using []) x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hL.tbl_apart (x := K.E.x) (List.mem_append_right _
      (by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true])) hi).symm
    · exact (hL.tbl_apart (x := K.E.y) (List.mem_append_right _
      (by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true])) hi).symm
    · exact (hL.tbl_apart (x := K.E.z) (List.mem_append_right _
      (by simp only [winOther, rcbW, List.mem_append, List.mem_cons, true_or, or_true])) hi).symm
  obtain kP : ∀ x ∈ [K.P.x, K.P.y, K.P.z], wordsVal s₁.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
    intro x hx
    refine U₁.wordsVal (fun w hw => ?_) (b64 x (winRo_slots K x (pRo x hx)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;>
      exact (tP _ (by simp) x hx).symm
  obtain c1' : ∀ r ∈ [Reg.x1], r ∈ Reg.x19 :: clob K.M.n := by intro r hr; simp at hr; subst hr; simp [clob]
  obtain I₁ : BuildInvE K C base size P s 1 s₃ := by
    refine ⟨⟨hs₂.of_keeps k₃ (by decide), ((k₁.mono c1').trans (k₂.mono c1')).trans
      ((Keeps.regs k₃).mono fun r hr => by simp at hr; simp [hr]), U, hM.unch U (winW_mo hL hM) hn,
      fun j hj1 hj => ?_⟩, fun x hx => ?_, ?_, by rw [x₃]⟩
    · obtain rfl : j = 1 := by omega_using [hj1, hj]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [kT _ (by simp), a1]; exact hF.ro_lt _ (by simp [winRo])
        · rw [kT _ (by simp), a2]; exact hF.ro_lt _ (by simp [winRo])
        · rw [kT _ (by simp), a3]; exact hF.ro_lt _ (by simp [winRo])
      · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
        rw [kT _ (by simp), kT _ (by simp), kT _ (by simp), a1, a2, a3, mul_one_pt]
        exact hF.pt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [m₃]
      rcases hx with rfl | rfl | rfl
      · rw [c1, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
      · rw [c2, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
      · rw [c3, kP _ (by simp)]; exact hF.ro_lt _ (by simp [winRo])
    · show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
      rw [m₃, c1, c2, c3, kP _ (by simp), kP _ (by simp), kP _ (by simp), mul_one_pt]
      exact hF.pt
  exact countLoop_ok (Inv := fun j t => BuildInvE K C base size P s (8 - j) t) (n := 7) (by decide)
    (fun j t h1 h2 hi => WP.mono (buildStep_ok hL hA hp hC hM3 hP hF (m := 8 - j) (by omega_using [h2]) (by omega_using [h1]) hi hpa hr hfar hca)
      fun u ⟨I, x⟩ => ⟨by rw [show 8 - (j - 1) = 8 - j + 1 by omega_using [h1, h2]]; exact I,
        by rw [x]; congr 1; omega_using [h2]⟩)
    (fun t hi => hi.inv) (by decide) I₁

end VG.Proof.Weierstrass.AArch64

end

/-!
# The window method on AArch64: the entry of a digit

The entry of a digit, selected in constant time, its `y` negated for a negative digit
(`winEntry_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open Spec.Weierstrass

/-! ## The entry of a digit -/

theorem tblSlot_eq (K : WinCfg) (c i : Nat) : tblSlot K c i = K.tbl + 8 * K.M.n * (3 * i + c) := by
  unfold tblSlot; grind

theorem tblSlot_pt (K : WinCfg) (a : Nat) :
    tblSlot K 0 (a - 1) = (K.tblPt a).x ∧ tblSlot K 1 (a - 1) = (K.tblPt a).y ∧
      tblSlot K 2 (a - 1) = (K.tblPt a).z := by
  simp only [tblSlot, WinCfg.tblPt]; omega_using []

theorem winSelect_eq (K : WinCfg) : WinCfg.select K =
    (List.range K.M.n).flatMap (WinCfg.selectWord K 0 K.E.x) ++
    ((List.range K.M.n).flatMap (WinCfg.selectWord K 1 K.E.y) ++
    (List.range K.M.n).flatMap (WinCfg.selectWord K 2 K.E.z)) := by
  simp only [WinCfg.select, List.append_assoc]

/-- After the selection and the negation: `E` represents the point of digit
`i` (by `Rp`), and only `E`, `-y` and the temporary area changed. -/
structure EntryPostR (K : WinCfg) (C : Curve) (base : Addr) (size : Nat)
    (Rp : Fe C → Fe C → Fe C → Point C → Prop) (P : Point C) (k i : Nat)
    (s s' : State) : Prop where
  scr : Scr s' base size
  x19 : s'.gpr .x19 = s.gpr .x19
  keep : KeepRegs (combClob K.M.n) s s'
  unch : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n),
    (K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] s.mem s'.mem
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s'.mem base x K.M.n < C.p
  rep : Rp (tmv C K.M.n base s' K.E.x) (tmv C K.M.n base s' K.E.y) (tmv C K.M.n base s' K.E.z)
    (winPt C P k i)

/-- `EntryPostR` in projective coordinates. -/
abbrev EntryPostW (K : WinCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (k i : Nat)
    (s s' : State) : Prop := EntryPostR K C base size (Rep C) P k i s s'

theorem winE_mem {K : WinCfg} : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.neg], x ∈ winOther K := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> win_in

theorem mul_zero_pt' {C : Curve} (P : Point C) : mul 0 P = .infinity := by
  rw [Spec.Weierstrass.mul]; simp

/-- What the selection of digit `i`'s entry into `E` must do: change only
`combClob` and `E`, and leave in `E` entry `|d|` of the table (`(0 : R : 0)` for
`|d| = 0`). -/
def SelOk (K : WinCfg) (size : Nat) (sel : List Instr) : Prop :=
  ∀ {base : Addr} {k i : Nat} {s : State}, WinLay K size → WinA K → Scr s base size → i < K.J →
    s.gpr .x19 = BitVec.ofNat 64 i →
    (∀ t < 4 * K.J, s.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0) →
    WP isa (.block sel) s fun t => KeepRegs (combClob K.M.n) s t ∧ t.gpr .x0 = s.gpr .x0 ∧
      t.gpr .x19 = s.gpr .x19 ∧
      Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)] s.mem t.mem ∧
      wordsVal t.mem base K.E.x K.M.n = (if mag (nib k i) = 0 then 0 else
        wordsVal s.mem base (tblSlot K 0 (mag (nib k i) - 1)) K.M.n) ∧
      wordsVal t.mem base K.E.y K.M.n = (if mag (nib k i) = 0 then K.one else
        wordsVal s.mem base (tblSlot K 1 (mag (nib k i) - 1)) K.M.n) ∧
      wordsVal t.mem base K.E.z K.M.n = (if mag (nib k i) = 0 then 0 else
        wordsVal s.mem base (tblSlot K 2 (mag (nib k i) - 1)) K.M.n)

/-- `SelOk` for a selection that is any program (a loop, `WinCfg.selV`). -/
def SelOkP (K : WinCfg) (size : Nat) (sel : Prog isa) : Prop :=
  ∀ {base : Addr} {k i : Nat} {s : State}, WinLay K size → WinA K → Scr s base size → i < K.J →
    s.gpr .x19 = BitVec.ofNat 64 i →
    (∀ t < 4 * K.J, s.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0) →
    WP isa sel s fun t => KeepRegs (combClob K.M.n) s t ∧ t.gpr .x0 = s.gpr .x0 ∧
      t.gpr .x19 = s.gpr .x19 ∧
      Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)] s.mem t.mem ∧
      wordsVal t.mem base K.E.x K.M.n = (if mag (nib k i) = 0 then 0 else
        wordsVal s.mem base (tblSlot K 0 (mag (nib k i) - 1)) K.M.n) ∧
      wordsVal t.mem base K.E.y K.M.n = (if mag (nib k i) = 0 then K.one else
        wordsVal s.mem base (tblSlot K 1 (mag (nib k i) - 1)) K.M.n) ∧
      wordsVal t.mem base K.E.z K.M.n = (if mag (nib k i) = 0 then 0 else
        wordsVal s.mem base (tblSlot K 2 (mag (nib k i) - 1)) K.M.n)

/-- The digit's masks and the masked loads (`select`) select the entry. -/
theorem selOk_default {K : WinCfg} {size : Nat} (h1 : K.one < 2 ^ (64 * K.M.n)) :
    SelOk K size (WinCfg.selOf K none) := by
  intro base k i s hL hA hs hi hx hbits
  have hn := hs.nowrap
  have hJ := hL.J
  have h0 := hL.n0
  obtain hmag := mag_le (nib_lt k i)
  obtain ⟨-, -, -, -, exy, exz, eyz, hEo, -, -⟩ := hL.other_ne
  obtain wE : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.neg], x ∈ winWs K := fun x hx => winOther_ws K x (winE_mem x hx)
  obtain le : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.neg], x + 8 * K.M.n ≤ size := fun x hx =>
    hL.lay.le x (winOther_mem (winE_mem x hx))
  obtain al : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.neg], x % 8 = 0 := fun x hx =>
    hA.sl x (winOther_mem (winE_mem x hx))
  obtain xy := hL.apart₂ (wE K.E.x (by simp)) (wE K.E.y (by simp)) exy
  obtain xz := hL.apart₂ (wE K.E.x (by simp)) (wE K.E.z (by simp)) exz
  obtain yz := hL.apart₂ (wE K.E.y (by simp)) (wE K.E.z (by simp)) eyz
  obtain neN : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ≠ K.neg := fun x hx e => hEo x hx (by rw [e]; simp)
  obtain xneg := hL.apart₂ (wE K.E.x (by simp)) (wE K.neg (by simp)) (neN _ (by simp))
  obtain yneg := hL.apart₂ (wE K.E.y (by simp)) (wE K.neg (by simp)) (neN _ (by simp))
  obtain zneg := hL.apart₂ (wE K.E.z (by simp)) (wE K.neg (by simp)) (neN _ (by simp))
  -- The table's slots, apart from `E`.
  obtain hslot : ∀ c < 3, ∀ i' < 8, tblSlot K c i' + 8 * K.M.n ≤ size ∧ tblSlot K c i' % 8 = 0 := by
    intro c hc i' hi'
    rw [tblSlot_eq]
    obtain hm : K.tbl + 8 * K.M.n * (3 * i' + c) ∈ winSlots K := by
      simp only [winSlots, List.mem_append]; exact Or.inr (winTbl_mem K (by omega_using [hc, hi']))
    exact ⟨hL.lay.le _ hm, hA.sl _ hm⟩
  obtain hsep : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.neg], ∀ c < 3, ∀ i' < 8,
      tblSlot K c i' + 8 * K.M.n ≤ x ∨ x + 8 * K.M.n ≤ tblSlot K c i' := by
    intro x hx c hc i' hi'
    rw [tblSlot_eq]
    exact (hL.tbl_apart (List.mem_append_right _ (winE_mem x hx)) (i := 3 * i' + c) (by omega_using [hc, hi'])).symm
  obtain sub3 : ∀ o ∈ [K.E.x, K.E.y, K.E.z], o ∈ [K.E.x, K.E.y, K.E.z, K.neg] := by
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with h | h | h <;> simp [h]
  obtain hd : ∀ c < 3, ∀ o ∈ [K.E.x, K.E.y, K.E.z], ∀ i' < 8, tblSlot K c i' + 8 * K.M.n ≤ size ∧
      tblSlot K c i' % 8 = 0 ∧ (tblSlot K c i' + 8 * K.M.n ≤ o ∨ o + 8 * K.M.n ≤ tblSlot K c i') :=
    fun c hc o ho i' hi' => ⟨(hslot c hc i' hi').1, (hslot c hc i' hi').2,
      hsep o (sub3 o ho) c hc i' hi'⟩
  -- The digit's masks.
  show WP isa (.block (digit K.bits ++ WinCfg.select K)) s _
  rw [WP.block_append_iff]
  refine WP.mono (digit_ok hs K.bits (k := k) (j := i) (N := 4 * K.J) (by omega_using [hi]) hL.bits hA.bits4 hx
    hbits) fun s₁ ⟨m₁, k₁⟩ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have hm₁ : MasksOf s₁ (mag (nib k i)) := m₁
  -- The entry.
  rw [winSelect_eq, WP.block_append_iff]
  obtain W2 := selectCoord_ok hs₁ K hmag hm₁ (c := 0) (o := K.E.x) (al _ (by simp)) (le _ (by simp))
    (hd 0 (by decide) K.E.x (by simp)) h1
  refine WP.mono W2 fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  obtain W3 := selectCoord_ok hs₂ K hmag (hm₁.keepRegs k₂) (c := 1) (o := K.E.y) (al _ (by simp))
    (le _ (by simp)) (hd 1 (by decide) K.E.y (by simp)) h1
  refine WP.mono W3 fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain W4 := selectCoord_ok hs₃ K hmag ((hm₁.keepRegs k₂).keepRegs k₃) (c := 2) (o := K.E.z)
    (al _ (by simp)) (le _ (by simp)) (hd 2 (by decide) K.E.z (by simp)) h1
  refine WP.mono W4 fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  -- The table's numbers, unchanged by the selection.
  obtain tb : ∀ c < 3, ∀ i' < 8, ∀ {m m' : Mem} {o : Nat}, o ∈ [K.E.x, K.E.y, K.E.z] →
      Outside base o (8 * K.M.n) m m' →
      wordsVal m' base (tblSlot K c i') K.M.n = wordsVal m base (tblSlot K c i') K.M.n :=
    fun c hc i' hi' m m' o ho O => O.wordsVal (hsep o (sub3 o ho) c hc i' hi')
      (by have := (hslot c hc i' hi').1; omega_using [hn, this])
  have m₁ : s₁.mem = s.mem := k₁.mem
  -- What `E` holds, from the table at `s`.
  obtain vx : wordsVal s₄.mem base K.E.x K.M.n = (if mag (nib k i) = 0 then 0 else
      wordsVal s.mem base (tblSlot K 0 (mag (nib k i) - 1)) K.M.n) := by
    rw [O₄.wordsVal xz (by have := le K.E.x (by simp); omega_using [hn, this]),
      O₃.wordsVal xy (by have := le K.E.x (by simp); omega_using [hn, this]), e₂, m₁]
    rfl
  obtain vy : wordsVal s₄.mem base K.E.y K.M.n = (if mag (nib k i) = 0 then K.one else
      wordsVal s.mem base (tblSlot K 1 (mag (nib k i) - 1)) K.M.n) := by
    rw [O₄.wordsVal yz (by have := le K.E.y (by simp); omega_using [hn, this]), e₃]
    split
    · rfl
    · rw [tb 1 (by decide) _ (by omega_using [hmag]) (o := K.E.x) (by simp) O₂, m₁]
  obtain vz : wordsVal s₄.mem base K.E.z K.M.n = (if mag (nib k i) = 0 then 0 else
      wordsVal s.mem base (tblSlot K 2 (mag (nib k i) - 1)) K.M.n) := by
    rw [e₄]
    split
    · rfl
    · rw [tb 2 (by decide) _ (by omega_using [hmag]) (o := K.E.y) (by simp) O₃,
        tb 2 (by decide) _ (by omega_using [hmag]) (o := K.E.x) (by simp) O₂, m₁]
  obtain U₄ : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)] s.mem s₄.mem := by
    rw [← m₁]; exact (O₂.unch.trans (O₃.unch.trans O₄.unch)).mono (by simp)
  refine ⟨?_, by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), k₁.gpr _ (by decide)],
    by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), k₁.gpr _ (by decide)], U₄, vx, vy, vz⟩
  refine ((Keeps.regs k₁).mono ?_).trans ((k₂.trans (k₃.trans k₄)).mono ?_)
  · intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | rfl | hr
    · exact combClob_mem (by simp)
    · exact combClob_mem (by simp)
    · simp [combClob]
    · exact combClob_mem (by simp)
    · exact maskRegs_combClob hr
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [combClob, clob]

/-- The digit's entry, selected by `sel` (`SelOkP`), and its `y` negated for a
negative digit. -/
theorem winEntryRP_ok {K : WinCfg} {C : Curve} {base : Addr} {size k i : Nat} (hL : WinLay K size)
    (hA : WinA K) {Rp : Fe C → Fe C → Fe C → Point C → Prop} (hRp0 : Rp 0 1 0 .infinity)
    (hRpNeg : ∀ {X Y Z : Fe C} {Q : Point C}, Rp X Y Z Q → Rp X (-Y) Z (negPt Q))
    {P : Point C} (_hpn : C.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base) (hi : i < K.J) (hx : s.gpr .x19 = BitVec.ofNat 64 i)
    (hbits : ∀ t < 4 * K.J, s.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : TblOkR K C base Rp P 8 s)
    {sel : Prog isa} (hS : SelOkP K size sel) :
    WP isa (.seq sel (.block (negY K.M K.neg K.zero K.E.y K.bits))) s
      (EntryPostR K C base size Rp P k i s) := by
  have hn := hs.nowrap
  have hJ := hL.J
  have h0 := hL.n0
  obtain hmag := mag_le (nib_lt k i)
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hone_lt
  obtain ⟨-, -, -, -, exy, exz, eyz, hEo, -, -⟩ := hL.other_ne
  obtain wE : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.neg], x ∈ winWs K := fun x hx => winOther_ws K x (winE_mem x hx)
  obtain le : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.neg], x + 8 * K.M.n ≤ size := fun x hx =>
    hL.lay.le x (winOther_mem (winE_mem x hx))
  obtain al : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.neg], x % 8 = 0 := fun x hx =>
    hA.sl x (winOther_mem (winE_mem x hx))
  obtain xy := hL.apart₂ (wE K.E.x (by simp)) (wE K.E.y (by simp)) exy
  obtain xz := hL.apart₂ (wE K.E.x (by simp)) (wE K.E.z (by simp)) exz
  obtain yz := hL.apart₂ (wE K.E.y (by simp)) (wE K.E.z (by simp)) eyz
  obtain neN : ∀ x ∈ [K.E.x, K.E.y, K.E.z], x ≠ K.neg := fun x hx e => hEo x hx (by rw [e]; simp)
  obtain xneg := hL.apart₂ (wE K.E.x (by simp)) (wE K.neg (by simp)) (neN _ (by simp))
  obtain yneg := hL.apart₂ (wE K.E.y (by simp)) (wE K.neg (by simp)) (neN _ (by simp))
  obtain zneg := hL.apart₂ (wE K.E.z (by simp)) (wE K.neg (by simp)) (neN _ (by simp))
  -- The table's slots, apart from `E`.
  obtain hslot : ∀ c < 3, ∀ i' < 8, tblSlot K c i' + 8 * K.M.n ≤ size ∧ tblSlot K c i' % 8 = 0 := by
    intro c hc i' hi'
    rw [tblSlot_eq]
    obtain hm : K.tbl + 8 * K.M.n * (3 * i' + c) ∈ winSlots K := by
      simp only [winSlots, List.mem_append]; exact Or.inr (winTbl_mem K (by omega_using [hc, hi']))
    exact ⟨hL.lay.le _ hm, hA.sl _ hm⟩
  obtain hsep : ∀ x ∈ [K.E.x, K.E.y, K.E.z, K.neg], ∀ c < 3, ∀ i' < 8,
      tblSlot K c i' + 8 * K.M.n ≤ x ∨ x + 8 * K.M.n ≤ tblSlot K c i' := by
    intro x hx c hc i' hi'
    rw [tblSlot_eq]
    exact (hL.tbl_apart (List.mem_append_right _ (winE_mem x hx)) (i := 3 * i' + c) (by omega_using [hc, hi'])).symm
  obtain sub3 : ∀ o ∈ [K.E.x, K.E.y, K.E.z], o ∈ [K.E.x, K.E.y, K.E.z, K.neg] := by
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with h | h | h <;> simp [h]
  obtain hd : ∀ c < 3, ∀ o ∈ [K.E.x, K.E.y, K.E.z], ∀ i' < 8, tblSlot K c i' + 8 * K.M.n ≤ size ∧
      tblSlot K c i' % 8 = 0 ∧ (tblSlot K c i' + 8 * K.M.n ≤ o ∨ o + 8 * K.M.n ≤ tblSlot K c i') :=
    fun c hc o ho i' hi' => ⟨(hslot c hc i' hi').1, (hslot c hc i' hi').2,
      hsep o (sub3 o ho) c hc i' hi'⟩
  -- The selection.
  refine WP.seq (WP.mono (hS hL hA hs hi hx hbits) fun s₄ ⟨k₄, x0₄, x19₄, U₄, vx, vy, vz⟩ => ?_)
  obtain hs₄ : Scr s₄ base size := ⟨x0₄.trans hs.x0, k₄.wr ▸ hs.wr, hs.nowrap, hs.enc⟩
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ winW K := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [winW, List.mem_append, List.mem_map, List.mem_singleton]
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨_, wE _ (by simp), rfl⟩
    · exact Or.inl ⟨_, wE _ (by simp), rfl⟩
    · exact Or.inl ⟨_, wE _ (by simp), rfl⟩
    · exact Or.inl ⟨_, wE _ (by simp), rfl⟩
    · exact Or.inr rfl
  obtain U₄' : Unch base (winW K) s.mem s₄.mem := U₄.mono fun w hw => hEW w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h | h <;> simp [h])
  obtain hM₄ : ModOkA K.M size C.p s₄.mem base := hM.unch U₄' (winW_mo hL hM) hn
  obtain hz₄ : wordsVal s₄.mem base K.zero K.M.n = 0 := by
    rw [hL.ro_val U₄' hn (by simp [winRo]), hz]
  -- The entry's numbers, below `p`.
  obtain Ta := fun (h : mag (nib k i) ≠ 0) => hT (mag (nib k i)) (by omega_using [h]) hmag
  obtain hpt := tblSlot_pt K (mag (nib k i))
  obtain hEy₄ : wordsVal s₄.mem base K.E.y K.M.n < C.p := by
    rw [vy]; split
    · exact hone_lt
    · rename_i h; rw [hpt.2.1]; exact (Ta h).1 _ (by simp)
  -- The negation.
  rw [negY, List.append_assoc, WP.block_append_iff]
  obtain hneg := le K.neg (by simp)
  obtain hzl := hL.lay.le K.zero (winRo_slots K _ (by simp [winRo]))
  obtain W5 := sub_ok hs₄ hM₄ hA.mod (o := K.neg) (a := K.zero) (b := K.E.y) hneg hzl
    (le _ (by simp)) (al _ (by simp)) (hA.sl _ (winRo_slots K _ (by simp [winRo]))) (al _ (by simp))
    (by rw [hz₄]; exact hp0) hEy₄
  refine WP.mono W5 fun s₅ h₅ => ?_
  obtain ⟨k₅, e₅⟩ := h₅
  obtain hs₅ : Scr s₅ base size := ⟨(k₅.gpr _ (x0_not_clob _)).trans hs₄.x0, k₅.wr ▸ hs₄.wr,
    hs₄.nowrap, hs₄.enc⟩
  have U₅ := k₅.unch
  obtain U₄₅ : Unch base (winW K) s.mem s₅.mem := (U₄'.trans U₅).mono fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact hEW w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; grind)
  obtain hx₅ : s₅.gpr .x19 = BitVec.ofNat 64 i := by
    rw [k₅.gpr _ (x19_not_clob _), x19₄, hx]
  obtain hbits₅ : ∀ t < 4 * K.J, s₅.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0 :=
    fun t ht => by
      have := hL.bits
      rw [U₄₅.byte (fun w hw => by have := hL.bits_w w hw; omega_using [ht, this]) (by omega_using [hn, ht, this])]; exact hbits t ht
  rw [WP.block_append_iff]
  obtain W6 := signMask_ok hs₅ K.bits (k := k) (j := i) (N := 4 * K.J) (by omega_using [hi]) hL.bits hA.bits4 hx₅
    hbits₅
  refine WP.mono W6 fun s₆ h₆ => ?_
  obtain ⟨x₆, k₆⟩ := h₆
  obtain hs₆ := hs₅.of_keeps k₆ (by decide)
  obtain W7 := sel_ok (decide (nib k i < 8)) K.M.n hs₆ (by rw [x₆]; rfl) (o := K.E.y) (a := K.E.y)
    (b := K.neg) (le _ (by simp)) (le _ (by simp)) hneg (al _ (by simp)) (al _ (by simp))
    (al _ (by simp)) (Or.inl (Nat.le_refl _)) (by omega_using [yneg])
  refine WP.mono W7 fun s₇ h₇ => ?_
  obtain ⟨e₇, k₇, O₇⟩ := h₇
  have m₆ : s₆.mem = s₅.mem := k₆.mem
  obtain pt : ∀ x ∈ [(K.E.x, 8 * K.M.n), (K.E.z, 8 * K.M.n)], ∀ w ∈ [(K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], x.1 + x.2 ≤ w.1 ∨ w.1 + w.2 ≤ x.1 := by
    intro x hx w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hw
    rcases hx with rfl | rfl <;> rcases hw with rfl | rfl <;> dsimp only
    · exact xneg
    · exact hL.lay.tmp _ (winOther_mem (winE_mem _ (by simp)))
    · exact zneg
    · exact hL.lay.tmp _ (winOther_mem (winE_mem _ (by simp)))
  obtain lx := le K.E.x (by simp)
  obtain lz := le K.E.z (by simp)
  obtain ly := le K.E.y (by simp)
  obtain vx₇ : wordsVal s₇.mem base K.E.x K.M.n = wordsVal s₄.mem base K.E.x K.M.n := by
    rw [O₇.wordsVal (by omega_using [xy]) (by omega_using [hn, lx]), m₆,
      U₅.wordsVal (pt (K.E.x, 8 * K.M.n) (by simp)) (by omega_using [hn, lx])]
  obtain vz₇ : wordsVal s₇.mem base K.E.z K.M.n = wordsVal s₄.mem base K.E.z K.M.n := by
    rw [O₇.wordsVal (by omega_using [yz]) (by omega_using [hn, lz]), m₆,
      U₅.wordsVal (pt (K.E.z, 8 * K.M.n) (by simp)) (by omega_using [hn, lz])]
  obtain vy₅ : wordsVal s₅.mem base K.E.y K.M.n = wordsVal s₄.mem base K.E.y K.M.n :=
    U₅.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only
      · exact yneg
      · exact hL.lay.tmp _ (winOther_mem (winE_mem _ (by simp)))) (by omega_using [hn, ly])
  obtain vy₇ : wordsVal s₇.mem base K.E.y K.M.n = if decide (nib k i < 8) then
      (0 + C.p - wordsVal s₄.mem base K.E.y K.M.n) % C.p else wordsVal s₄.mem base K.E.y K.M.n := by
    rw [e₇, m₆, e₅, hz₄, vy₅]
  refine ⟨hs₆.of_keepRegs k₇ (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · rw [k₇.gpr _ (by decide), k₆.gpr _ (by decide), k₅.gpr _ (x19_not_clob _), x19₄]
  · have c1 : ∀ r ∈ clob K.M.n, r ∈ combClob K.M.n := fun r hr =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
    refine (((k₄.trans
      ((⟨k₅.gpr, k₅.rd, k₅.wr, k₅.sp⟩ : KeepRegs (clob K.M.n) s₄ s₅).mono c1)).trans
      ((Keeps.regs k₆).mono ?_)).trans (k₇.mono ?_))
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [combClob, clob]
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [combClob, clob]
  · refine ((U₄.trans (U₅.trans (m₆ ▸ O₇.unch))).mono ?_)
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    grind
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vx₇, vx]; split
      · exact hp0
      · rename_i h; rw [hpt.1]; exact (Ta h).1 _ (by simp)
    · rw [vy₇]; split
      · exact Nat.mod_lt _ hp0
      · exact hEy₄
    · rw [vz₇, vz]; split
      · exact hp0
      · rename_i h; rw [hpt.2.2]; exact (Ta h).1 _ (by simp)
  · -- The point: `[|d|]P` (`O` for `0`), reflected for a negative digit.
    obtain hR : Rp (toM C.p (2 ^ (64 * K.M.n)) (wordsVal s₄.mem base K.E.x K.M.n))
        (toM C.p (2 ^ (64 * K.M.n)) (wordsVal s₄.mem base K.E.y K.M.n))
        (toM C.p (2 ^ (64 * K.M.n)) (wordsVal s₄.mem base K.E.z K.M.n)) (mul (mag (nib k i)) P) := by
      rw [vx, vy, vz]
      by_cases h : mag (nib k i) = 0
      · simp only [h, ↓reduceIte, toM_zero, hone, mul_zero_pt']
        exact hRp0
      · simp only [h, ↓reduceIte]
        rw [hpt.1, hpt.2.1, hpt.2.2]
        exact (Ta h).2
    obtain ex : tmv C K.M.n base s₇ K.E.x = toM C.p (2 ^ (64 * K.M.n)) (wordsVal s₄.mem base K.E.x K.M.n) := by
      show toM _ _ _ = _; rw [vx₇]
    obtain ez : tmv C K.M.n base s₇ K.E.z = toM C.p (2 ^ (64 * K.M.n)) (wordsVal s₄.mem base K.E.z K.M.n) := by
      show toM _ _ _ = _; rw [vz₇]
    rw [ex, ez]
    unfold winPt
    by_cases h8 : 8 ≤ nib k i
    · have hy : tmv C K.M.n base s₇ K.E.y = toM C.p (2 ^ (64 * K.M.n)) (wordsVal s₄.mem base K.E.y K.M.n) := by
        show toM _ _ _ = _
        rw [vy₇, decide_eq_false (show ¬ nib k i < 8 by omega_using [h8])]; rfl
      rw [hy]
      simp only [h8, ↓reduceIte]
      have : mag (nib k i) = nib k i - 8 := by simp [mag, h8]
      rw [this] at hR
      exact hR
    · have hy : tmv C K.M.n base s₇ K.E.y = -toM C.p (2 ^ (64 * K.M.n)) (wordsVal s₄.mem base K.E.y K.M.n) := by
        show toM _ _ _ = _
        rw [vy₇, decide_eq_true (show nib k i < 8 by omega_using [h8])]
        simp only [↓reduceIte]
        rw [toM_sub (by omega_using [hEy₄]), toM_zero]
        grind
      rw [hy]
      simp only [h8, ↓reduceIte]
      have : mag (nib k i) = 8 - nib k i := by simp [mag, h8]
      rw [this] at hR
      exact hRpNeg hR

/-- The digit's entry, selected by `WinCfg.selOf K sl` (`SelOk`), and its `y`
negated for a negative digit. -/
theorem winEntryR_ok {K : WinCfg} {C : Curve} {base : Addr} {size k i : Nat} (hL : WinLay K size)
    (hA : WinA K) {Rp : Fe C → Fe C → Fe C → Point C → Prop} (hRp0 : Rp 0 1 0 .infinity)
    (hRpNeg : ∀ {X Y Z : Fe C} {Q : Point C}, Rp X Y Z Q → Rp X (-Y) Z (negPt Q))
    {P : Point C} (hpn : C.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base) (hi : i < K.J) (hx : s.gpr .x19 = BitVec.ofNat 64 i)
    (hbits : ∀ t < 4 * K.J, s.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : TblOkR K C base Rp P 8 s)
    {sl : Option (List Instr)} (hS : SelOk K size (WinCfg.selOf K sl)) :
    WP isa (.block (WinCfg.entry K sl)) s
      (EntryPostR K C base size Rp P k i s) := by
  rw [WinCfg.entry, WP.block_append_iff]
  exact WP.seq_iff.mp (winEntryRP_ok hL hA hRp0 hRpNeg hpn hone_lt hone hs hM hi hx hbits hz hT
    (sel := .block (WinCfg.selOf K sl)) hS)

/-- `winEntryR_ok` in projective coordinates. -/
theorem winEntry_ok {K : WinCfg} {C : Curve} {base : Addr} {size k i : Nat} (hL : WinLay K size)
    (hA : WinA K) (hC : Law C) {P : Point C} (hpn : C.p < 2 ^ (64 * K.M.n)) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base) (hi : i < K.J) (hx : s.gpr .x19 = BitVec.ofNat 64 i)
    (hbits : ∀ t < 4 * K.J, s.mem (off base (K.bits + t)) = if k.testBit t then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : TblOk K C base P 8 s) :
    WP isa (.block (digit K.bits ++ WinCfg.select K ++ negY K.M K.neg K.zero K.E.y K.bits)) s
      (EntryPostW K C base size P k i s) :=
  winEntryR_ok hL hA (rep_infinity' hC) Rep.negY hpn hone_lt hone hs hM hi hx hbits hz hT
    (sl := none) (selOk_default (Nat.lt_trans hone_lt hpn))

end VG.Proof.Weierstrass.AArch64
