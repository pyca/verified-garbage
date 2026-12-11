module

-- separate module: the signed comb's loop, generic over the curve and the comb (`TCombCfg`), which changes far less
-- often than `vg_<curve>_mul_base`'s proof (`MulBaseH`): kept apart, a change to either rebuilds only it.

public import VerifiedGarbage.Proof.Weierstrass.X86_64.HEntry
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombHJ
import VerifiedGarbage.Proof.Weierstrass.X86_64.FprogJ
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# Hamburg's signed comb with Jacobian additions on x86-64

`TCombCfg.combHJ` (`Impl/Weierstrass/X86_64/TCombHJ.lean`): the signed comb
of `TCombCfg.combH`, its entries as `hentry_ok` gives them (`E` represents
`[hDig B w s c i]P`, affine), but `A` a Jacobian triple (`InvJ`), each entry
added by the mixed addition (`maddJ_ok`, `InvJ.madd`) and each round but the
first starting with a doubling (`dblJ_ok`, `InvJ.dbl`). The mixed addition
needs `A` other than `O` and other than the entry: where the sums before and
after it differ modulo the order `n` of `P` from zero and each other
(`zmul_dvd`), which the caller proves for the scalars it cares about, those
where `g` holds (`HSafe`). The invariant (`HInvJ`) holds the point only
where `g` does; `combHJ_ok` gives `A = [hHi 0]P` in projective coordinates
there (`outJG_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open VG.Proof.Weierstrass.Window5 (zmul_dvd mul_zero_pt)
open Spec.Weierstrass

variable {C : Curve}

/-- The signed comb's invariant: `A` a Jacobian triple of `[z]P` where `g`
holds, `rbx = j`, and the table of bits (all `w J` bytes) and the tables
where the digits and the selection read them. -/
structure HInvJ (K : TCombCfg) (C : Curve) (base : Addr) (size B : Nat) (T : Addr)
    (ws : List (BitVec 64)) (P : Point C) (s₀ s : State) (g : Prop) (z : Int) (j : Nat) : Prop where
  scr : Scr s base size
  rbx : s.gpr .rbx = BitVec.ofNat 64 j
  keep : KeepRegs (powClob K.M.n) s₀ s
  unch : Unch base (tcombW K) s₀.mem s.mem
  mod : ModOkW K.M size C.p s.mem base
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s.mem base x K.M.n < C.p
  rep : g → InvJ C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) (zmul z P)
  bits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0
  tbl : TblMem s T ws
  tsym : s.syms K.tsym = T

/-- The sums of the comb never meet a multiple of `n` where `g` holds: before
the addition of comb `j - 1` of round `i` (`j < nc` in the first round, whose
last comb's entry `A` starts from), the sum is not `O`, and not the entry. -/
def HSafe (C : Curve) (B w st nc : Nat) (g : Prop) : Prop :=
  g → ∀ i < st, ∀ j, 1 ≤ j → j ≤ nc → (j < nc ∨ i + 1 < st) →
    ¬ (C.n : Int) ∣ (2 * hHi B w st nc (i + 1) + hPartT B w st nc i j) ∧
    ¬ (C.n : Int) ∣ (2 * hHi B w st nc (i + 1) + hPartT B w st nc i j - hDig B w st (j - 1) i)

theorem zmul_zero' (P : Point C) : zmul 0 P = .infinity := by
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, zmul_natCast, mul_zero_pt]

/-- `2 P = G` makes `P` other than `O`. -/
theorem ne_inf_of_dbl {P : Point C} (h : Spec.Weierstrass.add P P = G C) : P ≠ .infinity := fun e => by
  rw [e, add_infinity_infinity] at h
  simp [G] at h

/-- `InvJ` of a point other than `O` has `Z ≠ 0`. -/
theorem InvJ.z_ne {X Y Z : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) (hQ : Q ≠ .infinity) : Z ≠ 0 := by
  rcases h with ⟨hq, -⟩ | h
  · exact absurd hq hQ
  · cases Q with
    | infinity => exact absurd rfl hQ
    | affine x y => exact fun hz => h.1 (by rw [hz]; grind)

/-- The addition's slots, with `A` twice, are apart from what it writes. -/
theorem rcbApart_AA {K : TCombCfg} {size : Nat} (hL : TCombLay K size) : RcbApart K.S K.A K.A K.D :=
  ⟨hL.comb.add.nodup, fun x hx => hL.comb.add.apart x (by
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [TCombCfg.toComb])⟩

theorem rcbSl (K : TCombCfg) :
    ∀ x ∈ rcbW K.S K.D ++ rcbR K.S K.A K.E, x ∈ combSlots K.toComb := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [combSlots, List.mem_append, TCombCfg.toComb]; exact Or.inr hx
  · simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem

theorem rcbSlAA (K : TCombCfg) :
    ∀ x ∈ rcbW K.S K.D ++ rcbR K.S K.A K.A, x ∈ combSlots K.toComb := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [combSlots, List.mem_append, TCombCfg.toComb]; exact Or.inr hx
  · simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem

/-- What the addition (`maddJ`) or the doubling (`dblJ`) into `D` keeps:
the comb's slots but `D`'s, its temporaries' and the temporary area. -/
theorem progKeep_combW {K : TCombCfg} {base : Addr} {s s' : State}
    (P : ProgKeep K.M base (rcbW K.S K.D) s s') : Unch base (combW K.toComb) s.mem s'.mem :=
  P.unch.mono fun w hw => by
    simp only [combW, List.mem_append, List.mem_map, List.mem_singleton] at hw ⊢
    rcases hw with ⟨y, hy, rfl⟩ | h
    · exact Or.inl ⟨y, by simp only [combWs, List.mem_append, TCombCfg.toComb]; exact Or.inr hy, rfl⟩
    · exact Or.inr (by rw [h]; rfl)

/-- `A = D` (a copy): the invariant from `D` a Jacobian triple of `[z']P`
where `g` holds. -/
theorem copyD_ok {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s s₄ : State} {g : Prop} {z' : Int} {j : Nat} (hL : TCombLay K size)
    (hs₄ : Scr s₄ base size) (hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 j)
    (hk : KeepRegs (powClob K.M.n) s₀ s₄) (hU₀ : Unch base (tcombW K) s₀.mem s.mem)
    (hU : Unch base (combW K.toComb) s.mem s₄.mem) (hM : ModOkW K.M size C.p s.mem base)
    (hDlt : ∀ x ∈ [K.D.x, K.D.y, K.D.z], wordsVal s₄.mem base x K.M.n < C.p)
    (hD : g → InvJ C (tmv C K.M.n base s₄ K.D.x) (tmv C K.M.n base s₄ K.D.y) (tmv C K.M.n base s₄ K.D.z)
      (zmul z' P))
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hTb : TblMem s T ws) (hts : s₄.syms K.tsym = T) (hrw : s₄.rd = s.rd ∧ s₄.wr = s.wr)
    (hout : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    WP isa (.block (copyPt K.M.n K.A K.D)) s₄ fun s' => HInvJ K C base size B T ws P s₀ s' g z' j := by
  have hn := hs₄.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  refine WP.mono_syms (copyPt_ok hs₄ (n := K.M.n) (o := K.A) (a := K.D) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₅ ⟨ex₅, ey₅, ez₅, k₅, O₅⟩ sy₅ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  obtain hb₅ : s₅.gpr .rbx = BitVec.ofNat 64 j := by rw [k₅.gpr _ (by decide), hb₄]
  obtain U₆ : Unch base (combW K.toComb) s₄.mem s₅.mem := O₅.mono (combSelW_A_sub (K := K.toComb))
  obtain U : Unch base (combW K.toComb) s.mem s₅.mem := (hU.trans U₆).mono fun w hw => by
    simp only [List.mem_append] at hw; rcases hw with h | h <;> exact h
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hmoW := tcombW_mo hL hM
  refine ⟨hs₅, hb₅, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [sy₅]; exact hts⟩
  · exact hk.trans (k₅.mono fun r hr => clob_powClob _ (by
      simp only [List.mem_singleton] at hr; subst hr; simp [clob]))
  · exact (hU₀.trans U).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  · exact hM.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₅]; exact hDlt _ (by simp)
    · rw [ey₅]; exact hDlt _ (by simp)
    · rw [ez₅]; exact hDlt _ (by simp)
  · have e : ∀ {x y : Nat}, wordsVal s₅.mem base x K.M.n = wordsVal s₄.mem base y K.M.n →
        tmv C K.M.n base s₅ x = tmv C K.M.n base s₄ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [e ex₅, e ey₅, e ez₅]
    exact hD
  · intro t ht
    rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
    exact hbits t ht
  · exact TblMem.of_unch hTb (by rw [k₅.rd, k₅.wr, hrw.1, hrw.2]) U
      (fun w hw => tcombW_size hL hM w (List.mem_append_left _ hw)) hout

/-- The counter tested. -/
theorem HInvJ.test {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s : State} {g : Prop} {z : Int} {j : Nat} (hj64 : j < 2 ^ 64)
    (hI : HInvJ K C base size B T ws P s₀ s g z j) :
    WP isa (.block [.alu .test .rbx (.reg .rbx)]) s fun s' =>
      HInvJ K C base size B T ws P s₀ s' g z j ∧ s'.zf = some (decide (j = 0)) := by
  refine WP.mono_syms (testRbx_ok s hj64 hI.rbx) fun t ⟨z₆, k⟩ sy => ?_
  have m : t.mem = s.mem := k.2.1
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  refine ⟨⟨hI.scr.of_keeps k (by decide), by rw [k.1 _ (by decide)]; exact hI.rbx,
    hI.keep.trans ((Keeps.regs k).mono fun r hr => absurd hr List.not_mem_nil), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, fun x hx => by rw [m]; exact hI.lt x hx, by rw [e, e, e]; exact hI.rep,
    fun q hq => by rw [m]; exact hI.bits q hq, hI.tbl.unch (by rw [k.2.2.1, k.2.2.2]) fun _ _ _ _ => by rw [m],
    by rw [sy]; exact hI.tsym⟩, z₆⟩

/-- The invariant with `rbx = v`. -/
theorem HInvJ.movRbx {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s : State} {g : Prop} {z : Int} {j v : Nat} (hv : v < 2 ^ 31)
    (hI : HInvJ K C base size B T ws P s₀ s g z j) :
    WP isa (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 v))]) s fun t => HInvJ K C base size B T ws P s₀ t g z v := by
  refine WP.mono_syms (movRbx_ok s hv) fun t ⟨b, k⟩ sy => ?_
  have m : t.mem = s.mem := k.2.1
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  exact ⟨hI.scr.of_keeps k (by decide), b, hI.keep.trans ((Keeps.regs k).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, fun x hx => by rw [m]; exact hI.lt x hx, by rw [e, e, e]; exact hI.rep,
    fun q hq => by rw [m]; exact hI.bits q hq, hI.tbl.unch (by rw [k.2.2.1, k.2.2.2]) fun _ _ _ _ => by rw [m],
    by rw [sy]; exact hI.tsym⟩

/-- Comb `j - 1` of round `i`: its entry added to `A` by the mixed addition,
where `g` holds the sum before it neither `O` nor the entry. -/
theorem stepHJ_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hM3 : AM3 C) (hO : PrimeOrder C)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st (j - 1) i))
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j) :
    WP isa (K.stepHJ st i).inline s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (z + hDig B K.w st (j - 1) i) (j - 1) ∧ s'.zf = some (decide (j - 1 = 0)) := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hP := hV.hamb.onP
  obtain hP0 := ne_inf_of_dbl hV.hamb.dbl
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hJ] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  show WP isa (.seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit st i)) (.seq K.selectL (.seq (.block (K.hnegY st i))
    (.seq (fprogB K.M (maddJ K.S K.A K.E K.D)).inline
      (.block (copyPt K.M.n K.A K.D ++ [.alu .test .rbx (.reg .rbx)])))))) s _
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (decRbx_ok s hj (by omega_using [hjn, hnc64]) hI.rbx) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hM₁ : ModOkW K.M size C.p s₁.mem base := by rw [hm₁]; exact hI.mod
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hI.bits t ht
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, hI.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain hT : s₁.syms K.tsym = T := by rw [sy₁]; exact hI.tsym
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hI.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentry_ok hL hC hV hpn hs₁ hM₁ hJ hws hi (c := j - 1) (by omega_using [hjn, hj]) b₁ hbits₁ hz
      hT hTM h10)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_))
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    rw [← hm₁]; exact E₃.unch.mono hEW
  obtain hmoW := tcombW_mo hL hI.mod
  obtain hM₃ : ModOkW K.M size C.p s₃.mem base :=
    hI.mod.unch U₁₃ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by rw [← hm₁]; exact hL.comb.wordsVal_entry hsz E₃.unch x hx
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem :=
    (hI.unch.trans U₁₃).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact List.mem_append_left _ hw
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U₃.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  obtain hlt₃ : ∀ x ∈ rcbR K.S K.A K.E, wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
    · exact E₃.lt _ (by simp)
  obtain hSl := rcbSl K
  obtain I₃ : Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.S K.A K.E) (tmv C K.M.n base s₃) s₃ :=
    ⟨E₃.scr, hM₃, fun x hx => hSl x (List.mem_append_right _ hx), hlt₃, fun _ _ => rfl⟩
  refine WP.seq (WP.mono_syms (maddJ_ok hL.comb.lay hV.unit hL.comb.add hSl I₃ (fun _ h => h))
    fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_)
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  have hs₄ := I₄.scr
  obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 (j - 1) := by
    rw [P₄.gpr _ (rbx_not_clob _), E₃.keep.gpr _ (rbx_not_clob _), b₁]
  obtain U₄ : Unch base (combW K.toComb) s₃.mem s₄.mem := progKeep_combW P₄
  obtain hAE₄ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.x, K.E.y, K.E.z],
      wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base x K.M.n := hL.comb.wordsVal_add hsz P₄.unch
  obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ [K.D.x, K.D.y, K.D.z] ++ rcbR K.S K.A K.E :=
    fun _ hx => List.mem_append_left _ hx
  obtain c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
  obtain c₃ : KeepRegs (powClob K.M.n) s₁ s₃ := E₃.keep.mono clob_powClob
  obtain c₄ : KeepRegs (powClob K.M.n) s₃ s₄ :=
    (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s₃ s₄).mono clob_powClob
  rw [WP.block_append_iff]
  refine WP.mono (copyD_ok (B := B) (T := T) (z' := z + hDig B K.w st (j - 1) i) hL hs₄ hb₄ (hI.keep.trans (c₁.trans (c₃.trans c₄))) hI.unch
      ((U₁₃.trans U₄).mono fun w hw => by simp only [List.mem_append] at hw; rcases hw with h | h <;> exact h)
      hI.mod (fun x hx => I₄.lt x (hDv x hx)) ?_ hI.bits hI.tbl
      (by rw [sy₄, sy₃, sy₂, sy₂', sy₁]; exact hI.tsym)
      ⟨by rw [P₄.rd, E₃.keep.rd, k₁.2.2.1], by rw [P₄.wr, E₃.keep.wr, k₁.2.2.2]⟩ hF.out)
    fun s₅ I₅ => I₅.test (by omega_using [hjn, hnc64])
  -- The point.
  intro hg
  obtain ⟨hn0, hne⟩ := hsafe hg
  have hErep := E₃.rep
  rw [E₃.z] at hErep
  obtain hQa := Rep.eq_affine hC hErep
  obtain hD : (tmv C K.M.n base s₄ K.D.x, tmv C K.M.n base s₄ K.D.y, tmv C K.M.n base s₄ K.D.z) =
      maddJF (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y) (tmv C K.M.n base s₃ K.A.z)
        (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) := by
    rw [← t₄]
    show (toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp))]
  obtain hrepA : InvJ C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y)
      (tmv C K.M.n base s₃ K.A.z) (zmul z P) := by
    rw [tA _ (by simp), tA _ (by simp), tA _ (by simp)]; exact hI.rep hg
  obtain hQ0 : zmul z P ≠ .infinity := fun e => hn0 (by
    have := zmul_dvd hC hO hP hP0 (a := z) (b := 0) (by rw [e, zmul_zero']); simpa using this)
  obtain hne' : zmul z P ≠ zmul (hDig B K.w st (j - 1) i) P := fun e => hne (zmul_dvd hC hO hP hP0 e)
  obtain hon : onCurve C (zmul (hDig B K.w st (j - 1) i) P) = true := hC.onCurve_zmul hP _
  rw [hQa] at hon hne'
  obtain h := InvJ.madd hC hM3 (hC.onCurve_zmul hP z) hon hrepA (InvJ.z_ne hrepA hQ0) hne'
  rw [← hD, ← hQa, hC.add_zmul hP] at h
  exact h

/-- `A = 2 A`, by the Jacobian doubling into `D` and a copy. -/
theorem dblHJ_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hM3 : AM3 C)
    (hV : HVals K C P nc st tbl) {s₀ : State}
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {g : Prop} {j : Nat} {z : Int} {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j) :
    WP isa K.dblHJ.inline s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g (2 * z) j := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hP := hV.hamb.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  show WP isa (.seq (fprogB K.M (dblJ K.S K.A K.D)).inline (.block (copyPt K.M.n K.A K.D))) s _
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => hI.unch.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain hlt : ∀ x ∈ rcbR K.S K.A K.A, wordsVal s.mem base x K.M.n < C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    all_goals exact hI.lt _ (by simp)
  obtain hSl := rcbSlAA K
  obtain I : Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.S K.A K.A) (tmv C K.M.n base s) s :=
    ⟨hI.scr, hI.mod, fun x hx => hSl x (List.mem_append_right _ hx), hlt, fun _ _ => rfl⟩
  refine WP.seq (WP.mono_syms (dblJ_ok hL.comb.lay hV.unit (rcbApart_AA hL) hSl I (fun _ h => h))
    fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_)
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  obtain hDv : ∀ x ∈ [K.D.x, K.D.y, K.D.z], x ∈ [K.D.x, K.D.y, K.D.z] ++ rcbR K.S K.A K.A :=
    fun _ hx => List.mem_append_left _ hx
  refine copyD_ok (B := B) (T := T) hL I₄.scr (by rw [P₄.gpr _ (rbx_not_clob _)]; exact hI.rbx)
    (hI.keep.trans ((⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s s₄).mono clob_powClob)) hI.unch
    (progKeep_combW P₄) hI.mod (fun x hx => I₄.lt x (hDv x hx)) (fun hg => ?_) hI.bits hI.tbl
    (by rw [sy₄]; exact hI.tsym) ⟨P₄.rd, P₄.wr⟩ hF.out
  obtain hD : (tmv C K.M.n base s₄ K.D.x, tmv C K.M.n base s₄ K.D.y, tmv C K.M.n base s₄ K.D.z) =
      dblJF (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z) := by
    rw [← t₄]
    show (toM _ _ _, toM _ _ _, toM _ _ _) = _
    rw [I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp)), I₄.val _ (hDv _ (by simp))]
  obtain h := InvJ.dbl' hC hM3 (hC.onCurve_zmul hP z) (hI.rep hg) hD
  rwa [hC.add_zmul hP, ← Int.two_mul] at h

/-- A round's combs from `n` down: their entries added to `A`. -/
theorem roundLoopJ_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hM3 : AM3 C) (hO : PrimeOrder C)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10)
    {g : Prop} (hsafe : HSafe C B K.w st nc g) {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc)
    (htop : n < nc ∨ i + 1 < st) {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i n) n) :
    WP isa (.loop (K.stepHJ st i).inline .ne) s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i) 0 :=
  countLoop_ok (Inv := fun j s => HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i j) j) (n := n)
    (fun j s h1 h2 I => WP.mono (stepHJ_ok hL hC hM3 hO hV hpn hF hJ hws hi h10 h1 (Nat.le_trans h2 hnn)
      (fun hg => hsafe hg i hi j h1 (Nat.le_trans h2 hnn) (by omega_using [h2, htop])) I) fun s' ⟨I', z'⟩ => by
        refine ⟨?_, z'⟩
        have e : 2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i =
            2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun s I => by rw [hPartT_zero] at I; exact I) hn1 hI

/-- The rounds `i - 1` down to `0`, each after a doubling: from `A = [hHi i]P`,
`A = [hHi 0]P` (where `g` holds). -/
theorem roundsHJ_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hM3 : AM3 C) (hO : PrimeOrder C)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (h10 : K.M.n ≤ 10) (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31)
    {g : Prop} (hsafe : HSafe C B K.w st nc g) :
    ∀ i, i < st → ∀ {j : Nat} {s : State},
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g (hHi B K.w st nc i) j →
      WP isa (K.roundsHJ st i).inline s fun s' => ∃ j',
        HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g (hHi B K.w st nc 0) j'
  | 0, _, j, s, hI => WP.block_nil ⟨j, hI⟩
  | i + 1, hi, j, s, hI => by
    obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hi])
    show WP isa (.seq K.dblHJ.inline (.seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st)))])
      (.seq (.loop (K.stepHJ st i).inline .ne) (K.roundsHJ st i).inline))) s _
    rw [hJd]
    refine WP.seq (WP.mono (dblHJ_ok hL hC hM3 hV hF hI) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (I₁.movRbx hnc31) fun s₂ I₂ => ?_)
    obtain I₂' : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₂ g
        (2 * hHi B K.w st nc (i + 1) + hPartT B K.w st nc i nc) nc := by
      rw [hPartT_top, Int.add_zero]; exact I₂
    refine WP.seq (WP.mono (roundLoopJ_ok hL hC hM3 hO hV hpn hF hJ hws (by omega_using [hi]) h10 hsafe
      hnc1 (Nat.le_refl _) (Or.inr hi) I₂') fun s₃ I₃ => ?_)
    rw [show 2 * hHi B K.w st nc (i + 1) + hRound B K.w st nc i = hHi B K.w st nc i by
      rw [hHi_step (r := i) (by omega_using [hi])]; omega_using []] at I₃
    exact roundsHJ_ok hL hC hM3 hO hV hpn hF hJ hws h10 hnc1 hnc31 hsafe i (by omega_using [hi]) I₃

/-- `[hHi 0]P` into `A`, in projective coordinates where `g` holds, by the
signed comb with Jacobian additions (`combHJ`), from the bits of `B` at
`K.bits` (`w J` of them); only `powClob` and `tcombW` change. -/
theorem combHJ_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hM3 : AM3 C) (hO : PrimeOrder C)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size)
    (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixed K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hkb : K.kbytes = K.w * K.J) (hws : K.w * st < 2 ^ 31) (h10 : K.M.n ≤ 10)
    (hst : 1 ≤ st) (hnc2 : 2 ≤ nc) (hnc31 : nc < 2 ^ 31) {g : Prop} (hsafe : HSafe C B K.w st nc g) :
    WP isa (K.combHJ st).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P)) := by
  have hn := hs.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hst])
  show WP isa (.seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st - 1)))] ++ K.hdigit st (st - 1)))
    (.seq K.selectL (.seq (.block (K.hnegY st (st - 1) ++ copyPt K.M.n K.A K.E))
    (.seq (.loop (K.stepHJ st (st - 1)).inline .ne) (.seq (K.roundsHJ st (st - 1)).inline
    (.seq (.block K.outFix) (fprogB K.cold K.outOps).inline)))))) s _
  rw [hJd]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok s (v := nc - 1) (by omega_using [hnc31])) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by rw [hm₁]; exact hF.bits t (by rw [hkb]; exact ht)
  obtain hTM₁ : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hF.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentry_ok hL hC hV hpn hs₁ (by rw [hm₁]; exact hM) hJ hws (i := st - 1) (by omega_using [hst])
      (c := nc - 1) (by omega_using [hnc2]) b₁ hbits₁ (by rw [hm₁]; exact hF.zero) (by rw [sy₁]; exact hF.tsym)
      hTM₁ h10)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => ?_)
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_
  refine WP.mono_syms (copyPt_ok E₃.scr (n := K.M.n) (o := K.A) (a := K.E) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₄ ⟨ex₄, ey₄, ez₄, k₄, O₄⟩ sy₄ => ?_
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U : Unch base (combW K.toComb) s.mem s₄.mem := by
    rw [← hm₁]
    exact (E₃.unch.mono hEW).trans (O₄.mono (combSelW_A_sub (K := K.toComb))) |>.mono fun w hw => by
      rcases List.mem_append.mp hw with h | h <;> exact h
  obtain hmoW := tcombW_mo hL hM
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hs₄ := E₃.scr.of_keepRegs k₄ (by decide)
  obtain I₄ : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s s₄ g
      (2 * hHi B K.w st nc (st - 1 + 1) + hPartT B K.w st nc (st - 1) (nc - 1)) (nc - 1) := by
    rw [Nat.sub_add_cancel hst, hHi_top, Int.mul_zero, Int.zero_add,
      hPartT_step (by omega_using [hnc2]) (Nat.le_refl _), hPartT_top, Int.add_zero]
    refine ⟨hs₄, by rw [k₄.gpr _ (by decide), E₃.keep.gpr _ (rbx_not_clob _), b₁], ?_,
      (Unch.mono U fun w hw => List.mem_append_left _ hw), hM.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn,
      fun x hx => ?_, fun _ => ?_, fun t ht => ?_, ?_, by rw [sy₄, sy₃, sy₂, sy₂', sy₁]; exact hF.tsym⟩
    · have c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
      exact c₁.trans ((E₃.keep.mono clob_powClob).trans (k₄.mono fun r hr => clob_powClob _ (by
        simp only [List.mem_singleton] at hr; subst hr; simp [clob])))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [ex₄]; exact E₃.lt _ (by simp)
      · rw [ey₄]; exact E₃.lt _ (by simp)
      · rw [ez₄]; exact E₃.lt _ (by simp)
    · have e : ∀ {x y : Nat}, wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base y K.M.n →
          tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
      rw [e ex₄, e ey₄, e ez₄]
      exact InvJ.of_rep01 E₃.rep (Or.inl E₃.z)
    · rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
      exact hF.bits t (by rw [hkb]; exact ht)
    · exact TblMem.of_unch hF.tbl (by rw [k₄.rd, k₄.wr, E₃.keep.rd, E₃.keep.wr, k₁.2.2.1, k₁.2.2.2]) U
        (fun w hw => tcombW_size hL hM w (List.mem_append_left _ hw)) hF.out
  refine WP.seq (WP.mono (roundLoopJ_ok hL hC hM3 hO hV hpn hF hJ hws (by omega_using [hst]) h10 hsafe
    (by omega_using [hnc2]) (by omega_using []) (Or.inl (by omega_using [hnc2])) I₄) fun s₅ I₅ => ?_)
  rw [show 2 * hHi B K.w st nc (st - 1 + 1) + hRound B K.w st nc (st - 1) = hHi B K.w st nc (st - 1) by
    rw [hHi_step (r := st - 1) (by omega_using [hst])]; omega_using []] at I₅
  refine WP.seq (WP.mono (roundsHJ_ok hL hC hM3 hO hV hpn hF hJ hws h10 (by omega_using [hnc2]) hnc31 hsafe
    (st - 1) (by omega_using [hst]) I₅) fun s₆ ⟨_, I₆⟩ => ?_)
  exact outJG_ok hL hC hV.unit hV.one_lt hV.one hpn hs hM hF.zero ⟨I₆.scr, I₆.keep, I₆.unch, I₆.lt, I₆.rep⟩

end VG.Proof.Weierstrass.X86_64
