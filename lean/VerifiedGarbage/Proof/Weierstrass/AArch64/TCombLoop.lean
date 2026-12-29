module

-- separate module: the comb of many rounds, generic over the curve and the comb (`TCombCfg`), whose
-- one user binds it to ECDSA's frame, which changes with that and not with this.

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombLoop
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombHJ
public import VerifiedGarbage.Proof.Weierstrass.HambDown
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.CombFrame
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJStep
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import Mathlib.Tactic.ClearExcept

/-!
# Hamburg's signed comb with XYZZ additions, as one loop of rounds, on AArch64

The steps of `Impl/Weierstrass/AArch64/TCombLoop.lean`, which the loops of `TCombLoopW.lean` and
`TCombLoopC.lean` run: the entries are `hentryBy_ok`'s, for the round in `x21`. The invariant (`LInv`) says nothing of `A` until the first entry is
loaded (`live`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

variable {C : Curve}

/-! ## The digits of the round in `x21` -/

theorem winIndexR_ok (s : State) {base : Addr} {size w c i : Nat} (hs : Scr s base size) (hw : w < 65536)
    (hx : s.gpr .x19 = BitVec.ofNat 64 c) (hi : s.gpr .x21 = BitVec.ofNat 64 i) :
    WP isa (.block (TCombCfg.winIndexR w)) s fun t =>
      t.gpr .x16 = off base (i + w * c) ∧ Keeps [.x16] s t := by
  rw [TCombCfg.winIndexR, WP.block_append_iff]
  refine WP.mono (winIndex_ok s hs hw hx) fun a ⟨a16, ka⟩ => ?_
  have h20 : a.gpr .x21 = BitVec.ofNat 64 i := by rw [ka.gpr _ (by decide), hi]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, a16, h20, RegUpd.gpr_write_self,
    Option.some.injEq, exists_eq_left', Size.bits, BitVec.setWidth_eq]
  refine ⟨?_, fun r hr => ?_, ka.mem, ka.rd, ka.wr, ka.sp⟩
  · rw [off, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact congrArg (base + ·) (congrArg _ (Nat.add_comm _ _))
  · rw [← ka.gpr r hr]
    simp only [List.mem_singleton] at hr
    exact RegUpd.gpr_write_of_ne _ _ _ hr

theorem hdigitR_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 2 ≤ K.w) (hw : K.w < 9) (hws : K.w * st < 65536) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size) (hb4 : K.bits + K.w * st ≤ 4096)
    (hx : s.gpr .x19 = BitVec.ofNat 64 c) (hx' : s.gpr .x21 = BitVec.ofNat 64 i)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hdigitR st)) s fun t =>
      t.gpr .x2 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧ Keeps [.x2, .x3, .x4, .x16] s t := by
  rw [TCombCfg.hdigitR, WP.block_append_iff]
  refine WP.mono (winIndexR_ok s hs hws hx hx') fun a ⟨a16, ka⟩ => ?_
  refine WP.mono (hdigitAt_ok K (hs.of_keeps ka (by decide)) (i := 0) hw1 hw rfl hi hc hN hb4 a16
    fun q hq => by rw [ka.mem]; exact hbits q hq) fun t ⟨h, k⟩ => ⟨h, ?_⟩
  exact (ka.mono fun r hr => by simp at hr; simp [hr]).trans (k.mono fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; clear * - hr; grind)

theorem hsignMaskR_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    {B st i c N : Nat} (hw1 : 1 ≤ K.w) (hws : K.w * st < 65536) (hi : i < st)
    (hc : K.w * st * c + K.w * st ≤ N) (hN : K.bits + N ≤ size) (hb4 : K.bits + K.w * st ≤ 4096)
    (hx : s.gpr .x19 = BitVec.ofNat 64 c) (hx' : s.gpr .x21 = BitVec.ofNat 64 i)
    (hbits : ∀ q < N, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) :
    WP isa (.block (K.hsignMaskR st)) s fun t =>
      t.gpr .x3 = bmask (!hTop B K.w st c i) ∧ Keeps [.x3, .x16] s t := by
  rw [TCombCfg.hsignMaskR, WP.block_append_iff]
  refine WP.mono (winIndexR_ok s hs hws hx hx') fun a ⟨a16, ka⟩ => ?_
  refine WP.mono (hsignAt_ok K (hs.of_keeps ka (by decide)) (i := 0) hw1 rfl hi hc hN hb4 a16
    fun q hq => by rw [ka.mem]; exact hbits q hq) fun t ⟨h, k⟩ => ⟨h, ?_⟩
  exact (ka.mono fun r hr => by simp at hr; simp [hr]).trans (k.mono fun r hr => by simp at hr; simp [hr])

/-! ## The counters -/

/-- `packR`. -/
theorem packR_ok {s : State} {c i : Nat} (hx : s.gpr .x19 = BitVec.ofNat 64 c) (hx' : s.gpr .x21 = BitVec.ofNat 64 i) :
    WP isa (.block TCombCfg.packR) s fun t => t.gpr .x19 = BitVec.ofNat 64 (c + 4096 * i) ∧ Keeps [.x19] s t := by
  apply WP.of_runBlock
  simp only [TCombCfg.packR, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hx, hx',
    show 12 < Size.x.bits by decide, ite_true, RegUpd.gpr_write_self, Option.some.injEq, exists_eq_left', Size.bits,
    BitVec.setWidth_eq, RegShift.eval]
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega_using []
  · simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]

/-- `unpackR` undoes `packR`. -/
theorem unpackR_ok {s : State} {c i : Nat} (hc : c < 4096) (hi : i < 4096)
    (hx : s.gpr .x19 = BitVec.ofNat 64 (c + 4096 * i)) :
    WP isa (.block TCombCfg.unpackR) s fun t =>
      t.gpr .x21 = BitVec.ofNat 64 i ∧ t.gpr .x19 = BitVec.ofNat 64 c ∧ Keeps [.x21, .x19] s t := by
  apply WP.of_runBlock
  simp only [TCombCfg.unpackR, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hx,
    show 12 < Size.x.bits by decide, Nat.reduceLeDiff, Nat.reduceAdd, and_self, ite_true, ite_false, reduceCtorEq,
    RegUpd.gpr_write, Option.some.injEq, exists_eq_left', Size.bits, BitVec.setWidth_eq]
  refine ⟨?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega_using [hc, hi]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    omega_using [hc, hi]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- `x21 = v`, for `v < 2¹⁶`. -/
theorem setRound_ok (s : State) {v : Nat} (hv : v < 2 ^ 16) :
    WP isa (.block [.movz .x .x21 (BitVec.ofNat 16 v) 0]) s fun t =>
      t.gpr .x21 = BitVec.ofNat 64 v ∧ Keeps [.x21] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write_self, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.setWidth_eq, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    omega_using [hv]
  · simp only [List.mem_singleton] at hr
    exact RegUpd.gpr_write_of_ne _ _ _ hr

theorem x21_tcombClob (n : Nat) : Reg.x21 ∈ tcombClob n := by simp [tcombClob]

/-! ## What the comb reads, and its invariant -/

/-- What the comb reads and never writes: the curve's `a`, zero, the bits of `B`, and the words `ws`
of the table at the static's address `T`. -/
structure HFixedL (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (s₀ : State) (B : Nat)
    (T : Addr) (ws : List (BitVec 64)) : Prop where
  a : tmv C K.M.n base s₀ K.S.a = Fin.ofNat C.p C.a
  ro_lt : ∀ x ∈ combRo K.toComb, wordsVal s₀.mem base x K.M.n < C.p
  zero : wordsVal s₀.mem base K.zero K.M.n = 0
  bits : ∀ q < K.w * K.J, s₀.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0
  tsym : s₀.syms K.tsym = T
  tbl : TblMem s₀ T ws
  out : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)

/-- What the comb reads holds after any change of what it writes. -/
theorem HFixedL.of_unch {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    (hL : TCombLay K size) (hkb : K.kbytes = K.w * K.J) {s₀ s : State} (hF : HFixedL K C base size s₀ B T ws)
    (hs : Scr s₀ base size) (hM : ModOkA K.M size C.p s₀.mem base) (U : Unch base (tcombW K) s₀.mem s.mem)
    (hsy : s.syms = s₀.syms) (hrw : s.rd ++ s.wr = s₀.rd ++ s₀.wr) : HFixedL K C base size s B T ws := by
  have hn := hs.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain hzw0 : K.zw = 0 := by unfold TCombCfg.zw; rw [hkb, Nat.sub_self]
  have hbl := hL.bits
  refine ⟨?_, fun x hx => by rw [hro x hx]; exact hF.ro_lt x hx, by rw [hro _ (by tcomb_mem)]; exact hF.zero,
    fun q hq => ?_, by rw [hsy]; exact hF.tsym, TblMem.of_unch hF.tbl hrw U (tcombW_size hL hM) hF.out, hF.out⟩
  · show toM _ _ _ = _; rw [hro _ (by tcomb_mem)]; exact hF.a
  · rw [U.byte (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact combW_bits hL hq w hw
        · rw [List.mem_singleton.mp hw, hzw0]; omega_using []) (by rw [hkb] at hbl; omega_using [hbl, hq, hn])]
    exact hF.bits q hq

/-- The comb's invariant: comb `j` (`x19`), only what the comb writes changed since
`s₀`, and once an entry is loaded (`live`), `(A, zzz)` XYZZ coordinates of `[z]P` where `g` holds. -/
structure LInv (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (s₀ s : State)
    (g live : Prop) (z : Int) (j : Nat) : Prop where
  scr : Scr s base size
  x19 : s.gpr .x19 = BitVec.ofNat 64 j
  keep : KeepRegs (tcombClob K.M.n) s₀ s
  unch : Unch base (tcombW K) s₀.mem s.mem
  mod : ModOkA K.M size C.p s.mem base
  syms : s.syms = s₀.syms
  lt : live → ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], wordsVal s.mem base x K.M.n < C.p
  rep : live → g → InvZ C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
    (tmv C K.M.n base s K.zzz) (zmul z P)

/-- A live invariant is `HInvZ`'s, from the state itself. -/
theorem LInv.toZ {K : TCombCfg} {base : Addr} {size : Nat} {P : Point C} {s₀ s : State} {g live : Prop}
    {z : Int} {j : Nat} (hI : LInv K C base size P s₀ s g live z j) (hl : live) :
    HInvZ K C base size P s s g z j :=
  ⟨hI.scr, hI.x19, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Unch.refl _ _ _, hI.mod, hI.lt hl, hI.rep hl, rfl⟩

/-- Registers alone changed. -/
theorem LInv.of_keeps {K : TCombCfg} {base : Addr} {size : Nat} {P : Point C} {s₀ s t : State} {g live : Prop}
    {z : Int} {j j' : Nat} {X : List Reg} (hI : LInv K C base size P s₀ s g live z j) (k : Keeps X s t)
    (hX : ∀ r ∈ X, r ∈ tcombClob K.M.n) (h0 : Reg.x0 ∉ X) (hx : t.gpr .x19 = BitVec.ofNat 64 j')
    (sy : t.syms = s.syms) : LInv K C base size P s₀ t g live z j' := by
  have m : t.mem = s.mem := k.mem
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  exact ⟨hI.scr.of_keeps k h0, hx, hI.keep.trans ((Keeps.regs k).mono hX), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, sy.trans hI.syms, by rw [m]; exact hI.lt, by rw [e, e, e, e]; exact hI.rep⟩

/-! ## The steps -/

/-- What every step of the comb needs. -/
structure HCombL (K : TCombCfg) (C : Curve) (size nc st : Nat) (P : Point C)
    (tbl : List (List (Nat × Nat))) : Prop where
  O : HOk K C size nc st
  V : HVals K C P nc st tbl
  ord : ZDvd C P
  kb : K.kbytes = K.w * K.J
  nc1 : 1 ≤ nc
  st1 : 1 ≤ st
  sum : nc + st ≤ 4096
  /-- An entry's selection and negation leave `x21`, the round, alone. -/
  quiet : Quiet K .x21

theorem HCombL.Jdiv {K : TCombCfg} {size nc st : Nat} {P : Point C} {tbl : List (List (Nat × Nat))}
    (h : HCombL K C size nc st P tbl) : K.J / st = nc := by
  rw [h.O.J]; exact Nat.mul_div_cancel_left nc h.st1

/-- `A = E`, for the entry `[z]P` (affine). -/
theorem loadE_ok {K : TCombCfg} {base : Addr} {size : Nat} {P : Point C} (hL : TCombLay K size)
    (hA : CombA K.toComb) {s : State} (hs : Scr s base size) (hM : ModOkA K.M size C.p s.mem base) {z : Int}
    {j : Nat} (hx : s.gpr .x19 = BitVec.ofNat 64 j)
    (lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p)
    (rep : Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) (zmul z P))
    (ez : tmv C K.M.n base s K.E.z = 1) {g : Prop} :
    WP isa (.block K.loadE) s fun t => HInvZ K C base size P s t g z j := by
  have hn := hs.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  rw [TCombCfg.loadE, WP.block_append_iff]
  refine WP.mono_syms (copyPt_ok hs (n := K.M.n) (o := K.A) (a := K.E) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hA.sl _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> hnd_ne hnd)
    ⟨by hnd_ne hnd, by hnd_ne hnd, by hnd_ne hnd⟩) fun s₄' ⟨ex₄, ey₄, ez₄, k₄', O₄'⟩ sy₄' => ?_
  obtain hs₄' := hs.of_keepRegs k₄' (by decide)
  refine WP.mono_syms (copy_ok K.M.n hs₄' (o := K.zzz) (a := K.E.z) (hle _ (by simp only [TCombCfg.zzz]; tcomb_mem))
    (hle _ (by tcomb_mem)) (hA.sl _ (by simp only [TCombCfg.zzz]; tcomb_mem)) (hA.sl _ (by tcomb_mem))
    (by have := hL.comb.apart₂ (x := K.zzz) (y := K.E.z) (by simp only [TCombCfg.zzz]; tcomb_mem) (by tcomb_mem)
          (by simp only [TCombCfg.zzz]; hnd_ne hnd)
        dsimp only [TCombCfg.toComb] at this; omega_using [this])) fun s₄ ⟨e₅, k₅, O₅⟩ sy₅ => ?_
  obtain b64 : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hle x hx; omega_using [this, hn]
  obtain hA5 : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.z], wordsVal s₄.mem base x K.M.n = wordsVal s₄'.mem base x K.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact O₅.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by simp only [TCombCfg.zzz]; tcomb_mem)
        (by simp only [TCombCfg.zzz]; hnd_ne hnd)) (b64 _ (by tcomb_mem))
  obtain ezE : wordsVal s₄'.mem base K.E.z K.M.n = wordsVal s.mem base K.E.z K.M.n :=
    O₄'.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by hnd_ne hnd)) (b64 _ (by tcomb_mem))
  obtain hzW : (K.zzz, 8 * K.M.n) ∈ combW K.toComb := combW_of_ws (by simp only [TCombCfg.zzz]; tcomb_mem)
  obtain U : Unch base (combW K.toComb) s.mem s₄.mem :=
    ((O₄'.mono (combSelW_A_sub (K := K.toComb))).trans
      (O₅.unch.mono fun w hw => by rw [List.mem_singleton.mp hw]; exact hzW)).mono fun w hw =>
        (List.mem_append.mp hw).elim id id
  obtain hmoW := tcombW_mo hL hM
  refine ⟨hs₄'.of_keepRegs k₅ (by decide), by rw [k₅.gpr _ (by decide), k₄'.gpr _ (by decide), hx],
    (k₄'.trans k₅).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact tcombClob_sub _ hL.n8 _ (by simp),
    U.mono fun w hw => List.mem_append_left _ hw, hM.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn,
    fun x hx => ?_, fun _ => ?_, by rw [sy₅, sy₄']⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hA5 _ (by simp), ex₄]; exact lt _ (by simp)
    · rw [hA5 _ (by simp), ey₄]; exact lt _ (by simp)
    · rw [hA5 _ (by simp), ez₄]; exact lt _ (by simp)
    · rw [e₅, ezE]; exact lt _ (by simp)
  · have e : ∀ {x y : Nat}, wordsVal s₄.mem base x K.M.n = wordsVal s.mem base y K.M.n →
        tmv C K.M.n base s₄ x = tmv C K.M.n base s y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
    rw [e (by rw [hA5 _ (by simp), ex₄]), e (by rw [hA5 _ (by simp), ey₄]), e (by rw [hA5 _ (by simp), ez₄]),
      e (by rw [e₅, ezE]), ez]
    rw [ez] at rep
    exact InvZ.of_rep1 rep

/-- The digits so far, before comb `j - 1` of round `i`. -/
def lSum (B w st nc i j : Nat) : Int := 2 * hHi B w st nc (i + 1) + hPartT B w st nc i j

end VG.Proof.Weierstrass.AArch64
