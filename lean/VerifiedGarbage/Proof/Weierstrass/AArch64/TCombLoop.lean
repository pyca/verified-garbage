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

`TCombCfg.combL` (`Impl/Weierstrass/AArch64/TCombLoop.lean`): `A = [hHi B w s nc 0]P` in homogeneous
coordinates (`combL_ok`), where every addition but the first, a load, is exact (`SafeDown`). The
entries are `hentryBy_ok`'s, for the round in `x21`; the additions, the doubling and the output are
the ones of `TCombHJ.lean`. The invariant (`LInv`) says nothing of `A` until the first entry is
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

/-! ## The counters' branches -/

theorem ofNat_sub_eq_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  refine ⟨fun h => ?_, fun h => by rw [h]; exact BitVec.sub_self _⟩
  have := congrArg (fun x => BitVec.toNat (x + BitVec.ofNat 64 b)) h
  rw [BitVec.sub_add_cancel, show (0 : BitVec 64) + BitVec.ofNat 64 b = BitVec.ofNat 64 b from BitVec.zero_add _] at this
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem isFirst_ok (K : TCombCfg) (s : State) {st c i : Nat} (hx : s.gpr .x19 = BitVec.ofNat 64 c)
    (hx' : s.gpr .x21 = BitVec.ofNat 64 i) (h : K.J / st + st - 2 < 4096) :
    WP isa (.block (K.isFirst st)) s fun t =>
      t.gpr .x5 = BitVec.ofNat 64 (c + i) - BitVec.ofNat 64 (K.J / st + st - 2) ∧ Keeps [.x5] s t := by
  apply WP.of_runBlock
  simp only [TCombCfg.isFirst, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hx, hx', h, ite_true,
    RegUpd.gpr_write_self, Option.some.injEq, exists_eq_left', Size.bits, BitVec.setWidth_eq, BitVec.ofNat_add_ofNat]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

/-- `x21 = i - 1`, and `x5` zero if that is `st - 1`; and `x19 = x21`. -/
theorem decRound_ok (s : State) {st i : Nat} (hi : 1 ≤ i) (hi' : i < 2 ^ 64)
    (hx : s.gpr .x21 = BitVec.ofNat 64 i) (h : st - 1 < 4096) :
    WP isa (.block [.subImm .x .x21 .x21 1, .subImm .x .x5 .x21 (st - 1), .addImm .x .x19 .x21 0]) s fun t =>
      t.gpr .x21 = BitVec.ofNat 64 (i - 1) ∧
      t.gpr .x5 = BitVec.ofNat 64 (i - 1) - BitVec.ofNat 64 (st - 1) ∧
      t.gpr .x19 = BitVec.ofNat 64 (i - 1) ∧ Keeps [.x21, .x5, .x19] s t := by
  have e : BitVec.ofNat 64 i - BitVec.ofNat 64 1 = BitVec.ofNat 64 (i - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt (by omega_using [hi'] : i - 1 < 2 ^ 64)]
    omega_using [hi, hi']
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hx, h, show (1 : Nat) < 4096 by decide, show (0 : Nat) < 4096 by decide,
    ite_true, RegUpd.gpr_write, ite_false, reduceCtorEq, Option.some.injEq, exists_eq_left', Size.bits,
    BitVec.setWidth_eq, BitVec.add_zero, e]
  refine ⟨trivial, trivial, trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

/-- After the doubling: `x21` out of `x19` again, and `x19 = v`, for `v < 2¹⁶`. -/
theorem startCombs_ok (s : State) {i v : Nat} (hx : s.gpr .x19 = BitVec.ofNat 64 i) (hv : v < 2 ^ 16) :
    WP isa (.block [.addImm .x .x21 .x19 0, .movz .x .x19 (BitVec.ofNat 16 v) 0]) s fun t =>
      t.gpr .x21 = BitVec.ofNat 64 i ∧ t.gpr .x19 = BitVec.ofNat 64 v ∧ Keeps [.x21, .x19] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, hx, show (0 : Nat) < 4096 by decide,
    show 16 * 0 < Size.x.bits by decide, ite_true, ite_false, reduceCtorEq, RegUpd.gpr_write, Option.some.injEq,
    exists_eq_left', Size.bits, BitVec.setWidth_eq, BitVec.add_zero]
  refine ⟨trivial, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_using [hv]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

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

/-- After steps of `HInvZ` from a state of the invariant. -/
theorem LInv.ofZ {K : TCombCfg} {base : Addr} {size : Nat} {P : Point C} {s₀ s t : State} {g live live' : Prop}
    {z z' : Int} {j j' : Nat} (hI : LInv K C base size P s₀ s g live z j)
    (h : HInvZ K C base size P s t g z' j') : LInv K C base size P s₀ t g live' z' j' :=
  ⟨h.scr, h.x19, hI.keep.trans h.keep,
    (hI.unch.trans h.unch).mono fun _ hw => (List.mem_append.mp hw).elim id id, h.mod, h.syms.trans hI.syms,
    fun _ => h.lt, fun _ => h.rep⟩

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

/-- Comb `j - 1` of round `i`: its entry added to `A`, or loaded into it if it is the first. -/
theorem stepL_ok {ar : Mod → List FOp → Prog isa} {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))}
    (har : FieldCompilerCorrect ar size) (h : HCombL K C size nc st P tbl) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedL K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) (hi : i < st) {g : Prop}
    {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ nc) (hz : ¬ (j < nc ∨ i + 1 < st) → z = 0)
    (hsafe : g → (j < nc ∨ i + 1 < st) → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st (j - 1) i))
    (hI : LInv K C base size P s₀ s g (j < nc ∨ i + 1 < st) z j) (hx' : s.gpr .x21 = BitVec.ofNat 64 i) :
    WP isa (K.stepL ar st) s fun s' =>
      LInv K C base size P s₀ s' g True (z + hDig B K.w st (j - 1) i) (j - 1) ∧
        s'.gpr .x19 = BitVec.ofNat 64 (j - 1) ∧ s'.gpr .x21 = BitVec.ofNat 64 i := by
  have hO := h.O
  have hV := h.V
  have hL := hO.lay
  have hw := hL.w
  have hsum := h.sum
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hF' := hF.of_unch hL h.kb hs₀ hM₀ hI.unch hI.syms (by rw [hI.keep.rd, hI.keep.wr])
  obtain h9 := hL.n8
  unfold TCombCfg.stepL
  refine WP.seq ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono_syms (decCounter_ok s hj (by omega_using [hjn, hsum]) hI.x19) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain I₁ : LInv K C base size P s₀ s₁ g (j < nc ∨ i + 1 < st) z (j - 1) :=
    hI.of_keeps k₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact combClob_tcombClob _ (by simp [combClob])) (by decide) b₁ sy₁
  obtain hx₁' : s₁.gpr .x21 = BitVec.ofNat 64 i := by rw [k₁.gpr _ (by decide)]; exact hx'
  have hs₁ := I₁.scr
  have hm₁ : s₁.mem = s.mem := k₁.mem
  have hbits₁ : ∀ q < K.w * K.J, s₁.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun q hq => by rw [hm₁]; exact hF'.bits q hq
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hF'.tbl.unch (by rw [k₁.rd, k₁.wr]) fun _ _ _ _ => by rw [hm₁]
  obtain hc : j - 1 < nc := by omega_using [hjn, hj]
  obtain ⟨hwi, hst4, hNb⟩ := hO.bits hc
  refine WP.mono_syms (hentryBy_ok (B := B) hO (selectL_ok K hO.n8 hO.xy) hV hs₁ I₁.mod
      (hdigitR_ok K hs₁ (by omega_using [hw]) hw.2 hO.ws hi hwi hNb hst4 b₁ hx₁' hbits₁)
      (sg := K.hsignMaskR st)
      (fun hs' hx' hk hb' => hsignMaskR_ok K hs' (by omega_using [hw]) hO.ws hi hwi hNb hst4 hx'
        (by rw [hk _ (.inr h.quiet)]; exact hx₁') hb')
      hc b₁ hbits₁ (by rw [hm₁]; exact hF'.zero) (by rw [sy₁]; exact hF'.tsym) hTM hF.out)
    fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ h₃ sy₃ => WP.seq ?_)
  rw [WP.block_append_iff]
  refine WP.mono_syms h₃ fun s₄ ⟨E₄, z₄, q₄⟩ sy₄ => ?_
  have hx₄ : s₄.gpr .x19 = BitVec.ofNat 64 (j - 1) := by rw [E₄.x19, b₁]
  have hx₄' : s₄.gpr .x21 = BitVec.ofNat 64 i := by
    rw [q₄ _ h.quiet]; exact hx₁'
  rw [WP.block_append_iff]
  refine WP.mono_syms (isFirst_ok K s₄ hx₄ hx₄' (by rw [h.Jdiv]; omega_using [hsum]))
    fun s₄' ⟨x₄, k₄⟩ sy₄' => ?_
  refine WP.mono_syms (packR_ok (c := j - 1) (i := i) (by rw [k₄.gpr _ (by decide), hx₄])
    (by rw [k₄.gpr _ (by decide), hx₄'])) fun s₅ ⟨hx₅, k₅'⟩ sy₅' => ?_
  have k₅ : Keeps [.x5, .x19] s₄ s₅ := (k₄.mono (by decide)).trans (k₅'.mono (by decide))
  have x₅ : s₅.gpr .x5 = _ := (k₅'.gpr _ (by decide)).trans x₄
  have sy₅ : s₅.syms = s₄.syms := sy₅'.trans sy₄'
  have hm₅ : s₅.mem = s₄.mem := k₅.mem
  have he : ∀ x, tmv C K.M.n base s₅ x = tmv C K.M.n base s₄ x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [hm₅]
  have hs₅ := E₄.scr.of_keeps k₅ (by decide)
  have K₅ : KeepRegs (tcombClob K.M.n) s₁ s₅ := E₄.keep.trans ((Keeps.regs k₅).mono fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact tcombClob_sub _ h9 _ (by simp)
    · exact combClob_tcombClob _ (by simp [combClob]))
  have U₅ := E₄.unch
  rw [← hm₅] at U₅
  have lt₅ := E₄.lt
  rw [← hm₅] at lt₅
  have rep₅ := E₄.rep
  rw [← he, ← he, ← he] at rep₅
  have ez₅ := z₄
  rw [← he] at ez₅
  have sy₁₅ : s₅.syms = s₁.syms := by rw [sy₅, sy₄, sy₃, sy₂]
  have hcond : isa.eval (.zero .x .x5) s₅ = some (decide (j - 1 + i = nc + st - 2)) := by
    show some (s₅.read .x .x5 == 0) = _
    rw [read_x, x₅, h.Jdiv, ofNat_sub_eq_zero (by omega_using [hjn, hi, hsum]) (by omega_using [hsum])]
  -- Both counters out of `x19` after the addition.
  suffices H : WP isa (.ite (.zero .x .x5) (.block K.loadE) (ar K.M (maddZIP K.S K.A K.E K.zzz))) s₅ fun t =>
      LInv K C base size P s₀ t g True (z + hDig B K.w st (j - 1) i) (j - 1 + 4096 * i) from
    WP.seq (WP.mono H fun s₆ I₆ => WP.mono_syms (unpackR_ok (c := j - 1) (i := i) (by omega_using [hc, hsum])
      (by omega_using [hi, hsum]) I₆.x19) fun s₇ ⟨b₇, c₇, k₇⟩ sy₇ => ⟨I₆.of_keeps k₇ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact x21_tcombClob _
        · exact combClob_tcombClob _ (by simp [combClob])) (by decide) c₇ sy₇, c₇, b₇⟩)
  refine WP.ite _ hcond (fun hb => ?_) (fun hb => ?_)
  · have hf : ¬ (j < nc ∨ i + 1 < st) := by
      have := of_decide_eq_true hb; omega_using [this, hj, hi, hjn]
    obtain hEW := entryW_sub (K := K.toComb)
    dsimp only [TCombCfg.toComb] at hEW
    have U₅' : Unch base (combW K.toComb) s₁.mem s₅.mem := U₅.mono fun w hw => hEW w hw
    have hM₅ := I₁.mod.unch U₅' (combW_mo hL.comb I₁.mod) hs₁.nowrap
    refine WP.mono (loadE_ok hL hO.A hs₅ hM₅ hx₅ lt₅ rep₅ ez₅ (g := g)) fun t I => ?_
    rw [hz hf, Int.zero_add]
    exact I₁.ofZ ⟨I.scr, I.x19, K₅.trans I.keep, (U₅'.trans I.unch).mono fun w hw =>
      (List.mem_append.mp hw).elim (fun h => List.mem_append_left _ h) id, I.mod, I.lt, I.rep, I.syms.trans sy₁₅⟩
  · have hl : j < nc ∨ i + 1 < st := by
      have := of_decide_eq_false hb; omega_using [this, hj, hi, hjn]
    exact WP.mono (zsum_ok har hL hO.A hO.law h.ord hV.hamb.onP hV.unit (I₁.toZ hl) hs₅ U₅ K₅ hx₅ lt₅ rep₅ ez₅ sy₁₅
      (fun hg => hsafe hg hl)) fun t I => I₁.ofZ I

/-- The digits so far, before comb `j - 1` of round `i`. -/
def lSum (B w st nc i j : Nat) : Int := 2 * hHi B w st nc (i + 1) + hPartT B w st nc i j

/-- Round `i - 1`: `A = [hHi (i - 1)]P` from `[hHi i]P`. -/
theorem roundL_ok {ar : Mod → List FOp → Prog isa} {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))}
    (har : FieldCompilerCorrect ar size) (h : HCombL K C size nc st P tbl) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedL K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) {g : Prop}
    (hsafe : g → SafeDown C B K.w nc st) (hi1 : 1 ≤ i) (hi : i ≤ st) {j : Nat} {s : State}
    (hI : LInv K C base size P s₀ s g (i < st) (hHi B K.w st nc i) j) (hx' : s.gpr .x21 = BitVec.ofNat 64 i) :
    WP isa (K.roundL ar st) s fun s' =>
      LInv K C base size P s₀ s' g (i - 1 < st) (hHi B K.w st nc (i - 1)) 0 ∧
        s'.gpr .x21 = BitVec.ofNat 64 (i - 1) := by
  have hO := h.O
  have hL := hO.lay
  have hsum := h.sum
  have h9 := hL.n8
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) h.V.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega_using [hi1]⟩
  rw [Nat.add_sub_cancel]
  unfold TCombCfg.roundL
  refine WP.seq (WP.mono_syms (decRound_ok s hi1 (by omega_using [hi, hsum]) hx'
    (by omega_using [hsum])) fun s₁ ⟨b₁, x₁, c₁, k₁⟩ sy₁ => ?_)
  rw [Nat.add_sub_cancel] at b₁ x₁ c₁
  obtain I₁ : LInv K C base size P s₀ s₁ g (r + 1 < st) (hHi B K.w st nc (r + 1)) r :=
    hI.of_keeps k₁ (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact x21_tcombClob _
      · exact tcombClob_sub _ h9 _ (by simp)
      · exact combClob_tcombClob _ (by simp [combClob])) (by decide) c₁ sy₁
  have hcond : isa.eval (.zero .x .x5) s₁ = some (decide (r = st - 1)) := by
    show some (s₁.read .x .x5 == 0) = _
    rw [read_x, x₁, ofNat_sub_eq_zero (by omega_using [hi, hsum]) (by omega_using [hsum])]
  have hdbl : WP isa (.ite (.zero .x .x5) (.block []) (ar K.M (dblZAIP K.S K.A K.zzz))) s₁ fun t =>
      LInv K C base size P s₀ t g (r + 1 < st) (2 * hHi B K.w st nc (r + 1)) r := by
    refine WP.ite _ hcond (fun hb => WP.block_nil ?_) (fun hb => ?_)
    · have e : r + 1 = st := by have := of_decide_eq_true hb; omega_using [this, h.st1]
      have hf : ¬ (r + 1 < st) := by omega_using [e]
      exact { I₁ with lt := fun h => absurd h hf, rep := fun h => absurd h hf }
    · have hl : r + 1 < st := by have := of_decide_eq_false hb; omega_using [this, hi]
      obtain hF₁ := hF.of_unch hL h.kb hs₀ hM₀ I₁.unch I₁.syms (by rw [I₁.keep.rd, I₁.keep.wr])
      exact WP.mono (dblInv_ok har hL hO.A hO.law h.V.hamb.onP h.V.unit hF₁.a (hF₁.ro_lt _ (by tcomb_mem)) (I₁.toZ hl))
        fun t I => I₁.ofZ I
  refine WP.seq (WP.mono hdbl fun s₂ I₂ => ?_)
  rw [h.Jdiv]
  refine WP.seq (WP.mono_syms (startCombs_ok s₂ (v := nc) I₂.x19 (by omega_using [hsum])) fun s₃ ⟨c₃, b₃, k₃⟩ sy₃ => ?_)
  obtain I₃ : LInv K C base size P s₀ s₃ g (r + 1 < st) (2 * hHi B K.w st nc (r + 1)) nc :=
    I₂.of_keeps k₃ (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact x21_tcombClob _
      · exact combClob_tcombClob _ (by simp [combClob])) (by decide) b₃ sy₃
  refine countLoop_ok (Inv := fun j s => LInv K C base size P s₀ s g (j < nc ∨ r + 1 < st)
      (lSum B K.w st nc r j) j ∧ s.gpr .x21 = BitVec.ofNat 64 r) (n := nc) (by omega_using [hsum])
    (fun j s h1 h2 ⟨I, x⟩ => WP.mono (stepL_ok har h hs₀ hM₀ hF (by omega_using [hi]) h1 h2 (fun hf => ?_)
        (fun hg hl => ?_) I x) fun s' ⟨I', z', x'⟩ => ⟨⟨?_, x'⟩, z'⟩)
    (fun s ⟨I, x⟩ => ⟨?out, x⟩) h.nc1 ⟨?start, c₃⟩
  · have e1 : j = nc := by omega_using [hf, h2]
    have e2 : r + 1 = st := by omega_using [hf, hi]
    rw [lSum, e1, e2, hHi_top, hPartT_top]; rfl
  · exact hsafe hg r (by omega_using [hi]) j h1 h2 hl
  · have e : lSum B K.w st nc r j + hDig B K.w st (j - 1) r = lSum B K.w st nc r (j - 1) := by
      rw [lSum, lSum, hPartT_step h1 h2]; omega_using []
    rw [e] at I'
    exact { I' with lt := fun _ => I'.lt trivial, rep := fun _ => I'.rep trivial }
  case out =>
    have e : lSum B K.w st nc r 0 = hHi B K.w st nc r := by
      rw [lSum, hPartT_zero, hHi_step (r := r) (by omega_using [hi])]; exact Int.add_comm _ _
    rw [e] at I
    have hl : 0 < nc ∨ r + 1 < st := .inl h.nc1
    exact { I with lt := fun _ => I.lt hl, rep := fun _ => I.rep hl }
  case start =>
    have e : lSum B K.w st nc r nc = 2 * hHi B K.w st nc (r + 1) := by rw [lSum, hPartT_top, Int.add_zero]
    show LInv K C base size P s₀ s₃ g (nc < nc ∨ r + 1 < st) (lSum B K.w st nc r nc) nc
    rw [e]
    exact { I₃ with
      lt := fun h => I₃.lt (h.resolve_left (Nat.lt_irrefl _))
      rep := fun h => I₃.rep (h.resolve_left (Nat.lt_irrefl _)) }

/-- `[hHi 0]P` into `A`, in homogeneous coordinates where `g` holds (`SafeDown`), from the bits of `B` at
`K.bits` (`w J` of them), with `a R mod p` in `S.a`; only `tcombClob` and `tcombW` change. -/
theorem combL_ok {ar : Mod → List FOp → Prog isa} {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))}
    (har : FieldCompilerCorrect ar size) (h : HCombL K C size nc st P tbl) {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hF : HFixedL K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)) {g : Prop}
    (hsafe : g → SafeDown C B K.w nc st) :
    WP isa (K.combL ar st) s fun s' => KeepRegs (tcombClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkA K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P)) := by
  have hsum := h.sum
  have hL := h.O.lay
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) h.V.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  unfold TCombCfg.combL
  refine WP.seq (WP.mono_syms (setRound_ok s (v := st) (by omega_using [hsum])) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_)
  have hs₁ := hs.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.mem
  refine WP.seq (WP.mono (countLoopR_ok (r := .x21) (Inv := fun i t => ∃ j,
      LInv K C base size P s t g (i < st) (hHi B K.w st nc i) j ∧ t.gpr .x21 = BitVec.ofNat 64 i)
    (Q := fun t => ∃ j, LInv K C base size P s t g True (hHi B K.w st nc 0) j) (n := st) (by omega_using [hsum])
    (fun i t h1 h2 ⟨j, I, x⟩ => WP.mono (roundL_ok har h hs hM hF hsafe h1 h2 I x) fun _ ⟨I', x'⟩ => ⟨⟨0, I', x'⟩, x'⟩)
    (fun t ⟨j, I, _⟩ => ⟨j, { I with lt := fun _ => I.lt h.st1, rep := fun _ => I.rep h.st1 }⟩) h.st1
    ⟨(s₁.gpr .x19).toNat, ⟨hs₁, (BitVec.ofNat_toNat 64 _ |>.trans (BitVec.setWidth_eq _)).symm, (Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact x21_tcombClob _,
      by rw [hm₁]; exact Unch.refl _ _ _, by rw [hm₁]; exact hM, sy₁,
      fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (Nat.lt_irrefl _)⟩, b₁⟩) fun s₂ ⟨j, I₂⟩ => ?_)
  obtain hF₂ := hF.of_unch hL h.kb hs hM I₂.unch I₂.syms (by rw [I₂.keep.rd, I₂.keep.wr])
  refine WP.mono (outZHJ_ok har hL h.O.A h.O.law h.V.unit h.V.one_lt h.V.one h.O.pn I₂.scr I₂.mod hF₂.zero
    (I₂.toZ trivial) rfl) fun t ⟨k, U, M, L, R⟩ => ⟨I₂.keep.trans k,
      (I₂.unch.trans U).mono fun w hw => (List.mem_append.mp hw).elim id id, M, L, R⟩

end VG.Proof.Weierstrass.AArch64
