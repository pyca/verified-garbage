module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHJ
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Proof.Weierstrass.Xyzz
public import VerifiedGarbage.Proof.Weierstrass.XyzzAny
public import VerifiedGarbage.Proof.Weierstrass.HambTop
import VerifiedGarbage.Proof.Weierstrass.XyzzIP
import VerifiedGarbage.Proof.Weierstrass.HambTwo
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJStep
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJOut
import VerifiedGarbage.Proof.Weierstrass.CombFrame
import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Tactic.ClearExcept

/-!
# Hamburg's signed comb with XYZZ additions, on AArch64: its steps

The steps of `Impl/Weierstrass/AArch64/TCombHJ.lean`: the signed comb's digits and
entries (`hentry_ok`), but one XYZZ accumulator (`A` and `zzz`, `InvZ`), each entry added
in place by the mixed addition (`InvZ.maddAny`) and a round starting with a doubling
(`InvZ.dblAny`), whose code is in `TCombHW.lean`. The entry of a narrower top comb (`topEntry`)
is read from its row of the same table (`hentryRow_ok`). The
mixed addition needs `A` other than `O` and other than the entry: where the sums before and
after it differ modulo the order `n` of `P` from zero and each other (`ZDvd`), which the
caller proves for the scalars it cares about, those where `g` holds. The
invariant (`HInvZ`) holds the point only where `g` does.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono)

variable {C : Curve}

/-! ## The XYZZ formulas on the comb's slots -/

/-- The slots of the XYZZ formulas, numbered: the temporaries, `A`, `zzz`, `a` and the entry. -/
def zLsHJ (K : TCombCfg) : List Nat :=
  [K.S.t0, K.S.t1, K.S.t2, K.S.t3, K.S.t4, K.S.t5, K.A.x, K.A.y, K.A.z, K.zzz, K.S.a, K.E.x, K.E.y]

/-- Slot `i` of the numbered formulas as a slot of the comb. -/
def zσHJ (K : TCombCfg) (i : Nat) : Nat := (zLsHJ K).getD i 0

/-- The temporaries `0 … 5`, `a` at `10`. -/
def zS0HJ : RcbSlots := ⟨10, 10, 0, 1, 2, 3, 4, 5⟩

def maddHJN : List FOp := maddZIP zS0HJ ⟨6, 7, 8⟩ ⟨11, 12, 0⟩ 9
def dblHJN : List FOp := dblZAIP zS0HJ ⟨6, 7, 8⟩ 9
def ztohHJN : List FOp := ztohIP ⟨6, 7, 8⟩ 9

theorem maddHJ_eqN (K : TCombCfg) : maddZIP K.S K.A K.E K.zzz = maddHJN.map (FOp.rename (zσHJ K)) := rfl
theorem dblHJ_eqN (K : TCombCfg) : dblZAIP K.S K.A K.zzz = dblHJN.map (FOp.rename (zσHJ K)) := rfl
theorem ztohHJ_eqN (K : TCombCfg) : ztohIP K.A K.zzz = ztohHJN.map (FOp.rename (zσHJ K)) := rfl

theorem maddHJN_lt : ∀ op ∈ maddHJN, ∀ x ∈ op.out :: op.ins, x < 13 := by decide
theorem dblHJN_lt : ∀ op ∈ dblHJN, ∀ x ∈ op.out :: op.ins, x < 13 := by decide
theorem ztohHJN_lt : ∀ op ∈ ztohHJN, ∀ x ∈ op.out :: op.ins, x < 13 := by decide

theorem maddHJN_reads : readsOk maddHJN [6, 7, 8, 9, 11, 12] = true := by decide
theorem dblHJN_reads : readsOk dblHJN [6, 7, 8, 9, 10] = true := by decide
theorem ztohHJN_reads : readsOk ztohHJN [6, 7, 8, 9] = true := by decide

theorem zLsHJ_slots (K : TCombCfg) : ∀ x ∈ zLsHJ K, x ∈ combSlots K.toComb := by
  intro x hx
  simp only [zLsHJ, TCombCfg.zzz, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem

theorem zσHJ_slots (K : TCombCfg) {i : Nat} (hi : i < 13) : zσHJ K i ∈ combSlots K.toComb := by
  refine zLsHJ_slots K _ ?_
  rw [zσHJ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [zLsHJ] using hi), Option.getD_some]
  exact List.getElem_mem _

/-- After a step of the XYZZ formulas: `(A, zzz)` holds `v`, and only what the comb writes changed. -/
structure ZPostHJ (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (s s' : State)
    (v : Fe C × Fe C × Fe C × Fe C) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (clob K.M.n) s s'
  unch : Unch base (combW K.toComb) s.mem s'.mem
  mod : ModOkA K.M size C.p s'.mem base
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], wordsVal s'.mem base x K.M.n < C.p
  val : (tmv C K.M.n base s' K.A.x, tmv C K.M.n base s' K.A.y, tmv C K.M.n base s' K.A.z,
    tmv C K.M.n base s' K.zzz) = v

theorem combW_of_ws {K : CombCfg} {x : Nat} (hx : x ∈ combWs K) : (x, 8 * K.M.n) ∈ combW K :=
  List.mem_append_left _ (List.mem_map_of_mem hx)

theorem combW_tmp (K : CombCfg) : (K.M.tmp, 8 * K.M.n) ∈ combW K :=
  List.mem_append_right _ (List.mem_singleton_self _)

/-- A formula writing slots the comb writes keeps the rest. -/
theorem progKeep_combW {K : TCombCfg} {base : Addr} {W : List Nat} {s s' : State}
    (h : ProgKeep K.M base W s s') (hW : ∀ x ∈ W, x ∈ combWs K.toComb) :
    Unch base (combW K.toComb) s.mem s'.mem :=
  h.unch.mono fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact combW_of_ws (hW x hx)
    · rw [List.mem_singleton.mp hw]; exact combW_tmp _

/-- `ZPostHJ` from the formula's `ProgKeep` and `Inv`, `(A, zzz)` among the slots it holds. -/
theorem zpost_of {K : TCombCfg} {base : Addr} {size : Nat} [NeZero C.p] {ops : List FOp} {V : List Nat}
    {E : Nat → Fin C.p} {s s' : State} (P : ProgKeep K.M base (ops.map FOp.out) s s')
    (I : Inv K.M base size C.p (· ∈ combSlots K.toComb) (validAfter ops V) (runOps ops E) s')
    (hW : ∀ x ∈ ops.map FOp.out, x ∈ combWs K.toComb)
    (hA : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], x ∈ validAfter ops V) {v : Fe C × Fe C × Fe C × Fe C}
    (hv : (runOps ops E K.A.x, runOps ops E K.A.y, runOps ops E K.A.z, runOps ops E K.zzz) = v) :
    ZPostHJ K C base size s s' v := by
  refine ⟨I.scr, ⟨P.gpr, P.rd, P.wr, P.sp⟩, progKeep_combW P hW, I.mod, fun x hx => I.lt x (hA x hx), ?_⟩
  rw [← hv]
  show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
  rw [I.val _ (hA _ (by simp)), I.val _ (hA _ (by simp)), I.val _ (hA _ (by simp)), I.val _ (hA _ (by simp))]

/-! ## The top comb's entry, from a row of the table -/

/-- What the top comb's entry needs of its configuration (`TCombLay`'s, for as few as two teeth). -/
structure TCombLayR (K : TCombCfg) (size : Nat) : Prop where
  comb : CombLay K.toComb size
  w : 2 ≤ K.w ∧ K.w < 9
  kbytes : K.kbytes ≤ K.w * K.J
  bits : K.bits + K.kbytes + 8 * K.zw ≤ size
  bitsw : K.bits + K.w * K.J ≤ 4096
  bits_w : ∀ w ∈ combW K.toComb, K.bits + K.kbytes + 8 * K.zw ≤ w.1 ∨ w.1 + w.2 ≤ K.bits
  n8 : K.M.n ≤ 9
  e16 : K.E.x % 16 = 0 ∧ (K.M.n % 2 = 0 → K.E.y % 16 = 0)
  tbl : 16 * K.M.n * K.H ≤ 32768 ∧ K.tblBytes < 65536

theorem combW_bitsR {K : TCombCfg} {size : Nat} (hL : TCombLayR K size) {t : Nat} (ht : t < K.w * K.J) :
    ∀ w ∈ combW K.toComb, K.bits + t + 1 ≤ w.1 ∨ w.1 + w.2 ≤ K.bits + t := by
  have : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  intro w hw; have := hL.bits_w w hw; omega_arith

/-- `HOk`, for the top comb (`TCombLayR`). -/
structure HOkR (K : TCombCfg) (C : Curve) (size nc st : Nat) : Prop where
  lay : TCombLayR K size
  A : CombA K.toComb
  law : Law C
  pn : C.p < 2 ^ (64 * K.M.n)
  J : K.J = st * nc
  ws : K.w * st < 65536
  n8 : K.M.n ≤ 8
  xy : K.E.y = K.E.x + 8 * K.M.n

/-! ## The invariant, and an entry added -/

/-- The XYZZ comb's invariant: `(A, zzz)` XYZZ coordinates of `[z]P` where `g` holds,
`x19 = j`, and only what the comb writes changed since `s₀`. -/
structure HInvZ (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (P : Point C) (s₀ s : State)
    (g : Prop) (z : Int) (j : Nat) : Prop where
  scr : Scr s base size
  x19 : s.gpr .x19 = BitVec.ofNat 64 j
  keep : KeepRegs (tcombClob K.M.n) s₀ s
  unch : Unch base (tcombW K) s₀.mem s.mem
  mod : ModOkA K.M size C.p s.mem base
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], wordsVal s.mem base x K.M.n < C.p
  rep : g → InvZ C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
    (tmv C K.M.n base s K.zzz) (zmul z P)
  syms : s.syms = s₀.syms

/-- `A` and `zzz` are apart from what the entry writes. -/
theorem entry_keepsA {K : TCombCfg} {size : Nat} (hL : TCombLay K size) {base : Addr} (hn : size ≤ 2 ^ 64)
    {m m' : Mem} (U : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n),
      (K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] m m') :
    ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], wordsVal m' base x K.M.n = wordsVal m base x K.M.n := by
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  intro x hx
  obtain hxs : x ∈ combWs K.toComb := by
    simp only [TCombCfg.zzz, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> tcomb_mem
  obtain hne : x ≠ K.E.x ∧ x ≠ K.E.y ∧ x ≠ K.E.z ∧ x ≠ K.neg := by
    simp only [TCombCfg.zzz, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> hnd_ne hnd
  refine U.wordsVal (fun w hw => ?_) (by
    have := hL.comb.lay.le x (combWs_slots _ x hxs); dsimp only [TCombCfg.toComb] at this; omega_using [hn, this])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact hL.comb.apart₂ hxs (by tcomb_mem) hne.1
  · exact hL.comb.apart₂ hxs (by tcomb_mem) hne.2.1
  · exact hL.comb.apart₂ hxs (by tcomb_mem) hne.2.2.1
  · exact hL.comb.apart₂ hxs (by tcomb_mem) hne.2.2.2
  · exact hL.comb.lay.tmp x (combWs_slots _ x hxs)

/-! ## What the comb reads -/

/-- What the comb reads and never writes: the curve's `a`, zero, the bits of the full combs
(of `B`, `w J` bytes) and of the top comb (of `B'`, `t st` bytes, at `topCfg`'s), the table's
address, the full combs' rows `wsF` at it and the top comb's row `wsT` at `rT` bytes into it. -/
structure HFixedZ (K : TCombCfg) (C : Curve) (base : Addr) (size st t : Nat) (s₀ : State) (B B' : Nat)
    (T : Addr) (wsF wsT : List (BitVec 64)) (rT : Nat) : Prop where
  a : tmv C K.M.n base s₀ K.S.a = Fin.ofNat C.p C.a
  ro_lt : ∀ x ∈ combRo K.toComb, wordsVal s₀.mem base x K.M.n < C.p
  zero : wordsVal s₀.mem base K.zero K.M.n = 0
  bits : ∀ q < K.w * K.J, s₀.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0
  tbits : ∀ q < (K.topCfg st t).w * (K.topCfg st t).J,
    s₀.mem (off base ((K.topCfg st t).bits + q)) = if B'.testBit q then 1 else 0
  tsym : s₀.syms K.tsym = T
  tbl : TblMem s₀ T wsF
  tblT : TblMem s₀ (T + BitVec.ofNat 64 rT) wsT
  out : ∀ i < wsF.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)
  outT : ∀ i < wsT.length, ∀ b < 8,
    size ≤ ofs base (T + BitVec.ofNat 64 rT + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)

/-- What the comb reads holds after any change of what it writes. -/
theorem HFixedZ.of_unch {K : TCombCfg} {base : Addr} {size st t B B' rT : Nat} {T : Addr}
    {wsF wsT : List (BitVec 64)} (hL : TCombLay K size) (hLt : TCombLayR (K.topCfg st t) size)
    (hkb : K.kbytes = K.w * K.J) {s₀ s : State} (hF : HFixedZ K C base size st t s₀ B B' T wsF wsT rT)
    (hs : Scr s₀ base size) (hM : ModOkA K.M size C.p s₀.mem base) (U : Unch base (tcombW K) s₀.mem s.mem)
    (hsy : s.syms = s₀.syms) (hrw : s.rd ++ s.wr = s₀.rd ++ s₀.wr) :
    HFixedZ K C base size st t s B B' T wsF wsT rT := by
  have hn := hs.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => U.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain hzw0 : K.zw = 0 := by unfold TCombCfg.zw; rw [hkb, Nat.sub_self]
  obtain hapW : ∀ {x : Nat}, (∀ w ∈ combW K.toComb, x + 1 ≤ w.1 ∨ w.1 + w.2 ≤ x) →
      ∀ w ∈ tcombW K, x + 1 ≤ w.1 ∨ w.1 + w.2 ≤ x := fun h w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact h w hw
    · rw [List.mem_singleton.mp hw, hzw0]; omega_using []
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hblt := hLt.bits
  obtain hzt : (K.topCfg st t).w * (K.topCfg st t).J ≤ (K.topCfg st t).kbytes + 8 * (K.topCfg st t).zw := by
    unfold TCombCfg.zw; have := hLt.kbytes; omega_using []
  refine ⟨?_, fun x hx => by rw [hro x hx]; exact hF.ro_lt x hx, by rw [hro _ (by tcomb_mem)]; exact hF.zero,
    fun q hq => ?_, fun q hq => ?_, by rw [hsy]; exact hF.tsym, TblMem.of_unch hF.tbl hrw U (tcombW_size hL hM) hF.out,
    TblMem.of_unch hF.tblT hrw U (tcombW_size hL hM) hF.outT, hF.out, hF.outT⟩
  · show toM _ _ _ = _; rw [hro _ (by tcomb_mem)]; exact hF.a
  · rw [U.byte (hapW (combW_bits hL hq)) (by omega_using [hbl, hz', hq, hn])]
    exact hF.bits q hq
  · rw [U.byte (hapW (combW_bitsR hLt hq)) (by omega_using [hblt, hzt, hq, hn])]
    exact hF.tbits q hq

end VG.Proof.Weierstrass.AArch64
