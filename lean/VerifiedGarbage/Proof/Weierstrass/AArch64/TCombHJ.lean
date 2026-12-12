module

-- separate module: the XYZZ comb with a narrower top comb, generic over the curve and the comb
-- (`TCombCfg`), which only the brainpool curves' combs use.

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
# Hamburg's signed comb with XYZZ additions and a narrower top comb, on AArch64

`TCombCfg.combHJT` (`Impl/Weierstrass/AArch64/TCombHJ.lean`): the signed comb's digits and
entries (`hentry_ok`), but one XYZZ accumulator (`A` and `zzz`, `InvZ`), each entry added
in place by the mixed addition (`maddHJ_ok`, `InvZ.maddAny`) and the second round starting
with a doubling (`dblHJ_ok`, `InvZ.dblAny`), and each round adding first the entry of a
narrower top comb (`topEntry`), read from its row of the same table (`hentryRow_ok`). The
mixed addition needs `A` other than `O` and other than the entry: where the sums before and
after it differ modulo the order `n` of `P` from zero and each other (`ZDvd`), which the
caller proves for the scalars it cares about, those where `g` holds (`HSafeT`). The
invariant (`HInvZ`) holds the point only where `g` does; `combHJT_ok` gives
`A = [hHiT 0]P` in homogeneous coordinates there.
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

/-- What a numbered formula on the comb's slots does (`fprogB_ok`). -/
theorem zprog_ok {K : TCombCfg} {size : Nat} {base : Addr} (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {N : List FOp}
    (hN : ∀ op ∈ N, ∀ x ∈ op.out :: op.ins, x < 13) {R : List Nat} (hR : readsOk N R = true)
    {V : List Nat} {E : Nat → Fin C.p} {s : State} {share : Bool}
    (hI : Inv K.M base size C.p (· ∈ combSlots K.toComb) V E s) (hV : ∀ x ∈ R, zσHJ K x ∈ V) :
    WP isa (fprogB K.M (N.map (FOp.rename (zσHJ K))) share) s fun s' =>
      ProgKeep K.M base ((N.map (FOp.rename (zσHJ K))).map FOp.out) s s' ∧
      Inv K.M base size C.p (· ∈ combSlots K.toComb) (validAfter (N.map (FOp.rename (zσHJ K))) V)
        (runOps (N.map (FOp.rename (zσHJ K))) E) s' := by
  obtain hS : ∀ op ∈ N.map (FOp.rename (zσHJ K)), ∀ x ∈ op.out :: op.ins, x ∈ combSlots K.toComb := by
    intro op hop x hx
    obtain ⟨op', h', rfl⟩ := List.mem_map.mp hop
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ op'.out :: op'.ins, zσHJ K y = x := by
      cases op' <;> simp only [FOp.rename, FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
        rcases hx with rfl | rfl | rfl <;> simp
    exact zσHJ_slots K (hN op' h' y hy)
  refine fprogB_ok hL.comb.lay hA.al hm _ hI hS (fun op hop => hA.low (hS op hop)) ?_
  refine readsOk_mono (readsOk_rename (zσHJ K) hR) fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hV y hy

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

/-- The comb's written slots, distinct, as a conjunction of `≠` (`hnd_ne`'s). -/
theorem combWs_nd {K : TCombCfg} {size : Nat} (hL : TCombLay K size) :
    (combWs K.toComb).Nodup := hL.comb.nodup

/-- `(A, zzz) = (A, zzz) + E` in place, `E` affine: `maddZF` of the slots' values. -/
theorem maddHJ_ok {K : TCombCfg} {size : Nat} {base : Addr} (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz, K.E.x, K.E.y], wordsVal s.mem base x K.M.n < C.p) :
    WP isa K.maddHJ s fun s' => ZPostHJ K C base size s s'
      (maddZF (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
        (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.zzz)) := by
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hI : Inv K.M base size C.p (· ∈ combSlots K.toComb) [K.A.x, K.A.y, K.A.z, K.zzz, K.E.x, K.E.y]
      (tmv C K.M.n base s) s := ⟨hs, hM, fun x hx => by
        simp only [TCombCfg.zzz, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem, hlt, fun _ _ => rfl⟩
  rw [TCombCfg.maddHJ, maddHJ_eqN]
  refine WP.mono (zprog_ok hL hA hm maddHJN_lt maddHJN_reads hI (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [zσHJ, zLsHJ])) fun s' ⟨P, I⟩ => ?_
  rw [← maddHJ_eqN] at P I
  refine zpost_of P I (fun x hx => ?_) (fun x hx => (mem_validAfter _ _).mpr (.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp))) ?_
  · simp only [maddZIP, List.map_cons, List.map_nil, FOp.out, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> first | tcomb_mem | (simp only [TCombCfg.zzz]; tcomb_mem)
  · exact maddZIP_run K.S K.A K.E K.zzz _ (by simp only [TCombCfg.zzz, List.nodup_cons, List.nodup_nil, and_true]; hnd_ne hnd)

/-- `(A, zzz) = 2 (A, zzz)` in place, `a` at `S.a`: `dblZFA` of the slots' values. -/
theorem dblHJ_ok {K : TCombCfg} {size : Nat} {base : Addr} (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz, K.S.a], wordsVal s.mem base x K.M.n < C.p) :
    WP isa K.dblHJ s fun s' => ZPostHJ K C base size s s'
      (dblZFA (tmv C K.M.n base s K.S.a) (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y)
        (tmv C K.M.n base s K.A.z) (tmv C K.M.n base s K.zzz)) := by
  have hnd := hL.comb.nodup
  have hro := hL.comb.ro K.S.a (by tcomb_mem)
  dsimp only [TCombCfg.toComb] at hnd hro
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd hro
  obtain hI : Inv K.M base size C.p (· ∈ combSlots K.toComb) [K.A.x, K.A.y, K.A.z, K.zzz, K.S.a]
      (tmv C K.M.n base s) s := ⟨hs, hM, fun x hx => by
        simp only [TCombCfg.zzz, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> tcomb_mem, hlt, fun _ _ => rfl⟩
  rw [TCombCfg.dblHJ, dblHJ_eqN]
  refine WP.mono (zprog_ok hL hA hm dblHJN_lt dblHJN_reads hI (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [zσHJ, zLsHJ])) fun s' ⟨P, I⟩ => ?_
  rw [← dblHJ_eqN] at P I
  refine zpost_of P I (fun x hx => ?_) (fun x hx => (mem_validAfter _ _).mpr (.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp))) ?_
  · simp only [dblZAIP, List.map_cons, List.map_nil, FOp.out, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> first | tcomb_mem | (simp only [TCombCfg.zzz]; tcomb_mem)
  · obtain hnd' := And.intro hro hnd
    exact dblZAIP_run K.S K.A K.zzz _ (by simp only [TCombCfg.zzz, List.nodup_cons, List.nodup_nil, and_true]; hnd_ne hnd')

/-- `A = (X·ZZZ : Y·ZZ : ZZ·ZZZ)` in place. -/
theorem ztohHJ_ok {K : TCombCfg} {size : Nat} {base : Addr} (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], wordsVal s.mem base x K.M.n < C.p) :
    WP isa (fprogB K.M (ztohIP K.A K.zzz) true) s fun s' => ZPostHJ K C base size s s'
      (tmv C K.M.n base s K.A.x * tmv C K.M.n base s K.zzz, tmv C K.M.n base s K.A.y * tmv C K.M.n base s K.A.z,
        tmv C K.M.n base s K.A.z * tmv C K.M.n base s K.zzz, tmv C K.M.n base s K.zzz) := by
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hI : Inv K.M base size C.p (· ∈ combSlots K.toComb) [K.A.x, K.A.y, K.A.z, K.zzz]
      (tmv C K.M.n base s) s := ⟨hs, hM, fun x hx => by
        simp only [TCombCfg.zzz, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> tcomb_mem, hlt, fun _ _ => rfl⟩
  rw [ztohHJ_eqN]
  refine WP.mono (zprog_ok hL hA hm ztohHJN_lt ztohHJN_reads hI (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [zσHJ, zLsHJ])) fun s' ⟨P, I⟩ => ?_
  rw [← ztohHJ_eqN] at P I
  refine zpost_of P I (fun x hx => ?_) (fun x hx => (mem_validAfter _ _).mpr (.inl hx)) ?_
  · simp only [ztohIP, List.map_cons, List.map_nil, FOp.out, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl <;> tcomb_mem
  · obtain h := ztohIP_run K.A K.zzz (tmv C K.M.n base s) (by simp only [TCombCfg.zzz, List.nodup_cons, List.nodup_nil, and_true]; hnd_ne hnd)
    obtain hz : runOps (ztohIP K.A K.zzz) (tmv C K.M.n base s) K.zzz = tmv C K.M.n base s K.zzz :=
      runOps_of_not_out _ _ fun op hop => by
        simp only [ztohIP, List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with rfl | rfl | rfl <;> simp only [FOp.out, TCombCfg.zzz] <;> hnd_ne hnd
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2, hz⟩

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

theorem TCombLay.toR {K : TCombCfg} {size : Nat} (h : TCombLay K size) : TCombLayR K size :=
  ⟨h.comb, ⟨by have := h.w; omega_using [this], h.w.2⟩, h.kbytes, h.bits, h.bitsw, h.bits_w, h.n8, h.e16, h.tbl⟩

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

/-- After the top comb's entry: `E` represents `Q`, affine, `x19 = 0`, and only `E`, `-y`, the
temporary area and `x19` changed. -/
structure HEntryPostT (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (Q : Point C) (s s' : State) :
    Prop where
  scr : Scr s' base size
  x19 : s'.gpr .x19 = BitVec.ofNat 64 0
  keep : KeepRegs (.x19 :: tcombClob K.M.n) s s'
  unch : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n),
    (K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] s.mem s'.mem
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s'.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s' K.E.x) (tmv C K.M.n base s' K.E.y) (tmv C K.M.n base s' K.E.z) Q
  z : tmv C K.M.n base s' K.E.z = 1

/-- The entry of the one comb of `K` (`J = st`) in round `i`, its digit and sign read with
`x19 = 0` and its entry selected from row `r` of the table (`x19 = r`, the row `row` at
`T + r tblBytes`), negated for a clear top tooth: `E` represents `[hDig B w st 0 i]P`. -/
theorem hentryRow_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B st i r : Nat} {T : Addr}
    {P : Point C} {row : List (Nat × Nat)} (hO : HOkR K C size 1 st) {sel : Prog isa} (hsel : TSelOk K sel)
    (hR : HRows C P 1 K.w st [row]) (hunit : UnitMod C.p (2 ^ (64 * K.M.n))) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base) (hi : i < st) (hr : r < 2 ^ 16)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hT : s.syms K.tsym = T)
    (hTM : TblMem s (T + BitVec.ofNat 64 (r * K.tblBytes)) (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [row]))
    (hout : ∀ i < (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [row]).length, ∀ b < 8,
      size ≤ ofs base (T + BitVec.ofNat 64 (r * K.tblBytes) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    WP isa (.block ([.movz .x .x19 0 0] ++ K.hdigit st i ++ [.movz .x .x19 (BitVec.ofNat 16 r) 0])) s fun s₁ =>
      WP isa sel s₁ fun s₂ => WP isa (.block ([.movz .x .x19 0 0] ++ K.hnegY st i)) s₂ fun s' =>
        HEntryPostT K C base size (zmul (hDig B K.w st 0 i) P) s s' := by
  have hn := hs.nowrap
  have hL := hO.lay
  have hA := hO.A
  have hJ := hO.J
  have hws := hO.ws
  have hw := hL.w
  have hn4 := hL.n8
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  have hbitsw := hL.bitsw
  obtain hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain htmp : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.tmp x hx
  obtain ⟨hE, hap⟩ := combLay_E hL.comb hA
  dsimp only [TCombCfg.toComb] at hE hap
  obtain hwi : K.w * st * 0 + K.w * st ≤ K.w * K.J := by rw [hJ, Nat.mul_one]; omega_using []
  obtain hst4 : K.bits + K.w * st ≤ 4096 := by rw [hJ, Nat.mul_one] at hbitsw; exact hbitsw
  obtain hNb : K.bits + K.w * K.J ≤ size := by omega_using [hzw, hbits']
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono_syms (setCounter_ok s (j := 0) (by decide)) fun s₀ ⟨b₀, k₀⟩ sy₀ => ?_
  obtain hs₀ := hs.of_keeps k₀ (by decide)
  obtain hbits₀ : ∀ q < K.w * K.J, s₀.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun q hq => by rw [k₀.mem]; exact hbits q hq
  rw [WP.block_append_iff]
  refine WP.mono_syms (hdigit_ok K hs₀ (B := B) (c := 0) (N := K.w * K.J) (by omega_using [hw]) hw.2 hws hi hwi
    hNb hst4 b₀ hbits₀) fun s₁' ⟨m₁, k₁'⟩ sy₁' => ?_
  obtain hs₁' := hs₀.of_keeps k₁' (by decide)
  refine WP.mono_syms (setCounter_ok s₁' hr) fun s₁ ⟨hx₁, k₁''⟩ sy₁ => ?_
  obtain hs₁ := hs₁'.of_keeps k₁'' (by decide)
  obtain k₁ : Keeps [.x19, .x2, .x3, .x4, .x16] s s₁ :=
    ((k₀.mono fun r hr => by simp at hr; simp [hr]).trans (k₁'.mono fun r hr => by simp at hr; simp [hr])).trans
      (k₁''.mono fun r hr => by simp at hr; simp [hr])
  obtain m₁' : s₁.gpr .x2 = BitVec.ofNat 64 (hIdx B K.w st 0 i + 1) := by
    rw [k₁''.gpr _ (by decide), m₁]
  obtain hidx := hIdx_lt B K.w st 0 i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain hmag : hIdx B K.w st 0 i + 1 ≤ K.H := by omega_using [hidx, hHd]
  obtain hlen := tcombWords_length (n := K.M.n) (R := 2 ^ (64 * K.M.n)) (p := C.p) hR.len hR.lenH
  obtain hreg : InRegions (s₁.rd ++ s₁.wr) (T + BitVec.ofNat 64 (r * K.tblBytes)) (16 * K.M.n * K.H) := by
    obtain ⟨r', hr', hcn⟩ := hTM.rd
    refine ⟨r', by rw [k₁.rd, k₁.wr]; exact hr', ?_⟩
    rw [hlen] at hcn
    rw [show 16 * K.M.n * K.H = 8 * (1 * (2 ^ (K.w - 1) * (2 * K.M.n))) by rw [hHd]; grind]
    exact hcn
  obtain hHe : K.H % 2 = 0 := by
    unfold TCombCfg.H; rw [show K.w - 1 = (K.w - 2) + 1 by omega_using [hw], Nat.pow_succ]; omega_using []
  obtain hT0 : ∀ x : Nat, T + BitVec.ofNat 64 (r * K.tblBytes) + BitVec.ofNat 64 (0 * x) =
      T + BitVec.ofNat 64 (r * K.tblBytes) := fun x => by
    rw [Nat.zero_mul]; exact BitVec.add_zero _
  obtain hout' : ∀ e < K.H, ∀ i' < 2 * K.M.n, ∀ b < 8, size ≤ ofs base
      (T + BitVec.ofNat 64 (r * K.tblBytes) + BitVec.ofNat 64 (16 * K.M.n * e + 8 * i') + BitVec.ofNat 64 b) :=
    fun e he i' hi' b hb => by
      obtain h := tbl_addr (T + BitVec.ofNat 64 (r * K.tblBytes)) K.M.n K.H 0 e i'
      rw [hT0] at h
      rw [h]
      refine hout _ ?_ b hb
      rw [hlen, ← hHd]
      have := Nat.mul_le_mul_right (2 * K.M.n) (show e + 1 ≤ K.H from he)
      rw [Nat.succ_mul] at this; omega_using [hi', this]
  refine WP.mono (hsel hs₁ hx₁ m₁' hmag hHe (Nat.two_pow_pos _) hL.tbl.1 hL.tbl.2 hHle
    (by rw [sy₁, sy₁', sy₀]; exact hT) hE hL.e16 hap (Nat.lt_trans hone_lt hO.pn) hreg hout') fun s₂ h₂ => ?_
  obtain ⟨ex₂, ey₂, ez₂, k₂, U₂⟩ := h₂
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at ex₂ ey₂ ez₂
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hone_lt
  -- The selected coordinates.
  obtain ⟨hentx, henty⟩ := tbl_entry hTM hR.len hR.lenH (j := 0) (by decide) (m := hIdx B K.w st 0 i) hidx
    (Nat.lt_trans (Nat.mod_lt _ hp0) hO.pn) (Nat.lt_trans (Nat.mod_lt _ hp0) hO.pn)
  rw [hT0, ← k₁.mem] at hentx henty
  rw [hentx] at ex₂
  rw [henty] at ey₂
  obtain hs₂ := hs₁.of_keepRegs k₂ (sel_regs hn4 (Or.inl rfl))
  obtain hEW := entryW_sub (K := K.toComb)
  dsimp only [TCombCfg.toComb] at hEW
  obtain U₂' : Unch base (combW K.toComb) s.mem s₂.mem := by
    rw [← k₁.mem]
    exact U₂.mono fun w hw => hEW w (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h | h <;> simp [h])
  obtain hmoW := combW_mo hL.comb hM
  obtain hM₂ : ModOkA K.M size C.p s₂.mem base := hM.unch U₂' hmoW hn
  obtain hzW := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
  dsimp only [TCombCfg.toComb] at hzW
  obtain hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0 := by
    rw [U₂'.wordsVal hzW (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hz]
  obtain hEy₂ : wordsVal s₂.mem base K.E.y K.M.n < C.p := by
    rw [ey₂]; exact Nat.mod_lt _ hp0
  rw [WP.block_append_iff]
  refine WP.mono_syms (setCounter_ok s₂ (j := 0) (by decide)) fun s₂' ⟨b₂', k₂'⟩ _ => ?_
  obtain hs₂' := hs₂.of_keeps k₂' (by decide)
  obtain hM₂' : ModOkA K.M size C.p s₂'.mem base := by rw [k₂'.mem]; exact hM₂
  obtain hz₂' : wordsVal s₂'.mem base K.zero K.M.n = 0 := by rw [k₂'.mem]; exact hz₂
  obtain hEy₂' : wordsVal s₂'.mem base K.E.y K.M.n < C.p := by rw [k₂'.mem]; exact hEy₂
  rw [TCombCfg.hnegY, List.append_assoc, WP.block_append_iff]
  obtain hneg := hle K.neg (by tcomb_mem)
  obtain hzl := hle K.zero (by tcomb_mem)
  refine WP.mono (sub_ok hs₂' hM₂' hA.mod (o := K.neg) (a := K.zero) (b := K.E.y) hneg hzl
    (hE K.E.y (by simp)).1 (hA.sl _ (by tcomb_mem)) (hA.sl _ (by tcomb_mem)) (hE K.E.y (by simp)).2
    (by rw [hz₂']; exact hp0) hEy₂') fun s₃ ⟨k₃, e₃⟩ => ?_
  obtain hs₃ : Scr s₃ base size := ⟨(k₃.gpr _ (x0_not_clob _)).trans hs₂'.x0, k₃.wr ▸ hs₂'.wr,
    hs₂'.nowrap, hs₂'.enc⟩
  have U₃ := k₃.unch
  obtain U₂₃ : Unch base (combW K.toComb) s.mem s₃.mem := by
    obtain U₃' : Unch base [(K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] s₂.mem s₃.mem := by
      rw [← k₂'.mem]; exact U₃
    exact (U₂'.trans U₃').mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · exact hEW w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; clear * - hw; grind)
  obtain hx₃ : s₃.gpr .x19 = BitVec.ofNat 64 0 := by
    rw [k₃.gpr _ (x19_not_clob _), b₂']
  obtain hbits₃ : ∀ q < K.w * K.J, s₃.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by
      rw [U₂₃.byte (fun w hw => by have := hL.bits_w w hw; omega_using [hzw, ht, this]) (by omega_using [hbitsw, ht])]
      exact hbits t ht
  rw [WP.block_append_iff]
  refine WP.mono (hsignMask_ok K hs₃ (B := B) (c := 0) (N := K.w * K.J) (by omega_using [hw]) hws hi hwi hNb hst4
    hx₃ hbits₃) fun s₄ ⟨x₄, k₄⟩ => ?_
  obtain hs₄ := hs₃.of_keeps k₄ (by decide)
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain yneg := hL.comb.apart₂ (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) hnd.2.2.2.2.1.2.1
  have xy := hap.1
  have xz := hap.2.1
  have yz := hap.2.2
  obtain xneg := hL.comb.apart₂ (x := K.E.x) (y := K.neg) (by tcomb_mem) (by tcomb_mem) hnd.2.2.2.1.2.2.1
  obtain zneg := hL.comb.apart₂ (x := K.E.z) (y := K.neg) (by tcomb_mem) (by tcomb_mem) hnd.2.2.2.2.2.1.1
  obtain hEx := hE K.E.x (by simp)
  obtain hEy := hE K.E.y (by simp)
  obtain hEz := hE K.E.z (by simp)
  obtain tx := htmp K.E.x (by tcomb_mem)
  obtain ty := htmp K.E.y (by tcomb_mem)
  obtain tz := htmp K.E.z (by tcomb_mem)
  dsimp only [TCombCfg.toComb] at yneg xneg zneg
  refine WP.mono (sel_ok (!hTop B K.w st 0 i) K.M.n hs₄ (by rw [x₄]; rfl) (o := K.E.y)
    (a := K.E.y) (b := K.neg) hEy.1 hEy.1 hneg hEy.2 hEy.2 (hA.sl _ (by tcomb_mem))
    (Or.inl (Nat.le_refl _)) (by omega_using [yneg])) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  -- The values.
  have m₄ : s₄.mem = s₃.mem := k₄.mem
  have m₂' : s₂'.mem = s₂.mem := k₂'.mem
  obtain vx : wordsVal s₅.mem base K.E.x K.M.n = wordsVal s₂.mem base K.E.x K.M.n := by
    rw [O₅.wordsVal (by omega_using [xy]) (by omega_using [hn, hEx]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_using [xneg, tx]) (by omega_using [hn, hEx]), m₂']
  obtain vz : wordsVal s₅.mem base K.E.z K.M.n = wordsVal s₂.mem base K.E.z K.M.n := by
    rw [O₅.wordsVal (by omega_using [yz]) (by omega_using [hn, hEz]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_using [zneg, tz]) (by omega_using [hn, hEz]), m₂']
  obtain vy₃ : wordsVal s₃.mem base K.E.y K.M.n = wordsVal s₂.mem base K.E.y K.M.n := by
    rw [U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_using [yneg, ty]) (by omega_using [hn, hEy]), m₂']
  obtain vy : wordsVal s₅.mem base K.E.y K.M.n = if (!hTop B K.w st 0 i) then
      (0 + C.p - wordsVal s₂.mem base K.E.y K.M.n) % C.p else wordsVal s₂.mem base K.E.y K.M.n := by
    rw [e₅, m₄, e₃, hz₂', vy₃, m₂']
  obtain hk : KeepRegs (.x19 :: tcombClob K.M.n) s s₅ := by
    obtain cl : ∀ r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x9, .x16, .x17] ++ entryRegs K.M.n,
        r ∈ tcombClob K.M.n := tcombClob_sub _ hn4
    obtain c1 : ∀ r ∈ clob K.M.n, r ∈ tcombClob K.M.n := fun r hr =>
      combClob_tcombClob r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
    refine (((((Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact List.mem_cons_self ..
        all_goals exact List.mem_cons_of_mem _ (cl _ (by simp))).trans (k₂.mono fun r hr => List.mem_cons_of_mem _ (cl r ?_))).trans
      ((Keeps.regs k₂').mono fun r hr => by simp at hr; simp [hr])).trans
      (((⟨k₃.gpr, k₃.rd, k₃.wr, k₃.sp⟩ : KeepRegs (clob K.M.n) s₂' s₃).mono fun r hr =>
        List.mem_cons_of_mem _ (c1 r hr)).trans
      (((Keeps.regs k₄).mono fun r hr => List.mem_cons_of_mem _ (cl r ?_)).trans
        (k₅.mono fun r hr => List.mem_cons_of_mem _ (cl r ?_))))) <;>
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; clear * - hr; grind
  -- The point the selected entry represents.
  obtain hRe : Rep C (tmv C K.M.n base s₂ K.E.x) (tmv C K.M.n base s₂ K.E.y) (tmv C K.M.n base s₂ K.E.z)
      (ptN C (combAt [row] 0 (hIdx B K.w st 0 i))) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [ex₂, ey₂, ez₂, toM_mont hunit, toM_mont hunit, hone]
    exact rep_affine' hO.law _ _
  refine ⟨hs₄.of_keepRegs k₅ (by decide), ?_, hk, ?_, ?_, ?_, ?_⟩
  · rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide), hx₃]
  · rw [← k₁.mem]
    rw [← m₂'] at U₂
    refine ((U₂.trans (U₃.trans (m₄ ▸ O₅.unch))).mono ?_)
    · intro w hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      clear * - hw
      grind
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vx, ex₂]; exact Nat.mod_lt _ hp0
    · rw [vy]; split
      · exact Nat.mod_lt _ hp0
      · exact hEy₂
    · rw [vz, ez₂]; exact hone_lt
  · have ex : tmv C K.M.n base s₅ K.E.x = tmv C K.M.n base s₂ K.E.x := by
      show toM _ _ _ = toM _ _ _; rw [vx]
    obtain ez : tmv C K.M.n base s₅ K.E.z = tmv C K.M.n base s₂ K.E.z := by
      show toM _ _ _ = toM _ _ _; rw [vz]
    rw [ex, ez, hDig_ptR hR (by omega_using [hw]) (by decide)]
    cases ht : hTop B K.w st 0 i
    · have hy : tmv C K.M.n base s₅ K.E.y = -tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = -toM _ _ _
        rw [vy, ht]
        simp only [Bool.not_false, ↓reduceIte]
        rw [toM_sub (by omega_using [hEy₂]), toM_zero]
        clear * -
        grind
      rw [hy]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Rep.negY hRe
    · have hy : tmv C K.M.n base s₅ K.E.y = tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = toM _ _ _
        rw [vy, ht]; rfl
      rw [hy]
      simp only [↓reduceIte]
      exact hRe
  · show toM _ _ _ = 1
    rw [vz, ez₂]; exact hone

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

/-- `(A, zzz) = (A, zzz) + E` by the mixed addition, from the invariant at `s` and the entry
`[z']P` (affine) at `s₃`, where `g` holds the sum before it neither `O` nor the entry. -/
theorem zsum_ok {K : TCombCfg} {base : Addr} {size : Nat} {P : Point C} (hL : TCombLay K size)
    (hA : CombA K.toComb) (hC : Law C) (hO : ZDvd C P) (hP : onCurve C P = true)
    (hunit : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {s₀ s s₃ : State} {g : Prop} {z z' : Int}
    {j j' : Nat} (hI : HInvZ K C base size P s₀ s g z j) (hs₃ : Scr s₃ base size)
    (U₃ : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n),
      (K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] s.mem s₃.mem)
    (k₃ : KeepRegs (tcombClob K.M.n) s s₃) (hx₃ : s₃.gpr .x19 = BitVec.ofNat 64 j')
    (lt₃ : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₃.mem base x K.M.n < C.p)
    (rep₃ : Rep C (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) (tmv C K.M.n base s₃ K.E.z)
      (zmul z' P)) (ez₃ : tmv C K.M.n base s₃ K.E.z = 1) (sy₃ : s₃.syms = s.syms)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - z')) :
    WP isa K.maddHJ s₃ fun s' => HInvZ K C base size P s₀ s' g (z + z') j' := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hEW := entryW_sub (K := K.toComb)
  dsimp only [TCombCfg.toComb] at hEW
  obtain U₁₃ : Unch base (combW K.toComb) s.mem s₃.mem := U₃.mono fun w hw => hEW w hw
  obtain hM₃ : ModOkA K.M size C.p s₃.mem base := hI.mod.unch U₁₃ (combW_mo hL.comb hI.mod) hn
  obtain hAx := entry_keepsA hL hsz U₃
  obtain hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz, K.E.x, K.E.y], wordsVal s₃.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact hI.lt _ (by simp)
    · exact lt₃ _ (by simp)
    · exact lt₃ _ (by simp)
  refine WP.mono_syms (maddHJ_ok hL hA hunit hs₃ hM₃ hlt) fun s' Z sy' => ?_
  refine ⟨Z.scr, by rw [Z.keep.gpr _ (x19_not_clob _), hx₃], hI.keep.trans (k₃.trans (Z.keep.mono fun r hr =>
      combClob_tcombClob r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr))))),
    (hI.unch.trans (U₁₃.trans Z.unch)).mono fun w hw => ?_, Z.mod, Z.lt, fun hg => ?_,
    by rw [sy', sy₃]; exact hI.syms⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact List.mem_append_left _ (by rcases List.mem_append.mp hw with h | h <;> exact h)
  obtain ⟨hn0, hne⟩ := hsafe hg
  rw [ez₃] at rep₃
  obtain hQa := Rep.eq_affine hC rep₃
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], tmv C K.M.n base s₃ x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  obtain hrepA : InvZ C (tmv C K.M.n base s₃ K.A.x) (tmv C K.M.n base s₃ K.A.y)
      (tmv C K.M.n base s₃ K.A.z) (tmv C K.M.n base s₃ K.zzz) (zmul z P) := by
    rw [tA _ (by simp), tA _ (by simp), tA _ (by simp), tA _ (by simp)]; exact hI.rep hg
  obtain hQ0 : zmul z P ≠ .infinity := fun e => hn0 (by
    have := hO z 0 (by rw [e, zmul_zero']); simpa using this)
  obtain hne' : zmul z P ≠ zmul z' P := fun e => hne (hO _ _ e)
  obtain hon : onCurve C (zmul z' P) = true := hC.onCurve_zmul hP _
  rw [hQa] at hon hne'
  obtain h := InvZ.maddAny hC (hC.onCurve_zmul hP z) hon hrepA hQ0 hne'
  rw [← Z.val, ← hQa, hC.add_zmul hP] at h
  exact h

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

/-! ## The steps -/

/-- Comb `j - 1` of round `i`: its entry added to `A` by the mixed addition, where `g` holds
the sum before it neither `O` nor the entry. -/
theorem stepHJ_ok {K : TCombCfg} {base : Addr} {size B B' nc st t i rT : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {wsT : List (BitVec 64)} (hO : HOk K C size nc st)
    (hLt : TCombLayR (K.topCfg st t) size) (hV : HVals K C P nc st tbl) (hOr : ZDvd C P)
    (hkb : K.kbytes = K.w * K.J) {s₀ : State} (hs₀ : Scr s₀ base size) (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedZ K C base size st t s₀ B B' T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) wsT rT)
    (hi : i < st) {g : Prop} {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j ≤ nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st (j - 1) i))
    (hI : HInvZ K C base size P s₀ s g z j) :
    WP isa (K.stepHJ st i) s fun s' =>
      HInvZ K C base size P s₀ s' g (z + hDig B K.w st (j - 1) i) (j - 1) ∧
        s'.gpr .x19 = BitVec.ofNat 64 (j - 1) := by
  have hn := hI.scr.nowrap
  have hL := hO.lay
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  obtain hF' := hF.of_unch hL hLt hkb hs₀ hM₀ hI.unch hI.syms (by rw [hI.keep.rd, hI.keep.wr])
  unfold TCombCfg.stepHJ
  refine WP.seq ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono_syms (decCounter_ok s hj (by omega_using [hjn, hnc64]) hI.x19) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.mem
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hF'.tbl.unch (by rw [k₁.rd, k₁.wr]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentry_ok (B := B) hO (selectL_ok K hO.n8 hO.xy) hV hs₁ (by rw [hm₁]; exact hI.mod) hi
      (c := j - 1) (by omega_using [hjn, hj]) b₁ (fun q hq => by rw [hm₁]; exact hF'.bits q hq)
      (by rw [hm₁]; exact hF'.zero) (by rw [sy₁]; exact hF'.tsym) hTM hF.out)
    fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ h₃ sy₃ => WP.seq (WP.mono_syms h₃ fun s₄ ⟨E₄, z₄⟩ sy₄ => ?_))
  obtain I₁ : HInvZ K C base size P s₀ s₁ g z (j - 1) :=
    ⟨hs₁, b₁, hI.keep.trans ((Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact combClob_tcombClob _ (by simp [combClob])),
      by rw [hm₁]; exact hI.unch, by rw [hm₁]; exact hI.mod, fun x hx => by rw [hm₁]; exact hI.lt x hx,
      by have e : ∀ x, tmv C K.M.n base s₁ x = tmv C K.M.n base s x := fun x => by
           show toM _ _ _ = toM _ _ _; rw [hm₁]
         rw [e, e, e, e]; exact hI.rep,
      by rw [sy₁]; exact hI.syms⟩
  refine WP.mono (zsum_ok hL hO.A hO.law hOr hV.hamb.onP hV.unit I₁ E₄.scr E₄.unch E₄.keep
    (by rw [E₄.x19, b₁]) E₄.lt E₄.rep z₄ (by rw [sy₄, sy₃, sy₂]) hsafe) fun s' I' => ⟨I', I'.x19⟩

/-- `x19 = v` keeps the invariant. -/
theorem HInvZ.setX19 {K : TCombCfg} {base : Addr} {size : Nat} {P : Point C} {s₀ s : State} {g : Prop}
    {z : Int} {j v : Nat} (hv : v < 2 ^ 16) (hI : HInvZ K C base size P s₀ s g z j) :
    WP isa (.block [.movz .x .x19 (BitVec.ofNat 16 v) 0]) s fun t => HInvZ K C base size P s₀ t g z v := by
  refine WP.mono_syms (setCounter_ok s hv) fun t ⟨b, k⟩ sy => ?_
  have m : t.mem = s.mem := k.mem
  have e : ∀ x, tmv C K.M.n base t x = tmv C K.M.n base s x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [m]
  exact ⟨hI.scr.of_keeps k (by decide), b, hI.keep.trans ((Keeps.regs k).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact combClob_tcombClob _ (by simp [combClob])), by rw [m]; exact hI.unch,
    by rw [m]; exact hI.mod, fun x hx => by rw [m]; exact hI.lt x hx, by rw [e, e, e, e]; exact hI.rep,
    by rw [sy]; exact hI.syms⟩

/-- The full combs of round `i` from `n` down: their digits added to `A`. -/
theorem fullLoopHJ_ok {K : TCombCfg} {base : Addr} {size B B' nc st t i rT : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {wsT : List (BitVec 64)} (hO : HOk K C size nc st)
    (hLt : TCombLayR (K.topCfg st t) size) (hV : HVals K C P nc st tbl) (hOr : ZDvd C P)
    (hkb : K.kbytes = K.w * K.J) {s₀ : State} (hs₀ : Scr s₀ base size) (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedZ K C base size st t s₀ B B' T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) wsT rT)
    (hi : i < st) {g : Prop} {z₀ : Int} {n : Nat} (hn1 : 1 ≤ n) (hnn : n ≤ nc)
    (hsafe : g → ∀ j, 1 ≤ j → j ≤ nc → ¬ (C.n : Int) ∣ (z₀ + hPartT B K.w st nc i j) ∧
      ¬ (C.n : Int) ∣ (z₀ + hPartT B K.w st nc i j - hDig B K.w st (j - 1) i))
    {s : State} (hI : HInvZ K C base size P s₀ s g (z₀ + hPartT B K.w st nc i n) n) :
    WP isa (.loop (K.stepHJ st i) (.nonzero .x .x19)) s fun s' =>
      HInvZ K C base size P s₀ s' g (z₀ + hRound B K.w st nc i) 0 := by
  obtain hnc : nc ≤ 4096 := by
    have := hO.lay.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  exact countLoop_ok (Inv := fun j s => HInvZ K C base size P s₀ s g (z₀ + hPartT B K.w st nc i j) j) (n := n)
    (by omega_arith)
    (fun j s h1 h2 I => WP.mono (stepHJ_ok hO hLt hV hOr hkb hs₀ hM₀ hF hi h1 (Nat.le_trans h2 hnn)
        (fun hg => hsafe hg j h1 (Nat.le_trans h2 hnn)) I) fun s' ⟨I', z'⟩ => by
        refine ⟨?_, z'⟩
        have e : z₀ + hPartT B K.w st nc i j + hDig B K.w st (j - 1) i = z₀ + hPartT B K.w st nc i (j - 1) := by
          rw [hPartT_step h1 (Nat.le_trans h2 hnn)]; omega_using []
        rw [e] at I'; exact I')
    (fun s I => by rw [hPartT_zero] at I; exact I) hn1 hI

/-- The full combs of round `i`, from the last: `x19 = nc`, then the loop. -/
theorem fullHJ_ok {K : TCombCfg} {base : Addr} {size B B' nc st t i rT : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {wsT : List (BitVec 64)} (hO : HOk K C size nc st)
    (hLt : TCombLayR (K.topCfg st t) size) (hV : HVals K C P nc st tbl) (hOr : ZDvd C P)
    (hkb : K.kbytes = K.w * K.J) {s₀ : State} (hs₀ : Scr s₀ base size) (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedZ K C base size st t s₀ B B' T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) wsT rT)
    (hi : i < st) (hnc1 : 1 ≤ nc) {g : Prop} {z₀ : Int} {j : Nat}
    (hsafe : g → ∀ j, 1 ≤ j → j ≤ nc → ¬ (C.n : Int) ∣ (z₀ + hPartT B K.w st nc i j) ∧
      ¬ (C.n : Int) ∣ (z₀ + hPartT B K.w st nc i j - hDig B K.w st (j - 1) i))
    {s : State} (hI : HInvZ K C base size P s₀ s g z₀ j) :
    WP isa (K.fullHJ st i) s fun s' => HInvZ K C base size P s₀ s' g (z₀ + hRound B K.w st nc i) 0 := by
  obtain hJd : K.J / st = nc := by rw [hO.J]; exact Nat.mul_div_cancel_left nc (by omega_using [hi])
  obtain hnc : nc ≤ 4096 := by
    have := hO.lay.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  unfold TCombCfg.fullHJ
  rw [hJd]
  refine WP.seq (WP.mono (hI.setX19 (v := nc) (by omega_arith)) fun s₁ I₁ => ?_)
  refine fullLoopHJ_ok hO hLt hV hOr hkb hs₀ hM₀ hF hi hnc1 (Nat.le_refl _) hsafe ?_
  rw [hPartT_top, Int.add_zero]; exact I₁

/-- `(A, zzz) = 2 (A, zzz)`. -/
theorem dblStepHJ_ok {K : TCombCfg} {base : Addr} {size B B' st t rT : Nat} {T : Addr} {P : Point C}
    {wsF wsT : List (BitVec 64)} (hL : TCombLay K size) (hLt : TCombLayR (K.topCfg st t) size)
    (hA : CombA K.toComb) (hC : Law C) (hP : onCurve C P = true) (hunit : UnitMod C.p (2 ^ (64 * K.M.n)))
    [NeZero C.p] (hkb : K.kbytes = K.w * K.J) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base) (hF : HFixedZ K C base size st t s₀ B B' T wsF wsT rT)
    {g : Prop} {z : Int} {j : Nat} {s : State} (hI : HInvZ K C base size P s₀ s g z j) :
    WP isa K.dblHJ s fun s' => HInvZ K C base size P s₀ s' g (2 * z) j := by
  have hn := hI.scr.nowrap
  obtain hF' := hF.of_unch hL hLt hkb hs₀ hM₀ hI.unch hI.syms (by rw [hI.keep.rd, hI.keep.wr])
  obtain hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz, K.S.a], wordsVal s.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hI.lt _ (by simp)
    · exact hI.lt _ (by simp)
    · exact hI.lt _ (by simp)
    · exact hI.lt _ (by simp)
    · exact hF'.ro_lt _ (by tcomb_mem)
  refine WP.mono_syms (dblHJ_ok hL hA hunit hI.scr hI.mod hlt) fun s' Z sy' => ?_
  refine ⟨Z.scr, by rw [Z.keep.gpr _ (x19_not_clob _), hI.x19], hI.keep.trans (Z.keep.mono fun r hr =>
      combClob_tcombClob r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))),
    (hI.unch.trans Z.unch).mono fun w hw => ?_, Z.mod, Z.lt, fun hg => ?_, by rw [sy']; exact hI.syms⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact List.mem_append_left _ hw
  obtain h := InvZ.dblAny hC (hC.onCurve_zmul hP z) (hI.rep hg)
  rw [← hF'.a, ← Z.val, hC.add_zmul hP, ← Int.two_mul] at h
  exact h

/-- The top comb's digit over `[2^q]P` as a multiple of `P` (`hTopD`). -/
theorem hC_zmul_mul_top (hC : Law C) {P : Point C} (hP : onCurve C P = true) {B' t st q i : Nat} :
    zmul (hDig B' t st 0 i) (zmul (2 ^ q) P) = zmul (hTopD B' t st q i) P := by
  rw [hC.zmul_mul hP]; rfl

/-- The top comb of round `i`: its entry (`topEntry`, the digit `hTopD B' t st q i` from the row of
`[2^q]P`) added to `A`. -/
theorem topStepHJ_ok {K : TCombCfg} {base : Addr} {size B B' nc st t i q : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {row : List (Nat × Nat)} (hO : HOk K C size nc st)
    (hOt : HOkR (K.topCfg st t) C size 1 st) (hV : HVals K C P nc st tbl)
    (hR : HRows C (zmul (2 ^ q) P) 1 t st [row]) (hOr : ZDvd C P) (hkb : K.kbytes = K.w * K.J)
    (hr : K.topRow st t < 2 ^ 16) {s₀ : State} (hs₀ : Scr s₀ base size) (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedZ K C base size st t s₀ B B' T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)
      (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [row]) (K.topRow st t * (K.topCfg st t).tblBytes))
    (hi : i < st) {g : Prop} {j : Nat} {z : Int} {s : State}
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hTopD B' t st q i))
    (hI : HInvZ K C base size P s₀ s g z j) :
    WP isa (K.topEntry st t i) s fun s₃ => WP isa K.maddHJ s₃ fun s' =>
      HInvZ K C base size P s₀ s' g (z + hTopD B' t st q i) 0 := by
  have hL := hO.lay
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hF' := hF.of_unch hL hOt.lay hkb hs₀ hM₀ hI.unch hI.syms (by rw [hI.keep.rd, hI.keep.wr])
  unfold TCombCfg.topEntry
  refine WP.seq (WP.mono_syms (hentryRow_ok (K := K.topCfg st t) (B := B') hOt
      (selectL_ok _ hOt.n8 hOt.xy) hR hV.unit hV.one_lt hV.one hI.scr hI.mod hi hr hF'.tbits hF'.zero
      hF'.tsym hF'.tblT hF'.outT)
    fun s₁ h₁ sy₁ => WP.seq (WP.mono_syms h₁ fun s₂ h₂ sy₂ => WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_))
  dsimp only [TCombCfg.topCfg] at E₃
  have rep := E₃.rep
  rw [hC_zmul_mul_top hO.law hV.hamb.onP] at rep
  exact zsum_ok hL hO.A hO.law hOr hV.hamb.onP hV.unit hI E₃.scr E₃.unch
    (E₃.keep.mono fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ combClob_tcombClob _ (by simp [combClob]))
      id) E₃.x19 E₃.lt rep E₃.z (by rw [sy₃, sy₂, sy₁]) hsafe

/-- What every round of the comb needs. -/
structure HCombZ (K : TCombCfg) (C : Curve) (base : Addr) (size nc st t q : Nat) (P : Point C)
    (tbl : List (List (Nat × Nat))) (row : List (Nat × Nat)) : Prop where
  O : HOk K C size nc st
  Ot : HOkR (K.topCfg st t) C size 1 st
  V : HVals K C P nc st tbl
  R : HRows C (zmul (2 ^ q) P) 1 t st [row]
  ord : ZDvd C P
  kb : K.kbytes = K.w * K.J
  r : K.topRow st t < 2 ^ 16
  nc1 : 1 ≤ nc

/-- The rounds `i - 1` down to `0`, each after a doubling: from `A = [hHiT i]P`,
`A = [hHiT 0]P` where `g` holds. -/
theorem roundsHJT_ok {K : TCombCfg} {base : Addr} {size B B' nc st t q : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {row : List (Nat × Nat)} (h : HCombZ K C base size nc st t q P tbl row)
    {s₀ : State} (hs₀ : Scr s₀ base size) (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedZ K C base size st t s₀ B B' T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)
      (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [row]) (K.topRow st t * (K.topCfg st t).tblBytes))
    {g : Prop} (hsafe : HSafeT C B B' K.w t st nc q g) :
    ∀ i, i < st → ∀ {j : Nat} {s : State},
      HInvZ K C base size P s₀ s g (hHiT B B' K.w t st nc q i) j →
      WP isa (K.roundsHJT st t i) s fun s' => ∃ j', HInvZ K C base size P s₀ s' g (hHiT B B' K.w t st nc q 0) j'
  | 0, _, j, s, hI => WP.block_nil ⟨j, hI⟩
  | i + 1, hi, j, s, hI => by
    obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) h.V.one_lt
    obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
    rw [TCombCfg.roundsHJT]
    refine WP.seq (WP.mono (dblStepHJ_ok h.O.lay h.Ot.lay h.O.A h.O.law h.V.hamb.onP h.V.unit h.kb hs₀ hM₀ hF hI)
      fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (topStepHJ_ok h.O h.Ot h.V h.R h.ord h.kb h.r hs₀ hM₀ hF (i := i) (by omega_using [hi])
      (fun hg => (hsafe hg).1 i hi) I₁) fun s₂ h₂ => WP.seq (WP.mono h₂ fun s₃ I₃ => ?_))
    refine WP.seq (WP.mono (fullHJ_ok h.O h.Ot.lay h.V h.ord h.kb hs₀ hM₀ hF (i := i) (by omega_using [hi]) h.nc1
      (fun hg j h1 h2 => (hsafe hg).2 i (by omega_using [hi]) j h1 h2) I₃) fun s₄ I₄ => ?_)
    rw [show 2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i + hRound B K.w st nc i =
      hHiT B B' K.w t st nc q i by rw [hHiT_step (r := i) (by omega_using [hi])]; omega_using []] at I₄
    exact roundsHJT_ok h hs₀ hM₀ hF hsafe i (by omega_using [hi]) I₄

/-- `A` in homogeneous coordinates (`ztohIP`), with `Y = 1` where `Z = 0` (`outFix`). -/
theorem outZHJ_ok {K : TCombCfg} {base : Addr} {size : Nat} {P Q : Point C} (hL : TCombLay K size)
    (hA : CombA K.toComb) (hC : Law C) (hunit : UnitMod C.p (2 ^ (64 * K.M.n))) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) (hpn : C.p < 2 ^ (64 * K.M.n)) [NeZero C.p]
    {s₀ : State} (hs₀ : Scr s₀ base size) (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hz₀ : wordsVal s₀.mem base K.zero K.M.n = 0) {g : Prop} {z : Int} {j : Nat} {s : State}
    (hI : HInvZ K C base size P s₀ s g z j) (hQ : zmul z P = Q) :
    WP isa (.seq (fprogB K.M (ztohIP K.A K.zzz) true) (.block K.outFix)) s fun s' =>
      KeepRegs (tcombClob K.M.n) s₀ s' ∧ Unch base (tcombW K) s₀.mem s'.mem ∧ ModOkA K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z) Q) := by
  have hn := hs₀.nowrap
  have hn0 := hM₀.n0
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hmoW := tcombW_mo hL hM₀
  refine WP.seq (WP.mono (ztohHJ_ok hL hA hunit hI.scr hI.mod hI.lt) fun s₂ Z => ?_)
  obtain U₂ : Unch base (tcombW K) s₀.mem s₂.mem := (hI.unch.trans Z.unch).mono fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact List.mem_append_left _ hw
  obtain hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0 := by
    rw [U₂.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_arith), hz₀]
  obtain ayz : K.A.y + 8 * K.M.n ≤ K.zero ∨ K.zero + 8 * K.M.n ≤ K.A.y := by
    have := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb]) (K.A.y, 8 * K.M.n)
      (by simp [combW, combWs, TCombCfg.toComb])
    dsimp only [TCombCfg.toComb] at this; omega_arith
  refine WP.mono (outFix_ok K Z.scr hn0 (Nat.lt_trans hone_lt hpn) (hle _ (by tcomb_mem))
    (hle _ (by tcomb_mem)) (hle _ (by tcomb_mem)) (hA.sl _ (by tcomb_mem)) (hA.sl _ (by tcomb_mem))
    (hA.sl _ (by tcomb_mem)) ayz hz₂) fun s₃ ⟨ey₃, k₃, O₃⟩ => ?_
  obtain b64 : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hle x hx; omega_using [this, hn]
  obtain ex₃ : wordsVal s₃.mem base K.A.x K.M.n = wordsVal s₂.mem base K.A.x K.M.n :=
    O₃.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_find hnd)) (b64 _ (by tcomb_mem))
  obtain ez₃ : wordsVal s₃.mem base K.A.z K.M.n = wordsVal s₂.mem base K.A.z K.M.n :=
    O₃.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_find hnd)) (b64 _ (by tcomb_mem))
  obtain hAyW : (K.A.y, 8 * K.M.n) ∈ tcombW K := List.mem_append_left _ (by
    simp only [combW, combWs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      TCombCfg.toComb]; simp)
  obtain U₃ : Unch base (tcombW K) s₀.mem s₃.mem := (U₂.trans O₃.unch).mono fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact h
    · rw [List.mem_singleton.mp h]; exact hAyW
  refine ⟨?_, U₃, hM₀.unch U₃ hmoW hn, fun x hx => ?_, fun hg => ?_⟩
  · exact (hI.keep.trans (Z.keep.mono fun r hr =>
      combClob_tcombClob r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr))))).trans
      (k₃.mono fun r hr => tcombClob_sub _ hL.n8 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₃]; exact Z.lt _ (by simp)
    · rw [ey₃]; split
      · exact hone_lt
      · exact Z.lt _ (by simp)
    · rw [ez₃]; exact Z.lt _ (by simp)
  · obtain hy : tmv C K.M.n base s₃ K.A.y = if tmv C K.M.n base s₂ K.A.z = 0 then 1
        else tmv C K.M.n base s₂ K.A.y := by
      show toM _ _ _ = _
      rw [ey₃]
      by_cases h : wordsVal s₂.mem base K.A.z K.M.n = 0
      · have h' : tmv C K.M.n base s₂ K.A.z = 0 := by show toM _ _ _ = 0; rw [h]; exact toM_zero _ _
        simp only [h, h', ↓reduceIte]; exact hone
      · have h' : tmv C K.M.n base s₂ K.A.z ≠ 0 := fun h0 =>
          h ((toM_eq_zero_iff hunit (Z.lt _ (by simp))).mp h0)
        simp only [h, h', ↓reduceIte]
    obtain ex : tmv C K.M.n base s₃ K.A.x = tmv C K.M.n base s₂ K.A.x := by
      show toM _ _ _ = toM _ _ _; rw [ex₃]
    obtain ez : tmv C K.M.n base s₃ K.A.z = tmv C K.M.n base s₂ K.A.z := by
      show toM _ _ _ = toM _ _ _; rw [ez₃]
    have v := Z.val
    simp only [Prod.mk.injEq] at v
    rw [hy, ex, ez, v.1, v.2.1, v.2.2.1, ← hQ]
    exact InvZ.out hC (hI.rep hg)

/-- `[hHiT 0]P` into `A`, in homogeneous coordinates where `g` holds (`HSafeT`), by the XYZZ
comb with a narrower top comb (`combHJT`), from the bits of `B` at `K.bits` (`w J` of them) and of
`B'` at the top comb's (`t st`), with `a R mod p` in `S.a`; only `tcombClob` and `tcombW` change. -/
theorem combHJT_ok {K : TCombCfg} {base : Addr} {size B B' nc st t q : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {row : List (Nat × Nat)} (h : HCombZ K C base size nc st t q P tbl row)
    {s : State} (hs : Scr s base size) (hM : ModOkA K.M size C.p s.mem base)
    (hF : HFixedZ K C base size st t s B B' T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)
      (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [row]) (K.topRow st t * (K.topCfg st t).tblBytes))
    (hst : 1 ≤ st) {g : Prop} (hsafe : HSafeT C B B' K.w t st nc q g) :
    WP isa (K.combHJT st t) s fun s' => KeepRegs (tcombClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkA K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHiT B B' K.w t st nc q 0) P)) := by
  have hn := hs.nowrap
  have hL := h.O.lay
  have hA := h.O.A
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) h.V.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  unfold TCombCfg.combHJT
  refine WP.seq ?_
  unfold TCombCfg.topEntry
  refine WP.seq (WP.mono_syms (hentryRow_ok (K := K.topCfg st t) (B := B') h.Ot
      (selectL_ok _ h.Ot.n8 h.Ot.xy) h.R h.V.unit h.V.one_lt h.V.one hs hM (i := st - 1) (by omega_using [hst])
      h.r hF.tbits hF.zero hF.tsym hF.tblT hF.outT)
    fun s₁ h₁ sy₁ => WP.seq (WP.mono_syms h₁ fun s₂ h₂ sy₂ => WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_))
  dsimp only [TCombCfg.topCfg] at E₃
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (copyPt_ok E₃.scr (n := K.M.n) (o := K.A) (a := K.E) (fun x hx => by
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
  obtain hs₄' := E₃.scr.of_keepRegs k₄' (by decide)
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
  obtain ezE : wordsVal s₄'.mem base K.E.z K.M.n = wordsVal s₃.mem base K.E.z K.M.n :=
    O₄'.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by hnd_ne hnd)) (b64 _ (by tcomb_mem))
  obtain hEW := entryW_sub (K := K.toComb)
  dsimp only [TCombCfg.toComb] at hEW
  obtain hzW : (K.zzz, 8 * K.M.n) ∈ combW K.toComb := combW_of_ws (by simp only [TCombCfg.zzz]; tcomb_mem)
  obtain U : Unch base (combW K.toComb) s.mem s₄.mem :=
    (((E₃.unch.mono hEW).trans (O₄'.mono (combSelW_A_sub (K := K.toComb)))).trans
      (O₅.unch.mono fun w hw => by rw [List.mem_singleton.mp hw]; exact hzW)).mono fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · rcases List.mem_append.mp h with h | h <;> exact h
        · exact h
  obtain hmoW := tcombW_mo hL hM
  obtain I₄ : HInvZ K C base size P s s₄ g
      (2 * hHiT B B' K.w t st nc q (st - 1 + 1) + hTopD B' t st q (st - 1)) 0 := by
    rw [Nat.sub_add_cancel hst, hHiT_top, Int.mul_zero, Int.zero_add]
    refine ⟨hs₄'.of_keepRegs k₅ (by decide), by rw [k₅.gpr _ (by decide), k₄'.gpr _ (by decide), E₃.x19], ?_,
      (Unch.mono U fun w hw => List.mem_append_left _ hw), hM.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn,
      fun x hx => ?_, fun _ => ?_, by rw [sy₅, sy₄', sy₃, sy₂, sy₁]⟩
    · exact (E₃.keep.mono fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ combClob_tcombClob _
        (by simp [combClob])) id).trans ((k₄'.trans k₅).mono fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact tcombClob_sub _ hL.n8 _ (by simp))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hA5 _ (by simp), ex₄]; exact E₃.lt _ (by simp)
      · rw [hA5 _ (by simp), ey₄]; exact E₃.lt _ (by simp)
      · rw [hA5 _ (by simp), ez₄]; exact E₃.lt _ (by simp)
      · rw [e₅, ezE]; exact E₃.lt _ (by simp)
    · have e : ∀ {x y : Nat}, wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base y K.M.n →
          tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
      rw [e (by rw [hA5 _ (by simp), ex₄]), e (by rw [hA5 _ (by simp), ey₄]), e (by rw [hA5 _ (by simp), ez₄]),
        e (by rw [e₅, ezE]), E₃.z]
      have r := E₃.rep
      rw [E₃.z, hC_zmul_mul_top h.O.law h.V.hamb.onP] at r
      exact InvZ.of_rep1 r
  refine WP.seq (WP.mono (fullHJ_ok h.O h.Ot.lay h.V h.ord h.kb hs hM hF (i := st - 1) (by omega_using [hst]) h.nc1
    (fun hg j h1 h2 => (hsafe hg).2 (st - 1) (by omega_using [hst]) j h1 h2) I₄) fun s₅ I₅ => ?_)
  rw [show 2 * hHiT B B' K.w t st nc q (st - 1 + 1) + hTopD B' t st q (st - 1) + hRound B K.w st nc (st - 1) =
      hHiT B B' K.w t st nc q (st - 1) by rw [hHiT_step (r := st - 1) (by omega_using [hst])]; omega_using []] at I₅
  refine WP.seq (WP.mono (roundsHJT_ok h hs hM hF hsafe (st - 1) (by omega_using [hst]) I₅) fun s₆ ⟨_, I₆⟩ => ?_)
  exact outZHJ_ok hL hA h.O.law h.V.unit h.V.one_lt h.V.one h.O.pn hs hM hF.zero I₆ rfl

end VG.Proof.Weierstrass.AArch64
