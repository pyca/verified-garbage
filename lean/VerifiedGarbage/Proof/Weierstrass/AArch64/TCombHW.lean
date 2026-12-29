module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHW
public import VerifiedGarbage.Proof.Framework.AArch64.InterleaveTable
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Proof.Weierstrass.AArch64.FprogJ
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombHJ
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombJ
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJStep
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
import Mathlib.Tactic.ClearExcept
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
import VerifiedGarbage.Proof.Weierstrass.AArch64.MontSaves
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJDigit
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJOut
import VerifiedGarbage.Proof.Weierstrass.CombFrame
import VerifiedGarbage.Proof.Weierstrass.HambTwo
import VerifiedGarbage.Proof.Weierstrass.XyzzIP
import VerifiedGarbage.Proof.X25519.AArch64.Ops

/-!
# The pipelined comb on AArch64

`TCombCfg.combJP` (`Impl/Weierstrass/AArch64/TCombJ.lean`): window `1`'s
entry is selected and negated before the loop (`tentryJ_ok`); iteration `j`
then adds window `j`'s entry while it selects window `j + 1`'s: the pass of
the selection, of vector code reading only the table, is woven into the
addition's code, of scalar code (`WP.weave_tab`), so that they run as the
pass and then the addition; the addition and its corrections (`tailJ_ok`)
leave the vector registers alone, so the pass's accumulators survive to be
stored after the corrections (`stepJP_ok`). Window `J - 1`
is added alone (`tailJ_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open VG.AArch64.Interleave (scalOk vecOk TabApart)
open Spec.Weierstrass

/-- Code that writes no vector register keeps them all. -/
theorem WP.novec {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q)
    (hc : (instrs c).all (fun i => (vdstOf i).isNone) = true) : WP isa c s fun s' => Q s' ∧ s'.v = s.v := by
  obtain ⟨t, s', he, hq⟩ := h
  refine ⟨t, s', he, hq, funext fun r => Exec.vec (fun i hi => ?_) he⟩
  exact vclobbers_of_isNone (List.all_eq_true.mp hc i hi) r

/-- The `T` bytes at `x21` are apart from the working space at `x0`, past it. -/
theorem tabApart_of {s : State} {base X : Addr} {size Tb : Nat} (hs : Scr s base size) (hx : s.gpr .x21 = X)
    (hout : ∀ b < Tb, size ≤ ofs base (X + BitVec.ofNat 64 b)) : TabApart .x0 .x21 size Tb s := by
  intro o ho o' ho' he
  obtain h := hout o' ho'
  rw [← hx, ← he, hs.x0] at h
  have hn := hs.nowrap
  have : ofs base (base + BitVec.ofNat 64 o) = o := ofs_off0 base (by omega_using [hn, ho])
  omega_using [h, this, ho]

end VG.Proof.Weierstrass.AArch64

end

/-!
# Hamburg's signed comb with XYZZ additions woven with the selections, on AArch64

`TCombCfg.combHW` (`Impl/Weierstrass/AArch64/TCombHW.lean`): `TCombHJ.lean`'s comb, its field
programs any correct field compiler's (`FieldCompilerCorrect`: `maddF_ok`, `dblF_ok`, `ztohF_ok`),
and each mixed addition woven with the selection of the entry added next.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

variable {C : Curve}

/-! ## The XYZZ formulas by a field compiler -/

/-- What a numbered formula on the comb's slots does (by a correct field compiler, `zprog_ok`'s). -/
theorem zprogF_ok {ar : Mod → List FOp → Prog isa} {K : TCombCfg} {size : Nat} {base : Addr} (har : FieldCompilerCorrect ar size) (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {N : List FOp}
    (hN : ∀ op ∈ N, ∀ x ∈ op.out :: op.ins, x < 13) {R : List Nat} (hR : readsOk N R = true)
    {V : List Nat} {E : Nat → Fin C.p} {s : State}
    (hI : Inv K.M base size C.p (· ∈ combSlots K.toComb) V E s) (hV : ∀ x ∈ R, zσHJ K x ∈ V) :
    WP isa (ar K.M (N.map (FOp.rename (zσHJ K)))) s fun s' =>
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
  refine har K.M base C.p _ hL.comb.lay hA.al hm _ _ _ s hI hS (fun op hop => hA.low (hS op hop)) ?_
  refine readsOk_mono (readsOk_rename (zσHJ K) hR) fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hV y hy

theorem zprogO_ok {ar : Mod → List FOp → Prog isa} {X : List Reg} {K : TCombCfg} {size : Nat} {base : Addr} (har : FieldCompilerOn K.M C X ar size) (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {N : List FOp}
    (hN : ∀ op ∈ N, ∀ x ∈ op.out :: op.ins, x < 13) {R : List Nat} (hR : readsOk N R = true)
    {V : List Nat} {E : Nat → Fin C.p} {s : State}
    (hI : Inv K.M base size C.p (· ∈ combSlots K.toComb) V E s) (hV : ∀ x ∈ R, zσHJ K x ∈ V) :
    WP isa (ar K.M (N.map (FOp.rename (zσHJ K)))) s fun s' =>
      ProgKeepOn X K.M base ((N.map (FOp.rename (zσHJ K))).map FOp.out) s s' ∧
      Inv K.M base size C.p (· ∈ combSlots K.toComb) (validAfter (N.map (FOp.rename (zσHJ K))) V)
        (runOps (N.map (FOp.rename (zσHJ K))) E) s' := by
  obtain hS : ∀ op ∈ N.map (FOp.rename (zσHJ K)), ∀ x ∈ op.out :: op.ins, x ∈ combSlots K.toComb := by
    intro op hop x hx
    obtain ⟨op', h', rfl⟩ := List.mem_map.mp hop
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ op'.out :: op'.ins, zσHJ K y = x := by
      cases op' <;> simp only [FOp.rename, FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
        rcases hx with rfl | rfl | rfl <;> simp
    exact zσHJ_slots K (hN op' h' y hy)
  refine har base _ hL.comb.lay hA.al hm _ _ _ s hI hS (fun op hop => hA.low (hS op hop)) ?_
  refine readsOk_mono (readsOk_rename (zσHJ K) hR) fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hV y hy

/-- After a step of the XYZZ formulas by a compiler changing `X` too: `(A, zzz)` holds `v`, and only what the comb writes changed. -/
structure ZPostO (X : List Reg) (K : TCombCfg) (C : Curve) (base : Addr) (size : Nat) (s s' : State)
    (v : Fe C × Fe C × Fe C × Fe C) : Prop where
  scr : Scr s' base size
  keep : KeepRegs (clob K.M.n ++ X) s s'
  unch : Unch base (combW K.toComb) s.mem s'.mem
  mod : ModOkA K.M size C.p s'.mem base
  lt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], wordsVal s'.mem base x K.M.n < C.p
  val : (tmv C K.M.n base s' K.A.x, tmv C K.M.n base s' K.A.y, tmv C K.M.n base s' K.A.z,
    tmv C K.M.n base s' K.zzz) = v

/-- A formula writing slots the comb writes keeps the rest. -/
theorem progKeepOn_combW {X : List Reg} {K : TCombCfg} {base : Addr} {W : List Nat} {s s' : State}
    (h : ProgKeepOn X K.M base W s s') (hW : ∀ x ∈ W, x ∈ combWs K.toComb) :
    Unch base (combW K.toComb) s.mem s'.mem :=
  h.unch.mono fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      exact combW_of_ws (hW x hx)
    · rw [List.mem_singleton.mp hw]; exact combW_tmp _

/-- `ZPostO` from the formula's `ProgKeep` and `Inv`, `(A, zzz)` among the slots it holds. -/
theorem zpostO_of {X : List Reg} {K : TCombCfg} {base : Addr} {size : Nat} [NeZero C.p] {ops : List FOp} {V : List Nat}
    {E : Nat → Fin C.p} {s s' : State} (P : ProgKeepOn X K.M base (ops.map FOp.out) s s')
    (I : Inv K.M base size C.p (· ∈ combSlots K.toComb) (validAfter ops V) (runOps ops E) s')
    (hW : ∀ x ∈ ops.map FOp.out, x ∈ combWs K.toComb)
    (hA : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], x ∈ validAfter ops V) {v : Fe C × Fe C × Fe C × Fe C}
    (hv : (runOps ops E K.A.x, runOps ops E K.A.y, runOps ops E K.A.z, runOps ops E K.zzz) = v) :
    ZPostO X K C base size s s' v := by
  refine ⟨I.scr, ⟨P.gpr, P.rd, P.wr, P.sp⟩, progKeepOn_combW P hW, I.mod, fun x hx => I.lt x (hA x hx), ?_⟩
  rw [← hv]
  show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
  rw [I.val _ (hA _ (by simp)), I.val _ (hA _ (by simp)), I.val _ (hA _ (by simp)), I.val _ (hA _ (by simp))]

/-- `(A, zzz) = (A, zzz) + E` in place, `E` affine: `maddZF` of the slots' values. -/
theorem maddF_ok {ar : Mod → List FOp → Prog isa} {K : TCombCfg} {size : Nat} {base : Addr} (har : FieldCompilerCorrect ar size) (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz, K.E.x, K.E.y], wordsVal s.mem base x K.M.n < C.p) :
    WP isa (ar K.M (maddZIP K.S K.A K.E K.zzz)) s fun s' => ZPostHJ K C base size s s'
      (maddZF (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
        (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.zzz)) ∧
      ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hI : Inv K.M base size C.p (· ∈ combSlots K.toComb) [K.A.x, K.A.y, K.A.z, K.zzz, K.E.x, K.E.y]
      (tmv C K.M.n base s) s := ⟨hs, hM, fun x hx => by
        simp only [TCombCfg.zzz, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem, hlt, fun _ _ => rfl⟩
  rw [maddHJ_eqN]
  refine WP.mono (zprogF_ok har hL hA hm maddHJN_lt maddHJN_reads hI (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [zσHJ, zLsHJ])) fun s' ⟨P, I⟩ => ?_
  rw [← maddHJ_eqN] at P I
  refine ⟨?_, fun x hx => ?_⟩
  swap
  · have hn := hs.nowrap
    obtain hxs : x ∈ combWs K.toComb ∧ (x = K.E.x ∨ x = K.E.y ∨ x = K.E.z) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact ⟨by tcomb_mem, by simp⟩
    refine P.unch.wordsVal (fun w hw => ?_) (by
      have := hL.comb.lay.le x (combWs_slots _ x hxs.1); dsimp only [TCombCfg.toComb] at this
      omega_using [hn, this])
    rcases List.mem_append.mp hw with hw | hw
    · simp only [maddZIP, List.map_cons, List.map_nil, FOp.out, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hxs.2 with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> exact hL.comb.apart₂ (by tcomb_mem) (by first | tcomb_mem | (simp only [TCombCfg.zzz]; tcomb_mem))
          (by first | hnd_ne hnd | (simp only [TCombCfg.zzz]; hnd_ne hnd))
    · rw [List.mem_singleton.mp hw]; exact hL.comb.lay.tmp x (combWs_slots _ x hxs.1)
  refine zpost_of P I (fun x hx => ?_) (fun x hx => (mem_validAfter _ _).mpr (.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp))) ?_
  · simp only [maddZIP, List.map_cons, List.map_nil, FOp.out, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> first | tcomb_mem | (simp only [TCombCfg.zzz]; tcomb_mem)
  · exact maddZIP_run K.S K.A K.E K.zzz _ (by simp only [TCombCfg.zzz, List.nodup_cons, List.nodup_nil, and_true]; hnd_ne hnd)

/-- `(A, zzz) = 2 (A, zzz)` in place, `a` at `S.a`: `dblZFA` of the slots' values. The entry `E` stays. -/
theorem dblF_ok {ar : Mod → List FOp → Prog isa} {X : List Reg} {K : TCombCfg} {size : Nat} {base : Addr} (har : FieldCompilerOn K.M C X ar size) (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz, K.S.a], wordsVal s.mem base x K.M.n < C.p) :
    WP isa (ar K.M (dblZAIP K.S K.A K.zzz)) s fun s' => ZPostO X K C base size s s'
      (dblZFA (tmv C K.M.n base s K.S.a) (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y)
        (tmv C K.M.n base s K.A.z) (tmv C K.M.n base s K.zzz)) ∧
      ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
  have hnd := hL.comb.nodup
  have hro := hL.comb.ro K.S.a (by tcomb_mem)
  dsimp only [TCombCfg.toComb] at hnd hro
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd hro
  obtain hI : Inv K.M base size C.p (· ∈ combSlots K.toComb) [K.A.x, K.A.y, K.A.z, K.zzz, K.S.a]
      (tmv C K.M.n base s) s := ⟨hs, hM, fun x hx => by
        simp only [TCombCfg.zzz, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> tcomb_mem, hlt, fun _ _ => rfl⟩
  rw [dblHJ_eqN]
  refine WP.mono (zprogO_ok har hL hA hm dblHJN_lt dblHJN_reads hI (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [zσHJ, zLsHJ])) fun s' ⟨P, I⟩ => ?_
  rw [← dblHJ_eqN] at P I
  refine ⟨?_, fun x hx => ?_⟩
  swap
  · have hn := hs.nowrap
    obtain hxs : x ∈ combWs K.toComb ∧ (x = K.E.x ∨ x = K.E.y ∨ x = K.E.z) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact ⟨by tcomb_mem, by simp⟩
    refine P.unch.wordsVal (fun w hw => ?_) (by
      have := hL.comb.lay.le x (combWs_slots _ x hxs.1); dsimp only [TCombCfg.toComb] at this
      omega_using [hn, this])
    rcases List.mem_append.mp hw with hw | hw
    · simp only [dblZAIP, List.map_cons, List.map_nil, FOp.out, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hxs.2 with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> exact hL.comb.apart₂ (by tcomb_mem)
          (by first | tcomb_mem | (simp only [TCombCfg.zzz]; tcomb_mem))
          (by first | hnd_ne hnd | (simp only [TCombCfg.zzz]; hnd_ne hnd))
    · rw [List.mem_singleton.mp hw]; exact hL.comb.lay.tmp x (combWs_slots _ x hxs.1)
  refine zpostO_of P I (fun x hx => ?_) (fun x hx => (mem_validAfter _ _).mpr (.inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp))) ?_
  · simp only [dblZAIP, List.map_cons, List.map_nil, FOp.out, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> first | tcomb_mem | (simp only [TCombCfg.zzz]; tcomb_mem)
  · obtain hnd' := And.intro hro hnd
    exact dblZAIP_run K.S K.A K.zzz _ (by simp only [TCombCfg.zzz, List.nodup_cons, List.nodup_nil, and_true]; hnd_ne hnd')

/-- `A = (X·ZZZ : Y·ZZ : ZZ·ZZZ)` in place. -/
theorem ztohF_ok {ar : Mod → List FOp → Prog isa} {X : List Reg} {K : TCombCfg} {size : Nat} {base : Addr} (har : FieldCompilerOn K.M C X ar size) (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], wordsVal s.mem base x K.M.n < C.p) :
    WP isa (ar K.M (ztohIP K.A K.zzz)) s fun s' => ZPostO X K C base size s s'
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
  refine WP.mono (zprogO_ok har hL hA hm ztohHJN_lt ztohHJN_reads hI (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [zσHJ, zLsHJ])) fun s' ⟨P, I⟩ => ?_
  rw [← ztohHJ_eqN] at P I
  refine zpostO_of P I (fun x hx => ?_) (fun x hx => (mem_validAfter _ _).mpr (.inl hx)) ?_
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

/-! ## The woven step's pieces -/

/-- `x21` = table `c`'s address, from the static `tsym`'s (`selSetupW`). -/
theorem selSetupW_ok (K : TCombCfg) (s : State) {c : Nat} {T : Addr}
    (h19 : s.gpr .x19 = BitVec.ofNat 64 c) (hT : s.syms K.tsym = T) (htb : K.tblBytes < 65536) :
    WP isa (.block K.selSetupW) s fun t =>
      t.gpr .x21 = T + BitVec.ofNat 64 (c * K.tblBytes) ∧ Keeps [.x17, .x21] s t := by
  subst hT
  apply WP.of_runBlock
  simp only [TCombCfg.selSetupW, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, Size.bits,
    show 16 * 0 < Size.x.bits from by decide, ite_true, RegUpd.gpr_write, BitVec.setWidth_eq, ite_false,
    reduceCtorEq, h19, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · show s.syms K.tsym + _ = _
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      Nat.shiftLeft_eq, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
      Nat.mod_eq_of_lt (show K.tblBytes < 2 ^ 16 by omega_using [htb]), Nat.mod_mod]
    rw [← Nat.mul_mod]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- `x5 = 1`. -/
theorem one5_ok (s : State) :
    WP isa (.block [.movz .x .x5 1 0]) s fun t => t.gpr .x5 = 1 ∧ Keeps [.x5] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Size.bits,
    show 16 * 0 < Size.x.bits from by decide, ite_true, RegUpd.gpr_write, Option.some.injEq, exists_eq_left']
  refine ⟨by decide, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

/-- The selection's accumulators, holding entry `a ≥ 1` of the table at `tb` in `r`, stored to
`E.x` and `E.y` (`finW`'s stores). -/
theorem storeW_ok (K : TCombCfg) (hn2 : K.M.n % 2 = 0) {s : State} {base : Addr}
    {size : Nat} (hs : Scr s base size) {a : Nat} {r : State} {tb : Reg}
    (hacc : ∀ i < K.M.n, s.v ((selA K.M.n).acc.getD i .v0) = ldE K.M.n 0 r a i tb)
    (hEx : K.E.x + 8 * K.M.n ≤ size) (hEy : K.E.y + 8 * K.M.n ≤ size)
    (hE16 : K.E.x % 16 = 0 ∧ K.E.y % 16 = 0)
    (axy : K.E.x + 8 * K.M.n ≤ K.E.y ∨ K.E.y + 8 * K.M.n ≤ K.E.x) :
    WP isa (.block (selStore K.M.n 0 (K.M.n / 2) K.E.x ++ selStore K.M.n (K.M.n / 2) (K.M.n / 2) K.E.y)) s
      fun t =>
      wordsVal t.mem base K.E.x K.M.n = wordsVal r.mem (r.gpr tb) (16 * K.M.n * (a - 1)) K.M.n ∧
      wordsVal t.mem base K.E.y K.M.n = wordsVal r.mem (r.gpr tb) (16 * K.M.n * (a - 1) + 8 * K.M.n) K.M.n ∧
      KeepRegs [] s t ∧ t.v = s.v ∧ Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n)] s.mem t.mem ∧
      Scr t base size := by
  have hnw := hs.nowrap
  rw [WP.block_append_iff]
  refine WP.mono (qstoresV_ok (fun i => (selA K.M.n).acc.getD (0 + i) .v0) hs hE16.1 (K.M.n / 2)
    (by omega_using [hEx])) fun s₃ ⟨w₃, kr₃, v₃, O₃⟩ => ?_
  obtain hs₃ := hs.of_keepRegs kr₃ (by decide)
  refine WP.mono (qstoresV_ok (fun i => (selA K.M.n).acc.getD (K.M.n / 2 + i) .v0) hs₃ hE16.2
    (K.M.n / 2) (by omega_using [hEy])) fun t ⟨w₄, kr₄, v₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs kr₄ (by decide)
  obtain hn16 : 16 * (K.M.n / 2) = 8 * K.M.n := by omega_using [hn2]
  rw [hn16] at O₃ O₄
  obtain wx : ∀ j < K.M.n, word t.mem base (K.E.x + 8 * j) =
      word r.mem (r.gpr tb) (16 * K.M.n * (a - 1) + 8 * j) := fun j hj => by
    rw [O₄.word (by omega_using [axy, hj]) (by omega_using [hEx, hnw, hj]), w₃ j (by omega_using [hn16, hj])]
    simp only [Nat.zero_add]
    rw [hacc _ (by omega_using [hn16, hj]), vdword_ldE _ _ _ _ _ (Nat.mod_lt _ (by decide)),
      show 16 * K.M.n * (a - 1) + 0 + 16 * (j / 2) + 8 * (j % 2) = 16 * K.M.n * (a - 1) + 8 * j by omega_using []]
  obtain wy : ∀ j < K.M.n, word t.mem base (K.E.y + 8 * j) =
      word r.mem (r.gpr tb) (16 * K.M.n * (a - 1) + 8 * K.M.n + 8 * j) := fun j hj => by
    rw [w₄ j (by omega_using [hn16, hj]), v₃, hacc _ (by omega_using [hn16, hj]),
      vdword_ldE _ _ _ _ _ (Nat.mod_lt _ (by decide)),
      show 16 * K.M.n * (a - 1) + 0 + 16 * (K.M.n / 2 + j / 2) + 8 * (j % 2) =
        16 * K.M.n * (a - 1) + 8 * K.M.n + 8 * j by omega_using [hn16]]
  refine ⟨wordsVal_of_words₂ _ _ _ fun jj hj => by rw [wx jj hj],
    wordsVal_of_words₂ _ _ _ fun jj hj => by rw [wy jj hj], kr₃.trans kr₄, by rw [v₄, v₃], fun x hx => ?_, hs₄⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
  rw [O₄ x (by omega_using [hx]), O₃ x (by omega_using [hx])]

theorem x21_not_clob : ∀ n ≤ 4, Reg.x21 ∉ clob n := by decide

/-- The entry of comb `c` (`x19 = c`) of round `i`, its table's entry stored to `E` (affine,
`Z` one), negated for a clear top tooth: `E` represents `[hDig B w st c i]P`. The tail of `hentryBy_ok`,
for the woven selection: for any code `sg` of the mask of the sign, which may read `x21`. -/
theorem hnegByW_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hO : HOk K C size nc st)
    (hV : HVals K C P nc st tbl) (hn4' : K.M.n ≤ 4) {s₂ : State} (hs₂ : Scr s₂ base size)
    (hM₂ : ModOkA K.M size C.p s₂.mem base) (hc : c < nc) (hx : s₂.gpr .x19 = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s₂.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0)
    (ex₂ : wordsVal s₂.mem base K.E.x K.M.n = (combAt tbl c (hIdx B K.w st c i)).1 * 2 ^ (64 * K.M.n) % C.p)
    (ey₂ : wordsVal s₂.mem base K.E.y K.M.n = (combAt tbl c (hIdx B K.w st c i)).2 * 2 ^ (64 * K.M.n) % C.p)
    (ez₂ : tmv C K.M.n base s₂ K.E.z = 1) (ezl : wordsVal s₂.mem base K.E.z K.M.n < C.p) {sg : List Instr}
    (hsg : ∀ {s'}, Scr s' base size → s'.gpr .x19 = BitVec.ofNat 64 c → s'.gpr .x21 = s₂.gpr .x21 →
      (∀ q < K.w * K.J, s'.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0) →
      WP isa (.block sg) s' fun t => t.gpr .x3 = bmask (!hTop B K.w st c i) ∧ Keeps [.x3, .x16] s' t) :
    WP isa (.block (K.negYBy sg)) s₂ fun s' =>
      HEntryPost K C base size (zmul (hDig B K.w st c i) P) s₂ s' ∧ tmv C K.M.n base s' K.E.z = 1 ∧
      s'.gpr .x21 = s₂.gpr .x21 := by
  have hn := hs₂.nowrap
  have hL := hO.lay
  have hA := hO.A
  have hw := hL.w
  have hn4 := hL.n8
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbitsw := hL.bitsw
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain htmp : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.tmp x hx
  obtain ⟨hE, hap⟩ := combLay_E hL.comb hA
  dsimp only [TCombCfg.toComb] at hE hap
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hEW := entryW_sub (K := K.toComb)
  dsimp only [TCombCfg.toComb] at hEW
  obtain hEy₂ : wordsVal s₂.mem base K.E.y K.M.n < C.p := by
    rw [ey₂]; exact Nat.mod_lt _ hp0
  rw [TCombCfg.negYBy, List.append_assoc, WP.block_append_iff]
  obtain hneg := hle K.neg (by tcomb_mem)
  obtain hzl := hle K.zero (by tcomb_mem)
  refine WP.mono (sub_ok hs₂ hM₂ hA.mod (o := K.neg) (a := K.zero) (b := K.E.y) hneg hzl
    (hE K.E.y (by simp)).1 (hA.sl _ (by tcomb_mem)) (hA.sl _ (by tcomb_mem)) (hE K.E.y (by simp)).2
    (by rw [hz₂]; exact hp0) hEy₂) fun s₃ ⟨k₃, e₃⟩ => ?_
  obtain hs₃ : Scr s₃ base size := ⟨(k₃.gpr _ (x0_not_clob _)).trans hs₂.x0, k₃.wr ▸ hs₂.wr,
    hs₂.nowrap, hs₂.enc⟩
  have U₃ := k₃.unch
  obtain U₂₃ : Unch base (combW K.toComb) s₂.mem s₃.mem := U₃.mono fun w hw =>
    hEW w (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; clear * - hw; grind)
  obtain hx₃ : s₃.gpr .x19 = BitVec.ofNat 64 c := by
    rw [k₃.gpr _ (x19_not_clob _), hx]
  obtain hbits₃ : ∀ q < K.w * K.J, s₃.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun t ht => by
      rw [U₂₃.byte (fun w hw => by have := hL.bits_w w hw; omega_using [hzw, ht, this]) (by omega_using [hbitsw, ht])]
      exact hbits t ht
  rw [WP.block_append_iff]
  refine WP.mono (hsg hs₃ hx₃ (k₃.gpr _ (x21_not_clob _ hn4')) hbits₃) fun s₄ ⟨x₄, k₄⟩ => ?_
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
  refine WP.mono (sel_ok (!hTop B K.w st c i) K.M.n hs₄ (by rw [x₄]; rfl) (o := K.E.y)
    (a := K.E.y) (b := K.neg) hEy.1 hEy.1 hneg hEy.2 hEy.2 (hA.sl _ (by tcomb_mem))
    (Or.inl (Nat.le_refl _)) (by omega_using [yneg])) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  -- The values.
  have m₄ : s₄.mem = s₃.mem := k₄.mem
  obtain vx : wordsVal s₅.mem base K.E.x K.M.n = wordsVal s₂.mem base K.E.x K.M.n := by
    rw [O₅.wordsVal (by omega_using [xy]) (by omega_using [hn, hEx]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_using [xneg, tx]) (by omega_using [hn, hEx])]
  obtain vz : wordsVal s₅.mem base K.E.z K.M.n = wordsVal s₂.mem base K.E.z K.M.n := by
    rw [O₅.wordsVal (by omega_using [yz]) (by omega_using [hn, hEz]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_using [zneg, tz]) (by omega_using [hn, hEz])]
  obtain vy₃ : wordsVal s₃.mem base K.E.y K.M.n = wordsVal s₂.mem base K.E.y K.M.n :=
    U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_using [yneg, ty]) (by omega_using [hn, hEy])
  obtain vy : wordsVal s₅.mem base K.E.y K.M.n = if (!hTop B K.w st c i) then
      (0 + C.p - wordsVal s₂.mem base K.E.y K.M.n) % C.p else wordsVal s₂.mem base K.E.y K.M.n := by
    rw [e₅, m₄, e₃, hz₂, vy₃]
  obtain hk : KeepRegs (tcombClob K.M.n) s₂ s₅ := by
    obtain cl : ∀ r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x9, .x16, .x17] ++ entryRegs K.M.n,
        r ∈ tcombClob K.M.n := tcombClob_sub _ hn4
    obtain c1 : ∀ r ∈ clob K.M.n, r ∈ tcombClob K.M.n := fun r hr =>
      combClob_tcombClob r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
    refine ((((⟨k₃.gpr, k₃.rd, k₃.wr, k₃.sp⟩ : KeepRegs (clob K.M.n) s₂ s₃).mono c1)).trans
      ((Keeps.regs k₄).mono fun r hr => cl r ?_)).trans (k₅.mono fun r hr => cl r ?_) <;>
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; clear * - hr; grind
  -- The point the selected entry represents.
  obtain hR : Rep C (tmv C K.M.n base s₂ K.E.x) (tmv C K.M.n base s₂ K.E.y) (tmv C K.M.n base s₂ K.E.z)
      (ptN C (combAt tbl c (hIdx B K.w st c i))) := by
    rw [ez₂]
    show Rep C (toM _ _ _) (toM _ _ _) 1 _
    rw [ex₂, ey₂, toM_mont hV.unit, toM_mont hV.unit]
    exact rep_affine' hO.law _ _
  refine ⟨⟨hs₄.of_keepRegs k₅ (by decide), ?_, hk, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (x19_not_clob _)]
  · refine ((U₃.trans (m₄ ▸ O₅.unch)).mono ?_)
    intro w hw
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
    · rw [vz]; exact ezl
  · have ex : tmv C K.M.n base s₅ K.E.x = tmv C K.M.n base s₂ K.E.x := by
      show toM _ _ _ = toM _ _ _; rw [vx]
    obtain ez : tmv C K.M.n base s₅ K.E.z = tmv C K.M.n base s₂ K.E.z := by
      show toM _ _ _ = toM _ _ _; rw [vz]
    rw [ex, ez, hDig_pt hV.hamb (by omega_using [hw]) hc]
    cases ht : hTop B K.w st c i
    · have hy : tmv C K.M.n base s₅ K.E.y = -tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = -toM _ _ _
        rw [vy, ht]
        simp only [Bool.not_false, ↓reduceIte]
        rw [toM_sub (by omega_using [hEy₂]), toM_zero]
        clear * -
        grind
      rw [hy]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Rep.negY hR
    · have hy : tmv C K.M.n base s₅ K.E.y = tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = toM _ _ _
        rw [vy, ht]; rfl
      rw [hy]
      simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = 1
    rw [vz]; exact ez₂
  · rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (x21_not_clob _ hn4')]

/-- `hnegByW_ok` for round `i` in the code (`hnegY`). -/
theorem hnegW_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hO : HOk K C size nc st)
    (hV : HVals K C P nc st tbl) (hn4' : K.M.n ≤ 4) {s₂ : State} (hs₂ : Scr s₂ base size)
    (hM₂ : ModOkA K.M size C.p s₂.mem base) (hi : i < st) (hc : c < nc) (hx : s₂.gpr .x19 = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s₂.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0)
    (ex₂ : wordsVal s₂.mem base K.E.x K.M.n = (combAt tbl c (hIdx B K.w st c i)).1 * 2 ^ (64 * K.M.n) % C.p)
    (ey₂ : wordsVal s₂.mem base K.E.y K.M.n = (combAt tbl c (hIdx B K.w st c i)).2 * 2 ^ (64 * K.M.n) % C.p)
    (ez₂ : tmv C K.M.n base s₂ K.E.z = 1) (ezl : wordsVal s₂.mem base K.E.z K.M.n < C.p) :
    WP isa (.block (K.hnegY st i)) s₂ fun s' =>
      HEntryPost K C base size (zmul (hDig B K.w st c i) P) s₂ s' ∧ tmv C K.M.n base s' K.E.z = 1 ∧
      s'.gpr .x21 = s₂.gpr .x21 := by
  have hw := hO.lay.w
  obtain ⟨hwi, hst4, hNb⟩ := hO.bits hc
  exact hnegByW_ok hO hV hn4' hs₂ hM₂ hc hx hbits hz₂ ex₂ ey₂ ez₂ ezl fun hs' hx' _ hb' =>
    hsignMask_ok K hs' (by omega_using [hw]) hO.ws hi hwi hNb hst4 hx' hb'

/-- `(A, zzz) = (A, zzz) + E` by the mixed addition, from the invariant at `s` and the entry
`[z']P` (affine) at `s₃`, where `g` holds the sum before it neither `O` nor the entry. -/
theorem zsumF_ok {ar : Mod → List FOp → Prog isa} {K : TCombCfg} {base : Addr} {size : Nat} {P : Point C} (har : FieldCompilerCorrect ar size) (hL : TCombLay K size)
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
    WP isa (ar K.M (maddZIP K.S K.A K.E K.zzz)) s₃ fun s' => HInvZ K C base size P s₀ s' g (z + z') j' ∧
      ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s'.mem base x K.M.n = wordsVal s₃.mem base x K.M.n := by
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
  refine WP.mono_syms (maddF_ok har hL hA hunit hs₃ hM₃ hlt) fun s' ⟨Z, hE'⟩ sy' => ?_
  refine ⟨?_, hE'⟩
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

/-! ## The woven addition, called -/

/-- A call of code verified in its caller's regions: the body runs from the state the call
leaves, and returns if it leaves `x30` as the call did. -/
theorem WP.callBodyW {name : String} {body : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa body s.callEntry fun u => u.gpr .x30 = s.callEntry.gpr .x30 ∧ Q u) :
    WP isa (.call name body) s Q := by
  obtain ⟨t, u, he, h30, hq⟩ := h
  exact ⟨_, _, Exec.call (call_callEntry s) he (by simp only [isa, ret, h30, ite_true]), hq⟩

/-- The state the call of the woven addition starts from: `x30` in lane 0 of `v29`, then the
call's entry. -/
def maddEntry (s : State) : State := (s.setV .v29 (setLane (s.v .v29) 64 0 (s.gpr .x30))).callEntry

/-- The woven addition as a call (`maddCallW`): what its body does from `maddEntry s`, then
`x30` from lane 0 of `v29`. -/
theorem maddCallW_ok (K : TCombCfg) {name : String} {mc : List Instr} {s : State} {Q : State → Prop}
    (h : WP isa (.block (K.maddW mc)) (maddEntry s) fun t => t.gpr .x30 = (maddEntry s).gpr .x30 ∧
      Q (t.write .x .x30 ((t.v .v29).extractLsb' 0 64))) :
    WP isa (K.maddCallW name mc) s Q := by
  unfold TCombCfg.maddCallW
  refine WP.seq ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, Mont.exec_ins (show 0 < 2 by decide), runStep_some, runBlock_nil,
    Option.some.injEq, exists_eq_left']
  refine WP.seq (WP.callBodyW (WP.mono h fun t ⟨h30, hq⟩ => ⟨h30, ?_⟩))
  apply WP.of_runBlock
  simp only [runBlock_cons, Mont.exec_umov (show 0 < 2 by decide), runStep_some, runBlock_nil,
    Option.some.injEq, exists_eq_left', Nat.mul_zero]
  exact hq

/-! ## The woven addition's body -/

/-- What the woven addition's code must satisfy, checked by evaluation for a curve: the
addition `mc` is scalar code storing within the working space and writing no vector register,
woven with the pass of the selection from the table at `x21`. -/
structure HWChecks (K : TCombCfg) (size : Nat) (mc : List Instr) : Prop where
  n4 : K.M.n ≤ 4
  n2 : K.M.n % 2 = 0
  scal : mc.all (VG.AArch64.Interleave.scalOk .x0 .x21 size) = true
  vec : (K.selPass 0 K.M.n .x21).all (VG.AArch64.Interleave.vecOk .x21 K.tblBytes) = true
  mcv : mc.all (fun i => (vdstOf i).isNone) = true
  mc30 : mc.all (fun i => !clobbers i .x30) = true

/-- Code that writes no instruction to `x30` and calls nothing keeps it. -/
theorem WP.nox30 {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q)
    (hc : (instrs c).all (fun i => !clobbers i .x30) = true) (hn : c.noCalls = true) :
    WP isa c s fun s' => Q s' ∧ s'.gpr .x30 = s.gpr .x30 := by
  obtain ⟨t, s', he, hq⟩ := h
  refine ⟨t, s', he, hq, Exec.gpr (fun i hi => ?_) he (.inl hn)⟩
  have := List.all_eq_true.mp hc i hi
  simpa using this

/-- Code of `scalOk` instructions keeps the table's register. -/
theorem WP.scal21 {mc : List Instr} {W : Nat} (hck : mc.all (VG.AArch64.Interleave.scalOk .x0 .x21 W) = true)
    {s : State} {Q : State → Prop} (h : WP isa (.block mc) s Q) :
    WP isa (.block mc) s fun s' => Q s' ∧ s'.gpr .x21 = s.gpr .x21 := by
  induction mc generalizing s with
  | nil => exact WP.block_nil_iff.mpr ⟨WP.block_nil_iff.mp h, rfl⟩
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hck
    obtain ⟨s₁, he, h₁⟩ := WP.block_cons_iff.mp h
    obtain hk := VG.AArch64.Interleave.scal_keeps hck.1 he
    exact WP.block_cons_iff.mpr ⟨s₁, he, WP.mono (ih hck.2 h₁) fun s' ⟨hq, e⟩ => ⟨hq, e.trans hk.hxt⟩⟩

theorem v29_not_sel : ∀ c ≤ 4, VReg.v29 ∉ (selA c).wr ++ (selB c).wr := by decide

/-- The woven addition's body from `u`, with the table at `x21` apart from the working space and
the magnitude `a` broadcast: the selection's pass (into `selA`'s accumulators), then `mc` as `h`
says, which keeps the accumulators, `v19` and `v29`. -/
theorem wovenMadd_ok (K : TCombCfg) {size : Nat} {mc : List Instr} (hck : HWChecks K size mc)
    {base : Addr} {u : State} (hs : Scr u base size) {X : Addr} (hx : u.gpr .x21 = X) {a : Nat}
    (ha : a ≤ K.H) (hH2 : K.H % 2 = 0) (hH : 16 * K.M.n * K.H ≤ 65536) (hHlt : K.H < 2 ^ 64)
    (h18 : u.v .v18 = dup2 2) (h19 : u.v .v19 = dup2 (BitVec.ofNat 64 a)) (h28 : u.v .v28 = dup2 1)
    (hreg : InRegions (u.rd ++ u.wr) X (16 * K.M.n * K.H))
    (hout : ∀ b < K.tblBytes, size ≤ ofs base (X + BitVec.ofNat 64 b)) {Q : State → Prop}
    (h : ∀ q, q.mem = u.mem → (∀ r, q.gpr r = u.gpr r) → q.rd = u.rd → q.wr = u.wr → q.sp = u.sp →
      q.syms = u.syms → WP isa (.block mc) q Q) :
    WP isa (.block (K.maddW mc)) u fun t => Q t ∧
      (∀ i < K.M.n, t.v ((selA K.M.n).acc.getD i .v0) = if 1 ≤ a then ldE K.M.n 0 u a i .x21 else 0) ∧
      t.v .v29 = u.v .v29 ∧ t.v .v19 = u.v .v19 ∧ t.gpr .x30 = u.gpr .x30 ∧
      t.v .v18 = u.v .v18 ∧ t.v .v28 = u.v .v28 ∧ t.gpr .x21 = u.gpr .x21 := by
  unfold TCombCfg.maddW
  refine VG.AArch64.Interleave.WP.weave_tab hck.scal hck.vec (tabApart_of hs hx hout) ?_
  refine WP.mono_syms (passV_ok K (tb := .x21) (o := 0) (c := K.M.n) hck.n4 (by omega_using []) (by decide) ha hH2
    hH hHlt h18 h19 h28 fun e he i hi => by rw [hx]; exact tbl_region hreg (by omega_using []) e he i hi)
    fun q ⟨vq, q18, q19, q28, kq⟩ syq => ?_
  refine WP.mono (WP.nox30 (WP.novec (WP.scal21 hck.scal
    (h q kq.mem (fun r => kq.gpr r List.not_mem_nil) kq.rd kq.wr kq.sp syq))
    hck.mcv) (by simpa only [instrs] using hck.mc30) rfl)
    fun t ⟨⟨⟨ht, t21⟩, tv⟩, t30⟩ => ⟨ht, fun i hi => by rw [tv, vq i hi], ?_, by rw [tv, q19],
      by rw [t30, kq.gpr _ List.not_mem_nil], by rw [tv, q18], by rw [tv, q28],
      by rw [t21, kq.gpr _ List.not_mem_nil]⟩
  rw [tv, kq.v _ (v29_not_sel _ hck.n4)]

/-! ## The woven step -/

/-- Before comb `c`'s woven selection in round `i` (a group in the table's first rows): its digit
in `x2`, its row's address in `x21`, `x5 = 1` and the broadcasts. -/
theorem prepG_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat} {T : Addr}
    (hO : HOk K C size nc st) {s : State} (hs : Scr s base size) (hi : i < st) (hc : c < nc)
    (hx : s.gpr .x19 = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hT : s.syms K.tsym = T) :
    WP isa (.block ((TCombGroup.mk K 0).prepG st i)) s fun t =>
      t.gpr .x2 = BitVec.ofNat 64 (hIdx B K.w st c i + 1) ∧
      t.gpr .x21 = T + BitVec.ofNat 64 (c * K.tblBytes) ∧ t.gpr .x5 = 1 ∧
      t.v .v19 = dup2 (BitVec.ofNat 64 (hIdx B K.w st c i + 1)) ∧ t.v .v28 = dup2 1 ∧ t.v .v18 = dup2 2 ∧
      Keeps [.x2, .x3, .x4, .x16, .x17, .x21, .x5] s t ∧ t.syms = s.syms := by
  have hL := hO.lay
  have hJ := hO.J
  have hw := hL.w
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  have hbitsw := hL.bitsw
  obtain hwi : K.w * st * c + K.w * st ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left (K.w * st) (show c + 1 ≤ nc from hc)
    rw [Nat.mul_add_one] at this
    rw [hJ, ← Nat.mul_assoc]; exact this
  obtain hst4 : K.bits + K.w * st ≤ 4096 := by
    have : K.w * st ≤ K.w * K.J := by
      rw [hJ]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right st (by omega_using [hc]))
    omega_using [hbitsw, this]
  obtain hNb : K.bits + K.w * K.J ≤ size := by omega_using [hzw, hbits']
  unfold TCombGroup.prepG TCombGroup.selSetupG
  simp only [↓reduceIte, List.append_nil, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (hdigit_ok K hs (B := B) (c := c) (N := K.w * K.J) (by omega_using [hw]) hw.2 hO.ws hi hwi
    hNb hst4 hx hbits) fun s₁ ⟨m₁, k₁⟩ sy₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (selSetupW_ok K s₁ (c := c) (T := T) (by rw [k₁.gpr _ (by decide), hx]) (by rw [sy₁]; exact hT)
    hL.tbl.2) fun s₂ ⟨x₂, k₂⟩ sy₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (one5_ok s₂) fun s₃ ⟨e₃, k₃⟩ sy₃ => ?_
  refine WP.mono_syms (bcastV_ok s₃) fun t ⟨v19, v28, v18, k₄⟩ sy₄ => ?_
  refine ⟨by rw [k₄.gpr _ List.not_mem_nil, k₃.gpr _ (by decide), k₂.gpr _ (by decide)]; exact m₁,
    by rw [k₄.gpr _ List.not_mem_nil, k₃.gpr _ (by decide)]; exact x₂, by rw [k₄.gpr _ List.not_mem_nil]; exact e₃,
    by rw [v19, k₃.gpr _ (by decide), k₂.gpr _ (by decide), m₁], by rw [v28, e₃], by rw [v18, e₃]; rfl,
    ?_, by rw [sy₄, sy₃, sy₂, sy₁]⟩
  exact ((k₁.mono fun r hr => by revert r; decide).trans (k₂.mono fun r hr => by revert r; decide)).trans
    ((k₃.mono fun r hr => by revert r; decide).trans (k₄.keeps.mono fun _ h => absurd h List.not_mem_nil))

/-- `x30` written keeps the invariant (`tcombClob` holds `x30`). -/
theorem HInvZ.write30 {K : TCombCfg} {base : Addr} {size : Nat} {P : Point C} {s₀ t : State} {g : Prop}
    {z : Int} {j : Nat} (hI : HInvZ K C base size P s₀ t g z j) (v : BitVec 64) :
    HInvZ K C base size P s₀ (t.write .x .x30 v) g z j := by
  have e : ∀ r, r ≠ .x30 → (t.write .x .x30 v).gpr r = t.gpr r := fun r hr => by
    simp only [RegUpd.gpr_write, hr, ite_false]
  refine ⟨⟨by rw [e _ (by decide)]; exact hI.scr.x0, hI.scr.wr, hI.scr.nowrap, hI.scr.enc⟩,
    by rw [e _ (by decide)]; exact hI.x19, ⟨fun r hr => ?_, hI.keep.rd, hI.keep.wr, hI.keep.sp⟩, hI.unch, hI.mod,
    hI.lt, hI.rep, hI.syms⟩
  rw [e r (fun h => hr (by rw [h]; simp [tcombClob]))]
  exact hI.keep.gpr r hr

/-- An entry in `E`: affine, representing `[z']P`, reduced. -/
structure HEntZ (K : TCombCfg) (C : Curve) (base : Addr) (P : Point C) (s : State) (z' : Int) : Prop where
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) (zmul z' P)
  z : tmv C K.M.n base s K.E.z = 1

/-- The entry holds in a state with the same words in `E`. -/
theorem HEntZ.of_eq {K : TCombCfg} {base : Addr} {P : Point C} {s t : State} {z' : Int}
    (h : HEntZ K C base P s z') (he : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal t.mem base x K.M.n =
      wordsVal s.mem base x K.M.n) : HEntZ K C base P t z' := by
  have e : ∀ x ∈ [K.E.x, K.E.y, K.E.z], tmv C K.M.n base t x = tmv C K.M.n base s x := fun x hx => by
    show toM _ _ _ = toM _ _ _; rw [he x hx]
  refine ⟨fun x hx => by rw [he x hx]; exact h.lt x hx, ?_, by rw [e _ (by simp)]; exact h.z⟩
  rw [e _ (by simp), e _ (by simp), e _ (by simp)]; exact h.rep

/-- The table's row `c < nc` and its bytes: readable, and past the working space. -/
theorem rowW_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size nc st : Nat} {s : State} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hV : HVals K C P nc st tbl)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hout : ∀ i < (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl).length, ∀ b < 8,
      size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) {c : Nat} (hc : c < nc) :
    InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (c * K.tblBytes)) (16 * K.M.n * K.H) ∧
    ∀ b < K.tblBytes, size ≤ ofs base (T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 b) := by
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain hlen := tcombWords_length (n := K.M.n) (R := 2 ^ (64 * K.M.n)) (p := C.p) hV.hamb.len hV.hamb.lenH
  obtain e : 16 * K.M.n * K.H = 8 * (K.H * (2 * K.M.n)) := by
    rw [Nat.mul_comm K.H, ← Nat.mul_assoc, ← Nat.mul_assoc]
  obtain h2 := Nat.mul_le_mul_right (16 * K.M.n * K.H) (show c + 1 ≤ nc from hc)
  rw [Nat.succ_mul] at h2
  refine ⟨?_, fun b hb => ?_⟩
  · obtain ⟨r, hr, hcn⟩ := hTM.rd
    refine ⟨r, hr, Region.contains_off hcn ?_⟩
    rw [hlen, TCombCfg.tblBytes, ← hHd, Nat.mul_left_comm 8 nc, ← e]
    omega_using [h2]
  · obtain h := hout ((c * K.tblBytes + b) / 8) (by
      rw [hlen, ← hHd]
      obtain eT : K.tblBytes = 8 * (K.H * (2 * K.M.n)) := by rw [TCombCfg.tblBytes, e]
      rw [eT] at hb ⊢
      generalize K.H * (2 * K.M.n) = q at hb ⊢
      refine (Nat.div_lt_iff_lt_mul (by decide)).mpr ?_
      obtain h4 := Nat.mul_le_mul_right (8 * q) (show c + 1 ≤ nc from hc)
      rw [Nat.succ_mul] at h4
      obtain e2 : nc * q * 8 = nc * (8 * q) := by rw [Nat.mul_assoc, Nat.mul_comm q 8]
      rw [e2]
      omega_using [h4, hb]) ((c * K.tblBytes + b) % 8) (Nat.mod_lt _ (by decide))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h

theorem maddEntry_gpr (s : State) {r : Reg} (h : r ∉ linkRegs) : (maddEntry s).gpr r = s.gpr r :=
  State.callEntry_gpr _ h

theorem maddEntry_v (s : State) {r : VReg} (h : r ≠ .v29) : (maddEntry s).v r = s.v r := by
  simp [maddEntry, State.setV, h]

/-- A new entry (what changes only `E`, `-y` and the temporary area) keeps the invariant. -/
theorem HInvZ.entry {K : TCombCfg} {base : Addr} {size : Nat} {P : Point C} {s₀ t s' : State} {g : Prop}
    {z : Int} {j c : Nat} (hL : TCombLay K size) (hI : HInvZ K C base size P s₀ t g z j)
    (hs' : Scr s' base size)
    (U : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n),
      (K.neg, 8 * K.M.n), (K.M.tmp, 8 * K.M.n)] t.mem s'.mem)
    (k : KeepRegs (tcombClob K.M.n) t s') (hx : s'.gpr .x19 = BitVec.ofNat 64 c) (sy : s'.syms = t.syms) :
    HInvZ K C base size P s₀ s' g z c := by
  have hn := hI.scr.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hEW := entryW_sub (K := K.toComb)
  dsimp only [TCombCfg.toComb] at hEW
  obtain U' : Unch base (combW K.toComb) t.mem s'.mem := U.mono fun w hw => hEW w hw
  obtain hAx := entry_keepsA hL hsz U
  obtain tA : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], tmv C K.M.n base s' x = tmv C K.M.n base t x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  refine ⟨hs', hx, hI.keep.trans k, (hI.unch.trans U').mono fun w hw => ?_,
    hI.mod.unch U' (combW_mo hL.comb hI.mod) hn, fun x hx => by rw [hAx x hx]; exact hI.lt x hx,
    fun hg => by rw [tA _ (by simp), tA _ (by simp), tA _ (by simp), tA _ (by simp)]; exact hI.rep hg,
    by rw [sy]; exact hI.syms⟩
  rcases List.mem_append.mp hw with hw | hw
  · exact hw
  · exact List.mem_append_left _ hw

/-- What the woven step reads: its field programs (`arM`'s mixed addition, the block `mc` the
call weaves), the code's checks, and the comb's facts (`HOk`, `HVals`, the order of `P`). -/
structure HWStep (K : TCombCfg) (C : Curve) (size nc st : Nat) (P : Point C) (tbl : List (List (Nat × Nat)))
    (arM : Mod → List FOp → Prog isa) (mc : List Instr) : Prop where
  O : HOk K C size nc st
  V : HVals K C P nc st tbl
  ord : ZDvd C P
  kb : K.kbytes = K.w * K.J
  ar : FieldCompilerCorrect arM size
  blk : arM K.M (maddZIP K.S K.A K.E K.zzz) = .block mc
  ck : HWChecks K size mc
  negv : ∀ i < st, (K.hnegY st i).all (fun x => (vdstOf x).isNone) = true

/-- Ready for a woven selection of the table's row `c` (an addition after the last comb weaves one
whose result is unused): its address in `x21`, and the broadcasts of a magnitude. -/
structure HWReady (K : TCombCfg) (T : Addr) (s : State) (c : Nat) : Prop where
  x21 : s.gpr .x21 = T + BitVec.ofNat 64 (c * K.tblBytes)
  v18 : s.v .v18 = dup2 2
  v28 : s.v .v28 = dup2 1
  v19 : ∃ a ≤ K.H, s.v .v19 = dup2 (BitVec.ofNat 64 a)

/-- Comb `c`'s woven selection in round `i` (`x19 = c`, a group in the table's first rows): its
digit, row and broadcasts, `A += E` (the entry `[z']P`) woven with the selection, then its entry in
`E` and the selection ready again, where `g` holds the sum before it neither `O` nor the entry. -/
theorem wovenG_ok {K : TCombCfg} {base : Addr} {size B B' nc st t i rT : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {wsT : List (BitVec 64)} {arM : Mod → List FOp → Prog isa}
    {mc : List Instr} {name : String} (h : HWStep K C size nc st P tbl arM mc)
    (hLt : TCombLayR (K.topCfg st t) size) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedZ K C base size st t s₀ B B' T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) wsT rT)
    (hi : i < st) {g : Prop} {c : Nat} {z z' : Int} {s : State} (hc : c < nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - z'))
    (hI : HInvZ K C base size P s₀ s g z c) (hE : HEntZ K C base P s z') :
    WP isa (.seq (.block ((TCombGroup.mk K 0).prepG st i))
      (.seq (K.maddCallW name mc) (.block ((TCombGroup.mk K 0).finG st i)))) s fun s' =>
      HInvZ K C base size P s₀ s' g (z + z') c ∧
      HEntZ K C base P s' (hDig B K.w st c i) ∧ HWReady K T s' c := by
  have hO := h.O
  have hV := h.V
  have hn := hI.scr.nowrap
  have hL := hO.lay
  have hA := hO.A
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain ⟨hE3, hap⟩ := combLay_E hL.comb hA
  dsimp only [TCombCfg.toComb] at hE3 hap
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hO.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  obtain hF' := hF.of_unch hL hLt h.kb hs₀ hM₀ hI.unch hI.syms (by rw [hI.keep.rd, hI.keep.wr])
  obtain hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by
      have := hL.w; omega_using [this])) (by decide)
  obtain hHe : K.H % 2 = 0 := by
    have := hL.w
    unfold TCombCfg.H; rw [show K.w - 1 = (K.w - 2) + 1 by omega_using [this], Nat.pow_succ]; omega_using []
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain hmag : hIdx B K.w st c i + 1 ≤ K.H := by omega_using [hidx, hHd]
  obtain ⟨hreg, hout⟩ := rowW_ok (s := s) hV hF'.tbl hF.out (c := c) hc
  refine WP.seq ?_
  obtain b₁ := hI.x19
  obtain k₁ : Keeps [.x19] s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  obtain sy₁ : s.syms = s.syms := rfl
  obtain hs₁ := hI.scr
  have hm₁ : s.mem = s.mem := rfl
  refine WP.mono_syms (prepG_ok (B := B) (T := T) hO hs₁ hi (c := c) hc b₁
    (fun q hq => by rw [hm₁]; exact hF'.bits q hq) (by rw [sy₁]; exact hF'.tsym))
    fun s₂ ⟨_, x21₂, _, v19₂, v28₂, v18₂, k₂, sy₂'⟩ _ => ?_
  have hm₂ : s₂.mem = s.mem := by rw [k₂.mem, hm₁]
  obtain hs₂ := hs₁.of_keeps k₂ (by decide)
  obtain hn4 := h.ck.n4
  obtain hcl : ∀ r ∈ [Reg.x2, .x3, .x4, .x16, .x17, .x21, .x5, .x19, .x30], r ∈ tcombClob K.M.n := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain h9 : K.M.n ≤ 9 := by omega_using [hn4]
    obtain hsub := fun r (hr : r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x9, .x16, .x17]) =>
      tcombClob_sub _ h9 r (List.mem_append_left _ hr)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsub _ (by decide)
    · exact hsub _ (by decide)
    · exact hsub _ (by decide)
    · exact hsub _ (by decide)
    · exact hsub _ (by decide)
    · simp [tcombClob]
    · exact hsub _ (by decide)
    · exact combClob_tcombClob _ (by simp [combClob])
    · simp [tcombClob]
  obtain hlk : ∀ r ∈ linkRegs, r ∈ [Reg.x2, .x3, .x4, .x16, .x17, .x21, .x5, .x19, .x30] := by decide
  obtain hk₂ : ∀ r ∈ [Reg.x2, .x3, .x4, .x16, .x17, .x21, .x5], r ∈ [Reg.x2, .x3, .x4, .x16, .x17, .x21, .x5, .x19, .x30] := by decide
  -- What the call's entry keeps.
  obtain hgu : ∀ r, r ∉ tcombClob K.M.n → (maddEntry s₂).gpr r = s.gpr r := fun r hr => by
    rw [maddEntry_gpr _ (fun hm => hr (hcl r (hlk r hm))), k₂.gpr _ (fun hm => hr (hcl r (hk₂ r hm))),
      k₁.gpr _ (fun hm => hr (hcl r (by simp only [List.mem_singleton] at hm; subst hm; simp)))]
  obtain hu21 : (maddEntry s₂).gpr .x21 = T + BitVec.ofNat 64 (c * K.tblBytes) := by
    rw [maddEntry_gpr _ (by decide), x21₂]
  obtain hu19 : (maddEntry s₂).gpr .x19 = BitVec.ofNat 64 c := by
    rw [maddEntry_gpr _ (by decide), k₂.gpr _ (by decide), b₁]
  obtain hsu : Scr (maddEntry s₂) base size :=
    ⟨by rw [maddEntry_gpr _ (by decide)]; exact hs₂.x0, hs₂.wr, hs₂.nowrap, hs₂.enc⟩
  obtain hrdwr : (maddEntry s₂).rd ++ (maddEntry s₂).wr = s.rd ++ s.wr := by
    show s₂.rd ++ s₂.wr = _; rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]
  obtain hsyu : (maddEntry s₂).syms = s.syms := by
    show s₂.syms = _; rw [sy₂', sy₁]
  obtain hH16 : 16 * K.M.n * K.H ≤ 65536 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hn4) hHle) (by decide)
  -- The woven addition, from the call's entry.
  refine WP.seq (maddCallW_ok K ?_)
  refine WP.mono (wovenMadd_ok K h.ck hsu hu21 hmag hHe hH16 (by omega_using [hHle])
    (by rw [maddEntry_v _ (by decide)]; exact v18₂) (by rw [maddEntry_v _ (by decide)]; exact v19₂)
    (by rw [maddEntry_v _ (by decide)]; exact v28₂) (by rw [hrdwr]; exact hreg) hout
    (Q := fun t => HInvZ K C base size P s₀ t g (z + z') c ∧
      ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal t.mem base x K.M.n = wordsVal s.mem base x K.M.n)
    fun q qm qg qrd qwr qsp qsy => ?_) fun t ⟨⟨It, Et⟩, acc, _, t19, t30, t18, t28, t21⟩ => ⟨t30, ?_⟩
  · -- `A += E`.
    rw [← h.blk]
    have qm' : q.mem = s.mem := qm.trans hm₂
    obtain hsq : Scr q base size := ⟨by rw [qg]; exact hsu.x0, by rw [qwr]; exact hsu.wr, hsu.nowrap, hsu.enc⟩
    obtain Eq := hE.of_eq (t := q) fun x _ => by rw [qm']
    refine WP.mono (zsumF_ok h.ar hL hA hO.law h.ord hV.hamb.onP hV.unit hI hsq (by rw [qm']; exact Unch.refl _ _ _)
      ⟨fun r hr => by rw [qg, hgu r hr], by rw [qrd]; show s₂.rd = _; rw [k₂.rd, k₁.rd],
        by rw [qwr]; show s₂.wr = _; rw [k₂.wr, k₁.wr], by rw [qsp]; show s₂.sp = _; rw [k₂.sp, k₁.sp]⟩
      (by rw [qg, hu19]) Eq.lt Eq.rep Eq.z (by rw [qsy, hsyu]) hsafe) fun t ⟨It, Et⟩ =>
      ⟨It, fun x hx => by rw [Et x hx, qm']⟩
  -- The selection's accumulators to `E`, then comb `j - 1`'s entry negated.
  obtain It' := It.write30 ((t.v .v29).extractLsb' 0 64)
  unfold TCombGroup.finG
  rw [WP.block_append_iff]
  obtain hidx1 : 1 ≤ hIdx B K.w st c i + 1 := by omega_using []
  refine WP.mono_syms (storeW_ok K h.ck.n2 It'.scr (a := hIdx B K.w st c i + 1) (r := maddEntry s₂)
    (tb := .x21) (fun i' hi' => by rw [show (t.write .x .x30 _).v = t.v from rfl, acc i' hi']; simp only [hidx1, ↓reduceIte])
    (hE3 _ (by simp)).1 (hE3 _ (by simp)).1 ⟨hL.e16.1, hL.e16.2 h.ck.n2⟩ hap.1)
    fun sS ⟨exS, eyS, kS, vS, US, hsS⟩ syS => ?_
  obtain IS : HInvZ K C base size P s₀ sS g (z + z') c :=
    It'.entry hL hsS (US.mono fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h <;> simp [h])
      (kS.mono fun _ h => absurd h List.not_mem_nil) (by rw [kS.gpr _ List.not_mem_nil]; exact It'.x19) syS
  obtain hFS := hF.of_unch hL hLt h.kb hs₀ hM₀ IS.unch IS.syms (by rw [IS.keep.rd, IS.keep.wr])
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain ⟨hentx, henty⟩ := tbl_entry hF'.tbl hV.hamb.len hV.hamb.lenH (j := c) hc
    (m := hIdx B K.w st c i) hidx
    (Nat.lt_trans (Nat.mod_lt _ hp0) hO.pn) (Nat.lt_trans (Nat.mod_lt _ hp0) hO.pn)
  rw [← hHd, ← TCombCfg.tblBytes] at hentx henty
  simp only [Nat.add_sub_cancel] at exS eyS
  rw [show (maddEntry s₂).mem = s.mem from hm₂, hu21] at exS eyS
  -- `E.z` is unchanged since `s`.
  obtain ezS : wordsVal sS.mem base K.E.z K.M.n = wordsVal s.mem base K.E.z K.M.n := by
    rw [US.wordsVal (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hap.2.1.symm
        · exact hap.2.2.symm) (by have := (hE3 K.E.z (by simp)).1; omega_using [this, hn]),
      show (t.write .x .x30 _).mem = t.mem from rfl, Et _ (by simp)]
  refine WP.mono_syms (Mont.WP.block_novec (fun x hx => Option.isNone_iff_eq_none.mp
      (List.all_eq_true.mp (h.negv i hi) x hx))
    (hnegW_ok hO hV hn4 hsS IS.mod hi (c := c) hc IS.x19 hFS.bits
    hFS.zero (by rw [exS, hentx]) (by rw [eyS, henty])
    (by show toM _ _ _ = _; rw [ezS]; exact hE.z) (by rw [ezS]; exact hE.lt _ (by simp))))
    fun s' ⟨⟨EP, ez', e21⟩, v'⟩ sy' => ⟨IS.entry hL EP.scr EP.unch EP.keep (by rw [EP.x19]; exact IS.x19) sy', ⟨EP.lt, EP.rep, ez'⟩,
      ⟨by rw [e21, kS.gpr _ List.not_mem_nil, show (t.write .x .x30 ((t.v .v29).extractLsb' 0 64)).gpr .x21 =
          t.gpr .x21 by simp only [RegUpd.gpr_write]; rfl, t21, hu21],
        by rw [v', vS]; show t.v .v18 = _; rw [t18, maddEntry_v _ (by decide), v18₂],
        by rw [v', vS]; show t.v .v28 = _; rw [t28, maddEntry_v _ (by decide), v28₂],
        ⟨_, hmag, by rw [v', vS]; show t.v .v19 = _; rw [t19, maddEntry_v _ (by decide), v19₂]⟩⟩⟩

/-- The woven step of comb `j` of round `i` (`1 ≤ j < nc`, its entry in `E`): `x19 = j - 1`, then
`A += E` woven with comb `j - 1`'s selection (`wovenG_ok`). -/
theorem stepG_ok {K : TCombCfg} {base : Addr} {size B B' nc st t i rT : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {wsT : List (BitVec 64)} {arM : Mod → List FOp → Prog isa}
    {mc : List Instr} {name : String} (h : HWStep K C size nc st P tbl arM mc)
    (hLt : TCombLayR (K.topCfg st t) size) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedZ K C base size st t s₀ B B' T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) wsT rT)
    (hi : i < st) {g : Prop} {j : Nat} {z : Int} {s : State} (hj : 1 ≤ j) (hjn : j < nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st j i))
    (hI : HInvZ K C base size P s₀ s g z j) (hE : HEntZ K C base P s (hDig B K.w st j i)) :
    WP isa ((TCombGroup.mk K 0).stepG st i (K.maddCallW name mc)) s fun s' =>
      HInvZ K C base size P s₀ s' g (z + hDig B K.w st j i) (j - 1) ∧
      HEntZ K C base P s' (hDig B K.w st (j - 1) i) ∧ HWReady K T s' (j - 1) := by
  obtain hnc64 : nc < 2 ^ 64 := by
    have := h.O.lay.comb.J; rw [TCombCfg.toComb_J, h.O.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  unfold TCombGroup.stepG TCombGroup.prepG
  refine WP.seq ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono_syms (decCounter_ok s hj (by omega_using [hjn, hnc64]) hI.x19) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  have hm₁ : s₁.mem = s.mem := k₁.mem
  obtain I₁ : HInvZ K C base size P s₀ s₁ g z (j - 1) :=
    ⟨hI.scr.of_keeps k₁ (by decide), b₁, hI.keep.trans ((Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact combClob_tcombClob _ (by simp [combClob])),
      by rw [hm₁]; exact hI.unch, by rw [hm₁]; exact hI.mod, fun x hx => by rw [hm₁]; exact hI.lt x hx,
      by have e : ∀ x, tmv C K.M.n base s₁ x = tmv C K.M.n base s x := fun x => by
           show toM _ _ _ = toM _ _ _; rw [hm₁]
         rw [e, e, e, e]; exact hI.rep,
      by rw [sy₁]; exact hI.syms⟩
  obtain W := wovenG_ok (B := B) (name := name) h hLt hs₀ hM₀ hF hi (by omega_using [hjn]) hsafe I₁
    (hE.of_eq fun x _ => by rw [hm₁])
  unfold TCombGroup.prepG at W
  exact WP.seq_iff.mp W

/-- `A += E` (the entry `[z']P`) by the woven addition from a state ready for a selection of row `c`
(its result unused), where `g` holds the sum before it neither `O` nor the entry. -/
theorem lastG_ok {K : TCombCfg} {base : Addr} {size B B' nc st t rT : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {wsT : List (BitVec 64)} {arM : Mod → List FOp → Prog isa}
    {mc : List Instr} {name : String} (h : HWStep K C size nc st P tbl arM mc)
    (hLt : TCombLayR (K.topCfg st t) size) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedZ K C base size st t s₀ B B' T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) wsT rT)
    {g : Prop} {c j : Nat} {z z' : Int} {s : State} (hc : c < nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - z'))
    (hI : HInvZ K C base size P s₀ s g z j) (hE : HEntZ K C base P s z') (hR : HWReady K T s c) :
    WP isa (K.maddCallW name mc) s fun s' => HInvZ K C base size P s₀ s' g (z + z') j := by
  have hO := h.O
  have hV := h.V
  have hL := hO.lay
  have hA := hO.A
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hF' := hF.of_unch hL hLt h.kb hs₀ hM₀ hI.unch hI.syms (by rw [hI.keep.rd, hI.keep.wr])
  obtain hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by
      have := hL.w; omega_using [this])) (by decide)
  obtain hHe : K.H % 2 = 0 := by
    have := hL.w
    unfold TCombCfg.H; rw [show K.w - 1 = (K.w - 2) + 1 by omega_using [this], Nat.pow_succ]; omega_using []
  obtain hn4 := h.ck.n4
  obtain ⟨a, ha, h19⟩ := hR.v19
  obtain ⟨hreg, hout⟩ := rowW_ok (s := s) hV hF'.tbl hF.out hc
  obtain hcl : ∀ r ∈ linkRegs, r ∈ tcombClob K.M.n := by
    intro r hr
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain h9 : K.M.n ≤ 9 := by omega_using [hn4]
    rcases hr with rfl | rfl | rfl
    · exact tcombClob_sub _ h9 _ (List.mem_append_left _ (by decide))
    · exact tcombClob_sub _ h9 _ (List.mem_append_left _ (by decide))
    · simp [tcombClob]
  obtain hgu : ∀ r, r ∉ tcombClob K.M.n → (maddEntry s).gpr r = s.gpr r := fun r hr =>
    maddEntry_gpr _ (fun hm => hr (hcl r hm))
  obtain hsu : Scr (maddEntry s) base size :=
    ⟨by rw [maddEntry_gpr _ (by decide)]; exact hI.scr.x0, hI.scr.wr, hI.scr.nowrap, hI.scr.enc⟩
  obtain hH16 : 16 * K.M.n * K.H ≤ 65536 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hn4) hHle) (by decide)
  refine maddCallW_ok K ?_
  refine WP.mono (wovenMadd_ok K h.ck hsu (by rw [maddEntry_gpr _ (by decide)]; exact hR.x21) ha hHe hH16
    (by omega_using [hHle]) (by rw [maddEntry_v _ (by decide)]; exact hR.v18)
    (by rw [maddEntry_v _ (by decide)]; exact h19) (by rw [maddEntry_v _ (by decide)]; exact hR.v28)
    hreg hout (Q := fun t => HInvZ K C base size P s₀ t g (z + z') j)
    fun q qm qg qrd qwr qsp qsy => ?_) fun t ⟨It, _, _, _, t30, _⟩ => ⟨t30, It.write30 _⟩
  rw [← h.blk]
  have qm' : q.mem = s.mem := qm
  obtain hsq : Scr q base size := ⟨by rw [qg]; exact hsu.x0, by rw [qwr]; exact hsu.wr, hsu.nowrap, hsu.enc⟩
  obtain Eq := hE.of_eq (t := q) fun x _ => by rw [qm']
  exact WP.mono (zsumF_ok h.ar hL hA hO.law h.ord hV.hamb.onP hV.unit hI hsq (by rw [qm']; exact Unch.refl _ _ _)
    ⟨fun r hr => by rw [qg, hgu r hr], qrd, qwr, qsp⟩
    (by rw [qg, maddEntry_gpr _ (by decide)]; exact hI.x19) Eq.lt Eq.rep Eq.z (by rw [qsy]; rfl) hsafe)
    fun t ⟨It, _⟩ => It

/-- One group's combs of round `i`, comb `n`'s entry in `E`: the woven steps down to comb `0`, whose
addition weaves a selection left unused. -/
theorem groupG_ok {K : TCombCfg} {base : Addr} {size B B' nc st t i rT : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {wsT : List (BitVec 64)} {arM : Mod → List FOp → Prog isa}
    {mc : List Instr} {name : String} (h : HWStep K C size nc st P tbl arM mc)
    (hLt : TCombLayR (K.topCfg st t) size) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HFixedZ K C base size st t s₀ B B' T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) wsT rT)
    (hi : i < st) {g : Prop} {z₀ : Int} {n : Nat} (hn1 : 1 ≤ n) (hnn : n < nc)
    (hsafe : g → ∀ j, 1 ≤ j → j ≤ nc → ¬ (C.n : Int) ∣ (z₀ + hPartT B K.w st nc i j) ∧
      ¬ (C.n : Int) ∣ (z₀ + hPartT B K.w st nc i j - hDig B K.w st (j - 1) i))
    {s : State} (hI : HInvZ K C base size P s₀ s g (z₀ + hPartT B K.w st nc i (n + 1)) n)
    (hE : HEntZ K C base P s (hDig B K.w st n i)) :
    WP isa (groupsHW st i (K.maddCallW name mc) [TCombGroup.mk K 0]) s fun s' =>
      HInvZ K C base size P s₀ s' g (z₀ + hRound B K.w st nc i) 0 := by
  obtain hnc64 : nc < 2 ^ 64 := by
    have := h.O.lay.comb.J; rw [TCombCfg.toComb_J, h.O.J] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  unfold groupsHW
  refine WP.seq (countLoop_ok (n := n) (Inv := fun j s =>
      HInvZ K C base size P s₀ s g (z₀ + hPartT B K.w st nc i (j + 1)) j ∧
      HEntZ K C base P s (hDig B K.w st j i) ∧ (j < n → HWReady K T s j)) (by omega_using [hnn, hnc64])
    (fun j s h1 h2 ⟨I, E, _⟩ => WP.mono (stepG_ok (name := name) h hLt hs₀ hM₀ hF hi h1 (by omega_using [h2, hnn])
        (fun hg => by
          obtain hs := hsafe hg (j + 1) (by omega_using []) (by omega_using [h2, hnn])
          rw [Nat.add_sub_cancel] at hs; exact hs) I E)
      fun s' ⟨I', E', R'⟩ => ⟨⟨by
          rw [Nat.sub_add_cancel h1]
          obtain e := hPartT_step (B := B) (t := K.w) (s := st) (nc := nc) (i := i) (j := j + 1) (by omega_using [])
            (by omega_using [h2, hnn])
          rw [Nat.add_sub_cancel] at e
          rw [e, show z₀ + (hDig B K.w st j i + hPartT B K.w st nc i (j + 1)) =
            z₀ + hPartT B K.w st nc i (j + 1) + hDig B K.w st j i by omega_using []]
          exact I', E', fun _ => R'⟩, I'.x19⟩)
    (fun s ⟨I, E, R⟩ => ?_) hn1 ⟨hI, hE, fun h => absurd h (Nat.lt_irrefl _)⟩)
  refine WP.mono (lastG_ok (name := name) h hLt hs₀ hM₀ hF (c := 0) (by omega_using [hnn])
    (fun hg => by obtain hs := hsafe hg 1 (by omega_using []) (by omega_using [hnn]); exact hs) I E (R hn1))
    fun s' I' => ?_
  obtain e := hPartT_step (B := B) (t := K.w) (s := st) (nc := nc) (i := i) (j := 1) (by omega_using [])
    (by omega_using [hnn])
  rw [show (1 : Nat) - 1 = 0 from rfl, hPartT_zero] at e
  rw [e, show z₀ + (hDig B K.w st 0 i + hPartT B K.w st nc i 1) =
    z₀ + hPartT B K.w st nc i 1 + hDig B K.w st 0 i by omega_using []]
  exact I'

/-- A new `x19` keeps the invariant. -/
theorem HInvZ.keep19 {K : TCombCfg} {base : Addr} {size : Nat} {P : Point C} {s₀ s s₁ : State} {g : Prop}
    {z : Int} {j c : Nat} (hI : HInvZ K C base size P s₀ s g z j) (k : Keeps [.x19] s s₁)
    (b : s₁.gpr .x19 = BitVec.ofNat 64 c) (sy : s₁.syms = s.syms) : HInvZ K C base size P s₀ s₁ g z c := by
  have hm₁ : s₁.mem = s.mem := k.mem
  exact ⟨hI.scr.of_keeps k (by decide), b, hI.keep.trans ((Keeps.regs k).mono fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact combClob_tcombClob _ (by simp [combClob])),
    by rw [hm₁]; exact hI.unch, by rw [hm₁]; exact hI.mod, fun x hx => by rw [hm₁]; exact hI.lt x hx,
    by have e : ∀ x, tmv C K.M.n base s₁ x = tmv C K.M.n base s x := fun x => by
         show toM _ _ _ = toM _ _ _; rw [hm₁]
       rw [e, e, e, e]; exact hI.rep,
    by rw [sy]; exact hI.syms⟩

/-- What the comb with one group and a top comb needs (`HCombZ`'s, for the woven step). -/
structure HWComb (K : TCombCfg) (C : Curve) (size nc st t q : Nat) (P : Point C)
    (tbl : List (List (Nat × Nat))) (row : List (Nat × Nat)) (arM : Mod → List FOp → Prog isa)
    (mc : List Instr) : Prop where
  S : HWStep K C size nc st P tbl arM mc
  Ot : HOkR (K.topCfg st t) C size 1 st
  R : HRows C (zmul (2 ^ q) P) 1 t st [row]
  r : K.topRow st t < 2 ^ 16
  nc2 : 2 ≤ nc

/-- The comb's fixed values, with its top comb's row. -/
abbrev HWFixed (K : TCombCfg) (C : Curve) (base : Addr) (size st t : Nat) (s₀ : State) (B B' : Nat) (T : Addr)
    (tbl : List (List (Nat × Nat))) (row : List (Nat × Nat)) : Prop :=
  HFixedZ K C base size st t s₀ B B' T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl)
    (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [row]) (K.topRow st t * (K.topCfg st t).tblBytes)

theorem HWComb.nc64 {K : TCombCfg} {size nc st t q : Nat} {P : Point C} {tbl : List (List (Nat × Nat))}
    {row : List (Nat × Nat)} {arM : Mod → List FOp → Prog isa} {mc : List Instr}
    (h : HWComb K C size nc st t q P tbl row arM mc) (hst : 1 ≤ st) : nc ≤ 4096 := by
  have := h.S.O.lay.comb.J; rw [TCombCfg.toComb_J, h.S.O.J] at this
  have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hst])
  omega_arith

theorem HWComb.Jdiv {K : TCombCfg} {size nc st t q : Nat} {P : Point C} {tbl : List (List (Nat × Nat))}
    {row : List (Nat × Nat)} {arM : Mod → List FOp → Prog isa} {mc : List Instr}
    (h : HWComb K C size nc st t q P tbl row arM mc) (hst : 1 ≤ st) : K.J / st = nc := by
  rw [h.S.O.J]; exact Nat.mul_div_cancel_left nc (by omega_using [hst])

/-- The top comb's entry of round `i` in `E` (`[hTopD B' t st q i]P`), the invariant kept. -/
theorem topEntryG_ok {K : TCombCfg} {base : Addr} {size B B' nc st t i q : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {row : List (Nat × Nat)} {arM : Mod → List FOp → Prog isa}
    {mc : List Instr} (h : HWComb K C size nc st t q P tbl row arM mc) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base) (hF : HWFixed K C base size st t s₀ B B' T tbl row)
    (hi : i < st) {g : Prop} {j : Nat} {z : Int} {s : State} (hI : HInvZ K C base size P s₀ s g z j) :
    WP isa ((TCombGroup.mk (K.topCfg st t) (K.topRow st t)).topEntryG st i) s fun s' =>
      HInvZ K C base size P s₀ s' g z 0 ∧ HEntZ K C base P s' (hTopD B' t st q i) := by
  have hO := h.S.O
  have hV := h.S.V
  have hL := hO.lay
  obtain hF' := hF.of_unch hL h.Ot.lay h.S.kb hs₀ hM₀ hI.unch hI.syms (by rw [hI.keep.rd, hI.keep.wr])
  change WP isa (K.topEntry st t i) s _
  unfold TCombCfg.topEntry
  refine WP.seq (WP.mono_syms (hentryRow_ok (K := K.topCfg st t) (B := B') h.Ot
      (selectL_ok _ h.Ot.n8 h.Ot.xy) h.R hV.unit hV.one_lt hV.one hI.scr hI.mod hi h.r hF'.tbits hF'.zero
      hF'.tsym hF'.tblT hF'.outT)
    fun s₁ h₁ sy₁ => WP.seq (WP.mono_syms h₁ fun s₂ h₂ sy₂ => WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_))
  dsimp only [TCombCfg.topCfg] at E₃
  have rep := E₃.rep
  rw [hC_zmul_mul_top hO.law hV.hamb.onP] at rep
  exact ⟨hI.entry hL E₃.scr E₃.unch (E₃.keep.mono fun r hr => (List.mem_cons.mp hr).elim
      (fun h => h ▸ combClob_tcombClob _ (by simp [combClob])) id) E₃.x19 (by rw [sy₃, sy₂, sy₁]),
    ⟨E₃.lt, rep, E₃.z⟩⟩

/-- The group's last comb's entry in round `i` (`x19 = nc - 1`), by the selection alone. -/
theorem firstG_ok {K : TCombCfg} {base : Addr} {size B B' nc st t i q : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {row : List (Nat × Nat)} {arM : Mod → List FOp → Prog isa}
    {mc : List Instr} (h : HWComb K C size nc st t q P tbl row arM mc) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base) (hF : HWFixed K C base size st t s₀ B B' T tbl row)
    (hi : i < st) {g : Prop} {j : Nat} {z : Int} {s : State} (hI : HInvZ K C base size P s₀ s g z j) :
    WP isa ((TCombGroup.mk K 0).firstG st i) s fun s' =>
      HInvZ K C base size P s₀ s' g z (nc - 1) ∧ HEntZ K C base P s' (hDig B K.w st (nc - 1) i) := by
  have hO := h.S.O
  have hV := h.S.V
  have hL := hO.lay
  obtain hst : 1 ≤ st := by omega_using [hi]
  obtain hnc := h.nc64 hst
  unfold TCombGroup.firstG
  simp only [↓reduceIte]
  rw [h.Jdiv hst]
  refine WP.seq ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono_syms (setCounter_ok s (j := nc - 1) (by omega_arith)) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain I₁ := hI.keep19 k₁ b₁ sy₁
  obtain hF' := hF.of_unch hL h.Ot.lay h.S.kb hs₀ hM₀ I₁.unch I₁.syms (by rw [I₁.keep.rd, I₁.keep.wr])
  refine WP.mono_syms (hentry_ok (B := B) hO (selectL_ok K hO.n8 hO.xy) hV I₁.scr I₁.mod hi
      (c := nc - 1) (by omega_using [h.nc2]) b₁ hF'.bits hF'.zero hF'.tsym hF'.tbl hF.out)
    fun s₂ h₂ sy₂ => WP.seq_iff.mpr (WP.mono_syms h₂ fun s₃ h₃ sy₃ => WP.mono_syms h₃ fun s' ⟨E', z'⟩ sy' => ?_)
  exact ⟨I₁.entry hL E'.scr E'.unch E'.keep (by rw [E'.x19]; exact I₁.x19) (by rw [sy', sy₃, sy₂]),
    ⟨E'.lt, E'.rep, z'⟩⟩

/-- `x19 = nc - 1`, then `A += E` (the entry `[z']P`) woven with the group's last comb's selection. -/
theorem nextG_ok {K : TCombCfg} {base : Addr} {size B B' nc st t i q : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} {row : List (Nat × Nat)} {arM : Mod → List FOp → Prog isa}
    {mc : List Instr} {name : String} (h : HWComb K C size nc st t q P tbl row arM mc) {s₀ : State}
    (hs₀ : Scr s₀ base size) (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hF : HWFixed K C base size st t s₀ B B' T tbl row) (hi : i < st) {g : Prop} {j : Nat} {z z' : Int}
    {s : State} (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - z'))
    (hI : HInvZ K C base size P s₀ s g z j) (hE : HEntZ K C base P s z') :
    WP isa ((TCombGroup.mk K 0).nextG st i (K.maddCallW name mc)) s fun s' =>
      HInvZ K C base size P s₀ s' g (z + z') (nc - 1) ∧
      HEntZ K C base P s' (hDig B K.w st (nc - 1) i) ∧ HWReady K T s' (nc - 1) := by
  obtain hst : 1 ≤ st := by omega_using [hi]
  obtain hnc := h.nc64 hst
  unfold TCombGroup.nextG TCombGroup.prepG
  rw [h.Jdiv hst]
  refine WP.seq ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono_syms (setCounter_ok s (j := nc - 1) (by omega_arith)) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain W := wovenG_ok (B := B) (name := name) h.S h.Ot.lay hs₀ hM₀ hF hi (c := nc - 1)
    (by omega_using [h.nc2]) hsafe (hI.keep19 k₁ b₁ sy₁) (hE.of_eq fun x _ => by rw [k₁.mem])
  unfold TCombGroup.prepG at W
  exact WP.seq_iff.mp W

/-- `(A, zzz) = 2 (A, zzz)` by `ar`'s program, the entry `E` left alone. -/
theorem dblInvF_ok {ar : Mod → List FOp → Prog isa} {X : List Reg} {K : TCombCfg} {base : Addr} {size : Nat}
    {P : Point C} (hL : TCombLay K size) (hA : CombA K.toComb) (hC : Law C) (hP : onCurve C P = true)
    (hunit : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p]
    (har : FieldCompilerOn K.M C X ar size) (hX : ∀ r ∈ X, r ∈ tcombClob K.M.n ∧ r ≠ .x19)
    {s₀ : State} {g : Prop} {z : Int} {j : Nat} {s : State}
    (ha : tmv C K.M.n base s K.S.a = Fin.ofNat C.p C.a) (halt : wordsVal s.mem base K.S.a K.M.n < C.p)
    (hI : HInvZ K C base size P s₀ s g z j) :
    WP isa (ar K.M (dblZAIP K.S K.A K.zzz)) s fun s' => HInvZ K C base size P s₀ s' g (2 * z) j ∧
      ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s'.mem base x K.M.n = wordsVal s.mem base x K.M.n := by
  obtain hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz, K.S.a], wordsVal s.mem base x K.M.n < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hI.lt _ (by simp)
    · exact hI.lt _ (by simp)
    · exact hI.lt _ (by simp)
    · exact hI.lt _ (by simp)
    · exact halt
  refine WP.mono_syms (dblF_ok har hL hA hunit hI.scr hI.mod hlt) fun s' ⟨Z, hE⟩ sy' => ?_
  obtain hk : ∀ r ∈ clob K.M.n ++ X, r ∈ tcombClob K.M.n ∧ r ≠ .x19 := fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨combClob_tcombClob r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr))),
        fun e => x19_not_clob _ (e ▸ hr)⟩
    · exact hX r hr
  refine ⟨?_, hE⟩
  refine ⟨Z.scr, by rw [Z.keep.gpr _ (fun hm => (hk _ hm).2 rfl), hI.x19],
    hI.keep.trans (Z.keep.mono fun r hr => (hk r hr).1),
    (hI.unch.trans Z.unch).mono fun w hw => ?_, Z.mod, Z.lt, fun hg => ?_, by rw [sy']; exact hI.syms⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact List.mem_append_left _ hw
  obtain e := InvZ.dblAny hC (hC.onCurve_zmul hP z) (hI.rep hg)
  rw [← ha, ← Z.val, hC.add_zmul hP, ← Int.two_mul] at e
  exact e

/-- `(A, zzz) = 2 (A, zzz)` by `ar`'s program. -/
theorem dblG_ok {ar : Mod → List FOp → Prog isa} {X : List Reg} {K : TCombCfg} {base : Addr}
    {size B B' nc st t q : Nat} {T : Addr} {P : Point C} {tbl : List (List (Nat × Nat))}
    {row : List (Nat × Nat)} {arM : Mod → List FOp → Prog isa} {mc : List Instr}
    (har : FieldCompilerOn K.M C X ar size) (hX : ∀ r ∈ X, r ∈ tcombClob K.M.n ∧ r ≠ .x19)
    (h : HWComb K C size nc st t q P tbl row arM mc) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base) (hF : HWFixed K C base size st t s₀ B B' T tbl row)
    {g : Prop} {z : Int} {j : Nat} {s : State} (hI : HInvZ K C base size P s₀ s g z j) :
    WP isa (ar K.M (dblZAIP K.S K.A K.zzz)) s fun s' => HInvZ K C base size P s₀ s' g (2 * z) j := by
  have hO := h.S.O
  have hL := hO.lay
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) h.S.V.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hF' := hF.of_unch hL h.Ot.lay h.S.kb hs₀ hM₀ hI.unch hI.syms (by rw [hI.keep.rd, hI.keep.wr])
  exact WP.mono (dblInvF_ok hL hO.A hO.law h.S.V.hamb.onP h.S.V.unit har hX hF'.a (hF'.ro_lt _ (by tcomb_mem)) hI)
    fun _ h => h.1

/-- The rounds `i - 1` down to `0`, each after a doubling: from `A = [hHiT i]P`, `A = [hHiT 0]P`
where `g` holds. -/
theorem roundsHW_ok {ar : Mod → List FOp → Prog isa} {X : List Reg} {K : TCombCfg} {base : Addr}
    {size B B' nc st t q : Nat} {T : Addr} {P : Point C} {tbl : List (List (Nat × Nat))}
    {row : List (Nat × Nat)} {arM : Mod → List FOp → Prog isa} {mc : List Instr} {name : String}
    (har : FieldCompilerOn K.M C X ar size) (hX : ∀ r ∈ X, r ∈ tcombClob K.M.n ∧ r ≠ .x19)
    (h : HWComb K C size nc st t q P tbl row arM mc) {s₀ : State} (hs₀ : Scr s₀ base size)
    (hM₀ : ModOkA K.M size C.p s₀.mem base) (hF : HWFixed K C base size st t s₀ B B' T tbl row)
    {g : Prop} (hsafe : HSafeT C B B' K.w t st nc q g) :
    ∀ i, i < st → ∀ {j : Nat} {s : State},
      HInvZ K C base size P s₀ s g (hHiT B B' K.w t st nc q i) j →
      WP isa (roundsHW K.A K.M K.S K.zzz [TCombGroup.mk K 0] (TCombGroup.mk (K.topCfg st t) (K.topRow st t))
        st (K.maddCallW name mc) ar i) s fun s' =>
        ∃ j', HInvZ K C base size P s₀ s' g (hHiT B B' K.w t st nc q 0) j'
  | 0, _, j, s, hI => WP.block_nil ⟨j, hI⟩
  | i + 1, hi, j, s, hI => by
    rw [roundsHW]
    refine WP.seq (WP.mono (dblG_ok har hX h hs₀ hM₀ hF hI) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (topEntryG_ok h hs₀ hM₀ hF (i := i) (by omega_using [hi]) I₁) fun s₂ ⟨I₂, E₂⟩ => ?_)
    refine WP.seq (WP.mono (nextG_ok (name := name) h hs₀ hM₀ hF (i := i) (by omega_using [hi])
      (fun hg => (hsafe hg).1 i hi) I₂ E₂) fun s₃ ⟨I₃, E₃, _⟩ => ?_)
    refine WP.seq (WP.mono (groupG_ok (name := name) h.S h.Ot.lay hs₀ hM₀ hF (i := i) (by omega_using [hi])
      (n := nc - 1) (by omega_using [h.nc2]) (by omega_using [h.nc2])
      (fun hg j h1 h2 => (hsafe hg).2 i (by omega_using [hi]) j h1 h2)
      (by rw [Nat.sub_add_cancel (by omega_using [h.nc2] : 1 ≤ nc), hPartT_top, Int.add_zero]; exact I₃) E₃)
      fun s₄ I₄ => ?_)
    rw [show 2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i + hRound B K.w st nc i =
      hHiT B B' K.w t st nc q i by rw [hHiT_step (r := i) (by omega_using [hi])]; omega_using []] at I₄
    exact roundsHW_ok har hX h hs₀ hM₀ hF hsafe i (by omega_using [hi]) I₄

/-- `A` in homogeneous coordinates (`ztohIP`), with `Y = 1` where `Z = 0` (`outFix`). -/
theorem outZW_ok {ar : Mod → List FOp → Prog isa} {X : List Reg} {K : TCombCfg} {base : Addr} {size : Nat} {P Q : Point C} (hL : TCombLay K size)
    (har : FieldCompilerOn K.M C X ar size) (hX : ∀ r ∈ X, r ∈ tcombClob K.M.n ∧ r ≠ .x19)
    (hA : CombA K.toComb) (hC : Law C) (hunit : UnitMod C.p (2 ^ (64 * K.M.n))) (hone_lt : K.one < C.p)
    (hone : toM C.p (2 ^ (64 * K.M.n)) K.one = 1) (hpn : C.p < 2 ^ (64 * K.M.n)) [NeZero C.p]
    {s₀ : State} (hs₀ : Scr s₀ base size) (hM₀ : ModOkA K.M size C.p s₀.mem base)
    (hz₀ : wordsVal s₀.mem base K.zero K.M.n = 0) {g : Prop} {z : Int} {j : Nat} {s : State}
    (hI : HInvZ K C base size P s₀ s g z j) (hQ : zmul z P = Q) :
    WP isa (.seq (ar K.M (ztohIP K.A K.zzz)) (.block K.outFix)) s fun s' =>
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
  refine WP.seq (WP.mono (ztohF_ok har hL hA hunit hI.scr hI.mod hI.lt) fun s₂ Z => ?_)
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
  · exact (hI.keep.trans (Z.keep.mono fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact combClob_tcombClob r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
      · exact (hX r hr).1)).trans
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

/-- `[hHiT 0]P` into `A`, in homogeneous coordinates where `g` holds (`HSafeT`), by the woven
XYZZ comb with one group and a narrower top comb (`combHW`), from the bits of `B` at `K.bits` (`w J` of them) and of
`B'` at the top comb's (`t st`), with `a R mod p` in `S.a`; only `tcombClob` and `tcombW` change. -/
theorem combHW_ok {ar : Mod → List FOp → Prog isa} {X : List Reg} {K : TCombCfg} {base : Addr}
    {size B B' nc st t q : Nat} {T : Addr} {P : Point C} {tbl : List (List (Nat × Nat))}
    {row : List (Nat × Nat)} {arM : Mod → List FOp → Prog isa} {mc : List Instr} {name : String}
    (har : FieldCompilerOn K.M C X ar size) (hX : ∀ r ∈ X, r ∈ tcombClob K.M.n ∧ r ≠ .x19)
    (h : HWComb K C size nc st t q P tbl row arM mc)
    {s : State} (hs : Scr s base size) (hM : ModOkA K.M size C.p s.mem base)
    (hF : HWFixed K C base size st t s B B' T tbl row)
    (hst : 1 ≤ st) {g : Prop} (hsafe : HSafeT C B B' K.w t st nc q g) :
    WP isa (combHW [TCombGroup.mk K 0] (TCombGroup.mk (K.topCfg st t) (K.topRow st t)) st
      (K.maddCallW name mc) ar) s fun s' => KeepRegs (tcombClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkA K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHiT B B' K.w t st nc q 0) P)) := by
  have hn := hs.nowrap
  have hL := h.S.O.lay
  have hA := h.S.O.A
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) h.S.V.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  unfold combHW
  refine WP.seq ?_
  change WP isa (K.topEntry st t (st - 1)) s _
  unfold TCombCfg.topEntry
  refine WP.seq (WP.mono_syms (hentryRow_ok (K := K.topCfg st t) (B := B') h.Ot
      (selectL_ok _ h.Ot.n8 h.Ot.xy) h.R h.S.V.unit h.S.V.one_lt h.S.V.one hs hM (i := st - 1) (by omega_using [hst])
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
      rw [E₃.z, hC_zmul_mul_top h.S.O.law h.S.V.hamb.onP] at r
      exact InvZ.of_rep1 r
  refine WP.seq (WP.mono (firstG_ok h hs hM hF (i := st - 1) (by omega_using [hst]) I₄) fun s₅ ⟨I₅, E₅⟩ => ?_)
  refine WP.seq (WP.mono (groupG_ok (name := name) h.S h.Ot.lay hs hM hF (i := st - 1) (by omega_using [hst])
    (n := nc - 1) (by omega_using [h.nc2]) (by omega_using [h.nc2])
    (fun hg j h1 h2 => (hsafe hg).2 (st - 1) (by omega_using [hst]) j h1 h2)
    (by rw [Nat.sub_add_cancel (by omega_using [h.nc2] : 1 ≤ nc), hPartT_top, Int.add_zero]; exact I₅) E₅)
    fun s₆ I₆ => ?_)
  rw [show 2 * hHiT B B' K.w t st nc q (st - 1 + 1) + hTopD B' t st q (st - 1) + hRound B K.w st nc (st - 1) =
      hHiT B B' K.w t st nc q (st - 1) by rw [hHiT_step (r := st - 1) (by omega_using [hst])]; omega_using []] at I₆
  refine WP.seq (WP.mono (roundsHW_ok (name := name) har hX h hs hM hF hsafe (st - 1) (by omega_using [hst]) I₆)
    fun s₇ ⟨_, I₇⟩ => ?_)
  exact outZW_ok hL har hX hA h.S.O.law h.S.V.unit h.S.V.one_lt h.S.V.one h.S.O.pn hs hM hF.zero I₇ rfl

end VG.Proof.Weierstrass.AArch64
