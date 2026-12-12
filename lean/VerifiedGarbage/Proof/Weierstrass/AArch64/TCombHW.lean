module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHW
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombHJ
public import VerifiedGarbage.Proof.Weierstrass.AArch64.FprogJ
import VerifiedGarbage.Proof.Weierstrass.XyzzIP
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombSelectV
public import VerifiedGarbage.Proof.Framework.AArch64.InterleaveTable
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJP
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.X25519.AArch64.Ops
import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Tactic.ClearExcept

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

/-- `(A, zzz) = (A, zzz) + E` in place, `E` affine: `maddZF` of the slots' values. -/
theorem maddF_ok {ar : Mod → List FOp → Prog isa} {K : TCombCfg} {size : Nat} {base : Addr} (har : FieldCompilerCorrect ar size) (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz, K.E.x, K.E.y], wordsVal s.mem base x K.M.n < C.p) :
    WP isa (ar K.M (maddZIP K.S K.A K.E K.zzz)) s fun s' => ZPostHJ K C base size s s'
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
  rw [maddHJ_eqN]
  refine WP.mono (zprogF_ok har hL hA hm maddHJN_lt maddHJN_reads hI (fun x hx => by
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
theorem dblF_ok {ar : Mod → List FOp → Prog isa} {K : TCombCfg} {size : Nat} {base : Addr} (har : FieldCompilerCorrect ar size) (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz, K.S.a], wordsVal s.mem base x K.M.n < C.p) :
    WP isa (ar K.M (dblZAIP K.S K.A K.zzz)) s fun s' => ZPostHJ K C base size s s'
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
  rw [dblHJ_eqN]
  refine WP.mono (zprogF_ok har hL hA hm dblHJN_lt dblHJN_reads hI (fun x hx => by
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
theorem ztohF_ok {ar : Mod → List FOp → Prog isa} {K : TCombCfg} {size : Nat} {base : Addr} (har : FieldCompilerCorrect ar size) (hL : TCombLay K size) (hA : CombA K.toComb)
    (hm : UnitMod C.p (2 ^ (64 * K.M.n))) [NeZero C.p] {s : State} (hs : Scr s base size)
    (hM : ModOkA K.M size C.p s.mem base)
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.zzz], wordsVal s.mem base x K.M.n < C.p) :
    WP isa (ar K.M (ztohIP K.A K.zzz)) s fun s' => ZPostHJ K C base size s s'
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
  refine WP.mono (zprogF_ok har hL hA hm ztohHJN_lt ztohHJN_reads hI (fun x hx => by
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


/-- The entry of comb `c` (`x19 = c`) of round `i`, its table's entry stored to `E` (affine,
`Z` one), negated for a clear top tooth (`hnegY`): `E` represents `[hDig B w st c i]P`. The tail
of `hentry_ok`, for the woven selection. -/
theorem hnegW_ok {K : TCombCfg} {C : Curve} {base : Addr} {size B nc st i c : Nat}
    {P : Point C} {tbl : List (List (Nat × Nat))} (hO : HOk K C size nc st)
    (hV : HVals K C P nc st tbl) {s₂ : State} (hs₂ : Scr s₂ base size)
    (hM₂ : ModOkA K.M size C.p s₂.mem base) (hi : i < st) (hc : c < nc) (hx : s₂.gpr .x19 = BitVec.ofNat 64 c)
    (hbits : ∀ q < K.w * K.J, s₂.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0)
    (hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0)
    (ex₂ : wordsVal s₂.mem base K.E.x K.M.n = (combAt tbl c (hIdx B K.w st c i)).1 * 2 ^ (64 * K.M.n) % C.p)
    (ey₂ : wordsVal s₂.mem base K.E.y K.M.n = (combAt tbl c (hIdx B K.w st c i)).2 * 2 ^ (64 * K.M.n) % C.p)
    (ez₂ : wordsVal s₂.mem base K.E.z K.M.n = K.one) :
    WP isa (.block (K.hnegY st i)) s₂ fun s' =>
      HEntryPost K C base size (zmul (hDig B K.w st c i) P) s₂ s' ∧ tmv C K.M.n base s' K.E.z = 1 := by
  have hn := hs₂.nowrap
  have hL := hO.lay
  have hA := hO.A
  have hJ := hO.J
  have hws := hO.ws
  have hw := hL.w
  have hn4 := hL.n8
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  have hbits' := hL.bits
  have hbitsw := hL.bitsw
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain htmp : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.tmp x hx
  obtain ⟨hE, hap⟩ := combLay_E hL.comb hA
  dsimp only [TCombCfg.toComb] at hE hap
  obtain hwi : K.w * st * c + K.w * st ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left (K.w * st) (show c + 1 ≤ nc from hc)
    rw [Nat.mul_add_one] at this
    rw [hJ, ← Nat.mul_assoc]; exact this
  obtain hst4 : K.bits + K.w * st ≤ 4096 := by
    have : K.w * st ≤ K.w * K.J := by
      rw [hJ]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right st (by omega_using [hc]))
    omega_using [hbitsw, this]
  obtain hNb : K.bits + K.w * K.J ≤ size := by omega_using [hzw, hbits']
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hEW := entryW_sub (K := K.toComb)
  dsimp only [TCombCfg.toComb] at hEW
  obtain hEy₂ : wordsVal s₂.mem base K.E.y K.M.n < C.p := by
    rw [ey₂]; exact Nat.mod_lt _ hp0
  rw [TCombCfg.hnegY, List.append_assoc, WP.block_append_iff]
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
  refine WP.mono (hsignMask_ok K hs₃ (B := B) (c := c) (N := K.w * K.J) (by omega_using [hw]) hws hi hwi hNb hst4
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
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [ex₂, ey₂, ez₂, toM_mont hV.unit, toM_mont hV.unit, hV.one]
    exact rep_affine' hO.law _ _
  refine ⟨⟨hs₄.of_keepRegs k₅ (by decide), ?_, hk, ?_, ?_, ?_⟩, ?_⟩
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
    · rw [vz, ez₂]; exact hV.one_lt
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
    rw [vz, ez₂]; exact hV.one


end VG.Proof.Weierstrass.AArch64
