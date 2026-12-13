module

public import Init.Data.BitVec.Basic
public import VerifiedGarbage.Impl.Curve448.AArch64.Neon
public import VerifiedGarbage.Impl.Ed448.AArch64.VerifyEquation
public import VerifiedGarbage.Impl.Ed448.AArch64.VerifyWindow
public import VerifiedGarbage.Impl.X448.AArch64.Fast
public import VerifiedGarbage.Impl.X448.AArch64.Field56
public import VerifiedGarbage.Proof.Curve448.AArch64.Swap
public import VerifiedGarbage.Proof.Ed448.AArch64.Point56.Lit
public import VerifiedGarbage.Proof.Ed448.AArch64.VerifyChecks
public import VerifiedGarbage.Proof.Ed448.AArch64.Window.CopyK
public import VerifiedGarbage.Proof.Ed448.AArch64.Window.TableInit
public import VerifiedGarbage.Proof.Ed448.Formulas
public import VerifiedGarbage.Proof.Ed448.Ref
public import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.X448.AArch64.Base.AddGen
public import VerifiedGarbage.Proof.X448.AArch64.Base.Digit
public import VerifiedGarbage.Proof.X448.AArch64.Fast.Chain
public import VerifiedGarbage.Proof.X448.AArch64.Fast.Env
public import VerifiedGarbage.Proof.X448.AArch64.Fast.VSave
public import VerifiedGarbage.Proof.X448.AArch64.Mem
public import VerifiedGarbage.Proof.X448.AArch64.Setup
public import VerifiedGarbage.Proof.X448.AArch64.Weak.Env
public import VerifiedGarbage.Spec.Ed448
public import VerifiedGarbage.Spec.Ed448.Contract
public import VerifiedGarbage.Spec.X448
public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Code
import Mathlib.FieldTheory.Finite.Basic
import VerifiedGarbage.Proof.Ed448.AArch64.BaseEncode
import VerifiedGarbage.Proof.Ed448.AArch64.Point56.Call
import VerifiedGarbage.Proof.Ed448.AArch64.Point56.MulSlots
import VerifiedGarbage.Proof.Ed448.AArch64.VerifyBits
import VerifiedGarbage.Proof.Ed448.AArch64.VerifyBytes
import VerifiedGarbage.Proof.Ed448.AArch64.Window.Checks
import VerifiedGarbage.Proof.Ed448.Recover
import VerifiedGarbage.Proof.Ed448.VerifyFormulas
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.FunUpdate
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.X448.AArch64.Base.Const
import VerifiedGarbage.Proof.X448.AArch64.Env
import VerifiedGarbage.Proof.X448.AArch64.Finish
import VerifiedGarbage.Proof.X448.AArch64.Iter
import VerifiedGarbage.Proof.X448.AArch64.Weak.Main
import VerifiedGarbage.Proof.X448.Invert


/-!
# Ed448 verification's equation on AArch64: the sign of `x`

`zeroSign`'s pieces (its proof is `zeroSignF_ok`, `DecodeSteps.lean`): `x`
fully reduced into `X2`; `x20 |= c`, `c = 0` exactly when `x ≠ 0` or the sign
bit (`x17`) is 0. `negSwap`: `x` swapped with `-x` (slot 12)
by the mask of `x`'s low bit (from `X2`) differing from the sign bit.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Proof.X448.AArch64 (Scr Keeps off word limbs Outside ofs workRegs FieldMem)
open VG.Proof.X448.AArch64.Weak (E BoundedEnv cswapE opSwap)
open VG.Proof.Curve448.AArch64 (mask)
open VG.Impl.X448.AArch64 (ld st slot X2)

theorem orStep_ok {s : State} {base : Addr} (hs : Scr s base) {n : Nat} (hn : n < 16) :
    WP isa (.block ([ld .x4 (X2 + 8 * n), .logic .orr .x .x5 .x5 .x4] : List Instr)) s fun t =>
      t.gpr .x5 = s.gpr .x5 ||| word s.mem base (X2 + 8 * n) ∧ t.mem = s.mem ∧ Keeps [.x4, .x5] s t := by
  have r1 := hs.read (d := X2 + 8 * n) (n := 8) (by simp only [X2, slot]; omega_using [hn])
  have e1 : (X2 + 8 * n) % 8 = 0 ∧ X2 + 8 * n < 4096 * 8 := by simp only [X2, slot]; omega_using [hn]
  apply WP.of_runBlock
  simp only [ld, runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes, Size.bits,
    State.load, State.read, e1, and_self, BitVec.setWidth_eq, hs.x3, r1,
    RegUpd.gpr_write, RegUpd.mem_write, Nat.reduceMul,
    ite_true, ite_false, reduceCtorEq, Option.map_some, Option.bind_some,
    VG.Proof.X448.AArch64.read8_eq, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- `x5` = the OR of `X2`'s sixteen words. -/
theorem orWords_ok {s : State} {base : Addr} (hs : Scr s base) :
    WP isa (.block (([.movz .x .x5 0 0] : List Instr) ++
        (List.range 16).flatMap (fun i => [ld .x4 (X2 + 8 * i), .logic .orr .x .x5 .x5 .x4]))) s fun t =>
      (t.gpr .x5 = 0 ↔ ∀ j < 16, word s.mem base (X2 + 8 * j) = 0) ∧ t.mem = s.mem ∧ Keeps [.x4, .x5] s t := by
  rw [WP.block_append_iff]
  refine WP.mono (show WP isa (.block [.movz .x .x5 0 0]) s fun t =>
      t.gpr .x5 = 0 ∧ t.mem = s.mem ∧ Keeps [.x5] s t by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Size.bits,
      Nat.reduceMul, Nat.reduceLT, ite_true, BitVec.shiftLeft_zero,
      RegUpd.gpr_write_self, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
    refine ⟨rfl, rfl, (fun r hr => ?_), rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_write, hr, ite_false]) fun t0 ⟨z0, m0, k0⟩ => ?_
  let inv := fun n (u : State) =>
    (u.gpr .x5 = 0 ↔ ∀ j < n, word s.mem base (X2 + 8 * j) = 0) ∧ u.mem = s.mem ∧ Keeps [.x4, .x5] t0 u
  have step : ∀ n u, n < 16 → inv n u →
      WP isa (.block ([ld .x4 (X2 + 8 * n), .logic .orr .x .x5 .x5 .x4] : List Instr)) u (inv (n + 1)) := by
    intro n u hn ⟨uv, um, uk⟩
    have hsu : Scr u base := (hs.of_keeps k0 (by decide)).of_keeps uk (by decide)
    refine WP.mono (orStep_ok hsu hn) fun v ⟨v5, vm, vk⟩ => ⟨?_, vm.trans um, uk.trans vk⟩
    rw [v5, or_eq_zero64, uv, um]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h1 j hj
      · exact h2
    · intro h; exact ⟨fun j hj => h j (by omega_using [hj]), h n (by omega_using [])⟩
  refine WP.mono (wp_range_flatMap (M := isa) (N := 16) inv step 16 (by decide) t0
    ⟨⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => z0⟩, m0, VG.Proof.X448.AArch64.Keeps.refl _ _⟩)
    fun u ⟨uv, um, uk⟩ => ⟨uv, um, (k0.mono (by decide)).trans uk⟩

theorem and17_ok (s : State) :
    WP isa (.block [.logic .and .x .x5 .x5 .x17]) s fun t =>
      t.gpr .x5 = s.gpr .x5 &&& s.gpr .x17 ∧ t.mem = s.mem ∧ Keeps [.x5] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    BitVec.setWidth_eq, RegUpd.gpr_write_self, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, rfl, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

theorem valN_zero_iff {f : Nat → Nat} : VG.Proof.X448.valN f 16 = 0 ↔ ∀ j < 16, f j = 0 := by
  constructor
  · intro h j hj
    by_contra hne
    have : 0 < VG.Proof.X448.valN f 16 := by
      rw [show (16 : Nat) = (j + 1) + (15 - j) by omega_using [hj], VG.Proof.X448.valN_split, VG.Proof.X448.valN]
      have : 0 < VG.Proof.X448.radix ^ j * f j :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pos_of_ne_zero hne)
      omega_using [this]
    omega_using [h, this]
  · intro h
    rw [VG.Proof.X448.valN_congr (g := fun _ => 0) h]
    clear h
    generalize 16 = n
    induction n with
    | zero => rfl
    | succ n ih => rw [VG.Proof.X448.valN, ih]; rfl

theorem zeroSign_val (z : Bool) {sb : Nat} (hsb : sb < 2) :
    ((if z then (1 : BitVec 64) else 0) &&& BitVec.ofNat 64 sb = 0) ↔ ¬ (z = true ∧ sb = 1) := by
  rcases (by omega_using [hsb] : sb = 0 ∨ sb = 1) with rfl | rfl <;> cases z <;> decide

/-! ## `-x` swapped in -/

theorem negMask_val (w : BitVec 64) {sb : Nat} (hsb : sb < 2) :
    (0 : BitVec 64) - ((w &&& 1) ^^^ BitVec.ofNat 64 sb) = mask (decide (w.toNat % 2 ^^^ sb = 1)) := by
  have hw : w &&& 1 = BitVec.ofNat 64 (w.toNat % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega_using []
  rw [hw]
  have h2 : w.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize w.toNat % 2 = a at h2 ⊢
  rcases (by omega_using [h2] : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega_using [hsb] : sb = 0 ∨ sb = 1) with rfl | rfl <;> decide

theorem negMask_ok {s : State} {base : Addr} (hs : Scr s base) {sb : Nat} (hsb : sb < 2)
    (h17 : s.gpr .x17 = BitVec.ofNat 64 sb) :
    WP isa (.block negMask) s fun t =>
      t.gpr .x17 = mask (decide (VG.Proof.X448.AArch64.limbs s.mem base X2 0 % 2 ^^^ sb = 1)) ∧
      t.mem = s.mem ∧ Keeps [.x4, .x6, .x17] s t := by
  have r1 := hs.read (d := X2) (n := 8) (by decide)
  have e1 : X2 % 8 = 0 ∧ X2 < 4096 * 8 := by decide
  have e0 : BitVec.setWidth 64 (0 : BitVec 16) = 0 := rfl
  have e1' : BitVec.setWidth 64 (1 : BitVec 16) = 1 := rfl
  apply WP.of_runBlock
  simp only [negMask, ld, runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes, Size.bits,
    State.load, State.read, e1, and_self, BitVec.setWidth_eq, hs.x3, r1, Nat.reduceLT,
    RegUpd.gpr_write, RegUpd.mem_write, Nat.reduceMul, BitVec.shiftLeft_zero,
    ite_true, ite_false, reduceCtorEq, Option.map_some, Option.bind_some, e0, e1', h17,
    VG.Proof.X448.AArch64.read8_eq, Option.some.injEq, exists_eq_left']
  refine ⟨negMask_val _ hsb, trivial, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ite_false]

theorem mov6_ok (s : State) :
    WP isa (.block [.addImm .x .x6 .x17 0]) s fun t => t.gpr .x6 = s.gpr .x17 ∧ t.mem = s.mem ∧ Keeps [.x6] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
    Nat.reduceLT, BitVec.setWidth_eq, BitVec.add_zero, RegUpd.gpr_write,
    ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, rfl, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

end VG.Proof.Ed448.AArch64

end

/-! ### `Ed448.AArch64.DecodeOps`, which the modules that import this one used -/

section

/-!
# Ed448 verification's equation on AArch64: decoding's field operations

Untrusted: everything here is checked by Lean. The register-resident
operations of decoding around the square root: `decodeUVOps` leaves `u`,
`v`, `u³v` and `u⁵v³` where `decodeUV` does (`uvOps_ok`, `uvEnv_eval`), and
`decodeXOps` leaves `x` and `v x²` (`xOps_ok`, `xEnv_eval`).
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Impl.X448.AArch64 (slot)
open VG.Proof.X448.AArch64 (Scr)
open VG.Proof.X448.AArch64.Weak (Index Env)
open VG.Proof.X448.AArch64.Fast (BEnv Bnd FKeep Same mulOp subOp)
open VG.Proof.Ed448.AArch64.Point56 (mulOpK subOpK)
open VG.Proof.Curve448.AArch64.Fast (Mb)
open VG.Proof.X448.AArch64.Base (mulS subS)
open VG.Impl.X448.AArch64.Fast (ops opsK)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

/-- The slots after `decodeUVOps yo xo`. -/
def uvEnv (yo xo : Index) (e : Env) : Env :=
  mulS 12 xo 4 <| mulS xo 5 3 <| mulS 5 5 13 <| mulS 5 13 13 <| mulS 4 4 4 <| mulS 4 13 3 <|
  subS 3 4 10 <| mulS 4 11 12 <| subS 13 12 10 <| mulS 12 yo yo e

theorem decodeUVOps_eq (yo xo : Index) : decodeUVOps yo.val xo.val =
    [.mul (slot (12 : Index).val) (slot yo.val) (slot yo.val),
     .sub (slot (13 : Index).val) (slot (12 : Index).val) (slot (10 : Index).val),
     .mul (slot (4 : Index).val) (slot (11 : Index).val) (slot (12 : Index).val),
     .sub (slot (3 : Index).val) (slot (4 : Index).val) (slot (10 : Index).val),
     .mul (slot (4 : Index).val) (slot (13 : Index).val) (slot (3 : Index).val),
     .mul (slot (4 : Index).val) (slot (4 : Index).val) (slot (4 : Index).val),
     .mul (slot (5 : Index).val) (slot (13 : Index).val) (slot (13 : Index).val),
     .mul (slot (5 : Index).val) (slot (5 : Index).val) (slot (13 : Index).val),
     .mul (slot xo.val) (slot (5 : Index).val) (slot (3 : Index).val),
     .mul (slot (12 : Index).val) (slot xo.val) (slot (4 : Index).val)] := rfl

/-- `u`, `v`, `u³v` and `u⁵v³`, as `decodeUV_eval`. -/
theorem uvEnv_eval (xo yo : Fin 22) (h : (xo = 6 ∧ yo = 7) ∨ (xo = 8 ∧ yo = 9)) (e : Env) :
    let y := e yo
    let u := y * y - e 10
    let v := e 11 * (y * y) - e 10
    let t := u * u * u * v
    let e' := uvEnv yo xo e
    e' 13 = u ∧ e' 3 = v ∧ e' xo = t ∧ e' 12 = t * ((u * v) * (u * v)) ∧
      ∀ i : Fin 22, i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ xo → e' i = e i := by
  have hk : ∀ i : Fin 22, i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 12 → i ≠ 13 → i ≠ xo → uvEnv yo xo e i = e i :=
    fun i h3 h4 h5 h12 h13 hx => by
      simp only [uvEnv, mulS, subS, Fun.update_of_ne h3, Fun.update_of_ne h4, Fun.update_of_ne h5,
        Fun.update_of_ne h12, Fun.update_of_ne h13, Fun.update_of_ne hx]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, hk⟩
  · exact ⟨rfl, rfl, rfl, rfl, hk⟩

/-- **`u`, `v`, `u³v` and `u⁵v³`**, from `y` in slot `yo`, `d` in 11 and 1 (below the products'
bound) in 10. -/
theorem uvOps_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base)
    (h10 : Bnd Mb s.mem base (slot (10 : Index).val)) (xo yo : Index) (hxy : (xo = 6 ∧ yo = 7) ∨ (xo = 8 ∧ yo = 9)) :
    WP isa (opsK (decodeUVOps yo.val xo.val)) s fun t =>
      FKeep base s t ∧ BEnv t.mem base ∧ EV t.mem base = uvEnv yo xo (EV s.mem base) := by
  have hx3 : xo ≠ 3 := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hx5 : xo ≠ 5 := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  rw [decodeUVOps_eq]
  refine mulOpK hs hb 12 yo yo (Or.inl rfl) fun t1 k1 b1 m1 s1 e1 => ?_
  have hs1 := k1.scr hs
  refine subOpK (o := 13) (a := 12) (b := 10) hs1 b1 m1 (s1.bnd (by decide) h10) (by decide) (by decide)
    fun t2 k2 b2 s2 e2 => ?_
  have hs2 := k2.scr hs1
  refine mulOpK hs2 b2 4 11 12 (Or.inr (by decide)) fun t3 k3 b3 m3 s3 e3 => ?_
  have hs3 := k3.scr hs2
  refine subOpK (o := 3) (a := 4) (b := 10) hs3 b3 m3 (s3.bnd (by decide) (s2.bnd (by decide) (s1.bnd (by decide) h10)))
    (by decide) (by decide) fun t4 k4 b4 s4 e4 => ?_
  have hs4 := k4.scr hs3
  refine mulOpK hs4 b4 4 13 3 (Or.inr (by decide)) fun t5 k5 b5 _ s5 e5 => ?_
  have hs5 := k5.scr hs4
  refine mulOpK hs5 b5 4 4 4 (Or.inl rfl) fun t6 k6 b6 _ s6 e6 => ?_
  have hs6 := k6.scr hs5
  refine mulOpK hs6 b6 5 13 13 (Or.inl rfl) fun t7 k7 b7 _ s7 e7 => ?_
  have hs7 := k7.scr hs6
  refine mulOpK hs7 b7 5 5 13 (Or.inr (by decide)) fun t8 k8 b8 _ s8 e8 => ?_
  have hs8 := k8.scr hs7
  refine mulOpK hs8 b8 xo 5 3 (Or.inr hx3) fun t9 k9 b9 _ s9 e9 => ?_
  have hs9 := k9.scr hs8
  refine mulOpK hs9 b9 12 xo 4 (Or.inr (by decide)) fun t10 k10 b10 _ s10 e10 => ?_
  refine WP.block_nil ⟨k1.trans (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans (k8.trans
    (k9.trans k10)))))))), b10, ?_⟩
  exact e10.trans <| congrArg (mulS 12 xo 4) <| e9.trans <| congrArg (mulS xo 5 3) <| e8.trans <|
    congrArg (mulS 5 5 13) <| e7.trans <| congrArg (mulS 5 13 13) <| e6.trans <| congrArg (mulS 4 4 4) <|
    e5.trans <| congrArg (mulS 4 13 3) <| e4.trans <| congrArg (subS 3 4 10) <| e3.trans <|
    congrArg (mulS 4 11 12) <| e2.trans <| congrArg (subS 13 12 10) <| e1

/-- The slots after `decodeXOps xo`. -/
def xEnv (xo : Index) (e : Env) : Env := mulS 12 12 3 <| mulS 12 xo xo <| mulS xo xo 21 e

theorem decodeXOps_eq (xo : Index) : decodeXOps xo.val =
    [.mul (slot xo.val) (slot xo.val) (slot (21 : Index).val), .mul (slot (12 : Index).val) (slot xo.val) (slot xo.val),
     .mul (slot (12 : Index).val) (slot (12 : Index).val) (slot (3 : Index).val)] := rfl

/-- `x` and `v x²`, as `decodeXOps_eval`. -/
theorem xEnv_eval (xo : Fin 22) (h : xo = 6 ∨ xo = 8) (e : Env) :
    let x := e xo * e 21
    let e' := xEnv xo e
    e' xo = x ∧ e' 12 = e 3 * (x * x) ∧ e' 13 = e 13 ∧ ∀ i : Fin 22, i ≠ xo → i ≠ 12 → e' i = e i := by
  have hk : ∀ i : Fin 22, i ≠ xo → i ≠ 12 → xEnv xo e i = e i := fun i hx h12 => by
    simp only [xEnv, mulS, Fun.update_of_ne hx, Fun.update_of_ne h12]
  rcases h with rfl | rfl
  · exact ⟨rfl, Fin.mul_comm _ _, rfl, hk⟩
  · exact ⟨rfl, Fin.mul_comm _ _, rfl, hk⟩

/-- **`x` and `v x²`**, with `x` and `x² v` below the products' bound. -/
theorem xOps_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) (xo : Index)
    (hxo : xo = 6 ∨ xo = 8) :
    WP isa (opsK (decodeXOps xo.val)) s fun t =>
      FKeep base s t ∧ BEnv t.mem base ∧ Bnd Mb t.mem base (slot xo.val) ∧ Same base [xo, 12] s.mem t.mem ∧
      EV t.mem base = xEnv xo (EV s.mem base) := by
  have hx21 : xo ≠ 21 := by rcases hxo with rfl | rfl <;> decide
  have hx12 : xo ∉ ([12] : List Index) := by rcases hxo with rfl | rfl <;> decide
  rw [decodeXOps_eq]
  refine mulOpK hs hb xo xo 21 (Or.inr hx21) fun t1 k1 b1 m1 s1 e1 => ?_
  have hs1 := k1.scr hs
  refine mulOpK hs1 b1 12 xo xo (Or.inl rfl) fun t2 k2 b2 _ s2 e2 => ?_
  have hs2 := k2.scr hs1
  refine mulOpK hs2 b2 12 12 3 (Or.inr (by decide)) fun t3 k3 b3 _ s3 e3 => ?_
  refine WP.block_nil ⟨k1.trans (k2.trans k3), b3, s3.bnd hx12 (s2.bnd hx12 m1), ?_, ?_⟩
  · intro i hi j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    rw [s3 i (by simp [hi.2]) j hj, s2 i (by simp [hi.2]) j hj, s1 i (by simp [hi.1]) j hj]
  · exact e3.trans <| congrArg (mulS 12 12 3) <| e2.trans <| congrArg (mulS 12 xo xo) <| e1

end VG.Proof.Ed448.AArch64

end

end

/-!
# Ed448 verification's equation on AArch64: decoding's blocks

Untrusted: everything here is checked by Lean. What decoding writes
(`DFrame`), and its blocks around the register-resident field operations: `y`
read with the sign bit kept at `SIGN` and 1 written into slot 10 (`head_ok`),
the sign bit read back (`signLoad_ok`), and the check of `x = 0` for `x` below
`2^118` (`zeroSignF_ok`). The slots stay below the products' operand bound
(`BEnv`), which a check keeps (`bnd_check`).
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Proof.X448.AArch64 (Scr Keep Keeps off word limbs Outside Outside2 ofs workRegs FieldMem store_ok)
open VG.Proof.X448.AArch64.Weak (E IKeep)
open VG.Proof.X448.AArch64.Fast (BEnv Bnd FKeep)
open VG.Proof.Curve448.AArch64.Fast (Mb Ib)
open VG.Impl.X448.AArch64 (ld st slot X2 ACC)

/-! ## What decoding writes -/

/-- What decoding writes: the sign bit at `SIGN` (beyond the saved `x19` and `x20`), the slots,
the coefficients of the register-resident products and `CAN`. -/
def DFrame (base : Addr) (m m' : Mem) : Prop :=
  ∀ x, (ofs base x < 16 ∨ 2880 ≤ ofs base x) → (ofs base x < ACC ∨ ACC + 1152 ≤ ofs base x) →
    (ofs base x < CAN ∨ CAN + 128 ≤ ofs base x) → m' x = m x

theorem DFrame.trans {base : Addr} {m₁ m₂ m₃ : Mem} (h₁ : DFrame base m₁ m₂) (h₂ : DFrame base m₂ m₃) :
    DFrame base m₁ m₃ := fun x a b c => (h₂ x a b c).trans (h₁ x a b c)

theorem DFrame.of_outside2 {base : Addr} {m m' : Mem} {n : Nat} (hn : n ≤ 2816)
    (h : Outside2 base 64 n ACC 1152 m m') : DFrame base m m' := fun x a b _ => h x (by omega_arith) b

theorem DFrame.of_outside {base : Addr} {m m' : Mem} {o n : Nat} (h : Outside base o n m m')
    (ho : 16 ≤ o ∧ o + n ≤ 2880) : DFrame base m m' := fun x a _ _ => h x (by omega_arith)

theorem DFrame.whole {base : Addr} {m m' : Mem} (h : DFrame base m m') : Outside base 0 8192 m m' :=
  fun x hx => h x (by omega_arith) (by simp only [ACC]; omega_arith) (by simp only [CAN]; omega_arith)

theorem DFrame.word {base : Addr} {m m' : Mem} (h : DFrame base m m') {d : Nat}
    (h1 : d + 8 ≤ 16 ∨ 2880 ≤ d) (h2 : d + 8 ≤ ACC ∨ ACC + 1152 ≤ d) (h3 : d + 8 ≤ CAN ∨ CAN + 128 ≤ d)
    (hd : d + 8 ≤ 8192) : word m' base d = word m base d :=
  Mem.readW_congr fun i hi => h _ (by
      simp only [ofs]; rw [Offset.add_add, Mem.sub_ofNat_toNat base (by omega_arith)]; omega_arith)
    (by simp only [ofs]; rw [Offset.add_add, Mem.sub_ofNat_toNat base (by omega_arith)]; omega_arith)
    (by simp only [ofs]; rw [Offset.add_add, Mem.sub_ofNat_toNat base (by omega_arith)]; omega_arith)

theorem cframe_dframe {base : Addr} {m m' : Mem} (h : CFrame base m m') : DFrame base m m' :=
  fun x h1 h2 h3 => h x (by simp only [X2, slot] at *; omega_arith) h3 (by simp only [ACC] at *; omega_arith)

theorem fkeep_dframe {base : Addr} {s t : State} (h : FKeep base s t) : DFrame base s.mem t.mem :=
  DFrame.of_outside2 (Nat.le_refl _) h.mem

/-! ## Bounds -/

theorem weakB_ib {m : Mem} {base : Addr} {o : Nat} (h : VG.Proof.Curve448.AArch64.Bounded m base o) :
    Bnd Ib m base o := fun i hi => Nat.lt_trans (h i hi) (by decide)

theorem benv_of_weak {m : Mem} {base : Addr} (h : VG.Proof.X448.AArch64.Weak.BoundedEnv m base) : BEnv m base :=
  fun i => weakB_ib (h i)

/-- `BEnv` after a check: the slots but `X2` are unchanged, and `X2` holds 28-bit limbs. -/
theorem bnd_check {base : Addr} {m m' : Mem} (hb : BEnv m base) (h : CFrame base m m')
    (h2 : VG.Proof.X448.AArch64.Bounded m' base X2) : BEnv m' base := by
  intro i j hj
  by_cases hi : i = 1
  · subst hi; exact weakB_ib (bounded_of_legacy h2) j hj
  · rw [show limbs m' base (slot i.val) j = _ from h.limbs hi (by omega_arith)]
    exact hb i j hj

theorem lt63 {m : Mem} {base : Addr} (hb : BEnv m base) (i : Fin 22) :
    ∀ j < 8, limbs m base (slot i.val) j < 2 ^ 63 := fun j hj => Nat.lt_trans (hb i j hj) (by decide)

/-! ## The blocks -/

/-- `y`, its checks and the sign bit (kept at `SIGN`), and 1 in slot 10. -/
theorem head_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) {rp : Reg}
    {p : Addr} (hp : s.gpr rp = p) (hrp : rp = .x0 ∨ rp = .x1) (yo : Fin 22) (hy10 : yo ≠ 10)
    (hr : ∀ j < 50, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 j) 8)
    (hfar : ∀ j < 57, 8192 ≤ ofs base (p + BitVec.ofNat 64 j)) :
    WP isa (.block (decodeY rp yo.val ++ [st .x17 SIGN] ++ Impl.X448.AArch64.Base.constSlot (slot 10) 1)) s
      fun t =>
      E t.mem base yo = VG.Proof.X448.toFe (Spec.Ed448.decodeLE (Spec.Ed448.bytesAt s.mem p 56)) ∧
      word t.mem base SIGN = BitVec.ofNat 64 ((s.mem (p + BitVec.ofNat 64 56)).toNat / 128) ∧
      (∃ c : BitVec 64, (c = 0 ↔ (s.mem (p + BitVec.ofNat 64 56)).toNat % 128 = 0 ∧
          Spec.Ed448.decodeLE (Spec.Ed448.bytesAt s.mem p 56) < Spec.X448.P) ∧
        t.gpr .x20 = s.gpr .x20 ||| c) ∧
      (∀ i : Fin 22, i ≠ yo → i ≠ 10 → E t.mem base i = E s.mem base i) ∧ E t.mem base 10 = 1 ∧
      BEnv t.mem base ∧ Bnd Mb t.mem base (slot (10 : Fin 22).val) ∧
      Keeps [.x4, .x5, .x6, .x7, .x17, .x20] s t ∧ DFrame base s.mem t.mem := by
  have hy := yo.isLt
  have hsep : slot yo.val + 128 ≤ slot 10 ∨ slot 10 + 128 ≤ slot yo.val := by
    have := VG.Proof.X448.AArch64.Weak.slot_sep hy10; simpa using this
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (decodeY_ok hs hp hrp yo hr hfar) fun a ⟨ya, sa, ca, ea, ba, ka, oa⟩ => ?_
  have hsa := hs.of_keeps ka (by decide)
  rw [show ([st .x17 SIGN] ++ Impl.X448.AArch64.Base.constSlot (slot 10) 1 : List Instr) =
    [st .x17 SIGN] ++ Impl.X448.AArch64.Base.constSlot (slot 10) 1 from rfl, WP.block_append_iff]
  refine WP.mono (store_ok hsa (d := SIGN) (by decide) (by decide) .x17) fun b ⟨mb, kb⟩ => ?_
  have hsb := hsa.of_keeps kb (by decide)
  have ob : Outside base SIGN 8 a.mem b.mem := by
    rw [mb]; exact VG.Proof.X448.AArch64.writeW_outside _ _ _ (by decide)
  refine WP.mono (VG.Proof.X448.AArch64.Base.constSlot_ok hsb (o := slot 10) (by decide) (by decide) 1)
    fun t ⟨wt, ot, kt⟩ => ?_
  -- Slots other than 10 keep their limbs from `a`.
  have lab : ∀ i : Fin 22, i ≠ 10 → ∀ j < 8, limbs t.mem base (slot i.val) j = limbs a.mem base (slot i.val) j :=
    fun i hi j hj => by
      have := i.isLt
      have hs10 : slot i.val + 128 ≤ slot 10 ∨ slot 10 + 64 ≤ slot i.val := by
        have := VG.Proof.X448.AArch64.Weak.slot_sep hi; simp only [slot] at *; omega_arith
      rw [ot.limbs hs10 (by simp only [slot]; omega_arith) (by omega_arith),
        ob.limbs (Or.inr (by simp only [SIGN, slot]; omega_arith)) (by simp only [slot]; omega_arith) (by omega_arith)]
  have Eab : ∀ i : Fin 22, i ≠ 10 → E t.mem base i = E a.mem base i := fun i hi =>
    congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr (lab i hi))
  have w10 : ∀ j < 8, limbs t.mem base (slot 10) j < 2 ^ 56 := fun j hj => by
    change (word t.mem base (slot 10 + 8 * j)).toNat < _
    rw [wt j hj]; exact VG.Proof.X448.AArch64.Base.limb_lt _ _
  refine ⟨by rw [Eab yo hy10]; exact ya, ?_, ?_, fun i hi h10 => by rw [Eab i h10, ea i hi], ?_, ?_,
    fun j hj => Nat.lt_trans (w10 j hj) (by decide), ?_, ?_⟩
  · rw [ot.word (Or.inl (by simp only [SIGN, slot]; omega_arith)) (by decide), mb,
      VG.Proof.X448.AArch64.word_write_aligned _ _ (by decide) (by decide) (by decide) (by decide), ite_eq_left rfl]
    exact sa
  · obtain ⟨c, hc, h20⟩ := ca
    exact ⟨c, hc, by rw [kt.1 _ (by decide), kb.1 _ (by simp), h20]⟩
  · exact VG.Proof.X448.AArch64.Base.F_of_words wt
  · intro i j hj
    by_cases h10 : i = 10
    · subst h10; exact Nat.lt_trans (w10 j hj) (by decide)
    · rw [lab i h10 j hj]
      by_cases hiy : i = yo
      · subst hiy; exact Nat.lt_trans (ba j hj) (by decide)
      · rw [oa.limbs (by have := VG.Proof.X448.AArch64.Weak.slot_sep hiy; have := i.isLt; simp only [slot] at *; omega_arith)
          (by have := i.isLt; simp only [slot]; omega_arith) (by omega_arith)]
        exact hb i j hj
  · exact (ka.trans (kb.mono (by simp))).trans (kt.mono (by decide))
  · exact ((DFrame.of_outside oa (by simp only [slot]; omega_arith)).trans
      (fun x h1 _ _ => ob x (by simp only [SIGN]; omega_arith))).trans
      (DFrame.of_outside ot (by simp only [slot]; omega_arith))

/-- The sign bit read back into `x17`. -/
theorem signLoad_ok {s : State} {base : Addr} (hs : Scr s base) :
    WP isa (.block [ld .x17 SIGN]) s fun t =>
      t.gpr .x17 = word s.mem base SIGN ∧ t.mem = s.mem ∧ Keeps [.x17] s t := by
  have hr := hs.read (d := 16) (n := 8) (by decide)
  show WP isa (.block [ld .x17 16]) s fun t => t.gpr .x17 = word s.mem base 16 ∧ t.mem = s.mem ∧ Keeps [.x17] s t
  apply WP.of_runBlock
  simp only [ld, runBlock_cons, runStep_some, runBlock_nil, exec, addr, Size.bytes, State.load, Nat.reduceMod,
    Nat.reduceLT, Nat.reduceMul, and_self, BitVec.setWidth_eq, hs.x3, hr, RegUpd.gpr_write, RegUpd.mem_write,
    ite_true, Option.map_some, Option.bind_some, VG.Proof.X448.AArch64.read8_eq, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, (fun r hr => ?_), rfl, rfl⟩
  simp only [List.mem_singleton] at hr
  simp only [RegUpd.gpr_write, hr, ite_false]

/-- `zeroSign xo`, for `x` below `2^118`: `x20 |= c`, `c = 0` exactly when `x ≠ 0` or the sign bit is 0,
and the parity of `x` in `X2`'s first limb. -/
theorem zeroSignF_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) (xo : Fin 22)
    (hxo : xo ≠ 1) {sb : Nat} (hsb : sb < 2) (hw : word s.mem base SIGN = BitVec.ofNat 64 sb) :
    WP isa (zeroSign xo.val) s fun t =>
      (∃ c : BitVec 64, (c = 0 ↔ ¬ (E s.mem base xo = 0 ∧ sb = 1)) ∧ t.gpr .x20 = s.gpr .x20 ||| c) ∧
      VG.Proof.X448.AArch64.limbs t.mem base X2 0 % 2 = (E s.mem base xo).val % 2 ∧
      t.gpr .x17 = BitVec.ofNat 64 sb ∧ CKeep base s t ∧ BEnv t.mem base := by
  rw [zeroSign, WP.seq_iff]
  refine WP.mono (canonF_ok hs xo hxo (lt63 hb xo)) fun u' ⟨bu', fu', mu', ku'⟩ => ?_
  have hsu' := hs.of_keeps ku' (by decide)
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (signLoad_ok hsu') fun u ⟨u17, um, uk⟩ => ?_
  have hsu := hsu'.of_keeps uk (by decide)
  have ku : Keeps VG.Proof.X448.AArch64.Fast.reduceRegs s u := ku'.trans (uk.mono (by decide))
  have bu : VG.Proof.X448.AArch64.Bounded u.mem base X2 := by rw [um]; exact bu'
  have fu : VG.Proof.X448.AArch64.fe u.mem base X2 = (E s.mem base xo).val := by rw [um]; exact fu'
  have mu : VG.Proof.X448.AArch64.FieldMem base X2 s.mem u.mem := by rw [um]; exact mu'
  have h17 : u.gpr .x17 = BitVec.ofNat 64 sb := by
    rw [u17, (CFrame.of_field mu').word (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (by decide)]
    exact hw
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (orWords_ok hsu) fun v ⟨v5, vm, vk⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (isZero_ok v) fun w ⟨w5, wm, wk⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (and17_ok w) fun x ⟨x5, xm, xk⟩ => ?_
  refine WP.mono (orBad_ok x) fun t ⟨t20, tm, tk⟩ => ?_
  have tmem : t.mem = u.mem := by rw [tm, xm, wm, vm]
  have x17 : w.gpr .x17 = BitVec.ofNat 64 sb := by
    rw [wk.1 _ (by decide), vk.1 _ (by decide)]; exact h17
  have hz : v.gpr .x5 = 0 ↔ E s.mem base xo = 0 := by
    rw [v5]
    constructor
    · intro h
      apply Fin.ext
      rw [← fu, Fin.val_zero]
      exact valN_zero_iff.mpr fun j hj => by
        have := congrArg BitVec.toNat (h j hj)
        exact this
    · intro h j hj
      have h0 : VG.Proof.X448.AArch64.fe u.mem base X2 = 0 := by rw [fu, h, Fin.val_zero]
      apply BitVec.eq_of_toNat_eq
      exact valN_zero_iff.mp h0 j hj
  refine ⟨⟨x.gpr .x5, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [x5, w5, x17]
    have := zeroSign_val (decide (v.gpr .x5 = 0)) hsb
    simp only [decide_eq_true_eq] at this
    rw [this, hz]
  · rw [t20, xk.1 _ (by decide), wk.1 _ (by decide), vk.1 _ (by decide), ku.1 _ (by decide)]
  · rw [tmem, ← fu]
    exact (valN_mod_two _).symm
  · rw [tk.1 _ (by decide), xk.1 _ (by decide)]; exact x17
  · refine CKeep.of_keeps (rs := [.x4, .x5, .x6, .x7, .x20] ++ VG.Proof.X448.AArch64.Fast.reduceRegs)
      ((ku.mono (by decide)).trans ((((vk.mono (by decide)).trans (wk.mono (by decide))).trans
        (xk.mono (by decide))).trans (tk.mono (by decide)))) (by decide) ?_
    rw [tmem]; exact CFrame.of_field mu
  · rw [tmem]
    exact bnd_check hb (CFrame.of_field mu) bu

end VG.Proof.Ed448.AArch64

end

/-! ### `Ed448.AArch64.VerifyStages`, which only this module used -/

section

/-! ### `Ed448.AArch64.VerifyDecode`, which only this module used -/

section

/-!
# Ed448 verification's equation on AArch64: decoding a point

Untrusted: everything here is checked by Lean. `decode rp xo yo`: the 57
bytes at `rp` decoded into slots `xo` and `yo` (`decode_ok`), with the
register-resident arithmetic: `x20 |= c`, `c = 0` exactly when they decode,
given that `recoverX` is `recoverRef` (`RecoverOk`), and then the slots hold
the point; every slot stays below the products' operand bound.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448 VG.Impl.Ed448.AArch64
open VG.Proof.X448.AArch64 (Scr Keeps off word limbs Outside Outside2 ofs workRegs FieldMem)
open VG.Proof.X448.AArch64.Weak (E opSwap)
open VG.Proof.X448.AArch64.Fast (BEnv Bnd FKeep Same fclob cswapE subOp)
open VG.Proof.Curve448.AArch64 (mask)
open VG.Proof.Curve448.AArch64.Fast (Mb)
open VG.Impl.X448.AArch64 (ld st slot X2 ACC)

/-- The registers decoding may change. -/
def decClob : List Reg := .x30 :: .x17 :: .x20 :: (workRegs ++ fclob)

theorem bytesAt57_take (m : Mem) (p : Addr) :
    (Spec.Ed448.bytesAt m p 57).take 56 = Spec.Ed448.bytesAt m p 56 := by
  simp only [Spec.Ed448.bytesAt, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  rw [List.take_left' (by simp)]

theorem bytesAt57_getD (m : Mem) (p : Addr) :
    (Spec.Ed448.bytesAt m p 57).getD 56 0 = m (p + BitVec.ofNat 64 56) := by
  simp [Spec.Ed448.bytesAt, List.getD_eq_getElem?_getD]

theorem bytesAt57_len (m : Mem) (p : Addr) : (Spec.Ed448.bytesAt m p 57).length = 57 := by
  simp [Spec.Ed448.bytesAt]

theorem decode_ok (hR : RecoverOk) {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base)
    {rp : Reg} {p : Addr} (hp : s.gpr rp = p) (hrp : rp = .x0 ∨ rp = .x1) (xo yo : Fin 22)
    (hxy : (xo = 6 ∧ yo = 7) ∨ (xo = 8 ∧ yo = 9)) (h11 : E s.mem base 11 = Spec.Ed448.d)
    (hr : ∀ j < 50, InRegions (s.rd ++ s.wr) (p + BitVec.ofNat 64 j) 8)
    (hfar : ∀ j < 57, 8192 ≤ ofs base (p + BitVec.ofNat 64 j)) :
    WP isa (decode rp xo.val yo.val) s fun t =>
      (∃ c : BitVec 64, (c = 0 ↔ (Spec.Ed448.decodePoint (Spec.Ed448.bytesAt s.mem p 57)).isSome) ∧
        t.gpr .x20 = s.gpr .x20 ||| c) ∧
      (∀ pt, Spec.Ed448.decodePoint (Spec.Ed448.bytesAt s.mem p 57) = some pt →
        E t.mem base xo = pt.X ∧ E t.mem base yo = pt.Y ∧ pt.Z = 1) ∧
      (∀ i : Fin 22, i.val < 12 → i ≠ 1 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 10 → i ≠ xo → i ≠ yo →
        E t.mem base i = E s.mem base i) ∧ E t.mem base 10 = 1 ∧
      BEnv t.mem base ∧ Keeps decClob s t ∧ DFrame base s.mem t.mem := by
  obtain hxo1 : xo ≠ 1 := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain hxo12 : xo ≠ 12 := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain hxo13 : xo ≠ 13 := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain hyx : yo ≠ xo := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain hy10 : yo ≠ 10 := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  obtain hxlt : xo.val < 14 := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain hylt : yo.val < 14 := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  obtain hxo : xo = 6 ∨ xo = 8 := by rcases hxy with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  rw [decode]
  -- `y`, its checks, the sign bit, and 1 in slot 10.
  refine WP.seq (WP.mono (head_ok hs hb hp hrp yo hy10 hr hfar)
    fun s1 ⟨y1, sg1, ⟨c1, hc1, b1⟩, e1, one1, bd1, m10, k1, d1⟩ => ?_)
  obtain hs1 : Scr s1 base := hs.of_keeps k1 (by decide)
  -- `u`, `v`, `u³v` and `u⁵v³`.
  refine WP.seq (WP.mono (uvOps_ok hs1 bd1 m10 xo yo hxy) fun s2 ⟨k2, bd2, e2⟩ => ?_)
  obtain hs2 := k2.scr hs1
  -- The root.
  refine WP.seq (WP.mono (Point56.powCall_ok hs2 bd2) fun s3 ⟨k3, bd3, e3, _⟩ => ?_)
  obtain hs3 := k3.scr hs2
  -- `x` and `v x²`.
  refine WP.seq (WP.mono (xOps_ok hs3 bd3 xo hxo) fun s4 ⟨k4, bd4, mx4, sm4, e4⟩ => ?_)
  obtain hs4 := k4.scr hs3
  -- The comparison of `v x²` with `u`, and zero in slot 13.
  refine WP.seq (WP.mono (eqSlotsF_ok hs4 12 13 (lt63 bd4 12) (lt63 bd4 13) (by decide) (by decide))
    fun s5 ⟨⟨c2, hc2, b5⟩, k5, x25⟩ => ?_)
  obtain hs5 := k5.scr hs4
  obtain bd5 : BEnv s5.mem base := bnd_check bd4 k5.mem x25
  refine WP.seq (WP.mono (VG.Proof.X448.AArch64.Base.constSlot_ok hs5 (o := slot 13) (by decide) (by decide) 0)
    fun s6 ⟨w6, o6, k6⟩ => ?_)
  obtain hs6 : Scr s6 base := hs5.of_keeps k6 (by decide)
  obtain z13 : ∀ j < 8, limbs s6.mem base (slot (13 : Fin 22).val) j < 2 ^ 56 := fun j hj => by
    change (word s6.mem base (slot 13 + 8 * j)).toNat < _
    rw [w6 j hj]; exact VG.Proof.X448.AArch64.Base.limb_lt _ _
  obtain l56 : ∀ i : Fin 22, i ≠ 13 → ∀ j < 8, limbs s6.mem base (slot i.val) j = limbs s5.mem base (slot i.val) j := by
    intro i hi j hj
    obtain h1 := VG.Proof.X448.AArch64.Weak.slot_sep hi
    have h2 := i.isLt
    exact o6.limbs (by simp only [slot] at *; omega_arith) (by simp only [slot]; omega_arith) (by omega_arith)
  obtain E56 : ∀ i : Fin 22, i ≠ 13 → E s6.mem base i = E s5.mem base i := fun i hi =>
    congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr (l56 i hi))
  obtain bd6 : BEnv s6.mem base := fun i j hj => by
    by_cases h : i = 13
    · subst h; exact Nat.lt_trans (z13 j hj) (by decide)
    · rw [l56 i h j hj]; exact bd5 i j hj
  obtain mx6 : Bnd Mb s6.mem base (slot xo.val) := fun j hj => by
    rw [l56 xo hxo13 j hj, k5.mem.limbs hxo1 (by omega_arith)]; exact mx4 j hj
  -- `0 - x` into slot 12.
  refine WP.seq (subOp (o := 12) (a := 13) (b := xo) hs6 bd6 (fun j hj => Nat.lt_trans (z13 j hj) (by decide)) mx6
    (by decide) (Ne.symm hxo12) fun s7 k7 bd7 sm7 e7 => WP.block_nil ?_)
  obtain hs7 := k7.scr hs6
  -- The sign bit, the check of `x = 0`, the mask, and the swap.
  obtain hsb : (s.mem (p + BitVec.ofNat 64 56)).toNat / 128 < 2 := by
    have := (s.mem (p + BitVec.ofNat 64 56)).isLt; omega_arith
  obtain sgn : word s7.mem base SIGN = BitVec.ofNat 64 ((s.mem (p + BitVec.ofNat 64 56)).toNat / 128) := by
    rw [← sg1,
      k7.mem.word (Or.inl (by simp only [SIGN]; omega_arith)) (Or.inl (by simp only [SIGN, ACC]; omega_arith)) (by decide),
      o6.word (Or.inl (by simp only [SIGN, slot]; omega_arith)) (by decide),
      k5.mem.word (Or.inl (by simp only [SIGN, X2, slot]; omega_arith)) (Or.inl (by simp only [SIGN, CAN]; omega_arith))
        (Or.inl (by simp only [SIGN, ACC]; omega_arith)) (by decide),
      k4.mem.word (Or.inl (by simp only [SIGN]; omega_arith)) (Or.inl (by simp only [SIGN, ACC]; omega_arith)) (by decide),
      k3.mem.word (Or.inl (by simp only [SIGN]; omega_arith)) (Or.inl (by simp only [SIGN, ACC]; omega_arith)) (by decide),
      k2.mem.word (Or.inl (by simp only [SIGN]; omega_arith)) (Or.inl (by simp only [SIGN, ACC]; omega_arith)) (by decide)]
  rw [WP.seq_iff]
  refine WP.mono (zeroSignF_ok hs7 bd7 xo hxo1 hsb sgn) fun s9 ⟨⟨c3, hc3, b9⟩, lo9, sgn9, k9, bd9⟩ => ?_
  obtain hs9 := k9.scr hs7
  rw [WP.block_append_iff]
  refine WP.mono (negMask_ok hs9 hsb sgn9) fun s10 ⟨m10', mm10, k10⟩ => ?_
  obtain hs10 : Scr s10 base := hs9.of_keeps k10 (by decide)
  rw [negSwap, WP.block_append_iff]
  refine WP.mono (mov6_ok s10) fun s11 ⟨x6, mm11, k11⟩ => ?_
  obtain hs11 : Scr s11 base := hs10.of_keeps k11 (by decide)
  obtain bd11 : BEnv s11.mem base := by rw [mm11, mm10]; exact bd9
  refine WP.mono (cswapE hs11 bd11 xo 12 hxo12 (sw := decide (VG.Proof.X448.AArch64.limbs s9.mem base X2 0 % 2 ^^^
    (s.mem (p + BitVec.ofNat 64 56)).toNat / 128 = 1)) (by rw [x6, m10']; rfl)) fun t ⟨kt, bdt, _, _, _, _, et⟩ => ?_
  -- The values.
  have e1' : ∀ i : Fin 22, i ≠ yo → i ≠ 10 → E s1.mem base i = E s.mem base i := e1
  obtain h11' : E s1.mem base 11 = Spec.Ed448.d := by
    rw [e1' 11 (by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) (by decide), h11]
  obtain ⟨u2, vv2, t2, w2, k2'⟩ := uvEnv_eval xo yo hxy (E s1.mem base)
  simp only [one1, h11', y1] at u2 vv2 t2 w2
  simp only [← e2] at u2 vv2 t2 w2 k2'
  generalize hY : VG.Proof.X448.toFe (Spec.Ed448.decodeLE (Spec.Ed448.bytesAt s.mem p 56)) = Y at *
  obtain r21 : E s3.mem base 21 = rootPow (E s2.mem base 12) := by rw [e3, rootEnv_eval]
  obtain r3k : ∀ i : Fin 22, i.val < 14 → E s3.mem base i = E s2.mem base i := fun i hi => by
    rw [e3, rootEnv_keep _ _ hi]
  obtain ⟨x4, x12, x13, k4'⟩ := xEnv_eval xo hxo (E s3.mem base)
  rw [← e4] at x4 x12 x13 k4'
  rw [r3k xo hxlt, t2, r21, w2] at x4 x12
  rw [r3k 3 (by decide), vv2] at x12
  rw [x13, r3k 13 (by decide), u2] at hc2
  rw [x12] at hc2
  generalize hu : Y * Y - 1 = u at *
  generalize hv : Spec.Ed448.d * (Y * Y) - 1 = v at *
  generalize ht : u * u * u * v = tt at *
  generalize hx : tt * rootPow (tt * ((u * v) * (u * v))) = x at *
  -- From `s4` to `s9`, the slots but 12, 13 and `X2` keep their values.
  obtain E79 : ∀ i : Fin 22, i ≠ 1 → i ≠ 12 → i ≠ 13 → E s9.mem base i = E s4.mem base i := fun i h1 h12 h13 => by
    rw [k9.mem.E h1, sm7.env (by simp [h12]), E56 i h13, k5.mem.E h1]
  obtain x8 : E s7.mem base xo = x := by
    rw [sm7.env (by simp [hxo12]), E56 xo hxo13, k5.mem.E hxo1, x4]
  rw [x8] at hc3 lo9
  obtain n12 : E s9.mem base 12 = 0 - x := by
    obtain h0 : E s6.mem base 13 = 0 := VG.Proof.X448.AArch64.Base.F_of_words w6
    rw [k9.mem.E (by decide), e7, Fun.update_self, h0, E56 xo hxo13, k5.mem.E hxo1, x4]
  obtain hD := Proof.Ed448.decodePoint_impl hR (Spec.Ed448.bytesAt s.mem p 57) (bytesAt57_len _ _)
    (Spec.Ed448.decodeLE (Spec.Ed448.bytesAt s.mem p 56)) ((s.mem (p + BitVec.ofNat 64 56)).toNat)
    (by rw [bytesAt57_take]) (by rw [bytesAt57_getD]) Y u v tt x hY hu hv ht hx
  obtain s11x : E s11.mem base = E s9.mem base := by rw [mm11, mm10]
  -- The final `x`.
  obtain xt : E t.mem base xo =
      if (x.val % 2 == 1) == ((s.mem (p + BitVec.ofNat 64 56)).toNat / 128 == 1) then x else (x - x) - x := by
    rw [et, VG.Proof.X448.AArch64.opSwap, Fun.update_of_ne hxo12, Fun.update_self, s11x, n12,
      E79 xo hxo1 hxo12 hxo13, x4, sub_self]
    have hlo : VG.Proof.X448.AArch64.limbs s9.mem base X2 0 % 2 = x.val % 2 := lo9
    rw [hlo]
    obtain hx2 : x.val % 2 < 2 := Nat.mod_lt _ (by decide)
    generalize x.val % 2 = a at hx2 ⊢
    generalize (s.mem (p + BitVec.ofNat 64 56)).toNat / 128 = sb at hsb ⊢
    rcases (by omega_arith : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega_arith : sb = 0 ∨ sb = 1) with rfl | rfl <;>
      rfl
  -- What the rest keeps.
  obtain keepE : ∀ i : Fin 22, i ≠ 1 → i ≠ xo → i ≠ 12 → i ≠ 13 → E t.mem base i = E s4.mem base i := by
    intro i h1 hx h12 h13
    rw [et, VG.Proof.X448.AArch64.opSwap, Fun.update_of_ne h12, Fun.update_of_ne hx, s11x, E79 i h1 h12 h13]
  obtain kY : E t.mem base yo = Y := by
    obtain hy1 : yo ≠ 1 := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    obtain hy12 : yo ≠ 12 := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    obtain hy13 : yo ≠ 13 := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    rw [keepE yo hy1 hyx hy12 hy13, k4' yo hyx hy12, r3k yo hylt,
      k2' yo (by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) (by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
        (by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) hy12 hy13 hyx, y1]
  obtain kk : ∀ i : Fin 22, i.val < 12 → i ≠ 1 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ xo → E t.mem base i = E s1.mem base i := by
    intro i hi h1 h3 h4 h5 hix
    obtain h12 : i ≠ 12 := fun h => by rw [h] at hi; exact absurd hi (by decide)
    obtain h13 : i ≠ 13 := fun h => by rw [h] at hi; exact absurd hi (by decide)
    rw [keepE i h1 hix h12 h13, k4' i hix h12, r3k i (by omega_arith), k2' i h3 h4 h5 h12 h13 hix]
  refine ⟨⟨c1 ||| c2 ||| c3, ?_, ?_⟩, fun pt hpt => ?_, fun i hi h1 h3 h4 h5 h10 hix hiy => ?_, ?_, bdt, ?_, ?_⟩
  · rw [or_eq_zero64, or_eq_zero64, hc1, hc2, hc3, hD]
    by_cases hall : ((s.mem (p + BitVec.ofNat 64 56)).toNat % 128 = 0 ∧
        Spec.Ed448.decodeLE (Spec.Ed448.bytesAt s.mem p 56) < Spec.X448.P) ∧ v * (x * x) = u ∧
        ¬ (x = 0 ∧ (s.mem (p + BitVec.ofNat 64 56)).toNat / 128 = 1)
    · rw [ite_eq_left hall]
      exact ⟨fun _ => rfl, fun _ => ⟨⟨hall.1, hall.2.1⟩, hall.2.2⟩⟩
    · rw [ite_eq_right hall]
      exact ⟨fun h => absurd ⟨h.1.1, h.1.2, h.2⟩ hall, fun h => absurd h (by simp)⟩
  · rw [kt.regs.1 _ (by decide), k11.1 _ (by decide), k10.1 _ (by decide), b9,
      k7.regs.1 _ (by decide), k6.1 _ (by decide), b5, k4.regs.1 _ (by decide), k3.regs.1 _ (by decide),
      k2.regs.1 _ (by decide), b1]
    simp only [BitVec.or_assoc]
  · rw [hD] at hpt
    by_cases hall : ((s.mem (p + BitVec.ofNat 64 56)).toNat % 128 = 0 ∧
        Spec.Ed448.decodeLE (Spec.Ed448.bytesAt s.mem p 56) < Spec.X448.P) ∧ v * (x * x) = u ∧
        ¬ (x = 0 ∧ (s.mem (p + BitVec.ofNat 64 56)).toNat / 128 = 1)
    · rw [ite_eq_left hall] at hpt
      cases hpt
      exact ⟨xt, kY, rfl⟩
    · rw [ite_eq_right hall] at hpt
      cases hpt
  · rw [kk i hi h1 h3 h4 h5 hix, e1' i hiy h10]
  · rw [kk 10 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide), one1]
  · exact (((((((((k1.mono (by decide)).trans (k2.regs.mono (by decide))).trans (k3.regs.mono (by decide))).trans
      (k4.regs.mono (by decide))).trans (k5.regs.mono (by decide))).trans (k6.mono (by decide))).trans
      (k7.regs.mono (by decide))).trans (k9.regs.mono (by decide))).trans
      ((k10.mono (by decide)).trans (k11.mono (by decide)))).trans (kt.regs.mono (by decide))
  · have d6 : DFrame base s5.mem s6.mem := DFrame.of_outside o6 (by simp only [slot]; omega_arith)
    obtain d11 : DFrame base s9.mem s11.mem := by rw [mm11, mm10]; exact fun _ _ _ _ => rfl
    exact (((((((d1.trans (fkeep_dframe k2)).trans (DFrame.of_outside2 (Nat.le_refl _) k3.mem)).trans (fkeep_dframe k4)).trans
      (cframe_dframe k5.mem)).trans d6).trans (fkeep_dframe k7)).trans
      ((cframe_dframe k9.mem).trans d11)).trans (fkeep_dframe kt)

end VG.Proof.Ed448.AArch64

end

end

/-!
# Ed448 verification's equation on AArch64: decoding `A`

Untrusted: everything here is checked by Lean. `negA_ok`: after `A` is
decoded into slots 8 and 9, `-A` into slots 6 and 7. `decodes_ok`: `A` and `R`
decoded by one copy of `decode`, its loop's two passes, `-A` into slots 6, 7
and 10 and `R` into 8, 9 and 10. Each check ORs into `x20` a word that is 0
exactly when it passes.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448 VG.Impl.Ed448.AArch64
open VG.Proof.X448.AArch64 (Scr Keep Keeps off word limbs Outside Outside2 ofs workRegs)
open VG.Proof.X448.AArch64.Weak (E opCopy)
open VG.Proof.X448.AArch64.Fast (BEnv Bnd FKeep mulOp subOp copyE)
open VG.Proof.Curve448.AArch64.Fast (Mb)
open VG.Impl.X448.AArch64 (slot BITS ACC)

/-- Bytes far from the working space, after writes only to it. -/
theorem far_bytes {base p : Addr} {n : Nat} {m m' : Mem} (h : Outside base 0 8192 m m')
    (hf : ∀ i < n, 8192 ≤ ofs base (p + BitVec.ofNat 64 i)) :
    Spec.Ed448.bytesAt m' p n = Spec.Ed448.bytesAt m p n := by
  simp only [Spec.Ed448.bytesAt]
  exact List.map_congr_left fun i hi => h _ (Or.inr (hf i (List.mem_range.mp hi)))

/-- `x0 := x1`. -/
theorem mov01_ok (s : State) :
    WP isa (.block [.addImm .x .x0 .x1 0]) s fun t => t.gpr .x0 = s.gpr .x1 ∧ t.mem = s.mem ∧ Keeps [.x0] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    show (0 : Nat) < 4096 from by decide, ite_true, RegUpd.gpr_write_self, BitVec.setWidth_eq,
    BitVec.add_zero, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, rfl, fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl⟩

/-- `x0 := x1`, `x1 := x3`. -/
theorem mov013_ok (s : State) :
    WP isa (.block [.addImm .x .x0 .x1 0, .addImm .x .x1 .x3 0, .sub .x .x19 .x0 .x3]) s fun t =>
      t.gpr .x0 = s.gpr .x1 ∧ t.gpr .x1 = s.gpr .x3 ∧ t.gpr .x19 = s.gpr .x1 - s.gpr .x3 ∧
      t.mem = s.mem ∧ Keeps [.x0, .x1, .x19] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    show (0 : Nat) < 4096 from by decide, ite_true, RegUpd.gpr_write_self, BitVec.setWidth_eq,
    BitVec.add_zero, Option.some.injEq, exists_eq_left', RegUpd.gpr_write_of_ne _ _ _ (by decide : Reg.x3 ≠ .x0),
    RegUpd.gpr_write_of_ne _ _ _ (by decide : Reg.x0 ≠ .x1), RegUpd.gpr_write_of_ne _ _ _ (by decide : Reg.x0 ≠ .x19),
    RegUpd.gpr_write_of_ne _ _ _ (by decide : Reg.x1 ≠ .x19),
    RegUpd.gpr_write_of_ne _ _ _ (by decide : Reg.x3 ≠ .x1)]
  refine ⟨trivial, trivial, trivial, rfl, fun r hr => ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [RegUpd.gpr_write_of_ne _ _ _ hr.2.2, RegUpd.gpr_write_of_ne _ _ _ hr.2.1,
    RegUpd.gpr_write_of_ne _ _ _ hr.1]

/-- After `A` is decoded into slots 8–9 (with 1 in slot 10): `-A` into slots 6 and 7, `x` (a
product by 1, below the products' bound) subtracted from zero in slot 13, `x0 := x1` and
`x1 := x3`. -/
theorem negA_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) (h10 : E s.mem base 10 = 1)
    (h19 : s.gpr .x19 = s.gpr .x1 - s.gpr .x3) :
    WP isa negA s fun t =>
      E t.mem base 6 = 0 - E s.mem base 8 ∧ E t.mem base 7 = E s.mem base 9 ∧
      (∀ i : Fin 22, i ≠ 6 → i ≠ 7 → i ≠ 12 → i ≠ 13 → E t.mem base i = E s.mem base i) ∧
      t.gpr .x0 = s.gpr .x1 ∧ t.gpr .x1 = s.gpr .x3 ∧ Scr t base ∧ BEnv t.mem base ∧
      Keeps (.x1 :: VG.Proof.X448.AArch64.Fast.fclob) s t ∧ DFrame base s.mem t.mem := by
  unfold negA
  refine WP.seq (VG.Proof.Ed448.AArch64.Point56.mulOpK (rest := [.copy (slot 7) (slot 9)]) hs hb 6 8 10
    (Or.inr (by decide))
    fun s2 k2 b2 m2 sm2 e2 => ?_)
  obtain hs2 := k2.scr hs
  refine WP.seq (WP.mono (copyE hs2 b2 7 9) fun s2b ⟨k2b, b2b, _, sm2b, e2b⟩ => WP.block_nil ?_)
  obtain hs2b := k2b.scr hs2
  refine WP.seq (WP.mono (VG.Proof.X448.AArch64.Base.constSlot_ok hs2b (o := slot 13) (by decide) (by decide) 0)
    fun s3 ⟨w3, o3, k3⟩ => ?_)
  obtain hs3 : Scr s3 base := hs2b.of_keeps k3 (by decide)
  obtain l23 : ∀ i : Fin 22, i ≠ 13 → ∀ j < 8, limbs s3.mem base (slot i.val) j = limbs s2b.mem base (slot i.val) j := by
    intro i hi j hj
    obtain h1 := VG.Proof.X448.AArch64.Weak.slot_sep hi
    have h2 := i.isLt
    exact o3.limbs (by simp only [slot] at *; omega_using [h1]) (by simp only [slot]; omega_using []) (by omega_using [hj])
  obtain E23 : ∀ i : Fin 22, i ≠ 13 → E s3.mem base i = E s2b.mem base i := fun i hi =>
    congrArg VG.Proof.X448.toFe (VG.Proof.X448.Wide.valN_congr (l23 i hi))
  obtain z13 : ∀ j < 8, limbs s3.mem base (slot (13 : Fin 22).val) j < 2 ^ 56 := fun j hj => by
    change (word s3.mem base (slot 13 + 8 * j)).toNat < _
    rw [w3 j hj]; exact VG.Proof.X448.AArch64.Base.limb_lt _ _
  obtain b3 : BEnv s3.mem base := fun i j hj => by
    by_cases h : i = 13
    · subst h; exact Nat.lt_trans (z13 j hj) (by decide)
    · rw [l23 i h j hj]; exact b2b i j hj
  obtain m3 : Bnd Mb s3.mem base (slot (6 : Fin 22).val) := fun j hj => by
    rw [l23 6 (by decide) j hj, sm2b 6 (by decide) j hj]; exact m2 j hj
  refine WP.seq (subOp (o := 12) (a := 13) (b := 6) (rest := [.copy (slot 6) (slot 12)]) hs3 b3
    (fun j hj => Nat.lt_trans (z13 j hj) (by decide)) m3 (by decide) (by decide) fun s4 k4 b4 _ e4 => ?_)
  obtain hs4 := k4.scr hs3
  refine WP.seq (WP.mono (copyE hs4 b4 6 12) fun s5 ⟨k5, b5, _, _, e5⟩ => WP.block_nil ?_)
  obtain hs5 := k5.scr hs4
  refine WP.mono (mov013_ok s5) fun t ⟨x0t, x1t, x19t, mt, kt'⟩ => ?_
  obtain kt : Keeps [.x0, .x1] s5 t := by
    refine ⟨fun r hr => ?_, kt'.2.1, kt'.2.2⟩
    by_cases e : r = .x19
    · subst e
      obtain k1 : s5.gpr .x1 = s.gpr .x1 := by
        rw [k5.regs.1 _ (by decide), k4.regs.1 _ (by decide), k3.1 _ (by decide), k2b.regs.1 _ (by decide),
          k2.regs.1 _ (by decide)]
      obtain k3' : s5.gpr .x3 = s.gpr .x3 := by rw [hs5.x3, hs.x3]
      obtain k19 : s5.gpr .x19 = s.gpr .x19 := by
        rw [k5.regs.1 _ (by decide), k4.regs.1 _ (by decide), k3.1 _ (by decide), k2b.regs.1 _ (by decide),
          k2.regs.1 _ (by decide)]
      rw [x19t, k1, k3', k19, h19]
    · exact kt'.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; exact ⟨hr.1, hr.2, e⟩)
  obtain h0 : E s3.mem base 13 = 0 := VG.Proof.X448.AArch64.Base.F_of_words w3
  obtain Et : ∀ i, E t.mem base i = E s5.mem base i := fun i => by rw [mt]
  obtain keep : ∀ i : Fin 22, i ≠ 6 → i ≠ 7 → i ≠ 12 → i ≠ 13 → E t.mem base i = E s.mem base i :=
    fun i h6 h7 h12 h13 => by
      rw [Et, e5, VG.Proof.X448.AArch64.opCopy, Fun.update_of_ne h6, e4, Fun.update_of_ne h12, E23 i h13, e2b, VG.Proof.X448.AArch64.opCopy,
        Fun.update_of_ne h7, e2, Fun.update_of_ne h6]
  refine ⟨?_, ?_, keep, ?_, ?_, hs5.of_keeps kt (by decide), by rw [mt]; exact b5, ?_, ?_⟩
  · rw [Et, e5, VG.Proof.X448.AArch64.opCopy, Fun.update_self, e4, Fun.update_self, h0, E23 6 (by decide), e2b, VG.Proof.X448.AArch64.opCopy,
      Fun.update_of_ne (by decide), e2, Fun.update_self, h10, Fin.mul_one]
  · rw [Et, e5, VG.Proof.X448.AArch64.opCopy, Fun.update_of_ne (by decide), e4, Fun.update_of_ne (by decide),
      E23 7 (by decide), e2b, VG.Proof.X448.AArch64.opCopy, Fun.update_self, e2, Fun.update_of_ne (by decide)]
  · rw [x0t, k5.regs.1 _ (by decide), k4.regs.1 _ (by decide), k3.1 _ (by decide), k2b.regs.1 _ (by decide),
      k2.regs.1 _ (by decide)]
  · rw [x1t, k5.regs.1 _ (by decide), k4.regs.1 _ (by decide), k3.1 _ (by decide), k2b.regs.1 _ (by decide),
      k2.regs.1 _ (by decide)]
  · exact ((((k2.regs.mono (by decide)).trans (k2b.regs.mono (by decide))).trans (k3.mono (by decide))).trans
      (k4.regs.mono (by decide))).trans ((k5.regs.mono (by decide)).trans (kt.mono (by decide)))
  · rw [mt]
    exact (((fkeep_dframe k2).trans (fkeep_dframe k2b)).trans (DFrame.of_outside o3 (by simp only [slot]; omega_using []))).trans
      ((fkeep_dframe k4).trans (fkeep_dframe k5))

/-- `x19 := x1 - x3`. -/
theorem sub19_ok (s : State) :
    WP isa (.block [.sub .x .x19 .x1 .x3]) s fun t =>
      t.gpr .x19 = s.gpr .x1 - s.gpr .x3 ∧ Keeps [.x19] s t ∧ t.mem = s.mem := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    RegUpd.gpr_write_self, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, ⟨fun r hr => RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl⟩, rfl⟩

/-- A loop whose body runs twice. -/
theorem WP.loop2 {b : Prog isa} {c : isa.Cond} {s : State} {Q : State → Prop}
    (h : WP isa b s fun t => isa.eval c t = some true ∧
      WP isa b t fun u => isa.eval c u = some false ∧ Q u) : WP isa (.loop b c) s Q := by
  obtain ⟨t₁, s₁, e₁, hc₁, t₂, s₂, e₂, hc₂, q⟩ := h
  exact ⟨_, _, Exec.loopNext e₁ hc₁ (Exec.loopExit e₂ hc₂), q⟩

theorem WP.ite_of {c : isa.Cond} {th el : Prog isa} {s : State} {Q : State → Prop} {b : Bool}
    (hc : isa.eval c s = some b) (ht : b = true → WP isa th s Q) (he : b = false → WP isa el s Q) :
    WP isa (.ite c th el) s Q := by
  cases b
  · obtain ⟨t, s', e, q⟩ := he rfl; exact ⟨_, _, Exec.iteF hc e, q⟩
  · obtain ⟨t, s', e, q⟩ := ht rfl; exact ⟨_, _, Exec.iteT hc e, q⟩

theorem eval19 {s : State} {b : Bool} (h : (s.gpr .x19 != 0) = b) :
    isa.eval (.nonzero .x .x19) s = some b := by
  simp only [eval, State.read, BitVec.setWidth_eq, h]

/-- An address at least 8192 bytes past the working space differs from its base. -/
theorem ne_of_far {base p : Addr} (h : 8192 ≤ ofs base (p + BitVec.ofNat 64 0)) : (p - base != 0) = true := by
  rw [BitVec.add_zero] at h
  have : p - base ≠ 0 := fun e => by rw [ofs, e] at h; exact absurd h (by decide)
  simpa using this

/-- **`A` and `R` decoded by one copy of `decode`**: the loop's first pass decodes `A` (from `x0`)
into slots 8–9 and negates it into 6–7 (`negA_ok`), the second decodes `R` (from `x1`, which
`negA` moved into `x0`) into 8–9. `x1 - x3`, after each, is nonzero after `A`, since `R` lies outside the
working space, and 0 after `R`, since `negA` moved `x3` into `x1`. -/
theorem decodes_ok (hR : RecoverOk) {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base)
    (h11 : E s.mem base 11 = Spec.Ed448.d)
    (hrA : ∀ j < 50, InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 j) 8)
    (hfA : ∀ j < 57, 8192 ≤ ofs base (s.gpr .x0 + BitVec.ofNat 64 j))
    (hrR : ∀ j < 50, InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 j) 8)
    (hfR : ∀ j < 57, 8192 ≤ ofs base (s.gpr .x1 + BitVec.ofNat 64 j)) :
    WP isa decodes s fun t =>
      (∃ cA cR : BitVec 64,
        (cA = 0 ↔ (Spec.Ed448.decodePoint (Spec.Ed448.bytesAt s.mem (s.gpr .x0) 57)).isSome) ∧
        (cR = 0 ↔ (Spec.Ed448.decodePoint (Spec.Ed448.bytesAt s.mem (s.gpr .x1) 57)).isSome) ∧
        t.gpr .x20 = s.gpr .x20 ||| cA ||| cR) ∧
      (∀ a, Spec.Ed448.decodePoint (Spec.Ed448.bytesAt s.mem (s.gpr .x0) 57) = some a →
        (⟨E t.mem base 6, E t.mem base 7, 1⟩ : Spec.Ed448.Point) = negPoint a) ∧
      (∀ r, Spec.Ed448.decodePoint (Spec.Ed448.bytesAt s.mem (s.gpr .x1) 57) = some r →
        E t.mem base 8 = r.X ∧ E t.mem base 9 = r.Y ∧ r.Z = 1) ∧
      E t.mem base 11 = Spec.Ed448.d ∧ Scr t base ∧ BEnv t.mem base ∧ Keeps (.x0 :: .x1 :: .x19 :: decClob) s t ∧
      DFrame base s.mem t.mem := by
  unfold decodes
  refine WP.loop2 ?_
  -- The first pass: `A`.
  refine WP.seq (WP.mono (decode_ok hR hs hb (p := s.gpr .x0) rfl (Or.inl rfl) 8 9 (Or.inr ⟨rfl, rfl⟩) h11 hrA hfA)
    fun s1 ⟨⟨cA, hcA, x1'⟩, v1, kp1, one1, b1, g1, f1⟩ => ?_)
  obtain hs1 : Scr s1 base := hs.of_keeps g1 (by decide)
  refine WP.seq (WP.mono (sub19_ok s1) fun s2 ⟨c2, k2, m2⟩ => ?_)
  obtain hs2 := hs1.of_keeps k2 (by decide)
  obtain z2 : (s2.gpr .x19 != 0) = true := by
    rw [c2, g1.1 _ (by decide), hs1.x3]; exact ne_of_far (hfR 0 (by decide))
  refine WP.ite_of (eval19 z2) (fun _ => ?_) (fun h => absurd h (by decide))
  refine WP.mono (negA_ok hs2 (by rw [m2]; exact b1) (by rw [m2]; exact one1)
    (by rw [c2, k2.1 .x1 (by decide), k2.1 .x3 (by decide)]))
    fun s3 ⟨n6, n7, nk, x03, x13', hs3, b3, k3, f3⟩ => ⟨eval19 (by rw [k3.1 _ (by decide)]; exact z2), ?_⟩
  obtain O3 : Outside base 0 8192 s.mem s3.mem := (f1.trans (by rw [← m2]; exact f3)).whole
  obtain rr3 : s3.rd ++ s3.wr = s.rd ++ s.wr := by
    rw [k3.2.1, k3.2.2, k2.2.1, k2.2.2, g1.2.1, g1.2.2]
  obtain x13 : s3.gpr .x0 = s.gpr .x1 := by
    rw [x03, k2.1 _ (by decide), g1.1 _ (by decide)]
  obtain e11 : E s3.mem base 11 = Spec.Ed448.d := by
    rw [nk 11 (by decide) (by decide) (by decide) (by decide), m2,
      kp1 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11]
  -- The second pass: `R`.
  refine WP.seq (WP.mono (decode_ok hR hs3 b3 (p := s.gpr .x1) x13 (Or.inl rfl) 8 9 (Or.inr ⟨rfl, rfl⟩) e11
    (by rw [rr3]; exact hrR) hfR) fun s4 ⟨⟨cR, hcR, x4'⟩, v4, kp4, one4, b4, g4, f4⟩ => ?_)
  rw [far_bytes O3 hfR] at hcR v4
  obtain hs4 : Scr s4 base := hs3.of_keeps g4 (by decide)
  refine WP.seq (WP.mono (sub19_ok s4) fun s5 ⟨c5, k5, m5⟩ => ?_)
  obtain z5 : (s5.gpr .x19 != 0) = false := by
    rw [c5, g4.1 _ (by decide), x13', hs4.x3, hs2.x3, BitVec.sub_self]; rfl
  refine WP.ite_of (eval19 z5) (fun h => absurd h (by decide)) (fun _ => ?_)
  refine WP.mono (mov01_ok s5) fun s6 ⟨_, m6, k6⟩ => ⟨eval19 (by rw [k6.1 _ (by decide)]; exact z5), ?_⟩
  obtain k46 : ∀ i : Fin 22, i = 6 ∨ i = 7 → E s4.mem base i = E s3.mem base i := by
    rintro i (rfl | rfl) <;>
      exact kp4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨cA, cR, hcA, hcR, ?_⟩, fun a ha => ?_, fun r hr => ?_, ?_, (hs4.of_keeps k5 (by decide)).of_keeps k6 (by decide),
    by rw [m6, m5]; exact b4, ?_, ?_⟩
  · rw [k6.1 _ (by decide), k5.1 _ (by decide), x4', k3.1 _ (by decide), k2.1 _ (by decide), x1']
  · obtain ⟨vx, vy, hz⟩ := v1 a ha
    rw [m6, m5, k46 6 (.inl rfl), k46 7 (.inr rfl), n6, n7, m2, vx, vy, VG.Proof.Ed448.negPoint, hz]
  · rw [m6, m5]; exact v4 r hr
  · rw [m6, m5, kp4 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), e11]
  · exact ((((g1.mono (by decide)).trans (k2.mono (by decide))).trans
      (k3.mono (by decide))).trans (g4.mono (by decide))).trans (k5.mono (by decide)) |>.trans (k6.mono (by decide))
  · rw [m6, m5]
    exact ((f1.trans (by rw [← m2]; exact f3)).trans f4)

end VG.Proof.Ed448.AArch64

end

end

/-!
# Ed448 verification on AArch64: the entry and the decodings

Untrusted: everything here is checked by Lean. `wfront`: the entry
(`ventry_ok`), the challenge copied to `KB` and the callee-saved registers
saved, the bits of `S` at `BITS`, the check of `S`, and the decodings of `A`
(negated, slots 6–7) and `R` (slots 8–9), each check ORed into `x20`
(`wfront_ok`, `FrontOut`).
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Window

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Impl.X448.AArch64 (ld st slot ACC BITS)
open VG.Impl.X448.AArch64.Fast (saved SAVE VSAVE)
open VG.Proof.X448.AArch64 (Scr Keeps off word limbs Outside Outside2 ofs Saved)
open VG.Proof.X448.AArch64.Weak (E BoundedEnv)
open VG.Proof.X448.AArch64.Fast (SavedX SavedV save_ok vsave_ok)
open VG.Proof.X448.AArch64.Base (Bits)
open VG.Proof.Ed448.AArch64 (DFrame ventry_ok sCheck_ok decodes_ok bitsAt_ok far_bytes)
open VG.Spec.Ed448 (bytesAt decodeLE decodePoint Point)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

/-! ## What frames keep -/

theorem Saved.dframe {base : Addr} {g : Reg → BitVec 64} {m m' : Mem} (h : DFrame base m m') (hs : Saved base g m) :
    Saved base g m' :=
  ⟨(h.word (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (by decide)).trans hs.1,
    (h.word (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (by decide)).trans hs.2⟩

theorem LrSaved.dframe {base : Addr} {g : Reg → BitVec 64} {m m' : Mem} (h : DFrame base m m')
    (hs : LrSaved base g m) : LrSaved base g m' :=
  (h.word (Or.inr (by simp only [LRS]; omega_arith)) (Or.inl (by simp only [ACC, LRS]; omega_arith))
    (Or.inl (by simp only [CAN, LRS]; omega_arith)) (by simp only [LRS]; omega_arith)).trans hs

theorem SavedX.dframe {base : Addr} {g : Reg → BitVec 64} {m m' : Mem} (h : DFrame base m m') (hs : SavedX base g m) :
    SavedX base g m' := fun k hk =>
  (h.word (Or.inr (by simp only [SAVE]; omega_arith)) (Or.inl (by simp only [ACC, SAVE]; omega_arith))
    (Or.inl (by simp only [CAN, SAVE]; omega_arith)) (by simp only [SAVE]; omega_arith)).trans (hs k hk)

theorem SavedV.dframe {base : Addr} {v : VReg → BitVec 128} {m m' : Mem} (h : DFrame base m m') (hs : SavedV base v m) :
    SavedV base v m' := by
  have hV : VSAVE = 4736 := rfl
  refine hs.frame fun d h1 h2 => ?_
  obtain ho : ofs base (off base d) = d := ofs_off0' base (by omega_arith)
  exact h _ (by rw [ho]; omega_arith) (by rw [ho]; simp only [ACC]; omega_arith) (by rw [ho]; simp only [CAN]; omega_arith)

/-- The challenge's copy at `KB`. -/
def KBytes (base : Addr) (m : Mem) (b : Nat → BitVec 8) : Prop := ∀ i < 57, m (off base (KB + i)) = b i

theorem KBytes.of_frame {base : Addr} {m m' : Mem} {b : Nat → BitVec 8} (h : KBytes base m b)
    (hf : ∀ i < 57, m' (off base (KB + i)) = m (off base (KB + i))) : KBytes base m' b := fun i hi => by
  rw [hf i hi]; exact h i hi

theorem kb_ofs (base : Addr) {i : Nat} (hi : i < 57) : ofs base (off base (KB + i)) = KB + i :=
  ofs_off0' base (by simp only [KB]; omega_arith)

theorem bits_ofs (base : Addr) {t : Nat} (ht : t < 456) : ofs base (off base (BITS + t)) = BITS + t :=
  ofs_off0' base (by simp only [BITS]; omega_arith)

/-! ## The front -/

/-- What `wfront` leaves, from the entry state `s`. -/
structure FrontOut (s : State) (base : Addr) (t : State) : Prop where
  scr : Scr t base
  bnd : VG.Proof.X448.AArch64.Fast.BEnv t.mem base
  chk : ∃ c0 cA cR : BitVec 64, t.gpr .x20 = 0 ||| c0 ||| cA ||| cR ∧
    (c0 = 0 ↔ decodeLE (bytesAt s.mem (s.gpr .x1 + BitVec.ofNat 64 57) 57) < Spec.Ed448.L) ∧
    (cA = 0 ↔ (decodePoint (bytesAt s.mem (s.gpr .x0) 57)).isSome) ∧
    (cR = 0 ↔ (decodePoint (bytesAt s.mem (s.gpr .x1) 57)).isSome)
  na : ∀ a, decodePoint (bytesAt s.mem (s.gpr .x0) 57) = some a → slotPt t.mem base = VG.Proof.Ed448.negPoint a
  rr : ∀ r, decodePoint (bytesAt s.mem (s.gpr .x1) 57) = some r → EV t.mem base 8 = r.X ∧ EV t.mem base 9 = r.Y ∧
    r.Z = 1
  bits : Bits 57 base (decodeLE (bytesAt s.mem (s.gpr .x1 + BitVec.ofNat 64 57) 57)) t.mem
  kb : KBytes base t.mem fun i => s.mem (s.gpr .x2 + BitVec.ofNat 64 i)
  saved : Saved base s.gpr t.mem
  savedX : SavedX base s.gpr t.mem
  savedV : SavedV base s.v t.mem
  lrs : LrSaved base s.gpr t.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mem : Outside base 0 8192 s.mem t.mem

theorem wsave_eq : wsave = (copyK ++
    Impl.X448.AArch64.Fast.save) ++ Impl.X448.AArch64.Fast.vsave := by
  simp only [wsave, List.append_assoc]

/-- What the entry block leaves. -/
structure EntryOut (s : State) (base : Addr) (t : State) : Prop where
  scr : Scr t base
  bnd : BoundedEnv t.mem base
  saved : Saved base s.gpr t.mem
  savedX : SavedX base s.gpr t.mem
  lrs : LrSaved base s.gpr t.mem
  x20 : t.gpr .x20 = 0
  kb : KBytes base t.mem fun i => s.mem (s.gpr .x2 + BitVec.ofNat 64 i)
  regs : Keeps [.x12, .x20, .x4] s t
  mem : Outside base 0 8192 s.mem t.mem
  e0 : E t.mem base 0 = 0
  pB : VG.Proof.Ed448.pt (E t.mem base) 8 9 10 = Spec.Ed448.basePoint
  d : E t.mem base 11 = Spec.Ed448.d

/-- After the entry (`ventry_ok`), the challenge's copy and the save of `x21`–`x28`. -/
theorem prefix_ok {s s1 : State} {base : Addr}
    (V : Scr s1 base ∧ BoundedEnv s1.mem base ∧ Saved base s.gpr s1.mem ∧ LrSaved base s.gpr s1.mem ∧
      s1.gpr .x20 = 0 ∧ Keeps [.x12, .x20, .x4] s s1 ∧ Outside base 0 8192 s.mem s1.mem ∧
      E s1.mem base 0 = 0 ∧ VG.Proof.Ed448.pt (E s1.mem base) 8 9 10 = Spec.Ed448.basePoint ∧
      E s1.mem base 11 = Spec.Ed448.d)
    (rch : ∀ i < 50, InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 i) 8)
    (fch : ∀ i < 57, 8192 ≤ ofs base (s.gpr .x2 + BitVec.ofNat 64 i)) :
    WP isa (.block (copyK ++
      Impl.X448.AArch64.Fast.save)) s1 (EntryOut s base) := by
  obtain ⟨hs1, b1, sv1, lr1, x20₁, k1, o1, z1, pB1, d1⟩ := V
  rw [WP.block_append_iff]
  refine WP.mono (copyK_ok hs1 (k1.1 _ (by decide)) (fun i hi => by rw [k1.2.1, k1.2.2]; exact rch i hi) fch)
    fun s2 ⟨kb2, o2, k2⟩ => ?_
  obtain hs2 := hs1.of_keeps k2 (by decide)
  refine WP.mono (save_ok hs2) fun t ⟨svx, o3, g3, rd3, wr3⟩ => ?_
  obtain o13 : Outside base SAVE 128 s1.mem t.mem :=
    (o2.mono (by simp only [SAVE, KB]; omega_arith) (by simp only [SAVE, KB]; omega_arith)).trans
      (o3.mono (Nat.le_refl _) (by omega_arith))
  obtain keepSlot : ∀ i : Fin 22, E t.mem base i = E s1.mem base i := fun i =>
    VG.Proof.X448.AArch64.Weak.E_outside o13 i (Or.inl (by have := i.isLt; simp only [slot, SAVE]; omega_arith))
  refine ⟨hs2.of_keeps (rs := []) ⟨fun r _ => congrFun g3 r, rd3, wr3⟩ (by decide), fun i j hj => ?_, ?_, ?_,
    lr1.outside o13 (Or.inr (by decide)), ?_, fun i hi => ?_, ?_, ?_, by rw [keepSlot]; exact z1, ?_,
    by rw [keepSlot]; exact d1⟩
  · rw [o13.limbs (Or.inl (by have := i.isLt; simp only [slot, SAVE]; omega_arith)) (by have := i.isLt; simp only [slot]; omega_arith)
      (by omega_arith)]
    exact b1 i j hj
  · exact (sv1.outside o13 (by decide))
  · intro k hk
    rw [svx k hk, congrFun (show s2.gpr = s2.gpr from rfl) _, k2.1 _ (by
      have : saved k ≠ .x4 := by revert k; decide
      simpa using this), k1.1 _ (by
      have : saved k ∉ [Reg.x12, .x20, .x4] := by revert k; decide
      exact this)]
  · rw [congrFun g3 .x20, k2.1 _ (by decide)]; exact x20₁
  · rw [o3 _ (Or.inr (by rw [kb_ofs base hi]; simp only [SAVE, KB]; omega_arith))]
    rw [kb2 i hi, o1 _ (Or.inr (fch i hi))]
  · exact (k1.trans (k2.mono (by decide))).trans ⟨fun r _ => congrFun g3 r, rd3, wr3⟩ |>.mono (by decide)
  · exact o1.trans ((o13.mono (by decide) (by decide)) : Outside base 0 8192 s1.mem t.mem) |>.trans (Outside.refl _ _ _ _)
  · simp only [VG.Proof.Ed448.pt]; rw [keepSlot 8, keepSlot 9, keepSlot 10]; exact pB1

theorem V_preserved : ∀ k < 8, VG.Impl.Curve448.AArch64.Neon.V (8 + k) ∈ preservedV := by decide

/-- The entry block: `EntryOut`, and `v8`–`v15` saved. -/
theorem entry_ok {s : State} {base : Addr} (hb3 : s.gpr .x3 = base) (hw : (⟨base, 8192⟩ : Region) ∈ s.wr)
    (hn : base.toNat + 8192 ≤ 2 ^ 64) (rch : ∀ i < 50, InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 i) 8)
    (fch : ∀ i < 57, 8192 ≤ ofs base (s.gpr .x2 + BitVec.ofNat 64 i)) :
    WP isa (.seq ventry (.block wsave)) s fun t => EntryOut s base t ∧ SavedV base s.v t.mem := by
  refine WP.seq (WP.mono (WP.preservedV (ventry_ok hb3 hw hn) (by lit_decide)) fun s1 ⟨V1, v1⟩ => ?_)
  rw [wsave_eq]
  refine WP.block_append_iff.mpr (WP.mono (WP.preservedV (prefix_ok V1 rch fch) (by lit_decide))
    fun s3 ⟨E3, v3⟩ => WP.mono (vsave_ok E3.scr) fun s4 ⟨svv, o4, g4, rd4, wr4⟩ => ?_)
  have hV : VSAVE = 4736 := rfl
  obtain k4 : Keeps [] s3 s4 := ⟨fun r _ => congrFun g4 r, rd4, wr4⟩
  refine ⟨⟨E3.scr.of_keeps k4 (by decide), fun i j hj => ?_, E3.saved.outside o4 (by decide),
    E3.savedX.outside o4 (Or.inr (by decide)), E3.lrs.outside o4 (Or.inl (by decide)),
    by rw [congrFun g4]; exact E3.x20,
    E3.kb.of_frame fun i hi => o4 _ (Or.inl (by rw [kb_ofs base hi]; simp only [KB]; omega_arith)),
    E3.regs.trans (k4.mono (by decide)), E3.mem.trans (o4.mono (by decide) (by decide)), ?_, ?_, ?_⟩,
    fun k hk => by rw [svv k hk, v3 _ (V_preserved k hk), v1 _ (V_preserved k hk)]⟩
  · rw [o4.limbs (Or.inl (by have := i.isLt; simp only [slot]; omega_arith)) (by have := i.isLt; simp only [slot]; omega_arith)
      (by omega_arith)]
    exact E3.bnd i j hj
  · rw [VG.Proof.X448.AArch64.Weak.E_outside o4 0 (Or.inl (by simp only [slot]; omega_arith))]; exact E3.e0
  · simp only [VG.Proof.Ed448.pt]
    rw [VG.Proof.X448.AArch64.Weak.E_outside o4 8 (Or.inl (by simp only [slot]; omega_arith)),
      VG.Proof.X448.AArch64.Weak.E_outside o4 9 (Or.inl (by simp only [slot]; omega_arith)),
      VG.Proof.X448.AArch64.Weak.E_outside o4 10 (Or.inl (by simp only [slot]; omega_arith))]
    exact E3.pB
  · rw [VG.Proof.X448.AArch64.Weak.E_outside o4 11 (Or.inl (by simp only [slot]; omega_arith))]; exact E3.d

theorem wfront_ok (hR : VG.Proof.Ed448.RecoverOk) {s : State} {base : Addr} (hb3 : s.gpr .x3 = base)
    (hw : (⟨base, 8192⟩ : Region) ∈ s.wr) (hn : base.toNat + 8192 ≤ 2 ^ 64)
    (rpk : ∀ i < 50, InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 i) 8)
    (rsg : ∀ i < 107, InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 i) 8)
    (rch : ∀ i < 50, InRegions (s.rd ++ s.wr) (s.gpr .x2 + BitVec.ofNat 64 i) 8)
    (fpk : ∀ i < 57, 8192 ≤ ofs base (s.gpr .x0 + BitVec.ofNat 64 i))
    (fsg : ∀ i < 114, 8192 ≤ ofs base (s.gpr .x1 + BitVec.ofNat 64 i))
    (fch : ∀ i < 57, 8192 ≤ ofs base (s.gpr .x2 + BitVec.ofNat 64 i)) :
    WP isa wfront s (FrontOut s base) := by
  unfold wfront
  refine WP.seq (WP.mono (entry_ok hb3 hw hn rch fch) fun s4 ⟨E4, sv4⟩ => ?_)
  have hs4 := E4.scr
  obtain rr4 : s4.rd ++ s4.wr = s.rd ++ s.wr := by rw [E4.regs.2.1, E4.regs.2.2]
  obtain x1₄ : s4.gpr .x1 = s.gpr .x1 := E4.regs.1 _ (by decide)
  obtain x0₄ : s4.gpr .x0 = s.gpr .x0 := E4.regs.1 _ (by decide)
  -- The bits of `S`.
  refine WP.seq (WP.mono (bitsAt_ok (so := 57) (d1 := 0) (d2 := BITS) hs4 x1₄ (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun q hq => by rw [rr4]; exact VG.Proof.X448.AArch64.inRegions_byte rsg (by decide) (by omega_arith))
    (fun q hq => fsg _ (by omega_arith))) fun s5 ⟨g5, rd5, wr5, o5, bits5⟩ => ?_)
  obtain hs5 : Scr s5 base := ⟨(g5 _ (by decide)).trans hs4.x3, (g5 _ (by decide)).trans hs4.mask, wr5 ▸ hs4.wr, hn⟩
  obtain rr5 : s5.rd ++ s5.wr = s.rd ++ s.wr := by rw [rd5, wr5, rr4]
  obtain O5 : Outside base 0 8192 s.mem s5.mem := E4.mem.trans (o5.mono (by decide) (by decide))
  -- The check of `S`.
  refine WP.seq (WP.mono (sCheck_ok (p := s.gpr .x1) ((g5 _ (by decide)).trans x1₄)
    (fun j hj => by rw [rr5]; exact rsg _ (by omega_arith))) fun s6 ⟨⟨c0, hc0, x6'⟩, m6, k6⟩ => ?_)
  rw [far_bytes O5 (fun i hi => by rw [Offset.add_add]; exact fsg _ (by omega_arith))] at hc0
  obtain hs6 : Scr s6 base := hs5.of_keeps k6 (by decide)
  obtain rr6 : s6.rd ++ s6.wr = s.rd ++ s.wr := by rw [k6.2.1, k6.2.2, rr5]
  obtain O6 : Outside base 0 8192 s.mem s6.mem := by rw [m6]; exact O5
  obtain b6 : VG.Proof.X448.AArch64.Fast.BEnv s6.mem base := VG.Proof.Ed448.AArch64.benv_of_weak fun i j hj => by
    rw [m6, o5.limbs (Or.inl (by have := i.isLt; simp only [slot, BITS]; omega_arith)) (by have := i.isLt; simp only [slot]; omega_arith)
      (by omega_arith)]
    exact E4.bnd i j hj
  obtain e6 : ∀ i : Fin 22, E s6.mem base i = E s4.mem base i := fun i => by
    rw [m6]; exact VG.Proof.X448.AArch64.Weak.E_outside o5 i (Or.inl (by have := i.isLt; simp only [slot, BITS]; omega_arith))
  -- `A` and `R`, decoded by one copy of `decode`.
  obtain x0₆ : s6.gpr .x0 = s.gpr .x0 := (k6.1 _ (by decide)).trans ((g5 _ (by decide)).trans x0₄)
  obtain x1₆ : s6.gpr .x1 = s.gpr .x1 := (k6.1 _ (by decide)).trans ((g5 _ (by decide)).trans x1₄)
  refine WP.mono (decodes_ok hR hs6 b6 (by rw [e6]; exact E4.d)
    (fun j hj => by rw [rr6, x0₆]; exact rpk _ hj) (fun j hj => by rw [x0₆]; exact fpk _ hj)
    (fun j hj => by rw [rr6, x1₆]; exact rsg _ (by omega_arith)) (fun j hj => by rw [x1₆]; exact fsg _ (by omega_arith)))
    fun t ⟨⟨cA, cR, hcA, hcR, xt⟩, nat, vt, _, hst, bt, gt, ft⟩ => ?_
  simp only [x0₆, x1₆, far_bytes O6 fpk, far_bytes O6 (fun i (hi : i < 57) => fsg _ (by omega_arith))] at hcA hcR nat vt
  obtain s4b : bytesAt s4.mem (s.gpr .x1 + BitVec.ofNat 64 57) 57 = bytesAt s.mem (s.gpr .x1 + BitVec.ofNat 64 57) 57 :=
    far_bytes E4.mem (fun i hi => by rw [Offset.add_add]; exact fsg _ (by omega_arith))
  have o45 : Outside base BITS 456 s4.mem s5.mem := o5
  refine ⟨hst, bt, ⟨c0, cA, cR, ?_, hc0, hcA, hcR⟩, fun a ha => nat a ha, vt, fun q hq => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [xt, x6', g5 _ (by decide), E4.x20]
  · have hq' : q < 456 := hq
    rw [ft _ (by rw [bits_ofs base hq']; simp only [BITS]; omega_arith) (by rw [bits_ofs base hq']; simp only [BITS, ACC]; omega_arith)
      (by rw [bits_ofs base hq']; simp only [BITS, CAN]; omega_arith), m6]
    have := bits5 q hq'
    rw [Nat.zero_add, s4b] at this
    exact this
  · refine E4.kb.of_frame fun i hi => ?_
    obtain ho := kb_ofs base hi
    rw [ft _ (by rw [ho]; simp only [KB]; omega_arith) (by rw [ho]; simp only [KB, ACC]; omega_arith)
      (by rw [ho]; simp only [KB, CAN]; omega_arith), m6, o45 _ (Or.inl (by rw [ho]; simp only [KB, BITS]; omega_arith))]
  · exact Saved.dframe ft (by rw [m6]; exact E4.saved.outside o45 (by decide))
  · exact SavedX.dframe ft (by rw [m6]; exact E4.savedX.outside o45 (Or.inr (by decide)))
  · exact SavedV.dframe ft (by rw [m6]; exact sv4.outside o45 (Or.inl (by decide)))
  · exact LrSaved.dframe ft (by rw [m6]; exact E4.lrs.outside o45 (Or.inl (by decide)))
  · rw [gt.2.1, k6.2.1, rd5, E4.regs.2.1]
  · rw [gt.2.2, k6.2.2, wr5, E4.regs.2.2]
  · exact O6.trans ft.whole

end VG.Proof.Ed448.AArch64.Window
