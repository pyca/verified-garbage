module

public import VerifiedGarbage.Impl.X448.AArch64.Field56
public import VerifiedGarbage.Proof.Ed448.AArch64.Point56.AsFn
public import VerifiedGarbage.Proof.Ed448.AArch64.Point56.Lit
public import VerifiedGarbage.Proof.Ed448.AArch64.Point56.MulSlots
public import VerifiedGarbage.Proof.Ed448.Root
public import VerifiedGarbage.Proof.Framework.AArch64.StoreFrame
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.X448.AArch64.Fast.Env
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.TCB.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.X448.AArch64.Fast.Lit
meta import VerifiedGarbage.Proof.Ed448.AArch64.Point56.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.X448.AArch64.Fast.Lit
meta import VerifiedGarbage.TCB.AArch64.Target

/-! ### `Ed448.AArch64.VerifyRoot`, which only this module used -/

section

/-!
# Ed448 verification's equation on AArch64: the square root's power

`root 12` writes only the temporaries of X448's inversion (slots 14–21), the
products' coefficients, the counter `x19`, and the registers its calls of
`vg_gf448_r56_mul` change (a `PSpec`: its copies and squarings an `ISpec` of the
register-resident arithmetic, as X448's inversion, and its products calls, `mulCallP`);
slot 21 ends as `rootPow` of slot 12.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Proof.X448.AArch64.Weak (Env FieldOp applyOps opMul)
open VG.Proof.Ed448.AArch64.Point56 (PSpec mulCallP sqrCallP sqnEnv)

/-- The slots after `root 12`. -/
def rootEnv (e : Env) : Env :=
  let e := sqnEnv 14 12 1 e
  let e := applyOps [.mul 14 14 12] e
  let e := sqnEnv 15 14 2 e
  let e := applyOps [.mul 15 15 14] e
  let e := sqnEnv 16 15 4 e
  let e := applyOps [.mul 16 16 15] e
  let e := sqnEnv 17 16 8 e
  let e := applyOps [.mul 17 17 16] e
  let e := sqnEnv 18 17 16 e
  let e := applyOps [.mul 18 18 17] e
  let e := sqnEnv 19 18 32 e
  let e := applyOps [.mul 19 19 18] e
  let e := sqnEnv 20 19 64 e
  let e := applyOps [.mul 20 20 19] e
  let e := sqnEnv 20 20 64 e
  let e := applyOps [.mul 20 20 19] e
  let e := sqnEnv 20 20 16 e
  let e := applyOps [.mul 20 20 17] e
  let e := sqnEnv 20 20 8 e
  let e := applyOps [.mul 20 20 16] e
  let e := sqnEnv 20 20 4 e
  let e := applyOps [.mul 20 20 15] e
  let e := sqnEnv 20 20 2 e
  let e := applyOps [.mul 20 20 14] e
  let e := sqnEnv 21 20 1 e
  let e := applyOps [.mul 21 21 12] e
  let e := sqnEnv 21 21 223 e
  applyOps [.mul 21 21 20] e

theorem root_spec (base : Addr) : PSpec base (root 12) rootEnv := by
  have h : PSpec base _ _ :=
    (sqrCallP base 14 12 (n := 1) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 14 14 12 (by decide) (by decide)).seq <|
    (sqrCallP base 15 14 (n := 2) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 15 15 14 (by decide) (by decide)).seq <|
    (sqrCallP base 16 15 (n := 4) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 16 16 15 (by decide) (by decide)).seq <|
    (sqrCallP base 17 16 (n := 8) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 17 17 16 (by decide) (by decide)).seq <|
    (sqrCallP base 18 17 (n := 16) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 18 18 17 (by decide) (by decide)).seq <|
    (sqrCallP base 19 18 (n := 32) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 19 19 18 (by decide) (by decide)).seq <|
    (sqrCallP base 20 19 (n := 64) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 20 20 19 (by decide) (by decide)).seq <|
    (sqrCallP base 20 20 (n := 64) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 20 20 19 (by decide) (by decide)).seq <|
    (sqrCallP base 20 20 (n := 16) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 20 20 17 (by decide) (by decide)).seq <|
    (sqrCallP base 20 20 (n := 8) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 20 20 16 (by decide) (by decide)).seq <|
    (sqrCallP base 20 20 (n := 4) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 20 20 15 (by decide) (by decide)).seq <|
    (sqrCallP base 20 20 (n := 2) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 20 20 14 (by decide) (by decide)).seq <|
    (sqrCallP base 21 20 (n := 1) (by decide) (by decide) (by decide)).seq <|
    (mulCallP base 21 21 12 (by decide) (by decide)).seq <|
    (sqrCallP base 21 21 (n := 223) (by decide) (by decide) (by decide)).seq
    (mulCallP base 21 21 20 (by decide) (by decide))
  exact h

theorem rootEnv_eval (e : Env) : rootEnv e 21 = rootPow (e 12) := by
  simp only [↓reduceIte, rootEnv, applyOps, FieldOp.apply, opMul, sqnEnv,
    Fun.update_apply]
  rfl

theorem rootEnv_keep (e : Env) (i : Fin 22) (hi : i.val < 14) : rootEnv e i = e i := by
  have h1 : i ≠ 14 := fun h => absurd hi (by rw [h]; decide)
  have h2 : i ≠ 15 := fun h => absurd hi (by rw [h]; decide)
  have h3 : i ≠ 16 := fun h => absurd hi (by rw [h]; decide)
  have h4 : i ≠ 17 := fun h => absurd hi (by rw [h]; decide)
  have h5 : i ≠ 18 := fun h => absurd hi (by rw [h]; decide)
  have h6 : i ≠ 19 := fun h => absurd hi (by rw [h]; decide)
  have h7 : i ≠ 20 := fun h => absurd hi (by rw [h]; decide)
  have h8 : i ≠ 21 := fun h => absurd hi (by rw [h]; decide)
  simp only [rootEnv, applyOps, FieldOp.apply, opMul, sqnEnv, Fun.update_of_ne h1,
    Fun.update_of_ne h2, Fun.update_of_ne h3, Fun.update_of_ne h4, Fun.update_of_ne h5,
    Fun.update_of_ne h6, Fun.update_of_ne h7, Fun.update_of_ne h8]

end VG.Proof.Ed448.AArch64

end

end

/-!
# Ed448 on AArch64: what the functions compute

Untrusted: everything here is checked by Lean. From `ws` in `x0`, with every
slot's limbs below `Ib` (`BEnv`): `vg_ed448_r56_point_double` doubles slots
3–5 (`doubleFn_ok`, by `dblOps_ok`), `vg_ed448_r56_point_add` adds slots 6–8
to them (`addFn_ok`, by `addOps_ok`), and `vg_gf448_r56_pow_p34` writes
`rootPow` of slot 12 to slot 21 (`powFn_ok`, by `root_spec`), as functions
(`asFn_ok`). Each writes only the slots and the products' coefficients, and leaves `ws` in `x3` and the mask in `x12`.
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Point56

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Impl.X448.AArch64 (slot ACC)
open VG.Proof.X448.AArch64 (Scr Outside2)
open VG.Proof.X448.AArch64.Weak (Index Env)
open VG.Proof.X448.AArch64.Fast (BEnv Bnd FKeep Same fclob ISpec IKeep)
open VG.Proof.Curve448.AArch64.Fast (Mb Ib)
open VG.Proof.X448.AArch64.Base (pt genEnv genPt temps addOps_ok zero_env)
open VG.Proof.Ed448.AArch64.Window (dblOps_ok dblEnv dblEnv_345 dblPt_eq)

local notation "EV" => VG.Proof.X448.AArch64.Weak.E

/-- The registers doubling and addition change (the callee-saved ones in lanes): the field
operations', and `x1` and `x30`, which their calls change. -/
abbrev rclob : List Reg := .x1 :: .x30 :: fclob

/-- What the functions start from: `ws` in `x0`, writable for its 8192 bytes, without wrapping,
and every slot's limbs below `Ib`. -/
structure FnPre (s : State) : Prop where
  wr : (⟨s.gpr .x0, 8192⟩ : Region) ∈ s.wr
  nowrap : (s.gpr .x0).toNat + 8192 ≤ 2 ^ 64
  env : BEnv s.mem (s.gpr .x0)

/-- What the functions end in, from `s`, with `Q` of the memory: every register outside `rs` or
kept restored, but `x3` (`ws`) and `x12` (the mask). -/
abbrev FnPost (c : Bool) (rs : List Reg) (s u : State) (Q : Mem → Prop) : Prop :=
  (∀ r, (r ∉ rs ∨ r ∈ (keptRegs c).map Prod.fst) → r ≠ .x3 → r ≠ .x12 → u.gpr r = s.gpr r) ∧
    u.gpr .x3 = s.gpr .x0 ∧ u.gpr .x12 = 0x0fffffff ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.sp = s.sp ∧
    Q u.mem

theorem scr_of {s s₁ : State} (h : FnPre s) (h3 : s₁.gpr .x3 = s.gpr .x0) (h12 : s₁.gpr .x12 = 0x0fffffff)
    (hw : s₁.wr = s.wr) : Scr s₁ (s.gpr .x0) :=
  ⟨h3, h12, by rw [hw]; exact h.wr, h.nowrap⟩

/-- The memory doubling and addition leave, from `m`, the slots 3–5 being `f` of the environment. -/
abbrev PtMem (base : Addr) (f : Env → Env) (m m' : Mem) : Prop :=
  BEnv m' base ∧ Same base (temps ++ [3, 4, 5]) m m' ∧ Bnd Mb m' base (slot 3) ∧ Bnd Mb m' base (slot 4) ∧
    Bnd Mb m' base (slot 5) ∧ EV m' base = f (EV m base) ∧ Outside2 base 64 2816 ACC 1152 m m'

/-- The memory the power leaves, from `m`: every byte outside slots 14–21 and the products'
coefficients kept. -/
abbrev PowMem (base : Addr) (m m' : Mem) : Prop :=
  BEnv m' base ∧ EV m' base = rootEnv (EV m base) ∧ Outside2 base 1856 1024 ACC 1152 m m'

/-- No instruction of the functions writes `v8`–`v15`. -/
theorem addFn_keepsV : Point56.addFn.allInstrs keepsV = true := by lit_decide
theorem doubleFn_keepsV : Point56.doubleFn.allInstrs keepsV = true := by lit_decide
theorem powFn_keepsV : Point56.powFn.allInstrs keepsV = true := by lit_decide

/-- **Doubling** slots 3–5, as a function. -/
theorem doubleFn_ok {s : State} (h : FnPre s) (hz : Bnd Mb s.mem (s.gpr .x0) (slot 5)) :
    WP isa Point56.doubleFn s fun u => FnPost false rclob s u (PtMem (s.gpr .x0) (dblEnv 3 4 5) s.mem) := by
  unfold Point56.doubleFn FnPost
  refine asFn_ok (rs := rclob) (Q := PtMem (s.gpr .x0) (dblEnv 3 4 5) s.mem) (by decide) (by decide) ?hv fun s₁ h3 h12 _ hm _ hw => ?_
  case hv => lit_decide
  obtain ⟨tr, t, he, k, b, sm, b3, b4, b5, e⟩ := dblOps_ok 3 4 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (scr_of h h3 h12 hw) (hm ▸ h.env) (hm ▸ hz)
  refine ⟨tr, t, he, k.regs.1, k.regs.2.1, k.regs.2.2, b, hm ▸ sm, b3, b4, b5, hm ▸ e, hm ▸ k.mem⟩

/-- **Addition** of slots 6–8 to slots 3–5, as a function. -/
theorem addFn_ok {s : State} (h : FnPre s) (hz : Bnd Mb s.mem (s.gpr .x0) (slot 19)) :
    WP isa Point56.addFn s fun u => FnPost false rclob s u (PtMem (s.gpr .x0) (genEnv 3 4 5 6 7 8) s.mem) := by
  unfold Point56.addFn FnPost
  refine asFn_ok (rs := rclob) (Q := PtMem (s.gpr .x0) (genEnv 3 4 5 6 7 8) s.mem) (by decide) (by decide) ?hv fun s₁ h3 h12 _ hm _ hw => ?_
  case hv => lit_decide
  obtain ⟨tr, t, he, k, b, sm, b3, b4, b5, e⟩ := addOps_ok 3 4 5 6 7 8 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (scr_of h h3 h12 hw) (hm ▸ h.env) (hm ▸ hz)
  refine ⟨tr, t, he, k.regs.1, k.regs.2.1, k.regs.2.2, b, hm ▸ sm, b3, b4, b5, hm ▸ e, hm ▸ k.mem⟩

/-- **The square root's power**, slot 12 to slot 21, as a function. -/
theorem powFn_ok {s : State} (h : FnPre s) :
    WP isa Point56.powFn s fun u => FnPost true Point56.pclob s u (PowMem (s.gpr .x0) s.mem) := by
  unfold Point56.powFn FnPost
  refine asFn_ok (rs := Point56.pclob) (Q := PowMem (s.gpr .x0) s.mem) (by decide) (by decide) ?hv
    fun s₁ h3 h12 _ hm _ hw => ?_
  case hv => lit_decide
  obtain ⟨tr, t, he, k, b, e, f⟩ := root_spec (s.gpr .x0) s₁ (scr_of h h3 h12 hw) (hm ▸ h.env)
  exact ⟨tr, t, he, k.1, k.2.1, k.2.2, b, hm ▸ e, hm ▸ f⟩

end VG.Proof.Ed448.AArch64.Point56

end

/-!
# Ed448 on AArch64: calls of the functions

Untrusted: everything here is checked by Lean. `fnCall_ok`: a call (`fnCall`,
with `ws` from `x3`) of a function proven as `doubleFn_ok`, `addFn_ok` and
`powFn_ok` are, from the register-resident arithmetic's state (`Scr`, every
slot's limbs below `Ib`), keeps what a field operation keeps but `x30`
(`CKeep`) and ends in the function's memory. The call runs on the working
space alone (`WP.call`, with the function's own proof as its contract, `fnK`).

`doubleCall_ok`, `addCall_ok` and `powCall_ok`: the calls, as the inlined code
(`dblOps_ok`, `addOps_ok`, `root_spec`).
-/

@[expose] public section

namespace VG.Proof.Ed448.AArch64.Point56

open VG VG.AArch64 VG.Impl.Ed448.AArch64
open VG.Impl.X448.AArch64 (slot ACC)
open VG.Proof.X448.AArch64 (Scr Keeps Outside2 ofs)
open VG.Proof.X448.AArch64.Weak (Index Env)
open VG.Proof.X448.AArch64.Fast (BEnv Bnd Same fclob)
open VG.Proof.Curve448.AArch64.Fast (Mb Ib)
open VG.Proof.X448.AArch64.Base (genEnv temps)
open VG.Proof.Ed448.AArch64.Window (dblEnv)

theorem genEnv_pt (e : Env) :
    VG.Proof.X448.AArch64.Base.pt (genEnv 3 4 5 6 7 8 e) 3 4 5 =
      VG.Proof.X448.AArch64.Base.genPt (VG.Proof.X448.AArch64.Base.pt e 3 4 5)
        (VG.Proof.X448.AArch64.Base.pt e 6 7 8) (e 19) := rfl

/-- What a call keeps: every register but `rs` (`x1`, `x30` and the field operations' (`fclob`, which has
`x0`, `x16` and `x17`), the stack pointer, the memory outside the slots and the products'
coefficients, and the low halves of `v8`–`v15`. -/
structure CKeep (base : Addr) (s t : State) (rs : List Reg := .x1 :: .x30 :: fclob) : Prop where
  regs : Keeps rs s t
  sp : t.sp = s.sp
  mem : Outside2 base 64 2816 ACC 1152 s.mem t.mem
  v : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64

theorem CKeep.scr {base : Addr} {s t : State} {rs : List Reg} (h : CKeep base s t rs) (hs : Scr s base)
    (hr : .x3 ∉ rs ∧ .x12 ∉ rs := by decide) : Scr t base := hs.of_keeps h.regs hr

/-- The contract of a call, from the function's own proof: from `ws` (`base`) in `x0` and every
slot's limbs below `Ib`, and `P` of the memory, `FnPost` with `Q` of the memories. -/
def fnK (c : Bool) (rs : List Reg) (base : Addr) (P : Mem → Prop) (Q : Mem → Mem → Prop) :
    Contract isa where
  pre t := t.rd = [] ∧ t.wr = [⟨base, 8192⟩] ∧ t.gpr .x0 = base ∧ base.toNat + 8192 ≤ 2 ^ 64 ∧
    BEnv t.mem base ∧ P t.mem
  post t t' := FnPost c rs t t' (Q t.mem)
  pub _ _ := True

/-- **A call** of a function `fn` that, from `ws` (`base`) in `x0`, every slot's limbs below
`Ib` and `P` of the memory, ends in `FnPost` with `Q` of the memories, which keeps the memory
outside the slots and the products' coefficients. -/
theorem fnCall_ok {name : String} {c : Bool} {rs : List Reg} {fn : Prog isa} {base : Addr}
    {P : Mem → Prop} {Q : Mem → Mem → Prop}
    {K : List Reg} (hK : ∀ r ∈ [Reg.x0, .x16, .x17, .x30], r ∈ K) (hrs : ∀ r, r ∉ K → r ∉ rs ∨ r ∈ (keptRegs c).map Prod.fst)
    (hpk : ∀ r ∈ preserved, r ∉ rs ∨ r ∈ (keptRegs c).map Prod.fst)
    (hfn : ∀ t, FnPre t → t.gpr .x0 = base → P t.mem → WP isa fn t fun u => FnPost c rs t u (Q t.mem))
    (hframe : ∀ m m', Q m m' → Outside2 base 64 2816 ACC 1152 m m')
    (hkv : fn.allInstrs keepsV = true) (hnf : fn.noFrames = true)
    {s : State} (hs : Scr s base) (hb : BEnv s.mem base) (hp : P s.mem) :
    WP isa (fnCall name fn) s fun t => CKeep base s t K ∧ Q s.mem t.mem := by
  have hpres : ∀ r ∈ preserved, (r ∉ rs ∨ r ∈ (keptRegs c).map Prod.fst) ∧ r ≠ .x3 ∧ r ≠ .x12 :=
    fun r hr => ⟨hpk r hr, by revert hr; cases r <;> decide,
      by revert hr; cases r <;> decide⟩
  unfold fnCall
  rw [WP.seq_iff]
  refine WP.of_runBlock ⟨s.write .x .x0 (s.gpr .x3 + BitVec.ofNat 64 0), ?_, ?_⟩
  · simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
      show (0 : Nat) < 4096 from by decide, ite_true, BitVec.setWidth_eq]
  generalize hs1 : s.write .x .x0 (s.gpr .x3 + BitVec.ofNat 64 0) = s1
  have g0 : s1.gpr .x0 = base := by
    rw [← hs1, RegUpd.gpr_write_self, BitVec.setWidth_eq, BitVec.add_zero, hs.x3]
  have gk : ∀ r, r ≠ .x0 → s1.gpr r = s.gpr r := fun r hr => by
    rw [← hs1, RegUpd.gpr_write_of_ne _ _ _ hr]
  have m1 : s1.mem = s.mem := by rw [← hs1]; rfl
  have r1 : s1.rd = s.rd := by rw [← hs1]; rfl
  have w1 : s1.wr = s.wr := by rw [← hs1]; rfl
  have sp1 : s1.sp = s.sp := by rw [← hs1]; rfl
  have v1 : s1.v = s.v := by rw [← hs1]; rfl
  have hcov : Covers [⟨base, 8192⟩] s1.wr := Covers.of_mem fun r hr => by
    rw [List.mem_singleton.mp hr, w1]; exact hs.wr
  refine WP.callV (k := fnK c rs base P Q) (rd := []) (wr := [⟨base, 8192⟩]) ?hv
    ⟨rfl, rfl, by rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), g0], hs.nowrap,
      by rw [State.withRegions_mem, State.callEntry_mem, m1]; exact hb,
      by rw [State.withRegions_mem, State.callEntry_mem, m1]; exact hp⟩
    (Covers.right hcov) hcov ?_ hnf
  case hv =>
    intro t ⟨_, hwr, hx0, hn, hbt, hpt⟩
    have fp : FnPre t := ⟨by rw [hwr, hx0]; exact List.mem_singleton_self _, by rw [hx0]; exact hn,
      by rw [hx0]; exact hbt⟩
    obtain ⟨tr, t', he, hpost, hv⟩ := WP.preservedV (hfn t fp hx0 hpt) hkv
    exact ⟨tr, t', he, ⟨fun r hr => hpost.1 r (hpres r hr).1 (hpres r hr).2.1 (hpres r hr).2.2,
      hpost.2.2.2.2.2.1, hv⟩, hpost⟩
  intro t hrd hwr hsp _ _ _ hv ⟨hg, h3, h12, _, _, _, hq⟩
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, m1] at hg h3 h12 hq
  refine ⟨⟨⟨fun r hr => ?_, by rw [hrd, r1], by rw [hwr, w1]⟩, by rw [hsp, sp1], hframe _ _ hq,
    fun r hr => by rw [hv r hr, v1]⟩, hq⟩
  by_cases e3 : r = .x3
  · subst e3; rw [h3, State.callEntry_gpr _ (by decide), g0, hs.x3]
  by_cases e12 : r = .x12
  · subst e12; rw [h12, hs.mask]
  have hl : r ∉ VG.AArch64.linkRegs := by
    simp only [VG.AArch64.linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> exact hr (hK _ (by decide))
  have h0 : r ≠ .x0 := fun h => by subst h; exact hr (hK _ (by decide))
  rw [hg r (hrs r hr) e3 e12, State.callEntry_gpr _ hl, gk r h0]

/-- **A call of `vg_ed448_r56_point_double`**, as the inlined doubling. -/
theorem doubleCall_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base)
    (hz : Bnd Mb s.mem base (slot 5)) :
    WP isa Point56.doubleCall s fun t => CKeep base s t ∧ PtMem base (dblEnv 3 4 5) s.mem t.mem :=
  fnCall_ok (c := false) (rs := Point56.rclob) (K := .x1 :: .x30 :: fclob) (P := fun m => Bnd Mb m base (slot 5)) (by decide) (fun r hr => .inl hr) (by decide)
    (fun t ht h0 hp => by
      refine WP.mono (doubleFn_ok ht (by rw [h0]; exact hp)) fun u hu => ?_
      rw [h0] at hu; exact hu)
    (fun m m' hq => hq.2.2.2.2.2.2) doubleFn_keepsV
    (by decide +kernel) hs hb hz

/-- **A call of `vg_ed448_r56_point_add`**, as the inlined addition. -/
theorem addCall_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base)
    (hz : Bnd Mb s.mem base (slot 19)) :
    WP isa Point56.addCall s fun t => CKeep base s t ∧ PtMem base (genEnv 3 4 5 6 7 8) s.mem t.mem :=
  fnCall_ok (c := false) (rs := Point56.rclob) (K := .x1 :: .x30 :: fclob) (P := fun m => Bnd Mb m base (slot 19)) (by decide) (fun r hr => .inl hr) (by decide)
    (fun t ht h0 hp => by
      refine WP.mono (addFn_ok ht (by rw [h0]; exact hp)) fun u hu => ?_
      rw [h0] at hu; exact hu)
    (fun m m' hq => hq.2.2.2.2.2.2) addFn_keepsV
    (by decide +kernel) hs hb hz

/-- **A call of `vg_gf448_r56_pow_p34`**, as the inlined power. -/
theorem powCall_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BEnv s.mem base) :
    WP isa Point56.powCall s fun t => CKeep base s t (.x30 :: fclob) ∧ PowMem base s.mem t.mem :=
  fnCall_ok (c := true) (rs := Point56.pclob) (K := .x30 :: fclob) (P := fun _ => True) (by decide) (fun r hr => by
      by_cases h19 : r = .x19
      · exact .inr (by rw [h19]; decide)
      refine .inl fun h' => hr ?_
      simp only [Point56.pclob, List.mem_cons] at h' ⊢
      rcases h' with h' | h' | h'
      · exact .inl h'
      · exact absurd h' h19
      · exact .inr h')
    (by decide)
    (fun t ht h0 _ => by
      refine WP.mono (powFn_ok ht) fun u hu => ?_
      rw [h0] at hu; exact hu)
    (fun m m' hq p h1 h2 => hq.2.2 p (by omega_using [h1]) h2) powFn_keepsV
    (by decide +kernel) hs hb trivial

end VG.Proof.Ed448.AArch64.Point56
