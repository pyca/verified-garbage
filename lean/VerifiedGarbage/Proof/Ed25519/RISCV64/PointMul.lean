module

import VerifiedGarbage.Proof.Ed25519.ScalarBytes
import VerifiedGarbage.Proof.Ed25519.Bytes
import VerifiedGarbage.Proof.X25519.RISCV64.Invert
import VerifiedGarbage.Proof.X25519.RISCV64.Bits
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Ed25519.RISCV64.PointPowers
public import VerifiedGarbage.Proof.Ed25519.ScalarMul
public import VerifiedGarbage.Spec.Ed25519.Contract
public import VerifiedGarbage.Proof.Ed25519.RISCV64.Field
public import VerifiedGarbage.Impl.Ed25519.RISCV64.PointMul
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.X25519.RISCV64.Cswap
import VerifiedGarbage.Proof.Framework.RISCV64.Call
public import VerifiedGarbage.Proof.Framework.RISCV64.Inline
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Ed25519.DblPoint
meta import VerifiedGarbage.Proof.Ed25519.ScalarBytes
meta import VerifiedGarbage.Proof.Ed25519.Bytes
meta import VerifiedGarbage.Proof.X25519.RISCV64.Invert
meta import VerifiedGarbage.Proof.X25519.RISCV64.Bits
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Ed25519.RISCV64.PointPowers
meta import VerifiedGarbage.Proof.Ed25519.ScalarMul
meta import VerifiedGarbage.Spec.Ed25519.Contract
meta import VerifiedGarbage.Proof.Ed25519.RISCV64.Field
meta import VerifiedGarbage.Impl.Ed25519.RISCV64.PointMul
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.X25519.RISCV64.Cswap
meta import VerifiedGarbage.Proof.Framework.RISCV64.Call
meta import VerifiedGarbage.Proof.Framework.RISCV64.Inline
meta import VerifiedGarbage.Proof.Framework.Semantics
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Ed25519.DblPoint
meta import VerifiedGarbage.Proof.Framework.RISCV64.Lit

/-! ### `Ed25519.RISCV64.PointAccumulate`, which this module and modules that import it used -/

section

/-!
# Ed25519 on RISCV64: selecting a point back by a mask

The accumulator saved in slots 17–20 restored (`env_restorePoint`), and a
slot replaced by another's value under a mask (`cswapSlot_ok`, `sel_V`).
-/

@[expose] public section

namespace VG.Proof.Ed25519.RISCV64

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ed25519.RISCV64 VG.Proof.X25519.RISCV64
open VG.Proof.X25519
open VG.Impl.X25519.RISCV64 (cswap)

section
variable {b : Addr}

theorem env_restorePoint (e : Env) : point (evalOps restorePointOps e) 0 1 2 3 = point e 17 18 19 20 ∧
    point (evalOps restorePointOps e) 17 18 19 20 = point e 17 18 19 20 ∧ evalOps restorePointOps e 16 = e 16 ∧
    point (evalOps restorePointOps e) 4 5 6 7 = point e 4 5 6 7 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sel_V {m m' : Mem} {a c : Nat} {sw : Nat} (hsw : sw ≤ 1)
    (h : ∀ j < 8, limb m' b a j = sel sw (limb m b a j) (limb m b c j)) :
    V m' b a = sel sw (V m b a) (V m b c) := by
  unfold V
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsw with rfl | rfl
  · exact val32_congr fun j hj => by rw [h j hj]; rfl
  · exact val32_congr fun j hj => by rw [h j hj]; rfl

theorem sel_toFe {sw : Nat} {x y : Nat} : Proof.X25519.toFe (sel sw x y) = sel sw (Proof.X25519.toFe x) (Proof.X25519.toFe y) := by
  unfold sel; split <;> rfl

/-- A conditional swap of two slots, by the mask `0 - sw` in `t0`. -/
theorem cswapSlot_ok {s : State} (hc : Ctx8 b s) {sw : Nat} (hsw : sw ≤ 1) (h11 : s.gpr .t0 = 0 - BitVec.ofNat 64 sw)
    (a c : Slot) (hac : a ≠ c) :
    WP isa (.block (cswap (offset a) (offset c))) s fun t =>
      Rest [.a2, .a4, .a5] s t ∧ Frame [FA b] s.mem t.mem ∧
      env t.mem b a = sel sw (env s.mem b a) (env s.mem b c) ∧ env t.mem b c = sel sw (env s.mem b c) (env s.mem b a) ∧
      ∀ i : Slot, i ≠ a → i ≠ c → env t.mem b i = env s.mem b i := by
  have ha := slot_range a
  have hc' := slot_range c
  have hsep : offset a + 32 ≤ offset c ∨ offset c + 32 ≤ offset a := by
    have : a.val ≠ c.val := fun e => hac (Fin.ext e)
    simp only [offset]; omega_arith
  refine WP.mono (cswap_ok (by omega_arith) (by omega_arith) hsep (by simp only [offset]; omega_using [])
    (by simp only [offset]; omega_using []) hc.ctx hsw h11) fun t ht => ⟨ht.rest, ?_, ?_, ?_, fun i hia hic => ?_⟩
  · refine ht.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.sub _ (by omega_arith) (by omega_arith)
    · exact Offset.sub _ (by omega_arith) (by omega_arith)
  · unfold env FS; rw [sel_V hsw ht.lx, sel_toFe]
  · unfold env FS; rw [sel_V hsw ht.ly, sel_toFe]
  · have hi := slot_range i
    have h1 : i.val ≠ a.val := fun e => hia (Fin.ext e)
    have h2 : i.val ≠ c.val := fun e => hic (Fin.ext e)
    refine env_keep ht.frame i fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.disjoint _ (by simp only [offset] at *; omega_arith) (by omega_arith) (by omega_arith)
    · exact Offset.disjoint _ (by simp only [offset] at *; omega_arith) (by omega_arith) (by omega_arith)

end

end VG.Proof.Ed25519.RISCV64

end

end

/-!
# Ed25519 on RISCV64: the frames of scalar multiplication

What a batch and the multiplication write (`batchW`, `batchR`, `pmulW`),
inside the working space (`bytes_ws`), and a constant point stored in the
slots (`env_constPoint`).
-/

@[expose] public section

namespace VG.Proof.Ed25519.RISCV64

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ed25519.RISCV64 VG.Proof.X25519.RISCV64
open VG.Proof.X25519
open VG.Impl.X25519.RISCV64 (cswap)
open VG.Proof.Ed25519 (powerPoint after)

section
variable {b : Addr}

/-- What a batch writes: the field area, the table of its powers and its bits. -/
abbrev batchW (b : Addr) : List Region := [FA b, ⟨b + BitVec.ofNat 64 5728, 2048⟩, ⟨b + BitVec.ofNat 64 BITSB, 16⟩]

/-- The registers a batch writes. -/
abbrev batchR : List Reg := .a5 :: .s0 :: .s1 :: .s2 :: .s6 :: fclob

theorem bytes_ws {m m' : Mem} {rs : List Region} (hf : Frame rs m m') (hs : ∀ r ∈ rs, Region.Sub r ⟨b, 8192⟩)
    {p : Addr} {nb : Nat} (hd : (⟨p, nb⟩ : Region).Disjoint ⟨b, 8192⟩) (hn : nb ≤ 64) {i : Nat} (hi : i < nb) :
    m' (p + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i) :=
  hf _ fun r hr hc => hd _ (Offset.contains_base _ (by omega_arith) (by omega_arith)) (hs r hr _ hc)

/-- What the multiplication writes: a batch's regions and the table of checkpoints. -/
abbrev pmulW (b : Addr) : List Region := ⟨b + BitVec.ofNat 64 1632, 4096⟩ :: batchW b

theorem env_constPoint (e : Env) (p : Spec.Ed25519.Point) :
    point (evalOps (constPointOps p) e) 0 1 2 3 = p ∧ evalOps (constPointOps p) e 16 = e 16 := ⟨rfl, rfl⟩

end

end VG.Proof.Ed25519.RISCV64

/-!
# Ed25519 on RISCV64: calls of the field programs, and the doubling

A call of a field program without nested calls has the inline program's
contract (`fieldCall_ok`); `vg_ed25519_verify_double_xyz`, which the
verification's windows and the comb call, is `dblOpsXYZ` (`doubleXYZCall_ok`),
the double's `X`, `Y` and `Z` (`dblOpsXYZ_eval`), keeping the slots it does not
write (`dblOpsXYZ_keep`).
-/

@[expose] public section

namespace VG.Proof.Ed25519.RISCV64

materialize_code VG.Impl.Ed25519.RISCV64.doubleXYZ

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ed25519.RISCV64 VG.Proof.X25519.RISCV64
open VG.Proof.Ed25519 (dblPoint)

/-- Slots `ops` does not write keep their elements. -/
theorem evalOps_keep (ops : List FieldOp) (e : Env) (i : Slot)
    (h : ∀ op ∈ ops, match op with
      | .copy o _ | .const o _ | .mul o _ _ | .mulc o _ _ | .add o _ _ | .sub o _ _ => o ≠ i) :
    evalOps ops e i = e i := by
  induction ops generalizing e with
  | nil => rfl
  | cons op ops ih =>
    simp only [evalOps, List.foldl_cons] at ih ⊢
    rw [ih _ fun op' h' => h op' (List.mem_cons_of_mem _ h')]
    obtain hop := h op List.mem_cons_self
    cases op <;> simp only [evalOp] at hop ⊢ <;> exact Fun.update_of_ne (Ne.symm hop) _ _

/-- `dblOpsXYZ` leaves `T` as it was and the double's `X`, `Y` and `Z`. -/
theorem dblOpsXYZ_eval (e : Env) : point (evalOps dblOpsXYZ e) 0 1 2 3 =
    { dblPoint (point e 0 1 2 3) with T := e 3 } := rfl

theorem dblOpsXYZ_keep (e : Env) (i : Slot) (hi : 4 ≤ i.val ∧ i.val < 8 ∨ 15 ≤ i.val) :
    evalOps dblOpsXYZ e i = e i :=
  evalOps_keep _ e i fun op hop => by
    simp only [dblOpsXYZ, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact fun h => by subst h; revert hi; decide

/-- A doubling reads only `X`, `Y` and `Z`. -/
theorem dblPoint_T (p : Spec.Ed25519.Point) (t : Spec.X25519.Fe) : dblPoint { p with T := t } = dblPoint p := rfl

/-- A call of a field program without nested calls has the inline field contract. -/
theorem fieldCall_ok (name : String) (ops : List FieldOp)
    (hn : (fieldCode ops).noCalls = true)
    (hra : (fieldCode ops).allInstrs (fun i => dstOf i != some .ra) = true)
    {s : State} {b : Addr} (hc : Ctx b s) (hw : WS b s) :
    WP isa (.call name (fieldCode ops)) s fun t =>
      Keep b s t ∧ env t.mem b = evalOps ops (env s.mem b) := by
  have ce : Ctx b s.callEntry :=
    ⟨by rw [State.callEntry_gpr _ (by decide)]; exact hc.a3, hc.al,
      by intro d n hd; rw [State.callEntry_wr]; exact hc.wr d n hd⟩
  have we : WS b s.callEntry := by simpa only [WS, State.callEntry_wr] using hw
  obtain ⟨trace, t, he, kt, et⟩ := fieldCode_ok ops ce we
  have keepRa : t.gpr .ra = s.callEntry.gpr .ra := Exec.gpr (fun i hi => by
    have h := List.all_eq_true.mp (by rw [← Code.allInstrs_eq]; exact hra) i hi
    simpa using h) he (.inl hn)
  have retok : isa.ret s.callEntry t = some t := by
    simp only [isa, ret, keepRa, ite_true]
  refine ⟨_, t, Exec.call (call_callEntry s) he retok, ⟨⟨?_, kt.rest.rd, kt.rest.wr, kt.rest.sp⟩,
    kt.frame⟩, ?_⟩
  · intro r hr
    rw [kt.rest.gpr r hr, State.callEntry_gpr]
    exact fun hl => hr (by
      simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  · simpa only [State.callEntry_mem] using et

/-- A call of `vg_ed25519_verify_double_xyz`: `dblOpsXYZ`. -/
theorem doubleXYZCall_ok {s : State} {b : Addr} (hc : Ctx b s) (hw : WS b s) :
    WP isa (.call "vg_ed25519_verify_double_xyz" doubleXYZ) s fun t =>
      Keep b s t ∧ env t.mem b = evalOps dblOpsXYZ (env s.mem b) :=
  fieldCall_ok _ _ (by show doubleXYZ.noCalls = true; lit_decide)
    (by show doubleXYZ.allInstrs _ = true; lit_decide) hc hw

end VG.Proof.Ed25519.RISCV64
