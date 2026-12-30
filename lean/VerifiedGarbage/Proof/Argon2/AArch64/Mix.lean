module

public import VerifiedGarbage.Proof.Argon2.Spec
public import VerifiedGarbage.Impl.Argon2.AArch64.Compress
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64

/-! # Argon2's permutation P on ARM64, in general and in vector registers -/

@[expose] public section

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Impl.Argon2.AArch64

theorem low32 (x : BitVec 64) :
    (x.setWidth 32).setWidth 64 = x &&& 0xffffffff := by
  rw [BitVec.setWidth_eq_append (by decide)]
  exact (BitVec.and_setWidth_allOnes 32 32 x).symm

theorem addMul_value (a b : BitVec 64) :
    a + (a.setWidth 32).setWidth 64 * (b.setWidth 32).setWidth 64 +
      (b + (a.setWidth 32).setWidth 64 * (b.setWidth 32).setWidth 64) =
      Spec.Argon2.addMul a b := by
  rw [low32, low32, Spec.Argon2.addMul, BitVec.mul_assoc]
  generalize (a &&& 0xffffffff) * (b &&& 0xffffffff) = p
  grind

theorem addMul_ok {a b t : Reg} (hat : a ≠ t) (hbt : b ≠ t) (s : State) :
    WP isa (.block (addMul a b t)) s fun u =>
      u.gpr a = Spec.Argon2.addMul (s.gpr a) (s.gpr b) ∧
      (∀ r, r ≠ a → r ≠ t → u.gpr r = s.gpr r) ∧
      u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.v = s.v := by
  apply WP.of_runBlock
  simp only [addMul, runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
    RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne _ _ _ hat.symm, RegUpd.gpr_write_of_ne _ _ _ hat,
    RegUpd.gpr_write_of_ne _ _ _ hbt, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.v_write,
    Option.some.injEq, exists_eq_left', BitVec.setWidth_eq]
  refine ⟨addMul_value _ _, ?_, trivial, trivial, trivial, trivial⟩
  intro r h1 h2
  rw [RegUpd.gpr_write_of_ne _ _ _ h1, RegUpd.gpr_write_of_ne _ _ _ h1,
    RegUpd.gpr_write_of_ne _ _ _ h2]

theorem addMulOnce_value (a b : BitVec 64) :
    a + b + (a.setWidth 32).setWidth 64 * (b.setWidth 32).setWidth 64 +
      (a.setWidth 32).setWidth 64 * (b.setWidth 32).setWidth 64 =
      Spec.Argon2.addMul a b := by
  rw [low32, low32, Spec.Argon2.addMul, BitVec.mul_assoc]
  generalize (a &&& 0xffffffff) * (b &&& 0xffffffff) = p
  grind

/-- The single-product form has the same modular arithmetic and frame. -/
theorem addMulOnce_ok {a b t : Reg} (hat : a ≠ t) (hbt : b ≠ t) (s : State) :
    WP isa (.block (addMulOnce a b t)) s fun u =>
      u.gpr a = Spec.Argon2.addMul (s.gpr a) (s.gpr b) ∧
      (∀ r, r ≠ a → r ≠ t → u.gpr r = s.gpr r) ∧
      u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.v = s.v := by
  apply WP.of_runBlock
  simp only [addMulOnce, runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
    RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne _ _ _ hat.symm, RegUpd.gpr_write_of_ne _ _ _ hat,
    RegUpd.gpr_write_of_ne _ _ _ hbt, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.v_write,
    Option.some.injEq, exists_eq_left', BitVec.setWidth_eq]
  refine ⟨addMulOnce_value _ _, ?_, trivial, trivial, trivial, trivial⟩
  intro r h1 h2
  rw [RegUpd.gpr_write_of_ne _ _ _ h1, RegUpd.gpr_write_of_ne _ _ _ h1,
    RegUpd.gpr_write_of_ne _ _ _ h1, RegUpd.gpr_write_of_ne _ _ _ h2]

/-- A register XOR followed by one of GB's rotations. -/
theorem xorRotate_ok {a d : Reg} (n : Nat)
    (hn : 1 ≤ n) (hn' : n ≤ 63) (s : State) :
    WP isa (.block [.logic .eor .x d d a, .ror .x d d n]) s fun t =>
      t.gpr d = (s.gpr d ^^^ s.gpr a).rotateRight n ∧
      (∀ r, r ≠ d → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.v = s.v := by
  apply WP.of_runBlock
  have h64 : n < 64 := by omega
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
    h64, ite_true, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.v_write,
    BitVec.setWidth_eq]
  exact ⟨trivial, fun r hr => by simp only [hr, ite_false], trivial, trivial, trivial, trivial⟩

theorem lane_ne_x17 (j : Fin 16) : lane j ≠ .x17 := by revert j; decide

end VG.Proof.Argon2.AArch64

/-! ## Interleaved schedules -/

namespace VG.Proof.Argon2.AArch64.Schedule

open VG VG.AArch64 VG.Impl.Argon2.AArch64

/-- A complete addition consumes the shared temporary before another chain
uses it; rotations never read that temporary. -/
inductive Op where
  | add (a b : Reg)
  | addOnce (a b : Reg)
  | rotate (d a : Reg) (n : Nat)
  deriving DecidableEq

def lower : Op → List Instr
  | .add a b => addMul a b .x17
  | .addOnce a b => addMulOnce a b .x17
  | .rotate d a n => [.logic .eor .x d d a, .ror .x d d n]

def Good : Op → Prop
  | .add a b | .addOnce a b => a ≠ .x17 ∧ b ≠ .x17
  | .rotate d a n => d ≠ .x17 ∧ a ≠ .x17 ∧ 1 ≤ n ∧ n ≤ 63

def step (f : Reg → BitVec 64) : Op → Reg → BitVec 64
  | .add a b | .addOnce a b => fun r => if r = a then Spec.Argon2.addMul (f a) (f b) else f r
  | .rotate d a n => fun r => if r = d then (f d ^^^ f a).rotateRight n else f r

def run (ops : List Op) (f : Reg → BitVec 64) := ops.foldl step f

def Rel (f : Reg → BitVec 64) (s : State) := ∀ r, r ≠ .x17 → s.gpr r = f r

theorem one_ok (op : Op) (hg : Good op) (f : Reg → BitVec 64) (s : State)
    (hr : Rel f s) :
    WP isa (.block (lower op)) s fun t =>
      Rel (step f op) t ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.v = s.v := by
  cases op with
  | add a b =>
    refine (addMul_ok hg.1 hg.2 s).mono ?_
    rintro t ⟨ha, hk, hm, hrd, hwr, hv⟩
    refine ⟨?_, hm, hrd, hwr, hv⟩
    · intro r hrt
      by_cases h : r = a
      · subst r; simpa only [step, ite_true, hr _ hg.1, hr _ hg.2] using ha
      · simpa only [step, h, ite_false] using (hk r h hrt).trans (hr r hrt)
  | addOnce a b =>
    refine (addMulOnce_ok hg.1 hg.2 s).mono ?_
    rintro t ⟨ha, hk, hm, hrd, hwr, hv⟩
    refine ⟨?_, hm, hrd, hwr, hv⟩
    · intro r hrt
      by_cases h : r = a
      · subst r; simpa only [step, ite_true, hr _ hg.1, hr _ hg.2] using ha
      · simpa only [step, h, ite_false] using (hk r h hrt).trans (hr r hrt)
  | rotate d a n =>
    refine (xorRotate_ok n hg.2.2.1 hg.2.2.2 s).mono ?_
    rintro t ⟨hd, hk, hm, hrd, hwr, hv⟩
    refine ⟨?_, hm, hrd, hwr, hv⟩
    · intro r hrt
      by_cases h : r = d
      · subst r; simpa only [step, ite_true, hr _ hg.1, hr _ hg.2.1] using hd
      · simpa only [step, h, ite_false] using (hk r h).trans (hr r hrt)
theorem list_ok (ops : List Op) (hg : ∀ op ∈ ops, Good op)
    (f : Reg → BitVec 64) (s : State) (hr : Rel f s) :
    WP isa (.block (ops.flatMap lower)) s fun t =>
      Rel (run ops f) t ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.v = s.v := by
  induction ops generalizing f s with
  | nil => exact WP.block_nil ⟨hr, rfl, rfl, rfl, rfl⟩
  | cons op ops ih =>
    rw [List.flatMap_cons]
    apply WP.block_append
    refine (one_ok op (hg op (List.mem_cons_self ..)) f s hr).mono ?_
    rintro t ⟨ht, hm, hrd, hwr, hv⟩
    refine (ih (fun op ho => hg op (List.mem_cons_of_mem _ ho)) (step f op) t ht).mono ?_
    rintro u ⟨hu, hm', hrd', hwr', hv'⟩
    exact ⟨hu, hm'.trans hm, hrd'.trans hrd, hwr'.trans hwr, hv'.trans hv⟩

inductive Expr where
  | reg (r : Reg)
  | add (a b : Expr)
  | rotate (d a : Expr) (n : Nat)
  deriving DecidableEq

def Expr.eval (f : Reg → BitVec 64) : Expr → BitVec 64
  | .reg r => f r
  | .add a b => Spec.Argon2.addMul (a.eval f) (b.eval f)
  | .rotate d a n => (d.eval f ^^^ a.eval f).rotateRight n

def symStep (f : Reg → Expr) : Op → Reg → Expr
  | .add a b | .addOnce a b => fun r => if r = a then .add (f a) (f b) else f r
  | .rotate d a n => fun r => if r = d then .rotate (f d) (f a) n else f r

def symRun (ops : List Op) (f : Reg → Expr) := ops.foldl symStep f

theorem symbolic_correct (ops : List Op) (input f : Reg → BitVec 64)
    (sf : Reg → Expr) (h : ∀ r, f r = (sf r).eval input) :
    ∀ r, run ops f r = (symRun ops sf r).eval input := by
  induction ops generalizing f sf with
  | nil => exact h
  | cons op ops ih =>
    apply ih
    intro r
    cases op <;> simp only [step, symStep] <;> split <;> simp_all only [Expr.eval]

def halfOps (a b c d : Reg) (r1 r2 : Nat) : List Op :=
  [.add a b, .rotate d a r1, .add c d, .rotate b c r2]

def gbOps (q : Reg × Reg × Reg × Reg) : List Op :=
  let (a,b,c,d) := q
  halfOps a b c d 32 24 ++ halfOps a b c d 16 63

def chainOp (i : Nat) (a b : Reg) : Op :=
  if i % 2 = 1 then .addOnce a b else .add a b

def halfGroup (qs : List (Reg × Reg × Reg × Reg)) (r1 r2 : Nat) : List Op :=
  qs.zipIdx.map (fun ((a,b,_,_),i) => chainOp i a b) ++
  qs.map (fun (a,_,_,d) => .rotate d a r1) ++
  qs.zipIdx.map (fun ((_,_,c,d),i) => chainOp i c d) ++
  qs.map (fun (_,b,c,_) => .rotate b c r2)

def groupOps (qs : List (Reg × Reg × Reg × Reg)) : List Op :=
  halfGroup qs 32 24 ++ halfGroup qs 16 63

def serialOps := (columns ++ diagonals).flatMap gbOps

def scheduledOps := groupOps columns ++ groupOps diagonals

instance (op : Op) : Decidable (Good op) := by
  cases op <;> dsimp only [Good] <;> infer_instance

theorem good_scheduled : ∀ op ∈ scheduledOps, Good op := by
  have h : scheduledOps.all (fun op => decide (Good op)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

/-- Whether two expressions are the same, as a `Bool`. (`DecidableEq`'s answer for two
applications carries a cast along the equation of their arguments, which the kernel reduces by
comparing the arguments as the terms they are.) -/
def Expr.same : Expr → Expr → Bool
  | .reg r, .reg q => decide (r = q)
  | .add a b, .add c d => a.same c && b.same d
  | .rotate d a n, .rotate e c m => decide (n = m) && (d.same e && a.same c)
  | _, _ => false

theorem Expr.eq_of_same {a b : Expr} (h : a.same b = true) : a = b := by
  induction a generalizing b with
  | reg r => cases b <;> simp_all [Expr.same]
  | add a₁ a₂ h₁ h₂ =>
    cases b <;> simp only [Expr.same, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [h₁ h.1, h₂ h.2]
  | rotate d a n h₁ h₂ =>
    cases b <;> simp only [Expr.same, Bool.and_eq_true, Bool.false_eq_true, decide_eq_true_eq] at h
    rw [h₁ h.2.1, h₂ h.2.2, h.1]

/-- Each half-round is checked separately, keeping the expression trees
small and the proof independent of the numeric values of the lanes. The registers of both
half-rounds are one kernel evaluation, which runs each schedule once. -/
theorem same_group_expressions (diagonal : Bool) : ∀ r : Reg,
    let qs := if diagonal then diagonals else columns
    symRun (groupOps qs) Expr.reg r = symRun (qs.flatMap gbOps) Expr.reg r := by
  have h : ∀ diagonal : Bool, ∀ i < 30,
      (symRun (groupOps (if diagonal then diagonals else columns)) Expr.reg (Reg.ofNat i)).same
        (symRun ((if diagonal then diagonals else columns).flatMap gbOps) Expr.reg (Reg.ofNat i)) =
          true := by decide +kernel
  intro r
  have hr := h diagonal r.ctorIdx (by cases r <;> decide)
  rw [Reg.ofNat_ctorIdx] at hr
  exact Expr.eq_of_same hr

theorem same_group_values (diagonal : Bool) (f : Reg → BitVec 64) (r : Reg) :
    let qs := if diagonal then diagonals else columns
    run (groupOps qs) f r = run (qs.flatMap gbOps) f r := by
  dsimp only
  rw [symbolic_correct _ f f Expr.reg (fun _ => rfl),
    symbolic_correct _ f f Expr.reg (fun _ => rfl), same_group_expressions]

theorem same_values (f : Reg → BitVec 64) (r : Reg) :
    run scheduledOps f r = run serialOps f r := by
  simp only [scheduledOps, serialOps, List.flatMap_append, run, List.foldl_append]
  change run (groupOps diagonals) (run (groupOps columns) f) r =
    run (diagonals.flatMap gbOps) (run (columns.flatMap gbOps) f) r
  have hc : run (groupOps columns) f = run (columns.flatMap gbOps) f :=
    funext (same_group_values false f)
  rw [hc]
  exact same_group_values true _ r

theorem lower_chainOp (i : Nat) (a b : Reg) :
    lower (chainOp i a b) = chainAdd i a b := by
  unfold chainOp chainAdd
  split <;> rfl

theorem lower_rotate (d a : Reg) (n : Nat) :
    lower (.rotate d a n) = [.logic .eor .x d d a, .ror .x d d n] := rfl

theorem lower_halfGroup (qs : List (Reg × Reg × Reg × Reg)) (r1 r2 : Nat) :
    (halfGroup qs r1 r2).flatMap lower = halfGBs qs r1 r2 := by
  simp only [halfGroup, halfGBs, List.flatMap_append, List.flatMap_map,
    lower_chainOp, lower_rotate]

/-- The register that a step changes. -/
def Op.dst : Op → Reg
  | .add a _ | .addOnce a _ => a
  | .rotate d _ _ => d

theorem run_other (ops : List Op) (f : Reg → BitVec 64) (r : Reg) (h : ∀ op ∈ ops, op.dst ≠ r) :
    run ops f r = f r := by
  induction ops generalizing f with
  | nil => rfl
  | cons op ops ih =>
    refine (ih _ fun o ho => h o (List.mem_cons_of_mem _ ho)).trans ?_
    have := (h op (List.mem_cons_self ..)).symm
    cases op <;> simp only [step, Op.dst] at this ⊢ <;> simp only [this, ite_false]

theorem scheduled_dst : ∀ op ∈ scheduledOps, ∃ j, lane j = op.dst := by
  have h : scheduledOps.all (fun op => decide (∃ j, lane j = op.dst)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

/-! ### The specification's P as a run of these steps -/

/-- The registers hold the words of a row or column. -/
def Holds (f : Reg → BitVec 64) (v : Vector Spec.Argon2.Word 16) : Prop := ∀ j : Fin 16, f (lane j) = v[j]

theorem lane_injective : Function.Injective lane := by
  intro i j h
  revert i j
  decide

theorem Holds.set {f : Reg → BitVec 64} {v : Vector Spec.Argon2.Word 16} (h : Holds f v) (a : Fin 16)
    {x y : BitVec 64} (e : x = y) : Holds (fun r => if r = lane a then x else f r) (v.set a y) := by
  intro j
  by_cases hj : j = a
  · subst hj; simp only [↓reduceIte, Fin.getElem_fin, Vector.getElem_set_self, e]
  · have h1 : lane j ≠ lane a := fun h => hj (lane_injective h)
    have h2 : a.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp only [h1, ↓reduceIte, Fin.getElem_fin, Vector.getElem_set, h2]
    exact h j

theorem Holds.gb {f : Reg → BitVec 64} {v : Vector Spec.Argon2.Word 16} (h : Holds f v) (a b c d : Fin 16) :
    Holds (run (gbOps (lane a, lane b, lane c, lane d)) f) (Spec.Argon2.GB v a b c d) := by
  have add {f : Reg → BitVec 64} {v : Vector Spec.Argon2.Word 16} (h : Holds f v) (a b : Fin 16) :
      Holds (step f (.add (lane a) (lane b))) (v.set a (Spec.Argon2.addMul v[a] v[b])) :=
    h.set a (by rw [h a, h b])
  have rot {f : Reg → BitVec 64} {v : Vector Spec.Argon2.Word 16} (h : Holds f v) (d a : Fin 16) (n : Nat) :
      Holds (step f (.rotate (lane d) (lane a) n)) (v.set d ((v[d] ^^^ v[a]).rotateRight n)) :=
    h.set d (by rw [h a, h d])
  have h1 := rot (add (rot (add h a b) d a 32) c d) b c 24
  exact rot (add (rot (add h1 a b) d a 16) c d) b c 63

theorem Holds.permute {f : Reg → BitVec 64} {v : Vector Spec.Argon2.Word 16} (h : Holds f v) :
    Holds (run (diagonals.flatMap gbOps) (run (columns.flatMap gbOps) f)) (Spec.Argon2.permute v) := by
  simp only [diagonals, columns, List.flatMap_cons, List.flatMap_nil, List.append_nil, run, List.foldl_append]
  exact ((((((((h.gb 0 4 8 12).gb 1 5 9 13).gb 2 6 10 14).gb 3 7 11 15).gb 0 5 10 15).gb
    1 6 11 12).gb 2 7 8 13).gb 3 4 9 14)

end VG.Proof.Argon2.AArch64.Schedule

/-! ## P in general registers -/

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Impl.Argon2.AArch64

/-- P on the sixteen registers. -/
theorem permute_ok (s : State) (v : Vector Spec.Argon2.Word 16) (hv : Schedule.Holds s.gpr v) :
    WP isa (.block permute) s fun t =>
      Schedule.Holds t.gpr (Spec.Argon2.permute v) ∧ (∀ r, (∀ j, lane j ≠ r) → r ≠ .x17 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.v = s.v := by
  have h := Schedule.list_ok Schedule.scheduledOps Schedule.good_scheduled s.gpr s (fun _ _ => rfl)
  simp only [Schedule.scheduledOps, List.flatMap_append, Schedule.groupOps, Schedule.lower_halfGroup] at h
  refine h.mono ?_
  rintro t ⟨ht, hm, hrd, hwr, hvec⟩
  refine ⟨fun j => ?_, fun r hl h17 => ?_, hm, hrd, hwr, hvec⟩
  · refine (ht _ (lane_ne_x17 j)).trans ((Schedule.same_values s.gpr _).trans ?_)
    simp only [Schedule.serialOps, List.flatMap_append, Schedule.run, List.foldl_append]
    exact hv.permute j
  · refine (ht r h17).trans (Schedule.run_other _ _ r fun op ho e => ?_)
    obtain ⟨j, hj⟩ := Schedule.scheduled_dst op ho
    exact hl j (hj.trans e)

end VG.Proof.Argon2.AArch64


/-! ## P in vector registers

Each step works on whole registers (`VStep.code_ok`), so a run of steps is one
on pairs of expressions (`Schedule.Expr`), which are compared with those of the
steps of P in general registers. -/

namespace VG.Proof.Argon2.AArch64.Vector

open VG VG.AArch64 VG.Impl.Argon2.AArch64
open Schedule (Expr)

theorem vword_even (x : BitVec 128) (e : Nat) : vword x (2 * e) = (vdword x e).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vword, vdword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    show i < 64 by omega_using [hi], show 32 * (2 * e) = 64 * e by omega_using []]

/-- A function on both words. -/
def lanes2 (f : BitVec 64 → BitVec 64 → BitVec 64) (x y : BitVec 128) : BitVec 128 :=
  ofVDwords (f (vdword x 0) (vdword y 0)) (f (vdword x 1) (vdword y 1))

theorem lanes2_mk (f : BitVec 64 → BitVec 64 → BitVec 64) (a b c d : BitVec 64) :
    lanes2 f (ofVDwords a b) (ofVDwords c d) = ofVDwords (f a c) (f b d) := by
  simp only [lanes2, vdword_ofVDwords_0, vdword_ofVDwords_1]

theorem uzp1_words (x y : BitVec 128) : VPermOp.eval .uzp1 .s4 x y =
    ofVWords ((vdword x 0).setWidth 32) ((vdword x 1).setWidth 32) ((vdword y 0).setWidth 32)
      ((vdword y 1).setWidth 32) := by
  rw [← vword_even x 0, ← vword_even x 1, ← vword_even y 0,
    ← vword_even y 1]
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes]

theorem addMul_twice (a b : BitVec 64) :
    a + b + (a.setWidth 32).setWidth 64 * (b.setWidth 32).setWidth 64 +
      (a.setWidth 32).setWidth 64 * (b.setWidth 32).setWidth 64 = Spec.Argon2.addMul a b :=
  addMulOnce_value a b

theorem ofVBytes_ext {f g : Nat → BitVec 8} (h : ∀ i < 16, f i = g i) : ofVBytes f = ofVBytes g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : i = 8 * (i / 8) + i % 8 := by omega_using []
  rw [e, getLsbD_ofVBytes f (by omega_using [hi]) (Nat.mod_lt _ (by decide)),
    getLsbD_ofVBytes g (by omega_using [hi]) (Nat.mod_lt _ (by decide)), h _ (by omega_using [hi])]

/-- Bytes moved round within each word: a rotation. -/
theorem bytes_rotate (x : BitVec 128) (k : Nat) (hk : k < 8) :
    ofVBytes (fun i => vbyte x (8 * (i / 8) + (i % 8 + k) % 8)) =
      ofVDwords ((vdword x 0).rotateRight (8 * k)) ((vdword x 1).rotateRight (8 * k)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : i = 8 * (i / 8) + i % 8 := by omega_using []
  conv => lhs; rw [e]
  rw [getLsbD_ofVBytes _ (by omega_using [hi]) (Nat.mod_lt _ (by decide)), ofVDwords, BitVec.getLsbD_append]
  have h8 : i % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [vbyte, vdword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_rotateRight, h8, decide_true, Bool.true_and]
  by_cases h : i < 64
  · simp only [h, ite_true]
    by_cases h2 : i < 64 - 8 * k % 64
    · simp only [h2, show 8 * k % 64 + i < 64 by omega_using [h2, hk], decide_true, Bool.true_and]
      exact congrArg _ (by omega_using [h2, hk, h])
    · simp only [h2, show i - (64 - 8 * k % 64) < 64 by omega_using [h], decide_true, Bool.true_and]
      exact congrArg _ (by omega_using [h2, hk, h])
  · simp only [h, ite_false]
    by_cases h2 : i - 64 < 64 - 8 * k % 64
    · simp only [h2, show 8 * k % 64 + (i - 64) < 64 by omega_using [h2, hk], decide_true, Bool.true_and]
      exact congrArg _ (by omega_using [h2, hk, h, hi])
    · simp only [h2, show i - 64 - (64 - 8 * k % 64) < 64 by omega_using [hi], decide_true, Bool.true_and,
        show i - 64 < 64 by omega_using [hi]]
      exact congrArg _ (by omega_using [h2, hk, h, hi])

/-- The masks of the rotations by 24 and by 16. -/
def mask24 : BitVec 128 := ofVDwords 0x0201000706050403 0x0a09080f0e0d0c0b
def mask16 : BitVec 128 := ofVDwords 0x0100070605040302 0x09080f0e0d0c0b0a

theorem mask24_byte : ∀ i < 16, (vbyte mask24 i).toNat = 8 * (i / 8) + (i % 8 + 3) % 8 := by decide +kernel
theorem mask16_byte : ∀ i < 16, (vbyte mask16 i).toNat = 8 * (i / 8) + (i % 8 + 2) % 8 := by decide +kernel

theorem tbl_rotate (x m : BitVec 128) (k : Nat) (hk : k < 8)
    (hm : ∀ i < 16, (vbyte m i).toNat = 8 * (i / 8) + (i % 8 + k) % 8) :
    (ofVBytes fun i => let idx := (vbyte m i).toNat; if idx < 16 then vbyte x idx else 0) =
      ofVDwords ((vdword x 0).rotateRight (8 * k)) ((vdword x 1).rotateRight (8 * k)) := by
  rw [← bytes_rotate x k hk]
  refine ofVBytes_ext fun i hi => ?_
  simp only [hm i hi, show 8 * (i / 8) + (i % 8 + k) % 8 < 16 by omega_using [hi], ite_true]

theorem sri_rotate (t : BitVec 64) :
    (t + t) &&& ~~~(BitVec.allOnes 64 >>> 63) ||| t >>> 63 = t.rotateRight 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2 : t + t = t <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega_using []
  simp only [h2, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  by_cases h : i = 0
  · subst h; simp
  · have h3 : ¬ i < 64 - 63 % 64 := by omega_using [h]
    have h4 : ¬ 63 + i < 64 := by omega_using [h]
    simp [h3, h4, BitVec.getLsbD_of_ge t (63 + i) (by omega_using [h])]

theorem xor_words (x y : BitVec 128) (e : Nat) : vdword (x ^^^ y) e = vdword x e ^^^ vdword y e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [vdword, hi]

/-! ### The steps -/

/-- Everything but vector registers. -/
def Same (s t : State) : Prop :=
  t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr

theorem Same.trans {s t u : State} (h : Same s t) (h' : Same t u) : Same s u :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

/-- The masks are in place. -/
def Masks (s : State) : Prop := s.v .v30 = mask24 ∧ s.v .v31 = mask16

/-- The registers that a step writes. -/
def writes : VStep → List VReg
  | .add a0 a1 _ _ t0 t1 => [a0, a1, t0, t1]
  | .rot _ d0 d1 _ _ t0 t1 => [d0, d1, t0, t1]
  | .ext d _ _ => [d]

def Good : VStep → Prop
  | .add a0 a1 b0 b1 t0 t1 => [a0, a1, b0, b1, t0, t1, .v30, .v31].Nodup
  | .rot n d0 d1 a0 a1 t0 t1 => [d0, d1, a0, a1, t0, t1, .v30, .v31].Nodup ∧ n ∈ [32, 24, 16, 63]
  | .ext d _ _ => d ≠ .v30 ∧ d ≠ .v31

instance (op : VStep) : Decidable (Good op) := by
  cases op <;> dsimp only [Good] <;> infer_instance

def rotXor (n : Nat) (d a : BitVec 64) : BitVec 64 := (d ^^^ a).rotateRight n

/-- One instruction, with the state after it given by what it reads. -/
theorem vop_cons {op : VOp} {is : List Instr} {s : State} {d : VReg} {x : BitVec 128} {Q : State → Prop}
    (h : op.eval s = some (d, x))
    (k : ∀ t, t.v d = x → (∀ r, r ≠ d → t.v r = s.v r) → Same s t → WP isa (.block is) t Q) :
    WP isa (.block (.vop op :: is)) s Q := by
  refine WP.block_cons_iff.mpr ⟨s.setV d x, ?_, k _ (RegUpd.v_setV_self ..) (fun r hr => RegUpd.v_setV_of_ne _ _ hr)
    ⟨rfl, rfl, rfl, rfl⟩⟩
  show (op.eval s).map _ = _
  rw [h]; rfl

theorem eval_uzp1 (s : State) (d n m : VReg) :
    (VOp.perm .uzp1 .s4 d n m).eval s = some (d, VPermOp.eval .uzp1 .s4 (s.v n) (s.v m)) := rfl
/-- The sum of both words. -/
def addv (x y : BitVec 128) : BitVec 128 := lanes2 (· + ·) x y
theorem eval_add (s : State) (d n m : VReg) : (VOp.add .d2 d n m).eval s = some (d, addv (s.v n) (s.v m)) := rfl
theorem eval_eor (s : State) (d n m : VReg) : (VOp.logic .eor d n m).eval s = some (d, s.v n ^^^ s.v m) := rfl
theorem eval_sri (s : State) (d n : VReg) : (VOp.shift .sri .d2 d n 63).eval s =
    some (d, lanes2 (fun x y => x &&& ~~~(BitVec.allOnes 64 >>> 63) ||| y >>> 63) (s.v d) (s.v n)) := rfl
theorem eval_rev (s : State) (d n : VReg) : (VOp.rev .rev64s d n).eval s =
    some (d, ofVDwords ((vdword (s.v n) 0).rotateRight 32) ((vdword (s.v n) 1).rotateRight 32)) :=
  congrArg (fun x => some (d, x)) (bytes_rotate (s.v n) 4 (by decide))
theorem eval_tbl24 (s : State) (d n : VReg) (h : s.v .v30 = mask24) : (VOp.tbl d n .v30).eval s =
    some (d, ofVDwords ((vdword (s.v n) 0).rotateRight 24) ((vdword (s.v n) 1).rotateRight 24)) := by
  simp only [VOp.eval, h]
  exact congrArg (fun x => some (d, x)) (tbl_rotate (s.v n) _ 3 (by decide) mask24_byte)
theorem eval_tbl16 (s : State) (d n : VReg) (h : s.v .v31 = mask16) : (VOp.tbl d n .v31).eval s =
    some (d, ofVDwords ((vdword (s.v n) 0).rotateRight 16) ((vdword (s.v n) 1).rotateRight 16)) := by
  simp only [VOp.eval, h]
  exact congrArg (fun x => some (d, x)) (tbl_rotate (s.v n) _ 2 (by decide) mask16_byte)

/-- One UMLAL on the low words that `uzp1` gathered, of `x`, `x'` and `y`, `y'`. -/
def mla (acc x y : BitVec 128) : BitVec 128 :=
  ofVDwords (vdword acc 0 + ((vdword x 0).setWidth 32).setWidth 64 * ((vdword y 0).setWidth 32).setWidth 64)
    (vdword acc 1 + ((vdword x 1).setWidth 32).setWidth 64 * ((vdword y 1).setWidth 32).setWidth 64)

theorem eval_umlal_lo {s : State} {d n m : VReg} {x x' y y' : BitVec 128}
    (hn : s.v n = VPermOp.eval .uzp1 .s4 x x') (hm : s.v m = VPermOp.eval .uzp1 .s4 y y') :
    (VOp.umlal false d n m).eval s = some (d, mla (s.v d) x y) := by
  simp only [VOp.eval, hn, hm, uzp1_words, Bool.false_eq_true, ite_false, Nat.zero_add, vword_ofVWords_0,
    vword_ofVWords_1, mla]

theorem eval_umlal_hi {s : State} {d n m : VReg} {x x' y y' : BitVec 128}
    (hn : s.v n = VPermOp.eval .uzp1 .s4 x x') (hm : s.v m = VPermOp.eval .uzp1 .s4 y y') :
    (VOp.umlal true d n m).eval s = some (d, mla (s.v d) x' y') := by
  simp only [VOp.eval, hn, hm, uzp1_words, ite_true, Nat.add_zero, Nat.reduceAdd, vword_ofVWords_2,
    vword_ofVWords_3, mla]

theorem mla_twice (a b : BitVec 128) :
    mla (mla (addv a b) a b) a b = lanes2 Spec.Argon2.addMul a b := by
  simp only [mla, addv, vdword_ofVDwords_0, vdword_ofVDwords_1, lanes2, addMul_twice]

theorem add_ok {a0 a1 b0 b1 t0 t1 : VReg} (hg : Good (.add a0 a1 b0 b1 t0 t1)) (s : State) :
    WP isa (.block (vcode [.add a0 a1 b0 b1 t0 t1])) s fun t =>
      t.v a0 = lanes2 Spec.Argon2.addMul (s.v a0) (s.v b0) ∧
      t.v a1 = lanes2 Spec.Argon2.addMul (s.v a1) (s.v b1) ∧
      (∀ r, r ∉ [a0, a1, t0, t1] → t.v r = s.v r) ∧ Same s t := by
  simp only [Good, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
  obtain ⟨⟨h1, -, h3', h4, h5, -⟩, ⟨-, -, h8, h9, -⟩, ⟨-, h11, h12, -⟩, ⟨h13, h14, -⟩, ⟨h15, -⟩, -⟩ := hg
  simp only [vcode, VStep.code, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
  refine vop_cons (eval_uzp1 _ _ _ _) fun s1 e1 k1 m1 => ?_
  refine vop_cons (eval_uzp1 _ _ _ _) fun s2 e2 k2 m2 => ?_
  refine vop_cons (eval_add _ _ _ _) fun s3 e3 k3 m3 => ?_
  refine vop_cons (eval_add _ _ _ _) fun s4 e4 k4 m4 => ?_
  have t0' : s2.v t0 = VPermOp.eval .uzp1 .s4 (s.v a0) (s.v a1) := (k2 _ h15).trans e1
  have t1' : s2.v t1 = VPermOp.eval .uzp1 .s4 (s.v b0) (s.v b1) := by rw [e2, k1 _ h11, k1 _ h13]
  have t04 := ((k4 _ (Ne.symm h8)).trans (k3 _ (Ne.symm h4))).trans t0'
  have t14 := ((k4 _ (Ne.symm h9)).trans (k3 _ (Ne.symm h5))).trans t1'
  refine vop_cons (eval_umlal_lo t04 t14) fun s5 e5 k5 m5 => ?_
  have t05 := (k5 _ (Ne.symm h4)).trans t04
  have t15 := (k5 _ (Ne.symm h5)).trans t14
  refine vop_cons (eval_umlal_hi t05 t15) fun s6 e6 k6 m6 => ?_
  have t06 := (k6 _ (Ne.symm h8)).trans t05
  have t16 := (k6 _ (Ne.symm h9)).trans t15
  refine vop_cons (eval_umlal_lo t06 t16) fun s7 e7 k7 m7 => ?_
  have t07 := (k7 _ (Ne.symm h4)).trans t06
  have t17 := (k7 _ (Ne.symm h5)).trans t16
  refine vop_cons (eval_umlal_hi t07 t17) fun s8 e8 k8 m8 => ?_
  refine WP.block_nil ⟨?_, ?_, fun r hr => ?_, m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))))⟩
  · rw [k8 _ h1, e7, k6 _ h1, e5, k4 _ h1, e3, k2 _ h5, k1 _ h4, k2 _ h12, k1 _ h11, mla_twice]
  · rw [e8, k7 _ (Ne.symm h1), e6, k5 _ (Ne.symm h1), e4, k3 _ (Ne.symm h1), k3 _ (Ne.symm h3'), k2 _ h9, k1 _ h8,
      k2 _ h14, k1 _ h13, mla_twice]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨r1, r2, r3, r4⟩ := hr
    rw [k8 _ r2, k7 _ r1, k6 _ r2, k5 _ r1, k4 _ r2, k3 _ r1, k2 _ r4, k1 _ r3]

theorem rol_xor (a b : BitVec 128) :
    lanes2 (fun x y => x &&& ~~~(BitVec.allOnes 64 >>> 63) ||| y >>> 63) (addv (a ^^^ b) (a ^^^ b)) (a ^^^ b) =
      lanes2 (rotXor 63) a b := by
  simp only [lanes2, addv, vdword_ofVDwords_0, vdword_ofVDwords_1, sri_rotate, xor_words, rotXor]

theorem rot_ok {n : Nat} {d0 d1 a0 a1 t0 t1 : VReg} (hg : Good (.rot n d0 d1 a0 a1 t0 t1)) (s : State)
    (hm : Masks s) :
    WP isa (.block (vcode [.rot n d0 d1 a0 a1 t0 t1])) s fun t =>
      t.v d0 = lanes2 (rotXor n) (s.v d0) (s.v a0) ∧ t.v d1 = lanes2 (rotXor n) (s.v d1) (s.v a1) ∧
      (∀ r, r ∉ [d0, d1, t0, t1] → t.v r = s.v r) ∧ Same s t := by
  obtain ⟨hg, hn⟩ := hg
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
  obtain ⟨⟨h1, h2, h3, h4, h5, h30, h31⟩, ⟨h6, h7, h8, h9, k30, k31⟩, ⟨-, h11, h12, -⟩, ⟨h13, h14, -⟩, ⟨h15, -⟩, -⟩ := hg
  -- The rotations by 32, 24 and 16, each one instruction after the XOR.
  have one (op : VReg → VOp) (hop : ∀ (s' : State) (d : VReg), s'.v .v30 = s.v .v30 → s'.v .v31 = s.v .v31 →
        (op d).eval s' = some (d, ofVDwords ((vdword (s'.v d) 0).rotateRight n) ((vdword (s'.v d) 1).rotateRight n))) :
      WP isa (.block [.vop (.logic .eor d0 d0 a0), .vop (.logic .eor d1 d1 a1), .vop (op d0), .vop (op d1)]) s fun t =>
        t.v d0 = lanes2 (rotXor n) (s.v d0) (s.v a0) ∧ t.v d1 = lanes2 (rotXor n) (s.v d1) (s.v a1) ∧
        (∀ r, r ∉ [d0, d1, t0, t1] → t.v r = s.v r) ∧ Same s t := by
    refine vop_cons (eval_eor _ _ _ _) fun s1 e1 k1 m1 => ?_
    refine vop_cons (eval_eor _ _ _ _) fun s2 e2 k2 m2 => ?_
    have v30 := (k2 _ (Ne.symm k30)).trans (k1 _ (Ne.symm h30))
    have v31 := (k2 _ (Ne.symm k31)).trans (k1 _ (Ne.symm h31))
    refine vop_cons (hop _ _ v30 v31) fun s3 e3 k3 m3 => ?_
    refine vop_cons (hop _ _ ((k3 _ (Ne.symm h30)).trans v30) ((k3 _ (Ne.symm h31)).trans v31)) fun s4 e4 k4 m4 => ?_
    refine WP.block_nil ⟨?_, ?_, fun r hr => ?_, m1.trans (m2.trans (m3.trans m4))⟩
    · rw [k4 _ h1, e3, k2 _ h1, e1, xor_words, xor_words]; rfl
    · rw [e4, k3 _ (Ne.symm h1), e2, k1 _ (Ne.symm h1), k1 _ (Ne.symm h3), xor_words, xor_words]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [k4 _ hr.2.1, k3 _ hr.1, k2 _ hr.2.1, k1 _ hr.1]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact one (fun d => .rev .rev64s d d) fun s' d _ _ => eval_rev s' d d
  · exact one (fun d => .tbl d d .v30) fun s' d h _ => eval_tbl24 s' d d (h.trans hm.1)
  · exact one (fun d => .tbl d d .v31) fun s' d _ h => eval_tbl16 s' d d (h.trans hm.2)
  · show WP isa (.block [.vop (.logic .eor t0 d0 a0), .vop (.logic .eor t1 d1 a1), .vop (.add .d2 d0 t0 t0),
      .vop (.add .d2 d1 t1 t1), .vop (.shift .sri .d2 d0 t0 63), .vop (.shift .sri .d2 d1 t1 63)]) s _
    refine vop_cons (eval_eor _ _ _ _) fun s1 e1 k1 m1 => ?_
    refine vop_cons (eval_eor _ _ _ _) fun s2 e2 k2 m2 => ?_
    refine vop_cons (eval_add _ _ _ _) fun s3 e3 k3 m3 => ?_
    refine vop_cons (eval_add _ _ _ _) fun s4 e4 k4 m4 => ?_
    refine vop_cons (eval_sri _ _ _) fun s5 e5 k5 m5 => ?_
    refine vop_cons (eval_sri _ _ _) fun s6 e6 k6 m6 => ?_
    have x0 := (k2 _ h15).trans e1
    rw [k1 _ h8, k1 _ h13] at e2
    refine WP.block_nil ⟨?_, ?_, fun r hr => ?_, m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))⟩
    · rw [k6 _ h1, e5, k4 _ h1, e3, k4 _ (Ne.symm h8), k3 _ (Ne.symm h4), x0, rol_xor]
    · rw [e6, k5 _ (Ne.symm h1), e4, k5 _ (Ne.symm h5), k4 _ (Ne.symm h9), k3 _ (Ne.symm h5), e2, rol_xor]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨r1, r2, r3, r4⟩ := hr
      rw [k6 _ r2, k5 _ r1, k4 _ r2, k3 _ r1, k2 _ r4, k1 _ r3]

theorem vdwords (x : BitVec 128) : ofVDwords (vdword x 0) (vdword x 1) = x :=
  vec64_ext (vdword_ofVDwords_0 _ _) (vdword_ofVDwords_1 _ _)

theorem ext_ok (d n m : VReg) (s : State) :
    WP isa (.block (vcode [.ext d n m])) s fun t =>
      t.v d = ofVDwords (vdword (s.v n) 1) (vdword (s.v m) 0) ∧ (∀ r, r ∉ [d] → t.v r = s.v r) ∧ Same s t := by
  refine vop_cons (x := ofVDwords (vdword (s.v n) 1) (vdword (s.v m) 0)) ?_ fun t e k m => WP.block_nil
    ⟨e, fun r hr => k r fun h => hr (by simp [h]), m⟩
  refine congrArg (fun x => some (d, x)) ?_
  conv => lhs; rw [← vdwords (s.v n), ← vdwords (s.v m)]
  exact ext8_pair _ _ _ _

/-! ### Runs of steps -/

/-- What is known of each register: two expressions, or nothing. -/
abbrev Sym := VReg → Option (Expr × Expr)

def Sym.set (f : Sym) (r : VReg) (x : Option (Expr × Expr)) : Sym := fun q => if q = r then x else f q

def both (f : Expr → Expr → Expr) : Option (Expr × Expr) → Option (Expr × Expr) → Option (Expr × Expr)
  | some a, some b => some (f a.1 b.1, f a.2 b.2)
  | _, _ => none

def sym (f : Sym) : VStep → Sym
  | .add a0 a1 b0 b1 t0 t1 =>
    (((f.set t0 none).set t1 none).set a0 (both .add (f a0) (f b0))).set a1 (both .add (f a1) (f b1))
  | .rot n d0 d1 a0 a1 t0 t1 =>
    (((f.set t0 none).set t1 none).set d0 (both (.rotate · · n) (f d0) (f a0))).set d1
      (both (.rotate · · n) (f d1) (f a1))
  | .ext d n m => f.set d (match f n, f m with | some a, some b => some (a.2, b.1) | _, _ => none)

/-- `s` holds what `f` says, of the words `g`. -/
def Knows (g : Reg → BitVec 64) (f : Sym) (s : State) : Prop :=
  ∀ r p, f r = some p → s.v r = ofVDwords (p.1.eval g) (p.2.eval g)

theorem Knows.both {g : Reg → BitVec 64} {f : Sym} {s : State} (h : Knows g f s) {a b : VReg}
    {e : Expr → Expr → Expr} {o : BitVec 64 → BitVec 64 → BitVec 64} (he : ∀ x y, (e x y).eval g = o (x.eval g) (y.eval g))
    {p : Expr × Expr} (hp : Vector.both e (f a) (f b) = some p) :
    lanes2 o (s.v a) (s.v b) = ofVDwords (p.1.eval g) (p.2.eval g) := by
  cases ha : f a with
  | none => rw [ha] at hp; cases hp
  | some x =>
    cases hb : f b with
    | none => rw [ha, hb] at hp; cases hp
    | some y =>
      rw [ha, hb] at hp
      cases hp
      rw [h a x ha, h b y hb, lanes2_mk, he, he]

theorem Knows.two {g : Reg → BitVec 64} {f : Sym} {s t : State} (h : Knows g f s) {t0 t1 a b : VReg}
    {x y : Option (Expr × Expr)} (ha : ∀ p, x = some p → t.v a = ofVDwords (p.1.eval g) (p.2.eval g))
    (hb : ∀ p, y = some p → t.v b = ofVDwords (p.1.eval g) (p.2.eval g))
    (hk : ∀ r, r ∉ [a, b, t0, t1] → t.v r = s.v r) :
    Knows g ((((f.set t0 none).set t1 none).set a x).set b y) t := by
  intro r p hr
  simp only [Sym.set] at hr
  by_cases h1 : r = b
  · subst h1; simp only [ite_true] at hr; exact hb p hr
  by_cases h2 : r = a
  · subst h2; simp only [h1, ite_true, ite_false] at hr; exact ha p hr
  by_cases h3 : r = t1
  · simp only [h1, h2, ite_false] at hr; simp [h3] at hr
  by_cases h4 : r = t0
  · simp only [h1, h2, h3, ite_false] at hr; simp [h4] at hr
  simp only [h1, h2, h3, h4, ite_false] at hr
  rw [hk r (by simp [h1, h2, h3, h4])]
  exact h r p hr

theorem step_ok (g : Reg → BitVec 64) (f : Sym) (op : VStep) (hg : Good op) (s : State) (hm : Masks s)
    (h : Knows g f s) :
    WP isa (.block (vcode [op])) s fun t =>
      Knows g (sym f op) t ∧ (∀ r, r ∉ writes op → t.v r = s.v r) ∧ Same s t := by
  cases op with
  | add a0 a1 b0 b1 t0 t1 =>
    refine (add_ok hg s).mono ?_
    rintro t ⟨h0, h1, hk, hs⟩
    exact ⟨h.two (fun p hp => h0.trans (h.both (fun _ _ => rfl) hp)) (fun p hp => h1.trans (h.both (fun _ _ => rfl) hp))
      hk, hk, hs⟩
  | rot n d0 d1 a0 a1 t0 t1 =>
    refine (rot_ok hg s hm).mono ?_
    rintro t ⟨h0, h1, hk, hs⟩
    exact ⟨h.two (fun p hp => h0.trans (h.both (fun _ _ => rfl) hp)) (fun p hp => h1.trans (h.both (fun _ _ => rfl) hp))
      hk, hk, hs⟩
  | ext d n m =>
    refine (ext_ok d n m s).mono ?_
    rintro t ⟨h0, hk, hs⟩
    refine ⟨?_, hk, hs⟩
    intro r p hr
    simp only [sym, Sym.set] at hr
    by_cases h1 : r = d
    · subst h1
      simp only [ite_true] at hr
      split at hr
      · rename_i a b ha hb
        cases hr
        rw [h0, h n a ha, h m b hb, vdword_ofVDwords_1, vdword_ofVDwords_0]
      · cases hr
    · simp only [h1, ite_false] at hr
      rw [hk r (by simp [h1])]
      exact h r p hr

theorem Good.masks {op : VStep} (h : Good op) : VReg.v30 ∉ writes op ∧ VReg.v31 ∉ writes op := by
  cases op with
  | ext => simp only [Good, writes, List.mem_singleton] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩
  | _ =>
    simp only [Good, writes, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢
    grind

theorem steps_ok (g : Reg → BitVec 64) (ops : List VStep) (hg : ∀ op ∈ ops, Good op) (f : Sym) (s : State)
    (hm : Masks s) (h : Knows g f s) :
    WP isa (.block (vcode ops)) s fun t =>
      Knows g (ops.foldl sym f) t ∧ (∀ r, r ∉ ops.flatMap writes → t.v r = s.v r) ∧ Same s t := by
  induction ops generalizing f s with
  | nil => exact WP.block_nil ⟨h, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | cons op ops ih =>
    have e : vcode (op :: ops) = vcode [op] ++ vcode ops := by
      simp only [vcode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
    rw [e]
    apply WP.block_append
    have g1 := hg op (List.mem_cons_self ..)
    refine (step_ok g f op g1 s hm h).mono ?_
    rintro t ⟨ht, hk, hs⟩
    refine (ih (fun o ho => hg o (List.mem_cons_of_mem _ ho)) _ t
      ⟨(hk _ g1.masks.1).trans hm.1, (hk _ g1.masks.2).trans hm.2⟩ ht).mono ?_
    rintro u ⟨hu, hk', hs'⟩
    refine ⟨hu, fun r hr => ?_, hs.trans hs'⟩
    simp only [List.flatMap_cons, List.mem_append, not_or] at hr
    exact (hk' r hr.2).trans (hk r hr.1)

/-! ### P -/

/-- The words `g` of a row or column, two to a register. -/
def Holds (s : State) (b : Bool) (g : Reg → BitVec 64) : Prop :=
  ∀ i, s.v (vlane b i) = ofVDwords (g (lane (ev i))) (g (lane (od i)))

/-- Only the registers of one P, `b`, change. -/
def Keeps (b : Bool) (s t : State) : Prop :=
  (∀ r, (∀ i, vlane b i ≠ r) → (∀ i, vtemp b i ≠ r) → t.v r = s.v r) ∧ Same s t

def start (b : Bool) : Sym := fun r =>
  ((List.finRange 8).find? fun i => decide (vlane b i = r)).map fun i => (.reg (lane (ev i)), .reg (lane (od i)))

theorem start_ok {b : Bool} {g : Reg → BitVec 64} {s : State} (h : Holds s b g) : Knows g (start b) s := by
  intro r p hr
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hr
  have := List.find?_some hi
  simp only [decide_eq_true_eq] at this
  rw [← this]; exact h i

/-- The steps `ops` do what `qs` do in general registers. -/
def check (b : Bool) (ops : List VStep) (qs : List (Reg × Reg × Reg × Reg)) : Bool :=
  let f := ops.foldl sym (start b)
  let e := Schedule.symRun (qs.flatMap Schedule.gbOps) Expr.reg
  (ops.all fun op => decide (Good op)) &&
  ((ops.flatMap writes).all fun r => decide ((∃ i, vlane b i = r) ∨ ∃ i, vtemp b i = r)) &&
  (List.finRange 8).all fun i => match f (vlane b i) with
    | some p => p.1.same (e (lane (ev i))) && p.2.same (e (lane (od i)))
    | none => false

theorem check_ok {b : Bool} {ops : List VStep} {qs : List (Reg × Reg × Reg × Reg)} (hc : check b ops qs = true)
    {g : Reg → BitVec 64} (s : State) (hm : Masks s) (h : Holds s b g) :
    WP isa (.block (vcode ops)) s fun t =>
      Holds t b (Schedule.run (qs.flatMap Schedule.gbOps) g) ∧ Keeps b s t := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hg, hw⟩, hv⟩ := hc
  refine (steps_ok g ops hg _ s hm (start_ok h)).mono ?_
  rintro t ⟨ht, hk, hs⟩
  refine ⟨fun i => ?_, fun r h1 h2 => hk r fun hr => ?_, hs⟩
  · have hi := hv i (List.mem_finRange i)
    split at hi
    · rename_i p hp
      simp only [Bool.and_eq_true] at hi
      rw [ht _ p hp, Expr.eq_of_same hi.1, Expr.eq_of_same hi.2,
        Schedule.symbolic_correct _ g g Expr.reg (fun _ => rfl), Schedule.symbolic_correct _ g g Expr.reg (fun _ => rfl)]
    · cases hi
  · rcases hw r hr with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact h1 i hi
    · exact h2 i hi

theorem check_columns : ∀ b, check b (vcolumns b) columns = true := by decide +kernel
theorem check_diagonals : ∀ b, check b (vdiagonals b) diagonals = true := by decide +kernel

end VG.Proof.Argon2.AArch64.Vector
