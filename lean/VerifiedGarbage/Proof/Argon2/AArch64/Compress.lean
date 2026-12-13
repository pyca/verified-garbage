module

public import VerifiedGarbage.Proof.Argon2.AArch64.Initialize
public import VerifiedGarbage.Proof.Argon2.AArch64.Mix
public import VerifiedGarbage.Proof.Argon2.Contract
public import VerifiedGarbage.Proof.Framework.AArch64.Taint
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.Argon2.Contract
public import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.Proof.Argon2.Permutation
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Argon2.AArch64.Initialize
meta import VerifiedGarbage.Proof.Argon2.AArch64.Mix
meta import VerifiedGarbage.Proof.Argon2.Permutation
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.Inline
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.Simd64
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Spec.Argon2.Contract
meta import VerifiedGarbage.TCB.AArch64.Target

/-! # XOR the permuted block with R and write the output -/

@[expose] public section

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Spec.Argon2

/-- A prefix of the output block has been written. -/
def Written (m : Mem) (out : Addr) (r : Block) (n : Nat) : Prop :=
  ∀ i : Fin 128, i.val < n → m.readW (off out (8 * i.val)) 64 = r[i]

theorem written_step {m : Mem} {out : Addr} {r : Block} {n : Nat}
    (hn : n < 128) (h : Written m out r n) :
    Written (m.writeW (off out (8 * n)) r[n]) out r (n + 1) := by
  intro i hi
  by_cases he : i.val = n
  · subst n
    exact Mem.readW_writeW_self64 _ _ _
  · rw [Mem.readW_writeW_sep (Offset.sep out (by omega_using [he]) (by omega_using []) (by omega_using [hn])) (by decide)]
    exact h i (by omega_using [hi, he])

theorem scratch_unchanged {m m' : Mem} {out p : Addr} (hf : Frame [⟨out, 1024⟩] m m')
    (hd : (⟨p, 4096⟩ : Region).Disjoint ⟨out, 1024⟩) {d : Nat} (hd' : d + 8 ≤ 4096) :
    m'.readW (off p d) 64 = m.readW (off p d) 64 :=
  hf.readW (r := ⟨p, 4096⟩) (Offset.contains_base p hd' (by omega_using [hd']))
    (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hd) (by decide)

/-- Finish an arbitrary prefix of pairs while preserving the complete scratch allocation. -/
theorem finish_prefix (n : Nat) (hn : n ≤ 64) (s : State) {p out : Addr}
    (hs : Scratch s p) (ho : s.gpr .x2 = out) (hw : (⟨out, 1024⟩ : Region) ∈ s.wr)
    (hd : (⟨p, 4096⟩ : Region).Disjoint ⟨out, 1024⟩) :
    WP isa (.block ((List.range n).flatMap Impl.Argon2.AArch64.finishPair)) s fun t =>
      Written t.mem out (xorBlock (working s.mem p) (blockAt s.mem p)) (2 * n) ∧
      Frame [⟨out, 1024⟩] s.mem t.mem ∧ CopyKeeps s t := by
  induction n with
  | zero => exact WP.block_nil ⟨fun i hi => by omega, Frame.refl _ _, CopyKeeps.refl s⟩
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    apply WP.block_append
    refine (ih (by omega_using [hn])).mono ?_
    rintro t ⟨ht, hf, hk⟩
    have hn' : n < 64 := by omega_using [hn]
    have ho' : t.gpr .x2 = out := (hk.1 .x2 (by decide) (by decide)).trans ho
    have hout : InRegions t.wr (off (t.gpr .x2) (16 * n)) 16 := by
      rw [ho', hk.2.2]
      exact ⟨_, hw, Offset.contains_base out (by omega_using [hn]) (by omega_using [hn])⟩
    refine (finishPair_ok t (hs.of_copy hk) n hn' hout).mono ?_
    rintro u ⟨hm, hreg, hr, hw'⟩
    have hv (k : Nat) (hk : k < 128) (d : Nat) (hd : d = 8 * k) :
        word t.mem p k ^^^ t.mem.readW (off p d) 64 =
          (xorBlock (working s.mem p) (blockAt s.mem p))[k] := by
      subst hd
      rw [show (xorBlock (working s.mem p) (blockAt s.mem p))[k] =
          (xorBlock (working s.mem p) (blockAt s.mem p))[(⟨k, hk⟩ : Fin 128)] from rfl,
        xorBlock_get, working_get, blockAt_get]
      simp only [word, scratch_unchanged hf hd (d := 1024 + 8 * k) (by omega_using [hk]),
        scratch_unchanged hf hd (d := 8 * k) (by omega_using [hk])]
    refine ⟨?_, ?_, hk.trans ⟨fun r _ _ => congrFun hreg r, hr, hw'⟩⟩
    · rw [hm, ho', hv (2 * n) (by omega_using [hn]) (16 * n) (by omega_using []),
        hv (2 * n + 1) (by omega_using [hn]) (16 * n + 8) (by omega_using []),
        show 2 * (n + 1) = 2 * n + 1 + 1 by omega_using [],
        show 16 * n = 8 * (2 * n) by omega_using [], show 8 * (2 * n) + 8 = 8 * (2 * n + 1) by omega_using []]
      exact written_step (by omega_using [hn]) (written_step (by omega_using [hn]) ht)
    · rw [hm, ho']
      exact (hf.writeW (r := ⟨out, 1024⟩) (by simp) _
        (Offset.contains_base out (by omega_using [hn]) (by omega_using [hn]))).writeW (r := ⟨out, 1024⟩) (by simp) _
        (Offset.contains_base out (by omega_using [hn]) (by omega_using [hn]))

theorem written_block {m : Mem} {out : Addr} {r : Block} (h : Written m out r (2 * 64)) :
    blockAt m out = r := by
  apply Vector.ext
  intro i hi
  have he := h ⟨i, hi⟩ hi
  rw [← blockAt_get m out ⟨i, hi⟩] at he
  exact he

end VG.Proof.Argon2.AArch64

end

/-! ## Argon2.AArch64.Schedule -/

@[expose] public section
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

def columns : List (Reg × Reg × Reg × Reg) :=
  [(lane 0,lane 4,lane 8,lane 12),(lane 1,lane 5,lane 9,lane 13),
   (lane 2,lane 6,lane 10,lane 14),(lane 3,lane 7,lane 11,lane 15)]

def diagonals : List (Reg × Reg × Reg × Reg) :=
  [(lane 0,lane 5,lane 10,lane 15),(lane 1,lane 6,lane 11,lane 12),
   (lane 2,lane 7,lane 8,lane 13),(lane 3,lane 4,lane 9,lane 14)]

def serialOps := (columns ++ diagonals).flatMap gbOps

def scheduledOps := groupOps columns ++ groupOps diagonals

instance (op : Op) : Decidable (Good op) := by
  cases op <;> dsimp only [Good] <;> infer_instance

theorem good_serial : ∀ op ∈ serialOps, Good op := by
  have h : serialOps.all (fun op => decide (Good op)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

theorem good_scheduled : ∀ op ∈ scheduledOps, Good op := by
  have h : scheduledOps.all (fun op => decide (Good op)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

/-- Whether two expressions are the same, as a `Bool`. (`DecidableEq`'s answer for two
applications carries a cast along the equation of their arguments, which the kernel reduces by
comparing the arguments as the terms they are.) -/
private def Expr.same : Expr → Expr → Bool
  | .reg r, .reg q => decide (r = q)
  | .add a b, .add c d => a.same c && b.same d
  | .rotate d a n, .rotate e c m => decide (n = m) && (d.same e && a.same c)
  | _, _ => false

private theorem Expr.eq_of_same {a b : Expr} (h : a.same b = true) : a = b := by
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
  have h : ∀ diagonal : Bool, ∀ i < 29,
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

theorem lower_gbOps (q : Reg × Reg × Reg × Reg) :
    (gbOps q).flatMap lower = gb q.1 q.2.1 q.2.2.1 q.2.2.2 .x17 := by
  rcases q with ⟨a,b,c,d⟩
  simp [gbOps, halfOps, lower, gb, halfGB, List.append_assoc]

end VG.Proof.Argon2.AArch64.Schedule

end

@[expose] public section

section

/-! Merged from `Proof.Argon2.AArch64.Lit`. -/
section
/-! # Argon2 compression as a checked instruction literal -/

namespace VG.Proof.Argon2.AArch64

materialize_code compress := Impl.Argon2.AArch64.compress

end VG.Proof.Argon2.AArch64
end

/-! Merged from `Proof.Argon2.AArch64.Contract`. -/
section
/-! # A local contract for Argon2 block compression -/

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Spec.Argon2

def compressLocal : Contract isa where
  pre s :=
    let x : Region := ⟨s.gpr .x0, 1024⟩
    let y : Region := ⟨s.gpr .x1, 1024⟩
    let out : Region := ⟨s.gpr .x2, 1024⟩
    let scratch : Region := ⟨s.gpr .x3, 4096⟩
    s.rd = [x, y] ∧ s.wr = [out, scratch] ∧
      out.Disjoint scratch ∧ x.Disjoint scratch ∧ y.Disjoint scratch
  post s t := blockAt t.mem (s.gpr .x2) =
    compress (blockAt s.mem (s.gpr .x0)) (blockAt s.mem (s.gpr .x1))
  pub s t := s.gpr .x0 = t.gpr .x0 ∧ s.gpr .x1 = t.gpr .x1 ∧
    s.gpr .x2 = t.gpr .x2 ∧ s.gpr .x3 = t.gpr .x3 ∧ s.sp = t.sp

end VG.Proof.Argon2.AArch64
end

/-! Constant-time compression: memory contents never determine an address or branch. -/
namespace VG.Proof.Argon2.AArch64
open VG VG.AArch64

def initialTaint : AArch64.Taint.T := Taint.ofRegs [.x0, .x1, .x2, .x3]

theorem initial_agree {s t : State} (hp : compressLocal.pub s t) :
    AArch64.Taint.Agree initialTaint s t := by
  obtain ⟨h0, h1, h2, h3, hsp⟩ := hp
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [initialTaint, Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> assumption

theorem compress_ct : ConstantTime isa compressLocal.pre compressLocal.pub
    Impl.Argon2.AArch64.compress :=
  VG.Taint.constantTime (A := VectorTaint.taint) (initialTaint, RegSet.ofList [])
    (fun _ _ _ _ hp => ⟨initial_agree hp, fun _ hv => absurd hv (by simp [RegSet.mem_ofList])⟩)
    (by taint_decide)
end VG.Proof.Argon2.AArch64

end

/-! Merged from `Proof.Argon2.AArch64.Round`. -/
section
/-! # The row and column permutations, in registers -/

namespace VG.Proof.Argon2.AArch64

open VG VG.AArch64 VG.Spec.Argon2
open VG.Impl.Argon2.AArch64 (lane)
open VG.Proof.Argon2

/-- The sixteen words of a row or column, in their registers. -/
def InRegs (s : State) (v : Vector Word 16) : Prop := ∀ j : Fin 16, s.gpr (lane j) = v[j]

/-- Registers and permissions preserved throughout a scratch permutation. -/
def Keeps (s t : State) : Prop :=
  (∀ r, (∀ j, lane j ≠ r) → r ≠ .x17 → t.gpr r = s.gpr r) ∧
  t.rd = s.rd ∧ t.wr = s.wr ∧ t.v = s.v

theorem Keeps.refl (s : State) : Keeps s s := ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {s t u : State} (h : Keeps s t) (h' : Keeps t u) : Keeps s u :=
  ⟨fun r hl ht => (h'.1 r hl ht).trans (h.1 r hl ht),
    h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

theorem Scratch.of_keeps {s t : State} {p : Addr} (hs : Scratch s p)
    (hk : Keeps s t) : Scratch t p :=
  ⟨(hk.1 .x3 lane_ne_x3 (by decide)).trans hs.reg, hk.2.2.1 ▸ hs.wr⟩

/-- One GB on registers advances the row or column. -/
theorem gbOn_ok (a b c d : Fin 16)
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (had : a.val ≠ d.val)
    (hbc : b.val ≠ c.val) (hbd : b.val ≠ d.val) (hcd : c.val ≠ d.val)
    (s : State) (v : Vector Word 16) (hv : InRegs s v) :
    WP isa (Impl.Argon2.AArch64.gbOn a b c d) s fun t =>
      InRegs t (GB v a b c d) ∧ Keeps s t ∧ t.mem = s.mem := by
  have ne {i j : Fin 16} (h : i.val ≠ j.val) : lane i ≠ lane j :=
    fun e => h (congrArg Fin.val (lane_injective e))
  have dist : Distinct (lane a) (lane b) (lane c) (lane d) .x17 :=
    ⟨ne hab, ne hac, ne had, lane_ne_x17 a, ne hbc, ne hbd, lane_ne_x17 b, ne hcd,
      lane_ne_x17 c, lane_ne_x17 d⟩
  refine (gb_ok dist s).mono ?_
  rintro t ⟨ha, hb, hc, hd, hk, hm, hr, hw, hvv⟩
  refine ⟨?_, ⟨fun r hl ht => hk r (hl a).symm (hl b).symm (hl c).symm (hl d).symm ht,
    hr, hw, hvv⟩, hm⟩
  intro j
  rw [GB_eq_mixWords v hab hac had hbc hbd hcd]
  simp only [mixWords, Fin.getElem_fin, Vector.getElem_set, ← hv a, ← hv b, ← hv c, ← hv d]
  by_cases hdj : d.val = j.val
  · obtain rfl := Fin.ext hdj
    simpa only [↓reduceIte] using hd
  simp only [hdj, ite_false]
  by_cases hcj : c.val = j.val
  · obtain rfl := Fin.ext hcj
    simpa only [↓reduceIte] using hc
  simp only [hcj, ite_false]
  by_cases hbj : b.val = j.val
  · obtain rfl := Fin.ext hbj
    simpa only [↓reduceIte] using hb
  simp only [hbj, ite_false]
  by_cases haj : a.val = j.val
  · obtain rfl := Fin.ext haj
    simpa only [↓reduceIte] using ha
  simp only [haj, ite_false]
  rw [hk _ (ne (Ne.symm haj)) (ne (Ne.symm hbj)) (ne (Ne.symm hcj))
    (ne (Ne.symm hdj)) (lane_ne_x17 j), hv j, Fin.getElem_fin]

/-- Serial reference schedule, used only to reuse the arithmetic proof. -/
def serialPermute : Prog isa :=
  .seq (Impl.Argon2.AArch64.gbOn 0 4 8 12) <| .seq (Impl.Argon2.AArch64.gbOn 1 5 9 13) <|
  .seq (Impl.Argon2.AArch64.gbOn 2 6 10 14) <| .seq (Impl.Argon2.AArch64.gbOn 3 7 11 15) <|
  .seq (Impl.Argon2.AArch64.gbOn 0 5 10 15) <| .seq (Impl.Argon2.AArch64.gbOn 1 6 11 12) <|
  .seq (Impl.Argon2.AArch64.gbOn 2 7 8 13) (Impl.Argon2.AArch64.gbOn 3 4 9 14)

/-- P on the sixteen registers. -/
theorem serialPermute_ok (s : State) (v : Vector Word 16) (hv : InRegs s v) :
    WP isa serialPermute s fun t =>
      InRegs t (permute v) ∧ Keeps s t ∧ t.mem = s.mem := by
  have advance (t : State) (v' : Vector Word 16)
      (h : InRegs t v' ∧ Keeps s t ∧ t.mem = s.mem) (a b c d : Fin 16)
      (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (had : a.val ≠ d.val)
      (hbc : b.val ≠ c.val) (hbd : b.val ≠ d.val) (hcd : c.val ≠ d.val) :
      WP isa (Impl.Argon2.AArch64.gbOn a b c d) t fun u =>
        InRegs u (GB v' a b c d) ∧ Keeps s u ∧ u.mem = s.mem := by
    refine (gbOn_ok a b c d hab hac had hbc hbd hcd t v' h.1).mono ?_
    rintro u ⟨hu, hk, hm⟩
    exact ⟨hu, h.2.1.trans hk, hm.trans h.2.2⟩
  unfold serialPermute
  apply WP.seq
  refine (advance s _ ⟨hv, Keeps.refl s, rfl⟩ 0 4 8 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s1 h1
  apply WP.seq
  refine (advance s1 _ h1 1 5 9 13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s2 h2
  apply WP.seq
  refine (advance s2 _ h2 2 6 10 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s3 h3
  apply WP.seq
  refine (advance s3 _ h3 3 7 11 15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s4 h4
  apply WP.seq
  refine (advance s4 _ h4 0 5 10 15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s5 h5
  apply WP.seq
  refine (advance s5 _ h5 1 6 11 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s6 h6
  apply WP.seq
  refine (advance s6 _ h6 2 7 8 13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mono ?_
  intro s7 h7
  exact advance s7 _ h7 3 4 9 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The interleaved schedule has the same lane expressions as the serial
schedule; its only extra state is the same caller-saved temporary. -/
theorem permute_ok (s : State) (v : Vector Word 16) (hv : InRegs s v) :
    WP isa Impl.Argon2.AArch64.permute s fun t =>
      InRegs t (permute v) ∧ Keeps s t ∧ t.mem = s.mem := by
  have hs : WP isa (.block (Schedule.serialOps.flatMap Schedule.lower)) s fun t =>
      InRegs t (permute v) ∧ Keeps s t ∧ t.mem = s.mem := by
    simpa only [Schedule.serialOps, List.flatMap_append, Schedule.columns, Schedule.diagonals,
      List.flatMap_cons, List.flatMap_nil, Schedule.lower_gbOps, List.append_nil,
      serialPermute, Impl.Argon2.AArch64.gbOn, WP.seq_iff (M := isa), WP.block_append_iff (M := isa)]
      using serialPermute_ok s v hv
  have hr := Schedule.list_ok Schedule.serialOps Schedule.good_serial s.gpr s (fun _ _ => rfl)
  obtain ⟨_, old, _, ho, hro, _⟩ := hs.and hr
  have hn := Schedule.list_ok Schedule.scheduledOps Schedule.good_scheduled s.gpr s
    (fun _ _ => rfl)
  have hnew : WP isa (.block (Schedule.scheduledOps.flatMap Schedule.lower)) s fun t =>
      InRegs t (permute v) ∧ Keeps s t ∧ t.mem = s.mem := by
    refine hn.mono ?_
    rintro t ⟨ht, hm, hrd, hwr, hvec⟩
    have same (r : Reg) (hrt : r ≠ .x17) : t.gpr r = old.gpr r :=
      (ht r hrt).trans ((Schedule.same_values s.gpr r).trans (hro r hrt).symm)
    exact ⟨fun j => (same (lane j) (lane_ne_x17 j)).trans (ho.1 j),
      ⟨fun r hl ht => (same r ht).trans (ho.2.1.1 r hl ht), hrd, hwr, hvec⟩, hm⟩
  simpa only [Schedule.scheduledOps, List.flatMap_append, Schedule.groupOps,
    Schedule.lower_halfGroup, Schedule.columns, Schedule.diagonals,
    Impl.Argon2.AArch64.permute, Impl.Argon2.AArch64.gbGroup,
    WP.seq_iff (M := isa), WP.block_append_iff (M := isa)] using hnew

/-- The row/column code meets the specification's gather, P, scatter definition. -/
theorem permuteAt_ok (index : Fin 16 → Fin 128) (s : State) {p : Addr} (hs : Scratch s p) :
    WP isa (Impl.Argon2.AArch64.permuteAt index) s fun t =>
      working t.mem p = Spec.Argon2.permuteAt index (working s.mem p) ∧
      Frame [⟨off p 1024, 1024⟩] s.mem t.mem ∧ Keeps s t := by
  unfold Impl.Argon2.AArch64.permuteAt
  apply WP.seq
  refine (loads_ok index (List.finRange 16) (List.nodup_finRange 16) s hs).mono ?_
  rintro s1 ⟨hl, hk1, hm1, hr1, hw1, hv1⟩
  have k1 : Keeps s s1 := ⟨fun r hl' _ => hk1 r (fun j _ => hl' j), hr1, hw1, hv1⟩
  have in1 : InRegs s1 (gather index (working s.mem p)) := by
    intro j
    rw [hl j (List.mem_finRange j)]
    simp only [gather, working, Fin.getElem_fin, Vector.getElem_ofFn]
  apply WP.seq
  refine (permute_ok s1 _ in1).mono ?_
  rintro s2 ⟨in2, k2, hm2⟩
  refine (stores_ok index (List.finRange 16) s2 ((hs.of_keeps k1).of_keeps k2)).mono ?_
  rintro t ⟨hw, hf, hg, hr, hwr, hv⟩
  refine ⟨?_, ?_, (k1.trans k2).trans ⟨fun r _ _ => congrFun hg r, hr, hwr, hv⟩⟩
  · rw [hw, hm2, hm1]
    simp only [in2 _]
    rfl
  · rw [hm2, hm1] at hf
    exact hf

/-- Compose a list of row or column permutations without re-executing any GB proof. -/
theorem rounds_ok (index : Fin 8 → Fin 16 → Fin 128) (is : List (Fin 8))
    (s : State) {p : Addr} (hs : Scratch s p) :
    WP isa (is.foldr (fun i rest => .seq (Impl.Argon2.AArch64.permuteAt (index i)) rest)
      (.block [])) s fun t =>
      working t.mem p = is.foldl (fun b i => Spec.Argon2.permuteAt (index i) b) (working s.mem p) ∧
      Frame [⟨off p 1024, 1024⟩] s.mem t.mem ∧ Keeps s t := by
  induction is generalizing s with
  | nil => exact WP.block_nil ⟨rfl, Frame.refl _ _, Keeps.refl s⟩
  | cons i is ih =>
    apply WP.seq
    refine (permuteAt_ok (index i) s hs).mono ?_
    rintro t ⟨ht, hf, hk⟩
    refine (ih t (hs.of_keeps hk)).mono ?_
    rintro u ⟨hu, hf', hk'⟩
    refine ⟨?_, hf.trans hf', hk.trans hk'⟩
    simpa only [List.foldl_cons, ht] using hu

end VG.Proof.Argon2.AArch64
end

/-! Correctness, memory safety, ABI preservation, and constant time of ARM64 Argon2 G. -/
namespace VG.Proof.Argon2.AArch64
open VG VG.AArch64 VG.Spec.Argon2

theorem original_preserved {m m' : Mem} {p : Addr}
    (hf : Frame [⟨off p 1024, 1024⟩] m m') : blockAt m' p = blockAt m p := by
  apply Vector.ext
  intro i hi
  have he : m'.readW (off p (8 * i)) 64 = m.readW (off p (8 * i)) 64 :=
    hf.readW (r := ⟨p, 1024⟩) (Offset.contains_base p (by omega_using [hi]) (by omega_using [hi]))
      (by
        intro r hr
        simp only [List.mem_singleton] at hr
        subst r
        exact Offset.base_disjoint p (by decide) (by decide)) (by decide)
  rw [← blockAt_get m' p ⟨i, hi⟩, ← blockAt_get m p ⟨i, hi⟩] at he
  exact he

/-- Keep the output pointer in v16 while x2 holds a word. -/
theorem stash_ok (s : State) :
    WP isa (.block [.vop (.dup .d2 .v16 .x2)]) s fun t =>
      t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      vdword (t.v .v16) 0 = s.gpr .x2 := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, VOp.eval, Option.map_some,
    Option.some.injEq, exists_eq_left', RegUpd.gpr_setV, RegUpd.mem_setV, RegUpd.rd_setV,
    RegUpd.wr_setV, RegUpd.v_setV_self, vdword_ofVDwords_0]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- Restore the output pointer. -/
theorem unstash_ok (s : State) :
    WP isa (.block [.umov .x .x2 .v16 0]) s fun t =>
      t.gpr .x2 = vdword (s.v .v16) 0 ∧ (∀ r, r ≠ .x2 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr :=
  WP.of_runBlock ⟨s.write .x .x2 (vdword (s.v .v16) 0), rfl,
    by simp only [RegUpd.gpr_write_self, BitVec.setWidth_eq],
    fun _ hr => RegUpd.gpr_write_of_ne _ _ _ hr, rfl, rfl, rfl⟩

theorem compress_wp (s : State) (hs : compressLocal.pre s) :
    WP isa Impl.Argon2.AArch64.compress s fun t => compressLocal.post s t := by
  obtain ⟨hrd, hwr, hout, hx, hy⟩ := hs
  have scr : Scratch s (s.gpr .x3) := ⟨rfl, by simp [hwr]⟩
  have inputs : Inputs s (s.gpr .x0) (s.gpr .x1) (s.gpr .x3) :=
    ⟨rfl, rfl, by simp [hrd], by simp [hrd], hx, hy⟩
  unfold Impl.Argon2.AArch64.compress
  apply WP.seq
  refine (init_prefix 64 (by decide) s scr inputs).mono ?_
  rintro s1 ⟨hinit, _hf1, hk1⟩
  obtain ⟨horig, hwork⟩ := initialized_blocks hinit
  have scr1 := scr.of_copy hk1
  apply WP.seq
  refine (stash_ok s1).mono ?_
  rintro s2 ⟨hg2, hm2, -, hw2, hst⟩
  have scr2 : Scratch s2 (s.gpr .x3) := ⟨by rw [hg2]; exact scr1.reg, by rw [hw2]; exact scr1.wr⟩
  apply WP.seq
  refine (rounds_ok rowIndex (List.finRange 8) s2 scr2).mono ?_
  rintro s3 ⟨hrow, hf3, hk3⟩
  apply WP.seq
  refine (rounds_ok colIndex (List.finRange 8) s3 (scr2.of_keeps hk3)).mono ?_
  rintro s4 ⟨hcol, hf4, hk4⟩
  have scr4 := (scr2.of_keeps hk3).of_keeps hk4
  apply WP.seq
  refine (unstash_ok s4).mono ?_
  rintro s5 ⟨h2, hk5, hm5, -, hw5⟩
  have hout5 : s5.gpr .x2 = s.gpr .x2 := by
    rw [h2, hk4.2.2.2, hk3.2.2.2, hst, hk1.1 .x2 (by decide) (by decide)]
  have scr5 : Scratch s5 (s.gpr .x3) :=
    ⟨by rw [hk5 .x3 (by decide)]; exact scr4.reg, by rw [hw5]; exact scr4.wr⟩
  have hw5' : s5.wr = s.wr := hw5.trans (hk4.2.2.1.trans (hk3.2.2.1.trans (hw2.trans hk1.2.2)))
  refine (finish_prefix 64 (by decide) s5 scr5 hout5
    (by rw [hw5', hwr]; simp) hout.symm).mono ?_
  rintro t ⟨hfinish, _hf, _hk⟩
  have ho := original_preserved (hf3.trans hf4)
  rw [hm2, horig] at ho
  have he := written_block hfinish
  rw [hm5, hcol, hrow, hm2, hwork, ho] at he
  exact he

theorem compress_correct (s : State) (hs : compressLocal.pre s) :
    ∃ tr t, Exec isa Impl.Argon2.AArch64.compress s tr t ∧ abiPreserved s t ∧
      compressLocal.post s t := by
  obtain ⟨tr, t, he, hp⟩ := compress_wp s hs
  refine ⟨tr, t, he, ⟨?_, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, hp⟩
  intro r hr
  apply Exec.gpr (c := Impl.Argon2.AArch64.compress) (hn := .inl (by decide +kernel)) _ he
  have hk : Impl.Argon2.AArch64.compress.allInstrs (keeps (RegSet.ofList preserved)) = true := by
    lit_decide
  intro i hi
  have h := List.all_eq_true.mp (List.all_eq_true.mp (instrs_keeps hk) i hi) r hr
  simpa using h

end VG.Proof.Argon2.AArch64
