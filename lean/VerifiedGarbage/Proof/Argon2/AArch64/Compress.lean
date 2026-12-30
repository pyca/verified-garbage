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

/-- The next `n` pairs of the output after `k`, from scratch as it was in `m`. -/
theorem finish_prefix (n k : Nat) (hn : k + n ≤ 64) (s : State) {p out : Addr} {m : Mem}
    (hs : Scratch s p (16 * k)) (ho : s.gpr .x2 = off out (16 * k))
    (hw : (⟨out, 1024⟩ : Region) ∈ s.wr) (hd : (⟨p, 4096⟩ : Region).Disjoint ⟨out, 1024⟩)
    (hm : Frame [⟨out, 1024⟩] m s.mem)
    (h : Written s.mem out (xorBlock (working m p) (blockAt m p)) (2 * k)) :
    WP isa (.block ((List.range n).flatMap Impl.Argon2.AArch64.finishPair)) s fun t =>
      Written t.mem out (xorBlock (working m p) (blockAt m p)) (2 * (k + n)) ∧
      Frame [⟨out, 1024⟩] m t.mem ∧ PairKeeps s t := by
  induction n with
  | zero => exact WP.block_nil ⟨h, hm, PairKeeps.refl s⟩
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    apply WP.block_append
    refine (ih (by omega_using [hn])).mono ?_
    rintro t ⟨ht, hf, hk⟩
    have hn' : k + n < 64 := by omega_using [hn]
    have hout : InRegions t.wr (off out (16 * (k + n))) 16 := by
      rw [hk.2.2.1]
      exact ⟨_, hw, Offset.contains_base out (by omega_using [hn]) (by omega_using [hn])⟩
    refine (finishPair_ok t (hs.of_copy hk) n hn' (by omega_using [hn])
      (by rw [hk.1]; exact ho) hout).mono ?_
    rintro u ⟨hm', hkeep⟩
    have hv (i : Nat) (hi : i < 128) (d : Nat) (hd : d = 8 * i) :
        word t.mem p i ^^^ t.mem.readW (off p d) 64 =
          (xorBlock (working m p) (blockAt m p))[i] := by
      subst hd
      rw [show (xorBlock (working m p) (blockAt m p))[i] =
          (xorBlock (working m p) (blockAt m p))[(⟨i, hi⟩ : Fin 128)] from rfl,
        xorBlock_get, working_get, blockAt_get]
      simp only [word, scratch_unchanged hf hd (d := 1024 + 8 * i) (by omega_using [hi]),
        scratch_unchanged hf hd (d := 8 * i) (by omega_using [hi])]
    refine ⟨?_, ?_, hk.trans hkeep⟩
    · rw [hm', hv (2 * (k + n)) (by omega_using [hn]) (16 * (k + n)) (by omega_using []),
        hv (2 * (k + n) + 1) (by omega_using [hn]) (16 * (k + n) + 8) (by omega_using []),
        show 2 * (k + (n + 1)) = 2 * (k + n) + 1 + 1 by omega_using [],
        show 16 * (k + n) = 8 * (2 * (k + n)) by omega_using [],
        show 8 * (2 * (k + n)) + 8 = 8 * (2 * (k + n) + 1) by omega_using []]
      exact written_step (by omega_using [hn]) (written_step (by omega_using [hn]) ht)
    · rw [hm']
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
open VG.Impl.Argon2.AArch64 (lane ev od)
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

theorem Scratch.of_keeps {s t : State} {p : Addr} {d : Nat} (hs : Scratch s p d)
    (hk : Keeps s t) : Scratch t p d :=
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
theorem permuteAt_ok {d : Nat} {base index : Fin 16 → Fin 128} (hi : Shifted d base index)
    (s : State) {p : Addr} (hs : Scratch s p (1024 + d)) :
    WP isa (Impl.Argon2.AArch64.permuteAt base) s fun t =>
      working t.mem p = Spec.Argon2.permuteAt index (working s.mem p) ∧
      Frame [⟨off p 1024, 1024⟩] s.mem t.mem ∧ Keeps s t := by
  unfold Impl.Argon2.AArch64.permuteAt
  apply WP.seq
  rw [← List.singleton_append]
  apply WP.block_append
  refine (far_ok s hs).mono ?_
  rintro s0 ⟨hs0, hg0, hm0, hr0, hw0, hv0⟩
  refine (loads_ok hi (List.finRange 8) (List.nodup_finRange 8) s0 hs0).mono ?_
  rintro s1 ⟨hl, hk1, hm1, hr1, hw1, hv1⟩
  have k1 : Keeps s s1 := ⟨fun r hl' h17 => (hk1 r (fun i _ => ⟨hl' _, hl' _⟩)).trans (hg0 r h17),
    hr1.trans hr0, hw1.trans hw0, hv1.trans hv0⟩
  have in1 : InRegs s1 (gather index (working s.mem p)) := by
    have he : ∀ j : Fin 16, s1.gpr (lane j) = word s0.mem p (index j).val := by
      intro j
      have h := hl ⟨j.val / 2, by omega_using []⟩ (List.mem_finRange _)
      rcases Nat.mod_two_eq_zero_or_one j.val with h2 | h2
      · have e : j = ev ⟨j.val / 2, by omega_using []⟩ := Fin.ext (by simp only [ev]; omega_using [h2])
        rw [e]; exact h.1
      · have e : j = od ⟨j.val / 2, by omega_using []⟩ := Fin.ext (by simp only [od]; omega_using [h2])
        rw [e]; exact h.2
    intro j
    rw [he j, hm0]
    simp only [gather, working, Fin.getElem_fin, Vector.getElem_ofFn]
  apply WP.seq
  refine (permute_ok s1 _ in1).mono ?_
  rintro s2 ⟨in2, k2, hm2⟩
  rw [← List.singleton_append]
  apply WP.block_append
  refine (far_ok s2 ((hs.of_keeps k1).of_keeps k2)).mono ?_
  rintro s3 ⟨hs3, hg3, hm3, hr3, hw3, hv3⟩
  refine (stores_ok hi (List.finRange 8) s3 hs3).mono ?_
  rintro t ⟨hw, hf, hg, hr, hwr, hv⟩
  refine ⟨?_, ?_, (k1.trans k2).trans ⟨fun r _ h17 => (congrFun hg r).trans (hg3 r h17), hr.trans hr3,
    hwr.trans hw3, hv.trans hv3⟩⟩
  · have in3 : InRegs s3 _ := fun j => (hg3 _ (lane_ne_x17 j)).trans (in2 j)
    rw [hw, hm3, hm2, hm1, hm0]
    simp only [in3 _]
    rfl
  · rw [hm3, hm2, hm1, hm0] at hf
    exact hf

/-- Everything a loop's step leaves alone but for the pointers `rs`. -/
def StepKeeps (rs : List Reg) (s t : State) : Prop :=
  (∀ r ∉ rs, r ≠ .x19 → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.v = s.v ∧ t.mem = s.mem

/-- The end of a step counts it. -/
theorem advance_count (g : Nat) (hg : g < 8) :
    BitVec.ofNat 64 (8 - g) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (8 - (g + 1)) := by
  revert g; decide

/-- The eight steps of a loop. -/
theorem steps_ok {I : Nat → State → Prop} {body : Prog isa}
    (step : ∀ g < 8, ∀ t, I g t → t.gpr .x19 = BitVec.ofNat 64 (8 - g) →
      WP isa body t fun u => I (g + 1) u ∧ u.gpr .x19 = BitVec.ofNat 64 (8 - (g + 1)))
    (s : State) (hs : I 0 s) (hc : s.gpr .x19 = 8) :
    WP isa (Impl.Argon2.AArch64.steps body) s (I 8) := by
  refine VG.WP.loop (M := isa) (fun (m : Nat) (u : State) => ∃ g < 8, m = 8 - g ∧ I g u ∧
    u.gpr .x19 = BitVec.ofNat 64 (8 - g)) ?_ 8 s ⟨0, by decide, rfl, hs, hc⟩
  rintro m t ⟨g, hg, rfl, ht, hx⟩
  refine (step g hg t ht hx).mono ?_
  rintro u ⟨hu, hx'⟩
  have he : isa.eval (.nonzero .x .x19) u = some (decide (g + 1 ≠ 8)) := by
    show some ((u.gpr .x19).setWidth 64 != 0) = _
    rw [hx', BitVec.setWidth_eq]
    exact congrArg some ((by decide : ∀ g < 8, (BitVec.ofNat 64 (8 - (g + 1)) != 0) = decide (g + 1 ≠ 8)) g hg)
  by_cases hz : g + 1 = 8
  · rw [hz] at hu
    exact .inl ⟨by rw [he, hz]; rfl, hu⟩
  · exact .inr ⟨by rw [he]; simp only [ne_eq, hz, not_false_eq_true, decide_true],
      8 - (g + 1), by omega_using [hg], g + 1, by omega_using [hg, hz], rfl, hu, hx'⟩

/-- The end of a step of the permutation. -/
theorem advance_x3 (n : Nat) (hn : n < 4096) (s : State) :
    WP isa (.block (Impl.Argon2.AArch64.endStep [.x3] n)) s fun t =>
      t.gpr .x3 = s.gpr .x3 + BitVec.ofNat 64 n ∧ t.gpr .x19 = s.gpr .x19 - BitVec.ofNat 64 1 ∧
      StepKeeps [.x3] s t := by
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x hn, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_subImm_x (imm := 1) (by decide), WP.block_nil ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩⟩
  · simp only [RegUpd.gpr_write, State.read, BitVec.setWidth_eq, reduceCtorEq, ite_false, ite_true]
  · simp only [RegUpd.gpr_write, State.read, BitVec.setWidth_eq, reduceCtorEq, ite_false, ite_true]
  · intro r hr hr'
    simp only [List.mem_singleton] at hr
    simp only [RegUpd.gpr_write, hr, hr', ite_false]

/-- After `g` steps of the permutation's rows or columns, `d` bytes each. -/
structure RoundInv (index : Fin 8 → Fin 16 → Fin 128) (d : Nat) (p : Addr) (s₀ : State)
    (g : Nat) (t : State) : Prop where
  scratch : Scratch t p (1024 + d * g)
  value : working t.mem p =
    ((List.finRange 8).take g).foldl (fun b i => Spec.Argon2.permuteAt (index i) b) (working s₀.mem p)
  frame : Frame [⟨off p 1024, 1024⟩] s₀.mem t.mem
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  v : t.v = s₀.v

/-- The rows or the columns. -/
theorem rounds_ok (index : Fin 8 → Fin 16 → Fin 128) (d : Nat) (hd : d < 4096)
    (hi : ∀ g : Fin 8, Shifted (d * g.val) (index 0) (index g)) (s : State) {p : Addr}
    (hs : Scratch s p 1024) (hc : s.gpr .x19 = 8) :
    WP isa (Impl.Argon2.AArch64.steps (Impl.Argon2.AArch64.permuteStep (index 0) d)) s
      (RoundInv index d p s 8) := by
  refine steps_ok (I := RoundInv index d p s) ?_ s
    ⟨hs, by rw [List.take_zero, List.foldl_nil], Frame.refl _ _, rfl, rfl, rfl⟩ hc
  intro g hg t ht hx
  apply WP.seq
  refine (permuteAt_ok (hi ⟨g, hg⟩) t ht.scratch).mono ?_
  rintro u ⟨hu, hf, hk⟩
  have hsu := ht.scratch.of_keeps hk
  refine (advance_x3 d hd u).mono ?_
  rintro w ⟨h3, h19, -, hr, hw, hv, hm⟩
  refine ⟨⟨⟨?_, by rw [hw]; exact hsu.wr⟩, ?_, by rw [hm]; exact ht.frame.trans hf,
    hr.trans (hk.2.1.trans ht.rd), hw.trans (hk.2.2.1.trans ht.wr), hv.trans (hk.2.2.2.trans ht.v)⟩, ?_⟩
  · rw [h3]; exact past hsu.reg (by rw [Nat.mul_succ, Nat.add_assoc])
  · have ht8 : (List.finRange 8).take (g + 1) = (List.finRange 8).take g ++ [⟨g, hg⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hg), List.getElem_finRange]
      rfl
    rw [hm, hu, ht.value, ht8, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · rw [h19, hk.1 .x19 (by decide) (by decide), hx, advance_count g hg]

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

/-- The end of a step of the initialization. -/
theorem advance_init (s : State) :
    WP isa (.block (Impl.Argon2.AArch64.endStep [.x0, .x1, .x3] 128)) s fun t =>
      t.gpr .x0 = s.gpr .x0 + BitVec.ofNat 64 128 ∧ t.gpr .x1 = s.gpr .x1 + BitVec.ofNat 64 128 ∧
      t.gpr .x3 = s.gpr .x3 + BitVec.ofNat 64 128 ∧ t.gpr .x19 = s.gpr .x19 - BitVec.ofNat 64 1 ∧
      StepKeeps [.x0, .x1, .x3] s t := by
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 128) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 128) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 128) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_subImm_x (imm := 1) (by decide), WP.block_nil ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩⟩
  iterate 4 simp only [RegUpd.gpr_write, State.read, BitVec.setWidth_eq, reduceCtorEq, ite_false, ite_true]
  intro r hr hr'
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr, hr', ite_false]

/-- The end of a step of the output. -/
theorem advance_finish (s : State) :
    WP isa (.block (Impl.Argon2.AArch64.endStep [.x2, .x3] 128)) s fun t =>
      t.gpr .x2 = s.gpr .x2 + BitVec.ofNat 64 128 ∧
      t.gpr .x3 = s.gpr .x3 + BitVec.ofNat 64 128 ∧ t.gpr .x19 = s.gpr .x19 - BitVec.ofNat 64 1 ∧
      StepKeeps [.x2, .x3] s t := by
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 128) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_addImm_x (imm := 128) (by decide), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_subImm_x (imm := 1) (by decide), WP.block_nil ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩⟩
  iterate 3 simp only [RegUpd.gpr_write, State.read, BitVec.setWidth_eq, reduceCtorEq, ite_false, ite_true]
  intro r hr hr'
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr, hr', ite_false]

/-- After `g` steps of the initialization. -/
structure InitInv (x y p : Addr) (s₀ : State) (g : Nat) (t : State) : Prop where
  scratch : Scratch t p (16 * (8 * g))
  inputs : Inputs t x y p (16 * (8 * g))
  value : Initialized t.mem p (xorBlock (blockAt s₀.mem x) (blockAt s₀.mem y)) (2 * (8 * g))
  frame : Frame [⟨p, 4096⟩] s₀.mem t.mem
  x2 : t.gpr .x2 = s₀.gpr .x2
  wr : t.wr = s₀.wr
  v : Others s₀ t

theorem init_ok (s : State) {x y p : Addr} (hs : Scratch s p 0) (hin : Inputs s x y p 0)
    (hc : s.gpr .x19 = 8) :
    WP isa (Impl.Argon2.AArch64.steps (.block Impl.Argon2.AArch64.initStep)) s (InitInv x y p s 8) := by
  refine steps_ok (I := InitInv x y p s) ?_ s ⟨hs, hin, fun i hi => absurd hi (Nat.not_lt_zero _),
    Frame.refl _ _, rfl, rfl, fun _ _ _ => rfl⟩ hc
  intro g hg t ht hx
  apply WP.block_append
  refine (init_prefix 8 (8 * g) (by omega_using [hg]) t ht.scratch ht.inputs ht.frame ht.value).mono ?_
  rintro u ⟨hv, hf, hk⟩
  have hsu := ht.scratch.of_copy hk
  have hiu := ht.inputs.of_copy hk
  refine (advance_init u).mono ?_
  rintro w ⟨h0, h1, h3, h19, hg', hr, hw, hv', hm⟩
  have e : 16 * (8 * g) + 128 = 16 * (8 * (g + 1)) := by omega_using []
  refine ⟨⟨⟨by rw [h3]; exact past hsu.reg e, by rw [hw]; exact hsu.wr⟩,
    ⟨by rw [h0]; exact past hiu.xreg e, by rw [h1]; exact past hiu.yreg e,
      by rw [hr, hw]; exact hiu.xread, by rw [hr, hw]; exact hiu.yread, hiu.xsep, hiu.ysep⟩,
    by rw [hm]; exact hv, by rw [hm]; exact hf, ?_, hw.trans (hk.2.2.1.trans ht.wr), ?_⟩, ?_⟩
  · rw [hg' .x2 (by decide) (by decide), hk.1, ht.x2]
  · intro r h h'
    rw [hv', hk.2.2.2 r h h', ht.v r h h']
  · rw [h19, hk.1, hx, advance_count g hg]

/-- After `g` steps of the output. -/
structure FinishInv (p out : Addr) (s₀ : State) (g : Nat) (t : State) : Prop where
  scratch : Scratch t p (16 * (8 * g))
  x2 : t.gpr .x2 = off out (16 * (8 * g))
  value : Written t.mem out (xorBlock (working s₀.mem p) (blockAt s₀.mem p)) (2 * (8 * g))
  frame : Frame [⟨out, 1024⟩] s₀.mem t.mem
  wr : t.wr = s₀.wr
  v : Others s₀ t

theorem finish_ok (s : State) {p out : Addr} (hs : Scratch s p 0) (ho : s.gpr .x2 = off out 0)
    (hw : (⟨out, 1024⟩ : Region) ∈ s.wr) (hd : (⟨p, 4096⟩ : Region).Disjoint ⟨out, 1024⟩)
    (hc : s.gpr .x19 = 8) :
    WP isa (Impl.Argon2.AArch64.steps (.block Impl.Argon2.AArch64.finishStep)) s
      (FinishInv p out s 8) := by
  refine steps_ok (I := FinishInv p out s) ?_ s ⟨hs, ho, fun i hi => absurd hi (Nat.not_lt_zero _),
    Frame.refl _ _, rfl, fun _ _ _ => rfl⟩ hc
  intro g hg t ht hx
  apply WP.block_append
  refine (finish_prefix 8 (8 * g) (by omega_using [hg]) t ht.scratch ht.x2 (by rw [ht.wr]; exact hw) hd
    ht.frame ht.value).mono ?_
  rintro u ⟨hv, hf, hk⟩
  have hsu := ht.scratch.of_copy hk
  refine (advance_finish u).mono ?_
  rintro w ⟨h2, h3, h19, -, -, hw', hv', hm⟩
  have e : 16 * (8 * g) + 128 = 16 * (8 * (g + 1)) := by omega_using []
  refine ⟨⟨⟨by rw [h3]; exact past hsu.reg e, by rw [hw']; exact hsu.wr⟩,
    by rw [h2]; exact past ((congrFun hk.1 .x2).trans ht.x2) e,
    by rw [hm]; exact hv, by rw [hm]; exact hf, hw'.trans (hk.2.2.1.trans ht.wr), ?_⟩, ?_⟩
  · intro r h h'
    rw [hv', hk.2.2.2 r h h', ht.v r h h']
  · rw [h19, hk.1, hx, advance_count g hg]

/-- The caller's x19 is in v17. -/
theorem save_ok (s : State) :
    WP isa (.block [.vop (.dup .d2 .v17 .x19), Impl.Argon2.AArch64.count]) s fun t =>
      t.gpr .x19 = 8 ∧ (∀ r, r ≠ .x19 → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧
      t.wr = s.wr ∧ vdword (t.v .v17) 0 = s.gpr .x19 := by
  refine WP.of_runBlock ⟨_, rfl, rfl, fun r hr => ?_, rfl, rfl, rfl, ?_⟩
  · exact RegUpd.gpr_write_of_ne _ _ _ hr
  · simp only [RegUpd.v_write, RegUpd.v_setV_self, vdword_ofVDwords_0]

/-- Keep the output pointer in v16 while x2 holds a word. -/
theorem stash_ok (s : State) :
    WP isa (.block [.vop (.dup .d2 .v16 .x2), Impl.Argon2.AArch64.count]) s
      fun t => t.gpr .x19 = 8 ∧ t.gpr .x3 = s.gpr .x3 ∧
        t.mem = s.mem ∧ t.wr = s.wr ∧ vdword (t.v .v16) 0 = s.gpr .x2 ∧ t.v .v17 = s.v .v17 := by
  refine WP.of_runBlock ⟨_, rfl, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [RegUpd.gpr_write, RegUpd.gpr_setV, reduceCtorEq, ite_false]
  · simp only [RegUpd.v_write, RegUpd.v_setV_self, vdword_ofVDwords_0]
  · simp only [RegUpd.v_write, RegUpd.v_setV_of_ne _ _ (by decide : VReg.v17 ≠ .v16)]

/-- Return to the block's start between the rows and the columns. -/
theorem back_ok (s : State) :
    WP isa (.block [.subImm .x .x3 .x3 1024, Impl.Argon2.AArch64.count]) s
      fun t => t.gpr .x19 = 8 ∧ t.gpr .x3 = s.gpr .x3 - BitVec.ofNat 64 1024 ∧
        t.mem = s.mem ∧ t.wr = s.wr ∧ t.v = s.v := by
  refine WP.block_cons_iff.mpr ⟨_, exec_subImm_x (imm := 1024) (by decide), ?_⟩
  refine WP.of_runBlock ⟨_, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp only [RegUpd.gpr_write, State.read, BitVec.setWidth_eq, reduceCtorEq, ite_false, ite_true]

/-- Return to the block's start, and restore the output pointer. -/
theorem unstash_ok (s : State) :
    WP isa (.block [.subImm .x .x3 .x3 1152, .umov .x .x2 .v16 0, Impl.Argon2.AArch64.count]) s fun t =>
      t.gpr .x19 = 8 ∧ t.gpr .x3 = s.gpr .x3 - BitVec.ofNat 64 1152 ∧
      t.gpr .x2 = vdword (s.v .v16) 0 ∧ t.mem = s.mem ∧ t.wr = s.wr ∧ t.v = s.v := by
  refine WP.block_cons_iff.mpr ⟨_, exec_subImm_x (imm := 1152) (by decide), ?_⟩
  refine WP.of_runBlock ⟨_, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [RegUpd.gpr_write, State.read, BitVec.setWidth_eq, reduceCtorEq, ite_false, ite_true]
  · simp only [RegUpd.gpr_write, RegUpd.v_write, BitVec.setWidth_eq, reduceCtorEq, ite_false, ite_true]
    rfl

/-- Restore the caller's x19. -/
theorem restore_ok (s : State) :
    WP isa (.block [.umov .x .x19 .v17 0]) s fun t =>
      t.gpr .x19 = vdword (s.v .v17) 0 ∧ t.mem = s.mem :=
  WP.of_runBlock ⟨s.write .x .x19 (vdword (s.v .v17) 0), rfl,
    by simp only [RegUpd.gpr_write_self, BitVec.setWidth_eq], rfl⟩

theorem off_zero (p : Addr) : p = off p 0 := (BitVec.add_zero p).symm

/-- A pointer moved back. -/
theorem back {r p : Addr} {d e k : Nat} (h : r = off p d) (he : e + k = d) :
    r - BitVec.ofNat 64 k = off p e := by
  rw [h, ← he, off, off, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem row_shifted : ∀ g : Fin 8, Shifted (128 * g.val) (rowIndex 0) (rowIndex g) := fun g =>
  ⟨fun j => by simp only [rowIndex]; omega_using [], by decide⟩

theorem col_shifted : ∀ g : Fin 8, Shifted (16 * g.val) (colIndex 0) (colIndex g) := fun g =>
  ⟨fun j => by simp only [colIndex]; omega_using [], by decide⟩

theorem compress_wp (s : State) (hs : compressLocal.pre s) :
    WP isa Impl.Argon2.AArch64.compress s fun t =>
      compressLocal.post s t ∧ t.gpr .x19 = s.gpr .x19 := by
  obtain ⟨hrd, hwr, hout, hx, hy⟩ := hs
  unfold Impl.Argon2.AArch64.compress
  apply WP.seq
  refine (save_ok s).mono ?_
  rintro s0 ⟨c0, hg0, hm0, hr0, hw0, hv0⟩
  have scr0 : Scratch s0 (s.gpr .x3) 0 :=
    ⟨(hg0 _ (by decide)).trans (off_zero _), by simp [hw0, hwr]⟩
  have inputs : Inputs s0 (s.gpr .x0) (s.gpr .x1) (s.gpr .x3) 0 :=
    ⟨(hg0 _ (by decide)).trans (off_zero _), (hg0 _ (by decide)).trans (off_zero _),
      by simp [hr0, hrd], by simp [hr0, hrd], hx, hy⟩
  apply WP.seq
  refine (init_ok s0 scr0 inputs c0).mono ?_
  intro s1 h1
  obtain ⟨horig, hwork⟩ := initialized_blocks h1.value
  apply WP.seq
  refine (stash_ok s1).mono ?_
  rintro s2 ⟨c2, h32, hm2, hw2, hst, hsv⟩
  have scr2 : Scratch s2 (s.gpr .x3) 1024 :=
    ⟨by rw [h32]; exact h1.scratch.reg, by rw [hw2]; exact h1.scratch.wr⟩
  apply WP.seq
  refine (rounds_ok rowIndex 128 (by decide) row_shifted s2 scr2 c2).mono ?_
  intro s3 h3
  apply WP.seq
  refine (back_ok s3).mono ?_
  rintro s3' ⟨c3, h33, hm3, hw3, hv3⟩
  have scr3 : Scratch s3' (s.gpr .x3) 1024 :=
    ⟨by rw [h33]; exact back h3.scratch.reg rfl, by rw [hw3]; exact h3.scratch.wr⟩
  apply WP.seq
  refine (rounds_ok colIndex 16 (by decide) col_shifted s3' scr3 c3).mono ?_
  intro s4 h4
  apply WP.seq
  refine (unstash_ok s4).mono ?_
  rintro s5 ⟨c5, h35, h25, hm5, hw5, hv5⟩
  have hv4 : s4.v = s2.v := h4.v.trans (hv3.trans h3.v)
  have hout5 : s5.gpr .x2 = off (s.gpr .x2) 0 := by
    rw [h25, hv4, hst, h1.x2, hg0 _ (by decide)]; exact off_zero _
  have scr5 : Scratch s5 (s.gpr .x3) 0 :=
    ⟨by rw [h35]; exact back h4.scratch.reg rfl, by rw [hw5]; exact h4.scratch.wr⟩
  have hw5' : s5.wr = s.wr :=
    hw5.trans (h4.wr.trans (hw3.trans (h3.wr.trans (hw2.trans (h1.wr.trans hw0)))))
  apply WP.seq
  refine (finish_ok s5 scr5 hout5 (by rw [hw5', hwr]; simp) hout.symm c5).mono ?_
  intro s6 h6
  refine (restore_ok s6).mono ?_
  rintro t ⟨h19, hmt⟩
  refine ⟨?_, ?_⟩
  · have he := written_block h6.value
    have ho := original_preserved h4.frame
    rw [hm3, original_preserved h3.frame, hm2, horig] at ho
    have hc := h4.value
    rw [hm3, h3.value, hm2, hwork] at hc
    rw [hm5, hc, ho, hm0] at he
    show blockAt t.mem _ = _
    rw [hmt]
    exact he
  · rw [h19, h6.v .v17 (by decide) (by decide), hv5, hv4, hsv, h1.v .v17 (by decide) (by decide), hv0]

theorem compress_correct (s : State) (hs : compressLocal.pre s) :
    ∃ tr t, Exec isa Impl.Argon2.AArch64.compress s tr t ∧ abiPreserved s t ∧
      compressLocal.post s t := by
  obtain ⟨tr, t, he, hp, h19⟩ := compress_wp s hs
  refine ⟨tr, t, he, ⟨?_, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, hp⟩
  intro r hr
  by_cases h : r = .x19
  · subst r; exact h19
  apply Exec.gpr (c := Impl.Argon2.AArch64.compress) (hn := .inl (by decide +kernel)) _ he
  have hk : Impl.Argon2.AArch64.compress.allInstrs
      (keeps (RegSet.ofList (preserved.filter (· ≠ .x19)))) = true := by
    lit_decide
  intro i hi
  have h := List.all_eq_true.mp (List.all_eq_true.mp (instrs_keeps hk) i hi) r
    (List.mem_filter.mpr ⟨hr, by simpa using h⟩)
  simpa using h

end VG.Proof.Argon2.AArch64
