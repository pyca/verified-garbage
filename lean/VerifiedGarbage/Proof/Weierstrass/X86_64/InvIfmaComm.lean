module

public import VerifiedGarbage.Proof.Framework.Interleave
public import VerifiedGarbage.TCB.X86_64.Isa
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Inline

-- separate module: what the IFMA inversion's woven code needs, apart from its proof

/-!
# x86-64: scalar code commutes with vector code

An instruction of `gOk` reads and writes only general-purpose registers and
flags, and writes no `rdi`; one of `vOk` reads and writes only vector
registers and memory at `[rdi + disp]`, reading no other general-purpose
register. Each of the first commutes with each of the second (`comm`), so
blocks of each, woven (`Impl.Weave.weave`), run as the one and then the other
(`weave_ok`): the IFMA inversion's update of a batch runs among the next
batch's divsteps.
-/

@[expose] public section

namespace VG.X86_64.GV

open VG VG.Interleave

/-- The general-purpose registers and flags of a state. -/
structure GP where
  gpr : Reg → BitVec 64
  cf : Option Bool
  zf : Option Bool
  sf : Option Bool
  of : Option Bool

def gp (s : State) : GP := ⟨s.gpr, s.cf, s.zf, s.sf, s.of⟩

/-- `s` with the registers and flags of `g`. -/
def withG (s : State) (g : GP) : State := { s with gpr := g.gpr, cf := g.cf, zf := g.zf, sf := g.sf, of := g.of }

theorem withG_gp (s : State) : withG s (gp s) = s := rfl

theorem gp_withG (s : State) (g : GP) : gp (withG s g) = g := rfl

theorem withG_withG (s : State) (g g' : GP) : withG (withG s g) g' = withG s g' := rfl

/-- The scalar instructions, of registers and immediates. -/
def gShape : Instr → Bool
  | .mov _ (.reg _) | .mov _ (.imm _) | .alu _ _ (.reg _) | .alu _ _ (.imm _) | .movImm64 _ _
  | .shift _ _ _ | .cmov _ _ (.reg _) | .imul _ _ | .lea _ _ => true
  | _ => false

/-- Those that write no `rdi`. -/
def gOk (x : Instr) : Bool := gShape x && !Taint.clobbers x .rdi

/-- An address at `rdi`. -/
def atRdi (m : MemOp) : Bool := m.base == .rdi && m.index.isNone

/-- The vector instructions, of vector registers and memory at `rdi`. -/
def vOk : Instr → Bool
  | .eop (.vmovq ..) => false
  | .eop _ => true
  | .evLoad _ m | .evStore m _ | .evMadd52Load _ _ _ m | .evBroadcastLoad _ m => atRdi m
  | _ => false

/-- What the scalar instructions do: the result's registers and flags depend
only on the registers and flags, and nothing else changes, nor `rdi`. -/
structure GOnly (x : Instr) : Prop where
  det : ∀ s t, gp s = gp t → (exec x s).map gp = (exec x t).map gp
  only : ∀ s s', exec x s = some s' → s' = withG s (gp s') ∧ s'.gpr .rdi = s.gpr .rdi

/-- What the vector instructions do: they read only `rdi` of the registers and
flags, and keep them. -/
structure VOnly (y : Instr) : Prop where
  keep : ∀ s (g : GP), g.gpr .rdi = s.gpr .rdi → exec y (withG s g) = (exec y s).map (withG · g)
  same : ∀ s t, exec y s = some t → gp t = gp s

theorem comm {x y : Instr} (hx : GOnly x) (hy : VOnly y) (s : State) :
    (exec x s).bind (exec y) = (exec y s).bind (exec x) := by
  cases ex : exec x s with
  | none =>
    cases ey : exec y s with
    | none => rfl
    | some t =>
      have e := hx.det t s (hy.same s t ey)
      rw [ex] at e
      show none = exec x t
      cases h : exec x t with
      | none => rfl
      | some _ => rw [h] at e; cases e
  | some s₁ =>
    obtain ⟨e₁, r₁⟩ := hx.only s s₁ ex
    show exec y s₁ = (exec y s).bind (exec x)
    rw [e₁, hy.keep s (gp s₁) r₁]
    cases ey : exec y s with
    | none => rfl
    | some t =>
      have e := hx.det t s (hy.same s t ey)
      rw [ex] at e
      cases h : exec x t with
      | none => rw [h] at e; cases e
      | some t₁ =>
        rw [h] at e
        obtain ⟨e₂, -⟩ := hx.only t t₁ h
        simp only [Option.map_some, Option.some.injEq] at e
        simp only [Option.map_some, Option.bind_some, h, Option.some.injEq]
        rw [e₂, e]

/-- The value of a state with another's registers and flags. -/
def canon (g : GP) : State := { gpr := g.gpr, cf := g.cf, zf := g.zf, sf := g.sf, of := g.of, mem := fun _ => 0, rd := [], wr := [] }

/-- An instruction that runs on registers and flags only: as on `canon`, with
the rest of the state kept. -/
theorem GOnly.of {x : Instr} (h : ∀ s, exec x s = (exec x (canon (gp s))).map fun u => withG s (gp u))
    (hr : ∀ g u, exec x (canon g) = some u → u.gpr .rdi = g.gpr .rdi) : GOnly x where
  det s t e := by
    rw [h s, h t, e, Option.map_map, Option.map_map]
    rfl
  only s s' he := by
    rw [h s] at he
    cases hc : exec x (canon (gp s)) with
    | none => rw [hc] at he; cases he
    | some u =>
      rw [hc] at he
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      exact ⟨rfl, hr _ _ hc⟩

/-- What `GOnly.of` needs of an instruction. -/
abbrev OnCanon (x : Instr) : Prop := ∀ s, exec x s = (exec x (canon (gp s))).map fun u => withG s (gp u)

theorem g_mov_reg (d r : Reg) : OnCanon (.mov d (.reg r)) := fun s => by
  simp [reduceExec, readSrc, State.setReg, withG, gp, canon]

theorem g_mov_imm (d : Reg) (v : BitVec 32) : OnCanon (.mov d (.imm v)) := fun s => by
  simp [reduceExec, readSrc, State.setReg, withG, gp, canon]

theorem g_movImm64 (d : Reg) (v : BitVec 64) : OnCanon (.movImm64 d v) := fun s => by
  simp [reduceExec, State.setReg, withG, gp, canon]

theorem g_alu_reg (op : AluOp) (d r : Reg) : OnCanon (.alu op d (.reg r)) := fun s => by
  cases op <;> simp [reduceExec, execAlu, readSrc, State.setReg, arithFlags, State.setFlags, withG, gp, canon] <;>
    cases s.cf <;> rfl

theorem g_alu_imm (op : AluOp) (d : Reg) (v : BitVec 32) : OnCanon (.alu op d (.imm v)) := fun s => by
  cases op <;> simp [reduceExec, execAlu, readSrc, State.setReg, arithFlags, State.setFlags, withG, gp, canon] <;>
    cases s.cf <;> rfl

theorem g_shift (op : ShiftOp) (d : Reg) (n : Nat) : OnCanon (.shift op d n) := fun s => by
  cases op <;> simp [reduceExec, execShift, State.setReg, State.setFlags, withG, gp, canon] <;> split <;> simp

theorem g_imul (d r : Reg) : OnCanon (.imul d r) := fun s => by
  simp [reduceExec, execImul, State.setReg, State.setFlags, withG, gp, canon]

theorem g_lea (d : Reg) (m : MemOp) : OnCanon (.lea d m) := fun s => by
  simp only [reduceExec, State.setReg, State.ea, withG, gp, canon, Option.map_some]

theorem g_cmov (cc : Cond) (d r : Reg) : OnCanon (.cmov cc d (.reg r)) := fun s => by
  rcases s with ⟨gpr, cf, zf, sf, of⟩
  simp only [reduceExec, execCmov, readSrc, Option.bind_some, Option.map_map]
  cases cc <;> simp only [eval, withG, gp, canon] <;> cases cf <;> cases zf <;> cases sf <;> cases of <;>
    simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some, Function.comp_apply] <;>
    split <;> rfl

theorem onCanon {x : Instr} (h : gShape x = true) : OnCanon x := by
  cases x <;> simp only [gShape, Bool.false_eq_true] at h
  all_goals first
    | exact g_movImm64 _ _ | exact g_shift _ _ _ | exact g_imul _ _ | exact g_lea _ _
    | (rename_i src; cases src <;>
        first | exact g_mov_reg _ _ | exact g_mov_imm _ _ | exact g_alu_reg _ _ _ | exact g_alu_imm _ _ _ |
          exact g_cmov _ _ _ | exact (Bool.false_ne_true h).elim)

theorem gOnly {x : Instr} (h : gOk x = true) : GOnly x := by
  simp only [gOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact GOnly.of (onCanon h.1) fun g u hu => (exec_gpr h.2 hu).trans rfl

theorem setVy_withG (s : State) (g : GP) (r : VReg) (v : BitVec 256) :
    (withG s g).setVy r v = withG (s.setVy r v) g := by
  cases r <;> rfl

theorem gp_setVy (s : State) (r : VReg) (v : BitVec 256) : gp (s.setVy r v) = gp s := by
  cases r <;> rfl

theorem vy_withG (s : State) (g : GP) (r : VReg) : (withG s g).vy r = s.vy r := by
  cases r <;> rfl

theorem ea_withG {s : State} {g : GP} {m : MemOp} (hm : atRdi m = true) (h : g.gpr .rdi = s.gpr .rdi) :
    (withG s g).ea m = s.ea m := by
  simp only [atRdi, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hm
  simp only [State.ea, hm.1, hm.2]
  exact congrArg (· + _) h

theorem vOnly {y : Instr} (h : vOk y = true) : VOnly y := by
  cases y <;> simp only [vOk, Bool.false_eq_true] at h
  case eop op =>
    have k : ∀ s (g : GP), op.exec (withG s g) = withG (op.exec s) g ∧ gp (op.exec s) = gp s := by
      intro s g
      cases op <;> (try exact (Bool.false_ne_true h).elim) <;>
        simp only [EOp.exec, setVy_withG, vy_withG, gp_setVy, and_true] <;> rfl
    exact ⟨fun s g _ => by simp only [reduceExec, Option.map_some, (k s g).1],
      fun s t e => by simp only [reduceExec, Option.some.injEq] at e; subst e; exact (k s (gp s)).2⟩
  case evLoad d m =>
    refine ⟨fun s g hg => ?_, fun s t e => ?_⟩
    · simp only [reduceExec, ea_withG h hg, Option.map_map]
      show (s.load256 (s.ea m)).map _ = _
      congr 1; funext v; exact setVy_withG s g d v
    · simp only [reduceExec, Option.map_eq_some_iff] at e
      obtain ⟨v, -, rfl⟩ := e; exact gp_setVy s d v
  case evStore m r =>
    refine ⟨fun s g hg => ?_, fun s t e => ?_⟩
    · simp only [reduceExec, ea_withG h hg, vy_withG, State.store256]
      by_cases hw : InRegions s.wr (s.ea m) 32
      · simp only [show (withG s g).wr = s.wr from rfl, hw, ↓reduceIte, Option.map_some]; rfl
      · simp only [show (withG s g).wr = s.wr from rfl, hw, ↓reduceIte, Option.map_none]
    · simp only [reduceExec, State.store256] at e
      split at e <;> cases e; rfl
  case evMadd52Load hi d a m =>
    refine ⟨fun s g hg => ?_, fun s t e => ?_⟩
    · simp only [reduceExec, ea_withG h hg, Option.map_map, vy_withG]
      show (s.load256 (s.ea m)).map _ = _
      congr 1; funext v; exact setVy_withG s g d _
    · simp only [reduceExec, Option.map_eq_some_iff] at e
      obtain ⟨v, -, rfl⟩ := e; exact gp_setVy s d _
  case evBroadcastLoad d m =>
    refine ⟨fun s g hg => ?_, fun s t e => ?_⟩
    · simp only [reduceExec, ea_withG h hg, Option.map_map]
      show (s.load64 (s.ea m)).map _ = _
      congr 1; funext v; exact setVy_withG s g d _
    · simp only [reduceExec, Option.map_eq_some_iff] at e
      obtain ⟨v, -, rfl⟩ := e; exact gp_setVy s d _

/-- Blocks of such instructions, woven, run as the first and then the second. -/
theorem weave_ok {a b : List Instr} (ha : ∀ x ∈ a, VOnly x) (hb : ∀ y ∈ b, GOnly y) {s : State}
    {Q : State → Prop} (h : WP isa (.block a) s fun t => WP isa (.block b) t Q) :
    WP isa (.block (Impl.Weave.weave a b)) s Q :=
  WP.weave (P := fun _ => True) ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    fun x hx y hy t _ => (comm (hb y hy) (ha x hx) t).symm⟩ trivial h

end VG.X86_64.GV
