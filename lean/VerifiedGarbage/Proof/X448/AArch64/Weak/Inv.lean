module

public import VerifiedGarbage.Proof.X448.AArch64.Weak.Ops
public import VerifiedGarbage.Proof.X448.Invert
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.X448.AArch64.Weak.Counters

/-!
# X448 on AArch64: runs of squarings

Untrusted: everything here is checked by Lean. The inversion reuses field
multiplication in a loop with its own counter. The field slots and memory
frame compose exactly as they do for straight-line operation lists.
-/

@[expose] public section

namespace VG.Proof.X448.AArch64.Weak

open VG VG.AArch64
open VG.Impl.X448.AArch64 (ld st slot X1 X2 Z2 X3 Z3 A B C D AA BB E DA CB T0 T1 T2 T3 T4 T5 T6 T7 SWAP BITS ACC TMP)
open VG.Impl.X448.AArch64.Weak

structure IKeep (base : Addr) (s t : State) : Prop where
  regs : Keeps (.x19 :: workRegs) s t
  mem : Outside2 base 64 2816 ACC 512 s.mem t.mem

theorem IKeep.trans {base : Addr} {s t u : State} (h : IKeep base s t) (h' : IKeep base t u) :
    IKeep base s u := ⟨h.regs.trans h'.regs, h.mem.trans h'.mem⟩

theorem IKeep.scr {base : Addr} {s t : State} (h : IKeep base s t) (hs : Scr s base) : Scr t base :=
  hs.of_keeps h.regs (by decide)

theorem Keep.ikeep {base : Addr} {s t : State} (h : Keep base s t) : IKeep base s t :=
  ⟨h.regs.mono (fun _ hr => List.mem_cons_of_mem _ hr), h.mem⟩

theorem counter_keep {base : Addr} {s t : State} (hg : ∀ r, r ≠ .x19 → t.gpr r = s.gpr r)
    (hm : t.mem = s.mem) (hr : t.rd = s.rd) (hw : t.wr = s.wr) : IKeep base s t :=
  ⟨⟨fun r h => hg r (fun he => h (by subst r; exact List.mem_cons_self)), hr, hw⟩,
    hm ▸ Outside2.refl _ _ _ _ _ _⟩

def ISpec (base : Addr) (code : Prog isa) (f : Env → Env) : Prop :=
  ∀ s, Scr s base → BoundedEnv s.mem base → WP isa code s fun t =>
    IKeep base s t ∧ BoundedEnv t.mem base ∧ E t.mem base = f (E s.mem base)

theorem ISpec.seq {base : Addr} {c₁ c₂ : Prog isa} {f g : Env → Env}
    (h₁ : ISpec base c₁ f) (h₂ : ISpec base c₂ g) :
    ISpec base (.seq c₁ c₂) (fun e => g (f e)) := fun s hs hb =>
  WP.seq (WP.mono (h₁ s hs hb) fun t ⟨tk, tb, te⟩ =>
    WP.mono (h₂ t (tk.scr hs) tb) fun u ⟨uk, ub, ue⟩ => ⟨tk.trans uk, ub, by rw [ue, te]⟩)

theorem opsI (base : Addr) (xs : List FieldOp) :
    ISpec base (ops (xs.map FieldOp.impl)) (applyOps xs) := fun _ hs hb =>
  WP.mono (ops_ok hs hb xs) fun _ ⟨tk, tb, te⟩ => ⟨tk.ikeep, tb, te⟩

def opSqn (o : Index) (n : Nat) (e : Env) : Env := Fun.update e o (Proof.X448.sqn (e o) n)

theorem opMul_update (o : Index) (e : Env) (v : Spec.X448.Fe) :
    opMul o o o (Fun.update e o v) = Fun.update e o (v * v) := by
  simp only [opMul, Fun.update_self, Fun.update_idem]

theorem sqnI (base : Addr) (o : Index) {n : Nat} (hn : 1 ≤ n) (hn' : n < 2 ^ 16) :
    ISpec base (Impl.X448.AArch64.Weak.sqn (slot o.val) n) (opSqn o n) := by
  intro s hs hb
  rw [Impl.X448.AArch64.Weak.sqn, WP.seq_iff]
  refine WP.mono (setCounter_ok s n hn') fun t ⟨tc, tg, tm, tr, tw⟩ => ?_
  have kt : IKeep base s t := counter_keep tg tm tr tw
  let inv := fun m (u : State) => 1 ≤ m ∧ m ≤ n ∧ IKeep base s u ∧ BoundedEnv u.mem base ∧
    u.gpr .x19 = BitVec.ofNat 64 m ∧
    E u.mem base = Fun.update (E s.mem base) o (Proof.X448.sqn (E s.mem base o) (n - m))
  refine WP.loop (M := isa) inv ?_ n t ?_
  · intro m u ⟨hm, hm', ku, bu, cu, eu⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega_using [hm]⟩
    rw [WP.seq_iff]
    refine WP.mono (mulE (ku.scr hs) bu o o o) fun v ⟨kv, bv, ev⟩ => ?_
    have cv : v.gpr .x19 = BitVec.ofNat 64 (m + 1) := (kv.regs.1 _ (by decide)).trans cu
    refine WP.mono (decCounter_ok (by omega_using [hn', hm']) cv) fun w ⟨cw, wg, wm, wr, ww, wz⟩ => ?_
    have kw : IKeep base s w := ku.trans (kv.ikeep.trans (counter_keep wg wm wr ww))
    have bw : BoundedEnv w.mem base := wm ▸ bv
    have ew : E w.mem base = Fun.update (E s.mem base) o (Proof.X448.sqn (E s.mem base o) (n - m)) := by
      rw [wm, ev, eu, opMul_update, ← Proof.X448.sqn]
      rw [show (n - (m + 1)).succ = n - m by omega_using [hm']]
    simp only [eval, State.read, BitVec.setWidth_eq, bne, wz]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl ⟨rfl, kw, bw, ew⟩
    · refine Or.inr ⟨?_, m, by omega_using [], hm, by omega_using [hm'], kw, bw, cw, ew⟩
      rw [decide_eq_false (by omega_using [hm] : ¬m = 0)]; rfl
  · refine ⟨hn, by omega_using [], kt, tm ▸ hb, tc, ?_⟩
    rw [tm, Nat.sub_self, Proof.X448.sqn, Fun.update_eq_self]

end VG.Proof.X448.AArch64.Weak

end

/-!
# X448 on AArch64: inversion

Untrusted: everything here is checked by Lean. The addition chain updates
slots 14–21 and leaves the ladder's coordinates available for the final
multiplication and encoding.
-/

@[expose] public section

namespace VG.Proof.X448.AArch64.Weak

open VG VG.AArch64
open VG.Impl.X448.AArch64 (ld st slot X1 X2 Z2 X3 Z3 A B C D AA BB E DA CB T0 T1 T2 T3 T4 T5 T6 T7 SWAP BITS ACC TMP)
open VG.Impl.X448.AArch64.Weak

/-- The field slots after the inversion's addition chain. -/
def invEnv (e : Env) : Env :=
  let e := applyOps [.copy 14 2] e
  let e := opSqn 14 1 e
  let e := applyOps [.mul 14 14 2, .copy 15 14] e
  let e := opSqn 15 2 e
  let e := applyOps [.mul 15 15 14, .copy 16 15] e
  let e := opSqn 16 4 e
  let e := applyOps [.mul 16 16 15, .copy 17 16] e
  let e := opSqn 17 8 e
  let e := applyOps [.mul 17 17 16, .copy 18 17] e
  let e := opSqn 18 16 e
  let e := applyOps [.mul 18 18 17, .copy 19 18] e
  let e := opSqn 19 32 e
  let e := applyOps [.mul 19 19 18, .copy 20 19] e
  let e := opSqn 20 64 e
  let e := applyOps [.mul 20 20 19] e
  let e := opSqn 20 64 e
  let e := applyOps [.mul 20 20 19] e
  let e := opSqn 20 16 e
  let e := applyOps [.mul 20 20 17] e
  let e := opSqn 20 8 e
  let e := applyOps [.mul 20 20 16] e
  let e := opSqn 20 4 e
  let e := applyOps [.mul 20 20 15] e
  let e := opSqn 20 2 e
  let e := applyOps [.mul 20 20 14, .copy 21 20] e
  let e := opSqn 21 1 e
  let e := applyOps [.mul 21 21 2] e
  let e := opSqn 21 225 e
  let e := opSqn 20 2 e
  applyOps [.mul 20 20 2, .mul 21 21 20] e

theorem invert_spec (base : Addr) : ISpec base Impl.X448.AArch64.Weak.invert invEnv := by
  have h : ISpec base _ _ :=
    (opsI base [.copy 14 2]).seq <|
    (sqnI base 14 (n := 1) (by decide) (by decide)).seq <|
    (opsI base [.mul 14 14 2, .copy 15 14]).seq <|
    (sqnI base 15 (n := 2) (by decide) (by decide)).seq <|
    (opsI base [.mul 15 15 14, .copy 16 15]).seq <|
    (sqnI base 16 (n := 4) (by decide) (by decide)).seq <|
    (opsI base [.mul 16 16 15, .copy 17 16]).seq <|
    (sqnI base 17 (n := 8) (by decide) (by decide)).seq <|
    (opsI base [.mul 17 17 16, .copy 18 17]).seq <|
    (sqnI base 18 (n := 16) (by decide) (by decide)).seq <|
    (opsI base [.mul 18 18 17, .copy 19 18]).seq <|
    (sqnI base 19 (n := 32) (by decide) (by decide)).seq <|
    (opsI base [.mul 19 19 18, .copy 20 19]).seq <|
    (sqnI base 20 (n := 64) (by decide) (by decide)).seq <|
    (opsI base [.mul 20 20 19]).seq <|
    (sqnI base 20 (n := 64) (by decide) (by decide)).seq <|
    (opsI base [.mul 20 20 19]).seq <|
    (sqnI base 20 (n := 16) (by decide) (by decide)).seq <|
    (opsI base [.mul 20 20 17]).seq <|
    (sqnI base 20 (n := 8) (by decide) (by decide)).seq <|
    (opsI base [.mul 20 20 16]).seq <|
    (sqnI base 20 (n := 4) (by decide) (by decide)).seq <|
    (opsI base [.mul 20 20 15]).seq <|
    (sqnI base 20 (n := 2) (by decide) (by decide)).seq <|
    (opsI base [.mul 20 20 14, .copy 21 20]).seq <|
    (sqnI base 21 (n := 1) (by decide) (by decide)).seq <|
    (opsI base [.mul 21 21 2]).seq <|
    (sqnI base 21 (n := 225) (by decide) (by decide)).seq <|
    (sqnI base 20 (n := 2) (by decide) (by decide)).seq <|
    (opsI base [.mul 20 20 2, .mul 21 21 20])
  exact h

theorem invEnv_eval (e : Env) : invEnv e 21 = Proof.X448.invert (e 2) := by
  simp only [↓reduceIte, invEnv, applyOps, FieldOp.apply, opMul, opCopy, opSqn,
    Fun.update_apply]
  rfl

theorem invEnv_x2 (e : Env) : invEnv e 1 = e 1 := by
  simp (config := {decide := true}) only [invEnv, applyOps, FieldOp.apply, opMul, opCopy, opSqn,
    Fun.update_apply, ite_true, ite_false]

theorem invert_ok {s : State} {base : Addr} (hs : Scr s base) (hb : BoundedEnv s.mem base) :
    WP isa Impl.X448.AArch64.Weak.invert s fun t =>
      IKeep base s t ∧ BoundedEnv t.mem base ∧ E t.mem base = invEnv (E s.mem base) :=
  invert_spec base s hs hb

end VG.Proof.X448.AArch64.Weak
