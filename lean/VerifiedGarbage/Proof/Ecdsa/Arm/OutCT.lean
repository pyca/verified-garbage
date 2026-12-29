module

public import VerifiedGarbage.Proof.Ecdsa.Arm.Layout
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.Arm.Taint

/-!
# The curves' functions on 32-bit ARM: `out` is public

The functions that write to `out` keep the pointer in the working space
(`Cfg.outAt`) and read it back at their end (`Cfg.outLoad`). The taint
analysis takes what is read from memory for secret, so it cannot prove the
writes to `out` constant time. The correctness proof says what is read is
`out` (`OutPub`), which is public. So the constant time of such a function is
two checks (`constantTime_out`): of its code up to `outLoad`, from its
arguments, and of the rest from `r12` and `lr`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Arm

open VG VG.Arm

theorem addr_inj {a b : BitVec 32} (h : State.addr a = State.addr b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have e := congrArg BitVec.toNat h
  simp only [State.addr, BitVec.toNat_setWidth] at e
  rwa [Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))] at e

/-- Pieces of code in sequence. -/
def pieces : List (Prog isa) → Prog isa
  | [] => .block []
  | p :: ps => .seq p (pieces ps)

/-- Piece `i` of `pieces`. -/
def piece : Prog isa → Nat → Prog isa
  | .seq a _, 0 => a
  | .seq _ b, i + 1 => piece b i
  | p, _ => p

/-- Code whose first piece leaves the working space in `r12` and `out` in
`lr`, both public, is constant time if its first piece is and, from those two
registers, its second is. -/
theorem relCT_out {Pre : State → Prop} {Pub : State → State → Prop} {C : Prog isa}
    (h₀ : RelCT isa (fun s t => Pre s ∧ Pre t ∧ Pub s t) (piece C 0) fun _ _ => True)
    {base : State → Addr} {out : State → BitVec 32}
    (ho : ∀ s t, Pub s t → base s = base t ∧ out s = out t) (hC : C = .seq (piece C 0) (piece C 1))
    (hw : ∀ s, Pre s → WP isa (piece C 0) s (OutPub (base s) (out s)))
    {h₁ : VG.Taint.Hint VG.Arm.taint.T}
    (e₁ : (VG.Arm.taint.check (VG.Arm.Taint.ofRegs [.r12, .lr]) (piece C 1) h₁).isSome = true) :
    ConstantTime isa Pre Pub C := by
  rw [hC]
  refine RelCT.constantTime (Q := fun _ _ => True) (RelCT.seq (RelCT.wpDep h₀
    fun s t h => ⟨hw s h.1, hw t h.2.1⟩) ?_)
  refine RelCT.mono (RelCT.taint (A := VG.Arm.taint) (VG.Arm.Taint.ofRegs [.r12, .lr])
    (P := fun x y => ∀ r ∈ [Reg.r12, .lr], x.gpr r = y.gpr r) (fun _ _ h => VG.Arm.Taint.agree_ofRegs h) e₁)
    (fun x y ⟨_, s, t, h, hx, hy⟩ r hr => ?_) fun _ _ h => h
  obtain ⟨hb, he⟩ := ho s t h.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact addr_inj ((hx.r12.trans hb).trans hy.r12.symm)
  · exact (hx.lr.trans he).trans hy.lr.symm

/-- `relCT_out` with the first piece checked by a taint analysis. -/
theorem constantTime_out_of_exists {A : VG.Taint isa} {Pre : State → Prop} {Pub : State → State → Prop} {C : Prog isa}
    (τ : A.T) (hp : ∀ s t, Pre s → Pre t → Pub s t → A.Agree τ s t) {base : State → Addr} {out : State → BitVec 32}
    (ho : ∀ s t, Pub s t → base s = base t ∧ out s = out t) (hC : C = .seq (piece C 0) (piece C 1))
    (hw : ∀ s, Pre s → WP isa (piece C 0) s (OutPub (base s) (out s)))
    (e₀ : ∃ h₀ : VG.Taint.Hint A.T, (A.check τ (piece C 0) h₀).isSome = true)
    {h₁ : VG.Taint.Hint VG.Arm.taint.T}
    (e₁ : (VG.Arm.taint.check (VG.Arm.Taint.ofRegs [.r12, .lr]) (piece C 1) h₁).isSome = true) :
    ConstantTime isa Pre Pub C :=
  relCT_out (e₀.elim fun _ e₀ => RelCT.taint τ (fun s t h => hp s t h.1 h.2.1 h.2.2) e₀) ho hC hw e₁

/-- `constantTime_out_of_exists` with the hint of the first piece's check given by unification. -/
theorem constantTime_out {A : VG.Taint isa} {Pre : State → Prop} {Pub : State → State → Prop} {C : Prog isa}
    (τ : A.T) (hp : ∀ s t, Pre s → Pre t → Pub s t → A.Agree τ s t) {base : State → Addr} {out : State → BitVec 32}
    (ho : ∀ s t, Pub s t → base s = base t ∧ out s = out t) (hC : C = .seq (piece C 0) (piece C 1))
    (hw : ∀ s, Pre s → WP isa (piece C 0) s (OutPub (base s) (out s)))
    {h₀ : VG.Taint.Hint A.T} (e₀ : (A.check τ (piece C 0) h₀).isSome = true)
    {h₁ : VG.Taint.Hint VG.Arm.taint.T}
    (e₁ : (VG.Arm.taint.check (VG.Arm.Taint.ofRegs [.r12, .lr]) (piece C 1) h₁).isSome = true) :
    ConstantTime isa Pre Pub C :=
  constantTime_out_of_exists τ hp ho hC hw ⟨_, e₀⟩ e₁

end VG.Proof.Ecdsa.Arm
