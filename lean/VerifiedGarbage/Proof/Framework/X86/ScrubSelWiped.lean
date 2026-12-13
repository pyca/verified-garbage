module

public import VerifiedGarbage.Proof.Framework.X86.ScrubSel
public import VerifiedGarbage.Proof.Framework.X86.StackScratchWipe
import VerifiedGarbage.Proof.Framework.X86.Exec
import VerifiedGarbage.Proof.Framework.X86.Reduce
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Framework.Semantics

/-!
# Returning without secret residue, for code that wipes its scratch buffer with a loop (x86, 32-bit)

`withStackScratchWiped bytes n words c` (`Impl/StackScratch/X86.lean`) wipes
its buffer with a loop through `ecx` once it is 1 KiB or more (`wipeL`). The
residue analysis (`X86.rtaint`) follows a store's address only as `esp` plus
a constant, so it cannot follow that loop: it analyses instead the code with
each such wipe unrolled into passes from `esp` (`wipeT`,
`withStackScratchWipedR`), each pass leaving `ecx` and the flags as the
loop's does and then branching on the loop's condition to code that does
nothing either way, so that every run of the code is a run of its twin, with
the same trace and the same end (`Sub`, `wipeL_sub`, `wiped_sub`). The twin
then meets the code's contract in constant time (`Verified.ofSub`), and the
code returns without secret residue if the twin does (`NoResidue.ofSub`):
`verifiedScrubbedSelW` and `SelScrubW.scrubbed`, the theorems a registration
binds, take the residue analysis of the twin.
-/

@[expose] public section

namespace VG.X86.Scrub

open VG.Impl.Scrub.X86 VG.Impl.StackScratch.X86

/-! ## Inverting a run -/

theorem execBlock_cons_inv {i : Instr} {is : List Instr} {u x : State} {t : List Leak}
    (h : execBlock isa (i :: is) u = some (x, t)) :
    ∃ u₁ t', exec i u = some u₁ ∧ execBlock isa is u₁ = some (x, t') ∧
      t = (addrs i u).map Leak.addr ++ t' := by
  simp only [execBlock] at h
  split at h
  · cases h
  · rename_i u₁ he
    obtain ⟨⟨x', t'⟩, h', e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨u₁, t', he, h', rfl⟩

theorem execBlock_append_inv {a b : List Instr} {u x : State} {t : List Leak}
    (h : execBlock isa (a ++ b) u = some (x, t)) :
    ∃ w ta tb, execBlock isa a u = some (w, ta) ∧ execBlock isa b w = some (x, tb) ∧ t = ta ++ tb := by
  rw [execBlock_append] at h
  cases ha : execBlock isa a u with
  | none => rw [ha] at h; cases h
  | some p =>
    rw [ha, Option.bind_some] at h
    obtain ⟨⟨x', tb⟩, hb, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨p.1, p.2, tb, rfl, hb, rfl⟩

/-- Two states that differ at most in `ecx` and the flags. -/
structure XRel (u v : State) : Prop where
  gpr : ∀ r, r ≠ .ecx → u.gpr r = v.gpr r
  xmm : u.xmm = v.xmm
  mem : u.mem = v.mem
  rd : u.rd = v.rd
  wr : u.wr = v.wr
  uk : u.unknowns = v.unknowns
  mm : u.mm = v.mm
  mmx : u.mmx = v.mmx
  mxcsr : u.mxcsr = v.mxcsr
  mcdt : u.mcdt = v.mcdt
  syms : u.syms = v.syms

theorem XRel.refl (u : State) : XRel u u := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two states that differ at most in `ecx` and the flags, and agree on those,
are the same. -/
theorem XRel.eq {u v : State} (h : XRel u v) (hc : u.gpr .ecx = v.gpr .ecx) (hcf : u.cf = v.cf)
    (hzf : u.zf = v.zf) (hsf : u.sf = v.sf) (hof : u.of = v.of) : u = v := by
  have hg : u.gpr = v.gpr := funext fun r => by
    by_cases hr : r = .ecx
    · subst hr; exact hc
    · exact h.gpr r hr
  cases u; cases v
  simp only [State.mk.injEq]
  exact ⟨hg, hcf, hzf, hsf, hof, h.xmm, h.mm, h.mmx, h.mxcsr, h.mcdt, h.mem, h.rd, h.wr, h.uk, h.syms⟩

/-- A store of `xmm0` that succeeds from `u`, at the address that a store
from `esp` with displacement `d'` takes from `v`, which differs from `u` at
most in `ecx` and the flags: that store succeeds from `v`, with the same
memory after, and the same address. -/
theorem store_sim {m : MemOp} {d' : Nat} {u v u₁ : State} (h : exec (.movdquStore m .xmm0) u = some u₁)
    (hr : XRel u v) (ha : u.ea m = v.ea ⟨.esp, d'⟩) :
    exec (.movdquStore ⟨.esp, d'⟩ .xmm0) v = some { v with mem := u₁.mem } ∧
      XRel u₁ { v with mem := u₁.mem } ∧ u₁.gpr = u.gpr ∧ u₁.cf = u.cf ∧ u₁.zf = u.zf ∧ u₁.sf = u.sf ∧
      u₁.of = u.of ∧ addrs (.movdquStore m .xmm0) u = addrs (.movdquStore ⟨.esp, d'⟩ .xmm0) v := by
  simp only [reduceExec, State.store128] at h ⊢
  split at h
  · rename_i hin
    obtain rfl := (Option.some.inj h).symm
    have hin' : InRegions v.wr (v.ea ⟨.esp, d'⟩) 16 := by rw [← ha, ← hr.wr]; exact hin
    have hm : v.mem.writeW (v.ea ⟨.esp, d'⟩) (v.xmm .xmm0) = u.mem.writeW (u.ea m) (u.xmm .xmm0) := by
      rw [← ha, hr.mem, hr.xmm]
    refine ⟨by simp only [hin', ↓reduceIte, hm], ⟨hr.gpr, hr.xmm, rfl, hr.rd, hr.wr, hr.uk, hr.mm, hr.mmx,
      hr.mxcsr, hr.mcdt, hr.syms⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [addrs, ha]
  · cases h

/-! ## The twin of the wipe -/

/-- The four stores of pass `j` of `wipeL`'s loop, from `esp`. -/
def passR (off j : Nat) : List Instr :=
  [.movdquStore ⟨.esp, off + 64 * j⟩ .xmm0, .movdquStore ⟨.esp, off + 64 * j + 16⟩ .xmm0,
   .movdquStore ⟨.esp, off + 64 * j + 32⟩ .xmm0, .movdquStore ⟨.esp, off + 64 * j + 48⟩ .xmm0]

/-- Pass `j` of `wipeL`'s loop, as the residue analysis can follow it: its
stores from `esp`, then `ecx` and the flags as the pass leaves them
(`ecx = esp + 64 j`, `cmp ecx, esp`), then a branch on its condition that
does nothing either way, so that it leaks what the pass leaks. -/
def passT (off j : Nat) : Prog isa :=
  .seq (.block (passR off j ++ [.mov .ecx (.reg .esp), .alu .add .ecx (.imm (BitVec.ofNat 32 (64 * j))),
      .alu .cmp .ecx (.reg .esp)]))
    (.ite .ne (.block []) (.block []))

/-- Passes `j` down to `0`. -/
def passesT (off : Nat) : Nat → Prog isa
  | 0 => passT off 0
  | j + 1 => .seq (passT off (j + 1)) (passesT off j)

/-- The address of a store at `ecx + d` with `ecx = E + 64 j` is that of a
store at `esp + 64 j + d` with `esp = E`. -/
theorem ea_pass {u v : State} {E : BitVec 32} {off j d : Nat} (hc : u.gpr .ecx = E + BitVec.ofNat 32 (64 * j))
    (hs : v.gpr .esp = E) : u.ea ⟨.ecx, off + d⟩ = v.ea ⟨.esp, off + 64 * j + d⟩ := by
  simp only [State.ea, hc, hs]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * j + (off + d) = off + 64 * j + d by omega]

/-- A pass of `wipeL`'s loop that succeeds from `ecx = E + 64 (j + 1)`,
`esp = E`, is matched by the four stores of pass `j` of `wipeT` from a state
that differs at most in `ecx` and the flags; it ends with the flags of `cmp`
of `E + 64 j` and `E`. -/
theorem body_sim (E : BitVec 32) (off j : Nat) (hj : 64 * (j + 1) < 2 ^ 32) {u v u₁ : State} {t₁ : List Leak}
    (h : execBlock isa (loopBody off) u = some (u₁, t₁)) (hsp : u.gpr .esp = E)
    (hc : u.gpr .ecx = E + BitVec.ofNat 32 (64 * (j + 1))) (hr : XRel u v) :
    t₁ = bodyTrW E off j ∧ ∃ v₁, execBlock isa (passR off j) v = some (v₁, bodyTrW E off j) ∧ XRel u₁ v₁ ∧
      u₁.gpr .ecx = E + BitVec.ofNat 32 (64 * j) ∧ u₁.gpr .esp = E ∧ u₁.zf = some (j == 0) ∧
      u₁.cf = some (decide ((E + BitVec.ofNat 32 (64 * j)).toNat < E.toNat)) ∧
      u₁.zf = some (E + BitVec.ofNat 32 (64 * j) - E == 0) ∧ u₁.sf = some (E + BitVec.ofNat 32 (64 * j) - E).msb ∧
      u₁.of = some (subOverflow (E + BitVec.ofNat 32 (64 * j)) E (E + BitVec.ofNat 32 (64 * j) - E)) := by
  have hvsp : v.gpr .esp = E := (hr.gpr .esp (by decide)).symm.trans hsp
  obtain ⟨s₁, ta, e₁, h₁, rfl⟩ := execBlock_cons_inv h
  have e₁' : exec (.alu .sub .ecx (.imm 64) : Instr) u = some
      ((arithFlags u (u.gpr .ecx - 64) (decide ((u.gpr .ecx).toNat < (64 : BitVec 32).toNat))
        (subOverflow (u.gpr .ecx) 64 (u.gpr .ecx - 64))).setReg .ecx (u.gpr .ecx - 64)) := by
    simp only [reduceExec, execAlu, readSrc, Option.bind_some]
  rw [e₁'] at e₁
  have hs₁ := (Option.some.inj e₁).symm
  have c₁ : s₁.gpr .ecx = E + BitVec.ofNat 32 (64 * j) := by
    rw [hs₁, RegUpd.gpr_setReg_self, hc, show 64 * (j + 1) = 64 * j + 64 by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have r₁ : XRel s₁ v := by
    subst hs₁
    exact ⟨fun r hr' => by rw [RegUpd.gpr_setReg_of_ne _ _ hr']; exact hr.gpr r hr', hr.xmm,
      hr.mem, hr.rd, hr.wr, hr.uk, hr.mm, hr.mmx, hr.mxcsr, hr.mcdt, hr.syms⟩
  have sp₁ : s₁.gpr .esp = E := by rw [hs₁, RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact hsp
  -- the four stores
  obtain ⟨s₂, tb, e₂, h₂, rfl⟩ := execBlock_cons_inv h₁
  obtain ⟨f₂, r₂, g₂, -, -, -, -, a₂⟩ := store_sim (d' := off + 64 * j) e₂ r₁
    (by have := ea_pass (off := off) (d := 0) c₁ hvsp; simpa using this)
  obtain ⟨s₃, tc, e₃, h₃, rfl⟩ := execBlock_cons_inv h₂
  have c₂ : s₂.gpr .ecx = E + BitVec.ofNat 32 (64 * j) := by rw [g₂]; exact c₁
  obtain ⟨f₃, r₃, g₃, -, -, -, -, a₃⟩ := store_sim (d' := off + 64 * j + 16) e₃ r₂
    (ea_pass (d := 16) c₂ hvsp)
  obtain ⟨s₄, td, e₄, h₄, rfl⟩ := execBlock_cons_inv h₃
  have c₃ : s₃.gpr .ecx = E + BitVec.ofNat 32 (64 * j) := by rw [g₃]; exact c₂
  obtain ⟨f₄, r₄, g₄, -, -, -, -, a₄⟩ := store_sim (d' := off + 64 * j + 32) e₄ r₃
    (ea_pass (d := 32) c₃ hvsp)
  obtain ⟨s₅, te, e₅, h₅, rfl⟩ := execBlock_cons_inv h₄
  have c₄ : s₄.gpr .ecx = E + BitVec.ofNat 32 (64 * j) := by rw [g₄]; exact c₃
  obtain ⟨f₅, r₅, g₅, -, -, -, -, a₅⟩ := store_sim (d' := off + 64 * j + 48) e₅ r₄
    (ea_pass (d := 48) c₄ hvsp)
  have c₅ : s₅.gpr .ecx = E + BitVec.ofNat 32 (64 * j) := by rw [g₅]; exact c₄
  have sp₅ : s₅.gpr .esp = E := by rw [g₅, g₄, g₃, g₂]; exact sp₁
  -- `cmp ecx, esp`
  obtain ⟨s₆, tf, e₆, h₆, rfl⟩ := execBlock_cons_inv h₅
  simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h₆
  obtain ⟨rfl, rfl⟩ := h₆
  have e₆' : exec (.alu .cmp .ecx (.reg .esp) : Instr) s₅ = some
      (arithFlags s₅ (s₅.gpr .ecx - s₅.gpr .esp) (decide ((s₅.gpr .ecx).toNat < (s₅.gpr .esp).toNat))
        (subOverflow (s₅.gpr .ecx) (s₅.gpr .esp) (s₅.gpr .ecx - s₅.gpr .esp))) := by
    simp only [reduceExec, execAlu, readSrc, Option.bind_some]
  rw [e₆'] at e₆
  obtain rfl := (Option.some.inj e₆).symm
  have hd : s₅.gpr .ecx - s₅.gpr .esp = BitVec.ofNat 32 (64 * j) := by
    rw [c₅, sp₅, BitVec.add_comm E, BitVec.add_sub_cancel]
  refine ⟨?_, _, ?_, ⟨fun r hr' => r₅.gpr r hr', r₅.xmm, r₅.mem, r₅.rd, r₅.wr, r₅.uk, r₅.mm, r₅.mmx,
    r₅.mxcsr, r₅.mcdt, r₅.syms⟩, c₅, sp₅, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [addrs, List.map_nil, List.map_cons, List.nil_append, List.cons_append, List.append_nil,
      bodyTrW, State.ea, c₁, c₂, c₃, c₄]
  · simp only [passR, execBlock, f₂, f₃, f₄, f₅, Option.map_some, addrs, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, bodyTrW, State.ea, hvsp,
      Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Leak.addr.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega)
  · show some ((s₅.gpr .ecx - s₅.gpr .esp) == 0) = _
    rw [hd]
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rfl
    · have hne : BitVec.ofNat 32 (64 * j) ≠ 0 := fun h => by
        have e := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
        simp at e; omega
      rw [beq_false_of_ne hne, beq_false_of_ne (Nat.pos_iff_ne_zero.mp hpos)]
  · show some (decide ((s₅.gpr .ecx).toNat < (s₅.gpr .esp).toNat)) = _
    rw [c₅, sp₅]
  · show some ((s₅.gpr .ecx - s₅.gpr .esp) == 0) = _
    rw [c₅, sp₅]
  · show some ((s₅.gpr .ecx - s₅.gpr .esp).msb) = _
    rw [c₅, sp₅]
  · show some (subOverflow (s₅.gpr .ecx) (s₅.gpr .esp) (s₅.gpr .ecx - s₅.gpr .esp)) = _
    rw [c₅, sp₅]
theorem execBlock_nilW (s : State) : execBlock isa [] s = some (s, []) := rfl

/-- `mov ecx, esp; add ecx, k; cmp ecx, esp`, from a state that differs from
`u` at most in `ecx` and the flags, where `u` has `ecx = esp + k` and the
flags of that `cmp`: it ends in `u`. -/
theorem tail_sim {u w : State} {E x : BitVec 32} {k : Nat} (r : XRel u w) (hx : x = E + BitVec.ofNat 32 k)
    (hc : u.gpr .ecx = x) (hs : u.gpr .esp = E) (hcf : u.cf = some (decide (x.toNat < E.toNat)))
    (hzf : u.zf = some (x - E == 0)) (hsf : u.sf = some (x - E).msb)
    (hof : u.of = some (subOverflow x E (x - E))) :
    execBlock isa [.mov .ecx (.reg .esp), .alu .add .ecx (.imm (BitVec.ofNat 32 k)), .alu .cmp .ecx (.reg .esp)] w =
      some (u, []) := by
  have hws : w.gpr .esp = E := (r.gpr .esp (by decide)).symm.trans hs
  simp only [execBlock, isa, reduceExec, execAlu, readSrc, Option.map_some, Option.bind_some, addrs,
    srcAddrs, List.map_nil, List.nil_append, RegUpd.gpr_setReg_self, RegUpd.gpr_arithFlags,
    RegUpd.gpr_setReg_of_ne _ _ (show Reg.esp ≠ .ecx by decide), hws, ← hx,
    Option.some.injEq, Prod.mk.injEq, and_true]
  symm
  refine XRel.eq ⟨fun r' hr => ?_, r.xmm, r.mem, r.rd, r.wr, r.uk, r.mm, r.mmx, r.mxcsr, r.mcdt, r.syms⟩
    ?_ hcf hzf hsf hof
  · rw [RegUpd.gpr_arithFlags, RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags,
      RegUpd.gpr_setReg_of_ne _ _ hr]
    exact r.gpr r' hr
  · rw [RegUpd.gpr_arithFlags, RegUpd.gpr_setReg_self, hc]

/-- A pass of `wipeL`'s loop from `ecx = E + 64 (j + 1)`, `esp = E`, is a
run of `passT off j`'s block from a state that differs at most in `ecx` and
the flags, with the same trace and the same end. -/
theorem pass_sim (E : BitVec 32) (off j : Nat) (hj : 64 * (j + 1) < 2 ^ 32) {u v u₁ : State} {t₁ : List Leak}
    (h : execBlock isa (loopBody off) u = some (u₁, t₁)) (hsp : u.gpr .esp = E)
    (hc : u.gpr .ecx = E + BitVec.ofNat 32 (64 * (j + 1))) (hr : XRel u v) :
    execBlock isa (passR off j ++ [.mov .ecx (.reg .esp), .alu .add .ecx (.imm (BitVec.ofNat 32 (64 * j))),
      .alu .cmp .ecx (.reg .esp)]) v = some (u₁, t₁) ∧
      u₁.gpr .ecx = E + BitVec.ofNat 32 (64 * j) ∧ u₁.gpr .esp = E ∧ u₁.zf = some (j == 0) := by
  obtain ⟨rfl, v₁, ev, r₁, c₁, s₁, z₁, cf, zf, sf, of⟩ := body_sim E off j hj h hsp hc hr
  refine ⟨?_, c₁, s₁, z₁⟩
  rw [execBlock_append, ev, Option.bind_some, tail_sim r₁ rfl c₁ s₁ cf zf sf of]
  simp

/-- A run of `wipeL`'s loop from `ecx = E + 64 (j + 1)`, `esp = E`, is a run
of `passesT off j` from a state that differs at most in `ecx` and the flags,
with the same trace and the same end. -/
theorem loop_sim (E : BitVec 32) (off : Nat) : ∀ (j : Nat) {u v u' : State} {t : List Leak},
    64 * (j + 1) < 2 ^ 32 → Exec isa (.loop (.block (loopBody off)) .ne) u t u' →
    u.gpr .esp = E → u.gpr .ecx = E + BitVec.ofNat 32 (64 * (j + 1)) → XRel u v →
    Exec isa (passesT off j) v t u'
  | 0, u, v, u', t, hj, hx, hsp, hc, hr => by
    cases hx with
    | loopExit hb hcond =>
      cases hb with
      | block hb =>
        obtain ⟨ev, -, -, -⟩ := pass_sim E off 0 hj hb hsp hc hr
        exact .seq (.block ev) (.iteF hcond (.block (execBlock_nilW _)))
    | loopNext hb hcond _ =>
      cases hb with
      | block hb =>
        obtain ⟨-, -, -, z₁⟩ := pass_sim E off 0 hj hb hsp hc hr
        have h2 : Option.map (fun b => !b) (some (0 == 0)) = some true := by rw [← z₁]; exact hcond
        cases h2
  | j + 1, u, v, u', t, hj, hx, hsp, hc, hr => by
    cases hx with
    | loopExit hb hcond =>
      cases hb with
      | block hb =>
        obtain ⟨-, -, -, z₁⟩ := pass_sim E off (j + 1) hj hb hsp hc hr
        have h2 : Option.map (fun b => !b) (some (j + 1 == 0)) = some false := by rw [← z₁]; exact hcond
        cases h2
    | loopNext hb hcond hrest =>
      cases hb with
      | block hb =>
        obtain ⟨ev, c₁, s₁, -⟩ := pass_sim E off (j + 1) hj hb hsp hc hr
        rw [show ∀ a b : List Leak, a ++ .branch true :: b = (a ++ [.branch true]) ++ b by simp]
        exact .seq (.seq (.block ev) (.iteT hcond (.block (execBlock_nilW _))))
          (loop_sim E off j (by omega) hrest s₁ c₁ (XRel.refl _))

/-! ## Every run of the code is a run of its twin -/

/-- Every run of `L` is a run of `R`, with the same trace and the same end. -/
def Sub (L R : Prog isa) : Prop := ∀ {s t u}, Exec isa L s t u → Exec isa R s t u

/-- `wipeL`'s loop, after the block `hd` that ends `mov ecx, esp; add ecx, v`
(`wipeHead`), unrolled into passes the residue analysis can follow, if the
loop is `wipeL`'s and `v` is a positive multiple of 64. -/
def unrollW (hd b : List Instr) : Option (Prog isa) :=
  match b, hd.reverse with
  | [_, .movdquStore ⟨.ecx, off⟩ .xmm0, _, _, _, _], .alu .add .ecx (.imm v) :: .mov .ecx (.reg .esp) :: _ =>
    if b = loopBody off ∧ 64 ≤ v.toNat ∧ v.toNat % 64 = 0 then
      some (Code.seq (.block hd) (passesT off (v.toNat / 64 - 1)))
    else none
  | _, _ => none

/-- `.seq a b`, if it is `wipeL`'s loop and what precedes it, unrolled
(`unrollW`), followed by what follows it. -/
def special : Prog isa → Prog isa → Option (Prog isa)
  | .block hd, .seq (.loop (.block b) .ne) tl => (unrollW hd b).map (fun r => .seq r tl)
  | _, _ => none

/-- The code with every loop of `wipeL` (`withStackScratchWiped`'s wipe of a
buffer of 1 KiB or more) unrolled into passes from `esp` (`passesT`), which
the residue analysis can follow: every run of the code is a run of it, with
the same trace and the same end (`twin_sub`). It is never emitted. -/
def twin : Prog isa → Prog isa
  | .block is => .block is
  | .seq a b => (special a b).getD (.seq (twin a) (twin b))
  | .ite c a b => .ite c (twin a) (twin b)
  | .loop b c => .loop (twin b) c
  | .call n b => .call n (twin b)
  | .frame p b q => .frame p (twin b) q
  | .icall i n b nx => .icall i n (twin b) (twin nx)

theorem unroll_sub {hd b : List Instr} {r tl : Prog isa} (h : unrollW hd b = some r) {s u : State}
    {t : List Leak} (hx : Exec isa (.seq (.block hd) (.seq (.loop (.block b) .ne) tl)) s t u) :
    Exec isa (.seq r tl) s t u := by
  revert hx
  unfold unrollW at h
  split at h
  · rename_i off v rest e
    split at h
    · rename_i hc
      obtain ⟨hb, h64, hm⟩ := hc
      rw [hb]
      intro hx
      cases h
      have ehd : hd = rest.reverse ++ [.mov .ecx (.reg .esp), .alu .add .ecx (.imm v)] := by
        have := congrArg List.reverse e
        simpa using this
      obtain ⟨k, hk⟩ : ∃ k, v.toNat / 64 = k + 1 := ⟨v.toNat / 64 - 1, by omega⟩
      have hq : 64 * (k + 1) < 2 ^ 32 := by have := v.isLt; omega
      have hv : v = BitVec.ofNat 32 (64 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]; omega
      cases hx with | @seq _ _ _ sH _ tH tR hH hR =>
      cases hR with | @seq _ _ _ sL _ tL tM hLp hM =>
      cases hH with | block hH =>
      have hH' := hH
      rw [ehd] at hH'
      obtain ⟨w, ta, tb, -, hMA, -⟩ := execBlock_append_inv hH'
      simp only [execBlock, isa, reduceExec, execAlu, readSrc, Option.map_some, Option.bind_some, addrs,
        srcAddrs, List.map_nil, List.nil_append, RegUpd.gpr_setReg_self, Option.some.injEq,
        Prod.mk.injEq] at hMA
      obtain ⟨hsH, -⟩ := hMA
      have hsp : sH.gpr .esp = w.gpr .esp := by
        rw [← hsH, RegUpd.gpr_setReg_of_ne _ _ (by decide), RegUpd.gpr_arithFlags,
          RegUpd.gpr_setReg_of_ne _ _ (by decide)]
      have hc : sH.gpr .ecx = w.gpr .esp + BitVec.ofNat 32 (64 * (k + 1)) := by
        rw [← hsH, RegUpd.gpr_setReg_self, hv]
      rw [hk, Nat.add_sub_cancel, ← List.append_assoc]
      exact .seq (.seq (.block hH) (loop_sim _ _ k hq hLp hsp hc (XRel.refl _))) hM
    · cases h
  · cases h

theorem special_sub {a b r : Prog isa} (h : special a b = some r) {s u : State} {t : List Leak}
    (hx : Exec isa (.seq a b) s t u) : Exec isa r s t u := by
  unfold special at h
  split at h
  · obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
    exact unroll_sub h' hx
  · cases h

/-- Every run of the code is a run of its twin. -/
theorem twin_sub (c : Prog isa) : Sub c (twin c) := by
  intro s t u h
  induction h with
  | block h => exact .block h
  | @seq a b _ _ _ _ _ ha hb iha ihb =>
    show Exec isa ((special a b).getD _) _ _ _
    cases e : special a b with
    | none => exact .seq iha ihb
    | some r => exact special_sub e (.seq ha hb)
  | iteT hc _ ih => exact .iteT hc ih
  | iteF hc _ ih => exact .iteF hc ih
  | loopExit _ hc ih => exact .loopExit ih hc
  | loopNext _ hc _ ih ih' => exact .loopNext ih hc ih'
  | call h₁ _ h₃ ih => exact .call h₁ ih h₃
  | frame h₁ _ h₃ ih => exact .frame h₁ ih h₃
  | icall h₀ h₁ _ h₃ ih => exact .icall h₀ h₁ ih h₃
  | icallNext h₀ h₁ _ ih => exact .icallNext h₀ h₁ ih

/-- The twin meets the code's contract in constant time. -/
theorem Verified.ofSub {L R : Prog isa} {k : Contract isa} (hv : Verified target L k) (h : Sub L R) :
    Verified target R k := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp e₁ e₂ => ?_, hv.2.2⟩
  · obtain ⟨t, u, he, ha, hq⟩ := hv.1 s hs
    exact ⟨t, u, h he, ha, hq⟩
  · obtain ⟨_, _, f₁, -, -⟩ := hv.1 s₁ p₁
    obtain ⟨_, _, f₂, -, -⟩ := hv.1 s₂ p₂
    rw [(Exec.det e₁ (h f₁)).1, (Exec.det e₂ (h f₂)).1]
    exact hv.2.1 s₁ s₂ _ _ _ _ p₁ p₂ hp f₁ f₂

/-- The code returns without secret residue if its twin does. -/
theorem NoResidue.ofSub {L R : Prog isa} {k : Contract isa} {rb : Nat} (h : Sub L R)
    (hR : NoResidue R k rb) : NoResidue L k rb :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂ => hR s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu (h e₁) (h e₂)

/-- `verifiedScrubbedSel` with the residue analysis (`hres`, which the
kernel evaluates where the theorem is used: `⟨_, by taint_decide_ct⟩`) of the
code's twin (`twin`), for code that wipes a buffer of 1 KiB or more
(`withStackScratchWiped`), itself or in a function it calls: the theorem
about the code that a registration binds. -/
theorem verifiedScrubbedSelT {api : Api} (r : Unscrubbed api target) {n W rb : Nat}
    (ws : List Nat) {code : Prog isa} (hpost : PostOut r.contract (retBitsOf r)) (hs : selSide n ws W = true)
    (hres : ∃ hc, (rtaint.check (RTaint.init W 0) (twin (scrubSel rb n ws code)) hc).any (RTaint.done rb) = true)
    (hc : r.code = code := by rfl) (hW : r.stack = W := by rfl) (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubSel rb n ws code) r.contract rb := by
  subst hc hb
  obtain ⟨hn, hns, hws⟩ := of_selSide hs
  rw [← hW] at hns hres
  obtain ⟨pre, post, leak, ec⟩ := r.ofSig
  have hv := r.verified
  have hp := hpost
  unfold retBitsOf at hp hres ⊢
  rw [ec] at hv hp ⊢
  have hA := ScrubAbi.of r.consts api.sig r.tables
  have hv' := Verified.scrubSel hA hv hn hns hws rfl hp
  have h0 : r.stack ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le hn.1 hns)
  exact ⟨hv', NoResidue.ofSub (twin_sub _)
    (RTaint.noResidue_of_verified (Verified.ofSub hv' (twin_sub _))
      (sel_pre hA (fun _ _ _ hn h => wf_top hn h) h0)
      (fun _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)) hres), fun ty _ h => by cases ty <;> cases h⟩

/-- `SelScrub` with the residue analysis of the code's twin (`twin`). -/
def SelScrubT (W rb n : Nat) (ws : List Nat) (code : Prog isa) : Prop :=
  selSide n ws W = true ∧
    ∃ hc, (rtaint.check (RTaint.init W 0) (twin (scrubSel rb n ws code)) hc).any (RTaint.done rb) = true

theorem SelScrubT.scrubbed {api : Api} (r : Unscrubbed api target) {n W rb : Nat} {ws : List Nat}
    {code : Prog isa} (a : SelScrubT W rb n ws code) (hpost : PostOut r.contract (retBitsOf r))
    (hc : r.code = code := by rfl) (hW : r.stack = W := by rfl) (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubSel rb n ws code) r.contract rb :=
  verifiedScrubbedSelT r ws hpost a.1 a.2 hc hW hb

end VG.X86.Scrub
