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
a constant, so it cannot follow that loop: it analyses instead
`withStackScratchWipedR`, whose wipe (`wipeR`) makes the same stores in the
same order, from `esp`, and leaves `ecx` and the flags as the loop leaves
them. Any run of `wipeL` (from any state) is matched by a run of `wipeR` that
ends in the same state, with the same addresses in its trace but none of the
loop's branches (`wipeL_sim`); so any run of the function is matched by a
run of the analysed code that ends in the same state, with the same trace
but in the wipe (`code_sim`). The analysed code then meets the function's
contract in constant time (`Verified.ofSim`), and the function returns
without secret residue if the analysed code does (`verifiedScrubbedSelW`,
the theorem a registration binds).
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

/-! ## The loop and its twin -/

/-- The four stores of pass `j` of `wipeR`. -/
def passR (off j : Nat) : List Instr :=
  [.movdquStore ⟨.esp, off + 64 * j⟩ .xmm0, .movdquStore ⟨.esp, off + 64 * j + 16⟩ .xmm0,
   .movdquStore ⟨.esp, off + 64 * j + 32⟩ .xmm0, .movdquStore ⟨.esp, off + 64 * j + 48⟩ .xmm0]

theorem passesR_succ (off j : Nat) : passesR off (j + 1) = passR off j ++ passesR off j := rfl

/-- The trace of `passesR off q` from `esp = E`: the addresses of
`loopTrW E off (q - 1)`, without its branches. -/
def passesTr (E : BitVec 32) (off : Nat) : Nat → List Leak
  | 0 => []
  | j + 1 => bodyTrW E off j ++ passesTr E off j

/-- The address of a store at `ecx + d` with `ecx = E + 64 j` is that of a
store at `esp + 64 j + d` with `esp = E`. -/
theorem ea_pass {u v : State} {E : BitVec 32} {off j d : Nat} (hc : u.gpr .ecx = E + BitVec.ofNat 32 (64 * j))
    (hs : v.gpr .esp = E) : u.ea ⟨.ecx, off + d⟩ = v.ea ⟨.esp, off + 64 * j + d⟩ := by
  simp only [State.ea, hc, hs]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * j + (off + d) = off + 64 * j + d by omega]

/-- A pass of `wipeL`'s loop that succeeds from `ecx = E + 64 (j + 1)`,
`esp = E`, is matched by the four stores of pass `j` of `wipeR` from a state
that differs at most in `ecx` and the flags. -/
theorem body_sim (E : BitVec 32) (off j : Nat) (hj : 64 * (j + 1) < 2 ^ 32) {u v u₁ : State} {t₁ : List Leak}
    (h : execBlock isa (loopBody off) u = some (u₁, t₁)) (hsp : u.gpr .esp = E)
    (hc : u.gpr .ecx = E + BitVec.ofNat 32 (64 * (j + 1))) (hr : XRel u v) :
    t₁ = bodyTrW E off j ∧ ∃ v₁, execBlock isa (passR off j) v = some (v₁, bodyTrW E off j) ∧ XRel u₁ v₁ ∧
      u₁.gpr .ecx = E + BitVec.ofNat 32 (64 * j) ∧ u₁.gpr .esp = E ∧ u₁.zf = some (j == 0) ∧
      (j = 0 → u₁.cf = some false ∧ u₁.of = some false ∧ u₁.sf = some false) := by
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
    r₅.mxcsr, r₅.mcdt, r₅.syms⟩, c₅, sp₅, ?_, fun hj0 => ?_⟩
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
  · subst hj0
    have he : s₅.gpr .ecx = s₅.gpr .esp := by rw [c₅, sp₅]; simp
    refine ⟨?_, ?_, ?_⟩
    · show some (decide ((s₅.gpr .ecx).toNat < (s₅.gpr .esp).toNat)) = some false
      rw [he]; simp
    · show some (subOverflow (s₅.gpr .ecx) (s₅.gpr .esp) (s₅.gpr .ecx - s₅.gpr .esp)) = some false
      rw [he]; simp [subOverflow]
    · show some ((s₅.gpr .ecx - s₅.gpr .esp).msb) = some false
      rw [he]; simp

/-- A run of `wipeL`'s loop from `ecx = E + 64 (j + 1)`, `esp = E`, is
matched by `passesR off (j + 1)` from a state that differs at most in `ecx`
and the flags; the loop ends with `ecx = esp` and the flags of `cmp` of
equal values. -/
theorem loop_sim (E : BitVec 32) (off : Nat) : ∀ (j : Nat) {u v u' : State} {t : List Leak},
    64 * (j + 1) < 2 ^ 32 → Exec isa (.loop (.block (loopBody off)) .ne) u t u' →
    u.gpr .esp = E → u.gpr .ecx = E + BitVec.ofNat 32 (64 * (j + 1)) → XRel u v →
    t = loopTrW E off j ∧ ∃ v', execBlock isa (passesR off (j + 1)) v = some (v', passesTr E off (j + 1)) ∧
      XRel u' v' ∧ u'.gpr .ecx = E ∧ u'.gpr .esp = E ∧ u'.cf = some false ∧ u'.of = some false ∧
      u'.zf = some true ∧ u'.sf = some false
  | 0, u, v, u', t, hj, hx, hsp, hc, hr => by
    cases hx with
    | loopExit hb hcond =>
      cases hb with
      | block hb =>
        obtain ⟨rfl, v₁, ev, r₁, c₁, s₁, z₁, f₁⟩ := body_sim E off 0 hj hb hsp hc hr
        obtain ⟨cf, of, sf⟩ := f₁ rfl
        refine ⟨rfl, v₁, ?_, r₁, by rw [c₁]; simp, s₁, cf, of, by rw [z₁]; rfl, sf⟩
        rw [passesR_succ, execBlock_append, ev, Option.bind_some]
        simp [passesR, execBlock, passesTr]
    | loopNext hb hcond _ =>
      cases hb with
      | block hb =>
        obtain ⟨-, -, -, -, -, -, z₁, -⟩ := body_sim E off 0 hj hb hsp hc hr
        have h2 : Option.map (fun b => !b) (some (0 == 0)) = some true := by rw [← z₁]; exact hcond
        cases h2
  | j + 1, u, v, u', t, hj, hx, hsp, hc, hr => by
    cases hx with
    | loopExit hb hcond =>
      cases hb with
      | block hb =>
        obtain ⟨-, -, -, -, -, -, z₁, -⟩ := body_sim E off (j + 1) hj hb hsp hc hr
        have h2 : Option.map (fun b => !b) (some (j + 1 == 0)) = some false := by rw [← z₁]; exact hcond
        cases h2
    | loopNext hb hcond hrest =>
      cases hb with
      | block hb =>
        obtain ⟨rfl, v₁, ev, r₁, c₁, s₁, -, -⟩ := body_sim E off (j + 1) hj hb hsp hc hr
        obtain ⟨rfl, v', ev', r', c', s', cf, of, zf, sf⟩ := loop_sim E off j (by omega) hrest s₁ c₁ r₁
        refine ⟨rfl, v', ?_, r', c', s', cf, of, zf, sf⟩
        rw [passesR_succ, execBlock_append, ev, Option.bind_some, ev']
        rfl

/-- What `wipeR off words` leaks from `esp = E`, after the stores that
`wipeL off words` makes first, when it loops. -/
theorem passesTr_filter (E : BitVec 32) (off : Nat) : ∀ j,
    (loopTrW E off j).filter (fun l => match l with | .addr _ => true | _ => false) = passesTr E off (j + 1)
  | 0 => by simp [loopTrW, passesTr, bodyTrW]
  | j + 1 => by
    simp only [loopTrW, List.filter_append, List.filter_cons, passesTr_filter E off j]
    simp [passesTr, bodyTrW]

/-- A run of `wipeL off words` that loops, from any state, is matched by a run
of `wipeR off words` that ends in the same state: they leak the same
addresses `ta` first, then the loop's trace or its addresses
(`passesTr_filter`). -/
theorem wipeL_sim (off words : Nat) (hl : Impl.StackScratch.X86.loopMin ≤ words / 4 ∧ words < 2 ^ 20)
    {u u' : State} {t : List Leak} (h : Exec isa (wipeL off words) u t u') :
    ∃ ta E, t = ta ++ (loopTrW E off (words / 16 - 1) ++ []) ∧
      execBlock isa (wipeR off words) u = some (u', ta ++ passesTr E off (words / 16)) := by
  have hl' : 64 ≤ words / 4 := hl.1
  obtain ⟨k, hk⟩ : ∃ k, words / 16 = k + 1 := ⟨words / 16 - 1, by omega⟩
  have hq : 64 * (k + 1) < 2 ^ 32 := by have := hl.2; omega
  rw [wipeL, ite_eq_left_of_eq_true _ _ (eq_true hl)] at h
  cases h with | @seq _ _ _ sH _ tH tR hH hR =>
  cases hR with | @seq _ _ _ sL _ tL tM hLp hM =>
  cases hH with | block hH =>
  cases hM with | block hM =>
  -- the stores before the loop, which `wipeR` makes too
  generalize hP0 : ([.xop (.bin .pxor .xmm0 .xmm0), .mov .ecx (.imm 0)] ++
    (wipeStores16 (off + 64 * (words / 16)) (words / 4 % 4) ++ wipeStores (off + 16 * (words / 4)) (words % 4)) :
      List Instr) = P0
  have eHead : wipeHead off words = P0 ++
      [.mov .ecx (.reg .esp), .alu .add .ecx (.imm (BitVec.ofNat 32 (64 * (words / 16))))] := by
    rw [← hP0]; simp only [wipeHead, List.cons_append, List.nil_append, List.append_assoc]
  have eR : wipeR off words = P0 ++
      (passesR off (k + 1) ++ [.mov .ecx (.reg .esp), .alu .cmp .ecx (.reg .esp), .mov .ecx (.imm 0)]) := by
    rw [← hP0, wipeR, ite_eq_left_of_eq_true _ _ (eq_true hl), hk]; simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [eHead] at hH
  obtain ⟨w, ta, tb, hP, hMA, rfl⟩ := execBlock_append_inv hH
  generalize hE : w.gpr .esp = E
  -- `mov ecx, esp; add ecx, 64 (k + 1)`
  have e₃ : execBlock isa [.mov .ecx (.reg .esp), .alu .add .ecx (.imm (BitVec.ofNat 32 (64 * (words / 16))))] w =
      some ((arithFlags (w.setReg .ecx (w.gpr .esp)) (w.gpr .esp + BitVec.ofNat 32 (64 * (words / 16)))
        (decide (2 ^ 32 ≤ (w.gpr .esp).toNat + (BitVec.ofNat 32 (64 * (words / 16))).toNat))
        (addOverflow (w.gpr .esp) (BitVec.ofNat 32 (64 * (words / 16)))
          (w.gpr .esp + BitVec.ofNat 32 (64 * (words / 16))))).setReg .ecx
        (w.gpr .esp + BitVec.ofNat 32 (64 * (words / 16))), []) := by
    simp only [execBlock, isa, reduceExec, execAlu, readSrc, Option.map_some, Option.bind_some, addrs,
      srcAddrs, List.map_nil, List.nil_append, RegUpd.gpr_setReg_self]
  rw [e₃, Option.some.injEq, Prod.mk.injEq] at hMA
  obtain ⟨rfl, rfl⟩ := hMA
  have rH : XRel ((arithFlags (w.setReg .ecx (w.gpr .esp)) (w.gpr .esp + BitVec.ofNat 32 (64 * (words / 16)))
        (decide (2 ^ 32 ≤ (w.gpr .esp).toNat + (BitVec.ofNat 32 (64 * (words / 16))).toNat))
        (addOverflow (w.gpr .esp) (BitVec.ofNat 32 (64 * (words / 16)))
          (w.gpr .esp + BitVec.ofNat 32 (64 * (words / 16))))).setReg .ecx
        (w.gpr .esp + BitVec.ofNat 32 (64 * (words / 16)))) w :=
    ⟨fun r hr => by rw [RegUpd.gpr_setReg_of_ne _ _ hr]; exact RegUpd.gpr_setReg_of_ne _ _ hr,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, v', ev', r', c', s', cf, of, zf, sf⟩ := loop_sim E off k hq hLp
    (by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide)]; exact hE)
    (by rw [RegUpd.gpr_setReg_self, hE, hk]) rH
  -- `mov ecx, 0`
  have e₄ : execBlock isa [.mov .ecx (.imm 0)] sL = some (sL.setReg .ecx 0, []) := by
    simp only [execBlock, isa, reduceExec, readSrc, Option.map_some, addrs, srcAddrs, List.map_nil,
      List.nil_append]
  rw [e₄, Option.some.injEq, Prod.mk.injEq] at hM
  obtain ⟨rfl, rfl⟩ := hM
  have hvsp : v'.gpr .esp = E := (r'.gpr .esp (by decide)).symm.trans s'
  -- the end of `wipeR`
  have e₅ : execBlock isa [.mov .ecx (.reg .esp), .alu .cmp .ecx (.reg .esp), .mov .ecx (.imm 0)] v' =
      some (sL.setReg .ecx 0, []) := by
    simp only [execBlock, isa, reduceExec, execAlu, readSrc, Option.map_some, Option.bind_some, addrs,
      srcAddrs, List.map_nil, List.nil_append, RegUpd.gpr_setReg_self,
      RegUpd.gpr_setReg_of_ne _ _ (show Reg.esp ≠ .ecx by decide), Option.some.injEq, Prod.mk.injEq, and_true]
    symm
    refine XRel.eq ⟨fun r hr => ?_, r'.xmm, r'.mem, r'.rd, r'.wr, r'.uk, r'.mm, r'.mmx, r'.mxcsr, r'.mcdt,
      r'.syms⟩ (by simp [RegUpd.gpr_setReg_self]) ?_ ?_ ?_ ?_
    · rw [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_setReg_of_ne _ _ hr]
      change sL.gpr r = (State.setReg v' Reg.ecx (v'.gpr Reg.esp)).gpr r
      rw [RegUpd.gpr_setReg_of_ne _ _ hr]; exact r'.gpr r hr
    · change sL.cf = some (decide ((v'.gpr .esp).toNat < (v'.gpr .esp).toNat)); rw [cf]; simp
    · change sL.zf = some (v'.gpr .esp - v'.gpr .esp == 0); rw [zf]; simp
    · change sL.sf = some ((v'.gpr .esp - v'.gpr .esp).msb); rw [sf]; simp
    · change sL.of = some (subOverflow (v'.gpr .esp) (v'.gpr .esp) (v'.gpr .esp - v'.gpr .esp))
      rw [of]; simp [subOverflow]
  refine ⟨ta, E, by rw [hk]; simp, ?_⟩
  rw [eR, execBlock_append, hP, Option.bind_some, execBlock_append, ev', Option.bind_some, e₅, hk]
  simp

theorem loopTrW_length (E E' : BitVec 32) (off : Nat) : ∀ j, (loopTrW E off j).length = (loopTrW E' off j).length
  | 0 => by simp [loopTrW, bodyTrW]
  | j + 1 => by simp [loopTrW, bodyTrW, loopTrW_length E E' off j]

/-! ## The function and its analysed twin -/

/-- When `wipeL` does not loop, the analysed twin is the function itself. -/
theorem wipedR_eq {bytes n words : Nat} {c : Prog isa}
    (hl : ¬ (Impl.StackScratch.X86.loopMin ≤ words / 4 ∧ words < 2 ^ 20)) :
    withStackScratchWipedR bytes n words c = withStackScratchWiped bytes n words c := by
  simp only [withStackScratchWipedR, withStackScratchWiped, wipeL, wipeR, ite_eq_right_of_eq_false _ _ (eq_false hl)]

/-- A run of the function, when its wipe loops, is matched by a run of the
analysed twin that ends in the same state: they leak the same `P`, then the
loop's trace or its addresses. -/
theorem code_sim {bytes n words : Nat} {c : Prog isa}
    (hl : Impl.StackScratch.X86.loopMin ≤ words / 4 ∧ words < 2 ^ 20)
    {s u : State} {t : List Leak} (h : Exec isa (withStackScratchWiped bytes n words c) s t u) :
    ∃ P E, t = P ++ loopTrW E (8 + 4 * n) (words / 16 - 1) ∧
      Exec isa (withStackScratchWipedR bytes n words c) s (P ++ passesTr E (8 + 4 * n) (words / 16)) u := by
  unfold withStackScratchWiped withStackScratch at h
  cases h with | @frame _ _ _ _ s₁ s₂ _ tb hpush hb hpop =>
  cases hb with | @seq _ _ _ sA _ tA tR hA hR =>
  cases hR with | @seq _ _ _ sC _ tc tW hc hW =>
  obtain ⟨ta, E, rfl, eR⟩ := wipeL_sim _ words hl hW
  refine ⟨tA ++ (tc ++ ta), E, by simp [addrs], ?_⟩
  have := Exec.frame (M := isa) hpush (.seq hA (.seq hc (.block eR))) hpop
  simpa [addrs, withStackScratchWipedR, withStackScratch, List.append_assoc] using this

/-- The analysed twin meets the function's contract in constant time. -/
theorem Verified.wipedR {bytes n words : Nat} {c : Prog isa} {k : Contract isa}
    (hv : Verified target (withStackScratchWiped bytes n words c) k) :
    Verified target (withStackScratchWipedR bytes n words c) k := by
  by_cases hl : Impl.StackScratch.X86.loopMin ≤ words / 4 ∧ words < 2 ^ 20
  · refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ u₁ u₂ p₁ p₂ hp e₁ e₂ => ?_, hv.2.2⟩
    · obtain ⟨t, u, he, ha, hq⟩ := hv.1 s hs
      obtain ⟨P, E, -, eR⟩ := code_sim hl he
      exact ⟨_, u, eR, ha, hq⟩
    · obtain ⟨_, _, f₁, -, -⟩ := hv.1 s₁ p₁
      obtain ⟨_, _, f₂, -, -⟩ := hv.1 s₂ p₂
      have hL := hv.2.1 s₁ s₂ _ _ _ _ p₁ p₂ hp f₁ f₂
      obtain ⟨P₁, E₁, rfl, g₁⟩ := code_sim hl f₁
      obtain ⟨P₂, E₂, rfl, g₂⟩ := code_sim hl f₂
      rw [(Exec.det e₁ g₁).1, (Exec.det e₂ g₂).1]
      obtain ⟨rfl, hW⟩ := List.append_inj hL
        (by have := congrArg List.length hL; simp only [List.length_append] at this
            rw [loopTrW_length E₁ E₂] at this; omega)
      have hq : words / 16 = words / 16 - 1 + 1 := by have := hl.1; simp only [Impl.StackScratch.X86.loopMin] at this; omega
      rw [hq, ← passesTr_filter E₁, ← passesTr_filter E₂, hW]
  · rw [wipedR_eq hl]; exact hv

/-- The function returns without secret residue, followed by `scrubSel`'s
clearing, if its analysed twin does. -/
theorem noResidue_wipedR {rb n' bytes n words : Nat} {ws : List Nat} {c : Prog isa} {k : Contract isa}
    (h : NoResidue (scrubSel rb n' ws (withStackScratchWipedR bytes n words c)) k rb) :
    NoResidue (scrubSel rb n' ws (withStackScratchWiped bytes n words c)) k rb := by
  by_cases hl : Impl.StackScratch.X86.loopMin ≤ words / 4 ∧ words < 2 ^ 20
  · intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂
    cases e₁ with | seq a₁ b₁ =>
    cases e₂ with | seq a₂ b₂ =>
    obtain ⟨_, _, -, a₁'⟩ := code_sim hl a₁
    obtain ⟨_, _, -, a₂'⟩ := code_sim hl a₂
    exact h _ _ _ _ _ _ h₁ h₂ hp ho hu (.seq a₁' b₁) (.seq a₂' b₂)
  · rw [wipedR_eq hl] at h; exact h

/-- `verifiedScrubbedSel` for code that wipes its own scratch buffer
(`withStackScratchWiped`), with the residue analysis (`hres`, which the
kernel evaluates where the theorem is used: `⟨_, by taint_decide_ct⟩`) of its
analysed twin (`withStackScratchWipedR`), which wipes its buffer as the
analysis can follow: the theorem about the code that a registration binds. -/
theorem verifiedScrubbedSelW {api : Api} (r : Unscrubbed api target) {n W rb bytes m words : Nat}
    (ws : List Nat) {c : Prog isa} (hpost : PostOut r.contract (retBitsOf r)) (hs : selSide n ws W = true)
    (hres : ∃ hc, (rtaint.check (RTaint.init W 0)
      (scrubSel rb n ws (withStackScratchWipedR bytes m words c)) hc).any (RTaint.done rb) = true)
    (hc : r.code = withStackScratchWiped bytes m words c := by rfl) (hW : r.stack = W := by rfl)
    (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubSel rb n ws (withStackScratchWiped bytes m words c)) r.contract rb := by
  subst hb
  obtain ⟨hn, hns, hws⟩ := of_selSide hs
  rw [← hW] at hns hres
  obtain ⟨pre, post, leak, ec⟩ := r.ofSig
  have hv := r.verified
  have hp := hpost
  rw [hc] at hv
  unfold retBitsOf at hp hres ⊢
  rw [ec] at hv hp ⊢
  have hA := ScrubAbi.of r.consts api.sig r.tables
  have hv' := Verified.scrubSel hA hv hn hns hws rfl hp
  have hvR := Verified.scrubSel hA (Verified.wipedR hv) hn hns hws rfl hp
  have h0 : r.stack ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le hn.1 hns)
  exact ⟨hv', noResidue_wipedR (RTaint.noResidue_of_verified hvR (sel_pre hA (fun _ _ _ hn h => wf_top hn h) h0)
    (fun _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)) hres), fun ty _ h => by cases ty <;> cases h⟩

end VG.X86.Scrub
