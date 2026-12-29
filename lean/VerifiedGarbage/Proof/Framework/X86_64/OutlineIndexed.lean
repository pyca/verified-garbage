module

public import VerifiedGarbage.Impl.Outline.X86_64.Indexed
public import VerifiedGarbage.Proof.Framework.X86_64.Outline
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# A function that takes its operands' offsets in registers runs as the code it replaces (x86-64)

`indexed_ok`: the function of `Impl/Outline/X86_64/Indexed.lean` runs as the
code its `site` recognizes, but for the registers of its arguments
(`Shared.Ok`), given `Piece.ok`, which is evaluated once for each function.
The code runs from a state that differs in the arguments' registers as from
the state itself (`exec_deadStep`), and the same with an operand's offset
taken from its register, where that still has it (`viaReg_ok`).
-/

@[expose] public section

namespace VG.Proof.Outline.X86_64

open VG VG.X86_64 VG.Impl.Outline.X86_64 VG.Impl.Mont.X86_64

/-! ## Instructions with another operand -/

theorem mapMem_free {i : Instr} {m m' : MemOp} (h : memOf i = some m) {q : Reg} (hq : m'.noReg q = m.noReg q) :
    (i.mapMem fun _ => m').free q = i.free q := by
  cases i with
  | mov d src | alu op d src | mulx hi lo src | adcx d src | adox d src | cmov c d src =>
    cases src <;> cases h
    simp only [Instr.mapMem, Src.mapMem, Instr.free, Instr.regFree, Instr.implicit, Src.noReg, hq]
  | store m r => cases h; simp only [Instr.mapMem, Instr.free, Instr.regFree, Instr.implicit, hq]
  | _ => cases h

theorem mapMem_kills {i : Instr} {m m' : MemOp} (h : memOf i = some m) {q : Reg} (hq : m'.noReg q = m.noReg q) :
    (i.mapMem fun _ => m').kills q = i.kills q := by
  cases i with
  | mov d src | alu op d src | mulx hi lo src | adcx d src | adox d src | cmov c d src =>
    cases src <;> cases h
    simp only [Instr.mapMem, Src.mapMem, Instr.kills, Src.noReg, hq]
  | store m r => cases h; rfl
  | _ => cases h

/-- An operand of the same address does the same. -/
theorem exec_mapMem {i : Instr} {m m₁ m₂ : MemOp} (h : memOf i = some m) {s : State} (he : s.ea m₁ = s.ea m₂) :
    exec (i.mapMem fun _ => m₁) s = exec (i.mapMem fun _ => m₂) s ∧
      addrs (i.mapMem fun _ => m₁) s = addrs (i.mapMem fun _ => m₂) s := by
  cases i with
  | mov d src | alu op d src | mulx hi lo src | adcx d src | adox d src | cmov c d src =>
    cases src <;> cases h
    simp only [Instr.mapMem, Src.mapMem, reduceExec, execAlu, execMulx, execAdcx, execAdox, execCmov, readSrc, addrs, srcAddrs, he, and_self]
  | store m r => cases h; simp only [Instr.mapMem, reduceExec, addrs, he, and_self]
  | _ => cases h

theorem noReg_disp (d d' : Int) (q : Reg) : ({ base := .rdi, disp := d } : MemOp).noReg q = ({ base := .rdi, disp := d' } : MemOp).noReg q := rfl

theorem markIn_spec {marks : List Nat} {m : MemOp} {v : Nat} {d : Int} (h : markIn marks m = some (v, d)) :
    v ∈ marks ∧ m.base = .rdi ∧ m.index = none := by
  unfold markIn at h
  split at h
  · rename_i hi
    cases hb : m.base == Reg.rdi with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb, Bool.cond_true] at h
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨w, hw, rfl, _⟩ := h
      exact ⟨List.mem_of_find?_eq_some hw, beq_iff_eq.mp hb, hi⟩
  · cases h

theorem atOffs_cases (marks : List Nat) (off : Nat → Nat) (i : Instr) :
    ((memOf i).bind (markIn marks) = none ∧ atOffs marks off i = i) ∨
    ∃ m v d, memOf i = some m ∧ markIn marks m = some (v, d) ∧
      atOffs marks off i = i.mapMem fun _ => { base := .rdi, disp := off v + d } := by
  unfold atOffs
  cases h : (memOf i).bind (markIn marks) with
  | none => exact .inl ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨m, hm, hp⟩ := Option.bind_eq_some_iff.mp h
    exact .inr ⟨m, p.1, p.2, hm, hp, rfl⟩

theorem atOffs_free (marks : List Nat) (off : Nat → Nat) (i : Instr) (q : Reg) :
    (atOffs marks off i).free q = i.free q ∧ (atOffs marks off i).kills q = i.kills q := by
  rcases atOffs_cases marks off i with ⟨_, h⟩ | ⟨m, v, d, hm, hp, h⟩ <;> rw [h]
  · exact ⟨rfl, rfl⟩
  · obtain ⟨_, hb, hi⟩ := markIn_spec hp
    have hq : ({ base := .rdi, disp := (off v : Int) + d } : MemOp).noReg q = m.noReg q := by
      simp only [MemOp.noReg, hb, hi]
    exact ⟨mapMem_free hm hq, mapMem_kills hm hq⟩

theorem atOffs_deadStep (marks : List Nat) (off : Nat → Nat) (i : Instr) :
    ∀ D, deadStep (atOffs marks off i) D = deadStep i D
  | [] => rfl
  | q :: D => by
    simp only [deadStep, (atOffs_free marks off i q).1, (atOffs_free marks off i q).2, atOffs_deadStep marks off i D]

theorem atOffs_deadSteps (marks : List Nat) (off : Nat → Nat) :
    ∀ l D, deadSteps (l.map (atOffs marks off)) D = deadSteps l D
  | [], _ => rfl
  | i :: l, D => by
    simp only [List.map_cons, deadSteps, atOffs_deadStep]
    congr 1; funext D; exact atOffs_deadSteps marks off l D

theorem mapMem_key {i : Instr} {m m' : MemOp} {p : Instr.Key} (h : memOf i = some m) (hp : i.key = some p) :
    (i.mapMem fun _ => m').key = some { p with x := .mem m' } := by
  cases i with
  | mov d src | alu op d src | mulx hi lo src | adcx d src | adox d src | cmov c d src =>
    cases src <;> cases h
    cases hp; rfl
  | store m r => cases h; cases hp; rfl
  | _ => cases h

theorem template_same {marks : List Nat} {off : Nat → Nat} {i j : Instr} (h : (template marks i).same off j = true) :
    atOffs marks off i = j := by
  unfold Template.same template at h
  cases hp : i.key with
  | none =>
    simp only [hp, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
    unfold atOffs; rw [h.1]; exact h.2
  | some p =>
    cases hq : j.key with
    | none => simp only [hp, hq, Bool.false_eq_true] at h
    | some q =>
      cases hm : (memOf i).bind (markIn marks) with
      | none =>
        simp only [hp, hq, hm] at h
        unfold atOffs; rw [hm]
        rw [← Instr.key_instr hp, ← Instr.key_instr hq, Instr.Key.same_eq h]
      | some vd =>
        simp only [hp, hq, hm] at h
        obtain ⟨m, hm', _⟩ := Option.bind_eq_some_iff.mp hm
        unfold atOffs; rw [hm]
        show (i.mapMem fun _ => { base := .rdi, disp := off vd.1 + vd.2 }) = j
        rw [← Instr.key_instr (mapMem_key hm' hp), ← Instr.key_instr hq, ← Instr.Key.same_eq h]

theorem beginsAt_take {marks : List Nat} {off : Nat → Nat} : ∀ {p l : List Instr},
    beginsAt off (p.map (template marks)) l = true → l.take p.length = p.map (atOffs marks off)
  | [], _, _ => rfl
  | _ :: _, [], h => by cases h
  | i :: p, j :: l, h => by
    simp only [List.map_cons, beginsAt, Bool.and_eq_true] at h
    rw [List.length_cons, List.take_succ_cons, List.map_cons, beginsAt_take h.2, template_same h.1]

/-! ## Offsets in registers -/

/-- The registers of `K` have their arguments. -/
def Vals (args : List Arg) (off : Nat → Nat) (K : List Reg) (s : State) : Prop :=
  ∀ a ∈ args, a.reg ∈ K → s.gpr a.reg = a.val off

theorem gpr_of_free {i : Instr} {r : Reg} (hf : i.free r = true) {s s' : State} (h : exec i s = some s') :
    s'.gpr r = s.gpr r := by
  have h₁ : s.setReg r (s.gpr r) = s := by
    simp only [State.setReg]
    have : (fun q => if q = r then s.gpr r else s.gpr q) = s.gpr := by
      funext q; split
      · rename_i e; rw [e]
      · rfl
    rw [this]
  have h₂ := (exec_free (s := s) (x := s.gpr r) hf).1
  rw [h₁, h, Option.map_some, Option.some.injEq] at h₂
  rw [h₂]; simp [State.setReg]

theorem Vals.step {args : List Arg} {off : Nat → Nat} {K : List Reg} {i : Instr} {s s' : State} (h : Vals args off K s)
    (he : exec i s = some s') : Vals args off (K.filter fun r => i.free r) s' := fun a ha hr => by
  obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hr
  rw [gpr_of_free h₂ he, h a ha h₁]

theorem ofInt_off {v : Nat} (d : Int) (hv : v < 2 ^ 31) :
    BitVec.ofInt 64 ((v : Int) + d) = (BitVec.ofNat 32 v).setWidth 64 + BitVec.ofInt 64 d := by
  rw [BitVec.ofInt_add, BitVec.ofInt_natCast]
  congr 1
  exact BitVec.eq_of_toNat_eq (by simp; omega)

theorem ea_ixI {s : State} {r : Reg} {v : Nat} {d : Int} (hv : v < 2 ^ 31) (h : s.gpr r = (BitVec.ofNat 32 v).setWidth 64) :
    s.ea (ixI r d) = s.ea { base := .rdi, disp := v + d } := by
  simp only [State.ea, ixI, h, BitVec.mul_one, ofInt_off d hv, BitVec.add_assoc]

theorem low_append (x y : BitVec 32) : ((x ++ y : BitVec 64).setWidth 32) = y := by
  ext i hi
  simp only [BitVec.getElem_setWidth]
  rw [BitVec.getLsbD_append]
  simp [hi]

theorem high_append (x y : BitVec 32) : ((x ++ y : BitVec 64).rotateRight 32).setWidth 32 = x := by
  ext i hi
  simp only [BitVec.getElem_setWidth]
  rw [BitVec.getLsbD_rotateRight]
  have : 32 % 64 = 32 := rfl
  rw [this, ite_eq_left (by omega), BitVec.getLsbD_append, ite_eq_right (by omega)]
  rw [show 32 + i - 32 = i by omega, BitVec.getLsbD_eq_getElem hi]

theorem bswap_swap (x y : BitVec 32) : (bswap64 (bswap32 x ++ y)).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bswap64, bswap32, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i)) with h | h | h | h <;>
    (repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])) <;>
    simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
  · rw [show 56 + i - 32 - 8 - 8 - 8 = i by omega, decide_eq_true (by omega)]; rfl
  · rw [show 8 + (48 + (i - 8) - 32 - 8 - 8) = i by omega, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
  · rw [show 16 + (40 + (i - 8 - 8) - 32 - 8) = i by omega, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
  · rw [show 24 + (32 + (i - 8 - 8 - 8) - 32) = i by omega, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl

theorem mem_of_lookup {β : Type} {v : Nat} {b : β} : ∀ {l : List (Nat × β)}, l.lookup v = some b → (v, b) ∈ l
  | [], h => by cases h
  | (w, c) :: l, h => by
    rw [List.lookup_cons] at h
    cases e : v == w with
    | true => rw [e] at h; cases h; rw [beq_iff_eq.mp e]; exact List.mem_cons_self
    | false => rw [e] at h; exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- The load through its own destination, which holds the offset first. -/
theorem via_tmp {i : Instr} {m : MemOp} {v : Nat} {d : Int} (hm : memOf i = some m) (hmb : m.base = .rdi) (hmi : m.index = none)
    (hv : v < 2 ^ 31) (hk : i.kills (loadReg i) = true) (s : State) :
    exec (i.mapMem fun _ => ixI (loadReg i) d) (s.setReg (loadReg i) ((BitVec.ofNat 32 v).setWidth 64)) =
        exec (i.mapMem fun _ => { base := .rdi, disp := v + d }) s ∧
      addrs (i.mapMem fun _ => ixI (loadReg i) d) (s.setReg (loadReg i) ((BitVec.ofNat 32 v).setWidth 64)) =
        addrs (i.mapMem fun _ => { base := .rdi, disp := v + d }) s := by
  have h₁ := exec_mapMem hm (ea_ixI (s := s.setReg (loadReg i) ((BitVec.ofNat 32 v).setWidth 64)) (r := loadReg i) (d := d) hv (by
    simp [State.setReg]))
  have h₂ : (i.mapMem fun _ => ({ base := .rdi, disp := v + d } : MemOp)).kills (loadReg i) = true := by
    rw [mapMem_kills hm (by simp only [MemOp.noReg, hmb, hmi]), hk]
  have h₃ := exec_kills (s := s) (x := (BitVec.ofNat 32 v).setWidth 64) h₂
  exact ⟨h₁.1.trans h₃.1, h₁.2.trans h₃.2⟩

theorem execBlock_one {i : Instr} {s s' : State} (h : exec i s = some s') :
    execBlock isa [i] s = some (s', (addrs i s).map Leak.addr) := by
  simp only [execBlock]
  rw [show exec i s = some s' from h]
  simp only [Option.map_some, List.append_nil]

theorem execBlock_cons_nil {i : Instr} {l : List Instr} {s s₁ s' : State} {t : List Leak} (h : exec i s = some s₁)
    (ha : addrs i s = []) (hl : execBlock isa l s₁ = some (s', t)) : execBlock isa (i :: l) s = some (s', t) := by
  simp only [execBlock]
  rw [show exec i s = some s₁ from h]
  simp only [hl, Option.map_some, show addrs i s = [] from ha, List.map_nil, List.nil_append]

theorem ptrOk_spec {args : List Arg} {v : Nat} {p : Ptr} (h : ptrOk args v p = true) {off : Nat → Nat} {K : List Reg}
    {s : State} (hV : Vals args off K s) :
    match p with
    | .reg r => r ∈ K → s.gpr r = (BitVec.ofNat 32 (off v)).setWidth 64
    | .low r => r ∈ K → (s.gpr r).setWidth 32 = BitVec.ofNat 32 (off v)
    | .high r => r ∈ K → ((s.gpr r).rotateRight 32).setWidth 32 = BitVec.ofNat 32 (off v) := by
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
  have hV := hV a ha
  cases p <;> cases a <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    intro hr <;> have e := hV hr <;> simp only [Arg.reg, Arg.val] at e <;> simp only [e, low_append, high_append]

theorem viaReg_ok {marks : List Nat} {ps : List (Nat × Ptr)} {args : List Arg} {off : Nat → Nat}
    (hoff : ∀ v ∈ marks, off v < 2 ^ 31) (hps : ∀ p ∈ ps, ptrOk args p.1 p.2 = true) {K : List Reg} {i : Instr}
    (hi : viaOk marks ps K i = true) {s s' : State} (hV : Vals args off K s) (he : exec (atOffs marks off i) s = some s') :
    execBlock isa (viaReg marks ps i) s = some (s', (addrs (atOffs marks off i) s).map Leak.addr) := by
  rcases atOffs_cases marks off i with ⟨h₀, h⟩ | ⟨m, v, d, hm, hp, h⟩
  · rw [h] at he ⊢
    unfold viaReg; rw [h₀]
    exact execBlock_one he
  · rw [h] at he ⊢
    obtain ⟨hv, hmb, hmi⟩ := markIn_spec hp
    have hv := hoff v hv
    have hb : (memOf i).bind (markIn marks) = some (v, d) := by rw [hm]; exact hp
    unfold viaOk at hi; unfold viaReg
    simp only [hb] at hi ⊢
    cases hl : ps.lookup v with
    | none => rw [hl] at hi; cases hi
    | some p =>
      have hpk := ptrOk_spec (hps (v, p) (mem_of_lookup hl)) hV
      rw [hl] at hi
      cases p with
      | reg r =>
        have hr := hpk (by simpa using hi)
        have := exec_mapMem hm (ea_ixI (s := s) (d := d) hv hr)
        rw [← this.2]
        exact execBlock_one (this.1.trans he)
      | low r =>
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
        have hr := hpk (by simpa using hi.1.1)
        obtain ⟨h₁, h₂⟩ := via_tmp (d := d) hm hmb hmi hv hi.2 s
        refine execBlock_cons_nil (s₁ := s.setReg (loadReg i) ((BitVec.ofNat 32 (off v)).setWidth 64)) ?_ rfl ?_
        · simp only [reduceExec, readSrc32, Option.map_some, State.setReg32, hr]
        · rw [← h₂]; exact execBlock_one (h₁.trans he)
      | high r =>
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
        have hr := hpk (by simpa using hi.1.1)
        obtain ⟨h₁, h₂⟩ := via_tmp (d := d) hm hmb hmi hv hi.2 s
        refine execBlock_cons_nil (s₁ := s.setReg (loadReg i) ((s.gpr r).rotateRight 32)) ?_ rfl ?_
        · simp only [reduceExec, execRorx]; rfl
        refine execBlock_cons_nil (s₁ := s.setReg (loadReg i) ((BitVec.ofNat 32 (off v)).setWidth 64)) ?_ rfl ?_
        · simp only [reduceExec, readSrc32, Option.map_some, State.setReg32, setReg_setReg_same]
          rw [show (s.setReg (loadReg i) ((s.gpr r).rotateRight 32)).gpr (loadReg i) = (s.gpr r).rotateRight 32 by simp [State.setReg], hr]
        · rw [← h₂]; exact execBlock_one (h₁.trans he)

/-- The code runs with its operands' offsets in registers as with them written out, from states that differ in `D`. -/
theorem via_ok {marks : List Nat} {ps : List (Nat × Ptr)} {args : List Arg} {off : Nat → Nat}
    (hoff : ∀ v ∈ marks, off v < 2 ^ 31) (hps : ∀ p ∈ ps, ptrOk args p.1 p.2 = true) : ∀ {l : List Instr} {K D D' : List Reg}
    {s v s' : State} {t : List Leak}, allViaOk marks ps l K = true → deadSteps l D = some D' → Eqv D s v → Vals args off K v →
    execBlock isa (l.map (atOffs marks off)) s = some (s', t) →
    ∃ v', execBlock isa (l.flatMap (viaReg marks ps)) v = some (v', t) ∧ Eqv D' s' v' ∧ Vals args off (keptBy l K) v'
  | [], K, D, D', s, v, s', t, _, hd, h, hV, he => by
    cases hd; cases he; exact ⟨v, rfl, h, hV⟩
  | i :: l, K, D, D', s, v, s', t, hk, hd, h, hV, he => by
    simp only [allViaOk, Bool.and_eq_true] at hk
    simp only [deadSteps, Option.bind_eq_some_iff] at hd
    obtain ⟨D₁, hd₁, hd⟩ := hd
    rw [List.map_cons, ← List.singleton_append] at he
    obtain ⟨s₁, t₁, t₂, e₁, e₂, rfl⟩ := execBlock_append_some he
    have ex : exec (atOffs marks off i) s = some s₁ := by
      simp only [execBlock] at e₁
      cases hx : exec (atOffs marks off i) s with
      | none => rw [hx] at e₁; cases e₁
      | some u => rw [hx] at e₁; cases e₁; rfl
    rw [execBlock_one ex] at e₁; cases e₁
    obtain ⟨v₁, h₁, h₂, h₃⟩ := exec_deadStep (by rw [atOffs_deadStep]; exact hd₁) h ex
    have h₄ := viaReg_ok hoff hps hk.1 hV h₁
    rw [h₂] at h₄
    have hV₁ : Vals args off (K.filter fun r => i.free r) v₁ := by
      have := hV.step h₁
      simpa only [(atOffs_free marks off i _).1] using this
    obtain ⟨v', h₅, h₆, h₇⟩ := via_ok hoff hps hk.2 hd h₃ hV₁ e₂
    exact ⟨v', by rw [List.flatMap_cons]; exact execBlock_append_of h₄ h₅, h₆, h₇⟩

/-! ## The arguments -/

theorem exec_set (off : Nat → Nat) (a : Arg) (s : State) :
    exec (a.set off) s = some (s.setReg a.reg (a.val off)) ∧ addrs (a.set off) s = [] := by
  cases a <;> exact ⟨rfl, rfl⟩

theorem sets_ok {off : Nat → Nat} : ∀ {args : List Arg}, regsOk (args.map Arg.reg) = true → ∀ s : State,
    ∃ v, execBlock isa (args.map (Arg.set off)) s = some (v, []) ∧ Eqv (args.map Arg.reg) s v ∧
      Vals args off (args.map Arg.reg) v
  | [], _, s => ⟨s, rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | a :: args, h, s => by
    simp only [List.map_cons, regsOk, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    obtain ⟨v, h₁, h₂, h₃⟩ := sets_ok (off := off) h.2 (s.setReg a.reg (a.val off))
    refine ⟨v, execBlock_cons_nil (exec_set off a s).1 (exec_set off a s).2 h₁, ⟨_, h₂⟩, fun b hb _ => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [(eqv_iff.mp h₂).1 _ h.1.2]; simp [State.setReg]
    · exact h₃ b hb (List.mem_map_of_mem hb)

theorem deadSteps_append : ∀ (l l' : List Instr) (D : List Reg), deadSteps (l ++ l') D = (deadSteps l D).bind (deadSteps l')
  | [], _, _ => rfl
  | i :: l, l', D => by
    simp only [List.cons_append, deadSteps, Option.bind_assoc]
    congr 1; funext D; exact deadSteps_append l l' D

/-- The function runs as the code its `site` recognizes, but for the registers of its arguments. -/
theorem indexed_ok {name : String} {P : Piece} (h : P.ok = true) : (indexed name P).Ok := by
  intro l k args hs s s' t he
  simp only [Piece.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hr, hps⟩, hd⟩, hpre⟩, hout⟩ := h
  simp only [indexed, Piece.site, Bool.cond_eq_ite, Bool.and_eq_true] at hs
  split at hs
  case isFalse => cases hs
  rename_i hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  generalize offOf (P.marks.map fun v => (v, offAt P.code l v)) = off at hc ⊢
  have hoff : ∀ v ∈ P.marks, off v < 2 ^ 31 := fun v hv => of_decide_eq_true (List.all_eq_true.mp hc.2 v hv)
  have hl := beginsAt_take hc.1
  rw [hl, Piece.code, List.map_append] at he
  obtain ⟨s₁, t₁, t₂, e₁, e₂, rfl⟩ := execBlock_append_some he
  obtain ⟨v₀, a₁, a₂, a₃⟩ := sets_ok (off := off) hr s
  obtain ⟨D', hD'⟩ := Option.isSome_iff_exists.mp hd
  have hD := hD'
  rw [Piece.code, deadSteps_append, Option.bind_eq_some_iff] at hD
  obtain ⟨D₁, d₁, d₂⟩ := hD
  obtain ⟨v₁, b₁, b₂, b₃⟩ := via_ok hoff (fun p hp => List.all_eq_true.mp hps p hp) hpre d₁ a₂ a₃ e₁
  simp only [indexed, hD', Option.getD_some, Piece.body]
  cases ho : P.out with
  | none =>
    rw [ho] at hout
    rw [List.isEmpty_iff.mp hout] at e₂ d₂
    cases e₂; cases d₂
    exact ⟨v₁, by simpa using execBlock_append_of a₁ b₁, b₂⟩
  | some p =>
    obtain ⟨r, w⟩ := p
    rw [ho] at hout
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hout
    obtain ⟨⟨⟨hk, hDr⟩, ha⟩, hpost⟩ := hout
    rw [d₁, Option.getD_some] at hDr
    obtain ⟨x, hg⟩ : ∃ x, v₁.gpr r = bswap32 (BitVec.ofNat 32 (off w)) ++ x := by
      obtain ⟨a, ha, h⟩ := List.any_eq_true.mp ha
      have := b₃ a ha
      cases a with
      | swap r' x w' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, this hk⟩
      | _ => cases h
    let v₂ := v₁.setReg r ((BitVec.ofNat 32 (off w)).setWidth 64)
    have h₂ : Eqv D₁ s₁ v₂ := by
      obtain ⟨g₁, g₂⟩ := eqv_iff.mp b₂
      refine eqv_iff.mpr ⟨fun q hq => ?_, ?_⟩
      · rw [show v₂.gpr q = v₁.gpr q from setQ_gpr fun e => hq (e ▸ hDr)]; exact g₁ q hq
      · show v₂ = { s₁ with gpr := v₂.gpr }
        simp only [v₂, State.setReg]; rw [g₂]
    obtain ⟨v', c₁, c₂, _⟩ := via_ok (args := [.one r w]) (v := v₂) hoff (fun p hp => by
        cases List.mem_singleton.mp hp; simp [ptrOk]) hpost d₂ h₂ (fun a ha _ => by
        cases List.mem_singleton.mp ha; simp [v₂, State.setReg, Arg.reg, Arg.val]) e₂
    refine ⟨v', ?_, c₂⟩
    have c₀ : execBlock isa (.bswap r :: .mov32 r (.reg r) :: P.post.flatMap (viaReg P.marks [(w, .reg r)])) v₁ = some (v', t₂) := by
      refine execBlock_cons_nil (s₁ := v₁.setReg r (bswap64 (v₁.gpr r))) rfl rfl
        (execBlock_cons_nil (s₁ := v₂) ?_ rfl c₁)
      simp only [reduceExec, readSrc32, Option.map_some, State.setReg32, setReg_setReg_same]
      rw [show (v₁.setReg r (bswap64 (v₁.gpr r))).gpr r = bswap64 (v₁.gpr r) by simp [State.setReg], hg, bswap_swap]
    simpa using execBlock_append_of a₁ (execBlock_append_of b₁ c₀)

end VG.Proof.Outline.X86_64
