module

public import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.X86_64.ResidueTaintSound
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# x86-64 taint tracking with pointers kept in memory

`taintP` is `taint` (`Proof/Framework/X86_64/Taint.lean`) that also knows
which 8 bytes of the writable regions hold the address of a byte of one
(`ptrs`): a 64-bit store of a register that holds one, at a known address,
adds such an entry; a store that may overlap an entry forgets it; and a
64-bit load of one gives the register its base back (`bases`). So a
function that keeps a pointer in its scratch space while it uses the
pointer's register for data, and stores secrets through it once it has
loaded it back, forgets only the slots those stores overlap, where `taint`
forgets them all.

It is for the checks of code that calls such a function: those of code
that keeps its pointers in registers are `taint`'s, which does less at every
instruction.
-/

@[expose] public section

namespace VG.X86_64

namespace Taint

/-- `taint`'s state, and `(i, o, j, k)`: the 8 bytes at offset `o` of
writable region `i` are the address of byte `k` of writable region `j`. -/
structure TP where
  t : T
  ptrs : List (Nat × Nat × Nat × Nat) := []
  deriving DecidableEq, Lean.ToExpr

/-- What `ptrs` says about a state. -/
def PtrsOk (τ : TP) (s : State) : Prop :=
  ∀ e ∈ τ.ptrs, e.2.1 + 8 ≤ τ.t.lens.getD e.1 0 ∧
    s.mem.readW (byteAddr s e.1 e.2.1) 64 = byteAddr s e.2.2.1 e.2.2.2

def AgreeP (τ : TP) (s₁ s₂ : State) : Prop := Agree τ.t s₁ s₂ ∧ PtrsOk τ s₁ ∧ PtrsOk τ s₂

/-- The base of the register `r`, if known. -/
def baseOf (τ : T) (r : Reg) : Option (Reg × Nat × Nat) := KList.find? (fun p => regEq p.1 r) τ.bases

/-- The pointers a store of `w` bytes at offset `d` of region `i` does not overlap. -/
def keepPtrs (ps : List (Nat × Nat × Nat × Nat)) (i d w : Nat) : List (Nat × Nat × Nat × Nat) :=
  match ps with
  | [] => []
  | ps => VG.Taint.filterKeep (fun e => !Nat.beq e.1 i || Nat.ble (e.2.1 + 8) d || Nat.ble (d + w) e.2.1) ps

/-- The pointers in memory after `i`. -/
def ptrsAfter (τ : TP) (i : Instr) : List (Nat × Nat × Nat × Nat) :=
  match RTaint.storeW i with
  | some (m, w) =>
    match addrOfK τ.t m with
    | some (ri, d) =>
      bif Nat.ble (d + w) (τ.t.lens.getD ri 0) then
        match i with
        | .store _ r =>
          match baseOf τ.t r with
          | some (_, j, k) => forceNat d fun d => forceNat k fun k => (ri, d, j, k) :: keepPtrs τ.ptrs ri d w
          | none => keepPtrs τ.ptrs ri d w
        | _ => keepPtrs τ.ptrs ri d w
      else []
    | none => []
  | none => bif RTaint.writesMem i then [] else τ.ptrs

/-- The pointer a 64-bit load at `m` gives, if it reads one. -/
def loadPtr (τ : TP) (m : MemOp) : Option (Nat × Nat × Nat × Nat) :=
  match τ.ptrs with
  | [] => none
  | ps =>
    match addrOfK τ.t m with
    | some (i, d) => KList.find? (fun e => Nat.beq e.1 i && Nat.beq e.2.1 d) ps
    | none => none

/-- `t`, with the address of byte `k` of region `j` in `r`. -/
def withBase (t : T) (r : Reg) (j k : Nat) : T :=
  match t with
  | ⟨rg, f, l, b, sl, lo, x, kr⟩ => ⟨rg, f, l, (r, j, k) :: b, sl, lo, x, kr⟩

/-- `taint`'s step, with the pointers. -/
def stepP (τ : TP) (i : Instr) : Option TP :=
  match stepKeep τ.t i with
  | none => none
  | some t' =>
    match i with
    | .mov d (.mem m) =>
      match loadPtr τ m with
      | some (_, _, j, k) => some ⟨withBase t' d j k, τ.ptrs⟩
      | none => some ⟨t', τ.ptrs⟩
    | i => some ⟨t', ptrsAfter τ i⟩

theorem mem_keepPtrs {ps : List (Nat × Nat × Nat × Nat)} {i d w : Nat} {e : Nat × Nat × Nat × Nat}
    (h : e ∈ keepPtrs ps i d w) : e ∈ ps ∧ (e.1 ≠ i ∨ e.2.1 + 8 ≤ d ∨ d + w ≤ e.2.1) := by
  unfold keepPtrs at h
  split at h
  · cases h
  · rw [VG.Taint.filterKeep_eq, List.mem_filter] at h
    refine ⟨h.1, ?_⟩
    have := h.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at this
    rcases this with (h | h) | h
    · exact .inl fun h' => by rw [h', Nat.beq_refl] at h; cases h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem baseOf_some {τ : T} {r q : Reg} {j k : Nat} (h : baseOf τ r = some (q, j, k)) : (r, j, k) ∈ τ.bases := by
  unfold baseOf at h
  rw [KList.find?_eq] at h
  have hq := List.find?_some h
  rw [regEq_eq, beq_iff_eq] at hq
  exact hq ▸ List.mem_of_find?_eq_some h

theorem lens_step {τ τ' : T} {i : Instr} (h : stepKeep τ i = some τ') : τ'.lens = τ.lens := by
  rw [stepKeep_eq] at h
  rcases stepKD_spec τ i with ⟨h', -⟩ | ⟨a, b, h₁, h₂, hab⟩
  · rw [h'] at h; cases h
  · rw [h₁] at h; cases h
    exact hab.lens.trans (step_lens h₂)

theorem ptrsAfter_ok {τ : TP} {i : Instr} {s s' : State} (hw : Wf τ.t s) (hp : PtrsOk τ s)
    (e : exec i s = some s') :
    ∀ q ∈ ptrsAfter τ i, q.2.1 + 8 ≤ τ.t.lens.getD q.1 0 ∧
      s'.mem.readW (byteAddr s' q.1 q.2.1) 64 = byteAddr s' q.2.2.1 q.2.2.2 := by
  have hwr := (RTaint.exec_frame e).1
  have hba : ∀ j k, byteAddr s' j k = byteAddr s j k := fun j k => by simp only [byteAddr, region, hwr]
  intro q hq
  rw [hba, hba]
  unfold ptrsAfter at hq
  split at hq
  · rename_i m w hsw
    split at hq
    · rename_i ri d hm
      rw [addrOfK_eq] at hm
      have hea := ea_of_addrOf hw hm
      rw [cond_eq_ite] at hq
      split at hq <;> [rename_i hfit; cases hq]
      rw [Nat.ble_eq] at hfit
      have hk : ∀ q ∈ keepPtrs τ.ptrs ri d w, q.2.1 + 8 ≤ τ.t.lens.getD q.1 0 ∧
          s'.mem.readW (byteAddr s q.1 q.2.1) 64 = byteAddr s q.2.2.1 q.2.2.2 := fun q hq => by
        obtain ⟨hq, hsep⟩ := mem_keepPtrs hq
        obtain ⟨hf, hr⟩ := hp q hq
        refine ⟨hf, hr ▸ Mem.readW_congr fun k hk => ?_⟩
        simp only [Nat.reduceDiv] at hk
        rw [byteAddr_add]
        apply RTaint.exec_store hsw e
        rw [hea]
        exact RTaint.byte_not_in hw (RTaint.storeW_pos hsw) hfit (by omega_using [hf, hk]) (by omega_using [hsep, hk])
      split at hq
      · rename_i m' r
        split at hq
        · rename_i b j k hb
          simp only [forceNat_eq] at hq
          rcases List.mem_cons.mp hq with rfl | hq
          · simp only [RTaint.storeW, Option.some.injEq, Prod.mk.injEq] at hsw
            obtain ⟨rfl, rfl⟩ := hsw
            refine ⟨hfit, ?_⟩
            rw [RTaint.exec_store_eq e]
            simp only
            rw [← hea, BitVec.setWidth_eq]
            exact (Mem.readW_writeW_self64 s.mem _ (s.gpr r)).trans (hw.2 _ (baseOf_some hb))
          · exact hk q hq
        · exact hk q hq
      · exact hk q hq
    · cases hq
  · rw [cond_eq_ite] at hq
    split at hq
    · cases hq
    · rename_i hwm
      rw [RTaint.exec_mem (Bool.of_not_eq_true hwm) e]
      exact hp q hq

/-- A state that differs in registers only, but for memory the same. -/
theorem PtrsOk.keep {τ τ' : TP} {s s' : State} (h : PtrsOk τ s) (hp : ∀ e ∈ τ'.ptrs, e ∈ τ.ptrs)
    (hl : τ'.t.lens = τ.t.lens) (hm : s'.mem = s.mem) (hw : s'.wr = s.wr) : PtrsOk τ' s' := by
  intro e he
  have := h e (hp e he)
  simp only [byteAddr, region] at this ⊢
  rw [hl, hm, hw]
  exact this

theorem loadPtr_ok {τ : TP} {m : MemOp} {q : Nat × Nat × Nat × Nat} (h : loadPtr τ m = some q)
    {s : State} (hw : Wf τ.t s) (hp : PtrsOk τ s) : s.mem.readW (s.ea m) 64 = byteAddr s q.2.2.1 q.2.2.2 := by
  unfold loadPtr at h
  split at h <;> [cases h; skip]
  split at h <;> [rename_i i d hm; cases h]
  rw [KList.find?_eq] at h
  rw [addrOfK_eq] at hm
  have hq := List.find?_some h
  simp only [Bool.and_eq_true] at hq
  have h1 := Nat.eq_of_beq_eq_true hq.1
  have h2 := Nat.eq_of_beq_eq_true hq.2
  rw [ea_of_addrOf hw hm, ← h1, ← h2]
  exact (hp q (List.mem_of_find?_eq_some h)).2

theorem Agree.withBase {t : T} {s₁ s₂ : State} (h : Agree t s₁ s₂) {r : Reg} {j k : Nat}
    (h₁ : s₁.gpr r = byteAddr s₁ j k) (h₂ : s₂.gpr r = byteAddr s₂ j k) :
    Agree (Taint.withBase t r j k) s₁ s₂ where
  rf := h.rf
  wr := h.wr
  wf₁ := ⟨h.wf₁.1, fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h₁
    · exact h.wf₁.2 p hp⟩
  wf₂ := ⟨h.wf₂.1, fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h₂
    · exact h.wf₂.2 p hp⟩
  ok := h.ok
  slots := h.slots
  lo := h.lo
  xr := h.xr
  kr := h.kr

theorem stepP_sound {τ τ' : TP} {i : Instr} {s₁ s₂ s₁' s₂' : State} (ha : AgreeP τ s₁ s₂)
    (hs : stepP τ i = some τ') (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') :
    addrs i s₁ = addrs i s₂ ∧ AgreeP τ' s₁' s₂' := by
  obtain ⟨hA, p₁, p₂⟩ := ha
  unfold stepP at hs
  split at hs <;> [cases hs; rename_i t' ht]
  obtain ⟨hl, hB⟩ := taint.step_sound (i := i) hA ht e₁ e₂
  refine ⟨hl, ?_⟩
  have hlens := lens_step ht
  split at hs
  · rename_i d m
    have mm : ∀ {s s'}, exec (.mov d (.mem m)) s = some s' → s'.mem = s.mem := fun e =>
      RTaint.exec_mem rfl e
    obtain ⟨g₁, w₁⟩ := RTaint.exec_mov_mem e₁
    obtain ⟨g₂, w₂⟩ := RTaint.exec_mov_mem e₂
    have hba : ∀ {s s' : State}, s'.wr = s.wr → ∀ j k, byteAddr s' j k = byteAddr s j k := fun h j k => by
      simp only [byteAddr, region, h]
    split at hs <;> cases hs
    · rename_i a o j k hq
      refine ⟨hB.withBase ?_ ?_, p₁.keep (fun _ h => h) hlens (mm e₁) w₁, p₂.keep (fun _ h => h) hlens (mm e₂) w₂⟩
      · rw [g₁]; exact (loadPtr_ok hq hA.wf₁ p₁).trans (hba w₁ j k).symm
      · rw [g₂]; exact (loadPtr_ok hq hA.wf₂ p₂).trans (hba w₂ j k).symm
    · exact ⟨hB, p₁.keep (fun _ h => h) hlens (mm e₁) w₁, p₂.keep (fun _ h => h) hlens (mm e₂) w₂⟩
  · cases hs
    exact ⟨hB, fun q hq => hlens ▸ ptrsAfter_ok hA.wf₁ p₁ e₁ q hq, fun q hq => hlens ▸ ptrsAfter_ok hA.wf₂ p₂ e₂ q hq⟩

/-- `ps` contains `e`. -/
def memPtr (e : Nat × Nat × Nat × Nat) (ps : List (Nat × Nat × Nat × Nat)) : Bool :=
  KList.any ps fun q => Nat.beq e.1 q.1 && Nat.beq e.2.1 q.2.1 && Nat.beq e.2.2.1 q.2.2.1 && Nat.beq e.2.2.2 q.2.2.2

theorem memPtr_mem {e : Nat × Nat × Nat × Nat} {ps : List (Nat × Nat × Nat × Nat)} (h : memPtr e ps = true) :
    e ∈ ps := by
  unfold memPtr at h
  rw [KList.any_eq, List.any_eq_true] at h
  obtain ⟨q, hq, h⟩ := h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact (Prod.ext (Nat.eq_of_beq_eq_true h1) (Prod.ext (Nat.eq_of_beq_eq_true h2)
    (Prod.ext (Nat.eq_of_beq_eq_true h3) (Nat.eq_of_beq_eq_true h4))) : e = q) ▸ hq

def leP (τ σ : TP) : Bool := leK τ.t σ.t && KList.all τ.ptrs (memPtr · σ.ptrs)

theorem leP_sound {τ σ : TP} {s₁ s₂ : State} (hle : leP τ σ = true) (h : AgreeP σ s₁ s₂) : AgreeP τ s₁ s₂ := by
  simp only [leP, Bool.and_eq_true, KList.all_eq, List.all_eq_true] at hle
  obtain ⟨h1, h2⟩ := hle
  have hl : τ.t.lens = σ.t.lens := by
    rw [leK_eq] at h1
    simp only [le, Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1.1.1.1.2
  exact ⟨taint.le_sound h1 h.1, h.2.1.keep (fun e he => memPtr_mem (h2 e he)) hl rfl rfl,
    h.2.2.keep (fun e he => memPtr_mem (h2 e he)) hl rfl rfl⟩

def meetP (τ₁ τ₂ : TP) : TP where
  t := meet τ₁.t τ₂.t
  ptrs := if τ₁.t.lens = τ₂.t.lens then KList.filter (memPtr · τ₂.ptrs) τ₁.ptrs else []

theorem meetP_ok {τ₁ τ₂ : TP} {s : State} (h : PtrsOk τ₁ s ∨ PtrsOk τ₂ s) : PtrsOk (meetP τ₁ τ₂) s := by
  intro e he
  simp only [meetP] at he ⊢
  split at he <;> [rename_i hl; cases he]
  rw [KList.filter_eq, List.mem_filter] at he
  simp only [meet, ite_eq_left hl]
  rcases h with h | h
  · exact h e he.1
  · rw [hl]; exact h e (memPtr_mem he.2)

/-- A call stores its return address at `rsp - 8`, which is not known to be
outside the writable regions. -/
def callStepP (τ : TP) : Option TP := (callStep τ.t).map fun t => ⟨t, []⟩

def retStepP (τ : TP) : Option TP := (retStep τ.t).map fun t => ⟨t, τ.ptrs⟩

theorem callP_sound {τ τ' : TP} {s₁ s₂ s₁' s₂' : State} (ha : AgreeP τ s₁ s₂) (hs : callStepP τ = some τ')
    (e₁ : isa.call s₁ = some s₁') (e₂ : isa.call s₂ = some s₂') :
    isa.callAddrs s₁ = isa.callAddrs s₂ ∧ AgreeP τ' s₁' s₂' := by
  unfold callStepP at hs
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨h₁, h₂⟩ := call_sound ha.1 ht e₁ e₂
  exact ⟨h₁, h₂, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem retP_sound {τ τ' : TP} {a₁ a₂ b₁ b₂ c₁ c₂ : State} (ha : AgreeP τ b₁ b₂) (hs : retStepP τ = some τ')
    (e₁ : isa.ret a₁ b₁ = some c₁) (e₂ : isa.ret a₂ b₂ = some c₂) :
    isa.retAddrs b₁ = isa.retAddrs b₂ ∧ AgreeP τ' c₁ c₂ := by
  unfold retStepP at hs
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨h₁, h₂⟩ := ret_sound ha.1 ht e₁ e₂
  have hl : t.lens = τ.t.lens := by
    unfold retStep at ht; split at ht <;> cases ht; rfl
  have mw : ∀ {a b c : State}, isa.ret a b = some c → c.mem = b.mem ∧ c.wr = b.wr := fun e => by
    simp only [isa, ret] at e; split at e <;> cases e; exact ⟨rfl, rfl⟩
  exact ⟨h₁, h₂, ha.2.1.keep (fun _ h => h) hl (mw e₁).1 (mw e₁).2,
    ha.2.2.keep (fun _ h => h) hl (mw e₂).1 (mw e₂).2⟩

end Taint

/-- Taint tracking for x86-64, with pointers kept in memory. -/
def taintP : VG.Taint isa where
  T := Taint.TP
  Agree := Taint.AgreeP
  step := Taint.stepP
  step_sound := Taint.stepP_sound
  condPub τ _ := τ.t.flags
  cond_sound h := Taint.cond_sound h.1
  meet := Taint.meetP
  meet_left h := ⟨Taint.meet_left h.1, Taint.meetP_ok (.inl h.2.1), Taint.meetP_ok (.inl h.2.2)⟩
  meet_right h := ⟨Taint.meet_right h.1, Taint.meetP_ok (.inr h.2.1), Taint.meetP_ok (.inr h.2.2)⟩
  le := Taint.leP
  le_sound := Taint.leP_sound
  call := Taint.callStepP
  call_sound := Taint.callP_sound
  ret := Taint.retStepP
  ret_sound := Taint.retP_sound
  -- Frames are not analysed.
  push _ _ := none
  push_sound _ h := by cases h
  pop _ _ := none
  pop_sound _ h := by cases h

kernel_fn VG.Taint.check taintP

/-- Two states that `taint` relates, with no pointer known in memory. -/
theorem Taint.Agree.toP {τ : Taint.T} {s₁ s₂ : State} (h : Taint.Agree τ s₁ s₂) :
    taintP.Agree (⟨τ, []⟩ : Taint.TP) s₁ s₂ :=
  ⟨h, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

end VG.X86_64
