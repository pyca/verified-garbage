module

public import VerifiedGarbage.Proof.Framework.AArch64.Interleave
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Callee-saved vector registers saved and restored (AArch64)

`Exec.preservedV` keeps `v8`–`v15` of code none of whose instructions writes
them. Code that needs every vector register saves them in memory and restores
them: `runBlock_saved` keeps the registers a block stores at `[xb, #o]`
(`saveQ`), then runs code whose footprint (`blockFp`) does not write `xb`
nor those bytes, and then loads back (`restoreQ`), from any state. Code each
of whose blocks keeps `v8`–`v15` or does so (`keepsVS`, `savedOk`) keeps them
(`Exec.preservedV_saved`).
-/

@[expose] public section

namespace VG.AArch64

open Interleave

variable {xb : Reg}

/-! ## Blocks that save and restore vector registers -/

/-- `vs` stored at `[xb, #o]` on, sixteen bytes each. -/
def saveQ (xb : Reg) : Nat → List VReg → List Instr
  | _, [] => []
  | o, v :: vs => .strq v xb o :: saveQ xb (o + 16) vs

/-- `vs` loaded from `[xb, #o]` on. -/
def restoreQ (xb : Reg) : Nat → List VReg → List Instr
  | _, [] => []
  | o, v :: vs => .ldrq v xb o :: restoreQ xb (o + 16) vs

theorem runBlock_of_execBlock {is : List Instr} {s s' : State} {t : List Leak} (h : execBlock isa is s = some (s', t)) :
    runBlock isa is s = some s' := by
  induction is generalizing s t with
  | nil => simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | cons i is ih =>
    simp only [execBlock] at h
    show (exec i s).bind (runBlock isa is) = _
    cases e : exec i s with
    | none => rw [e] at h; cases h
    | some s₁ =>
      rw [e] at h
      obtain ⟨p, hp, hq⟩ := Option.map_eq_some_iff.mp h
      rw [Option.bind_some]
      exact ih (t := p.2) (by rw [hp]; cases hq; rfl)

theorem Interleave.Frame.refl (F : Fp) (s : State) : Frame xb F s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Interleave.Frame.mono {F A : Fp} (h : Sub F A) {s s' : State} (f : Frame xb F s s') : Frame xb A s s' where
  gpr r hr := f.gpr r (false_of_sub (h.gw _) hr)
  v r hr := f.v r (false_of_sub (h.vw _) hr)
  c hc := f.c (false_of_sub h.cw hc)
  mem x hx := f.mem x fun o ho => hx o (h.mw o ho)
  sp := f.sp
  rd := f.rd
  wr := f.wr
  unknowns := f.unknowns
  syms := f.syms
  dit := f.dit

/-- A block within a footprint that does not write the base. -/
theorem frame_block {is : List Instr} {A : Fp} (hA : blockFp xb is = some A) (hb : A.gw.testBit xb.ctorIdx = false)
    {s s' : State} (h : runBlock isa is s = some s') : Frame xb A s s' := by
  have hs := blockFp_sub hA
  clear hA
  induction is generalizing s with
  | nil => cases h; exact Interleave.Frame.refl A _
  | cons i is ih =>
    obtain ⟨F, hF, hsub⟩ := hs i (List.mem_cons_self ..)
    change (exec i s).bind (runBlock isa is) = some s' at h
    cases e : exec i s with
    | none => rw [e] at h; cases h
    | some s₁ =>
      rw [e, Option.bind_some] at h
      have f₁ := (frame hF e).mono hsub
      exact f₁.trans (ih h (fun x hx => hs x (List.mem_cons_of_mem _ hx))) (f₁.gpr xb hb)

theorem read_write16 (m : Mem) (a : Addr) (v : BitVec (8 * 16)) : (m.write a 16 v).read a 16 = v :=
  Mem.read_eq_of_bytes fun i hi => by
    simp only [Mem.write, Mem.sub_ofNat_toNat a (show i < 2 ^ 64 by omega_using [hi]), hi, ite_true]

/-- The values `V` of `vs` are at `[g, #o]` on in `m`. -/
def Held (g : Addr) (V : VReg → BitVec 128) (m : Mem) : Nat → List VReg → Prop
  | _, [] => True
  | o, v :: vs => m.read (g + BitVec.ofNat 64 o) 16 = V v ∧ Held g V m (o + 16) vs

theorem Held.congr {g : Addr} {V : VReg → BitVec 128} {m m' : Mem} :
    ∀ {o : Nat} {vs : List VReg}, o + 16 * vs.length ≤ 65536 →
      (∀ k, o ≤ k → k < o + 16 * vs.length → m' (g + BitVec.ofNat 64 k) = m (g + BitVec.ofNat 64 k)) →
      Held g V m o vs → Held g V m' o vs
  | _, [], _, _, _ => trivial
  | o, v :: vs, hl, hm, ⟨h1, h2⟩ => by
    simp only [List.length_cons] at hl hm
    refine ⟨(read_congr fun k hk => ?_).trans h1, Held.congr (by omega) (fun k h1 h2 => hm k (by omega) (by omega)) h2⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm _ (by omega) (by omega)

theorem bytes_frame {F : Fp} {s s' : State} (f : Frame xb F s s') {o n : Nat} (hm : F.mw &&& range o n = 0)
    (hw : F.mw >>> 65536 = 0) (hn : o + n ≤ 65536) :
    ∀ k, o ≤ k → k < o + n → s'.mem (s.gpr xb + BitVec.ofNat 64 k) = s.mem (s.gpr xb + BitVec.ofNat 64 k) := by
  intro k h1 h2
  refine f.mem _ fun o' ho' e => ?_
  have hk : (range o n).testBit k = true := by simp [testBit_range]; omega
  have ho : o' < 2 ^ 64 := lt_pow hw ho'
  have hne : k ≠ o' := fun e' => by
    subst e'
    have := and_zero hm ho'
    rw [hk] at this; cases this
  exact addr_ne hne (by omega) ho e

theorem off_ne {g : Addr} {k k' : Nat} (h : k ≠ k') (hk : k < 65536) (hk' : k' < 65536) : g + BitVec.ofNat 64 k ≠ g + BitVec.ofNat 64 k' :=
  addr_ne h (by omega) (by omega)

theorem save_ok : ∀ {vs : List VReg} {o : Nat} {s s₁ : State}, o + 16 * vs.length ≤ 65536 →
    runBlock isa (saveQ xb o vs) s = some s₁ → s₁.gpr = s.gpr ∧ s₁.v = s.v ∧
      (∀ k < 65536, (k < o ∨ o + 16 * vs.length ≤ k) → s₁.mem (s.gpr xb + BitVec.ofNat 64 k) = s.mem (s.gpr xb + BitVec.ofNat 64 k)) ∧
      Held (s.gpr xb) s.v s₁.mem o vs
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, rfl, fun _ _ _ => rfl, trivial⟩
  | v :: vs, o, s, s₁, hl, h => by
    simp only [List.length_cons] at hl
    change (exec (.strq v xb o) s).bind (runBlock isa (saveQ xb (o + 16) vs)) = some s₁ at h
    cases e : exec (.strq v xb o) s with
    | none => rw [e] at h; cases h
    | some sa =>
      rw [e, Option.bind_some] at h
      have ea : exec (.strq v xb o) s = some sa := e
      simp only [exec, addr] at ea
      split at ea
      · simp only [Option.bind_some] at ea
        obtain ⟨-, rfl⟩ := store_eq ea
        obtain ⟨g₁, v₁, m₁, h₁⟩ := save_ok (vs := vs) (o := o + 16) (by omega) h
        have ms (k : Nat) (hk : k < 65536) (ho : k < o ∨ o + 16 ≤ k) :
            s.mem.write (s.gpr xb + BitVec.ofNat 64 o) 16 (s.v v) (s.gpr xb + BitVec.ofNat 64 k) = s.mem (s.gpr xb + BitVec.ofNat 64 k) :=
          write_frame _ _ _ _ _ fun j hj => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact off_ne (by omega) hk (by omega)
        refine ⟨g₁, v₁, fun k hk ho => (m₁ k hk (by simp only [List.length_cons] at ho; omega)).trans
          (ms k hk (by simp only [List.length_cons] at ho; omega)), ?_, h₁⟩
        refine Eq.trans (read_congr fun j hj => ?_) (read_write16 s.mem _ _)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact m₁ _ (by omega) (by omega)
      · cases ea

theorem restore_ok {V : VReg → BitVec 128} : ∀ {vs : List VReg} {o : Nat} {u u' : State}, vs.Nodup →
    Held (u.gpr xb) V u.mem o vs → runBlock isa (restoreQ xb o vs) u = some u' →
      (∀ r ∈ vs, u'.v r = V r) ∧ ∀ r, r ∉ vs → u'.v r = u.v r
  | [], _, _, _, _, _, h => by cases h; exact ⟨fun _ h => absurd h (List.not_mem_nil), fun _ _ => rfl⟩
  | v :: vs, o, u, u', hnd, ⟨h1, h2⟩, h => by
    change (exec (.ldrq v xb o) u).bind (runBlock isa (restoreQ xb (o + 16) vs)) = some u' at h
    cases e : exec (.ldrq v xb o) u with
    | none => rw [e] at h; cases h
    | some ua =>
      rw [e, Option.bind_some] at h
      have ea : exec (.ldrq v xb o) u = some ua := e
      simp only [exec, addr] at ea
      split at ea
      · simp only [Option.bind_some, State.load] at ea
        split at ea
        · simp only [Option.map_some, Option.some.injEq] at ea
          subst ea
          have hv : v ∉ vs := (List.nodup_cons.mp hnd).1
          obtain ⟨r1, r2⟩ := restore_ok (vs := vs) (o := o + 16) (List.nodup_cons.mp hnd).2 (by exact h2) h
          refine ⟨fun r hr => ?_, fun r hr => ?_⟩
          · rcases List.mem_cons.mp hr with rfl | hr
            · rw [r2 r hv]; simp only [State.setV, ite_true]; exact h1
            · exact r1 r hr
          · rw [r2 r fun c => hr (List.mem_cons_of_mem _ c)]
            simp only [State.setV, ite_eq_right_iff]
            exact fun c => absurd (c ▸ List.mem_cons_self ..) hr
        · cases ea
      · cases ea

/-- A block that saves `vs` at `[xb, #o]`, runs `mid`, and restores them keeps them. -/
theorem runBlock_saved {o : Nat} {vs : List VReg} {mid : List Instr} {F : Fp} (hF : blockFp xb mid = some F)
    (hb : F.gw.testBit xb.ctorIdx = false) (hw : F.mw &&& range o (16 * vs.length) = 0) (hm : F.mw >>> 65536 = 0)
    (ho : o + 16 * vs.length ≤ 65536) (hnd : vs.Nodup) {s s' : State}
    (h : runBlock isa (saveQ xb o vs ++ mid ++ restoreQ xb o vs) s = some s') : ∀ r ∈ vs, s'.v r = s.v r := by
  rw [runBlock_append, runBlock_append] at h
  cases e1 : runBlock isa (saveQ xb o vs) s with
  | none => rw [e1] at h; cases h
  | some s₁ =>
    rw [e1, Option.bind_some] at h
    cases e2 : runBlock isa mid s₁ with
    | none => rw [e2] at h; cases h
    | some s₂ =>
      rw [e2, Option.bind_some] at h
      obtain ⟨g₁, -, -, h₁⟩ := save_ok ho e1
      have f := frame_block hF hb e2
      have g₂ : s₂.gpr xb = s.gpr xb := (f.gpr xb hb).trans (congrFun g₁ xb)
      have h₂ : Held (s₂.gpr xb) s.v s₂.mem o vs := by
        rw [g₂]
        refine Held.congr ho (fun k k1 k2 => ?_) h₁
        have := bytes_frame f hw hm ho k k1 k2
        rwa [congrFun g₁ xb] at this
      exact (restore_ok hnd h₂ h).1

/-! ## Code whose blocks keep `v8`–`v15` or save and restore them -/

/-- A block that saves `vs`, which hold `v8`–`v15`, at `[xb, #o]` (`saveQ`), runs code whose footprint writes neither
`xb` nor those bytes, and restores them (`restoreQ`): in one of the ways `S` names. -/
def savedOk (S : List (Reg × Nat × List VReg)) (is : List Instr) : Bool :=
  S.any fun x =>
    is.take x.2.2.length == saveQ x.1 x.2.1 x.2.2 && is.drop (is.length - x.2.2.length) == restoreQ x.1 x.2.1 x.2.2 &&
    decide (2 * x.2.2.length ≤ is.length) && decide (x.2.1 + 16 * x.2.2.length ≤ 65536) && decide x.2.2.Nodup &&
    preservedV.all x.2.2.contains &&
    match blockFp x.1 ((is.drop x.2.2.length).take (is.length - 2 * x.2.2.length)) with
    | some F => !F.gw.testBit x.1.ctorIdx && F.mw &&& range x.2.1 (16 * x.2.2.length) == 0 && F.mw >>> 65536 == 0
    | none => false

theorem runBlock_savedOk {S : List (Reg × Nat × List VReg)} {is : List Instr} (h : savedOk S is = true) {s s' : State}
    (hr : runBlock isa is s = some s') : ∀ r ∈ preservedV, s'.v r = s.v r := by
  obtain ⟨⟨xb, o, vs⟩, -, h⟩ := List.any_eq_true.mp h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  split at h7
  · rename_i F hF
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h7
    have e : is = saveQ xb o vs ++ (is.drop vs.length).take (is.length - 2 * vs.length) ++ restoreQ xb o vs := by
      have d : is.drop (is.length - vs.length) = (is.drop vs.length).drop (is.length - 2 * vs.length) := by
        rw [List.drop_drop]; congr 1; omega
      rw [← h1, ← h2, d, List.append_assoc, List.take_append_drop, List.take_append_drop]
    rw [e] at hr
    have k := runBlock_saved hF h7.1.1 h7.1.2 h7.2 h4 h5 hr
    exact fun r hr' => k r (List.contains_iff_mem.mp (List.all_eq_true.mp h6 r hr'))
  · cases h7

/-- Every block keeps `v8`–`v15` (`keepsV`), or saves and restores them as `S` names (`savedOk`), and every other
instruction keeps them. -/
def keepsVS (S : List (Reg × Nat × List VReg)) : Prog isa → Bool
  | .block is => is.all keepsV || savedOk S is
  | .seq a b => keepsVS S a && keepsVS S b
  | .ite _ t e => keepsVS S t && keepsVS S e
  | .loop b _ => keepsVS S b
  | .call _ b => keepsVS S b
  | .frame i b j => keepsV i && keepsVS S b && keepsV j
  | .icall i _ b nx => keepsV i && keepsVS S b && keepsVS S nx

/-- Code checked by `keepsVS` keeps `v8`–`v15`, whole. -/
theorem Exec.preservedV_saved {S : List (Reg × Nat × List VReg)} {c : Prog isa} {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') (hc : keepsVS S c = true) : ∀ r ∈ VG.AArch64.preservedV, s'.v r = s.v r := by
  induction h with
  | block h =>
    simp only [keepsVS, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact fun r hr => execBlock_vec (fun i hi => keepsV_ne (List.all_eq_true.mp hc i hi) hr) h
    · exact runBlock_savedOk hc (runBlock_of_execBlock h)
  | seq _ _ ih₁ ih₂ =>
    simp only [keepsVS, Bool.and_eq_true] at hc
    exact fun r hr => (ih₂ hc.2 r hr).trans (ih₁ hc.1 r hr)
  | iteT _ _ ih =>
    simp only [keepsVS, Bool.and_eq_true] at hc
    exact ih hc.1
  | iteF _ _ ih =>
    simp only [keepsVS, Bool.and_eq_true] at hc
    exact ih hc.2
  | loopExit _ _ ih => exact ih hc
  | loopNext _ _ _ ih₁ ih₂ => exact fun r hr => (ih₂ hc r hr).trans (ih₁ hc r hr)
  | call hc₁ _ hr' ih =>
    intro r hr
    rw [ret_eq hr', ih hc r hr, call_vec hc₁]
  | frame hp _ hq ih =>
    simp only [keepsVS, Bool.and_eq_true] at hc
    intro r hr
    rw [pop_vec hq, ih hc.1.2 r hr, push_vec hp]
  | icall _ hc₁ _ hr' ih =>
    simp only [keepsVS, Bool.and_eq_true] at hc
    intro r hr
    rw [ret_eq hr', ih hc.1.2 r hr, call_vec hc₁]
  | icallNext _ _ _ ih =>
    exact ih (by simp only [keepsVS, Bool.and_eq_true] at hc ⊢; exact hc.2)
