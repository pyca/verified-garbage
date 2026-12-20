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
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
  fp := f.fp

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

/-! ## Saves and restores around calls -/

/-- What a call adds to a footprint: the link and veneer registers, and the flags. -/
def callFp : Fp := { Fp.empty with gw := 2 ^ Reg.x30.ctorIdx ||| 2 ^ Reg.x16.ctorIdx ||| 2 ^ Reg.x17.ctorIdx, cw := true }

/-- The footprint of code of blocks, sequences and calls. -/
def progFp (xb : Reg) : Prog isa → Option Fp
  | .block is => blockFp xb is
  | .seq a b => (progFp xb a).bind fun A => (progFp xb b).map fun B => A.union B
  | .call _ b => (progFp xb b).map fun B => B.union callFp
  | _ => none

/-- `s'` has the base `xb` of `s`, and its memory but for the bytes at `[xb, #o]` that `F` writes. -/
structure Kept (xb : Reg) (F : Fp) (s s' : State) : Prop where
  base : s'.gpr xb = s.gpr xb
  mem : ∀ x, (∀ o, F.mw.testBit o → x ≠ s.gpr xb + BitVec.ofNat 64 o) → s'.mem x = s.mem x

theorem Kept.mono {F A : Fp} {s s' : State} (h : ∀ o, F.mw.testBit o → A.mw.testBit o) (k : Kept xb F s s') : Kept xb A s s' :=
  ⟨k.base, fun x hx => k.mem x fun o ho => hx o (h o ho)⟩

theorem Kept.trans {F : Fp} {s s₁ s₂ : State} (k₁ : Kept xb F s s₁) (k₂ : Kept xb F s₁ s₂) : Kept xb F s s₂ :=
  ⟨k₂.base.trans k₁.base, fun x hx => (k₂.mem x (by rw [k₁.base]; exact hx)).trans (k₁.mem x hx)⟩

theorem union_mw_l {A B : Fp} (o : Nat) (h : A.mw.testBit o) : (A.union B).mw.testBit o := by
  simp only [Fp.union, Nat.testBit_or, h, Bool.true_or]

theorem union_mw_r {A B : Fp} (o : Nat) (h : B.mw.testBit o) : (A.union B).mw.testBit o := by
  simp only [Fp.union, Nat.testBit_or, h, Bool.or_true]

/-- Code with a footprint that does not write the base keeps it, and the memory it does not write. -/
theorem Exec.kept {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    ∀ {F : Fp}, progFp xb c = some F → F.gw.testBit xb.ctorIdx = false → Kept xb F s s' := by
  induction h with
  | block h =>
    intro F hF hb
    have f := frame_block hF hb (runBlock_of_execBlock h)
    exact ⟨f.gpr xb hb, f.mem⟩
  | seq _ _ ih₁ ih₂ =>
    intro F hF hb
    simp only [progFp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hF
    obtain ⟨A, hA, B, hB, rfl⟩ := hF
    simp only [Fp.union, Nat.testBit_or, Bool.or_eq_false_iff] at hb
    exact ((ih₁ hA hb.1).mono union_mw_l).trans ((ih₂ hB hb.2).mono union_mw_r)
  | call hc _ hr ih =>
    intro F hF hb
    simp only [progFp, Option.map_eq_some_iff] at hF
    obtain ⟨B, hB, rfl⟩ := hF
    simp only [Fp.union, Nat.testBit_or, Bool.or_eq_false_iff] at hb
    have k := ih hB hb.1
    obtain rfl := ret_eq hr
    have h2 := hb.2
    have n30 : xb ≠ .x30 := by rintro rfl; revert h2; decide
    have n16 : xb ≠ .x16 := by rintro rfl; revert h2; decide
    have n17 : xb ≠ .x17 := by rintro rfl; revert h2; decide
    simp only [isa, call, Option.some.injEq] at hc
    subst hc
    refine ⟨k.base.trans (by simp only [n30, n16, n17, ite_false]), fun x hx => (k.mem x ?_).trans rfl⟩
    simp only [n30, n16, n17, ite_false]
    exact fun o ho => hx o (union_mw_l o ho)
  | iteT _ _ _ => intro F hF; simp only [progFp, reduceCtorEq] at hF
  | iteF _ _ _ => intro F hF; simp only [progFp, reduceCtorEq] at hF
  | loopExit _ _ _ => intro F hF; simp only [progFp, reduceCtorEq] at hF
  | loopNext _ _ _ _ _ => intro F hF; simp only [progFp, reduceCtorEq] at hF
  | frame _ _ _ _ => intro F hF; simp only [progFp, reduceCtorEq] at hF
  | icall _ _ _ _ _ => intro F hF; simp only [progFp, reduceCtorEq] at hF
  | icallNext _ _ _ _ => intro F hF; simp only [progFp, reduceCtorEq] at hF

theorem bytes_kept {F : Fp} {s s' : State} (f : Kept xb F s s') {o n : Nat} (hm : F.mw &&& range o n = 0)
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

/-- A block that saves `vs`, which hold `v8`–`v15`, at `[xb, #o]` (`saveQ`), code whose footprint (`progFp`, calls
included) writes neither `xb` nor those bytes, and a block that restores them (`restoreQ`): in one of the ways `S`
names. -/
def savedSeq (S : List (Reg × Nat × List VReg)) : Prog isa → Bool
  | .seq (.block is₁) (.seq mid (.block is₂)) => S.any fun x =>
    is₁.take x.2.2.length == saveQ x.1 x.2.1 x.2.2 && is₂.drop (is₂.length - x.2.2.length) == restoreQ x.1 x.2.1 x.2.2 &&
    decide (x.2.2.length ≤ is₂.length) && decide (x.2.1 + 16 * x.2.2.length ≤ 65536) && decide x.2.2.Nodup &&
    preservedV.all x.2.2.contains &&
    match progFp x.1 (.seq (.block (is₁.drop x.2.2.length)) (.seq mid (.block (is₂.take (is₂.length - x.2.2.length))))) with
    | some F => !F.gw.testBit x.1.ctorIdx && F.mw &&& range x.2.1 (16 * x.2.2.length) == 0 && F.mw >>> 65536 == 0
    | none => false
  | _ => false

theorem Exec.savedSeq_ok {S : List (Reg × Nat × List VReg)} {c : Prog isa} {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') (hc : savedSeq S c = true) : ∀ r ∈ VG.AArch64.preservedV, s'.v r = s.v r := by
  unfold savedSeq at hc
  split at hc
  case h_2 => cases hc
  rename_i is₁ mid is₂
  obtain ⟨⟨xb, o, vs⟩, -, hc⟩ := List.any_eq_true.mp hc
  dsimp only at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  split at h7
  case h_2 => cases h7
  rename_i F hF
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h7
  obtain ⟨⟨hb, hw⟩, hm⟩ := h7
  simp only [progFp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hF
  obtain ⟨FA, hA, FMB, ⟨FM, hM, FB, hB, rfl⟩, rfl⟩ := hF
  simp only [Fp.union, Nat.testBit_or, Bool.or_eq_false_iff] at hb
  cases h with
  | @seq _ _ _ s₂ _ _ _ e1 h' =>
  cases h' with
  | @seq _ _ _ s₃ _ _ _ em e2 =>
  cases e1 with
  | block e1 =>
  cases e2 with
  | block e2 =>
  have r1 := runBlock_of_execBlock e1
  have r2 := runBlock_of_execBlock e2
  rw [← List.take_append_drop vs.length is₁, h1, runBlock_append] at r1
  rw [← List.take_append_drop (is₂.length - vs.length) is₂, h2, runBlock_append] at r2
  cases ea : runBlock isa (saveQ xb o vs) s with
  | none => rw [ea] at r1; cases r1
  | some s₁ =>
  rw [ea, Option.bind_some] at r1
  cases eb : runBlock isa (is₂.take (is₂.length - vs.length)) s₃ with
  | none => rw [eb] at r2; cases r2
  | some s₄ =>
  rw [eb, Option.bind_some] at r2
  obtain ⟨g₁, -, -, h₁⟩ := save_ok h4 ea
  have fa := frame_block hA hb.1 r1
  have km := Exec.kept em hM hb.2.1
  have fb := frame_block hB hb.2.2 eb
  have k : Kept xb (FA.union (FM.union FB)) s₁ s₄ :=
    ((⟨fa.gpr xb hb.1, fa.mem⟩ : Kept xb FA s₁ s₂).mono union_mw_l).trans
      ((km.mono fun o ho => union_mw_r o (union_mw_l o ho)).trans
        ((⟨fb.gpr xb hb.2.2, fb.mem⟩ : Kept xb FB s₃ s₄).mono fun o ho => union_mw_r o (union_mw_r o ho)))
  have g₄ : s₄.gpr xb = s.gpr xb := k.base.trans (congrFun g₁ xb)
  have h₄ : Held (s₄.gpr xb) s.v s₄.mem o vs := by
    rw [g₄]
    refine Held.congr h4 (fun j j1 j2 => ?_) h₁
    have := bytes_kept k hw hm h4 j j1 j2
    rwa [congrFun g₁ xb] at this
  have := (restore_ok h5 h₄ r2).1
  exact fun r hr => this r (List.contains_iff_mem.mp (List.all_eq_true.mp h6 r hr))

/-- Every block keeps `v8`–`v15` (`keepsV`), or saves and restores them as `S` names (`savedOk`), and every other
instruction keeps them. -/
def keepsVS (S : List (Reg × Nat × List VReg)) : Prog isa → Bool
  | .block is => is.all keepsV || savedOk S is
  | .seq a b => keepsVS S a && keepsVS S b || savedSeq S (.seq a b)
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
  | seq h₁ h₂ ih₁ ih₂ =>
    simp only [keepsVS, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | hc
    · exact fun r hr => (ih₂ hc.2 r hr).trans (ih₁ hc.1 r hr)
    · exact Exec.savedSeq_ok (Exec.seq h₁ h₂) hc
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
