module

public import VerifiedGarbage.Proof.Fe58.AArch64.P521
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
public import VerifiedGarbage.Impl.Ecdh.P521.AArch64.Window
import VerifiedGarbage.Proof.Framework.Merge
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-! # Code on the area whose branches are public (AArch64) -/

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Joint

open VG VG.AArch64 VG.Impl.Fe58.AArch64 VG.Proof.Fe58.AArch64

/-! Such branches may depend on data that the analysis of constant time cannot see through. So each piece of code is proven
correct and constant time in one go, with what both runs know before it. -/

/-- Two states that `I` describes. -/
def Pr {σ : Type} (I : σ → State → Prop) (s t : State) : Prop := (∃ x, I x s) ∧ ∃ x, I x t

/-- From `I x`, the code ends in `F x`, and from any two such states it runs alike. -/
structure D {σ : Type} (c : Prog isa) (I F : σ → State → Prop) : Prop where
  ok : ∀ x s, I x s → WP isa c s (F x)
  ct : RelCT isa (Pr I) c fun _ _ => True

section
variable {σ : Type} {c d : Prog isa} {I J F : σ → State → Prop}

theorem D.rel (h : D c I F) : RelCT isa (Pr I) c (Pr F) :=
  (h.ct.wp (F₁ := fun t => ∃ x, F x t) (F₂ := fun t => ∃ x, F x t) fun _ _ ⟨⟨x, hx⟩, y, hy⟩ =>
    ⟨WP.mono (h.ok x _ hx) fun _ h => ⟨x, h⟩, WP.mono (h.ok y _ hy) fun _ h => ⟨y, h⟩⟩).mono (fun _ _ h => h) fun _ _ h => h.2

theorem D.seq (h : D c I J) (k : D d J F) : D (.seq c d) I F :=
  ⟨fun x s hi => WP.seq (WP.mono (h.ok x s hi) fun t hj => k.ok x t hj), h.rel.seq k.ct⟩

theorem D.mono {I' F' : σ → State → Prop} (h : D c I F) (hi : ∀ x s, I' x s → I x s) (hf : ∀ x s, F x s → F' x s) : D c I' F' :=
  ⟨fun x s h' => WP.mono (h.ok x s (hi x s h')) (hf x), h.ct.mono (fun _ _ ⟨⟨x, hx⟩, y, hy⟩ => ⟨⟨x, hi _ _ hx⟩, y, hi _ _ hy⟩) fun _ _ h => h⟩

theorem D.nil (h : ∀ x s, I x s → F x s) : D (.block []) I F := ⟨fun x s hi => WP.block_nil (h x s hi), RelCT.block_nil fun _ _ _ => trivial⟩

/-- A branch that both runs take. -/
theorem D.ite {b : Bool} {q : Cond} (hb : ∀ x s, I x s → eval q s = some b) (h : D (if b then c else d) I F) : D (.ite q c d) I F := by
  refine ⟨fun x s hi => WP.ite b (hb x s hi) (fun e => ?_) fun e => ?_, RelCT.ite (fun s t ⟨⟨x, hx⟩, y, hy⟩ => (hb x s hx).trans (hb y t hy).symm) ?_ ?_⟩
  · have := h.ok x s hi; rwa [e] at this
  · have := h.ok x s hi; rwa [e] at this
  · cases b with
    | true => exact h.ct.mono (fun _ _ h => h.1) fun _ _ h => h
    | false => exact RelCT.of_false fun s _ ⟨⟨⟨x, hx⟩, _⟩, e⟩ => by cases (hb x s hx).symm.trans e
  · cases b with
    | false => exact h.ct.mono (fun _ _ h => h.1) fun _ _ h => h
    | true => exact RelCT.of_false fun s _ ⟨⟨⟨x, hx⟩, _⟩, e⟩ => by cases (hb x s hx).symm.trans e

theorem eval_nz (r : Reg) (s : State) : isa.eval (.nonzero .x r) s = some (s.gpr r != 0) := congrArg (fun x : BitVec 64 => some (x != 0)) (BitVec.setWidth_eq _)

/-- A loop that counts down in `r`. -/
theorem D.loop {r : Reg} {I : Nat → σ → State → Prop} (h : ∀ j, D c (I (j + 1)) fun x t => I j x t ∧ (t.gpr r = 0 ↔ j = 0)) (n : Nat) : D (.loop c (.nonzero .x r)) (I (n + 1)) (I 0) := by
  have ev {j : Nat} {t : State} (h : t.gpr r = 0 ↔ j = 0) : isa.eval (.nonzero .x r) t = some (decide (j ≠ 0)) := by
    rw [eval_nz]
    by_cases hj : j = 0
    · rw [h.mpr hj, hj]; rfl
    · rw [decide_eq_true hj, bne_iff_ne.mpr fun e => hj (h.mp e)]
  refine ⟨fun x s hi => WP.loop (M := isa) (fun k t => ∃ i, k = i + 1 ∧ I (i + 1) x t) (fun k t ⟨i, hk, ht⟩ => ?_) (n + 1) s ⟨n, rfl, hi⟩, ?_⟩
  · refine WP.mono ((h i).ok x t ht) fun u ⟨q, hz⟩ => ?_
    match i with
    | 0 => exact .inl ⟨ev hz, q⟩
    | i + 1 => exact .inr ⟨ev hz, i + 1, by omega, i, rfl, q⟩
  · refine (RelCT.loop (Q := fun _ _ => True) (fun k s t => ∃ i, k = i + 1 ∧ Pr (I (i + 1)) s t) (fun k => ?_) (n + 1)).mono (fun _ _ h => ⟨n, rfl, h⟩) fun _ _ h => h
    refine RelCT.exists_ fun i => ?_
    by_cases hk : k = i + 1
    · refine (h i).rel.mono (fun _ _ h => h.2) fun s t ⟨⟨x, hx, sx⟩, y, hy, sy⟩ => ⟨(ev sx).trans (ev sy).symm, fun _ => trivial, fun e => ?_⟩
      match i with
      | 0 => cases (ev sx).symm.trans e
      | i + 1 => exact ⟨i + 1, by omega, i, rfl, ⟨x, hx⟩, y, hy⟩
    · exact RelCT.of_false fun _ _ h => hk h.1

end

section
variable {b : Area} {τ S : Addr} {c : Prog isa}

/-- Constant time for public registers, where a table's address is public. -/
abbrev CTs (n : String) (rs : List Reg) (c : Prog isa) : Prop := ConstantTime isa (fun _ => True) (Taint.AgreeS [n] (Taint.ofRegs rs)) c

theorem D.of {n : String} {rs : List Reg} {I F : State → State → Prop} (hc : CTs n rs c) (g : Reg → BitVec 64) (hg : ∀ s₀ s, I s₀ s → s.sp = S ∧ s.syms n = τ ∧ ∀ r ∈ rs, s.gpr r = g r)
    (h : ∀ s₀ s, I s₀ s → WP isa c s (F s₀)) : D c I F := by
  refine ⟨h, fun s t ts tt s' t' ⟨⟨x, hx⟩, y, hy⟩ es et => ⟨?_, trivial⟩⟩
  obtain ⟨x1, x2, x3⟩ := hg x s hx
  obtain ⟨y1, y2, y3⟩ := hg y t hy
  refine hc _ _ _ _ _ _ trivial trivial ⟨⟨x1.trans y1.symm, fun r hr => ?_⟩, fun n hn => ?_⟩ es et
  · rw [Taint.mem_ofRegs] at hr
    exact (x3 r hr).trans (y3 r hr).symm
  · rw [List.mem_singleton.mp hn]
    exact x2.trans y2.symm

/-- A byte outside the area. -/
theorem ldrb_ok {s : State} {t n : Reg} {o : Nat} {a : Addr} (ho : o < 4096) (ha : s.gpr n + BitVec.ofNat 64 o = a) (h : InRegions (s.rd ++ s.wr) a 1) :
    ∃ s', exec (.ldrb t n o) s = some s' ∧ look b s' = (look b s).set t (BitVec.ofNat 64 (s.mem a).toNat) ∧ Fr b s s' := by
  refine ⟨s.write .w t ((s.mem.read a 1).setWidth 32), ?_, ?_, rfl, rfl, rfl, Weierstrass.Unch.refl _ _ _⟩
  · simp only [exec, addr, ha, Nat.mod_one, show o < 4096 * 1 by omega, true_and, ite_true, Option.bind_some, State.load, h, Option.map_some]
  · have : ((s.mem.read a 1).setWidth 32).setWidth 64 = BitVec.ofNat 64 (s.mem a).toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, Mem.read, BitVec.toNat_append, show (0#0).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or, BitVec.toNat_ofNat]
      have := (s.mem a).isLt
      omega
    simp only [look, M.set, State.write, this]
    rfl

end

/-- Code that is constant time for the pointer in `x0`. -/
theorem fcD {σ : Type} {c : Prog isa} {I F : σ → State → Prop} {a S : BitVec 64} (hc : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0])) c) (hg : ∀ x s, I x s → s.sp = S ∧ s.gpr .x0 = a) (h : ∀ x s, I x s → WP isa c s (F x)) : D c I F := by
  refine ⟨h, fun s t ts tt s' t' ⟨⟨x, hx⟩, y, hy⟩ es et => ⟨hc _ _ _ _ _ _ trivial trivial ⟨(hg x s hx).1.trans (hg y t hy).1.symm, fun r hr => ?_⟩ es et, trivial⟩⟩
  rw [Taint.mem_ofRegs, List.mem_singleton] at hr
  rw [hr, (hg x s hx).2, (hg y t hy).2]

theorem relD {σ : Type} {c : Prog isa} {I F : σ → State → Prop} {A B : State → State → Prop} (hc : RelCT isa A c B) (hg : ∀ x y s t, I x s → I y t → A s t) (h : ∀ x s, I x s → WP isa c s (F x)) : D c I F :=
  ⟨h, hc.mono (fun _ _ ⟨⟨_, hx⟩, _, hy⟩ => hg _ _ _ _ hx hy) fun _ _ _ => trivial⟩

/-- A part that is proven from the state where it starts. -/
theorem D.ix {σ : Type} {c : Prog isa} {I F : State → State → Prop} {I' : σ → State → Prop} (h : D c I F) (hi : ∀ x s, I' x s → I s s) :
    D c I' fun x t => ∃ y, I' x y ∧ F y t ∧ t.syms = y.syms :=
  ⟨fun x s hx => WP.mono_syms (h.ok s s (hi x s hx)) fun _ hf k => ⟨s, hx, hf, k⟩, h.ct.mono (fun _ _ ⟨⟨x, hx⟩, y, hy⟩ => ⟨⟨_, hi x _ hx⟩, _, hi y _ hy⟩) fun _ _ h => h⟩

/-- One instruction that leaks no address. -/
theorem execBlock_one {i : Instr} {s s' : State} (h : runBlock isa [i] s = some s') (ha : isa.addrs i s = []) :
    execBlock isa [i] s = some (s', []) := by
  rw [runBlock_cons] at h
  have ha' : VG.AArch64.addrs i s = [] := ha
  cases hx : VG.AArch64.exec i s with
  | none => rw [hx, runStep] at h; cases h
  | some y =>
    rw [hx, runStep_some, runBlock_nil, Option.some.injEq] at h
    subst h
    simp only [execBlock, hx, ha']; rfl

/-- Code as a function that keeps its link in `v`, which neither it nor what it calls writes. -/
theorem D_callVec {σ : Type} {name : String} {v : VReg} {c : Prog isa} {I F : σ → State → Prop}
    (hk : (instrs c).all (fun i => !vclobbers i v) = true) (h : D c I F)
    (hI : ∀ x s, I x s → I x (s.callEntry.setV v (ofVDwords (s.callEntry.gpr .x30) (s.callEntry.gpr .x30))))
    (hF : ∀ x t w, F x t → F x (t.write .x .x30 w)) :
    D (.call name (.seq (.block [.vop (.dup .d2 v .x30)]) (.seq c (.block [.umov .x .x30 v 0])))) I F := by
  have dup (s : State) : Exec isa (.block [.vop (.dup .d2 v .x30)]) s [] (s.setV v (ofVDwords (s.gpr .x30) (s.gpr .x30))) :=
    Exec.block_iff.mpr (execBlock_one (CallLink.run_dup s v .x30) rfl)
  have umov (s : State) : Exec isa (.block [.umov .x .x30 v 0]) s [] (s.write .x .x30 ((s.v v).extractLsb' 0 64)) :=
    Exec.block_iff.mpr (execBlock_one (CallLink.run_umov s .x30 v) rfl)
  have kv {s t s'} (e : Exec isa c s t s') : s'.v v = s.v v := Exec.vec (fun i hi => by simpa using List.all_eq_true.mp hk i hi) e
  refine ⟨fun x s hi => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂ => ?_⟩
  · obtain ⟨t, u, e, f⟩ := h.ok x _ (hI x s hi)
    have h30 : (u.write .x .x30 ((u.v v).extractLsb' 0 64)).gpr .x30 = s.callEntry.gpr .x30 := by
      rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, kv e, RegUpd.v_setV_self, CallLink.ofVDwords_low]
    have ret : isa.ret s.callEntry (u.write .x .x30 ((u.v v).extractLsb' 0 64)) = some (u.write .x .x30 ((u.v v).extractLsb' 0 64)) := by
      simp only [isa, VG.AArch64.ret, h30, ↓reduceIte]
    exact ⟨_, _, Exec.call (call_callEntry s) (Exec.seq (dup _) (Exec.seq e (umov _))) ret, hF x u _ f⟩
  · cases e₁ with
    | call c₁ b₁ _ =>
      cases e₂ with
      | call c₂ b₂ _ =>
        rw [call_callEntry, Option.some.injEq] at c₁ c₂
        subst c₁ c₂
        cases b₁ with
        | seq a₁ b₁ =>
          cases b₁ with
          | seq m₁ z₁ =>
            cases b₂ with
            | seq a₂ b₂ =>
              cases b₂ with
              | seq m₂ z₂ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((Exec.block_iff.mp a₁).symm.trans (Exec.block_iff.mp (dup _))))
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((Exec.block_iff.mp a₂).symm.trans (Exec.block_iff.mp (dup _))))
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((Exec.block_iff.mp z₁).symm.trans (Exec.block_iff.mp (umov _))))
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((Exec.block_iff.mp z₂).symm.trans (Exec.block_iff.mp (umov _))))
                obtain ⟨⟨x, hx⟩, y, hy⟩ := hp
                obtain ⟨ht, -⟩ := h.ct _ _ _ _ _ _ ⟨⟨x, hI x _ hx⟩, y, hI y _ hy⟩ m₁ m₂
                exact ⟨by rw [ht], trivial⟩

/-! ## Code around the sums as functions (`P521Window.part`)

Such code saves `x30` in memory with the registers that its function keeps, or restores it: so it runs with its caller's
link in `x30`, and with its own in `v21`. -/

open VG.Impl.Ecdh.AArch64.P521Window (part)

/-- `v`'s halves, both `x30`. -/
abbrev dupL (s : State) (v : VReg) : State := s.setV v (ofVDwords (s.gpr .x30) (s.gpr .x30))
/-- `x30`, from `v`. -/
abbrev umovL (s : State) (v : VReg) : State := s.write .x .x30 ((s.v v).extractLsb' 0 64)

/-- Where `part`'s code starts. -/
def partIn (s : State) : State := umovL (dupL (dupL s .v25).callEntry .v21) .v25

/-- What `part` changes of the state its code starts in: `x16`, `x17`, vector registers and flags. -/
structure Around (s t : State) : Prop where
  gpr : ∀ r, r ≠ .x16 → r ≠ .x17 → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  syms : t.syms = s.syms

theorem partIn_around (s : State) : Around s (partIn s) := by
  refine ⟨fun r h6 h7 => ?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold partIn umovL
  by_cases h : r = .x30
  · rw [h, RegUpd.gpr_write_self, BitVec.setWidth_eq, RegUpd.v_setV_of_ne _ _ (by decide), State.callEntry_v, RegUpd.v_setV_self,
      CallLink.ofVDwords_low]
  · rw [RegUpd.gpr_write_of_ne _ _ _ h, RegUpd.gpr_setV, State.callEntry_gpr _ (by simp [linkRegs, h, h6, h7]), RegUpd.gpr_setV]

/-- Where `part` ends, from the end of its code. -/
def partOut (u : State) : State := umovL (umovL (dupL u .v25) .v21) .v25

theorem partOut_gpr (u : State) (r : Reg) : (partOut u).gpr r = u.gpr r := by
  unfold partOut umovL
  by_cases h : r = .x30
  · rw [h, RegUpd.gpr_write_self, BitVec.setWidth_eq, RegUpd.v_write, RegUpd.v_setV_self, CallLink.ofVDwords_low]
  · rw [RegUpd.gpr_write_of_ne _ _ _ h, RegUpd.gpr_write_of_ne _ _ _ h, RegUpd.gpr_setV]

theorem partOut_around (u : State) : Around u (partOut u) := ⟨fun r _ _ => partOut_gpr u r, rfl, rfl, rfl, rfl, rfl⟩

theorem dupL_run (s : State) (v : VReg) : Exec isa (.block [.vop (.dup .d2 v .x30)]) s [] (dupL s v) :=
  Exec.block_iff.mpr (execBlock_one (CallLink.run_dup s v .x30) rfl)
theorem umovL_run (s : State) (v : VReg) : Exec isa (.block [.umov .x .x30 v 0]) s [] (umovL s v) :=
  Exec.block_iff.mpr (execBlock_one (CallLink.run_umov s .x30 v) rfl)

theorem dup_umov_run (s : State) (v w : VReg) : Exec isa (.block [.vop (.dup .d2 v .x30), .umov .x .x30 w 0]) s [] (umovL (dupL s v) w) :=
  (Exec.block_append (M := isa) (x := [Instr.vop (.dup .d2 v .x30)])).mpr (Exec.seq (dupL_run s v) (umovL_run _ w))

variable {name : String} {c : Prog isa}

/-- `part` runs its code. -/
theorem part_run (hk : (instrs c).all (fun i => !vclobbers i .v21) = true) {s u : State} {t : List Leak}
    (e : Exec isa c (partIn s) t u) : Exec isa (part name c) s t (partOut u) := by
  have kv : u.v .v21 = (partIn s).v .v21 := Exec.vec (fun i hi => by simpa using List.all_eq_true.mp hk i hi) e
  have h30 : (umovL (dupL u .v25) .v21).gpr .x30 = (dupL s .v25).callEntry.gpr .x30 := by
    unfold umovL
    rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, RegUpd.v_setV_of_ne _ _ (by decide), kv]
    unfold partIn umovL
    rw [RegUpd.v_write, RegUpd.v_setV_self, CallLink.ofVDwords_low]
  have ret : isa.ret (dupL s .v25).callEntry (umovL (dupL u .v25) .v21) = some (umovL (dupL u .v25) .v21) := by
    simp only [isa, VG.AArch64.ret, h30, ↓reduceIte]
  have r := Exec.seq (dupL_run s .v25) (Exec.seq (Exec.call (name := name) (call_callEntry _) (Exec.seq (dup_umov_run _ .v21 .v25)
    (Exec.seq e (dup_umov_run _ .v25 .v21))) ret) (umovL_run _ .v25))
  rwa [show [] ++ ((([] : List Addr).map Leak.addr ++ ([] ++ (t ++ [])) ++ ([] : List Addr).map Leak.addr) ++ []) = t by
    simp only [List.map_nil, List.nil_append, List.append_nil]] at r

theorem part_ok (hk : (instrs c).all (fun i => !vclobbers i .v21) = true) {s : State} {Q : State → Prop}
    (h : WP isa c (partIn s) fun u => Q (partOut u)) : WP isa (part name c) s Q := by
  obtain ⟨t, u, e, q⟩ := h
  exact ⟨t, _, part_run hk e, q⟩

/-- A run of `part` is one of its code. -/
theorem part_inv {s z : State} {t : List Leak} (e : Exec isa (part name c) s t z) : ∃ u, Exec isa c (partIn s) t u ∧ z = partOut u := by
  have one {b : List Instr} {s a a' : State} {l l' : List Leak} (h : Exec isa (.block b) s l a) (h' : Exec isa (.block b) s l' a') :
      l = l' ∧ a = a' := (Exec.det h h').imp id id
  cases e with
  | seq a₁ e =>
    cases e with
    | seq e a₄ =>
      cases e with
      | call hc e hr =>
        rw [call_callEntry, Option.some.injEq] at hc
        subst hc
        cases e with
        | seq a₂ e =>
          cases e with
          | seq m a₃ =>
            obtain ⟨rfl, rfl⟩ := one a₁ (dupL_run s .v25)
            obtain ⟨rfl, rfl⟩ := one a₂ (dup_umov_run _ .v21 .v25)
            obtain ⟨rfl, rfl⟩ := one a₃ (dup_umov_run _ .v25 .v21)
            simp only [isa, VG.AArch64.ret] at hr
            split at hr
            · cases hr
              obtain ⟨rfl, rfl⟩ := one a₄ (umovL_run _ .v25)
              refine ⟨_, ?_, rfl⟩
              simp only [isa, List.map_nil, List.nil_append, List.append_nil]
              exact m
            · cases hr

/-- `part` leaks what its code does. -/
theorem part_ct {A B A' B' : State → State → Prop} (h : RelCT isa A' c B')
    (hA : ∀ s t, A s t → A' (partIn s) (partIn t)) (hB : ∀ s t, B' s t → B (partOut s) (partOut t)) :
    RelCT isa A (part name c) B := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨_, f₁, rfl⟩ := part_inv e₁
  obtain ⟨_, f₂, rfl⟩ := part_inv e₂
  exact (h _ _ _ _ _ _ (hA _ _ hp) f₁ f₂).imp id (hB _ _)

end VG.Proof.Fe58.AArch64.Joint
