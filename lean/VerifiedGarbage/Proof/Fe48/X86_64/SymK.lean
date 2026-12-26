module

public import VerifiedGarbage.Proof.P256.X86_64.Ifma.Sym
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.MaskSteps

-- separate module: the masked additions' symbolic step, apart from the field framework that uses it

/-!
# Masked additions in symbolic runs

`VSym.step` takes the straight-line vector code of a block lane by lane. Here `VSym.stepK` takes also the masked
additions and subtractions `kAddSub` and `kAddSubBcst`, whose opmask registers hold lane masks the block assumes
(`km`, and `KOk` of the state before it): a lane the mask has is the sum (or difference), and the others keep the
destination's, which is `blendT`. Nothing else changes: a block that runs under `VSym.stepK` runs as one under
`VSym.step` does (`srun_okK`), with `KOk` of its start.
-/

@[expose] public section

namespace VG.Proof.P256.X86_64.Ifma

open VG VG.X86_64
open VG.Proof.Bignum.X86_64.Ifma (vi vreg_vi vi_lt vi_inj qv qv_setVy)
open VG.Proof.Poly1305.X86_64.Avx2 (qword256_cat cases4)
open VG.SymRun (Act)

/-- The lane masks the opmask registers hold. -/
def kmOf : List (KReg × Nat) → KReg → Option Nat
  | [], _ => none
  | (k', m) :: l, k => if k' = k then some m else kmOf l k

/-- The opmask registers hold the masks `km`: none is `k0`, and lane `j` is in the mask where bit `j` of the register is set. -/
def KOk (km : List (KReg × Nat)) (s : State) : Prop :=
  ∀ k m, kmOf km k = some m → k ≠ .k0 ∧ ∀ j < 4, (s.kreg k).getLsbD j = m.testBit j

/-- A sum or difference. -/
def asT (sub : Bool) (a b : T) : T := bif sub then .sub a b else .add a b

/-- One instruction, the masked ones too. -/
def VSym.stepK (P : Par) (km : List (KReg × Nat)) (σ : VSym) : Instr → Option VSym
  | .kAddSub sub d k a b => (kmOf km k).map fun m => σ.set d (blendT (σ.get d) (asT sub (σ.get a) (σ.get b)) m)
  | .kAddSubBcst sub d k a mo => (kmOf km k).bind fun m =>
    (partOf P σ.st mo 1).map fun x => σ.set d (blendT (σ.get d) (asT sub (σ.get a) (bcT x)) m)
  | i => σ.step P i

def VSym.runK' (P : Par) (km : List (KReg × Nat)) (σ : VSym) : List Instr → Option VSym
  | [] => some σ
  | i :: is => (σ.stepK P km i).bind fun σ' => σ'.runK' P km is

/-- `VSym.stepK`, as an `Act`. -/
def VSym.actK (P : Par) (km : List (KReg × Nat)) : Instr → Act T (List (Nat × T))
  | .kAddSub sub d k a b => match kmOf km k with
    | some m => .r3 (vi d) (vi d) (vi a) (vi b) fun _ w x y => some (blendT w (asT sub x y) m)
    | none => .bad
  | .kAddSubBcst sub d k a mo => match kmOf km k with
    | some m => .r2 (vi d) (vi d) (vi a) fun st w x => (partOf P st mo 1).map fun p => blendT w (asT sub x (bcT p)) m
    | none => .bad
  | i => VSym.act P i

theorem VSym.actK_below (P : Par) (km : List (KReg × Nat)) (i : Instr) : (VSym.actK P km i).Below (2 ^ 5) := by
  unfold VSym.actK
  split
  · split
    · exact ⟨vi_lt _, vi_lt _, vi_lt _, vi_lt _⟩
    · trivial
  · split
    · exact ⟨vi_lt _, vi_lt _, vi_lt _⟩
    · trivial
  · exact VSym.act_below P _

theorem VSym.stepK_act (P : Par) (km : List (KReg × Nat)) (g : Nat → T) (st : List (Nat × T)) (i : Instr) :
    (VSym.mk g st).stepK P km i = ((VSym.actK P km i).app g st).map fun p => ⟨p.1, p.2⟩ := by
  unfold VSym.stepK VSym.actK
  split
  · cases kmOf km _ <;> rfl
  · cases kmOf km _ with
    | none => rfl
    | some m =>
      simp only [Option.bind_some, Act.app, Option.map_map]
      cases partOf P st _ 1 <;> rfl
  · exact VSym.step_act P g st _

/-- What `f` makes of the terms of the registers and the stores after a block, as the kernel runs it. -/
noncomputable def VSym.runKK {β : Type} (P : Par) (km : List (KReg × Nat)) (is : List Instr)
    (f : SymRun.Tree T → List (Nat × T) → Option β) : Option β :=
  SymRun.run T.seq (VSym.actK P km) is (SymRun.Tree.ofFn 5 .reg) [] f

theorem VSym.runKK_ok {β : Type} {P : Par} {km : List (KReg × Nat)} {is : List Instr} {f : SymRun.Tree T → List (Nat × T) → Option β} {b : β}
    (h : VSym.runKK P km is f = some b) :
    ∃ σ t, VSym.init.runK' P km is = some σ ∧ SymRun.Tree.Holds 5 t σ.reg ∧ f t σ.st = some b := by
  obtain ⟨g, st, t, e, ht, hc⟩ := SymRun.run_sound T.seq_eq (VSym.actK_below P km) is (SymRun.Tree.holds_ofFn 5 T.reg) h
  refine ⟨⟨g, st⟩, t, ?_, ht, hc⟩
  have := SymRun.runs (run := fun σ is => VSym.runK' P km σ is) (step := fun σ i => VSym.stepK P km σ i) VSym.mk
    (VSym.stepK_act P km) (fun _ => rfl) (fun _ _ _ => rfl) is T.reg []
  exact this.trans (by rw [e]; rfl)

theorem asT_eval (s₀ : State) (sub : Bool) (a b : T) (k : Nat) :
    (asT sub a b).eval s₀ k = if sub then a.eval s₀ k - b.eval s₀ k else a.eval s₀ k + b.eval s₀ k := by
  cases sub <;> rfl

theorem qword256_maskArithQ (sub : Bool) (mask : BitVec 64) (d a b : BitVec 256) {j : Nat} (hj : j < 4) :
    qword256 (maskArithQ sub mask d a b) j =
      if mask.getLsbD j then (if sub then qword256 a j - qword256 b j else qword256 a j + qword256 b j) else qword256 d j := by
  rw [maskArithQ, qword256_cat _ _ _ _ hj]
  rcases cases4 hj with rfl | rfl | rfl | rfl <;> rfl

/-- A masked addition's lanes. -/
theorem masked_lanes {s₀ : State} {sub : Bool} {mask : BitVec 64} {m : Nat} (hm : ∀ j < 4, mask.getLsbD j = m.testBit j)
    {dv av bv : BitVec 256} {td ta tb : T} (hd : ∀ k < 4, qword256 dv k = td.eval s₀ k) (ha : ∀ k < 4, qword256 av k = ta.eval s₀ k)
    (hb : ∀ k < 4, qword256 bv k = tb.eval s₀ k) :
    ∀ k < 4, qword256 (maskArithQ sub mask dv av bv) k = (blendT td (asT sub ta tb) m).eval s₀ k := by
  intro k hk
  rw [qword256_maskArithQ _ _ _ _ _ hk, blendT_eval _ _ _ _ hk, asT_eval, hm k hk, hd k hk, ha k hk, hb k hk]

/-- One instruction, the masked ones too. -/
theorem sstepK_ok {P : Par} {km : List (KReg × Nat)} {s₀ : State} (hc : Ctx P s₀) (hk : KOk km s₀) {σ σ' : VSym} {s : State}
    (h : SRel P σ s₀ s) {i : Instr} (e : σ.stepK P km i = some σ') :
    ∃ s', exec i s = some s' ∧ SRel P σ' s₀ s' := by
  have hR : ∀ a k, k < 4 → qv s a k = (σ.get a).eval s₀ k := fun a k hk => h.reg a k hk
  have kr : s.kreg = s₀.kreg := by rw [← h.eq]; rfl
  unfold VSym.stepK at e
  split at e
  · rename_i sub d k a b
    obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨k0, hm⟩ := hk k m hm
    refine ⟨_, ?_, h.set (masked_lanes (s₀ := s₀) (sub := sub) (mask := s.kreg k) (fun j hj => by rw [kr]; exact hm j hj)
      (fun k hk => hR d k hk) (fun k hk => hR a k hk) (fun k hk => hR b k hk))⟩
    cases k
    · exact absurd rfl k0
    all_goals rfl
  · rename_i sub d k a mo
    obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨k0, hm⟩ := hk k m hm
    obtain ⟨hk1, hin, hq⟩ := part_ok hc h hx
    have hl : s.load64 (s.ea mo) = some (s.mem.readW (s.ea mo) 64) := by
      simp only [State.load64, show InRegions (s.rd ++ s.wr) (s.ea mo) 8 from hin, ite_true]
    refine ⟨_, ?_, h.set (masked_lanes (s₀ := s₀) (sub := sub) (mask := s.kreg k) (fun j hj => by rw [kr]; exact hm j hj)
      (fun k hk => hR d k hk) (fun k hk => hR a k hk)
      (fun k hk' => (qword256_cat _ _ _ _ hk').trans (by rcases cases4 hk' with rfl | rfl | rfl | rfl <;> exact bc_ok hk1 hq (by decide))))⟩
    cases k
    · exact absurd rfl k0
    all_goals (simp only [exec, hl, Option.map_some]; rfl)
  · exact sstep_ok hc h e

/-- A block of instructions, the masked ones too. -/
theorem srun_okK {P : Par} {km : List (KReg × Nat)} {s₀ : State} (hc : Ctx P s₀) (hk : KOk km s₀) :
    ∀ (is : List Instr) {σ σ' : VSym} {s : State}, SRel P σ s₀ s → σ.runK' P km is = some σ' →
      WP isa (.block is) s (SRel P σ' s₀)
  | [], _, _, _, h, e => by cases e; exact WP.block_nil h
  | i :: is, _, _, _, h, e => by
    simp only [VSym.runK', Option.bind_eq_some_iff] at e
    obtain ⟨σ₁, e₁, e₂⟩ := e
    obtain ⟨s₁, hx, h₁⟩ := sstepK_ok hc hk h e₁
    exact WP.block_cons_iff.2 ⟨s₁, hx, srun_okK hc hk is h₁ e₂⟩

end VG.Proof.P256.X86_64.Ifma
