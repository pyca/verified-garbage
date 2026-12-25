module

public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RISCV64.TaintSym
public import VerifiedGarbage.Proof.Framework.RISCV64.Inline
public import VerifiedGarbage.Proof.Weierstrass.RISCV64.Ladder
public import VerifiedGarbage.Impl.Ecdh.RISCV64
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.Steps
import VerifiedGarbage.Proof.Framework.RISCV64.Syms

/-!
# Constant time around an inversion by divsteps on RISC-V

The inversion by divsteps (`Impl/Ecdh/RISCV64.lean`'s `divInvCall`) calls RSA's
`vg_rsa_inverse_divsteps`, which saves and restores `s0`–`s6` in memory: the
taint analysis takes what it restores for a secret, so the callers' pointers
in `s0`, `s2` (the output) and `s3` (the working space) are public after it
again only by what correctness says of each run. The constant-time proofs of
its callers relate two runs (`RelCT`) piece by piece, as RSA's do
(`Proof/Bignum/RISCV64/PreCT.lean`): each run satisfies the same predicate
of the same public data at each cut (`Two`), which pins the registers the
next piece's taint analysis starts from (`two_taint`); what each run
satisfies after a piece holds after every run of it (`two_runs`). Between
the setup and the end, the predicate is `AtW`: the output in `s2`, the
working space in `s3` and `s0`, which every piece keeps: code that writes
none of them (`noWrite`, `runs_noWrite`), a call on the working space
(`Cfg.wsCall`, `runs_wsCall`), and the inversion, by its correctness
(`runs_inv`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.RISCV64.DivInvCT

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.Weierstrass.RISCV64

/-- Two runs from states satisfying `Φ` of the same public data, with the same stack pointer. -/
def Two {α : Type} (Φ : α → State → Prop) (s₁ s₂ : State) : Prop := ∃ a, Φ a s₁ ∧ Φ a s₂ ∧ s₁.sp = s₂.sp

/-- Code the taint analysis `A` checks from `τ`, on which runs satisfying `Φ` of the same data
agree. -/
theorem two_taint {α : Type} {Φ : α → State → Prop} {A : VG.Taint isa} {c : Prog isa} (τ : A.T)
    (hag : ∀ a s₁ s₂, Φ a s₁ → Φ a s₂ → s₁.sp = s₂.sp → A.Agree τ s₁ s₂)
    (h : ∃ hc, (A.check τ c hc).isSome = true) : RelCT isa (Two Φ) c fun _ _ => True :=
  let ⟨_, h⟩ := h
  RelCT.taint τ (fun _ _ ⟨a, h₁, h₂, hsp⟩ => hag a _ _ h₁ h₂ hsp) h

/-- What every run of `c` from a state satisfying `Φ a` leaves, `Ψ a`, holds of both. -/
theorem two_runs {α : Type} {Φ Ψ : α → State → Prop} {c : Prog isa}
    (hct : RelCT isa (Two Φ) c fun _ _ => True) (hr : ∀ a s t s', Φ a s → Exec isa c s t s' → Ψ a s') :
    RelCT isa (Two Φ) c (Two Ψ) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨ht, -⟩ := hct _ _ _ _ _ _ hp e₁ e₂
  obtain ⟨a, h₁, h₂, hsp⟩ := hp
  exact ⟨ht, a, hr a _ _ _ h₁ e₁, hr a _ _ _ h₂ e₂, by rw [Exec.sp e₁, Exec.sp e₂, hsp]⟩

/-- Two runs from states satisfying the precondition and the public relation of a contract, as two
runs from states satisfying the same predicate of the same data. -/
theorem constantTime_of_two {α : Type} {Φ : α → State → Prop} {Pre : State → Prop}
    {Pub : State → State → Prop} {c : Prog isa}
    (hΦ : ∀ s₁ s₂, Pre s₁ → Pre s₂ → Pub s₁ s₂ → Two Φ s₁ s₂)
    (h : RelCT isa (Two Φ) c fun _ _ => True) : ConstantTime isa Pre Pub c :=
  RelCT.constantTime (h.mono (fun _ _ ⟨h₁, h₂, hp⟩ => hΦ _ _ h₁ h₂ hp) fun _ _ h => h)

/-- What a correctness proof says of the run from `s`, of every run from `s`. -/
theorem runs_of_wp {c : Prog isa} {s : State} {F : State → Prop} (h : WP isa c s F) {t : List Leak}
    {s' : State} (he : Exec isa c s t s') : F s' := by
  obtain ⟨_, _, he', hf⟩ := h
  obtain ⟨-, rfl⟩ := Exec.det he he'
  exact hf

/-- `(a; b); c`, from `a; (b; c)`: it runs the same and leaks the same trace. -/
theorem RelCT.assoc' {P Q : State → State → Prop} {a b c : Prog isa}
    (h : RelCT isa P (.seq a (.seq b c)) Q) : RelCT isa P (.seq (.seq a b) c) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | seq e₁ c₁ =>
    cases e₁ with
    | seq a₁ b₁ =>
      cases e₂ with
      | seq e₂ c₂ =>
        cases e₂ with
        | seq a₂ b₂ =>
          obtain ⟨ht, hq⟩ := h _ _ _ _ _ _ hp (.seq a₁ (.seq b₁ c₁)) (.seq a₂ (.seq b₂ c₂))
          simp only [← List.append_assoc] at ht
          exact ⟨ht, hq⟩

/-! ## Registers no instruction writes -/

/-- Whether the instruction `i` writes none of `rs`. -/
def noWriteI (rs : List Reg) (i : Instr) : Bool :=
  match dstOf i with
  | some r => !rs.contains r
  | none => true

/-- Whether no instruction of `c`, or of the functions it calls, writes one of `rs`: by
`Code.allInstrs`, which the kernel evaluates without building the list of instructions (on
`vg_p521_mul`, a fifth of a second rather than over a minute). -/
noncomputable def noWrite (rs : List Reg) (c : Prog isa) : Bool :=
  c.allInstrs (noWriteI rs)

kernel_fn noWrite

theorem Exec.noWrite {rs : List Reg} {c : Prog isa} (h : noWrite rs c = true) {s s' : State} {t : List Leak}
    (he : Exec isa c s t s') {r : Reg} (hr : r ∈ rs) (hl : r ∉ linkRegs) : s'.gpr r = s.gpr r := by
  rw [VG.Proof.Ecdh.RISCV64.DivInvCT.noWrite, Code.allInstrs_eq] at h
  refine Exec.gpr (fun i hi hd => ?_) he (.inr hl)
  have h' := List.all_eq_true.mp h i hi
  rw [noWriteI, hd] at h'
  simp [hr] at h'

/-! ## The output and the working space -/

/-- At a cut: the output `out` in `s2`, the working space `base` in `s3` and in `s0` (`WsReg`). -/
structure AtW (out base : Addr) (s : State) : Prop where
  ws : WsReg s base
  s2 : s.gpr .s2 = out
  s3 : s.gpr .s3 = base

/-- Two runs at a cut with the same output and working space agree on `s0`, `s2` and `s3`. -/
theorem atW_agree {out base : Addr} {s₁ s₂ : State} (h₁ : AtW out base s₁) (h₂ : AtW out base s₂)
    (hsp : s₁.sp = s₂.sp) : VG.RISCV64.Taint.Agree (Taint.ofRegs [.s0, .s2, .s3]) s₁ s₂ := by
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [h₁.ws.s0, h₂.ws.s0]
  · rw [h₁.s2, h₂.s2]
  · rw [h₁.s3, h₂.s3]

/-- A piece of code between cuts, which the taint analysis checks from `s0`, `s2` and `s3`, and every
run of which keeps the output and the working space. -/
theorem step {α : Type} {o b : α → Addr} {c : Prog isa}
    (hct : ∃ hc, (taint.check (Taint.ofRegs [.s0, .s2, .s3]) c hc).isSome = true)
    (hr : ∀ out base s t s', AtW out base s → Exec isa c s t s' → AtW out base s') :
    RelCT isa (Two fun a => AtW (o a) (b a)) c (Two fun a => AtW (o a) (b a)) :=
  two_runs (two_taint (A := taint) _ (fun _ _ _ h₁ h₂ hsp => atW_agree h₁ h₂ hsp) hct)
    fun a _ _ _ h he => hr (o a) (b a) _ _ _ h he

/-- The last piece, which the taint analysis checks from `s0`, `s2` and `s3`. -/
theorem last {α : Type} {o b : α → Addr} {c : Prog isa}
    (hct : ∃ hc, (taint.check (Taint.ofRegs [.s0, .s2, .s3]) c hc).isSome = true) :
    RelCT isa (Two fun a => AtW (o a) (b a)) c fun _ _ => True :=
  two_taint (A := taint) _ (fun _ _ _ h₁ h₂ hsp => atW_agree h₁ h₂ hsp) hct

/-- Code that writes none of `s0`, `s2` and `s3` keeps them. -/
theorem runs_noWrite {c : Prog isa} (h : noWrite [.s0, .s2, .s3] c = true) {out base : Addr} {s s' : State}
    {t : List Leak} (ha : AtW out base s) (he : Exec isa c s t s') : AtW out base s' :=
  ⟨⟨(Exec.noWrite h he (by decide) (by decide)).trans ha.ws.s0, (Exec.rdwr he).2.1 ▸ ha.ws.wr, ha.ws.nowrap,
    ha.ws.al⟩, (Exec.noWrite h he (by decide) (by decide)).trans ha.s2,
    (Exec.noWrite h he (by decide) (by decide)).trans ha.s3⟩

/-- A call on the working space whose callee writes neither `s2` nor `s3`: `s0` from `s3` after it. -/
theorem runs_wsCall {f : String} {body : Prog isa} (h : noWrite [.s2, .s3] body = true) {out base : Addr}
    {s s' : State} {t : List Leak} (ha : AtW out base s) (he : Exec isa (Impl.Ecdh.RISCV64.Cfg.wsCall f body) s t s') :
    AtW out base s' := by
  rw [Impl.Ecdh.RISCV64.Cfg.wsCall] at he
  cases he with
  | seq e₁ e₂ =>
    rename_i m _ _
    obtain h' : noWrite [.s2, .s3] (.seq (.block [.addi .a0 .s0 0]) (.call f body)) = true := by
      rw [show noWrite [.s2, .s3] (.seq (.block [.addi .a0 .s0 0]) (.call f body)) =
        ((noWriteI [.s2, .s3] (.addi .a0 .s0 0) && true) && noWrite [.s2, .s3] body) from rfl, h]; rfl
    obtain m2 : m.gpr .s2 = out := (Exec.noWrite h' e₁ (by decide) (by decide)).trans ha.s2
    obtain m3 : m.gpr .s3 = base := (Exec.noWrite h' e₁ (by decide) (by decide)).trans ha.s3
    obtain mw : m.wr = s.wr := (Exec.rdwr e₁).2.1
    have w : WP isa (.block [.addi .s0 .s3 0]) m (AtW out base) := wp_mv fun s'' u => WP.block_nil
      ⟨⟨by rw [u.gpr, m3], by rw [u.wr, mw]; exact ha.ws.wr, ha.ws.nowrap, ha.ws.al⟩,
        by rw [u.other _ (by decide), m2], by rw [u.other _ (by decide), m3]⟩
    exact runs_of_wp w e₂

/-- A call whose correctness keeps the registers a callee keeps (`Kc`) from a state with the working
space in `s0`: the inversion (`TKit.divP_ok`). -/
theorem runs_kc {c : Prog isa} (hc : ∀ s base, WsReg s base → WP isa c s fun s' => Kc s s') {out base : Addr}
    {s s' : State} {t : List Leak} (ha : AtW out base s) (he : Exec isa c s t s') : AtW out base s' := by
  obtain K := runs_of_wp (hc s base ha.ws) he
  exact ⟨ha.ws.of_kc K, (K.gpr _ (by decide) (by decide)).trans ha.s2, (K.gpr _ (by decide) (by decide)).trans ha.s3⟩

/-! ## `s0` moved and moved back -/

/-- The immediate of `addi s0, s0, k`. -/
def addiS0 : Instr → Option Int
  | .addi .s0 .s0 k => some k
  | _ => none

theorem addiS0_eq {i : Instr} {k : Int} (h : addiS0 i = some k) : i = .addi .s0 .s0 k := by
  unfold addiS0 at h
  split at h <;> cases h; rfl

/-- How much a block moves `s0`, if it writes it only by `addi s0, s0, k` (as `sdAt` and `ldAt` do,
past offset 2047). -/
def s0Net : List Instr → Option Int
  | [] => some 0
  | i :: is => match addiS0 i with
    | some k => (s0Net is).map (k + ·)
    | none => if dstOf i = some .s0 then none else s0Net is

theorem execBlock_s0 : ∀ {is : List Instr} {k : Int} {s s' : State} {t : List Leak}, s0Net is = some k →
    execBlock isa is s = some (s', t) → s'.gpr .s0 = s.gpr .s0 + BitVec.ofInt 64 k
  | [], k, s, s', t, hk, h => by
    simp only [s0Net, Option.some.injEq] at hk
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h
    rw [← hk, h.1]; simp
  | i :: is, k, s, s', t, hk, h => by
    simp only [execBlock] at h
    split at h <;> [cases h; skip]
    rename_i s₁ he
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s₂, t₂⟩, h2, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [s0Net] at hk
    split at hk
    · rename_i k' hi
      obtain ⟨k₂, hk₂, rfl⟩ := Option.map_eq_some_iff.mp hk
      rw [addiS0_eq hi] at he
      simp only [isa, exec] at he
      split at he <;> [skip; cases he]
      cases he
      rw [execBlock_s0 hk₂ h2]
      simp [State.write, BitVec.ofInt_add, BitVec.add_assoc]
    · split at hk
      · cases hk
      · rename_i hd
        rw [execBlock_s0 hk h2, exec_gpr hd he]

/-- Whether `c` moves `s0` back wherever it moves it: its blocks by `addi s0, s0, k` (`s0Net`), and the
functions it calls not at all. -/
noncomputable def keepsS0 : Prog isa → Bool
  | .block is => s0Net is == some 0
  | .seq a b => keepsS0 a && keepsS0 b
  | .ite _ a b => keepsS0 a && keepsS0 b
  | .loop b _ => keepsS0 b
  | .call _ b => noWrite [.s0] b
  | _ => false

theorem Exec.s0_of_keepsS0 {c : Prog isa} (hc : keepsS0 c = true) {s s' : State} {t : List Leak}
    (he : Exec isa c s t s') : s'.gpr .s0 = s.gpr .s0 := by
  induction he with
  | block h =>
    simp only [keepsS0, beq_iff_eq] at hc
    rw [execBlock_s0 hc h]; simp
  | seq _ _ ih₁ ih₂ =>
    simp only [keepsS0, Bool.and_eq_true] at hc
    rw [ih₂ hc.2, ih₁ hc.1]
  | iteT _ _ ih => simp only [keepsS0, Bool.and_eq_true] at hc; exact ih hc.1
  | iteF _ _ ih => simp only [keepsS0, Bool.and_eq_true] at hc; exact ih hc.2
  | loopExit _ _ ih => exact ih hc
  | loopNext _ _ _ ih₁ ih₂ => rw [ih₂ hc, ih₁ hc]
  | @call name _ _ _ _ _ _ h₁ b r _ =>
    refine Exec.noWrite (rs := [.s0]) (c := .call name _) ?_ (.call h₁ b r) (by decide) (by decide)
    simp only [keepsS0] at hc
    exact hc
  | frame => simp [keepsS0] at hc
  | icall => simp [keepsS0] at hc
  | icallNext => simp [keepsS0] at hc

/-- Code that moves `s0` back wherever it moves it and writes neither `s2` nor `s3` keeps them. -/
theorem runs_keepsS0 {c : Prog isa} (h0 : keepsS0 c = true) (h : noWrite [.s2, .s3] c = true) {out base : Addr}
    {s s' : State} {t : List Leak} (ha : AtW out base s) (he : Exec isa c s t s') : AtW out base s' :=
  ⟨⟨(Exec.s0_of_keepsS0 h0 he).trans ha.ws.s0, (Exec.rdwr he).2.1 ▸ ha.ws.wr, ha.ws.nowrap, ha.ws.al⟩,
    (Exec.noWrite h he (by decide) (by decide)).trans ha.s2, (Exec.noWrite h he (by decide) (by decide)).trans ha.s3⟩

/-! ## With statics (`taintSym`) -/

/-- `AtW`, with the addresses of the statics `L`, which the taint analysis `taintSym L` takes for
public. -/
def AtWS (L : List String) (out base : Addr) (y : String → Addr) (s : State) : Prop :=
  AtW out base s ∧ ∀ n ∈ L, s.syms n = y n

theorem atWS_agree {L : List String} {out base : Addr} {y : String → Addr} {s₁ s₂ : State}
    (h₁ : AtWS L out base y s₁) (h₂ : AtWS L out base y s₂) (hsp : s₁.sp = s₂.sp) :
    Taint.AgreeS L (Taint.ofRegs [.s0, .s2, .s3]) s₁ s₂ :=
  ⟨atW_agree h₁.1 h₂.1 hsp, fun n hn => (h₁.2 n hn).trans (h₂.2 n hn).symm⟩

/-- `step`, for `taintSym L`. -/
theorem stepS (L : List String) {α : Type} {o b : α → Addr} {y : α → String → Addr} {c : Prog isa}
    (hct : ∃ hc, ((taintSym L).check (Taint.ofRegs [.s0, .s2, .s3]) c hc).isSome = true)
    (hr : ∀ out base s t s', AtW out base s → Exec isa c s t s' → AtW out base s') :
    RelCT isa (Two fun a => AtWS L (o a) (b a) (y a)) c (Two fun a => AtWS L (o a) (b a) (y a)) :=
  two_runs (two_taint (A := taintSym L) _ (fun _ _ _ h₁ h₂ hsp => atWS_agree h₁ h₂ hsp) hct)
    fun a _ _ _ h he => ⟨hr (o a) (b a) _ _ _ h.1 he, fun n hn => by rw [Exec.syms he]; exact h.2 n hn⟩

/-- `last`, for `taintSym L`. -/
theorem lastS (L : List String) {α : Type} {o b : α → Addr} {y : α → String → Addr} {c : Prog isa}
    (hct : ∃ hc, ((taintSym L).check (Taint.ofRegs [.s0, .s2, .s3]) c hc).isSome = true) :
    RelCT isa (Two fun a => AtWS L (o a) (b a) (y a)) c fun _ _ => True :=
  two_taint (A := taintSym L) _ (fun _ _ _ h₁ h₂ hsp => atWS_agree h₁ h₂ hsp) hct

end VG.Proof.Ecdh.RISCV64.DivInvCT
