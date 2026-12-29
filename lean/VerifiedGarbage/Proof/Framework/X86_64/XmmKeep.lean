module

public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.Impl.X86_64Scal
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Inline
public import VerifiedGarbage.Proof.Framework.X86_64.ZFrameBlock

/-!
# x86-64: code that does not write an `xmm` register

`keepsXCode x` holds of code whose every instruction leaves the SSE register `x` as it is
(`keepsXI x`): `scalarI`'s, the SSE operations and loads of another register, and the stores of
one. Such code leaves `x` as it is (`WP.xKeep`), which a proof that keeps a value there (a
register saved in `x` around code that uses it) need not state of every step.
-/

@[expose] public section

namespace VG.X86_64

/-- The instructions that leave `xmm` register `x` as it is: `scalarI`'s, the SSE and AVX
operations and the loads of another register (`VOp.dst?`), `vzeroupper`, the `EVEX.256` operations
and loads of another register (`EOp.dstV`), `neg`, `lea`, `shld`, and the stores. -/
def keepsXI (x : XReg) : Instr → Bool
  | .xop op => op.dst != x
  | .movdquLoad d _ => d != x
  | .movdquStore .. => true
  | .vop .vzeroupper => true
  | .vop o => o.dst?.any (· != x)
  | .vbinLoad _ _ d _ _ => d != x
  | .vmovdquLoad _ d _ => d != x
  | .vmovdquStore .. => true
  | .eop o => o.dstV != .lo x
  | .evLoad d _ => d != .lo x
  | .evStore .. => true
  | .evMadd52Load _ d _ _ => d != .lo x
  | .evBroadcastLoad d _ => d != .lo x
  | .kAddSub _ d k .. => k == .k0 || d != .lo x
  | .neg _ | .lea .. | .shld .. | .storeImm .. | .decMem _ | .kmovwK .. | .kmovwR .. => true
  | i => scalarI i

/-- Whether every instruction of `c`, and of the functions it calls, is in `keepsXI x`, with no
frames. -/
def keepsXCode (x : XReg) : Prog isa → Bool
  | .block is => is.all (keepsXI x)
  | .seq a b => keepsXCode x a && keepsXCode x b
  | .ite _ a b => keepsXCode x a && keepsXCode x b
  | .loop b _ => keepsXCode x b
  | .call _ b => keepsXCode x b
  | _ => false

theorem exec_keepsX {x : XReg} {i : Instr} (hi : keepsXI x i = true) {s t : State} (h : exec i s = some t) :
    t.xmm x = s.xmm x := by
  cases i
  case xop op =>
    simp only [keepsXI, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.some.injEq] at h
    rw [← h]; exact Taint.XOp.exec_xmm hi s
  case movdquLoad d m =>
    simp only [keepsXI, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, -, rfl⟩ := h
    simp only [State.setXmm, Ne.symm hi, ↓reduceIte]
  case movdquStore m r =>
    simp only [reduceExec, State.store128] at h
    split at h
    · cases h; rfl
    · cases h
  case vop o =>
    by_cases hz : o = .vzeroupper
    · subst hz
      simp only [reduceExec, VOp.exec, Option.some.injEq] at h
      rw [← h]
    · have hd : o.dst?.any (· != x) = true := by
        cases o <;> first | exact absurd rfl hz | simpa only [keepsXI] using hi
      obtain ⟨d, hd₁, hd₂⟩ : ∃ d, o.dst? = some d ∧ d ≠ x := by
        cases e : o.dst? with
        | none => rw [e] at hd; cases hd
        | some d => rw [e] at hd; exact ⟨d, rfl, by simpa only [Option.any_some, bne_iff_ne, ne_eq] using hd⟩
      obtain ⟨s', e, -, hk⟩ := vecDst_ok (i := .vop o) hd₁ s
      change isa.exec (.vop o) s = some t at h
      rw [e, Option.some.injEq] at h
      subst h
      simpa only [State.zlane, State.lane, Nat.zero_lt_two, ↓reduceIte] using hk x (Ne.symm hd₂) 0 (by decide)
  case vbinLoad op len d a m =>
    simp only [keepsXI, bne_iff_ne, ne_eq] at hi
    cases len <;> simp only [reduceExec, Option.map_eq_some_iff] at h <;> obtain ⟨v, -, rfl⟩ := h <;>
      simp only [RegUpd.xmm_setV, Ne.symm hi, ↓reduceIte]
  case vmovdquLoad len d m =>
    simp only [keepsXI, bne_iff_ne, ne_eq] at hi
    cases len <;> simp only [reduceExec, Option.map_eq_some_iff] at h <;> obtain ⟨v, -, rfl⟩ := h <;>
      simp only [RegUpd.xmm_setV, Ne.symm hi, ↓reduceIte]
  case vmovdquStore len m r =>
    cases len <;> simp only [reduceExec, State.store128, State.store256] at h <;> split at h <;>
      first | (cases h; rfl) | cases h
  case eop o =>
    simp only [keepsXI, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.some.injEq] at h
    obtain ⟨v, e⟩ := o.exec_setVy s
    rw [← h, e]; exact State.xmm_setVy_ne s hi v
  case evLoad d m =>
    simp only [keepsXI, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, -, rfl⟩ := h
    exact State.xmm_setVy_ne s hi v
  case evStore m r =>
    simp only [reduceExec, State.store256] at h
    split at h
    · cases h; rfl
    · cases h
  case evMadd52Load hb d a m =>
    simp only [keepsXI, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, -, rfl⟩ := h
    exact State.xmm_setVy_ne s hi _
  case evBroadcastLoad d m =>
    simp only [keepsXI, bne_iff_ne, ne_eq] at hi
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨v, -, rfl⟩ := h
    exact State.xmm_setVy_ne s hi _
  case neg d =>
    simp only [reduceExec, Option.some.injEq] at h
    rw [← h]; rfl
  case lea d m =>
    simp only [reduceExec, Option.some.injEq] at h
    rw [← h]; rfl
  case shld d r n =>
    simp only [reduceExec, execShld] at h
    split at h
    · cases h; rfl
    · cases h
  case kAddSub sb d k a b =>
    cases k
    · simp only [reduceExec] at h; cases h
    all_goals
      simp only [keepsXI, Bool.or_eq_true, beq_iff_eq, reduceCtorEq, false_or, bne_iff_ne, ne_eq] at hi
      simp only [reduceExec, Option.some.injEq] at h
      rw [← h]; exact State.xmm_setVy_ne s hi _
  case storeImm m v =>
    simp only [reduceExec, State.store64] at h
    split at h
    · cases h; rfl
    · cases h
  case decMem m =>
    simp only [reduceExec, execDecMem, Option.bind_eq_some_iff, State.store64] at h
    obtain ⟨a, -, h⟩ := h
    split at h
    · cases h; rfl
    · cases h
  case kmovwK d r =>
    simp only [reduceExec, Option.some.injEq] at h
    rw [← h]; rfl
  case kmovwR d k =>
    simp only [reduceExec, Option.some.injEq] at h
    rw [← h]; rfl
  all_goals exact congrFun (exec_vec (by simpa only [keepsXI] using hi) h).1 x

theorem execBlock_keepsX {x : XReg} : ∀ {is : List Instr}, is.all (keepsXI x) = true → ∀ {s s' : State}
    {t : List Leak}, execBlock isa is s = some (s', t) → s'.xmm x = s.xmm x
  | [], _, _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | i :: is, hs, s, s', t, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h, he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      rw [← he'.1]
      exact (execBlock_keepsX hs.2 h).trans (exec_keepsX hs.1 he)

theorem exec_keepsXCode {x : XReg} {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s')
    (hc : keepsXCode x c = true) : s'.xmm x = s.xmm x := by
  revert hc
  induction h with
  | icall | icallNext => intro hc; simp only [keepsXCode, Bool.false_eq_true] at hc
  | block e => exact fun hc => execBlock_keepsX hc e
  | seq _ _ ih₁ ih₂ =>
    intro hc
    simp only [keepsXCode, Bool.and_eq_true] at hc
    exact (ih₂ hc.2).trans (ih₁ hc.1)
  | iteT _ _ ih => intro hc; simp only [keepsXCode, Bool.and_eq_true] at hc; exact ih hc.1
  | iteF _ _ ih => intro hc; simp only [keepsXCode, Bool.and_eq_true] at hc; exact ih hc.2
  | loopExit _ _ ih => exact ih
  | loopNext _ _ _ ih₁ ih₂ => intro hc; exact (ih₂ hc).trans (ih₁ hc)
  | call hc₁ _ hr ih =>
    intro hc
    obtain a := ih hc
    simp only [isa, call, Option.some.injEq] at hc₁
    subst hc₁
    simp only [isa, ret] at hr
    split at hr <;> cases hr
    exact a
  | frame => intro hc; simp only [keepsXCode, Bool.false_eq_true] at hc

/-- Code of `keepsXI x` keeps `x`. -/
theorem WP.xKeep {x : XReg} {c : Prog isa} (hc : keepsXCode x c = true) {s : State} {Q : State → Prop}
    (h : WP isa c s Q) : WP isa c s fun t => Q t ∧ t.xmm x = s.xmm x :=
  let ⟨t, s', e, q⟩ := h
  ⟨t, s', e, q, exec_keepsXCode e hc⟩

/-- `WP.xKeep` for every register that `c` keeps. -/
theorem WP.xKeepAll {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun t => Q t ∧ ∀ x, keepsXCode x c = true → t.xmm x = s.xmm x :=
  let ⟨t, s', e, q⟩ := h
  ⟨t, s', e, q, fun _ hc => exec_keepsXCode e hc⟩

/-- `as` in sequence, then `rest`. -/
def seqsX : List (Prog isa) → Prog isa → Prog isa
  | [], rest => rest
  | a :: as, rest => .seq a (seqsX as rest)

theorem keepsXCode_seqsX {x : XReg} : ∀ (as : List (Prog isa)) (rest : Prog isa),
    keepsXCode x (seqsX as rest) = (as.all (keepsXCode x) && keepsXCode x rest)
  | [], _ => by simp only [seqsX, List.all_nil, Bool.true_and]
  | a :: as, rest => by
    simp only [seqsX, keepsXCode, List.all_cons, keepsXCode_seqsX as rest, Bool.and_assoc]

/-- Code given by its continuations (`∀ rest Q, (∀ s', M s' → WP rest s' Q) → WP (seqsX as rest) s Q`)
that writes no `x` gives `x` unchanged to them too. -/
theorem WP.seqsX_keepX {x : XReg} {M : State → Prop} :
    ∀ (as : List (Prog isa)) {s : State}, as.all (keepsXCode x) = true →
    WP isa (seqsX as (.block [])) s M → ∀ {rest : Prog isa} {Q : State → Prop},
    (∀ s', M s' → s'.xmm x = s.xmm x → WP isa rest s' Q) → WP isa (seqsX as rest) s Q
  | [], s, _, h, _, _, k => k s (WP.block_nil_iff.mp h) rfl
  | a :: as, s, hx, h, rest, Q, k => by
    simp only [List.all_cons, Bool.and_eq_true] at hx
    refine WP.seq (WP.mono (WP.xKeep hx.1 (WP.seq_iff.mp h)) fun t ⟨ht, et⟩ =>
      WP.seqsX_keepX as hx.2 ht fun s' m e => k s' m (e.trans et))

/-- `WP.seqsX_keepX`, from the code's lemma with its continuation. -/
theorem WP.seqsX_keepX' {x : XReg} {M : State → Prop} (as : List (Prog isa)) {s : State}
    (hx : as.all (keepsXCode x) = true)
    (h : ∀ {rest : Prog isa} {Q : State → Prop}, (∀ s', M s' → WP isa rest s' Q) → WP isa (seqsX as rest) s Q)
    {rest : Prog isa} {Q : State → Prop}
    (k : ∀ s', M s' → s'.xmm x = s.xmm x → WP isa rest s' Q) : WP isa (seqsX as rest) s Q :=
  WP.seqsX_keepX as hx (h fun _ m => WP.block_nil_iff.mpr m) k

/-! ## A value kept in `xmm` register `x`, general register `r`, or both

`parkCode x r c L` follows where a value is, through `c`, given where it is at entry (`L`: in
the low quadword of `x`, in `r`): `movq r, x` copies it to `r`, `movq x, r` back to `x`, and any
other instruction that writes one loses it there. Code that moves the value out of `x` while it
writes `x`, and back, keeps it (`WP.parkKeep`). -/

/-- Where the value is after `i`. -/
def parkI (x : XReg) (r : Reg) (i : Instr) (L : Bool × Bool) : Bool × Bool :=
  match i with
  | .movqR d y => if d == r && y == x then (L.1, L.1) else (L.1 && keepsXI x i, L.2 && !Taint.clobbers i r)
  | .xop (.movq d q) => if d == x && q == r then (L.2, L.2) else (L.1 && keepsXI x i, L.2 && !Taint.clobbers i r)
  | i => (L.1 && keepsXI x i, L.2 && !Taint.clobbers i r)

/-- What both `L` and the body's result from `L` hold. -/
def parkMeet (f : Bool × Bool → Bool × Bool) (L : Bool × Bool) : Bool × Bool := (L.1 && (f L).1, L.2 && (f L).2)

/-- Where the value is after a loop whose body takes it from `L` to `f L`: from a place that
the body keeps, found in two rounds of `parkMeet`, else nowhere. -/
def parkRounds (f : Bool × Bool → Bool × Bool) (L : Bool × Bool) : Bool × Bool :=
  let L₂ := parkMeet f (parkMeet f L)
  if (L₂.1 = true → (f L₂).1 = true) ∧ (L₂.2 = true → (f L₂).2 = true) then f L₂ else (false, false)

/-- `parkRounds`, which a body that keeps all of `L` need not run: the kernel then follows the body
once, not once a round, and those of nested loops not once for each round of every loop around them. -/
def parkLoop (f : Bool × Bool → Bool × Bool) (L : Bool × Bool) : Bool × Bool :=
  match f L with
  | (a, b) => match (!L.1 || a) && (!L.2 || b) with
    | true => (a, b)
    | false => parkRounds f L

/-- Where the value is after a block, from `(a, b)`: each step's places are evaluated before the
next, and a block stops once it has lost the value. -/
def parkBlock (x : XReg) (r : Reg) : List Instr → Bool → Bool → Bool × Bool
  | [], a, b => (a, b)
  | i :: is, a, b =>
    match parkI x r i (a, b) with
    | (false, false) => (false, false)
    | (true, false) => parkBlock x r is true false
    | (false, true) => parkBlock x r is false true
    | (true, true) => parkBlock x r is true true

/-- Where the value is after `c`, with no frames. -/
def parkCode (x : XReg) (r : Reg) : Prog isa → Bool × Bool → Bool × Bool
  | .block is, L => parkBlock x r is L.1 L.2
  | .seq a b, L => match parkCode x r a L with
    | (true, true) => parkCode x r b (true, true)
    | (true, false) => parkCode x r b (true, false)
    | (false, true) => parkCode x r b (false, true)
    | (false, false) => parkCode x r b (false, false)
  | .ite _ a b, L => let A := parkCode x r a L; let B := parkCode x r b L; (A.1 && B.1, A.2 && B.2)
  | .loop b _, L => parkLoop (parkCode x r b) L
  | .call _ b, L => parkCode x r b L
  | _, _ => (false, false)

/-- `parkCode` of a sequence: the second part from where the first leaves the value. (The definition matches
on the first part's result, so that the kernel evaluates it before the second part: a chain of unevaluated
results would recurse as deep as the code is long.) -/
theorem parkCode_seq (x : XReg) (r : Reg) (a b : Prog isa) (L : Bool × Bool) :
    parkCode x r (.seq a b) L = parkCode x r b (parkCode x r a L) := by
  simp only [parkCode]
  rcases parkCode x r a L with ⟨_ | _, _ | _⟩ <;> rfl

/-- The value `v` is where `L` says. -/
def ParkH (x : XReg) (r : Reg) (v : BitVec 64) (L : Bool × Bool) (s : State) : Prop :=
  (L.1 = true → (s.xmm x).extractLsb' 0 64 = v) ∧ (L.2 = true → s.gpr r = v)

theorem ParkH.weaken {x : XReg} {r : Reg} {v : BitVec 64} {L L' : Bool × Bool} {s : State} (h : ParkH x r v L s)
    (h₁ : L'.1 = true → L.1 = true) (h₂ : L'.2 = true → L.2 = true) : ParkH x r v L' s :=
  ⟨fun e => h.1 (h₁ e), fun e => h.2 (h₂ e)⟩

theorem ParkH.bot {x : XReg} {r : Reg} {v : BitVec 64} {s : State} : ParkH x r v (false, false) s :=
  ⟨fun e => (nomatch e), fun e => (nomatch e)⟩

theorem parkI_other {x : XReg} {r : Reg} {i : Instr} {L : Bool × Bool} {v : BitVec 64} {s t : State}
    (h : exec i s = some t) (hp : ParkH x r v L s) :
    ParkH x r v (L.1 && keepsXI x i, L.2 && !Taint.clobbers i r) t := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simp only [Bool.and_eq_true] at e
    rw [exec_keepsX e.2 h]; exact hp.1 e.1
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
    rw [exec_gpr e.2 h]; exact hp.2 e.1

theorem parkI_ok {x : XReg} {r : Reg} {i : Instr} {L : Bool × Bool} {v : BitVec 64} {s t : State}
    (h : exec i s = some t) (hp : ParkH x r v L s) : ParkH x r v (parkI x r i L) t := by
  unfold parkI
  split
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [reduceExec, Option.some.injEq] at h
      subst h
      exact ⟨fun e => by rw [RegUpd.xmm_setReg]; exact hp.1 e, fun e => by rw [RegUpd.gpr_setReg_self]; exact hp.1 e⟩
    · exact parkI_other h hp
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [reduceExec, XOp.exec, Option.some.injEq] at h
      subst h
      refine ⟨fun e => ?_, fun e => by rw [RegUpd.gpr_setXmm]; exact hp.2 e⟩
      rw [RegUpd.xmm_setXmm_self, BitVec.extractLsb'_append_eq_right]; exact hp.2 e
    · exact parkI_other h hp
  · exact parkI_other h hp

theorem execBlock_park {x : XReg} {r : Reg} {v : BitVec 64} : ∀ {is : List Instr} {a b : Bool} {s s' : State}
    {t : List Leak}, execBlock isa is s = some (s', t) → ParkH x r v (a, b) s → ParkH x r v (parkBlock x r is a b) s'
  | [], _, _, _, _, _, h, hp => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hp
  | i :: is, a, b, s, s', t, h, hp => by
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h, he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      rw [← he'.1]
      have h₁ := parkI_ok he hp
      unfold parkBlock
      generalize parkI x r i (a, b) = p at h₁ ⊢
      obtain ⟨a', b'⟩ := p
      cases a' <;> cases b'
      · exact ParkH.bot
      all_goals exact execBlock_park h h₁

theorem parkMeet_le {f : Bool × Bool → Bool × Bool} {L : Bool × Bool} :
    ((parkMeet f L).1 = true → L.1 = true) ∧ ((parkMeet f L).2 = true → L.2 = true) :=
  ⟨fun e => by simp only [parkMeet, Bool.and_eq_true] at e; exact e.1,
    fun e => by simp only [parkMeet, Bool.and_eq_true] at e; exact e.1⟩

theorem parkMeet_fix {f : Bool × Bool → Bool × Bool} {L : Bool × Bool}
    (h : (L.1 = true → (f L).1 = true) ∧ (L.2 = true → (f L).2 = true)) : parkMeet f L = L := by
  obtain ⟨a, b⟩ := L
  obtain ⟨h₁, h₂⟩ := h
  cases a <;> cases b <;> simp_all [parkMeet]

theorem parkRounds_fix {f : Bool × Bool → Bool × Bool} {L : Bool × Bool}
    (h : (L.1 = true → (f L).1 = true) ∧ (L.2 = true → (f L).2 = true)) : parkRounds f L = f L := by
  simp only [parkRounds, parkMeet_fix h]
  split
  · rfl
  · contradiction

theorem parkLoop_eq (f : Bool × Bool → Bool × Bool) (L : Bool × Bool) : parkLoop f L = parkRounds f L := by
  unfold parkLoop
  split
  rename_i a b e
  split
  · rename_i h
    rw [parkRounds_fix, e]
    simpa only [e, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ← Decidable.imp_iff_not_or] using h
  · rfl

theorem ParkH.meet2 {x : XReg} {r : Reg} {v : BitVec 64} {f : Bool × Bool → Bool × Bool} {L : Bool × Bool} {s : State}
    (h : ParkH x r v L s) : ParkH x r v (parkMeet f (parkMeet f L)) s :=
  (h.weaken (parkMeet_le (f := f)).1 parkMeet_le.2).weaken (parkMeet_le (f := f)).1 parkMeet_le.2

/-- The tracking is sound: from `L` with `v` there, `v` is where `parkCode` says. -/
theorem exec_parkCode {x : XReg} {r : Reg} (hr : r ≠ .rsp) {v : BitVec 64} {c : Prog isa} {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') : ∀ {L : Bool × Bool}, ParkH x r v L s → ParkH x r v (parkCode x r c L) s' := by
  induction h with
  | icall | icallNext => intro _ _; exact ParkH.bot
  | frame => intro _ _; exact ParkH.bot
  | block e => exact fun hp => execBlock_park e hp
  | seq _ _ ih₁ ih₂ => exact fun hp => by rw [parkCode_seq]; exact ih₂ (ih₁ hp)
  | iteT _ _ ih =>
    intro L hp
    exact (ih hp).weaken (fun e => by simp only [parkCode, Bool.and_eq_true] at e; exact e.1)
      (fun e => by simp only [parkCode, Bool.and_eq_true] at e; exact e.1)
  | iteF _ _ ih =>
    intro L hp
    exact (ih hp).weaken (fun e => by simp only [parkCode, Bool.and_eq_true] at e; exact e.2)
      (fun e => by simp only [parkCode, Bool.and_eq_true] at e; exact e.2)
  | @loopExit b _ _ _ _ _ _ ih =>
    intro L hp
    simp only [parkCode, parkLoop_eq, parkRounds]
    split
    · exact ih (hp.meet2 (f := parkCode x r b))
    · exact ParkH.bot
  | @loopNext b _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro L hp
    simp only [parkCode, parkLoop_eq, parkRounds]
    split
    · rename_i hc
      have h₂ := ih₂ ((ih₁ (hp.meet2 (f := parkCode x r b))).weaken hc.1 hc.2)
      simp only [parkCode, parkLoop_eq, parkRounds_fix hc] at h₂
      exact h₂
    · exact ParkH.bot
  | @call _ _ _ s₁ _ _ _ hc₁ _ hr' ih =>
    intro L hp
    have h₁ : ParkH x r v L s₁ := ⟨fun e => by
      simp only [isa, call, Option.some.injEq] at hc₁; subst hc₁; exact hp.1 e,
      fun e => by rw [call_gpr hc₁]; simp only [hr, ↓reduceIte]; exact hp.2 e⟩
    have h₂ := ih h₁
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have a := h₂.1 e
      simp only [isa, ret] at hr'
      split at hr' <;> cases hr'
      exact a
    · rw [(ret_gpr hr' r).2]; simp only [hr, ↓reduceIte]; exact h₂.2 e

/-- Code that brings back a value from the low quadword of `x`, through `r`, keeps it. -/
theorem WP.parkKeep {x : XReg} {r : Reg} (hr : r ≠ .rsp) {c : Prog isa} (hc : (parkCode x r c (true, false)).1 = true)
    {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun t => Q t ∧ (t.xmm x).extractLsb' 0 64 = (s.xmm x).extractLsb' 0 64 :=
  let ⟨tr, s', e, q⟩ := h
  ⟨tr, s', e, q, (exec_parkCode hr e (L := (true, false)) ⟨fun _ => rfl, fun e => (nomatch e)⟩).1 hc⟩

/-- Code that gives the low quadword of `x` unchanged, wherever it keeps it meanwhile. -/
def KeepsLow (x : XReg) (c : Prog isa) : Prop :=
  ∀ {s : State} {Q : State → Prop}, WP isa c s Q →
    WP isa c s fun t => Q t ∧ (t.xmm x).extractLsb' 0 64 = (s.xmm x).extractLsb' 0 64

theorem KeepsLow.of_keepsX {x : XReg} {c : Prog isa} (h : keepsXCode x c = true) : KeepsLow x c :=
  fun hw => WP.mono (WP.xKeep h hw) fun _ ⟨q, e⟩ => ⟨q, by rw [e]⟩

theorem KeepsLow.of_park {x : XReg} {r : Reg} (hr : r ≠ .rsp) {c : Prog isa}
    (h : (parkCode x r c (true, false)).1 = true) : KeepsLow x c :=
  fun hw => WP.parkKeep hr h hw

/-- `WP.seqsX_keepX'`, where the first code keeps only `x`'s low quadword (`KeepsLow`). -/
theorem WP.seqsX_keepLow' {x : XReg} {M : State → Prop} (a : Prog isa) (as : List (Prog isa)) {s : State}
    (ha : KeepsLow x a) (hx : as.all (keepsXCode x) = true)
    (h : ∀ {rest : Prog isa} {Q : State → Prop}, (∀ s', M s' → WP isa rest s' Q) → WP isa (seqsX (a :: as) rest) s Q)
    {rest : Prog isa} {Q : State → Prop}
    (k : ∀ s', M s' → (s'.xmm x).extractLsb' 0 64 = (s.xmm x).extractLsb' 0 64 → WP isa rest s' Q) :
    WP isa (seqsX (a :: as) rest) s Q :=
  WP.seq (WP.mono (ha (WP.seq_iff.mp (h fun _ m => WP.block_nil_iff.mpr m))) fun _ ⟨ht, et⟩ =>
    WP.seqsX_keepX as hx ht fun s' m e => k s' m (by rw [e, et]))

end VG.X86_64
