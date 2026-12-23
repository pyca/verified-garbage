module

public import VerifiedGarbage.Proof.Framework.X86_64.TaintPtr
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.X86_64.XmmKeep
public meta import VerifiedGarbage.Proof.Framework.X86_64.TaintPtr
public meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public meta import VerifiedGarbage.Proof.Framework.X86_64.XmmKeep
public meta import Lean.Meta.Eval
public meta import Lean.Elab.Term
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Reduce

/-!
# x86-64 taint tracking with pointers kept in SSE registers

Code that needs every general register for data can keep a pointer in the
low quadword of an SSE register (`movq xmm, r64`) and take it back
(`movq r64, xmm`) before it stores through it. `taint` and `rtaint` forget
the pointer's base on the way back, and then a store through it may reach
anything: `taint` forgets every public slot, and `rtaint` every byte of the
stack it knew. `taintX` and `rtaintX` are the two analyses that also know
which SSE registers hold the address of a byte of a writable region (`XP`):
`movq xmm, r64` of a register with a known base adds one, any other write of
the SSE register drops it, and `movq r64, xmm` gives the register the base
back. Calls, returns and frames forget them.

`RScrub.AnalysedX` is the residue analysis of a function with `rtaintX`, as
`resOk_of_checkX` uses it, and `keep_for_x%` the granules it finds to wipe
(as `RScrub.Analysed` and `keep_for%` are with `rtaint`).
-/

@[expose] public section

namespace VG.X86_64.Taint

open VG.X86_64

/-- `(x, j, k)`: the low quadword of `x` is the address of byte `k` of writable region `j`. -/
abbrev XP := List (XReg × Nat × Nat)

/-- What `xp` says of a state. -/
def XpOk (xp : XP) (s : State) : Prop :=
  ∀ e ∈ xp, (s.xmm e.1).extractLsb' 0 64 = byteAddr s e.2.1 e.2.2

theorem xpOk_nil (s : State) : XpOk [] s := fun _ h => absurd h List.not_mem_nil

theorem XpOk.sub {xp xp' : XP} {s : State} (h : XpOk xp' s) (hs : ∀ e ∈ xp, e ∈ xp') : XpOk xp s :=
  fun e he => h e (hs e he)

/-- Whether two SSE registers are the same. -/
def xEq (a b : XReg) : Bool := Nat.beq a.ctorIdx b.ctorIdx

theorem xEq_eq (a b : XReg) : xEq a b = (a == b) := by
  cases a <;> cases b <;> rfl

/-- The entries of `xp` that `i` leaves as they are, and the one `movq x, r` of a register with a known base adds. -/
def xpAfter (t : T) (xp : XP) (i : Instr) : XP :=
  match i with
  | .xop (.movq x r) =>
    match baseOf t r with
    | some (_, j, k) => (x, j, k) :: xp.filter (fun e => !xEq e.1 x)
    | none => xp.filter (fun e => !xEq e.1 x)
  | i =>
    match xp with
    | [] => []
    | xp => VG.Taint.filterKeep (fun e => keepsXI e.1 i) xp

/-- The entry of `x`, if any. -/
def xpFind (xp : XP) (x : XReg) : Option (XReg × Nat × Nat) := xp.find? (fun e => xEq e.1 x)

/-- `t`, with the address of byte `k` of region `j` in `r`. -/
def addBase (t : T) (r : Reg) (j k : Nat) : T := { t with bases := (r, j, k) :: t.bases }

/-- `t'` after `i`, with the base `movq r, x` gives `r` from the entry of `x`. -/
def xpLoad (xp : XP) (i : Instr) (t' : T) : T :=
  match i with
  | .movqR d x =>
    match xpFind xp x with
    | some (_, j, k) => addBase t' d j k
    | none => t'
  | _ => t'

theorem xpFind_some {xp : XP} {x : XReg} {e : XReg × Nat × Nat} (h : xpFind xp x = some e) :
    (x, e.2.1, e.2.2) ∈ xp := by
  unfold xpFind at h
  have hm := List.mem_of_find?_eq_some h
  have hx := List.find?_some h
  rw [xEq_eq, beq_iff_eq] at hx
  rw [← hx]
  exact hm

theorem xp_step {t : T} {xp : XP} {i : Instr} {s s' : State} (hw : Wf t s) (h : XpOk xp s)
    (e : exec i s = some s') : XpOk (xpAfter t xp i) s' := by
  have hwr := (RTaint.exec_frame e).1
  have hba : ∀ j k, byteAddr s' j k = byteAddr s j k := fun j k => by simp only [byteAddr, region, hwr]
  have keep : ∀ q ∈ xp, keepsXI q.1 i = true →
      (s'.xmm q.1).extractLsb' 0 64 = byteAddr s' q.2.1 q.2.2 := fun q hq hk => by
    rw [exec_keepsX hk e, hba]; exact h q hq
  intro q hq
  unfold xpAfter at hq
  split at hq
  · rename_i x r
    have hne : ∀ q ∈ xp.filter (fun e => !xEq e.1 x), q ∈ xp ∧ keepsXI q.1 (.xop (.movq x r)) = true :=
      fun q hq => by
        rw [List.mem_filter, xEq_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hq
        refine ⟨hq.1, ?_⟩
        simp only [keepsXI, XOp.dst, bne_iff_ne, ne_eq]
        exact fun h' => hq.2 h'.symm
    split at hq
    · rename_i b j k hb
      rcases List.mem_cons.mp hq with rfl | hq
      · have hx : (s'.xmm x).extractLsb' 0 64 = s.gpr r := by
          simp only [reduceExec, Option.some.injEq] at e
          subst e
          simp only [XOp.exec, RegUpd.xmm_setXmm_self, BitVec.extractLsb'_append_eq_right]
        rw [hx, hba]
        exact hw.2 _ (baseOf_some hb)
      · obtain ⟨h1, h2⟩ := hne q hq
        exact keep q h1 h2
    · obtain ⟨h1, h2⟩ := hne q hq
      exact keep q h1 h2
  · split at hq
    · cases hq
    · rw [VG.Taint.filterKeep_eq, List.mem_filter] at hq
      exact keep q hq.1 hq.2

theorem xp_load {xp : XP} {d : Reg} {x : XReg} {e : XReg × Nat × Nat} (hf : xpFind xp x = some e)
    {s s' : State} (h : XpOk xp s) (ex : exec (.movqR d x) s = some s') :
    s'.gpr d = byteAddr s' e.2.1 e.2.2 := by
  simp only [reduceExec, Option.some.injEq] at ex
  subst ex
  simp only [RegUpd.gpr_setReg_self]
  have := h _ (xpFind_some hf)
  simp only [byteAddr, region] at this ⊢
  exact this

theorem Agree.addBase' {t : T} {s₁ s₂ : State} (h : Agree t s₁ s₂) {r : Reg} {j k : Nat}
    (h₁ : s₁.gpr r = byteAddr s₁ j k) (h₂ : s₂.gpr r = byteAddr s₂ j k) :
    Agree (Taint.addBase t r j k) s₁ s₂ :=
  h.addBase (p := (r, j, k)) h₁ h₂

/-- `xpLoad`'s taint is `t'`, or `t'` with a base that holds in both runs. -/
theorem xpLoad_cases (xp : XP) (i : Instr) (t' : T) :
    xpLoad xp i t' = t' ∨ ∃ d x e, i = .movqR d x ∧ xpFind xp x = some e ∧
      xpLoad xp i t' = addBase t' d e.2.1 e.2.2 := by
  unfold xpLoad
  split
  · rename_i d x
    split
    · rename_i a j k hf
      exact .inr ⟨d, x, (a, j, k), rfl, hf, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-! ## Constant time -/

/-- What two runs agree on: `taint`'s, and what `xp` says of each. -/
def AgreeX (τ : T × XP) (s₁ s₂ : State) : Prop := Agree τ.1 s₁ s₂ ∧ XpOk τ.2 s₁ ∧ XpOk τ.2 s₂

/-- `taint`'s step, with the pointers in SSE registers. -/
def stepX (τ : T × XP) (i : Instr) : Option (T × XP) :=
  match stepKeep τ.1 i with
  | none => none
  | some t' => some (xpLoad τ.2 i t', xpAfter τ.1 τ.2 i)

theorem stepX_sound {τ τ' : T × XP} {i : Instr} {s₁ s₂ s₁' s₂' : State} (ha : AgreeX τ s₁ s₂)
    (hs : stepX τ i = some τ') (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') :
    addrs i s₁ = addrs i s₂ ∧ AgreeX τ' s₁' s₂' := by
  obtain ⟨hA, p₁, p₂⟩ := ha
  unfold stepX at hs
  split at hs <;> [cases hs; rename_i t' ht]
  cases hs
  obtain ⟨hl, hB⟩ := taint.step_sound (i := i) hA ht e₁ e₂
  refine ⟨hl, ?_, xp_step hA.wf₁ p₁ e₁, xp_step hA.wf₂ p₂ e₂⟩
  rcases xpLoad_cases τ.2 i t' with h | ⟨d, x, q, rfl, hf, h⟩
  · rw [h]; exact hB
  · rw [h]; exact hB.addBase' (xp_load hf p₁ e₁) (xp_load hf p₂ e₂)

/-- `σ` holds every entry of `τ`. -/
def xpLe (τ σ : XP) : Bool := τ.all (σ.contains ·)

theorem xpLe_sub {τ σ : XP} (h : xpLe τ σ = true) : ∀ e ∈ τ, e ∈ σ := fun e he => by
  simp only [xpLe, List.all_eq_true, List.contains_iff_mem] at h
  exact h e he

/-- The entries of both. -/
def xpMeet (τ σ : XP) : XP := τ.filter (σ.contains ·)

theorem xpMeet_left {τ σ : XP} {s : State} (h : XpOk τ s) : XpOk (xpMeet τ σ) s :=
  h.sub fun _ he => (List.mem_filter.1 he).1

theorem xpMeet_right {τ σ : XP} {s : State} (h : XpOk σ s) : XpOk (xpMeet τ σ) s :=
  h.sub fun _ he => by simpa using (List.mem_filter.1 he).2

theorem callX_sound {τ : T × XP} {t' : T} {s₁ s₂ s₁' s₂' : State} (ha : AgreeX τ s₁ s₂)
    (hs : callStep τ.1 = some t') (e₁ : isa.call s₁ = some s₁') (e₂ : isa.call s₂ = some s₂') :
    isa.callAddrs s₁ = isa.callAddrs s₂ ∧ AgreeX (t', []) s₁' s₂' := by
  obtain ⟨h₁, h₂⟩ := call_sound ha.1 hs e₁ e₂
  exact ⟨h₁, h₂, xpOk_nil _, xpOk_nil _⟩

theorem retX_sound {τ : T × XP} {t' : T} {a₁ a₂ b₁ b₂ c₁ c₂ : State} (ha : AgreeX τ b₁ b₂)
    (hs : retStep τ.1 = some t') (e₁ : isa.ret a₁ b₁ = some c₁) (e₂ : isa.ret a₂ b₂ = some c₂) :
    isa.retAddrs b₁ = isa.retAddrs b₂ ∧ AgreeX (t', []) c₁ c₂ := by
  obtain ⟨h₁, h₂⟩ := ret_sound ha.1 hs e₁ e₂
  exact ⟨h₁, h₂, xpOk_nil _, xpOk_nil _⟩

end Taint

/-- Taint tracking for x86-64, with pointers kept in SSE registers. -/
def taintX : VG.Taint isa where
  T := Taint.T × Taint.XP
  Agree := Taint.AgreeX
  step := Taint.stepX
  step_sound := Taint.stepX_sound
  condPub τ _ := τ.1.flags
  cond_sound h := Taint.cond_sound h.1
  meet τ σ := (Taint.meet τ.1 σ.1, Taint.xpMeet τ.2 σ.2)
  meet_left h := ⟨Taint.meet_left h.1, Taint.xpMeet_left h.2.1, Taint.xpMeet_left h.2.2⟩
  meet_right h := ⟨Taint.meet_right h.1, Taint.xpMeet_right h.2.1, Taint.xpMeet_right h.2.2⟩
  le τ σ := Taint.leK τ.1 σ.1 && Taint.xpLe τ.2 σ.2
  le_sound {τ σ _ _} hle h := by
    rw [Bool.and_eq_true] at hle
    exact ⟨Taint.le_sound (Taint.leK_eq ▸ hle.1) h.1, h.2.1.sub (Taint.xpLe_sub hle.2),
      h.2.2.sub (Taint.xpLe_sub hle.2)⟩
  call τ := (Taint.callStep τ.1).map (·, [])
  call_sound {τ τ' _ _ _ _} ha hs e₁ e₂ := by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact Taint.callX_sound ha ht e₁ e₂
  ret τ := (Taint.retStep τ.1).map (·, [])
  ret_sound {τ τ' _ _ _ _ _ _} ha hs e₁ e₂ := by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact Taint.retX_sound ha ht e₁ e₂
  -- Frames are not analysed.
  push _ _ := none
  push_sound _ h := by cases h
  pop _ _ := none
  pop_sound _ h := by cases h

kernel_fn VG.Taint.check taintX

/-- Two states that `taint` relates, with no pointer known in an SSE register. -/
theorem Taint.Agree.toX {τ : Taint.T} {s₁ s₂ : State} (h : Taint.Agree τ s₁ s₂) :
    taintX.Agree ((τ, []) : Taint.T × Taint.XP) s₁ s₂ :=
  ⟨h, Taint.xpOk_nil _, Taint.xpOk_nil _⟩

/-! ## Residue -/

namespace RTaint

open VG.X86_64.Taint

/-- What two runs agree on: `rtaint`'s, and what `xp` says of each. -/
def AgreeRX (τ : FT × XP) (s₁ s₂ : State) : Prop := Agree τ.1 s₁ s₂ ∧ XpOk τ.2 s₁ ∧ XpOk τ.2 s₂

/-- `xpLoad` on the base taint of `τ'`. -/
def xpLoadF (xp : XP) (i : Instr) (τ' : FT) : FT :=
  match i with
  | .movqR .. => { τ' with t := xpLoad xp i τ'.t }
  | _ => τ'

/-- `rtaint`'s step, with the pointers in SSE registers (kept only while the analysis knows the regions). -/
def stepRX (τ : FT × XP) (i : Instr) : Option (FT × XP) :=
  match stepF τ.1 i with
  | none => none
  | some τ' => bif τ.1.ok && τ'.ok then some (xpLoadF τ.2 i τ', xpAfter τ.1.t τ.2 i) else some (τ', [])

theorem RInv.addBase {τ : FT} {s₁ s₂ : State} (inv : RInv τ s₁ s₂) {d : Reg} {j k : Nat}
    (hb : Taint.Agree (addBase τ.t d j k) s₁ s₂) : RInv { τ with t := addBase τ.t d j k } s₁ s₂ := by
  cases τ
  exact { inv with base := hb, one₁ := ⟨inv.one₁.ub, inv.one₁.fl, inv.one₁.mb, inv.one₁.sp⟩,
                    one₂ := ⟨inv.one₂.ub, inv.one₂.fl, inv.one₂.mb, inv.one₂.sp⟩ }

theorem stepRX_sound {τ τ' : FT × XP} {i : Instr} {s₁ s₂ s₁' s₂' : State} (ha : AgreeRX τ s₁ s₂)
    (hs : stepRX τ i = some τ') (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') :
    addrs i s₁ = addrs i s₂ ∧ AgreeRX τ' s₁' s₂' := by
  obtain ⟨hA, p₁, p₂⟩ := ha
  unfold stepRX at hs
  split at hs <;> [cases hs; rename_i t' ht]
  obtain ⟨hl, hB⟩ := rtaint.step_sound (i := i) hA ht e₁ e₂
  refine ⟨hl, ?_⟩
  rw [cond_eq_ite] at hs
  split at hs
  · rename_i hok
    cases hs
    rw [Bool.and_eq_true] at hok
    have inv := hA hok.1
    refine ⟨?_, xp_step inv.base.wf₁ p₁ e₁, xp_step inv.base.wf₂ p₂ e₂⟩
    have hx : xpLoadF τ.2 i t' = t' ∨ ∃ d x q, i = .movqR d x ∧ xpFind τ.2 x = some q ∧
        xpLoadF τ.2 i t' = { t' with t := addBase t'.t d q.2.1 q.2.2 } := by
      rcases xpLoad_cases τ.2 i t'.t with h | ⟨d, x, q, rfl, hf, h⟩
      · left
        unfold xpLoadF
        split
        · rw [h]
        · rfl
      · exact .inr ⟨d, x, q, rfl, hf, by simp only [xpLoadF, h]⟩
    rcases hx with h | ⟨d, x, q, rfl, hf, h⟩
    · rw [h]; exact hB
    · rw [h]
      intro hok'
      have inv' := hB hok'
      exact inv'.addBase (inv'.base.addBase' (xp_load hf p₁ e₁) (xp_load hf p₂ e₂))
  · cases hs
    exact ⟨hB, xpOk_nil _, xpOk_nil _⟩

end RTaint

open RTaint in
/-- The residue analysis (`rtaint`), with pointers kept in SSE registers. -/
def rtaintX : VG.Taint isa where
  T := RTaint.FT × Taint.XP
  Agree := AgreeRX
  step := stepRX
  step_sound := stepRX_sound
  condPub τ c := rtaint.condPub τ.1 c
  cond_sound h hc := rtaint.cond_sound h.1 hc
  meet τ σ := (rtaint.meet τ.1 σ.1, Taint.xpMeet τ.2 σ.2)
  meet_left h := ⟨rtaint.meet_left h.1, Taint.xpMeet_left h.2.1, Taint.xpMeet_left h.2.2⟩
  meet_right h := ⟨rtaint.meet_right h.1, Taint.xpMeet_right h.2.1, Taint.xpMeet_right h.2.2⟩
  le τ σ := rtaint.le τ.1 σ.1 && Taint.xpLe τ.2 σ.2
  le_sound {τ σ _ _} hle h := by
    rw [Bool.and_eq_true] at hle
    exact ⟨rtaint.le_sound hle.1 h.1, h.2.1.sub (Taint.xpLe_sub hle.2), h.2.2.sub (Taint.xpLe_sub hle.2)⟩
  call τ := (rtaint.call τ.1).map (·, [])
  call_sound {τ τ' _ _ _ _} ha hs e₁ e₂ := by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨h₁, h₂⟩ := rtaint.call_sound ha.1 ht e₁ e₂
    exact ⟨h₁, h₂, Taint.xpOk_nil _, Taint.xpOk_nil _⟩
  ret τ := (rtaint.ret τ.1).map (·, [])
  ret_sound {τ τ' _ _ _ _ _ _} ha hs e₁ e₂ := by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨h₁, h₂⟩ := rtaint.ret_sound ha.1 ht e₁ e₂
    exact ⟨h₁, h₂, Taint.xpOk_nil _, Taint.xpOk_nil _⟩
  push τ i := (rtaint.push τ.1 i).map (·, [])
  push_sound {τ τ' _ _ _ _ _} ha hs e₁ e₂ := by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨h₁, h₂⟩ := rtaint.push_sound ha.1 ht e₁ e₂
    exact ⟨h₁, h₂, Taint.xpOk_nil _, Taint.xpOk_nil _⟩
  pop τ i := (rtaint.pop τ.1 i).map (·, [])
  pop_sound {τ τ' _ _ _ _ _ _ _} ha hs e₁ e₂ := by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨h₁, h₂⟩ := rtaint.pop_sound ha.1 ht e₁ e₂
    exact ⟨h₁, h₂, Taint.xpOk_nil _, Taint.xpOk_nil _⟩

kernel_fn VG.Taint.check rtaintX

end VG.X86_64

namespace VG.X86_64.RScrub

open VG.X86_64 VG.X86_64.Taint VG.X86_64.RTaint VG.X86_64.Scrub VG.Impl.Scrub.X86_64

section
variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- `resOk_of_check`, from `rtaintX`. -/
theorem resOk_of_checkX {c : Prog isa} {ks cs : List Nat} {pubs : List (Nat × Nat × Nat)} (hA : ScrubAbi A)
    (hv : Verified target c (sig.contract A pre post wa stack leak)) (hcs : cs.sum = stack)
    {h : VG.Taint.Hint (FT × XP)}
    (hfit : pubsFit sig pubs = true) (hpub : PubOk (sig.contract A pre post wa stack leak) pubs)
    (hc : (VG.Taint.check rtaintX (init sig stack pubs, []) c h).any (resOkB ·.1 stack ks cs) = true) :
    ResOk c (sig.contract A pre post wa stack leak) stack ks cs := by
  obtain ⟨τx, hτ, hb⟩ : ∃ τx, VG.Taint.check rtaintX (init sig stack pubs, []) c h = some τx ∧
      resOkB τx.1 stack ks cs = true := by
    cases h' : VG.Taint.check rtaintX (init sig stack pubs, []) c h with
    | none => rw [h'] at hc; cases hc
    | some τx => rw [h'] at hc; exact ⟨τx, rfl, hc⟩
  generalize hf : τx.1 = τf at hb
  simp only [resOkB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨hok, hroom⟩, hdep⟩, hcov⟩ := hb
  intro s₁ s₂ t₁ t₂ u₁ u₂ h₁ h₂ hp ho hu _ e₁ e₂ x hx hw
  obtain ⟨-, ha⟩ := VG.Taint.check_sound (A := rtaintX) hτ
    (⟨init_agree hA hfit hpub h₁ h₂ ho hp hu, xpOk_nil _, xpOk_nil _⟩ : AgreeRX _ _ _) e₁ e₂
  have inv : RInv τf u₁ u₂ := hf ▸ ha.1 (hf ▸ hok)
  obtain ⟨hcor, -, -⟩ := hv
  have hsp : u₁.gpr .rsp = s₁.gpr .rsp := by
    obtain ⟨t', u', he', hab, -⟩ := hcor s₁ h₁
    obtain ⟨-, rfl⟩ := Exec.det e₁ he'
    exact hab.1 .rsp (by decide)
  have hwr : u₁.wr = s₁.wr := (Exec.rdwr e₁).2
  obtain ⟨hst, hdis⟩ := contract_pre_scrub hA h₁
  have hj : (x - (s₁.gpr .rsp - BitVec.ofNat 64 stack)).toNat < stack := by
    simp only [Region.Contains] at hx; omega_using [hx]
  generalize hJ : (x - (s₁.gpr .rsp - BitVec.ofNat 64 stack)).toNat = j at hj
  have hxe : x = RTaint.wa u₁ τf j := by
    simp only [RTaint.wa, wb, hroom, hsp, ← hJ, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hcj : cov ks cs j = false := by
    cases h' : cov ks cs j
    · rfl
    · exact absurd ⟨hcs ▸ hx, by rw [hcs, hJ]; exact h'⟩ hw
  have hns : ¬ InSec τf.sec j := by
    intro hin
    rcases hcov j hj with h | h
    · rw [hcj] at h; cases h
    · rw [show τf.sec.testBit j = true from hin] at h; cases h
  have hfree : ∀ r ∈ u₁.wr, ¬ r.Contains (RTaint.wa u₁ τf j) 1 := by
    intro r hr hc
    rw [hwr] at hr
    rw [← hxe] at hc
    exact (hdis r (List.mem_append_right _ hr)).2 (by omega_using [hj]) x hx hc
  have := inv.dead j (by rw [hroom, hdep]; omega_using [hj]) hns hfree
  have e2 : RTaint.wa u₂ τf j = RTaint.wa u₁ τf j := by simp only [RTaint.wa, wb, inv.rsp]
  rw [e2, ← hxe] at this
  exact this

end

/-- The granules of `r.stack` bytes of stack that `scrub` must wipe after
the code `code` of signature `sig`, from the analysis (`rtaintX`; none if
it fails, which the check then rejects). -/
def keepForX (sig : Sig) (stack : Nat) (code : Prog isa) (pubs : List (Nat × Nat × Nat) := []) : List Nat :=
  match VG.Taint.hint rtaintX 256 (init sig stack pubs, []) code with
  | some (τ, _) => keepOf τ.1.sec (chunks stack)
  | none => []

/-- The residue analysis (`rtaintX`) of the code `code` of signature `sig`,
whose frames and calls use `stack` bytes, from `init` with the bytes `pubs`
of its buffers public: the granules `ks` that `scrub` wipes, and the
analysis's success (`resOk_of_checkX`), which the kernel checks
(`taint_decide`). -/
structure AnalysedX (sig : Sig) (stack : Nat) (pubs : List (Nat × Nat × Nat)) (code : Prog isa) where
  ks : List Nat
  ok : ∃ h : VG.Taint.Hint (FT × XP),
    (VG.Taint.check rtaintX (init sig stack pubs, []) code h).any (resOkB ·.1 stack ks (chunks stack)) = true

/-- `AnalysedX.ok`, from the analysis with a hint `taint_decide` finds, ending
as `resOkF` checks (which the kernel evaluates faster than `resOkB`). -/
theorem AnalysedX.ok_of {sig : Sig} {stack : Nat} {pubs : List (Nat × Nat × Nat)} {code : Prog isa}
    (ks : List Nat) {h : VG.Taint.Hint (FT × XP)}
    (hc : (VG.Taint.check rtaintX (init sig stack pubs, []) code h).any (resOkF ·.1 stack ks (chunks stack)) = true) :
    ∃ h : VG.Taint.Hint (FT × XP),
      (VG.Taint.check rtaintX (init sig stack pubs, []) code h).any (resOkB ·.1 stack ks (chunks stack)) = true := by
  refine ⟨h, ?_⟩
  cases e : VG.Taint.check rtaintX (init sig stack pubs, []) code h with
  | none => rw [e] at hc; cases hc
  | some τ => rw [e] at hc; exact resOkB_of_resOkF hc

end VG.X86_64.RScrub


/-- `keep_for_x% sig stack code`: `RScrub.keepForX sig stack code`, computed in
compiled code, as a literal (for the kernel, which then checks it with the
analysis rather than computing it too). -/
syntax "keep_for_x% " term:max term:max term:max (term:max)? : term

open Lean Elab Term Meta in
elab_rules : term
  | `(keep_for_x% $sig $stack $code $[$pubs]?) => do
  let e ← match pubs with
    | some p => elabTerm (← `(VG.X86_64.RScrub.keepForX $sig $stack $code $p)) none
    | none => elabTerm (← `(VG.X86_64.RScrub.keepForX $sig $stack $code)) none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← unsafe VG.Lit.evalOnce (List Nat) (← inferType e) e
  return toExpr v

