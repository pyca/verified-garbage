module

public import VerifiedGarbage.Impl.Frame.RISCV64.Args
public import VerifiedGarbage.Proof.Framework.RISCV64.Framed
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.Spill
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RISCV64.KeepFp
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub

/-!
# A function with a frame record and arguments on the stack (64-bit RISC-V)

`framedArgs_scrubbed`: code verified for a function of which `k` arguments are
on the stack, with `stack` bytes of stack, is verified as `framedArgs k` runs
it, with `argDrop k` more (the frame record's 16 and the copies' frame), if
its contract reads the memory only within the function's buffers
(`EntryLocal`) and its arguments on the stack are public.

The code's run is its run from the state it is verified in (`argState`): the
caller's with the stack pointer below the frame of the copies, the memory there
holding the copies, the argument area moved to them, and the frame pointer at
the caller's stack pointer. The contract holds there, since it reads no byte
below the caller's stack pointer (`GhostOk`) and has the same arguments. As in
`framed` (`Proof/Framework/RISCV64/FramedRun.lean`), that state's memory does
not have the frame record, which no region of the code holds.
-/

@[expose] public section

namespace VG.RISCV64

open VG.Impl.Frame.RISCV64 VG.RISCV64.Scrub

/-! ## Bytes below the stack pointer that hold something else -/

/-- Bytes that hold something else. -/
abbrev Ghost := Addr → Option (BitVec 8)

/-- `m`, with the bytes `α` says. -/
def ov (α : Ghost) (m : Mem) : Mem := fun x => (α x).getD (m x)

/-- `α` says only bytes among the `D` below the stack pointer of `s`. -/
def Stk (D : Nat) (s : State) (α : Ghost) : Prop :=
  ∀ x, α x ≠ none → s.sp.toNat - D ≤ x.toNat ∧ x.toNat < s.sp.toNat

/-- `s` with the bytes `α` says. -/
def State.ovm (s : State) (α : Ghost) : State := { s with mem := ov α s.mem }

theorem ov_none (m : Mem) : ov (fun _ => none) m = m := rfl

theorem ov_eq {α : Ghost} {m : Mem} {x : Addr} (h : α x = none) : ov α m x = m x := by
  simp only [ov, h, Option.getD_none]

theorem ov_read {α : Ghost} {m : Mem} {a : Addr} {n : Nat}
    (h : ∀ x, (x - a).toNat < n → α x = none) : (ov α m).read a n = m.read a n := by
  refine Mem.read_congr fun i hi => ov_eq (h _ ?_)
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem Stk.out {D : Nat} {s : State} {α : Ghost} (h : Stk D s α) {x : Addr} (hx : s.sp.toNat ≤ x.toNat) :
    α x = none := by
  by_contra hn
  exact absurd (h x hn).2 (Nat.not_lt.mpr hx)

theorem Stk.below {N : Nat} {s : State} {α : Ghost} (h : Stk N s α) (hN : N ≤ s.sp.toNat) {x : Addr} (hx : α x ≠ none) :
    (below s.sp N).Contains x 1 := by
  obtain ⟨h₁, h₂⟩ := h x hx
  have := s.sp.isLt
  simp only [Region.Contains]
  bv_omega

/-- A region the `N` bytes below the stack pointer are apart from holds none
of the bytes. -/
theorem Stk.none_of {N : Nat} {s : State} {α : Ghost} (h : Stk N s α) (hN : N ≤ s.sp.toNat) {r : Region}
    (hr : ∀ q ∈ stackBelow s.sp N, r.Disjoint q) {x : Addr} (hx : r.Contains x 1) : α x = none := by
  by_contra hn
  have h0 : 0 < N := by
    obtain ⟨h₁, h₂⟩ := h x hn; omega_using [h₁, h₂]
  exact hr _ (by rw [stackBelow_pos _ h0]; exact List.mem_singleton_self _) x hx (h.below hN hn)

theorem Stk.mono {n N : Nat} {s : State} {α : Ghost} (h : Stk n s α) (hn : n ≤ N) : Stk N s α := fun x hx => by
  obtain ⟨h₁, h₂⟩ := h x hx; exact ⟨by omega_using [h₁, hn], h₂⟩

/-! ## What the contract with more stack says of the bytes below the stack pointer -/

/-- What a contract with `D` bytes of stack, `k'`, says of a contract with as
many or fewer, `k`: no region holds the `D` bytes below the stack pointer, and
`k` holds, and says the same, whatever they hold. -/
structure GhostOk (k k' : Contract isa) (D : Nat) : Prop where
  room : ∀ s, k'.pre s → D ≤ s.sp.toNat
  apart : ∀ s, k'.pre s → ∀ r ∈ s.rd ++ s.wr, ∀ q ∈ stackBelow s.sp D, r.Disjoint q
  pre : ∀ s α, k'.pre s → Stk D s α → k.pre (s.ovm α)
  pub : ∀ s₁ s₂ α₁ α₂, k'.pre s₁ → k'.pre s₂ → k'.pub s₁ s₂ → Stk D s₁ α₁ → Stk D s₂ α₂ →
    k.pub (s₁.ovm α₁) (s₂.ovm α₂)
  sp : ∀ s₁ s₂, k'.pub s₁ s₂ → s₁.sp = s₂.sp
  post : ∀ s u α, k'.pre s → Stk D s α → k.post (s.ovm α) u → k'.post s u
  sat : ∃ s, k'.pre s

/-- The memory of the arguments in memory, at or above the stack pointer. -/
theorem stackArg_ovm {s : State} {α : Ghost} {D i : Nat} (hα : Stk D s α) (hw : s.sp.toNat + 8 * i + 8 ≤ 2 ^ 64) :
    stackArg (s.ovm α) i = stackArg s i := by
  simp only [stackArg, stackArgAddr, Mem.readW]
  refine congrArg (BitVec.setWidth 64) (ov_read fun x hx => Stk.out hα ?_)
  have hx : (x - (s.sp + BitVec.ofNat 64 (8 * i))).toNat < 8 := hx
  bv_omega

theorem abi_args_ovm {ws : List Nat} {f : State → List (BitVec 64)} (h : abi.args ws = some f) {n : Nat} {s : State}
    {D : Nat} {α : Ghost} (hw : abi.wf ws n s) (hα : Stk D s α) : f (s.ovm α) = f s := by
  simp only [VG.RISCV64.abi] at h hw
  by_cases hl : ws.length ≤ argRegs.length
  · rw [ite_eq_left hl] at h; cases h; rfl
  · rw [ite_eq_right hl] at h
    have hw' := hw.2.2.resolve_left hl
    split at h
    · cases h
      exact congrArg _ (List.map_congr_left fun i hi => stackArg_ovm hα (by
        have := List.mem_range.mp hi; omega_using [this, hw']))
    · cases h

theorem abi_len {ws : List Nat} {f : State → List (BitVec 64)} (h : abi.args ws = some f) (s : State) :
    (f s).length = ws.length := by
  simp only [VG.RISCV64.abi] at h
  by_cases hl : ws.length ≤ argRegs.length
  · rw [ite_eq_left hl] at h; cases h
    rw [List.length_map, List.length_take]; exact Nat.min_eq_left hl
  · have : argRegs.length + (ws.length - argRegs.length) = ws.length := Nat.add_sub_cancel' (Nat.le_of_not_le hl)
    rw [ite_eq_right hl] at h
    split at h
    · cases h; rw [List.length_append, List.length_map, List.length_map, List.length_range]; exact this
    · cases h

theorem abi_room {ws : List Nat} {n : Nat} {s : State} (h : abi.wf ws n s) : n ≤ s.sp.toNat := by
  obtain ⟨-, h, -⟩ := h
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact h

theorem abi_wf_mono {ws : List Nat} {n N : Nat} {s s' : State} (h : abi.wf ws N s) (hn : n ≤ N) (hs : s'.sp = s.sp) :
    abi.wf ws n s' := by
  obtain ⟨h16, h, h3⟩ := h
  refine ⟨by rw [hs]; exact h16, ?_, by rw [hs]; exact h3⟩
  cases n with
  | zero => trivial
  | succ n =>
    cases N with
    | zero => exact absurd hn (Nat.not_succ_le_zero _)
    | succ N => rw [hs]; exact Nat.le_trans hn h

/-! ## Lists of slices and tables of functions -/

/-- Each table of `ts` is passed in a parameter for a table that has as many
words as each of those it may be. -/
def tablesFit (ps : List (String × Param)) (ts : List (String × List FnTable)) : Bool :=
  ts.all fun t => match ps.find? (·.1 = t.1) with
    | some (_, .table I) => t.2.all fun T => T.fns.length + T.data.length ≤ I.words
    | _ => false

theorem table_mem {pb : Nat} {m : Mem} {x : String} {I : TableIface} : ∀ {ps : List (String × Param)} {k : Nat}
    {vs : List (BitVec 64)} {y : String}, vs.length = (ps.flatMap fun p => p.2.words pb).length →
      ps.find? (·.1 = x) = some (y, .table I) → Sig.wordIndex ps x = some k →
      Sig.tableRegion pb (vs.getD k 0) I.words ∈ Sig.lists pb m ps vs
  | [], _, _, _, _, h, _ => by cases h
  | (n, p) :: ps, k, vs, y, hl, h, hk => by
    rw [List.flatMap_cons, List.length_append] at hl
    simp only [List.find?_cons, Sig.wordIndex] at h hk
    by_cases hn : n = x
    · simp only [hn, decide_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h hk
      obtain ⟨-, rfl⟩ := h
      subst hk
      cases vs with
      | nil => simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
      | cons v vs => exact .head _
    · simp only [hn, decide_false, ite_false, Option.map_eq_some_iff] at h hk
      obtain ⟨k, hk, rfl⟩ := hk
      cases p with
      | int | array =>
        cases vs with
        | nil => simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        | cons v vs => exact table_mem (vs := vs) (Nat.succ.inj (hl.trans (Nat.add_comm 1 _))) h hk
      | table =>
        cases vs with
        | nil => simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        | cons v vs => exact .tail _ (table_mem (vs := vs) (Nat.succ.inj (hl.trans (Nat.add_comm 1 _))) h hk)
      | slice | slices =>
        rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        have hl : vs.length = _ := Nat.succ.inj (Nat.succ.inj (hl.trans (Nat.add_comm 2 _)))
        first
        | exact table_mem (vs := vs) hl h hk
        | exact .tail _ (List.mem_append_right _ (table_mem (vs := vs) hl h hk))
      | inOutSlice =>
        rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨z, vs⟩⟩⟩
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        · simp only [Param.words, List.length_cons, List.length_nil] at hl; omega_using [hl]
        exact table_mem (vs := vs) (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (hl.trans (Nat.add_comm 3 _))))) h hk

/-- Memories that agree on the function's tables hold the same tables there. -/
theorem tableHeld_congr {pb n : Nat} {m m' : Mem} {p : Addr} {ws : List (BitVec 64)} (hn : ws.length ≤ n)
    (h : ∀ a, (Sig.tableRegion pb p n).Contains a 1 → m a = m' a) : Abi.tableHeld pb m p ws ↔ Abi.tableHeld pb m' p ws := by
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [EntryLocal.readW_ctx (m := m) (m' := m') fun j hj => EntryLocal.byte_ctx (n := n * (pb / 8)) h
    (EntryLocal.off_ofNat rfl) ?_]
  have : (i + 1) * (pb / 8) ≤ n * (pb / 8) := Nat.mul_le_mul_right _ (Nat.le_trans hi hn)
  rw [Nat.add_mul, Nat.mul_comm i] at this
  omega_using [this, hj]

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
  {post : sig.Post abi.ptrBits} {wa : Bool} {stack N : Nat}
  {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- What a state that meets the contract with `N` bytes of stack says of those bytes. -/
theorem ghost_entry (hloc : EntryLocal abi.ptrBits sig pre post leak) (hN : stack ≤ N) {s : State}
    (hs : (sig.contract abi pre post wa N leak).pre s) :
    ∃ f, abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some f ∧
      N ≤ s.sp.toNat ∧ (∀ r ∈ s.rd ++ s.wr, ∀ q ∈ stackBelow s.sp N, r.Disjoint q) ∧
      (f s).length = (sig.words abi.ptrBits).length ∧ Curry.apply (sig.words abi.ptrBits) pre (f s) s.mem ∧
      (∀ α, Stk N s α → EntryLocal.AgreeAll abi.ptrBits s.mem (ov α s.mem) sig.params (f s)) ∧
      (∀ α, Stk N s α → ∀ r ∈ Sig.lists abi.ptrBits s.mem sig.params (f s), ∀ a, r.Contains a 1 → α a = none) ∧
      ∀ α, Stk N s α → f (s.ovm α) = f s ∧ (sig.contract abi pre post wa stack leak).pre (s.ovm α) := by
  simp only [Sig.contract] at hs ⊢
  cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hres, hnw, hpre, hal⟩ := hs
    have hroom := abi_room hwf
    have hlen := (abi_len e s).trans (List.length_map _)
    have hno : ∀ α, Stk N s α → ∀ r ∈ Sig.lists abi.ptrBits s.mem sig.params (f s), ∀ a, r.Contains a 1 → α a = none :=
      fun α hα r hr a ha => hα.none_of hroom (fun q hq x hx hx' => hres q hq (r, false)
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr))) x hx' hx) ha
    have hag : ∀ α, Stk N s α → EntryLocal.AgreeAll abi.ptrBits s.mem (ov α s.mem) sig.params (f s) :=
      fun α hα => ⟨fun b hb a ha => (ov_eq (hα.none_of hroom
        (fun q hq x hx hx' => hres q hq b (List.mem_append_left _ (List.mem_append_left _ hb)) x hx' hx) ha)).symm,
        fun r hr a ha => (ov_eq (hno α hα r hr a ha)).symm⟩
    refine ⟨f, rfl, hroom, fun r hr q hq => ?_, hlen, hpre, hag, hno, fun α hα => ?_⟩
    · have hr' : r ∈ s.rd ++ s.wr := hr
      have hrd' : s.rd = _ := hrd
      have hwr' : s.wr = _ := hwr
      rw [hrd', hwr'] at hr'
      rcases List.mem_append.mp hr' with hr | hr <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr <;>
        exact (hres q hq a (List.mem_filter.mp ha).1).symm
    · have hf := abi_args_ovm e hwf hα
      have hls : Sig.lists abi.ptrBits (s.ovm α).mem sig.params (f s) = Sig.lists abi.ptrBits s.mem sig.params (f s) :=
        (Sig.lists_eq_of_agree abi.ptrBits (hag α hα).2).symm
      refine ⟨hf, ?_⟩
      rw [hf]
      refine ⟨abi_wf_mono hwf hN rfl, ?_, ?_, ?_, fun r hr a ha => ?_, by rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; exact hnw, ?_, hal⟩
      · show (s.ovm α).rd = _
        exact hrd.trans (by rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; rfl)
      · show (s.ovm α).wr = _
        exact hwr.trans (by rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; rfl)
      · rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; exact hpw
      · rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls] at ha
        have hr : r ∈ stackBelow (s.ovm α).sp stack := hr
        rcases Nat.eq_zero_or_pos stack with h0 | h0
        · rw [h0] at hr; cases hr
        rw [stackBelow_pos _ h0, List.mem_singleton] at hr; subst hr
        exact (hres (below s.sp N) (show below s.sp N ∈ stackBelow s.sp N by
          rw [stackBelow_pos _ (by omega_using [h0, hN])]; exact List.mem_singleton_self _) a ha).sub_left
          (below_sub hN (Nat.lt_of_le_of_lt hroom s.sp.isLt))
      · exact hloc.onPre _ _ _ hlen (hag α hα) hpre

/-- The contract with `N` bytes of stack is what `GhostOk` needs, of one with
as many or fewer. -/
theorem ghostOk_abi (hloc : EntryLocal abi.ptrBits sig pre post leak) (hN : stack ≤ N)
    (hsat : ∃ s, (sig.contract abi pre post wa N leak).pre s) :
    GhostOk (sig.contract abi pre post wa stack leak) (sig.contract abi pre post wa N leak) N := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s α hs hα => ?_, fun s₁ s₂ α₁ α₂ h₁ h₂ hp hα₁ hα₂ => ?_,
    fun s₁ s₂ hp => contract_pub hp, fun s u α hs hα hq => ?_, hsat⟩
  · obtain ⟨_, _, h, _⟩ := ghost_entry hloc hN hs; exact h
  · obtain ⟨_, -, -, hd, -⟩ := ghost_entry hloc hN hs; exact hd
  · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := ghost_entry hloc hN hs; exact (h α hα).2
  · obtain ⟨f, e, _, _, hl₁, hp₁, ha₁, hn₁, hf₁⟩ := ghost_entry hloc hN h₁
    obtain ⟨f', e', _, _, hl₂, hp₂, ha₂, -, hf₂⟩ := ghost_entry hloc hN h₂
    rw [e] at e'; cases e'
    have hsp : s₁.sp = s₂.sp := contract_pub hp
    simp only [Sig.contract, e] at hp ⊢
    rw [(hf₁ α₁ hα₁).1, (hf₂ α₂ hα₂).1]
    refine ⟨?_, hp.2.1, fun r hr i hi => ?_⟩
    · cases leak with
      | none => exact hp.1
      | some g =>
        refine ⟨hp.1.1, ?_⟩
        exact (hloc.onLeak g rfl _ _ _ hl₁ (ha₁ α₁ hα₁) hp₁).symm.trans
          (hp.1.2.trans (hloc.onLeak g rfl _ _ _ hl₂ (ha₂ α₂ hα₂) hp₂))
    · have hc : r.Contains (r.base + BitVec.ofNat 64 i) 1 := by
        simp only [Region.Contains]
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
      have h (α : Ghost) (hα : Stk N s₁ α) := hn₁ α hα r (Sig.descs_sub_lists _ _ _ _ r hr) _ hc
      exact (ov_eq (h α₁ hα₁)).trans ((hp.2.2 r hr i hi).trans
        (ov_eq (h α₂ (by unfold Stk; rw [hsp]; exact hα₂))).symm)
  · obtain ⟨f, e, _, _, hl₁, hp₁, ha₁, -, hf₁⟩ := ghost_entry hloc hN hs
    simp only [Sig.contract, e] at hq ⊢
    rw [(hf₁ α hα).1] at hq
    have ha := ha₁ α hα
    exact hloc.onPost _ _ _ _ _ hl₁ ⟨fun b hb a h => (ha.1 b hb a h).symm, fun r hr a h => by
      rw [← Sig.lists_eq_of_agree abi.ptrBits ha.2] at hr; exact (ha.2 r hr a h).symm⟩
      (hloc.onPre _ _ _ hl₁ ha hp₁) hp₁ hq

end

/-- The bytes below the stack pointer are not among the tables' that the function is passed. -/
theorem tables_ovm {sig : Sig} {ts : List (String × List FnTable)} {pb : Nat} {s : State} {α : Ghost}
    {vs : List (BitVec 64)} (hl : vs.length = (sig.words pb).length)
    (hn : ∀ r ∈ Sig.lists pb s.mem sig.params vs, ∀ a, r.Contains a 1 → α a = none)
    (ht : tablesFit sig.params ts = true) : ∀ t ∈ ts, ∀ p, (Sig.wordIndex sig.params t.1).map (fun k => vs.getD k 0) = some p →
      ∀ T ∈ t.2, (Abi.tableHeld pb s.mem p (T.words isa s) ↔ Abi.tableHeld pb (ov α s.mem) p (T.words isa (s.ovm α))) := by
  intro t h p hp T hT
  have h := List.all_eq_true.mp ht t h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
  split at h
  · next y I e =>
    have hT := of_decide_eq_true (List.all_eq_true.mp h T hT)
    refine tableHeld_congr (n := I.words) ?_ fun a ha => (ov_eq (hn _ (table_mem hl e hk) a ha)).symm
    rw [FnTable.words, List.length_append, List.length_map]; exact hT
  · cases h

/-- `ghostOk_abi` of a function that is passed tables of functions. -/
theorem ghostOkT {sig : Sig} {ts : List (String × List FnTable)}
    {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
    {wa : Bool} {stack N : Nat} {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))}
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (hN : stack ≤ N)
    (ht : tablesFit sig.params ts = true) (hsat : ∃ s, (sig.contract (abi.withTables sig ts) pre post wa N leak).pre s) :
    GhostOk (sig.contract (abi.withTables sig ts) pre post wa stack leak)
      (sig.contract (abi.withTables sig ts) pre post wa N leak) N := by
  cases ts with
  | nil => exact ghostOk_abi hloc hN hsat
  | cons t ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    change EntryLocal abi.ptrBits sig pre post leak at hloc
    have hpre : ∀ {n s}, (sig.contract (abi.withTables sig (t :: ts)) pre post wa n leak).pre s →
        (sig.contract abi pre post wa n leak).pre s := by
      intro n s h
      simp only [Sig.contract, Abi.withTables] at h ⊢
      split at h
      · exact h.elim
      · exact ⟨h.1.1, h.2⟩
    have hpub : ∀ {n n' s₁ s₂}, (sig.contract (abi.withTables sig (t :: ts)) pre post wa n leak).pub s₁ s₂ →
        (sig.contract abi pre post wa n' leak).pub s₁ s₂ := by
      intro n n' s₁ s₂ h
      simp only [Sig.contract, Abi.withTables] at h ⊢
      split at h
      · exact h.elim
      · cases leak with
        | none => exact ⟨h.1.1, h.2⟩
        | some g => exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩
    have g := ghostOk_abi hloc hN (hsat.imp fun s h => hpre h)
    refine ⟨fun s hs => g.room s (hpre hs), fun s hs => g.apart s (hpre hs), fun s α hs hα => ?_,
      fun s₁ s₂ α₁ α₂ h₁ h₂ hp hα₁ hα₂ => ?_, fun s₁ s₂ hp => g.sp _ _ (hpub hp),
      fun s u α hs hα hq => g.post s u α (hpre hs) hα hq, hsat⟩
    · have hg := g.pre s α (hpre hs) hα
      obtain ⟨f, e, -, -, hl, -, -, hn, hf⟩ := ghost_entry hloc hN (hpre hs)
      have hT := tables_ovm hl (hn α hα) ht
      simp only [Sig.contract, Abi.withTables, e] at hs hg ⊢
      refine ⟨⟨hg.1, fun u hu => ?_, hs.1.2.2⟩, hg.2⟩
      obtain ⟨p, hp, T, hT', h⟩ := hs.1.2.1 u hu
      exact ⟨p, by rw [(hf α hα).1]; exact hp, T, hT', (hT u hu p hp T hT').mp h⟩
    · have hg := g.pub s₁ s₂ α₁ α₂ (hpre h₁) (hpre h₂) (hpub hp) hα₁ hα₂
      obtain ⟨f, e, -, -, hl₁, -, -, hn₁, hf₁⟩ := ghost_entry hloc hN (hpre h₁)
      obtain ⟨f', e', -, -, hl₂, -, -, hn₂, hf₂⟩ := ghost_entry hloc hN (hpre h₂)
      rw [e] at e'; cases e'
      have hT₁ := tables_ovm hl₁ (hn₁ α₁ hα₁) ht
      have hT₂ := tables_ovm hl₂ (hn₂ α₂ hα₂) ht
      have hP : (∀ x ∈ (t :: ts).flatMap (fun t => t.2.flatMap (·.fns)), isa.fnAddr s₁ x = isa.fnAddr s₂ x) ∧
        ∀ u ∈ t :: ts, ∀ p₁ p₂, (Sig.wordIndex sig.params u.1).map (fun k => (f s₁).getD k 0) = some p₁ →
          (Sig.wordIndex sig.params u.1).map (fun k => (f s₂).getD k 0) = some p₂ →
          ∀ T ∈ u.2, (Abi.tableHeld abi.ptrBits s₁.mem p₁ (T.words isa s₁) ↔ Abi.tableHeld abi.ptrBits s₂.mem p₂ (T.words isa s₂)) := by
        simp only [Sig.contract, Abi.withTables, e] at hp
        cases leak with
        | none => exact ⟨fun x hx => hp.1.2.1 x hx, fun u hu => hp.1.2.2 u hu⟩
        | some g => exact ⟨fun x hx => hp.1.1.2.1 x hx, fun u hu => hp.1.1.2.2 u hu⟩
      have hP' : (∀ x ∈ (t :: ts).flatMap (fun t => t.2.flatMap (·.fns)), isa.fnAddr s₁ x = isa.fnAddr s₂ x) ∧
        ∀ u ∈ t :: ts, ∀ p₁ p₂, (Sig.wordIndex sig.params u.1).map (fun k => (f s₁).getD k 0) = some p₁ →
          (Sig.wordIndex sig.params u.1).map (fun k => (f s₂).getD k 0) = some p₂ →
          ∀ T ∈ u.2, (Abi.tableHeld abi.ptrBits (ov α₁ s₁.mem) p₁ (T.words isa s₁) ↔
            Abi.tableHeld abi.ptrBits (ov α₂ s₂.mem) p₂ (T.words isa s₂)) :=
        ⟨hP.1, fun t ht p₁ p₂ h₁ h₂ T hT => (hT₁ t ht p₁ h₁ T hT).symm.trans
          ((hP.2 t ht p₁ p₂ h₁ h₂ T hT).trans (hT₂ t ht p₂ h₂ T hT))⟩
      simp only [Sig.contract, Abi.withTables, e, (hf₁ α₁ hα₁).1, (hf₂ α₂ hα₂).1] at hg ⊢
      cases leak with
      | none => exact ⟨⟨hg.1, hP'⟩, hg.2⟩
      | some g => exact ⟨⟨⟨hg.1.1, hP'⟩, hg.1.2⟩, hg.2⟩

/-! ## The state the code runs from -/

/-- How far below the caller's stack pointer `framedArgs k` runs its code. -/
abbrev argDrop (k : Nat) : Nat := argBytes k + 16

theorem argBytes_ge (k : Nat) : 8 * k ≤ argBytes k ∧ argBytes k % 16 = 0 ∧ argBytes k ≤ 8 * k + 8 := by
  unfold argBytes; omega_using []

/-- The first `i` of the copies of `s`'s arguments, `d` bytes below them. -/
def argCopy (d i : Nat) (s : State) : Ghost := fun x =>
  if (x - (s.sp - BitVec.ofNat 64 d)).toNat < 8 * i then some (s.mem (x + BitVec.ofNat 64 d)) else none

/-- `t` with its stack pointer, and its argument area of `k` arguments, `d`
bytes lower, and the values the copies leave in `t1` and `t0` and the frame
pointer `f`. -/
def moved (d k : Nat) (g f : BitVec 64) (t : State) : State :=
  { t with
    sp := t.sp - BitVec.ofNat 64 d
    gpr := fun r => if r = .t1 then g else if r = .t0 then t.sp - BitVec.ofNat 64 d else
      if r = .s0 then f else t.gpr r
    rd := t.rd.dropLast ++ [⟨t.sp - BitVec.ofNat 64 d, 8 * k⟩] }

/-- The state `framedArgs k` runs its code from, called from `s`. -/
def argState (k : Nat) (s : State) : State :=
  moved (argDrop k) k (stackArg s (k - 1)) s.sp (s.ovm (argCopy (argDrop k) k s))

theorem sub_lt_iff {x p : Addr} {n : Nat} (h : p.toNat + n ≤ 2 ^ 64) :
    (x - p).toNat < n ↔ p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + n := by
  have := x.isLt
  have := p.isLt
  rw [BitVec.toNat_sub]
  rcases Nat.lt_or_ge x.toNat p.toNat with h' | h'
  · rw [Nat.mod_eq_of_lt (by omega_using [h'])]; omega_using [h', h]
  · rw [show 2 ^ 64 - p.toNat + x.toNat = x.toNat - p.toNat + 2 ^ 64 by omega_using [h', p.isLt], Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega_using [x.isLt])]
    omega_using [h']

theorem argCopy_stk {d i N : Nat} {s : State} (hi : 8 * i ≤ d) (hN : d ≤ N) (hs : N ≤ s.sp.toNat) :
    Stk N s (argCopy d i s) := by
  intro x hx
  have h : (x - (s.sp - BitVec.ofNat 64 d)).toNat < 8 * i :=
    Decidable.byContradiction fun h => hx (ite_eq_right h)
  have hlt := s.sp.isLt
  have hp : (s.sp - BitVec.ofNat 64 d).toNat = s.sp.toNat - d := toNat_sub_ofNat' (Nat.le_trans hN hs)
  rw [sub_lt_iff (by omega_using [hp, hlt, hi, hN, hs]), hp] at h
  exact ⟨Nat.le_trans (Nat.sub_le_sub_left hN _) h.1, by omega_using [h, hi, hN, hs]⟩

/-! ## The contract, from the caller's state to the code's -/

section
variable {sig : Sig} {ts : List (String × List FnTable)} {wa : Bool} {n d k : Nat} {g f : BitVec 64}

theorem moved_args {ws : List Nat} {v : State → List (BitVec 64)} (h : abi.args ws = some v) (hk : k = ws.length - 8)
    {t : State} (ha : ∀ i < k, stackArg (moved d k g f t) i = stackArg t i) : v (moved d k g f t) = v t := by
  have hg : ∀ m, (argRegs.take m).map (moved d k g f t).gpr = (argRegs.take m).map t.gpr := fun m =>
    List.map_congr_left fun q hq => by
      have hq := List.mem_of_mem_take hq
      have h₁ : q ≠ .t1 := by rintro rfl; exact absurd hq (by decide)
      have h₂ : q ≠ .t0 := by rintro rfl; exact absurd hq (by decide)
      have h₃ : q ≠ .s0 := by rintro rfl; exact absurd hq (by decide)
      simp only [moved, h₁, h₂, h₃, ite_false]
  have hs : (List.range (ws.length - argRegs.length)).map (stackArg (moved d k g f t)) =
      (List.range (ws.length - argRegs.length)).map (stackArg t) :=
    List.map_congr_left fun i hi => ha i (by rw [hk]; exact List.mem_range.mp hi)
  have hg' : argRegs.map (moved d k g f t).gpr = argRegs.map t.gpr := hg 8
  simp only [abi] at h
  split at h
  · cases h; exact hg _
  · split at h
    · cases h; exact congr (congrArg HAppend.hAppend hg') hs
    · cases h

/-- The calling convention's facts about a signature with `k` words on the stack. -/
theorem stk_facts {ws : List Nat} (hk : k = ws.length - 8) (h0 : 0 < k) :
    ¬ ws.length ≤ argRegs.length ∧ ws.length - argRegs.length = k ∧
    (∀ s, abi.argArea ws s = [(⟨s.sp, 8 * k⟩, false)]) ∧
    ∀ m s, abi.wf ws m s ↔ s.sp.toNat % 16 = 0 ∧ (m = 0 ∨ m ≤ s.sp.toNat) ∧ s.sp.toNat + 8 * k ≤ 2 ^ 64 := by
  have hle : ¬ ws.length ≤ argRegs.length := by rw [show argRegs.length = 8 from rfl]; omega_using [hk, h0]
  have hl : ws.length - argRegs.length = k := by rw [show argRegs.length = 8 from rfl]; exact hk.symm
  have h0' : k ≠ 0 := by omega_using [h0]
  refine ⟨hle, hl, fun s => ?_, fun m s => ?_⟩
  · simp only [abi, hl, h0', ite_false, stackArgAddr, Nat.mul_zero, BitVec.add_zero]
  · simp only [abi, hl, or_iff_right hle]
    cases m with
    | zero => simp only [true_or, true_and]
    | succ m => simp only [Nat.succ_ne_zero, false_or]

/-- The precondition with `d` more bytes of stack gives it `d` bytes lower. -/
theorem moved_pre₀ {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k)
    (hd : 8 * k ≤ d) (hd16 : d % 16 = 0) {t : State} (ha : ∀ i < k, stackArg (moved d k g f t) i = stackArg t i)
    (h : (sig.contract abi pre post wa (n + d) leak).pre t) : (sig.contract abi pre post wa n leak).pre (moved d k g f t) := by
  have hk' : k = ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length - 8 := by rw [List.length_map]; exact hk
  obtain ⟨-, -, harea, hwf⟩ := stk_facts hk' h0
  simp only [Sig.contract] at h ⊢
  cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
  | none => rw [e] at h; exact h.elim
  | some v =>
    simp only [e] at h ⊢
    rw [moved_args e hk' ha]
    rw [harea, hwf] at h
    rw [harea, hwf]
    simp only [List.map_cons, List.map_nil, Bool.false_and, List.filter_append, List.map_append, List.filter_cons,
      List.filter_nil, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil] at h ⊢
    generalize hB : Sig.bufs sig.params (v t) ++
      (Sig.lists abi.ptrBits (abi.mem t) sig.params (v t)).map (fun r => (r, false)) = B at h
    have hB' : Sig.bufs sig.params (v t) ++
      (Sig.lists abi.ptrBits (abi.mem (moved d k g f t)) sig.params (v t)).map (fun r => (r, false)) = B := hB
    rw [hB']
    obtain ⟨⟨h16, hr, hnw⟩, hrd, hwr, hpw, hres, hnb, hpr⟩ := h
    have hroom : n + d ≤ t.sp.toNat := hr.resolve_left (by omega_using [hd, h0])
    have hlt := t.sp.isLt
    have hsp : (moved d k g f t).sp.toNat = t.sp.toNat - d := toNat_sub_ofNat' (by omega_using [hroom])
    have hres' : ∀ a ∈ B, (below t.sp (n + d)).Disjoint a.1 := fun a ha =>
      hres _ (by show _ ∈ stackBelow _ _; rw [stackBelow_pos _ (by omega_using [hd, h0])]; exact List.mem_singleton_self _) a
        (List.mem_append_left _ ha)
    have hC : Region.Sub ⟨(moved d k g f t).sp, 8 * k⟩ (below t.sp (n + d)) := fun x hx => by
      simp only [Region.Contains, moved] at hx ⊢
      bv_omega
    refine ⟨⟨?_, ?_, by omega_using [hsp, hd, hroom, hnw]⟩, ?_, hwr, ?_, ?_, hnb, hpr⟩
    · rw [hsp]; omega_using [h16, hd16, hroom]
    · rw [hsp]; exact .inr (by omega_using [hroom])
    · show (moved d k g f t).rd = _
      have hrd' : t.rd = _ := hrd
      simp only [moved]
      rw [hrd', List.dropLast_concat]
      rfl
    · obtain ⟨p₁, -, -⟩ := List.pairwise_append.mp hpw
      refine List.pairwise_append.mpr ⟨p₁, List.pairwise_singleton _ _, fun a ha b hb _ => ?_⟩
      rw [List.mem_singleton.mp hb]
      exact ((hres' a ha).sub_left hC).symm
    · intro r hr a ha
      have hr : r ∈ stackBelow (t.sp - BitVec.ofNat 64 d) n := hr
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · cases hr
      rw [stackBelow_pos _ hn, List.mem_singleton] at hr
      subst hr
      rcases List.mem_append.mp ha with ha | ha
      · exact (hres' a ha).sub_left (below_below t.sp d n)
      · rw [List.mem_singleton.mp ha]
        intro x hx hx'
        simp only [Region.Contains, moved] at hx hx'
        bv_omega

/-- `moved_pre₀`, for a function that is passed the tables of functions `ts`. -/
theorem moved_pre {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
    {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))} (hk : k = (sig.words abi.ptrBits).length - 8)
    (h0 : 0 < k) (hd : 8 * k ≤ d) (hd16 : d % 16 = 0) {t : State} (ha : ∀ i < k, stackArg (moved d k g f t) i = stackArg t i)
    (h : (sig.contract (abi.withTables sig ts) pre post wa (n + d) leak).pre t) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).pre (moved d k g f t) := by
  cases ts with
  | nil => exact moved_pre₀ hk h0 hd hd16 ha h
  | cons T ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    have h' : (sig.contract abi pre post wa (n + d) leak).pre t := by
      simp only [Sig.contract, Abi.withTables] at h ⊢
      split at h
      · exact h.elim
      · exact ⟨h.1.1, h.2⟩
    have h' := moved_pre₀ (g := g) (f := f) hk h0 hd hd16 ha h'
    simp only [Sig.contract, Abi.withTables] at h h' ⊢
    cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
    | none => rw [e] at h; exact h.elim
    | some v =>
      simp only [e] at h h' ⊢
      refine ⟨⟨h'.1, ?_, h.1.2.2⟩, h'.2⟩
      rw [moved_args e (by rw [List.length_map]; exact hk) ha]
      exact h.1.2.1

/-- The postcondition reads the arguments and the memory, which are the same `d` bytes lower. -/
theorem moved_post {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
    {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))} (hk : k = (sig.words abi.ptrBits).length - 8)
    {t u : State} (ha : ∀ i < k, stackArg (moved d k g f t) i = stackArg t i)
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).post (moved d k g f t) u) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).post t u := by
  cases ts <;>
  · change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    simp only [Sig.contract, Abi.withTables] at h ⊢
    cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
    | none => rw [e] at h; exact h.elim
    | some v =>
      simp only [e] at h ⊢
      rw [moved_args e (by rw [List.length_map]; exact hk) ha] at h
      exact h

/-- So are the public data. -/
theorem moved_pub {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
    {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))} (hk : k = (sig.words abi.ptrBits).length - 8)
    {g' f' : BitVec 64} {t₁ t₂ : State} (h₁ : ∀ i < k, stackArg (moved d k g f t₁) i = stackArg t₁ i)
    (h₂ : ∀ i < k, stackArg (moved d k g' f' t₂) i = stackArg t₂ i)
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pub t₁ t₂) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).pub (moved d k g f t₁) (moved d k g' f' t₂) := by
  have hp : ∀ {a b : State}, abi.pub a b → abi.pub (moved d k g f a) (moved d k g' f' b) := fun h => by
    show _ - _ = _ - _; rw [show _ = _ from h]
  cases ts <;>
  · change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    simp only [Sig.contract, Abi.withTables] at h ⊢
    cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
    | none => rw [e] at h; exact h.elim
    | some v =>
      simp only [e] at h ⊢
      rw [moved_args e (by rw [List.length_map]; exact hk) h₁, moved_args e (by rw [List.length_map]; exact hk) h₂]
      cases leak with
      | none => first | exact ⟨hp h.1, h.2⟩ | exact ⟨⟨hp h.1.1, h.1.2⟩, h.2⟩
      | some l => first | exact ⟨⟨hp h.1.1, h.1.2⟩, h.2⟩ | exact ⟨⟨⟨hp h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩

end

/-! ## The run -/

/-- The state after `i` of the copies, from `σ`, the state `addSp t0 0` leaves. -/
def copied (d i : Nat) (s σ : State) : State :=
  { σ with
    gpr := fun r => if r = .t1 ∧ 0 < i then stackArg s (i - 1) else σ.gpr r
    mem := ov (argCopy d i s) s.mem }

/-- The addresses the copies access. -/
def copyLeak (p : BitVec 64) (d : Nat) : Nat → List Leak
  | 0 => []
  | i + 1 => copyLeak p d i ++ [.addr (p + BitVec.ofNat 64 (8 * i)), .addr (p - BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * i))]

theorem ov_copy_step {d i : Nat} {s : State} (hd : 8 * (i + 1) ≤ d) (hs : d ≤ s.sp.toNat) :
    (ov (argCopy d i s) s.mem).write (s.sp - BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * i)) 8 (s.mem.read (s.sp + BitVec.ofNat 64 (8 * i)) 8) =
      ov (argCopy d (i + 1) s) s.mem := by
  have hlt := s.sp.isLt
  obtain ⟨p, hp⟩ : ∃ p, p = s.sp - BitVec.ofNat 64 d := ⟨_, rfl⟩
  have hpn : p.toNat = s.sp.toNat - d := by rw [hp]; exact toNat_sub_ofNat' hs
  have hqn : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * i) (by omega_using [hd, hs, hlt]),
      Nat.mod_eq_of_lt (by omega_using [hd, hs, hlt, hpn])]
  rw [← hp]
  funext x
  have h₁ := sub_lt_iff (x := x) (p := p + BitVec.ofNat 64 (8 * i)) (n := 8) (by omega_using [hd, hs, hlt, hpn, hqn])
  have h₂ := sub_lt_iff (x := x) (p := p) (n := 8 * i) (by omega_using [hd, hs, hlt, hpn])
  have h₃ := sub_lt_iff (x := x) (p := p) (n := 8 * (i + 1)) (by omega_using [hd, hs, hlt, hpn])
  simp only [Mem.write, ov, argCopy, ← hp]
  by_cases c₁ : (x - (p + BitVec.ofNat 64 (8 * i))).toNat < 8
  · have c₃ : (x - p).toNat < 8 * (i + 1) := h₃.mpr (by have := h₁.mp c₁; omega_using [this, hqn])
    simp only [c₁, c₃, ite_true, Option.getD_some]
    rw [Mem.extractLsb'_read _ _ c₁, hp]
    generalize BitVec.ofNat 64 (8 * i) = e
    generalize BitVec.ofNat 64 d = d
    exact congrArg s.mem (by bv_omega_using [])
  · by_cases c₂ : (x - p).toNat < 8 * i
    · have c₃ : (x - p).toNat < 8 * (i + 1) := by omega_using [c₂]
      simp only [c₁, c₂, c₃, ite_true, ite_false]
    · have c₃ : ¬ (x - p).toNat < 8 * (i + 1) := fun c₃ => by
        have h₃ := h₃.mp c₃
        have h₁ := mt h₁.mpr c₁
        have h₂ := mt h₂.mpr c₂
        omega_using [h₁, h₂, h₃, hqn]
      simp only [c₁, c₂, c₃, ite_false]

theorem writeW_readW (m m' : Mem) (p a : Addr) : m.writeW p (m'.readW a 64) = m.write p 8 (m'.read a 8) := by
  show m.write p 8 (((m'.read a 8).setWidth 64).setWidth 64) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem copy_run {b k : Nat} {s σ : State} (hb : 8 * k ≤ b ∧ b % 16 = 0 ∧ b ≤ 8 * k + 8) (hk : k < 120)
    (hs : b + 16 ≤ s.sp.toNat) (h16 : s.sp.toNat % 16 = 0)
    (hw : s.sp.toNat + 8 * k ≤ 2 ^ 64) (hsp : σ.sp = s.sp - BitVec.ofNat 64 (b + 16)) (ht0 : σ.gpr .t0 = σ.sp)
    (hm : σ.mem = s.mem) (hrd : (⟨s.sp, 8 * k⟩ : Region) ∈ σ.rd)
    (hwr : (⟨s.sp - BitVec.ofNat 64 (b + 16), b⟩ : Region) ∈ σ.wr) :
    ∀ i ≤ k, execBlock isa (copyArgs b i) σ = some (copied (b + 16) i s σ, copyLeak s.sp (b + 16) i)
  | 0, _ => by
    have : copied (b + 16) 0 s σ = σ := by
      have h : argCopy (b + 16) 0 s = fun _ => none := funext fun x => ite_eq_right (Nat.not_lt_zero _)
      simp only [copied, h, ov_none, Nat.lt_irrefl, and_false, ite_false, ← hm]
    rw [this]; rfl
  | i + 1, hi => by
    have hlt := s.sp.isLt
    rw [copyArgs, execBlock_append, copy_run hb hk hs h16 hw hsp ht0 hm hrd hwr i (Nat.le_of_succ_le hi), Option.bind_some]
    obtain ⟨c, hc⟩ : ∃ c, c = copied (b + 16) i s σ := ⟨_, rfl⟩
    rw [← hc]
    have hct0 : c.gpr .t0 = s.sp - BitVec.ofNat 64 (b + 16) := by
      rw [hc]; simp only [copied, show (Reg.t0 = .t1) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩,
        false_and, ite_false, ht0, hsp]
    have hcmem : c.mem = ov (argCopy (b + 16) i s) s.mem := by rw [hc]; rfl
    have hcrd : c.rd = σ.rd := by rw [hc]; rfl
    have hcwr : c.wr = σ.wr := by rw [hc]; rfl
    have hal : (s.sp - BitVec.ofNat 64 (b + 16)).toNat % 8 = 0 := by
      rw [toNat_sub_ofNat' hs]; omega_using [h16, hb]
    have ha : s.sp - BitVec.ofNat 64 (b + 16) + BitVec.ofNat 64 (b + 16 + 8 * i) = s.sp + BitVec.ofNat 64 (8 * i) := by
      rw [BitVec.ofNat_add (b + 16), ← BitVec.add_assoc, BitVec.sub_add_cancel]
    have hin : InRegions (c.rd ++ c.wr) (s.sp + BitVec.ofNat 64 (8 * i)) 8 :=
      ⟨_, List.mem_append_left _ (hcrd ▸ hrd), Offset.contains_base _ (by omega_using [hi]) (by omega_using [hk, hi])⟩
    have hin' : InRegions c.wr (s.sp - BitVec.ofNat 64 (b + 16) + BitVec.ofNat 64 (8 * i)) 8 :=
      ⟨_, hcwr ▸ hwr, Offset.contains_base _ (by omega_using [hi, hb]) (by omega_using [hb, hk, hi])⟩
    have hl := exec_load_d (s := c) (t := .t1) (n := .t0) (off := b + 16 + 8 * i) (by omega_using [hb, hk, hi])
      (by rw [hct0]; exact Spill.al8 hal (by omega_using [hb])) (by rw [hct0, ha]; exact hin)
    rw [hct0, ha] at hl
    obtain ⟨v, hv⟩ : ∃ v, v = c.mem.readW (s.sp + BitVec.ofNat 64 (8 * i)) 64 := ⟨_, rfl⟩
    rw [← hv] at hl
    have hs' := exec_store_d (s := c.write .t1 v) (t := .t1) (n := .t0) (off := 8 * i) (by omega_using [hk, hi])
      (by simp only [State.write, reduceCtorEq, ↓reduceIte, hct0]; exact Spill.al8 hal (by omega_using []))
      (by simp only [State.write, reduceCtorEq, ↓reduceIte, hct0]; exact hin')
    have hrdv : (ov (argCopy (b + 16) i s) s.mem).read (s.sp + BitVec.ofNat 64 (8 * i)) 8 =
        s.mem.read (s.sp + BitVec.ofNat 64 (8 * i)) 8 :=
      ov_read fun x hx => ite_eq_right (by
        have ha : (s.sp + BitVec.ofNat 64 (8 * i)).toNat = s.sp.toNat + 8 * i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hw, hi]
        have hp : (s.sp - BitVec.ofNat 64 (b + 16)).toNat = s.sp.toNat - (b + 16) := toNat_sub_ofNat' hs
        rw [sub_lt_iff (by omega_using [ha, hw, hi])] at hx
        rw [sub_lt_iff (by omega_using [hp, hw, hi])]
        omega_using [ha, hp, hx, hs])
    have hv' : v = stackArg s i := by
      rw [hv, hcmem]; simp only [stackArg, stackArgAddr, Mem.readW]; rw [hrdv]
    have hmem : (c.write .t1 v).mem.writeW ((c.write .t1 v).gpr .t0 + BitVec.ofNat 64 (8 * i)) ((c.write .t1 v).gpr .t1) =
        ov (argCopy (b + 16) (i + 1) s) s.mem := by
      simp only [State.write, reduceCtorEq, ↓reduceIte, hct0, hv, hcmem]
      rw [writeW_readW, hrdv]
      exact ov_copy_step (by omega_using [hi, hb]) hs
    simp only [copyArg, execBlock, isa, hl, hs', Option.map_some, addrs, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    simp only [State.write, reduceCtorEq, ↓reduceIte, hct0, ha] at hmem ⊢
    rw [copyLeak, hmem]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    rw [hc]
    simp only [copied, Nat.succ_pos, and_true, Nat.add_sub_cancel, hv']
    congr 1
    funext r
    by_cases h : r = .t1 <;> simp only [h, ite_true, ite_false, true_and, false_and]

/-- The state the frame of the copies closes in, when its code ends in `u`. -/
def argClosed (k : Nat) (s u : State) : State :=
  { u with
    sp := s.sp - 16, rd := s.rd, wr := s.wr
    mem := lose u.mem (s.sp - BitVec.ofNat 64 (argDrop k)) (argBytes k) u.unknowns
    unknowns := fun n => u.unknowns (n + argBytes k / 4) }

/-- A run of `c` from `argState k s` is a run of `framedArgs k c` from `s`. -/
theorem framedArgs_run {c : Prog isa} {k : Nat} {s u : State} {t : List Leak} (h0 : 0 < k) (hk : k < 120)
    (hsp : argDrop k ≤ s.sp.toNat) (h16 : s.sp.toNat % 16 = 0) (hw : s.sp.toNat + 8 * k ≤ 2 ^ 64)
    (hrd : s.rd.getLast? = some ⟨s.sp, 8 * k⟩)
    (hd : ∀ r ∈ s.rd ++ s.wr, (record s).Disjoint r) (he : Exec isa c (argState k s) t u) :
    ∃ m, Exec isa (framedArgs k c) s
        ((addrs (.pushRa .s0) s).map .addr ++ (copyLeak s.sp (argDrop k) k ++ t) ++
          (addrs (.popRa .s0) (argClosed k s u)).map .addr) (framedEnd s (argClosed k s u) m) ∧
      ∀ x, m x = if (record s).Contains x 1 then
        lose (withRecord s) (s.sp - 16) 16 (argClosed k s u).unknowns x else (argClosed k s u).mem x := by
  have hb := argBytes_ge k
  have hsp' : argBytes k + 16 ≤ s.sp.toNat := hsp
  have h16' : (inner s).sp.toNat = s.sp.toNat - 16 := toNat_sub16 (by omega_using [hsp'])
  have hD : (inner s).sp - BitVec.ofNat 64 (argBytes k) = s.sp - BitVec.ofNat 64 (argDrop k) := by
    show s.sp - 16 - _ = _
    rw [argDrop, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (argBytes k) = b
    bv_omega
  have hmem : (⟨s.sp, 8 * k⟩ : Region) ∈ s.rd := List.mem_of_getLast? hrd
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : State, σ = { inner s with
      sp := s.sp - BitVec.ofNat 64 (argDrop k), wr := ⟨s.sp - BitVec.ofNat 64 (argDrop k), argBytes k⟩ :: s.wr } :=
    ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : State, σ = σ₀.write .t0 (σ₀.sp + BitVec.ofNat 64 0) := ⟨_, rfl⟩
  have hbytes : 0 < argBytes k ∧ argBytes k ≤ frameMax ∧ argBytes k % 16 = 0 := by
    refine ⟨by omega_using [hb, h0], ?_, hb.2.1⟩
    rw [frameMax]; omega_using [hb, hk]
  have hpush : isa.push (.alloc (argBytes k)) (inner s) = some σ₀ := by
    refine (ite_eq_left ⟨hbytes.1, hbytes.2.1, hbytes.2.2, by rw [h16']; omega_using [hsp']⟩).trans ?_
    rw [hσ₀]; simp only [hD]; rfl
  have hcopy := copy_run hb hk hsp' h16 hw (σ := σ) (by rw [hσ, hσ₀]; rfl)
    (by rw [hσ]; simp only [State.write, ite_true, BitVec.add_zero])
    (by rw [hσ, hσ₀]; rfl) (by rw [hσ, hσ₀]; exact hmem) (by rw [hσ, hσ₀]; exact List.mem_cons_self ..) k (Nat.le_refl _)
  have hblk : Exec isa (.block (.addSp .t0 0 :: copyArgs (argBytes k) k)) σ₀ (copyLeak s.sp (argDrop k) k)
      (copied (argDrop k) k s σ) := by
    refine .block ?_
    simp only [execBlock, isa, exec_addSp (show 0 < 2048 by decide), ← hσ]
    rw [hcopy]
    rfl
  have hst : copied (argDrop k) k s σ =
      (argState k s).withRegions s.rd (⟨s.sp - BitVec.ofNat 64 (argDrop k), argBytes k⟩ :: s.wr) := by
    rw [hσ, hσ₀]
    simp only [copied, argState, moved, State.withRegions, State.ovm, inner, State.write, h0, and_true, BitVec.add_zero]
  have hwid := Exec.widen he (rd := s.rd) (wr := ⟨s.sp - BitVec.ofNat 64 (argDrop k), argBytes k⟩ :: s.wr) ?_
    (Covers.of_mem fun r hr => List.mem_cons_of_mem _ hr)
  · rw [← hst] at hwid
    obtain ⟨-, -, hs⟩ := Exec.rdwr he
    have hs' : u.sp = s.sp - BitVec.ofNat 64 (argDrop k) := hs
    have hback : s.sp - BitVec.ofNat 64 (argDrop k) + BitVec.ofNat 64 (argBytes k) = s.sp - 16 := by
      rw [← hD, BitVec.sub_add_cancel]; rfl
    have hσsp : σ.sp = s.sp - BitVec.ofNat 64 (argDrop k) := by rw [hσ, hσ₀]; rfl
    have hσwr : σ.wr = ⟨s.sp - BitVec.ofNat 64 (argDrop k), argBytes k⟩ :: s.wr := by rw [hσ, hσ₀]; rfl
    have hpop : isa.pop (.free (argBytes k)) σ₀
        (u.withRegions s.rd (⟨s.sp - BitVec.ofNat 64 (argDrop k), argBytes k⟩ :: s.wr)) = some (argClosed k s u) := by
      refine (ite_eq_left ⟨hbytes.1, hbytes.2.1, hbytes.2.2, by rw [hσ₀]; exact hs', by rw [hσ₀]; rfl, by rw [hσ₀]; rfl⟩).trans ?_
      simp only [State.withRegions, hs', hback, List.tail_cons]; rfl
    have hin : Exec isa (.frame (.alloc (argBytes k))
          (.seq (.block (.addSp .t0 0 :: copyArgs (argBytes k) k)) c) (.free (argBytes k)))
        (inner s) (copyLeak s.sp (argDrop k) k ++ t) (argClosed k s u) := by
      have := Exec.frame hpush (Exec.seq hblk hwid) hpop
      simpa only [isa, addrs, List.map_nil, List.nil_append, List.append_nil] using this
    obtain ⟨m, e, hm⟩ := framed_run (by omega_using [hsp']) hd hin
    exact ⟨m, e, hm⟩
  · intro a n hin
    obtain ⟨r, hr, hc⟩ := hin
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp (show r ∈ s.rd.dropLast ++ [_] from hr) with hr | hr
      · exact ⟨r, List.mem_append_left _ (List.dropLast_subset _ hr), hc⟩
      · rw [List.mem_singleton.mp hr] at hc
        exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), Nat.le_trans hc hb.1⟩
    · exact ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hc⟩

/-! ## The function is verified -/

theorem sub_sub_add (x p d : Addr) : x + d - p = x - (p - d) := by bv_omega

theorem sub_add_add_add (p d e f : Addr) : p - d + e + f + d = p + e + f := by bv_omega

theorem argState_arg {k : Nat} {s : State} (hw : s.sp.toNat + 8 * k ≤ 2 ^ 64) {i : Nat}
    (hi : i < k) : stackArg (argState k s) i = stackArg s i := by
  have hlt := s.sp.isLt
  obtain ⟨p, hp⟩ : ∃ p, p = s.sp - BitVec.ofNat 64 (argDrop k) := ⟨_, rfl⟩
  have hm : (argState k s).mem = ov (argCopy (argDrop k) k s) s.mem := rfl
  have hq : (argState k s).sp = p := hp.symm
  simp only [stackArg, stackArgAddr, Mem.readW, hm, hq]
  refine congrArg (BitVec.setWidth 64) (Mem.read_eq_of_bytes fun j hj => ?_)
  rw [Mem.extractLsb'_read _ _ hj]
  have h : (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j - p).toNat = 8 * i + j := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_using [hi, hj, hw])
  simp only [ov, argCopy, ← hp, h, show 8 * i + j < 8 * k by omega_using [hi, hj], ite_true, Option.getD_some]
  rw [hp, sub_add_add_add]

section
variable {sig : Sig} {ts : List (String × List FnTable)} {wa : Bool} {n k : Nat}
  {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
  {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))}

/-- The arguments a function has on the stack are all public words. -/
def stackPub (sig : Sig) : Bool :=
  (List.range ((sig.words 64).length - 8)).all fun i =>
    (sig.params.flatMap (·.2.pubs)).getD (8 + i) false && ((sig.words 64).map (·.bits 64)).getD (8 + i) 64 == 64

/-- The facts of a contract of `k` arguments on the stack that `framedArgs` needs. -/
theorem argPre (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) {s : State}
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s) :
    n ≤ s.sp.toNat ∧ s.sp.toNat % 16 = 0 ∧ s.sp.toNat + 8 * k ≤ 2 ^ 64 ∧ s.rd.getLast? = some ⟨s.sp, 8 * k⟩ := by
  have hk' : k = ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length - 8 := by rw [List.length_map]; exact hk
  obtain ⟨-, -, harea, hwf⟩ := stk_facts hk' h0
  have key : ∀ {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
      {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}, (sig.contract abi pre post wa n leak).pre s →
      n ≤ s.sp.toNat ∧ s.sp.toNat % 16 = 0 ∧ s.sp.toNat + 8 * k ≤ 2 ^ 64 ∧ s.rd.getLast? = some ⟨s.sp, 8 * k⟩ := by
    intro pre post leak h
    simp only [Sig.contract] at h
    split at h
    · exact h.elim
    · obtain ⟨hw, hrd, -⟩ := h
      have hroom := abi_room hw
      rw [hwf] at hw
      refine ⟨hroom, hw.1, hw.2.2, ?_⟩
      have hrd' : s.rd = _ := hrd
      rw [hrd', harea]
      simp only [List.map_cons, List.map_nil, Bool.false_and,
        List.filter_append, List.map_append, List.filter_cons, List.filter_nil, Bool.not_false, ite_true,
        List.getLast?_append, List.getLast?_singleton, Option.some_or]
  cases ts with
  | nil => exact key h
  | cons T ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    refine key (pre := pre) (post := post) (leak := leak) ?_
    simp only [Sig.contract, Abi.withTables] at h ⊢
    split at h
    · exact h.elim
    · exact ⟨h.1.1, h.2⟩

/-- Runs that agree on what is public have the same arguments on the stack. -/
theorem argPub (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hs : stackPub sig = true) {s₁ s₂ : State}
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pub s₁ s₂) {i : Nat} (hi : i < k) :
    stackArg s₁ i = stackArg s₂ i := by
  have hk' : k = ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length - 8 := by rw [List.length_map]; exact hk
  obtain ⟨hle, -, -, -⟩ := stk_facts hk' h0
  have hsi := List.all_eq_true.mp hs i (List.mem_range.mpr (hk ▸ hi))
  simp only [Bool.and_eq_true, beq_iff_eq] at hsi
  have hv : ∀ {v}, abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some v → ∀ s,
      (v s).getD (8 + i) 0 = stackArg s i := by
    intro v hv s
    have hlen : (argRegs.map s.gpr).length = 8 := rfl
    have hr : (argRegs.map s.gpr ++ (List.range (((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length -
        argRegs.length)).map (stackArg s)).getD (8 + i) 0 = stackArg s i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _), hlen,
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range (by rw [show argRegs.length = 8 from rfl, ← hk']; exact hi)]
      rfl
    simp only [abi] at hv hle hr
    rw [ite_eq_right hle] at hv
    split at hv
    · cases hv; exact hr
    · cases hv
  have key : ∀ {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
      {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}, (sig.contract abi pre post wa n leak).pub s₁ s₂ →
      stackArg s₁ i = stackArg s₂ i := by
    intro pre post leak h
    simp only [Sig.contract] at h
    split at h
    · exact h.elim
    · next v e =>
      have := h.2.1 (8 + i) hsi.1
      rw [hv e, hv e, show ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).getD (8 + i) 64 = 64 from hsi.2] at this
      simpa only [BitVec.setWidth_eq] using this
  cases ts with
  | nil => exact key h
  | cons T ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    refine key (pre := pre) (post := post) (leak := leak) ?_
    simp only [Sig.contract, Abi.withTables] at h ⊢
    split at h
    · exact h.elim
    · cases leak with
      | none => exact ⟨h.1.1, h.2⟩
      | some g => exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩

/-- The postcondition does not read the bytes below the stack pointer on return. -/
theorem argPost (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) {s u u' : State}
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s)
    (hq : (sig.contract (abi.withTables sig ts) pre post wa n leak).post s u) (hx : u'.gpr .a0 = u.gpr .a0)
    (hm : ∀ x, ¬ (below s.sp n).Contains x 1 → u'.mem x = u.mem x) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).post s u' := by
  have key : ∀ {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
      {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}, EntryLocal abi.ptrBits sig pre post leak →
      (sig.contract abi pre post wa n leak).pre s → (sig.contract abi pre post wa n leak).post s u →
      (sig.contract abi pre post wa n leak).post s u' := by
    intro pre post leak hloc h hq
    simp only [Sig.contract] at h hq ⊢
    cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
    | none => rw [e] at h; exact h.elim
    | some v =>
      simp only [e] at h hq ⊢
      obtain ⟨-, -, -, -, hres, -, hpr⟩ := h
      show Curry.apply _ post (v s) s.mem u'.mem ((u'.gpr .a0).setWidth _)
      rw [hx]
      refine hloc.onExit _ _ _ _ _ ((abi_len e s).trans (List.length_map _)) (fun b hb a ha => ?_) hpr.1 hq
      refine (hm a fun hc => ?_).symm
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · exact absurd hc (Nat.not_succ_le_zero _)
        · exact h
      exact hres _ (by show _ ∈ stackBelow _ _; rw [stackBelow_pos _ hn]; exact List.mem_singleton_self _) b
        (List.mem_append_left _ (List.mem_append_left _ hb)) a hc ha
  cases ts with
  | nil => exact key hloc h hq
  | cons T ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    have := key (pre := pre) (post := post) (leak := leak) hloc ?_ ?_
    · simp only [Sig.contract, Abi.withTables] at this ⊢; exact this
    · simp only [Sig.contract, Abi.withTables] at h ⊢
      split at h
      · exact h.elim
      · exact ⟨h.1.1, h.2⟩
    · simp only [Sig.contract, Abi.withTables] at hq ⊢; exact hq

/-- `framedArgs k`'s trace, around its code's `t`. -/
abbrev argLeak (k : Nat) (s u : State) (t : List Leak) : List Leak :=
  (addrs (.pushRa .s0) s).map .addr ++ (copyLeak s.sp (argDrop k) k ++ t) ++
    (addrs (.popRa .s0) (argClosed k s u)).map .addr

/-- The caller's record, and the copies, are below its stack pointer. -/
theorem below_argDrop {n k : Nat} {s : State} (hroom : n + argDrop k ≤ s.sp.toNat) :
    Region.Sub (record s) (below s.sp (n + argDrop k)) ∧
      ∀ x, (x - (s.sp - BitVec.ofNat 64 (argDrop k))).toNat < argBytes k → (below s.sp (n + argDrop k)).Contains x 1 := by
  have hlt := s.sp.isLt
  have hD : argDrop k = argBytes k + 16 := rfl
  have hp : (s.sp - BitVec.ofNat 64 (n + argDrop k)).toNat = s.sp.toNat - (n + argDrop k) := toNat_sub_ofNat' hroom
  have h16 : (s.sp - 16).toNat = s.sp.toNat - 16 := toNat_sub16 (by omega_using [hroom, hD])
  have hd : (s.sp - BitVec.ofNat 64 (argDrop k)).toNat = s.sp.toNat - argDrop k := toNat_sub_ofNat' (by omega_using [hroom])
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := (sub_lt_iff (by omega_using [h16, hroom, hlt, hD])).mp (show (x - (s.sp - 16)).toNat < 16 from hx)
    show (x - (s.sp - BitVec.ofNat 64 (n + argDrop k))).toNat + 1 ≤ n + argDrop k
    have := (sub_lt_iff (n := n + argDrop k) (x := x) (p := s.sp - BitVec.ofNat 64 (n + argDrop k)) (by omega_using [hp, hroom, hlt])).mpr
      (by omega_using [this, hp, h16, hroom, hD])
    omega_using [this]
  · have := (sub_lt_iff (by omega_using [hd, hroom, hlt, hD])).mp hx
    show (x - (s.sp - BitVec.ofNat 64 (n + argDrop k))).toNat + 1 ≤ n + argDrop k
    have := (sub_lt_iff (n := n + argDrop k) (x := x) (p := s.sp - BitVec.ofNat 64 (n + argDrop k)) (by omega_using [hp, hroom, hlt])).mpr
      (by omega_using [this, hp, hd, hroom, hD])
    omega_using [this]

/-- What `framedArgs k c` does from a state that meets the contract with `argDrop k` more bytes of stack, for code
`c` verified without them. -/
theorem framedArgs_runs {c : Prog isa}
    (h : ∀ s, (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s →
      ∃ t s', Exec isa c s t s' ∧ target.abiPreserved s s' ∧ (sig.contract (abi.withTables sig ts) pre post wa n leak).post s s')
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak)
    (g : GhostOk (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak)
      (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) (n + argDrop k))
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 120) {s : State}
    (hs : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    ∃ t u m, (sig.contract (abi.withTables sig ts) pre post wa n leak).pre (argState k s) ∧ Exec isa c (argState k s) t u ∧
      Exec isa (framedArgs k c) s (argLeak k s u t) (framedEnd s (argClosed k s u) m) ∧
      (∀ x, m x = if (record s).Contains x 1 then
        lose (withRecord s) (s.sp - 16) 16 (argClosed k s u).unknowns x else (argClosed k s u).mem x) ∧
      abiPreserved s (framedEnd s (argClosed k s u) m) ∧
      (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).post s (framedEnd s (argClosed k s u) m) := by
  have hb := argBytes_ge k
  have hD : argDrop k = argBytes k + 16 := rfl
  obtain ⟨hroom, h16, hw, hrd⟩ := argPre hk h0 hs
  have hsp : argDrop k ≤ s.sp.toNat := Nat.le_trans (Nat.le_add_left _ _) hroom
  have hstk : Stk (n + argDrop k) s (argCopy (argDrop k) k s) :=
    argCopy_stk (by omega_using [hb, hD]) (Nat.le_add_left _ _) hroom
  have ha : ∀ i < k, stackArg (argState k s) i = stackArg (s.ovm (argCopy (argDrop k) k s)) i := fun i hi =>
    (argState_arg hw hi).trans (stackArg_ovm hstk (by omega_using [hi, hw])).symm
  have hp : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre (argState k s) :=
    moved_pre (g := stackArg s (k - 1)) (f := s.sp) hk h0 (by omega_using [hb, hD]) (by omega_using [hb, hD]) ha
      (g.pre s _ hs hstk)
  obtain ⟨t, u, he, hab, hq⟩ := h _ hp
  obtain ⟨hsub, hcopy⟩ := below_argDrop hroom
  have hmem : below s.sp (n + argDrop k) ∈ stackBelow s.sp (n + argDrop k) := by
    rw [stackBelow_pos _ (by omega_using [hD])]; exact List.mem_singleton_self _
  obtain ⟨m, e, hm⟩ := framedArgs_run h0 hk' hsp h16 hw hrd
    (fun r hr x hx hx' => g.apart s hs r hr _ hmem x hx' (hsub x hx)) he
  refine ⟨t, u, m, hp, he, e, hm, ⟨fun r hr => ?_, rfl, rfl⟩, ?_⟩
  · have hra : r ≠ .ra := by rintro rfl; exact absurd hr (by decide)
    by_cases h0' : r = .s0
    · subst h0'; simp only [framedEnd]; rfl
    · have ht1 : r ≠ .t1 := by rintro rfl; exact absurd hr (by decide)
      have ht0 : r ≠ .t0 := by rintro rfl; exact absurd hr (by decide)
      have := hab.1 r hr
      simp only [argState, moved, ht1, ht0, h0', ite_false] at this
      simp only [framedEnd, argClosed, h0', hra, ite_false]; exact this
  · have hq : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).post s u :=
      g.post s u _ hs hstk (moved_post hk ha hq)
    refine argPost hloc hs hq rfl fun x hx => ?_
    refine (hm x).trans ((ite_eq_right fun h => hx (hsub x h)).trans (ite_eq_right fun h => hx (hcopy x h)))

/-- Runs that agree on what is public agree on it where `framedArgs` runs its code. -/
theorem argState_pub
    (g : GhostOk (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak)
      (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) (n + argDrop k))
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) {s₁ s₂ : State}
    (h₁ : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s₁)
    (h₂ : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s₂)
    (hp : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pub s₁ s₂) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).pub (argState k s₁) (argState k s₂) := by
  have hb := argBytes_ge k
  have hD : argDrop k = argBytes k + 16 := rfl
  have ha : ∀ {s}, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s →
      Stk (n + argDrop k) s (argCopy (argDrop k) k s) ∧
      ∀ i < k, stackArg (argState k s) i = stackArg (s.ovm (argCopy (argDrop k) k s)) i := fun {s} hs => by
    obtain ⟨hroom, -, hw, -⟩ := argPre hk h0 hs
    have hstk : Stk (n + argDrop k) s (argCopy (argDrop k) k s) :=
      argCopy_stk (by omega_using [hb, hD]) (Nat.le_add_left _ _) hroom
    exact ⟨hstk, fun i hi => (argState_arg hw hi).trans (stackArg_ovm hstk (by omega_using [hi, hw])).symm⟩
  exact moved_pub (g := stackArg s₁ (k - 1)) (f := s₁.sp) (g' := stackArg s₂ (k - 1)) (f' := s₂.sp) hk (ha h₁).2 (ha h₂).2
    (g.pub _ _ _ _ h₁ h₂ hp (ha h₁).1 (ha h₂).1)

/-- Code verified for a function of which `k` arguments are on the stack meets its contract in constant time as
`framedArgs k` runs it, with `argDrop k` more bytes of stack. -/
theorem _root_.VG.Verified.framedArgsRISCV64 {c : Prog isa} (h : Verified target c (sig.contract (abi.withTables sig ts) pre post wa n leak))
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (ht : tablesFit sig.params ts = true)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 120)
    (hsat : ∃ s, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    Verified target (framedArgs k c) (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) := by
  have g := ghostOkT hloc (Nat.le_refl (n + argDrop k)) ht hsat
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, m, -, -, e, -, ha, hq⟩ := framedArgs_runs h.1 hloc g hk h0 hk' hs
    exact ⟨_, _, e, ha, hq⟩
  · obtain ⟨u₁, v₁, m₁, p₁, f₁, x₁, -⟩ := framedArgs_runs h.1 hloc g hk h0 hk' h₁
    obtain ⟨u₂, v₂, m₂, p₂, f₂, x₂, -⟩ := framedArgs_runs h.1 hloc g hk h0 hk' h₂
    have hsp := g.sp _ _ hp
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, h.2.1 _ _ _ _ _ _ p₁ p₂ (argState_pub g hk h0 h₁ h₂ hp) f₁ f₂]
    simp only [argLeak, addrs, argClosed, hsp]

/-- The bytes of the arguments on the stack are the same in runs that have the same arguments. -/
theorem argByte {s₁ s₂ : State} (hs : s₁.sp = s₂.sp) (h : ∀ i < k, stackArg s₁ i = stackArg s₂ i) {x : Addr}
    (hx : (x - s₁.sp).toNat < 8 * k) : s₁.mem x = s₂.mem x := by
  have hd : (x - s₁.sp).toNat / 8 < k := Nat.div_lt_of_lt_mul hx
  have hr : (x - s₁.sp).toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have hxe : s₁.sp + BitVec.ofNat 64 (8 * ((x - s₁.sp).toNat / 8)) + BitVec.ofNat 64 ((x - s₁.sp).toNat % 8) = x := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
      BitVec.sub_add_cancel]
  have h := h _ hd
  simp only [stackArg, stackArgAddr, Mem.readW] at h
  have h : s₁.mem.read (s₁.sp + BitVec.ofNat 64 (8 * ((x - s₁.sp).toNat / 8))) 8 =
      s₂.mem.read (s₂.sp + BitVec.ofNat 64 (8 * ((x - s₁.sp).toNat / 8))) 8 := by
    simpa only [BitVec.setWidth_eq] using h
  have h := congrArg (BitVec.extractLsb' (8 * ((x - s₁.sp).toNat % 8)) 8) h
  rw [Mem.extractLsb'_read _ _ hr, Mem.extractLsb'_read _ _ hr, ← hs, hxe] at h
  exact h

theorem copyArgs_keepsFp (b : Nat) : ∀ k, ∀ j ∈ copyArgs b k, isa.KeepsFp j
  | 0 => fun _ h => by cases h
  | k + 1 => fun j hj => by
    rcases List.mem_append.mp hj with hj | hj
    · exact copyArgs_keepsFp b k j hj
    · simp only [copyArg, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> exact keepsFp_of (by simp only [dstOf]; decide)

/-- `framedArgs k` sets the frame pointer as a frame record needs, where its code does. -/
theorem framedArgs_fpSafe {c : Prog isa} (k : Nat) (h : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) :
    (framedArgs k c).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false :=
  ⟨rfl, rfl, fun h => (Bool.noConfusion h), ⟨rfl, fun _ h => by cases h⟩, rfl, rfl,
    fun _ => ⟨keepsFp_of (by simp only [dstOf, ne_eq, reduceCtorEq, not_false_eq_true]),
      keepsFp_of (by simp only [dstOf, ne_eq, reduceCtorEq, not_false_eq_true])⟩,
    ⟨keepsFp_of (by decide), copyArgs_keepsFp _ k⟩, h⟩

/-- Code verified for a function of which `k` arguments are on the stack, all public, that returns without secret
residue, does as `framedArgs k` runs it, with `argDrop k` more bytes of stack, if the frames it opens fit in its
`n` bytes. -/
theorem framedArgs_kept {c : Prog isa} {rb : Nat}
    (h : VerifiedScrubbed target c (sig.contract (abi.withTables sig ts) pre post wa n leak) rb)
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (ht : tablesFit sig.params ts = true)
    (hy : ∀ s₁ s₂, (abi.withTables sig ts).pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hdep : c.riscv64Depth ≤ n)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 120) (hpub : stackPub sig = true)
    (hsat : ∃ s, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    VerifiedScrubbed target (framedArgs k c) (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) rb := by
  have g := ghostOkT hloc (Nat.le_refl (n + argDrop k)) ht hsat
  obtain ⟨hv, hres, hret, hfp⟩ := h
  have hrun := fun s => framedArgs_runs (s := s) hv.1 hloc g hk h0 hk'
  have hD : argDrop k = argBytes k + 16 := rfl
  have hb := (argBytes_ge k).1
  refine ⟨hv.framedArgsRISCV64 hloc ht hk h0 hk' hsat,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂ => ?_, ?_, ⟨framedArgs_fpSafe k hfp.sets, ?_⟩⟩
  · obtain ⟨u₁, v₁, m₁, p₁, f₁, x₁, w₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, v₂, m₂, p₂, f₂, x₂, w₂, -⟩ := hrun s₂ h₂
    obtain ⟨hroom₁, -, -, hrd₁⟩ := argPre (post := post) (leak := leak) hk h0 h₁
    obtain ⟨hroom₂, -, -, -⟩ := argPre (post := post) (leak := leak) hk h0 h₂
    have hsp := g.sp _ _ hp
    have hargs := fun i hi => argPub hk h0 hpub hp (i := i) hi
    have hp' := argState_pub g hk h0 h₁ h₂ hp
    obtain rfl := hv.2.1 _ _ _ _ _ _ p₁ p₂ hp' f₁ f₂
    have hun := (Exec.unknowns_agree f₁ [] [] f₂ (hy s₁ s₂ (contract_pub hp)) hu
      (by show s₁.sp - _ = s₂.sp - _; rw [hsp]) rfl).2
    obtain ⟨o₁, o₂, o₃, o₄, -, o₆⟩ := ho
    -- The memory outside the regions, the arguments' bytes included.
    have hmem : ∀ x, (∀ r ∈ s₁.rd.dropLast ++ s₁.wr, ¬ r.Contains x 1) → s₁.mem x = s₂.mem x := fun x hx => by
      by_cases hc : (x - s₁.sp).toNat < 8 * k
      · exact argByte hsp hargs hc
      · refine o₆ x fun r hr => ?_
        obtain ⟨rs, hrs⟩ := List.getLast?_eq_some_iff.mp hrd₁
        have hdl : s₁.rd = s₁.rd.dropLast ++ [⟨s₁.sp, 8 * k⟩] := by rw [hrs, List.dropLast_concat]
        rw [hdl, List.append_assoc] at hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hx r (List.mem_append_left _ hr)
        · rcases List.mem_append.mp hr with hr | hr
          · rw [List.mem_singleton.mp hr]; exact hc
          · exact hx r (List.mem_append_right _ hr)
    have hcopy : ∀ x, (x - (s₁.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k →
        (argState k s₁).mem x = (argState k s₂).mem x := fun x hx => by
      have hx' : (x - (s₂.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k := by rw [← hsp]; exact hx
      have hy : x + BitVec.ofNat 64 (argDrop k) - s₁.sp = x - (s₁.sp - BitVec.ofNat 64 (argDrop k)) := sub_sub_add _ _ _
      have : s₁.mem (x + BitVec.ofNat 64 (argDrop k)) = s₂.mem (x + BitVec.ofNat 64 (argDrop k)) :=
        argByte hsp hargs (by rw [hy]; exact hx)
      simp only [argState, moved, State.ovm, ov, argCopy, hx, hx', ite_true, Option.getD_some, this]
    have hout : Outside 0 (argState k s₁) (argState k s₂) := by
      refine ⟨by simp only [argState, moved, State.ovm, o₁, hsp], o₂, fun r hr => ?_, ?_,
        by simp only [argState, moved, State.ovm, hsp], fun x hx => ?_⟩
      · simp only [argState, moved, State.ovm, hargs (k - 1) (by omega_using [h0]), hsp]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · exact o₃ r hr
      · simp only [argState, moved, State.ovm, show (Reg.a0 = .t1) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩,
          show (Reg.a0 = .t0) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩,
          show (Reg.a0 = .s0) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩, ite_false]
        exact o₄
      · have hc : ¬ (x - (s₁.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k :=
          hx ⟨s₁.sp - BitVec.ofNat 64 (argDrop k), 8 * k⟩
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
        have hc' : ¬ (x - (s₂.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k := by rw [← hsp]; exact hc
        have := hmem x fun r hr => hx r (by
          rcases List.mem_append.mp hr with hr | hr
          · exact List.mem_append_left _ (List.mem_append_left _ hr)
          · exact List.mem_append_right _ hr)
        simp only [argState, moved, State.ovm, ov, argCopy, hc, hc', ite_false, Option.getD_none, this]
    have hr := hres _ _ _ _ _ _ p₁ p₂ hp' hout hu f₁ f₂
    obtain ⟨hrd, hwr, -⟩ := Exec.rdwr f₁
    -- The code leaves the copies as they were.
    have hkeep : ∀ {s v : State}, n + argDrop k ≤ s.sp.toNat → Exec isa c (argState k s) u₁ v →
        ∀ x, (∀ r ∈ s.wr, ¬ r.Contains x 1) →
        (x - (s.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k → v.mem x = (argState k s).mem x := by
      intro s v hroom f x hx hc
      have hlt := s.sp.isLt
      have hpn : (s.sp - BitVec.ofNat 64 (argDrop k)).toNat = s.sp.toNat - argDrop k :=
        toNat_sub_ofNat' (by omega_using [hroom])
      refine Exec.stackFrame f (by omega_using [hdep, hroom, hlt]) x fun r hr => ?_
      rcases List.mem_append.mp hr with hr | hr
      · exact hx r hr
      · rw [List.mem_singleton.mp hr]
        intro hx'
        have hx' : (x - (s.sp - BitVec.ofNat 64 (argDrop k) - BitVec.ofNat 64 c.riscv64Depth)).toNat <
            c.riscv64Depth := Nat.lt_of_succ_le hx'
        have hqn : (s.sp - BitVec.ofNat 64 (argDrop k) - BitVec.ofNat 64 c.riscv64Depth).toNat =
            s.sp.toNat - argDrop k - c.riscv64Depth := by
          rw [toNat_sub_ofNat' (by omega_using [hpn, hroom, hdep]), hpn]
        have h₁ := (sub_lt_iff (by omega_using [hqn, hroom, hdep, hlt])).mp hx'
        have h₂ := (sub_lt_iff (by omega_using [hpn, hb, hD, hroom, hlt])).mp hc
        omega_using [h₁, h₂, hqn, hpn, hroom, hdep]
    have hend : ∀ {nb : Nat}, Outside nb v₁ v₂ → ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) →
        v₁.mem x = v₂.mem x := fun {nb} ho' x hx => by
      by_cases hc : (x - (s₁.sp - BitVec.ofNat 64 (argDrop k))).toNat < 8 * k
      · rw [hkeep hroom₁ f₁ x (fun r hr => hx r (List.mem_append_right _ hr)) hc,
          hkeep hroom₂ f₂ x (fun r hr => hx r (List.mem_append_right _ (o₂ ▸ hr))) (hsp ▸ hc), hcopy x hc]
      · refine ho'.2.2.2.2.2 x fun r hr => ?_
        rw [hrd, hwr] at hr
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp (show r ∈ s₁.rd.dropLast ++ [_] from hr) with hr | hr
          · exact hx r (List.mem_append_left _ (List.dropLast_subset _ hr))
          · rw [List.mem_singleton.mp hr]; exact hc
        · exact hx r (List.mem_append_right _ hr)
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    have hfin : ∀ {nb : Nat}, Outside nb v₁ v₂ →
        Outside nb (framedEnd s₁ (argClosed k s₁ v₁) m₁) (framedEnd s₂ (argClosed k s₂ v₂) m₂) := fun {nb} ho' => by
      refine ⟨o₁, o₂, fun r hr => ?_, ho'.2.2.2.1, hsp, fun x hx => ?_⟩
      · simp only [framedEnd, argClosed]
        split
        · next h => subst h; exact o₃ _ (by decide)
        · split
          · next h => subst h; exact o₃ _ (by decide)
          · exact ho'.2.2.1 r hr
      · show m₁ x = m₂ x
        have hrec : withRecord s₁ x = withRecord s₂ x := by
          simp only [withRecord, Mem.write]
          rw [o₃ .ra (by decide), o₃ .s0 (by decide), hsp, o₆ x hx]
        rw [w₁, w₂, show record s₂ = record s₁ by simp only [record, hsp]]
        have hcl : (argClosed k s₁ v₁).unknowns = (argClosed k s₂ v₂).unknowns := by simp only [argClosed, hun]
        have hcm : (argClosed k s₁ v₁).mem x = (argClosed k s₂ v₂).mem x := by
          show lose v₁.mem _ _ v₁.unknowns x = lose v₂.mem _ _ v₂.unknowns x
          rw [hun, hsp]; simp only [lose]; rw [hend ho' x hx]
        rw [hcl, hcm, hsp]; simp only [lose]; rw [hrec]
    rcases hr with hr | ⟨hr, f, hf, h₁', h₂'⟩
    · exact .inl (hfin hr)
    · exact .inr ⟨hfin hr, f, hf, h₁', h₂'⟩
  · intro ty f h₁ h₂ s t s' hs e
    obtain ⟨u, v, m, hp, x, x', -⟩ := hrun s hs
    rw [(Exec.det e x').2]
    exact (hret ty f h₁ h₂ _ _ _ hp x : v.gpr .a0 = f (v.gpr .a0))
  · intro s t s' hs e
    obtain ⟨u, v, m, -, -, x, -⟩ := hrun s hs
    rw [(Exec.det e x).2]; rfl

end

/-! ## In the cleanup

A function with arguments on the stack that `stackPub` does not take (32-bit words, of which the
contract makes only the low half public) runs in its frame inside its cleanup,
`scrubAll rb (W + argDrop k) (framedArgs k c)`, which then also zeroes the frame record and the
copies: what the theorems below and `Scrub.verifiedScrubbedAllFp` prove. -/

/-- `Verified.framedArgsRISCV64`, for a contract that is `EntryLocal` (`LocalContract`). -/
theorem _root_.VG.Verified.framedArgsLRISCV64 {sig : Sig} {ts : List (String × List FnTable)} {K : Nat → Contract isa}
    {W N k : Nat} {c : Prog isa}
    (hl : LocalContract (abi.withTables sig ts) sig K) (h : Verified target c (K W))
    (hsat : ∃ s, (K N).pre s) (hN : N = W + argDrop k := by decide)
    (hk : k = (sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide)
    (hk' : k < 120 := by decide) (ht : tablesFit sig.params ts = true := by decide) :
    Verified target (framedArgs k c) (K N) := by
  subst hN
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  rw [hK] at h hsat ⊢
  exact h.framedArgsRISCV64 hloc ht hk h0 hk' hsat

theorem scrubTail_noFp (rb : Nat) (cs : List Nat) : noFp (Impl.Scrub.RISCV64.scrubTail rb cs : Prog isa) = true := by
  have h2 := wipe_noFp cs
  simp only [noFp] at h2 ⊢
  simp only [Impl.Scrub.RISCV64.scrubTail, Code.all, List.all_append, h2, retFix_noFp, Bool.true_and]
  rfl

/-- A frame with the function's frame record (`Impl.Frame.RISCV64.framed`) keeps the frame pointer as
`Code.fpSafe` asks, if its code does. -/
theorem framed_fpSafe {c : Prog isa} (h : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) :
    (Impl.Frame.RISCV64.framed c).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false :=
  ⟨rfl, rfl, fun h => (Bool.noConfusion h), ⟨rfl, fun _ h => by cases h⟩, h⟩

/-- The frame pointer of code with its cleanup `scrubAll`, whose correctness keeps the preserved registers:
`s0` among them. -/
theorem fpSafe_scrubAll_of {c : Prog isa} {K : Contract isa} {rb W : Nat}
    (hs : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) (hv : Verified target c K) :
    FpSafe isa (Impl.Scrub.RISCV64.scrubAll rb W c) K := by
  refine ⟨⟨hs, (fpSafe_of_noFp (k := K) (scrubTail_noFp _ _)).sets⟩, fun s t s' hp e => ?_⟩
  cases e with
  | seq e₁ e₂ =>
    obtain ⟨_, u, e, hab, -⟩ := hv.1 s hp
    show s'.gpr .s0 = s.gpr .s0
    rw [Exec.fp (scrubTail_noFp _ _) e₂, (Exec.det e₁ e).2]
    exact hab.1 .s0 (by decide)

/-- The frame pointer of `scrubAll rb N (framedArgs k c)`: its frame saves and restores it, and the rest keeps it. -/
theorem fpSafe_scrubAll_framedArgs {sig : Sig} {ts : List (String × List FnTable)} {K : Nat → Contract isa}
    {W N k rb : Nat} {c : Prog isa}
    (hl : LocalContract (abi.withTables sig ts) sig K) (h : Verified target c (K W)) (hc : noFp c = true)
    (hsat : ∃ s, (K N).pre s) (hN : N = W + argDrop k := by decide)
    (hk : k = (sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide)
    (hk' : k < 120 := by decide) (ht : tablesFit sig.params ts = true := by decide) :
    FpSafe isa (Impl.Scrub.RISCV64.scrubAll rb N (framedArgs k c)) (K N) := by
  subst hN
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  rw [hK] at h hsat ⊢
  have g := ghostOkT hloc (Nat.le_refl (W + argDrop k)) ht hsat
  refine ⟨⟨framedArgs_fpSafe k (fpSafe_of_noFp (k := K W) hc).sets,
    (fpSafe_of_noFp (k := K W) (scrubTail_noFp _ _)).sets⟩, fun s t s' hs e => ?_⟩
  cases e with
  | seq e₁ e₂ =>
    obtain ⟨_, _, _, -, -, x, -⟩ := framedArgs_runs h.1 hloc g hk h0 hk' hs
    show s'.gpr .s0 = s.gpr .s0
    rw [Exec.fp (scrubTail_noFp _ _) e₂, (Exec.det e₁ x).2]; rfl

/-! ## A state that meets a contract with more stack -/

/-- A state that meets a contract meets it with `m` bytes of stack, if they lie
below the stack pointer and apart from its regions: what gives a state that
meets the contract of a function in its frame from one that meets the
function's own. -/
theorem pre_stack_grow {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {n m : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract abi pre post wa n leak).pre s) (hm : 0 < m ∧ m ≤ s.sp.toNat)
    (hd : (s.rd ++ s.wr).all (Region.sep ⟨s.sp - BitVec.ofNat 64 m, m⟩) = true) :
    (sig.contract abi pre post wa m leak).pre s := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Sig.contract] at h ⊢
  revert h
  split
  · exact id
  · intro h
    obtain ⟨⟨h16, -, hw⟩, hrd, hwr, hp, -, hb, ha⟩ := h
    refine ⟨⟨h16, hm.2, hw⟩, hrd, hwr, hp, ?_, hb, ha⟩
    intro r hr a ha'
    simp only [abi, stackBelow, List.mem_singleton] at hr
    subst hr
    apply Region.disjoint_of_sep
    refine List.all_eq_true.mp hd _ ?_
    rcases hb2 : a.2 with _ | _
    · refine List.mem_append_left _ ?_
      change a.1 ∈ abi.rd s
      rw [hrd]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha', by simp [hb2]⟩, rfl⟩
    · refine List.mem_append_right _ ?_
      change a.1 ∈ abi.wr s
      rw [hwr]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha', by simp [hb2]⟩, rfl⟩

/-- `pre_stack_grow` for a contract whose functions take tables, whose
conditions on them do not depend on the stack. -/
theorem pre_stack_grow_tables {sig : Sig} {ts : List (String × List FnTable)}
    {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)}
    {post : sig.Post (abi.withTables sig ts).ptrBits}
    {wa : Bool} {n m : Nat} {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s) (hm : 0 < m ∧ m ≤ s.sp.toNat)
    (hd : (s.rd ++ s.wr).all (Region.sep ⟨s.sp - BitVec.ofNat 64 m, m⟩) = true) :
    (sig.contract (abi.withTables sig ts) pre post wa m leak).pre s := by
  cases ts with
  | nil => exact pre_stack_grow h hm hd
  | cons t ts =>
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Sig.contract] at h ⊢
  revert h
  split
  · exact id
  · intro h
    obtain ⟨⟨⟨h16, -, hw⟩, htb⟩, hrd, hwr, hp, -, hb, ha⟩ := h
    refine ⟨⟨⟨h16, hm.2, hw⟩, htb⟩, hrd, hwr, hp, ?_, hb, ha⟩
    intro r hr a ha'
    simp only [Abi.withTables, abi, stackBelow, List.mem_singleton] at hr
    subst hr
    apply Region.disjoint_of_sep
    refine List.all_eq_true.mp hd _ ?_
    rcases hb2 : a.2 with _ | _
    · refine List.mem_append_left _ ?_
      change a.1 ∈ (abi.withTables sig (t :: ts)).rd s
      rw [hrd]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha', by simp [hb2]⟩, rfl⟩
    · refine List.mem_append_right _ ?_
      change a.1 ∈ (abi.withTables sig (t :: ts)).wr s
      rw [hwr]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha', by simp [hb2]⟩, rfl⟩

/-! ## Code with the cleanup `scrubAll` -/

theorem depth_frameBody (b : Nat) : (Impl.Scrub.RISCV64.frameBody b : Prog isa).riscv64Depth = 0 := by
  unfold Impl.Scrub.RISCV64.frameBody; split <;> rfl

theorem depth_wipe : ∀ cs : List Nat, (Impl.Scrub.RISCV64.wipe cs : Prog isa).riscv64Depth = cs.sum
  | [] => rfl
  | b :: bs => by
    simp only [Impl.Scrub.RISCV64.wipe, Code.riscv64Depth, depth_frameBody, depth_wipe bs, Nat.zero_max,
      List.sum_cons, Instr.frameBytes]
    omega_using []

/-- The cleanup's frames take the `W` bytes it clears. -/
theorem depth_scrubAll {c : Prog isa} {rb W : Nat} (h : c.riscv64Depth ≤ W) :
    (Impl.Scrub.RISCV64.scrubAll rb W c).riscv64Depth ≤ W := by
  simp only [Impl.Scrub.RISCV64.scrubAll, Impl.Scrub.RISCV64.scrubTail, Code.riscv64Depth, depth_wipe, chunks_sum,
    Nat.zero_max, Nat.max_zero]
  omega_using [h]

/-- A function of which `k` arguments are on the stack, all public, whose cleanup is `scrubAll`, in its frame
(`framedArgs`), with `argDrop k` more bytes of stack: from the proof of the code with its cleanup, the check of the
code the cleanup needs (`scrubSide`), its contracts' locality (`LocalContract`), and a state that meets the
contract with the larger stack. -/
theorem framedArgsScrubbedAll {sig : Sig} {ts : List (String × List FnTable)} {K : Nat → Contract isa}
    {code : Prog isa} {W rb N k : Nat}
    (hl : LocalContract (abi.withTables sig ts) sig K)
    (h : VerifiedScrubbed target (Impl.Scrub.RISCV64.scrubAll rb W code) (K W) rb)
    (hs : scrubSide code W rb ts = true) (hsat : ∃ s, (K N).pre s) (hN : N = W + argDrop k := by decide)
    (hk : k = (sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide)
    (hk' : k < 120 := by decide) (hpub : stackPub sig = true := by decide)
    (ht : tablesFit sig.params ts = true := by decide) :
    VerifiedScrubbed target (framedArgs k (Impl.Scrub.RISCV64.scrubAll rb W code)) (K N) rb := by
  subst hN
  obtain ⟨hdep, -, -, htc, -, -⟩ := of_scrubSide hs
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  rw [hK] at h hsat ⊢
  exact framedArgs_kept h hloc ht
    (fun _ _ hp n hn => tables_pub_syms hp n (of_decide_eq_true (List.all_eq_true.mp htc n
      (by rwa [inames_scrubAll] at hn))))
    (depth_scrubAll hdep) hk h0 hk' hpub hsat

/-! ## Code with the cleanup `scrubSel` -/

/-- `framedArgsScrubbedAll` for a function whose cleanup is `scrubSel`: from the proof of the code with
its cleanup, its contracts' locality, a state that meets the contract with the larger stack, and, by
the kernel's evaluation, that the code calls indirectly only its tables' functions and that its frames
and the cleanup's take at most `W` bytes. -/
theorem framedArgsScrubbedSel {sig : Sig} {ts : List (String × List FnTable)} {K : Nat → Contract isa}
    {code : Prog isa} {fs : List (Nat × List (Nat × Nat))} {W rb N k : Nat}
    (hl : LocalContract (abi.withTables sig ts) sig K)
    (h : VerifiedScrubbed target (Impl.Scrub.RISCV64.scrubSel rb fs code) (K W) rb)
    (hsat : ∃ s, (K N).pre s) (hN : N = W + argDrop k := by decide)
    (hk : k = (sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide)
    (hk' : k < 120 := by decide) (hpub : stackPub sig = true := by decide)
    (ht : tablesFit sig.params ts = true := by decide)
    (htc : tablesCall code ts = true := by lit_decide)
    (hdep : (Impl.Scrub.RISCV64.scrubSel rb fs code).riscv64Depth ≤ W := by lit_decide) :
    VerifiedScrubbed target (framedArgs k (Impl.Scrub.RISCV64.scrubSel rb fs code)) (K N) rb := by
  subst hN
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  rw [hK] at h hsat ⊢
  exact framedArgs_kept h hloc ht
    (fun _ _ hp n hn => tables_pub_syms hp n (of_decide_eq_true (List.all_eq_true.mp htc n
      (by rwa [inames_scrubSel] at hn))))
    hdep hk h0 hk' hpub hsat

end VG.RISCV64
