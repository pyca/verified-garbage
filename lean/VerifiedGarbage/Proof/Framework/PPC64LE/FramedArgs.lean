module

public import VerifiedGarbage.Impl.Frame.PPC64LE.Args
public import VerifiedGarbage.Proof.Framework.PPC64LE.Framed
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# A function with a frame record and arguments on the stack (64-bit little-endian PowerPC)

`Verified.framedArgsPPC64LE`: code verified for a function of which `k`
arguments are on the stack, with `stack` bytes of stack, is verified as
`framedArgs k` runs it, with `argDrop k` more (the frame record's 32, the
copies' frame and the 24 that `framed` keeps clear of the bottom of the
address space), if its contract reads the memory only within the function's
buffers (`EntryLocal`) and its arguments on the stack are public.

The code's run is its run from the state it is verified in (`argState`): the
caller's with the stack pointer below the frame of the copies, the memory there
holding the copies, the argument area moved to them, and the return address
in `r0`. The contract holds there, since it reads no byte below the caller's
stack pointer (`GhostOk`) and has the same arguments. As in `framed`
(`Proof/Framework/PPC64LE/FramedRun.lean`), that state's memory has neither
the frame record nor the back chain of the frame of the copies, which no
region of the code holds (`Exec.above`).
-/

@[expose] public section

namespace VG.PPC64LE

open VG.Impl.Frame.PPC64LE VG.PPC64LE.Scrub

/-! ## The stack the function sets aside -/

theorem resv_cases {n : Nat} {s : State} {r : Region} (h : r ∈ abi.reserved n s) :
    0 < n ∧ (r = below s.sp n ∨ r = ⟨s.sp + 16, 8⟩) := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [abi, stackBelow, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨Nat.succ_pos _, h⟩

theorem stackBelow_resv {n : Nat} {s : State} {r : Region} (h : r ∈ stackBelow s.sp n) : r ∈ abi.reserved n s := by
  cases n with
  | zero => cases h
  | succ n => exact List.mem_append_left _ h

theorem slot_resv {n : Nat} {s : State} (h : 0 < n) : (⟨s.sp + 16, 8⟩ : Region) ∈ abi.reserved n s := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl _)
  | succ n => exact List.mem_append_right _ (List.mem_singleton_self _)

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
theorem stackArg_ovm {s : State} {α : Ghost} {D i : Nat} (hα : Stk D s α) (hw : s.sp.toNat + 96 + 8 * i + 8 ≤ 2 ^ 64) :
    stackArg (s.ovm α) i = stackArg s i := by
  simp only [stackArg, stackArgAddr, Mem.readW]
  refine congrArg (BitVec.setWidth 64) (ov_read fun x hx => Stk.out hα ?_)
  have hx : (x - (s.sp + BitVec.ofNat 64 (32 + 8 * (8 + i)))).toNat < 8 := hx
  bv_omega

theorem abi_args_ovm {ws : List Nat} {f : State → List (BitVec 64)} (h : abi.args ws = some f) {n : Nat} {s : State}
    {D : Nat} {α : Ghost} (hw : abi.wf ws n s) (hα : Stk D s α) : f (s.ovm α) = f s := by
  simp only [VG.PPC64LE.abi] at h hw
  by_cases hl : ws.length ≤ argRegs.length
  · rw [ite_eq_left hl] at h; cases h; rfl
  · rw [ite_eq_right hl] at h hw
    have hw' := hw.2
    split at h
    · cases h
      refine congrArg _ (List.map_congr_left fun i hi => stackArg_ovm hα ?_)
      have := List.mem_range.mp hi
      have h8 : argRegs.length = 8 := rfl
      omega_using [this, hw', h8]
    · cases h

theorem abi_len {ws : List Nat} {f : State → List (BitVec 64)} (h : abi.args ws = some f) (s : State) :
    (f s).length = ws.length := by
  simp only [VG.PPC64LE.abi] at h
  by_cases hl : ws.length ≤ argRegs.length
  · rw [ite_eq_left hl] at h; cases h
    rw [List.length_map, List.length_take]; exact Nat.min_eq_left hl
  · have : argRegs.length + (ws.length - argRegs.length) = ws.length := Nat.add_sub_cancel' (Nat.le_of_not_le hl)
    rw [ite_eq_right hl] at h
    split at h
    · cases h; rw [List.length_append, List.length_map, List.length_map, List.length_range]; exact this
    · cases h

theorem abi_room {ws : List Nat} {n : Nat} {s : State} (h : abi.wf ws n s) : n ≤ s.sp.toNat := by
  simp only [VG.PPC64LE.abi] at h
  split at h
  · cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact h
  · cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact h.1

theorem abi_wf_mono {ws : List Nat} {n N : Nat} {s s' : State} (h : abi.wf ws N s) (hn : n ≤ N) (hs : s'.sp = s.sp) :
    abi.wf ws n s' := by
  have hroom := abi_room h
  simp only [VG.PPC64LE.abi] at h ⊢
  rw [hs]
  split
  · cases n with
    | zero => trivial
    | succ n => exact Nat.le_trans hn hroom
  · next hl =>
    refine ⟨?_, (ite_eq_right hl ▸ h).2⟩
    cases n with
    | zero => trivial
    | succ n => exact Nat.le_trans hn hroom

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
    obtain ⟨hwf, hrd, hwr, hpw, hresv, hnw, hpre⟩ := hs
    have hroom := abi_room hwf
    have hlen := (abi_len e s).trans (List.length_map _)
    have hres := fun q (hq : q ∈ stackBelow s.sp N) => hresv q (stackBelow_resv hq)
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
      refine ⟨abi_wf_mono hwf hN rfl, ?_, ?_, ?_, fun r hr a ha => ?_, by rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; exact hnw, ?_⟩
      · show (s.ovm α).rd = _
        exact hrd.trans (by rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; rfl)
      · show (s.ovm α).wr = _
        exact hwr.trans (by rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; rfl)
      · rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; exact hpw
      · rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls] at ha
        obtain ⟨h0, hr | hr⟩ := resv_cases hr <;> subst hr
        · exact (hres (below s.sp N) (show below s.sp N ∈ stackBelow s.sp N by
            rw [stackBelow_pos _ (by omega_using [h0, hN])]; exact List.mem_singleton_self _) a ha).sub_left
            (below_sub hN (Nat.lt_of_le_of_lt hroom s.sp.isLt))
        · exact hresv _ (slot_resv (by omega_using [h0, hN])) a ha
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

/-- How far below the caller's stack pointer `framedArgs k` runs its code:
the frame record's frame and the frame of the copies. -/
abbrev argSp (k : Nat) : Nat := argBytes k + 32

/-- How many more bytes of stack `framedArgs k` takes: `argSp k`, and 24 more,
which keep the code's frames clear of the low 24 bytes of the address space,
as in `framed`. -/
abbrev argDrop (k : Nat) : Nat := argBytes k + 56

theorem argBytes_ge (k : Nat) : 96 + 8 * k ≤ argBytes k ∧ argBytes k % 16 = 0 ∧ argBytes k ≤ 96 + 8 * k + 15 := by
  unfold argBytes; omega_using []

/-- The address of the first argument on the stack of a function whose stack pointer is `p`. -/
def argAt (p : Addr) : Addr := p + BitVec.ofNat 64 96

theorem stackArgAddr_zero (s : State) : stackArgAddr s 0 = argAt s.sp := rfl

theorem stackArgAddr_argAt (s : State) (i : Nat) : stackArgAddr s i = argAt s.sp + BitVec.ofNat 64 (8 * i) := by
  simp only [stackArgAddr, argAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; omega_using []

/-- The first `i` of the copies of `s`'s arguments, `d` bytes below them. -/
def argCopy (d i : Nat) (s : State) : Ghost := fun x =>
  if (x - argAt (s.sp - BitVec.ofNat 64 d)).toNat < 8 * i then some (s.mem (x + BitVec.ofNat 64 d)) else none

/-- `l` with the region `j` from its end, the argument area, replaced by `a`:
the regions of tables of constants (`Abi.withConsts`), `j` of them, follow
the argument area. -/
def relocArgs (j : Nat) (a : Region) (l : List Region) : List Region :=
  (l.take (l.length - j)).dropLast ++ a :: l.drop (l.length - j)

/-- `l` without the region `j` from its end, the argument area. -/
def otherRd (j : Nat) (l : List Region) : List Region :=
  (l.take (l.length - j)).dropLast ++ l.drop (l.length - j)

/-- The argument area of `k` arguments is the region `j` from the end of `s`'s regions. -/
def ArgsAt (j k : Nat) (s : State) : Prop :=
  ∃ B C, s.rd = B ++ (⟨argAt s.sp, 8 * k⟩ : Region) :: C ∧ C.length = j

theorem take_drop_of {l B C : List Region} {x : Region} {j : Nat} (h : l = B ++ x :: C) (hj : C.length = j) :
    l.take (l.length - j) = B ++ [x] ∧ l.drop (l.length - j) = C := by
  subst h hj
  have e : (B ++ x :: C).length - C.length = (B ++ [x]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega_using []
  have e' : B ++ x :: C = (B ++ [x]) ++ C := by simp only [List.append_assoc, List.singleton_append]
  rw [e, e']
  exact ⟨List.take_left, List.drop_left⟩

theorem relocArgs_of {l B C : List Region} {x a : Region} {j : Nat} (h : l = B ++ x :: C) (hj : C.length = j) :
    relocArgs j a l = B ++ a :: C ∧ otherRd j l = B ++ C := by
  obtain ⟨h₁, h₂⟩ := take_drop_of h hj
  exact ⟨by simp only [relocArgs, h₁, h₂, List.dropLast_concat], by simp only [otherRd, h₁, h₂, List.dropLast_concat]⟩

theorem relocArgs_zero (a : Region) (l : List Region) : relocArgs 0 a l = l.dropLast ++ [a] := by
  simp only [relocArgs, Nat.sub_zero, List.take_length, List.drop_length]

theorem otherRd_zero (l : List Region) : otherRd 0 l = l.dropLast := by
  simp only [otherRd, Nat.sub_zero, List.take_length, List.drop_length, List.append_nil]

theorem mem_relocArgs {j : Nat} {a r : Region} {l : List Region} (h : r ∈ relocArgs j a l) :
    r ∈ otherRd j l ∨ r = a := by
  simp only [relocArgs, otherRd, List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr h)

theorem relocArgs_of_other {j : Nat} {a r : Region} {l : List Region} (h : r ∈ otherRd j l) :
    r ∈ relocArgs j a l := by
  simp only [relocArgs, otherRd, List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inr h)

theorem otherRd_sub {j : Nat} {r : Region} {l : List Region} (h : r ∈ otherRd j l) : r ∈ l := by
  simp only [otherRd, List.mem_append] at h
  rcases h with h | h
  · exact List.mem_of_mem_take (List.dropLast_subset _ h)
  · exact List.mem_of_mem_drop h

theorem ArgsAt.mem {j k : Nat} {s : State} (h : ArgsAt j k s) : (⟨argAt s.sp, 8 * k⟩ : Region) ∈ s.rd := by
  obtain ⟨B, C, h, -⟩ := h
  rw [h]; exact List.mem_append_right _ (List.mem_cons_self ..)

theorem ArgsAt.cases {j k : Nat} {s : State} (h : ArgsAt j k s) {r : Region} (hr : r ∈ s.rd) :
    r ∈ otherRd j s.rd ∨ r = ⟨argAt s.sp, 8 * k⟩ := by
  obtain ⟨B, C, h, hj⟩ := h
  rw [(relocArgs_of (a := ⟨0, 0⟩) h hj).2]
  rw [h] at hr
  simp only [List.mem_append, List.mem_cons] at hr ⊢
  rcases hr with hr | hr | hr
  · exact .inl (.inl hr)
  · exact .inr hr
  · exact .inl (.inr hr)

theorem argsAt_zero {k : Nat} {s : State} (h : s.rd.getLast? = some ⟨argAt s.sp, 8 * k⟩) : ArgsAt 0 k s := by
  obtain ⟨rs, hrs⟩ := List.getLast?_eq_some_iff.mp h
  exact ⟨rs, [], hrs, rfl⟩

/-- `t` with its stack pointer, and its argument area of `k` arguments, `d`
bytes lower, and the values the copies leave in `r11` and `r12`, and the
return address `lr` in `r0`, as `pushLr` leaves it. The argument area is the
region `j` from the end of `t`'s regions. -/
def moved (d k : Nat) (g lr : BitVec 64) (t : State) (j : Nat := 0) : State :=
  { t with
    sp := t.sp - BitVec.ofNat 64 d
    gpr := fun r => if r = .r11 then g else if r = .r12 then t.sp - BitVec.ofNat 64 d else
      if r = .r0 then lr else t.gpr r
    rd := relocArgs j ⟨argAt (t.sp - BitVec.ofNat 64 d), 8 * k⟩ t.rd }

/-- The state `framedArgs k` runs its code from, called from `s`. -/
def argState (k : Nat) (s : State) (j : Nat := 0) : State :=
  moved (argSp k) k (stackArg s (k - 1)) s.lr (s.ovm (argCopy (argSp k) k s)) j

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

theorem argAt_sub_toNat {p : Addr} {d : Nat} (hd : 96 ≤ d) (hp : d ≤ p.toNat) :
    (argAt (p - BitVec.ofNat 64 d)).toNat = p.toNat - d + 96 := by
  have := p.isLt
  have h := toNat_sub_ofNat' hp
  simp only [argAt, BitVec.toNat_add, h, BitVec.toNat_ofNat]
  omega_using [hd, hp]

theorem argCopy_stk {d i N : Nat} {s : State} (hi : 96 + 8 * i ≤ d) (hN : d ≤ N) (hs : N ≤ s.sp.toNat) :
    Stk N s (argCopy d i s) := by
  intro x hx
  have h : (x - argAt (s.sp - BitVec.ofNat 64 d)).toNat < 8 * i :=
    Decidable.byContradiction fun h => hx (ite_eq_right h)
  have hlt := s.sp.isLt
  have hp := argAt_sub_toNat (p := s.sp) (by omega_using [hi]) (Nat.le_trans hN hs)
  rw [sub_lt_iff (by omega_using [hp, hlt, hi, hN, hs]), hp] at h
  exact ⟨by omega_using [h, hN, hs], by omega_using [h, hi, hN, hs]⟩

/-! ## The contract, from the caller's state to the code's -/

section
variable {sig : Sig} {ts : List (String × List FnTable)} {wa : Bool} {n d k : Nat} {g f : BitVec 64}

theorem moved_args {ws : List Nat} {v : State → List (BitVec 64)} (h : abi.args ws = some v) (hk : k = ws.length - 8)
    {t : State} {j : Nat} (ha : ∀ i < k, stackArg (moved d k g f t j) i = stackArg t i) : v (moved d k g f t j) = v t := by
  have hg : ∀ m, (argRegs.take m).map (moved d k g f t j).gpr = (argRegs.take m).map t.gpr := fun m =>
    List.map_congr_left fun q hq => by
      have hq := List.mem_of_mem_take hq
      have h₁ : q ≠ .r11 := by rintro rfl; exact absurd hq (by decide)
      have h₂ : q ≠ .r12 := by rintro rfl; exact absurd hq (by decide)
      have h₃ : q ≠ .r0 := by rintro rfl; exact absurd hq (by decide)
      simp only [moved, h₁, h₂, h₃, ite_false]
  have hs : (List.range (ws.length - argRegs.length)).map (stackArg (moved d k g f t j)) =
      (List.range (ws.length - argRegs.length)).map (stackArg t) :=
    List.map_congr_left fun i hi => ha i (by rw [hk]; exact List.mem_range.mp hi)
  have hg' : argRegs.map (moved d k g f t j).gpr = argRegs.map t.gpr := hg 8
  simp only [abi] at h
  split at h
  · cases h; exact hg _
  · split at h
    · cases h; exact congr (congrArg HAppend.hAppend hg') hs
    · cases h

/-- The calling convention's facts about a signature with `k` words on the stack. -/
theorem stk_facts {ws : List Nat} (hk : k = ws.length - 8) (h0 : 0 < k) :
    ¬ ws.length ≤ argRegs.length ∧ ws.length - argRegs.length = k ∧
    (∀ s, abi.argArea ws s = [(⟨argAt s.sp, 8 * k⟩, false)]) ∧
    ∀ m s, abi.wf ws m s ↔ (m = 0 ∨ m ≤ s.sp.toNat) ∧ s.sp.toNat + 96 + 8 * k ≤ 2 ^ 64 := by
  have hle : ¬ ws.length ≤ argRegs.length := by rw [show argRegs.length = 8 from rfl]; omega_using [hk, h0]
  have hl : ws.length - argRegs.length = k := by rw [show argRegs.length = 8 from rfl]; exact hk.symm
  have h0' : k ≠ 0 := by omega_using [h0]
  have hw : 32 + 8 * ws.length = 96 + 8 * k := by omega_using [hk, h0]
  refine ⟨hle, hl, fun s => ?_, fun m s => ?_⟩
  · simp only [abi, hl, h0', ite_false, stackArgAddr_zero]
  · simp only [abi, hle, ite_false, Nat.add_assoc, hw]
    cases m with
    | zero => simp only [true_or, true_and]
    | succ m => simp only [Nat.succ_ne_zero, false_or]

/-- The precondition with `d` more bytes of stack gives it `d` bytes lower. -/
theorem moved_pre₀ {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k)
    (hd : 96 + 8 * k ≤ d) {t : State} (ha : ∀ i < k, stackArg (moved d k g f t) i = stackArg t i)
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
    obtain ⟨⟨hr, hnw⟩, hrd, hwr, hpw, hres, hnb, hpr⟩ := h
    have hroom : n + d ≤ t.sp.toNat := hr.resolve_left (by omega_using [hd, h0])
    have hlt := t.sp.isLt
    have hsp : (moved d k g f t).sp.toNat = t.sp.toNat - d := toNat_sub_ofNat' (by omega_using [hroom])
    have hbel : below t.sp (n + d) ∈ abi.reserved (n + d) t :=
      stackBelow_resv (by rw [stackBelow_pos _ (by omega_using [hd, h0])]; exact List.mem_singleton_self _)
    have hres' : ∀ a ∈ B, (below t.sp (n + d)).Disjoint a.1 := fun a ha =>
      hres _ hbel a (List.mem_append_left _ ha)
    have hC : Region.Sub ⟨argAt (moved d k g f t).sp, 8 * k⟩ (below t.sp (n + d)) := fun x hx => by
      simp only [Region.Contains, moved, argAt] at hx ⊢
      bv_omega
    have hS : Region.Sub ⟨(moved d k g f t).sp + 16, 8⟩ (below t.sp (n + d)) := fun x hx => by
      simp only [Region.Contains, moved] at hx ⊢
      bv_omega
    refine ⟨⟨by rw [hsp]; exact .inr (by omega_using [hroom]), by omega_using [hsp, hd, hroom, hnw]⟩, ?_, hwr, ?_, ?_,
      hnb, hpr⟩
    · show (moved d k g f t).rd = _
      have hrd' : t.rd = _ := hrd
      simp only [moved, relocArgs_zero]
      rw [hrd', List.dropLast_concat]
      rfl
    · obtain ⟨p₁, -, -⟩ := List.pairwise_append.mp hpw
      refine List.pairwise_append.mpr ⟨p₁, List.pairwise_singleton _ _, fun a ha b hb _ => ?_⟩
      rw [List.mem_singleton.mp hb]
      exact ((hres' a ha).sub_left hC).symm
    · intro r hr a ha
      obtain ⟨hn, hr | hr⟩ := resv_cases hr <;> subst hr
      · rcases List.mem_append.mp ha with ha | ha
        · exact (hres' a ha).sub_left (below_below t.sp d n)
        · rw [List.mem_singleton.mp ha]
          intro x hx hx'
          simp only [Region.Contains, moved, argAt] at hx hx'
          bv_omega
      · rcases List.mem_append.mp ha with ha | ha
        · exact (hres' a ha).sub_left hS
        · rw [List.mem_singleton.mp ha]
          intro x hx hx'
          simp only [Region.Contains, moved, argAt] at hx hx'
          bv_omega

/-- `moved_pre₀`, for a function that is passed the tables of functions `ts`. -/
theorem moved_pre {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
    {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))} (hk : k = (sig.words abi.ptrBits).length - 8)
    (h0 : 0 < k) (hd : 96 + 8 * k ≤ d) {t : State} (ha : ∀ i < k, stackArg (moved d k g f t) i = stackArg t i)
    (h : (sig.contract (abi.withTables sig ts) pre post wa (n + d) leak).pre t) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).pre (moved d k g f t) := by
  cases ts with
  | nil => exact moved_pre₀ hk h0 hd ha h
  | cons T ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    have h' : (sig.contract abi pre post wa (n + d) leak).pre t := by
      simp only [Sig.contract, Abi.withTables] at h ⊢
      split at h
      · exact h.elim
      · exact ⟨h.1.1, h.2⟩
    have h' := moved_pre₀ (g := g) (f := f) hk h0 hd ha h'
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

/-- The state after `i` of the copies, from `σ`, the state `addi r12, r1, 0` leaves. -/
def copied (d i : Nat) (s σ : State) : State :=
  { σ with
    gpr := fun r => if r = .r11 ∧ 0 < i then stackArg s (i - 1) else σ.gpr r
    mem := ov (argCopy d i s) σ.mem }

/-- The addresses the copies access, of arguments at `p`, `d` bytes above the copies. -/
def copyLeak (p : BitVec 64) (d : Nat) : Nat → List Leak
  | 0 => []
  | i + 1 => copyLeak p d i ++ [.addr (p + BitVec.ofNat 64 (8 * i)), .addr (p - BitVec.ofNat 64 d + BitVec.ofNat 64 (8 * i))]

theorem fa_add_sub_add (q D c e : Addr) : q + c + e = q - D + c + e + D := by bv_omega
theorem fa_sub_add3 (q B c e : Addr) : q - B + (B + c + e) = q + c + e := by
  rw [BitVec.add_assoc B c e, ← BitVec.add_assoc (q - B), BitVec.sub_add_cancel, BitVec.add_assoc]
theorem fa_add_sub_add32 (p e : Addr) : p + BitVec.ofNat 64 96 + e - (p + 32) = BitVec.ofNat 64 64 + e := by bv_omega
theorem argAt_sub (q B : Addr) : argAt (q - B) = argAt q - B := by
  simp only [argAt]; bv_omega
theorem fa_add_sub_cancel (a x D : Addr) : a + D + (x - a) = x + D := by bv_omega
theorem ov_copy_step {d i : Nat} {s : State} {m : Mem} (hd : 96 + 8 * (i + 1) ≤ d) (hs : d ≤ s.sp.toNat) :
    (ov (argCopy d i s) m).write (argAt (s.sp - BitVec.ofNat 64 d) + BitVec.ofNat 64 (8 * i)) 8
        (s.mem.read (argAt s.sp + BitVec.ofNat 64 (8 * i)) 8) =
      ov (argCopy d (i + 1) s) m := by
  have hsrc : argAt s.sp + BitVec.ofNat 64 (8 * i) =
      argAt (s.sp - BitVec.ofNat 64 d) + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 d := by
    simp only [argAt]; exact fa_add_sub_add _ _ _ _
  have hlt := s.sp.isLt
  obtain ⟨p, hp⟩ : ∃ p, p = argAt (s.sp - BitVec.ofNat 64 d) := ⟨_, rfl⟩
  have hpn : p.toNat = s.sp.toNat - d + 96 := by rw [hp]; exact argAt_sub_toNat (by omega_using [hd]) hs
  have hqn : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * i) (by omega_using [hd, hs, hlt]),
      Nat.mod_eq_of_lt (by omega_using [hd, hs, hlt, hpn])]
  rw [hsrc, ← hp]
  funext x
  have h₁ := sub_lt_iff (x := x) (p := p + BitVec.ofNat 64 (8 * i)) (n := 8) (by omega_using [hd, hs, hlt, hpn, hqn])
  have h₂ := sub_lt_iff (x := x) (p := p) (n := 8 * i) (by omega_using [hd, hs, hlt, hpn])
  have h₃ := sub_lt_iff (x := x) (p := p) (n := 8 * (i + 1)) (by omega_using [hd, hs, hlt, hpn])
  simp only [Mem.write, ov, argCopy, ← hp]
  by_cases c₁ : (x - (p + BitVec.ofNat 64 (8 * i))).toNat < 8
  · have c₃ : (x - p).toNat < 8 * (i + 1) := h₃.mpr (by have := h₁.mp c₁; omega_using [this, hqn])
    simp only [c₁, c₃, ite_true, Option.getD_some]
    rw [Mem.extractLsb'_read _ _ c₁]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact congrArg s.mem (fa_add_sub_cancel _ _ _)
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

theorem copy_run {b k : Nat} {s σ : State} (hb : 96 + 8 * k ≤ b ∧ b % 16 = 0 ∧ b ≤ 96 + 8 * k + 15) (hk : k < 120)
    (hs : b + 32 ≤ s.sp.toNat) (hw : s.sp.toNat + 96 + 8 * k ≤ 2 ^ 64)
    (hsp : σ.sp = s.sp - BitVec.ofNat 64 (b + 32)) (ht0 : σ.gpr .r12 = σ.sp)
    (hm : ∀ x, s.sp.toNat ≤ x.toNat → σ.mem x = s.mem x) (hrd : (⟨argAt s.sp, 8 * k⟩ : Region) ∈ σ.rd)
    (hwr : (⟨s.sp - BitVec.ofNat 64 (b + 32) + 32, b - 32⟩ : Region) ∈ σ.wr) :
    ∀ i ≤ k, execBlock isa (copyArgs b i) σ = some (copied (b + 32) i s σ, copyLeak (argAt s.sp) (b + 32) i)
  | 0, _ => by
    have : copied (b + 32) 0 s σ = σ := by
      have h : argCopy (b + 32) 0 s = fun _ => none := funext fun x => ite_eq_right (Nat.not_lt_zero _)
      simp only [copied, h, ov_none, Nat.lt_irrefl, and_false, ite_false]
    rw [this]; rfl
  | i + 1, hi => by
    have hlt := s.sp.isLt
    rw [copyArgs, execBlock_append, copy_run hb hk hs hw hsp ht0 hm hrd hwr i (Nat.le_of_succ_le hi), Option.bind_some]
    obtain ⟨c, hc⟩ : ∃ c, c = copied (b + 32) i s σ := ⟨_, rfl⟩
    rw [← hc]
    have hct0 : c.gpr .r12 = s.sp - BitVec.ofNat 64 (b + 32) := by
      rw [hc]; simp only [copied, show (Reg.r12 = .r11) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩,
        false_and, ite_false, ht0, hsp]
    have hcmem : c.mem = ov (argCopy (b + 32) i s) σ.mem := by rw [hc]; rfl
    have hcrd : c.rd = σ.rd := by rw [hc]; rfl
    have hcwr : c.wr = σ.wr := by rw [hc]; rfl
    have ha : s.sp - BitVec.ofNat 64 (b + 32) + BitVec.ofNat 64 (b + 32 + 96 + 8 * i) =
        argAt s.sp + BitVec.ofNat 64 (8 * i) := by
      rw [BitVec.ofNat_add (b + 32 + 96) (8 * i), BitVec.ofNat_add (b + 32) 96]
      exact fa_sub_add3 _ _ _ _
    have ha' : s.sp - BitVec.ofNat 64 (b + 32) + BitVec.ofNat 64 (96 + 8 * i) =
        argAt (s.sp - BitVec.ofNat 64 (b + 32)) + BitVec.ofNat 64 (8 * i) := by
      rw [BitVec.ofNat_add 96 (8 * i)]; simp only [argAt, BitVec.add_assoc]
    have hin : InRegions (c.rd ++ c.wr) (argAt s.sp + BitVec.ofNat 64 (8 * i)) 8 :=
      ⟨_, List.mem_append_left _ (hcrd ▸ hrd), Offset.contains_base _ (by omega_using [hi]) (by omega_using [hk, hi])⟩
    have hin' : InRegions c.wr (argAt (s.sp - BitVec.ofNat 64 (b + 32)) + BitVec.ofNat 64 (8 * i)) 8 := by
      refine ⟨_, hcwr ▸ hwr, ?_⟩
      have := toNat_sub_ofNat' hs
      simp only [Region.Contains, argAt]
      rw [show s.sp - BitVec.ofNat 64 (b + 32) + BitVec.ofNat 64 96 + BitVec.ofNat 64 (8 * i) -
          (s.sp - BitVec.ofNat 64 (b + 32) + 32) = BitVec.ofNat 64 (64 + 8 * i) by
          rw [BitVec.ofNat_add (64 : Nat)]; exact fa_add_sub_add32 _ _, BitVec.toNat_ofNat]
      omega_using [hb, hi, hk]
    have hl := exec_load_d (s := c) (t := .r11) (n := .r12) (off := b + 32 + 96 + 8 * i) (by decide)
      ⟨by omega_using [hb, hk, hi], by omega_using [hb]⟩ (by rw [hct0, ha]; exact hin)
    rw [hct0, ha] at hl
    obtain ⟨v, hv⟩ : ∃ v, v = c.mem.readW (argAt s.sp + BitVec.ofNat 64 (8 * i)) 64 := ⟨_, rfl⟩
    rw [← hv] at hl
    have hs' := exec_store_d (s := c.write .r11 v) (t := .r11) (n := .r12) (off := 96 + 8 * i) (by decide)
      ⟨by omega_using [hk, hi], by omega_using []⟩
      (by simp only [State.write, reduceCtorEq, ↓reduceIte, hct0, ha']; exact hin')
    have hrdv : (ov (argCopy (b + 32) i s) σ.mem).read (argAt s.sp + BitVec.ofNat 64 (8 * i)) 8 =
        s.mem.read (argAt s.sp + BitVec.ofNat 64 (8 * i)) 8 := by
      refine Mem.read_congr fun j hj => ?_
      have hx : (argAt s.sp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat = s.sp.toNat + 96 + 8 * i + j := by
        simp only [argAt, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hw, hi, hj, hlt]
      rw [ov_eq (Stk.out (argCopy_stk (N := b + 32) (by omega_using [hb, hi]) (Nat.le_refl _) hs) (by omega_using [hx])),
        hm _ (by omega_using [hx])]
    have hv' : v = stackArg s i := by
      rw [hv, hcmem]; simp only [stackArg, stackArgAddr_argAt, Mem.readW]; rw [hrdv]
    have hmem : (c.write .r11 v).mem.writeW ((c.write .r11 v).gpr .r12 + BitVec.ofNat 64 (96 + 8 * i)) ((c.write .r11 v).gpr .r11) =
        ov (argCopy (b + 32) (i + 1) s) σ.mem := by
      simp only [State.write, reduceCtorEq, ↓reduceIte, hct0, hv, hcmem, ha']
      rw [writeW_readW, hrdv]
      exact ov_copy_step (by omega_using [hi, hb]) hs
    simp only [copyArg, execBlock, isa, hl, hs', Option.map_some, addrs, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    simp only [State.write, reduceCtorEq, ↓reduceIte, hct0, ha, ha'] at hmem ⊢
    rw [copyLeak, hmem]
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [hc]
      simp only [copied, Nat.succ_pos, and_true, Nat.add_sub_cancel, hv']
      congr 1
      funext r
      by_cases h : r = .r11 <;> simp only [h, ite_true, ite_false, true_and, false_and]
    · rw [argAt_sub]



theorem fa_sub_sub (q : Addr) (B : Nat) : q - 32 - BitVec.ofNat 64 B = q - BitVec.ofNat 64 (B + 32) := by
  rw [BitVec.ofNat_add]; bv_omega

/-- The bytes of the back chain of the frame of the copies, called from `s`. -/
def ChainX (k : Nat) (s : State) (x : Addr) : Prop := (x - (s.sp - BitVec.ofNat 64 (argSp k))).toNat < 8

/-- The state the frame of the copies closes in, when its code ends in `u`
with the memory `m`. -/
def argClosed (k : Nat) (s u : State) (m : Mem) : State :=
  { u with
    sp := u.sp + BitVec.ofNat 64 (argBytes k), rd := s.rd, wr := s.wr
    mem := lose m u.sp (argBytes k) u.unknowns
    unknowns := fun n => u.unknowns (n + argBytes k / 4) }

/-- `framedArgs k`'s trace, around its code's `t`. -/
abbrev argLeak (k : Nat) (s : State) (t : List Leak) : List Leak :=
  (addrs .pushLr s).map .addr ++ ((addrs (.alloc (argBytes k)) (inner s)).map .addr ++
    (copyLeak (argAt s.sp) (argSp k) k ++ t) ++ []) ++ []

theorem frameSteps_argBytes {k : Nat} (hk : k < 120) : frameSteps probeStep (argBytes k) = [argBytes k] := by
  have hb := argBytes_ge k
  have h1 : argBytes k < 4096 := by omega_using [hb, hk]
  have h3 : argBytes k ≠ 0 := by omega_using [hb]
  simp only [frameSteps, probeStep, Nat.mod_eq_of_lt h1, h3, ite_false, Nat.div_eq_of_lt h1, List.replicate_zero,
    List.append_nil]

theorem fa_sub_shift (a c : Addr) : a - (c + 32) = a - (c + BitVec.ofNat 64 96) + BitVec.ofNat 64 64 := by bv_omega

theorem fa_sub_slot (x c : Addr) : x - (c + 16) = x - c - 16 := by bv_omega

/-- The bytes of the back chain of the frame of the copies are the 8 at its stack pointer. -/
theorem chainX_iff {k : Nat} {s : State} (hsp : argSp k ≤ s.sp.toNat) {x : Addr} :
    ChainX k s x ↔ s.sp.toNat - argSp k ≤ x.toNat ∧ x.toNat < s.sp.toNat - argSp k + 8 := by
  have hp := toNat_sub_ofNat' hsp
  have hb := argBytes_ge k
  have hS : argSp k = argBytes k + 32 := rfl
  rw [ChainX, sub_lt_iff (by rw [hp]; omega_using [hsp, hb, hS, s.sp.isLt]), hp]

/-- A run of `c` from `argState k s` is a run of `framedArgs k c` from `s`. -/
theorem framedArgs_run {c : Prog isa} {k j : Nat} {s u : State} {t : List Leak} (h0 : 0 < k) (hk : k < 120)
    (hdep : 56 + argBytes k + c.ppc64leDepth ≤ s.sp.toNat) (hw : s.sp.toNat + 96 + 8 * k ≤ 2 ^ 64)
    (hrd : ArgsAt j k s)
    (hd : ∀ r ∈ s.rd ++ s.wr, ∀ x, Saved s x → ¬ r.Contains x 1)
    (hbl : ∀ r ∈ s.rd ++ s.wr, ∀ x, (below s.sp (argSp k)).Contains x 1 → ¬ r.Contains x 1)
    (he : Exec isa c (argState k s j) t u) :
    ∃ m' m, Exec isa (framedArgs k c) s (argLeak k s t)
        (framedEnd s (argClosed k s u m') (lose m (s.sp - 32) 32 (argClosed k s u m').unknowns)) ∧
      (∀ x, ¬ ChainX k s x → m' x = u.mem x) ∧
      (∀ x, ChainX k s x → m' x = (ov (argCopy (argSp k) k s) ((s.mem.write (s.sp - BitVec.ofNat 64 (argSp k)) 8
        (s.sp - 32)))) x) ∧
      ∀ x, m x = if Saved s x then withRecord s x else (argClosed k s u m').mem x := by
  have hb := argBytes_ge k
  have hlt := s.sp.isLt
  have hS : argSp k = argBytes k + 32 := rfl
  have hsp : argSp k ≤ s.sp.toNat := by omega_using [hdep, hS]
  have hfs := frameSteps_argBytes hk
  have hmem : (⟨argAt s.sp, 8 * k⟩ : Region) ∈ s.rd := hrd.mem
  have hcsp : (inner s).sp - BitVec.ofNat 64 (argBytes k) = s.sp - BitVec.ofNat 64 (argSp k) :=
    fa_sub_sub s.sp (argBytes k)
  obtain ⟨M₀, hM₀⟩ : ∃ m : Mem, m = s.mem.write (s.sp - BitVec.ofNat 64 (argSp k)) 8 (s.sp - 32) := ⟨_, rfl⟩
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : State, σ = { inner s with
      sp := s.sp - BitVec.ofNat 64 (argSp k), mem := M₀,
      wr := ⟨s.sp - BitVec.ofNat 64 (argSp k) + 32, argBytes k - 32⟩ :: s.wr } := ⟨_, rfl⟩
  have hisp : (inner s).sp.toNat = s.sp.toNat - 32 := toNat_sub_ofNat' (by omega_using [hsp, hS])
  have hpush : isa.push (.alloc (argBytes k)) (inner s) = some σ₀ := by
    have hc : 32 < argBytes k ∧ argBytes k ≤ frameMax ∧ argBytes k % 16 = 0 ∧ argBytes k ≤ (inner s).sp.toNat :=
      ⟨by omega_using [hb], by rw [frameMax]; omega_using [hb, hk], hb.2.1, by rw [hisp]; omega_using [hsp, hS]⟩
    simp only [isa, push, hc, and_self, ite_true, hfs, chainStores, hcsp, hσ₀, hM₀]
    rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : State, σ = σ₀.write .r12 (σ₀.sp + BitVec.ofNat 64 0) := ⟨_, rfl⟩
  have hσsp : σ.sp = s.sp - BitVec.ofNat 64 (argBytes k + 32) := by rw [hσ, hσ₀]; rfl
  have hσmem : σ.mem = M₀ := by rw [hσ, hσ₀]; rfl
  have hM₀s : ∀ x, ¬ ChainX k s x → M₀ x = s.mem x := fun x hx => by rw [hM₀]; exact Mem.write_apply hx
  have hcopy := copy_run hb hk (by omega_using [hsp, hS]) hw (σ := σ) hσsp
    (by rw [hσ]; simp only [State.write, ite_true, BitVec.add_zero])
    (fun x hx => by
      rw [hσmem]; refine hM₀s x fun hc => ?_
      have hc : (x - (s.sp - BitVec.ofNat 64 (argSp k))).toNat < 8 := hc
      have h := (sub_lt_iff (x := x) (p := s.sp - BitVec.ofNat 64 (argSp k)) (n := 8)
        (by rw [toNat_sub_ofNat' hsp]; omega_using [hsp, hlt, hS, hb])).mp hc
      rw [toNat_sub_ofNat' hsp] at h
      omega_using [h, hx, hb, hS, hsp])
    (by rw [hσ, hσ₀]; exact hmem) (by rw [hσ, hσ₀]; exact List.mem_cons_self ..) k (Nat.le_refl _)
  have hblk : Exec isa (.block (.addSp .r12 0 :: copyArgs (argBytes k) k)) σ₀ (copyLeak (argAt s.sp) (argSp k) k)
      (copied (argSp k) k s σ) := by
    refine .block ?_
    simp only [execBlock, isa, exec, show (0 : Nat) < 2 ^ 15 by decide, ite_true, ← hσ]
    rw [hcopy]
    rfl
  -- The state the code runs in.
  obtain ⟨M, hM⟩ : ∃ m : Mem, m = ov (argCopy (argSp k) k s) M₀ := ⟨_, rfl⟩
  have hst : copied (argSp k) k s σ = ((argState k s j).withMem M).withRegions s.rd σ₀.wr := by
    rw [hσ, hσ₀, hM]
    simp only [copied, argState, moved, State.withMem, State.withRegions, State.ovm, inner, State.write, h0, and_true,
      BitVec.add_zero]
  -- The code runs the same with the back chain.
  have hcx := fun {x} => chainX_iff (k := k) (s := s) hsp (x := x)
  have hapart : ∀ x, ChainX k s x →
      ¬ (⟨argAt (s.sp - BitVec.ofNat 64 (argSp k)), 8 * k⟩ : Region).Contains x 1 := by
    intro x hx ha
    have hx := hcx.mp hx
    have hq := argAt_sub_toNat (p := s.sp) (d := argSp k) (by omega_using [hb, hS]) hsp
    have ha' := (sub_lt_iff (x := x) (p := argAt (s.sp - BitVec.ofNat 64 (argSp k))) (n := 8 * k)
      (by rw [hq]; omega_using [hb, hS, hsp, hlt, hw])).mp (by simp only [Region.Contains] at ha; omega_using [ha])
    omega_using [ha', hx, hq]
  have hA : Above (ChainX k s) 0 (argState k s j) := by
    refine ⟨fun r hr x hx hX => ?_, fun x hX => .inl ?_, fun x hX hc => ?_⟩
    · have hr' : r ∈ relocArgs j ⟨argAt (s.sp - BitVec.ofNat 64 (argSp k)), 8 * k⟩ s.rd ++ s.wr := hr
      rcases List.mem_append.mp hr' with hr' | hr'
      · rcases mem_relocArgs hr' with hr' | hr'
        · refine hbl r (List.mem_append_left _ (otherRd_sub hr')) x ?_ hx
          have := hcx.mp hX
          simp only [Region.Contains]
          have h := (sub_lt_iff (x := x) (p := s.sp - BitVec.ofNat 64 (argSp k)) (n := argSp k)
            (by rw [toNat_sub_ofNat' hsp]; omega_using [hsp, hlt])).mpr
            (by rw [toNat_sub_ofNat' hsp]; omega_using [this, hb, hS, hsp])
          omega_using [h]
        · rw [hr'] at hx
          exact hapart x hX hx
      · refine hbl r (List.mem_append_right _ hr') x ?_ hx
        have := hcx.mp hX
        have h := (sub_lt_iff (x := x) (p := s.sp - BitVec.ofNat 64 (argSp k)) (n := argSp k)
          (by rw [toNat_sub_ofNat' hsp]; omega_using [hsp, hlt])).mpr
          (by rw [toNat_sub_ofNat' hsp]; omega_using [this, hb, hS, hsp])
        simp only [Region.Contains]; omega_using [h]
    · have := hcx.mp hX
      show (s.sp - BitVec.ofNat 64 (argSp k)).toNat ≤ x.toNat
      rw [toNat_sub_ofNat' hsp]; exact this.1
    · have := hcx.mp hX
      have hc : (x - ((s.sp - BitVec.ofNat 64 (argSp k)) + 16)).toNat < 8 := by
        have h := hc; simp only [Region.Contains] at h; exact Nat.lt_of_succ_le h
      have hp := toNat_sub_ofNat' hsp
      have h16 : (16 : Addr).toNat = 16 := rfl
      have hpt : ((s.sp - BitVec.ofNat 64 (argSp k)) + 16).toNat = s.sp.toNat - argSp k + 16 := by
        rw [BitVec.toNat_add, hp, h16]; omega_using [hsp, hlt, hb, hS]
      have h16' := (sub_lt_iff (x := x) (p := (s.sp - BitVec.ofNat 64 (argSp k)) + 16) (n := 8)
        (by rw [hpt]; omega_using [hsp, hlt, hb, hS])).mp hc
      rw [hpt] at h16'
      omega_using [h16', this]
  have hL : 0 + c.ppc64leDepth ≤ (argState k s j).sp.toNat := by
    show _ ≤ (s.sp - BitVec.ofNat 64 (argSp k)).toNat
    rw [toNat_sub_ofNat' hsp]; omega_using [hdep, hS]
  have hagr : AgreeOff (ChainX k s) (argState k s j).mem M := fun x hx => by
    show ov _ s.mem x = M x
    rw [hM]; simp only [ov]; rw [hM₀s x hx]
  obtain ⟨m', e₁, a₁, -⟩ := Exec.above he hA hL hagr
  have k₁ : ∀ x, ChainX k s x → m' x = M x :=
    (Exec.above e₁ (hA.congr rfl rfl rfl) hL (m := M) fun _ _ => rfl).choose_spec.2.2
  -- With the permissions of the frame.
  have hwid := Exec.widen e₁ (rd := s.rd) (wr := σ₀.wr) (fun a n ⟨r, hr, hc⟩ => by
      have hr' : r ∈ relocArgs j ⟨argAt (s.sp - BitVec.ofNat 64 (argSp k)), 8 * k⟩ s.rd ++ s.wr := hr
      rcases List.mem_append.mp hr' with hr' | hr'
      · rcases mem_relocArgs hr' with hr' | hr'
        · exact ⟨r, List.mem_append_left _ (otherRd_sub hr'), hc⟩
        · rw [hr'] at hc
          refine ⟨_, List.mem_append_right _ (by rw [hσ₀]; exact List.mem_cons_self ..), ?_⟩
          simp only [Region.Contains] at hc ⊢
          rw [fa_sub_shift, BitVec.toNat_add, BitVec.toNat_ofNat]
          have := (a - (s.sp - BitVec.ofNat 64 (argSp k) + BitVec.ofNat 64 96)).isLt
          have hc' : (a - argAt (s.sp - BitVec.ofNat 64 (argSp k))).toNat + n ≤ 8 * k := hc
          simp only [argAt] at hc'
          rw [Nat.mod_eq_of_lt (by omega_using [hc', hk])]
          omega_using [hc', hb]
      · exact ⟨r, List.mem_append_right _ (by rw [hσ₀]; exact List.mem_cons_of_mem _ hr'), hc⟩)
    (fun a n ⟨r, hr, hc⟩ => ⟨r, by rw [hσ₀]; exact List.mem_cons_of_mem _ hr, hc⟩)
  rw [← hst] at hwid
  obtain ⟨-, -, hus⟩ := Exec.rdwr he
  have hus' : u.sp = s.sp - BitVec.ofNat 64 (argSp k) := hus
  have hpop : isa.pop (.free (argBytes k)) σ₀ ((u.withMem m').withRegions s.rd σ₀.wr) = some (argClosed k s u m') := by
    have hc : 32 < argBytes k ∧ argBytes k ≤ frameMax ∧ argBytes k % 16 = 0 ∧
        ((u.withMem m').withRegions s.rd σ₀.wr).sp = σ₀.sp ∧ ((u.withMem m').withRegions s.rd σ₀.wr).wr = σ₀.wr ∧
        σ₀.wr.head? = some ⟨σ₀.sp + 32, argBytes k - 32⟩ :=
      ⟨by omega_using [hb], by rw [frameMax]; omega_using [hb, hk], hb.2.1, by rw [hσ₀]; exact hus', rfl,
        by rw [hσ₀]; rfl⟩
    simp only [isa, pop, hc, and_self, ite_true]
    rw [hσ₀]; simp only [argClosed, hus']; rfl
  have hin : Exec isa (.frame (.alloc (argBytes k)) (.seq (.block (.addSp .r12 0 :: copyArgs (argBytes k) k)) c)
      (.free (argBytes k))) (inner s)
      ((addrs (.alloc (argBytes k)) (inner s)).map .addr ++ (copyLeak (argAt s.sp) (argSp k) k ++ t) ++ [])
      (argClosed k s u m') :=
    Exec.frame hpush (Exec.seq hblk hwid) hpop
  have hdep' : 56 + (Code.frame (.alloc (argBytes k)) (.seq (.block (.addSp .r12 0 :: copyArgs (argBytes k) k)) c)
      (.free (argBytes k)) : Prog isa).ppc64leDepth ≤ s.sp.toNat := by
    simp only [Code.ppc64leDepth, frameBytes, Nat.zero_max]; omega_using [hdep]
  obtain ⟨m, e, hm⟩ := framed_run hdep' hd hin
  refine ⟨m', m, e, fun x hx => (a₁ x hx).symm, fun x hx => (k₁ x hx).trans (by rw [hM, hM₀]), hm⟩


/-! ## The function is verified -/

theorem fa_arg_add (p d e f : Addr) : p - d + BitVec.ofNat 64 96 + e + f + d = p + BitVec.ofNat 64 96 + e + f := by
  rw [BitVec.add_assoc (p - d + _ + e) f d, BitVec.add_comm f d, ← BitVec.add_assoc, BitVec.add_assoc (p - d + _) e d, BitVec.add_comm e d, ← BitVec.add_assoc, BitVec.add_assoc (p - d) _ d, BitVec.add_comm _ d, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem argState_arg {k : Nat} {s : State} (hsp : argSp k ≤ s.sp.toNat) (hw : s.sp.toNat + 96 + 8 * k ≤ 2 ^ 64)
    {i : Nat} (hi : i < k) : stackArg (argState k s) i = stackArg s i := by
  have hlt := s.sp.isLt
  have hb := argBytes_ge k
  have hS : argSp k = argBytes k + 32 := rfl
  obtain ⟨p, hp⟩ : ∃ p, p = argAt (s.sp - BitVec.ofNat 64 (argSp k)) := ⟨_, rfl⟩
  have hpn : p.toNat = s.sp.toNat - argSp k + 96 := by rw [hp]; exact argAt_sub_toNat (by omega_using [hb, hS]) hsp
  have hm : (argState k s).mem = ov (argCopy (argSp k) k s) s.mem := rfl
  have hq : stackArgAddr (argState k s) i = p + BitVec.ofNat 64 (8 * i) := by
    rw [stackArgAddr_argAt, hp]; rfl
  simp only [stackArg, Mem.readW, hm, hq]
  refine congrArg (BitVec.setWidth 64) (Mem.read_eq_of_bytes fun j hj => ?_)
  rw [Mem.extractLsb'_read _ _ hj]
  have h : (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j - p).toNat = 8 * i + j := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_using [hi, hj, hw])
  simp only [ov, argCopy, ← hp, h, show 8 * i + j < 8 * k by omega_using [hi, hj], ite_true, Option.getD_some]
  rw [hp, stackArgAddr_argAt]
  simp only [argAt]
  rw [fa_arg_add]

section
variable {sig : Sig} {ts : List (String × List FnTable)} {wa : Bool} {n k : Nat}
  {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
  {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))}

/-- The arguments a function has on the stack are all public words. -/
def stackPub (sig : Sig) : Bool :=
  (List.range ((sig.words 64).length - 8)).all fun i =>
    (sig.params.flatMap (·.2.pubs)).getD (8 + i) false && ((sig.words 64).map (·.bits 64)).getD (8 + i) 64 == 64

/-- What every contract over `abi` says, for one over `abi.withTables`. -/
theorem pre_noTables {s : State}
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s) :
    ∃ (pre' : Curry (sig.words abi.ptrBits) (Mem → Prop)) (post' : sig.Post abi.ptrBits)
      (leak' : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))),
      (sig.contract abi pre' post' wa n leak').pre s := by
  cases ts with
  | nil => exact ⟨pre, post, leak, h⟩
  | cons T ts =>
    refine ⟨pre, post, leak, ?_⟩
    simp only [Sig.contract, Abi.withTables] at h ⊢
    split at h
    · exact h.elim
    · exact ⟨h.1.1, h.2⟩

/-- The facts of a contract of `k` arguments on the stack that `framedArgs` needs. -/
theorem argPre (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) {s : State}
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s) :
    n ≤ s.sp.toNat ∧ s.sp.toNat + 96 + 8 * k ≤ 2 ^ 64 ∧ s.rd.getLast? = some ⟨argAt s.sp, 8 * k⟩ ∧
      ∀ r ∈ s.rd ++ s.wr, ∀ q ∈ abi.reserved n s, r.Disjoint q := by
  have hk' : k = ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)).length - 8 := by rw [List.length_map]; exact hk
  obtain ⟨-, -, harea, hwf⟩ := stk_facts hk' h0
  obtain ⟨pre, post, leak, h⟩ := pre_noTables h
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  · obtain ⟨hw, hrd, hwr, -, hres, -⟩ := h
    have hroom := abi_room hw
    rw [hwf] at hw
    refine ⟨hroom, hw.2, ?_, fun r hr q hq => ?_⟩
    · have hrd' : s.rd = _ := hrd
      rw [hrd', harea]
      simp only [List.map_cons, List.map_nil, Bool.false_and,
        List.filter_append, List.map_append, List.filter_cons, List.filter_nil, Bool.not_false, ite_true,
        List.getLast?_append, List.getLast?_singleton, Option.some_or]
    · have hr' : r ∈ s.rd ++ s.wr := hr
      have hrd' : s.rd = _ := hrd
      have hwr' : s.wr = _ := hwr
      rw [hrd', hwr'] at hr'
      rcases List.mem_append.mp hr' with hr | hr <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr <;>
        exact (hres q hq a (List.mem_filter.mp ha).1).symm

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

/-- The postcondition does not read the stack the function sets aside. -/
theorem argPost (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) {s u u' : State}
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s)
    (hq : (sig.contract (abi.withTables sig ts) pre post wa n leak).post s u) (hx : u'.gpr .r3 = u.gpr .r3)
    (hm : ∀ x, (∀ q ∈ abi.reserved n s, ¬ q.Contains x 1) → u'.mem x = u.mem x) :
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
      show Curry.apply _ post (v s) s.mem u'.mem ((u'.gpr .r3).setWidth _)
      rw [hx]
      refine hloc.onExit _ _ _ _ _ ((abi_len e s).trans (List.length_map _)) (fun b hb a ha => ?_) hpr hq
      exact (hm a fun q hq hc => hres q hq b (List.mem_append_left _ (List.mem_append_left _ hb)) a hc ha).symm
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

end


/-- A byte within `B ≤ d` bytes of `sp - d` is in the `d` bytes below `sp`. -/
theorem in_below {sp x : Addr} {d B : Nat} (hB : B ≤ d) (h : (x - (sp - BitVec.ofNat 64 d)).toNat < B) :
    (below sp d).Contains x 1 := by
  show (x - (sp - BitVec.ofNat 64 d)).toNat + 1 ≤ d
  omega_using [hB, h]

section
variable {K : Nat → Contract isa} {n k j : Nat}

/-- What `framedArgs k` needs of the contracts `K` of a function of which `k`
arguments are on the stack, for each number of bytes of stack: the argument
area is the region `j` from the end of the regions, apart from the stack the
function sets aside, and the contract holds, and says the same, `d` bytes
lower (`moved`), where the arguments are the same, and reads nothing of the
memory on return that the function sets aside. -/
structure ArgK (K : Nat → Contract isa) (k j : Nat) : Prop where
  pos : 0 < k
  lt : k < 120
  facts : ∀ {n s}, (K n).pre s → n ≤ s.sp.toNat ∧ s.sp.toNat + 96 + 8 * k ≤ 2 ^ 64 ∧ ArgsAt j k s ∧
    ∀ r ∈ s.rd ++ s.wr, ∀ q ∈ abi.reserved n s, r.Disjoint q
  mpre : ∀ {n d g f t}, 96 + 8 * k ≤ d → (∀ i < k, stackArg (moved d k g f t j) i = stackArg t i) →
    (K (n + d)).pre t → (K n).pre (moved d k g f t j)
  mpost : ∀ {n d g f t u}, (∀ i < k, stackArg (moved d k g f t j) i = stackArg t i) →
    (K n).post (moved d k g f t j) u → (K n).post t u
  mpub : ∀ {n d g f g' f' t₁ t₂}, (∀ i < k, stackArg (moved d k g f t₁ j) i = stackArg t₁ i) →
    (∀ i < k, stackArg (moved d k g' f' t₂ j) i = stackArg t₂ i) → (K n).pub t₁ t₂ →
    (K n).pub (moved d k g f t₁ j) (moved d k g' f' t₂ j)
  post : ∀ {n s u u'}, (K n).pre s → (K n).post s u → u'.gpr .r3 = u.gpr .r3 →
    (∀ x, (∀ q ∈ abi.reserved n s, ¬ q.Contains x 1) → u'.mem x = u.mem x) → (K n).post s u'
  post_eq : ∀ n m s u, (K n).post s u → (K m).post s u
  pub_eq : ∀ n m s₁ s₂, (K n).pub s₁ s₂ → (K m).pub s₁ s₂
  ret_eq : ∀ n m, (K n).retExt = (K m).retExt

/-- The arguments on the stack are public. -/
def ArgPubK (K : Nat → Contract isa) (k : Nat) : Prop :=
  ∀ {n s₁ s₂}, (K n).pub s₁ s₂ → ∀ i < k, stackArg s₁ i = stackArg s₂ i

/-- The ghost facts `framedArgs` needs, for code verified with `n` bytes of stack. -/
abbrev ArgGhostK (K : Nat → Contract isa) (n k : Nat) : Prop :=
  GhostOk (K (n + argSp k)) (K (n + argDrop k)) (n + argDrop k)

/-- The copies, and the facts about them the code's contract needs. -/
theorem argState_factsK (A : ArgK K k j) {s : State} (hs : (K (n + argDrop k)).pre s) :
    Stk (n + argDrop k) s (argCopy (argSp k) k s) ∧
      ∀ i < k, stackArg (argState k s j) i = stackArg (s.ovm (argCopy (argSp k) k s)) i := by
  have hb := argBytes_ge k
  have hS : argSp k = argBytes k + 32 := rfl
  have hD : argDrop k = argBytes k + 56 := rfl
  obtain ⟨hroom, hw, -, -⟩ := A.facts hs
  have hstk : Stk (n + argDrop k) s (argCopy (argSp k) k s) :=
    argCopy_stk (by omega_using [hb, hS]) (by omega_using [hS, hD]) hroom
  exact ⟨hstk, fun i hi => (argState_arg (by omega_using [hroom, hS, hD]) hw hi).trans
    (stackArg_ovm hstk (by omega_using [hi, hw])).symm⟩

/-- What `framedArgs k c` does from a state that meets the contract with `argDrop k` more bytes of stack, for code
`c` verified without them whose frames use at most `n` bytes. -/
theorem framedArgs_runsK {c : Prog isa}
    (h : ∀ s, (K n).pre s →
      ∃ t s', Exec isa c s t s' ∧ target.abiPreserved s s' ∧ (K n).post s s')
    (A : ArgK K k j) (g : ArgGhostK K n k)
    (hdep : c.ppc64leDepth ≤ n) {s : State}
    (hs : (K (n + argDrop k)).pre s) :
    ∃ t u m' m, (K n).pre (argState k s j) ∧
      Exec isa c (argState k s j) t u ∧ abiPreserved (argState k s j) u ∧
      Exec isa (framedArgs k c) s (argLeak k s t)
        (framedEnd s (argClosed k s u m') (lose m (s.sp - 32) 32 (argClosed k s u m').unknowns)) ∧
      (∀ x, ¬ ChainX k s x → m' x = u.mem x) ∧
      (∀ x, ChainX k s x → m' x = (ov (argCopy (argSp k) k s) ((s.mem.write (s.sp - BitVec.ofNat 64 (argSp k)) 8
        (s.sp - 32)))) x) ∧
      (∀ x, m x = if Saved s x then withRecord s x else (argClosed k s u m').mem x) ∧
      abiPreserved s (framedEnd s (argClosed k s u m') (lose m (s.sp - 32) 32 (argClosed k s u m').unknowns)) ∧
      (K (n + argDrop k)).post s
        (framedEnd s (argClosed k s u m') (lose m (s.sp - 32) 32 (argClosed k s u m').unknowns)) := by
  have hb := argBytes_ge k
  have hS : argSp k = argBytes k + 32 := rfl
  have hD : argDrop k = argBytes k + 56 := rfl
  obtain ⟨hroom, hw, hrd, hres⟩ := A.facts hs
  have hlt := s.sp.isLt
  have hN : n + argDrop k < 2 ^ 64 := Nat.lt_of_le_of_lt hroom hlt
  have hpos : 0 < n + argDrop k := by omega_using [hD]
  obtain ⟨hstk, ha⟩ := argState_factsK A hs
  have hp : (K n).pre (argState k s j) :=
    A.mpre (by omega_using [hb, hS]) ha (g.pre s _ hs hstk)
  obtain ⟨t, u, he, hab, hq⟩ := h _ hp
  have hbm : below s.sp (n + argDrop k) ∈ abi.reserved (n + argDrop k) s :=
    stackBelow_resv (by rw [stackBelow_pos _ hpos]; exact List.mem_singleton_self _)
  have hsl := slot_resv (s := s) hpos
  have hBN : ∀ {d}, d ≤ n + argDrop k → Region.Sub (below s.sp d) (below s.sp (n + argDrop k)) :=
    fun hd => below_sub hd hN
  have hsv : ∀ x, Saved s x → ∃ q ∈ abi.reserved (n + argDrop k) s, q.Contains x 1 := by
    intro x hx
    rcases saved_touched hx with hx | hx
    · exact ⟨_, hsl, hx⟩
    · exact ⟨_, hbm, hBN (by omega_using [hD]) x hx⟩
  obtain ⟨m', m, e, hm₁, hm₂, hm⟩ := framedArgs_run A.pos A.lt (by omega_using [hroom, hdep, hD]) hw hrd
    (fun r hr x hx hc => by obtain ⟨q, hq, hqx⟩ := hsv x hx; exact hres r hr q hq x hc hqx)
    (fun r hr x hx hc => hres r hr _ hbm x hc (hBN (by omega_using [hS, hD]) x hx)) he
  have husp : u.sp = s.sp - BitVec.ofNat 64 (argSp k) := hab.2.1
  refine ⟨t, u, m', m, hp, he, hab, e, hm₁, hm₂, hm, ⟨fun r hr => ?_, rfl, hab.2.2⟩, ?_⟩
  · have h11 : r ≠ .r11 := by rintro rfl; exact absurd hr (by decide)
    have h12 : r ≠ .r12 := by rintro rfl; exact absurd hr (by decide)
    have h0' : r ≠ .r0 := by rintro rfl; exact absurd hr (by decide)
    have := hab.1 r hr
    simp only [argState, moved, State.ovm, h11, h12, h0', ite_false] at this
    exact this
  · have hq' : (K (n + argDrop k)).post s u :=
      g.post s u _ hs hstk (A.mpost ha (A.post_eq _ _ _ _ hq))
    refine A.post hs hq' rfl fun x hx => ?_
    have hnb : ¬ (below s.sp (n + argDrop k)).Contains x 1 := fun hc => hx _ hbm hc
    have h32 : ¬ (x - (s.sp - 32)).toNat < 32 := fun hc =>
      hnb (hBN (d := 32) (by omega_using [hD]) x (in_below (Nat.le_refl _) hc))
    have hns : ¬ Saved s x := fun hc => by obtain ⟨q, hq, hqx⟩ := hsv x hc; exact hx q hq hqx
    have hcl : ¬ (x - u.sp).toNat < argBytes k := fun hc => by
      rw [husp] at hc
      exact hnb (hBN (d := argSp k) (by omega_using [hS, hD]) x (in_below (by omega_using [hS]) hc))
    have hcx : ¬ ChainX k s x := fun hc =>
      hnb (hBN (d := argSp k) (by omega_using [hS, hD]) x (in_below (by omega_using [hS]) hc))
    show lose m (s.sp - 32) 32 _ x = u.mem x
    simp only [lose, h32, ite_false, hm, hns, argClosed, hcl, hm₁ x hcx]

/-- Runs that agree on what is public agree on it where `framedArgs` runs its code. -/
theorem argState_pubK (A : ArgK K k j) (g : ArgGhostK K n k) {s₁ s₂ : State}
    (h₁ : (K (n + argDrop k)).pre s₁) (h₂ : (K (n + argDrop k)).pre s₂) (hp : (K (n + argDrop k)).pub s₁ s₂) :
    (K n).pub (argState k s₁ j) (argState k s₂ j) := by
  obtain ⟨k₁, a₁⟩ := argState_factsK A h₁
  obtain ⟨k₂, a₂⟩ := argState_factsK A h₂
  exact A.mpub a₁ a₂ (A.pub_eq _ _ _ _ (g.pub _ _ _ _ h₁ h₂ hp k₁ k₂))

/-- Code verified for a function of which `k` arguments are on the stack, whose frames use at most `n` bytes,
meets its contract in constant time as `framedArgs k` runs it, with `argDrop k` more bytes of stack. -/
theorem _root_.VG.Verified.framedArgsKPPC64LE {c : Prog isa}
    (h : Verified target c (K n)) (A : ArgK K k j) (g : ArgGhostK K n k) (hdep : c.ppc64leDepth ≤ n) :
    Verified target (framedArgs k c) (K (n + argDrop k)) := by
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, g.sat⟩
  · obtain ⟨t, u, m', m, -, -, -, e, -, -, -, ha, hq⟩ := framedArgs_runsK h.1 A g hdep hs
    exact ⟨_, _, e, ha, hq⟩
  · obtain ⟨u₁, v₁, m₁', m₁, p₁, f₁, -, x₁, -⟩ := framedArgs_runsK h.1 A g hdep h₁
    obtain ⟨u₂, v₂, m₂', m₂, p₂, f₂, -, x₂, -⟩ := framedArgs_runsK h.1 A g hdep h₂
    have hsp := g.sp _ _ hp
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, h.2.1 _ _ _ _ _ _ p₁ p₂ (argState_pubK A g h₁ h₂ hp) f₁ f₂]
    simp only [argLeak, addrs, inner, hsp]

end

section
variable {sig : Sig} {ts : List (String × List FnTable)} {wa : Bool} {n k : Nat}
  {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
  {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))}

/-- The ghost facts `framedArgs` needs, for code verified with `n` bytes of stack. -/
abbrev ArgGhost (sig : Sig) (ts : List (String × List FnTable)) (pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop))
    (post : sig.Post (abi.withTables sig ts).ptrBits) (wa : Bool) (n k : Nat)
    (leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))) : Prop :=
  GhostOk (sig.contract (abi.withTables sig ts) pre post wa (n + argSp k) leak)
    (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) (n + argDrop k)

/-- The copies, and the facts about them the code's contract needs. -/
theorem argState_facts (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) {s : State}
    (hs : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    Stk (n + argDrop k) s (argCopy (argSp k) k s) ∧
      ∀ i < k, stackArg (argState k s) i = stackArg (s.ovm (argCopy (argSp k) k s)) i := by
  have hb := argBytes_ge k
  have hS : argSp k = argBytes k + 32 := rfl
  have hD : argDrop k = argBytes k + 56 := rfl
  obtain ⟨hroom, hw, -, -⟩ := argPre hk h0 hs
  have hstk : Stk (n + argDrop k) s (argCopy (argSp k) k s) :=
    argCopy_stk (by omega_using [hb, hS]) (by omega_using [hS, hD]) hroom
  exact ⟨hstk, fun i hi => (argState_arg (by omega_using [hroom, hS, hD]) hw hi).trans
    (stackArg_ovm hstk (by omega_using [hi, hw])).symm⟩


/-- `ArgK` of a contract over `abi.withTables`. -/
theorem argK_tables (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 120) :
    ArgK (fun n => sig.contract (abi.withTables sig ts) pre post wa n leak) k 0 :=
  ⟨h0, hk', fun hs => let ⟨a, b, c, d⟩ := argPre hk h0 hs; ⟨a, b, argsAt_zero c, d⟩,
    fun hd ha h => moved_pre hk h0 hd ha h, fun ha h => moved_post hk ha h, fun h₁ h₂ h => moved_pub hk h₁ h₂ h,
    fun hs hq hx hm => argPost hloc hs hq hx hm, fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ => rfl⟩

/-- Code verified for a function of which `k` arguments are on the stack, whose frames use at most `n` bytes,
meets its contract in constant time as `framedArgs k` runs it, with `argDrop k` more bytes of stack. -/
theorem _root_.VG.Verified.framedArgsPPC64LE {c : Prog isa}
    (h : Verified target c (sig.contract (abi.withTables sig ts) pre post wa n leak))
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (ht : tablesFit sig.params ts = true)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 120) (hdep : c.ppc64leDepth ≤ n)
    (hsat : ∃ s, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    Verified target (framedArgs k c) (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) :=
  Verified.framedArgsKPPC64LE (K := fun n => sig.contract (abi.withTables sig ts) pre post wa n leak) h
    (argK_tables hloc hk h0 hk')
    (ghostOkT hloc (by show n + (argBytes k + 32) ≤ n + (argBytes k + 56); omega_using []) ht hsat) hdep

end

/-! ## The function returns without secret residue -/

theorem fa_argByte_eq (p x : Addr) :
    p + BitVec.ofNat 64 (8 * ((x - p).toNat / 8)) + BitVec.ofNat 64 ((x - p).toNat % 8) = x := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
    BitVec.sub_add_cancel]

/-- The bytes of the arguments on the stack are the same in runs that have the same arguments. -/
theorem argByte {k : Nat} {s₁ s₂ : State} (hs : s₁.sp = s₂.sp) (h : ∀ i < k, stackArg s₁ i = stackArg s₂ i) {x : Addr}
    (hx : (x - argAt s₁.sp).toNat < 8 * k) : s₁.mem x = s₂.mem x := by
  have hd : (x - argAt s₁.sp).toNat / 8 < k := Nat.div_lt_of_lt_mul hx
  have hr : (x - argAt s₁.sp).toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have h := h _ hd
  simp only [stackArg, stackArgAddr_argAt, Mem.readW] at h
  have h : s₁.mem.read (argAt s₁.sp + BitVec.ofNat 64 (8 * ((x - argAt s₁.sp).toNat / 8))) 8 =
      s₂.mem.read (argAt s₂.sp + BitVec.ofNat 64 (8 * ((x - argAt s₁.sp).toNat / 8))) 8 := by
    simpa only [BitVec.setWidth_eq] using h
  have h := congrArg (BitVec.extractLsb' (8 * ((x - argAt s₁.sp).toNat % 8)) 8) h
  rw [Mem.extractLsb'_read _ _ hr, Mem.extractLsb'_read _ _ hr, ← hs, fa_argByte_eq] at h
  exact h

theorem fa_sub_add_sub (x p d : Addr) : x + d - p = x - (p - d) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg x, BitVec.neg_sub, BitVec.add_assoc,
    BitVec.add_comm d]

section
variable {K : Nat → Contract isa} {n k j : Nat}

/-- `framedArgs k`'s states agree outside their regions where the caller's do, if their arguments on the stack
are public. -/
theorem argState_outsideK (A : ArgK K k j) (hP : ArgPubK K k) {s₁ s₂ : State}
    (h₁ : (K (n + argDrop k)).pre s₁)
    (hp : (K (n + argDrop k)).pub s₁ s₂)
    (hsp : s₁.sp = s₂.sp) (ho : Outside 0 s₁ s₂) :
    Outside 0 (argState k s₁ j) (argState k s₂ j) ∧
      ∀ x, (∀ r ∈ otherRd j s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → (argState k s₁ j).mem x = (argState k s₂ j).mem x := by
  have h0 := A.pos
  have hb := argBytes_ge k
  have hS : argSp k = argBytes k + 32 := rfl
  have hD : argDrop k = argBytes k + 56 := rfl
  obtain ⟨hroom, hw, hrd, -⟩ := A.facts h₁
  have hlt := s₁.sp.isLt
  have hargs := fun i hi => hP hp (i := i) hi
  obtain ⟨o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈, o₉, o₁₀⟩ := ho
  have hsp' : argSp k ≤ s₁.sp.toNat := by omega_using [hroom, hS, hD]
  -- The memory outside the regions but the arguments' area, which is public.
  have hmem : ∀ x, (∀ r ∈ otherRd j s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → s₁.mem x = s₂.mem x := fun x hx => by
    by_cases hc : (x - argAt s₁.sp).toNat < 8 * k
    · exact argByte hsp hargs hc
    · refine o₁₀ x fun r hr => ?_
      rcases List.mem_append.mp hr with hr | hr
      · rcases hrd.cases hr with hr | hr
        · exact hx r (List.mem_append_left _ hr)
        · rw [hr]; exact fun h => hc (Nat.lt_of_succ_le h)
      · exact hx r (List.mem_append_right _ hr)
  have hcopy : ∀ x, (∀ r ∈ otherRd j s₁.rd ++ s₁.wr, ¬ r.Contains x 1) →
      (argState k s₁ j).mem x = (argState k s₂ j).mem x := fun x hx => by
    have e : argAt (s₂.sp - BitVec.ofNat 64 (argSp k)) = argAt (s₁.sp - BitVec.ofNat 64 (argSp k)) := by rw [hsp]
    by_cases hc : (x - argAt (s₁.sp - BitVec.ofNat 64 (argSp k))).toNat < 8 * k
    · have hy : x + BitVec.ofNat 64 (argSp k) - argAt s₁.sp = x - argAt (s₁.sp - BitVec.ofNat 64 (argSp k)) := by
        rw [argAt_sub, fa_sub_add_sub]
      have : s₁.mem (x + BitVec.ofNat 64 (argSp k)) = s₂.mem (x + BitVec.ofNat 64 (argSp k)) :=
        argByte hsp hargs (by rw [hy]; exact hc)
      show ov _ _ x = ov _ _ x
      simp only [ov, argCopy, e, hc, ite_true, Option.getD_some, this]
    · show ov _ _ x = ov _ _ x
      simp only [ov, argCopy, e, hc, ite_false, Option.getD_none]
      exact hmem x hx
  refine ⟨⟨by simp only [argState, moved, State.ovm, o₁, hsp], o₂, fun r hr => ?_, ?_, o₅, o₆, o₇,
    by simp only [argState, moved, State.ovm, hsp], o₉, fun x hx => hcopy x fun r hr' => hx r ?_⟩, hcopy⟩
  · simp only [argState, moved, State.ovm, hargs (k - 1) (by omega_using [h0]), hsp, o₇]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact o₃ r hr
  · simp only [argState, moved, State.ovm, show (Reg.r3 = .r11) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩,
      show (Reg.r3 = .r12) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩,
      show (Reg.r3 = .r0) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩, ite_false]
    exact o₄
  · rcases List.mem_append.mp hr' with hr' | hr'
    · exact List.mem_append_left _ (relocArgs_of_other hr')
    · exact List.mem_append_right _ hr'

/-- Code verified for a function of which `k` arguments are on the stack, all public, that returns without secret
residue, does as `framedArgs k` runs it, with `argDrop k` more bytes of stack, if the frames it opens fit in its
`n` bytes. -/
theorem framedArgs_keptK {c : Prog isa} {rb : Nat}
    (h : VerifiedScrubbed target c (K n) rb) (A : ArgK K k j) (hP : ArgPubK K k) (g : ArgGhostK K n k)
    (hy : ∀ s₁ s₂, (K n).pub s₁ s₂ →
      ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hdep : c.ppc64leDepth ≤ n) :
    VerifiedScrubbed target (framedArgs k c) (K (n + argDrop k)) rb := by
  obtain ⟨hv, hres, hret, -⟩ := h
  have hrun := fun s => framedArgs_runsK (s := s) hv.1 A g hdep
  have hS : argSp k = argBytes k + 32 := rfl
  have hD : argDrop k = argBytes k + 56 := rfl
  have hb := argBytes_ge k
  refine ⟨hv.framedArgsKPPC64LE A g hdep,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu hd e₁ e₂ => ?_, ?_, Code.fpSafe_of_forall (fun _ => rfl) _⟩
  · obtain ⟨u₁, v₁, m₁', m₁, p₁, f₁, -, x₁, c₁, cc₁, w₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, v₂, m₂', m₂, p₂, f₂, -, x₂, c₂, cc₂, w₂, -⟩ := hrun s₂ h₂
    obtain ⟨hroom, hw, -, -⟩ := A.facts h₁
    have hlt := s₁.sp.isLt
    have hsp := g.sp _ _ hp
    have hp' := argState_pubK A g h₁ h₂ hp
    obtain ⟨hout, hmo⟩ := argState_outsideK A hP h₁ hp hsp ho
    have ht' := hv.2.1 _ _ _ _ _ _ p₁ p₂ hp' f₁ f₂
    have hT : (argState k s₁ j).sp.toNat = s₁.sp.toNat - argSp k :=
      toNat_sub_ofNat' (a := s₁.sp) (k := argSp k) (by omega_using [hroom, hS, hD])
    obtain ⟨-, hun, hag⟩ :=
      Exec.agreeS (R := otherRd j s₁.rd ++ s₁.wr) (L := 0) (T := (argState k s₁ j).sp) f₁ [] [] f₂
        (hy _ _ hp') hout.2.2.2.2.2.2.2.1 hout.2.1 hu (fun r hr => .inl (List.mem_append_right _ hr))
        (by rw [hT]; show 0 + _ ≤ _; omega_using [hroom, hdep, hS, hD]) (Nat.le_refl _)
        (fun x hx _ => hmo x hx) (by rw [ht'])
    have hr := hres _ _ _ _ _ _ p₁ p₂ hp' hout hu hd f₁ f₂
    obtain ⟨hrd, hwr, husp⟩ := Exec.rdwr f₁
    obtain ⟨-, -, husp₂⟩ := Exec.rdwr f₂
    have hsp₁ : v₁.sp = v₂.sp := hr.2.2.2.2.2.2.2.1
    -- The memory the code returns with agrees outside the caller's regions.
    have hv : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → v₁.mem x = v₂.mem x := fun x hx => by
      by_cases hc : (x - argAt (s₁.sp - BitVec.ofNat 64 (argSp k))).toNat < 8 * k
      · refine hag x (fun r hr' => hx r ?_) fun hz => ?_
        · rcases List.mem_append.mp hr' with hr' | hr'
          · exact List.mem_append_left _ (otherRd_sub hr')
          · exact List.mem_append_right _ hr'
        · have ha := argAt_sub_toNat (p := s₁.sp) (d := argSp k) (by omega_using [hS, hb])
            (by omega_using [hroom, hS, hD])
          have hq := (sub_lt_iff (by rw [ha]; omega_using [hroom, hS, hD, hb, hlt, hw])).mp hc
          rw [ha] at hq
          simp only [InZ] at hz
          rw [hT] at hz
          omega_using [hz, hq]
      · refine hr.2.2.2.2.2.2.2.2.2 x fun r hr' => ?_
        rw [hrd, hwr] at hr'
        simp only [argState, moved, State.ovm] at hr'
        rcases List.mem_append.mp hr' with hr' | hr'
        · rcases mem_relocArgs hr' with hr' | hr'
          · exact hx r (List.mem_append_left _ (otherRd_sub hr'))
          · rw [hr']; exact fun h => hc (Nat.lt_of_succ_le h)
        · exact hx r (List.mem_append_right _ hr')
    have hcm : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → m₁' x = m₂' x := fun x hx => by
      have hX : ChainX k s₂ x ↔ ChainX k s₁ x := by unfold ChainX; rw [hsp]
      by_cases hc : ChainX k s₁ x
      · have hn : ∀ s : State, s.sp = s₁.sp → ChainX k s x → argCopy (argSp k) k s x = none := by
          intro s hs hcs
          have hss : argSp k ≤ s.sp.toNat := by rw [hs]; omega_using [hroom, hS, hD]
          have hcs := (chainX_iff hss).mp hcs
          simp only [argCopy]
          split
          · next hq =>
            exfalso
            have ha := argAt_sub_toNat (p := s.sp) (d := argSp k) (by omega_using [hS, hb])
              (by rw [hs]; omega_using [hroom, hS, hD])
            rw [sub_lt_iff (by rw [ha, hs]; omega_using [hroom, hS, hD, hb, hlt, hw]), ha] at hq
            omega_using [hq, hcs]
          · rfl
        rw [cc₁ x hc, cc₂ x (hX.mpr hc)]
        have hc₂ := hX.mpr hc
        unfold ChainX at hc hc₂
        simp only [ov, hn s₁ rfl ((hX.mp hc₂)), hn s₂ hsp.symm hc₂, Option.getD_none, Mem.write, hc₂, ite_true, hsp]
      · rw [c₁ x hc, c₂ x (mt hX.mp hc)]; exact hv x hx
    have hcl : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) →
        (argClosed k s₁ v₁ m₁').mem x = (argClosed k s₂ v₂ m₂').mem x := fun x hx => by
      show lose m₁' v₁.sp _ v₁.unknowns x = lose m₂' v₂.sp _ v₂.unknowns x
      simp only [lose, hsp₁, hun, hcm x hx]
    have hcO : Outside rb (argClosed k s₁ v₁ m₁') (argClosed k s₂ v₂ m₂') := by
      obtain ⟨-, -, r₃, r₄, r₅, r₆, r₇, r₈, r₉, -⟩ := hr
      exact ⟨ho.1, ho.2.1, r₃, r₄, r₅, r₆, r₇, by simp only [argClosed, r₈], r₉, hcl⟩
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    refine ho.framedEnd hcO fun x hx => ?_
    have hm : m₁ x = m₂ x := by
      have hSv : Saved s₂ x = Saved s₁ x := by unfold Saved lrSlot chain; rw [hsp]
      rw [w₁, w₂]
      by_cases hx' : Saved s₁ x
      · rw [ite_eq_left hx', ite_eq_left (by rw [hSv]; exact hx')]
        simp only [withRecord, Mem.write]
        rw [ho.2.2.2.2.2.2.1, hsp, ho.2.2.2.2.2.2.2.2.2 x hx]
      · rw [ite_eq_right hx', ite_eq_right (by rw [hSv]; exact hx')]
        exact hcl x hx
    have hu' : (argClosed k s₁ v₁ m₁').unknowns = (argClosed k s₂ v₂ m₂').unknowns := by simp only [argClosed, hun]
    simp only [lose, hm, hu', hsp]
  · intro ty f h₁ h₂ s t s' hs e
    obtain ⟨u, v, m', m, hp, x, -, x', -⟩ := hrun s hs
    rw [(Exec.det e x').2]
    have := hret ty f h₁ ((A.ret_eq _ _).trans h₂) _ _ _ hp x
    exact this

end

section
variable {sig : Sig} {ts : List (String × List FnTable)} {wa : Bool} {n k : Nat}
  {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
  {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))}

/-- Code verified for a function of which `k` arguments are on the stack, all public, that returns without secret
residue, does as `framedArgs k` runs it, with `argDrop k` more bytes of stack, if the frames it opens fit in its
`n` bytes. -/
theorem framedArgs_kept {c : Prog isa} {rb : Nat}
    (h : VerifiedScrubbed target c (sig.contract (abi.withTables sig ts) pre post wa n leak) rb)
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (ht : tablesFit sig.params ts = true)
    (hy : ∀ s₁ s₂, (sig.contract (abi.withTables sig ts) pre post wa n leak).pub s₁ s₂ →
      ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hdep : c.ppc64leDepth ≤ n)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 120) (hpub : stackPub sig = true)
    (hsat : ∃ s, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    VerifiedScrubbed target (framedArgs k c) (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) rb :=
  framedArgs_keptK (K := fun n => sig.contract (abi.withTables sig ts) pre post wa n leak) h
    (argK_tables hloc hk h0 hk') (fun hp i hi => argPub hk h0 hpub hp hi)
    (ghostOkT hloc (by show n + (argBytes k + 32) ≤ n + (argBytes k + 56); omega_using []) ht hsat) hy hdep

end

/-! ## The theorems a function's proof uses -/

/-- A state that meets a contract meets it with `m` bytes of stack, if they lie
below the stack pointer and apart from its regions, as does the doubleword where
`framed` saves the return address: what gives a state that meets the contract of
a function in its frame from one that meets the function's own. -/
theorem pre_stack_grow {sig : Sig} {ts : List (String × List FnTable)}
    {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)}
    {post : sig.Post (abi.withTables sig ts).ptrBits}
    {wa : Bool} {n m : Nat} {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s) (hm : 0 < m ∧ m ≤ s.sp.toNat)
    (hd : (s.rd ++ s.wr).all (Region.sep ⟨s.sp - BitVec.ofNat 64 m, m⟩) = true)
    (hl : (s.rd ++ s.wr).all (Region.sep ⟨s.sp + 16, 8⟩) = true) :
    (sig.contract (abi.withTables sig ts) pre post wa m leak).pre s := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega_using [hm]⟩
  have hwf : ∀ {ws : List Nat}, abi.wf ws n s → abi.wf ws (m' + 1) s := fun {ws} h => by
    simp only [abi] at h ⊢
    split at h
    · next hl => simp only [hl, ↓reduceIte]; exact hm.2
    · next hl => simp only [hl, ↓reduceIte]; exact ⟨hm.2, h.2⟩
  have hres : ∀ r ∈ abi.reserved (m' + 1) s, ∀ b ∈ s.rd ++ s.wr, r.Disjoint b := by
    intro r hr b hb
    simp only [abi, stackBelow, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Region.disjoint_of_sep (List.all_eq_true.mp hd b hb)
    · exact Region.disjoint_of_sep (List.all_eq_true.mp hl b hb)
  cases ts with
  | nil =>
    simp only [Sig.contract] at h ⊢
    revert h
    split
    · exact id
    · intro h
      obtain ⟨hw, hrd, hwr, hp, -, hb, ha⟩ := h
      refine ⟨hwf hw, hrd, hwr, hp, fun r hr a ha' => hres r hr a.1 ?_, hb, ha⟩
      rcases hb2 : a.2 with _ | _
      · refine List.mem_append_left _ ?_
        change a.1 ∈ (abi.withTables sig []).rd s
        rw [hrd]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha', by simp [hb2]⟩, rfl⟩
      · refine List.mem_append_right _ ?_
        change a.1 ∈ (abi.withTables sig []).wr s
        rw [hwr]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha', by simp [hb2]⟩, rfl⟩
  | cons t ts =>
    simp only [Sig.contract] at h ⊢
    revert h
    split
    · exact id
    · intro h
      obtain ⟨⟨hw, htb⟩, hrd, hwr, hp, -, hb, ha⟩ := h
      refine ⟨⟨hwf hw, htb⟩, hrd, hwr, hp, fun r hr a ha' => hres r hr a.1 ?_, hb, ha⟩
      rcases hb2 : a.2 with _ | _
      · refine List.mem_append_left _ ?_
        change a.1 ∈ (abi.withTables sig (t :: ts)).rd s
        rw [hrd]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha', by simp [hb2]⟩, rfl⟩
      · refine List.mem_append_right _ ?_
        change a.1 ∈ (abi.withTables sig (t :: ts)).wr s
        rw [hwr]; exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha', by simp [hb2]⟩, rfl⟩

/-- `Verified.framedArgsPPC64LE`, for a contract that is `EntryLocal` (`LocalContract`). -/
theorem _root_.VG.Verified.framedArgsLPPC64LE {sig : Sig} {ts : List (String × List FnTable)} {K : Nat → Contract isa}
    {W N k : Nat} {c : Prog isa}
    (hl : LocalContract (abi.withTables sig ts) sig K) (h : Verified target c (K W))
    (hsat : ∃ s, (K N).pre s) (hdep : c.ppc64leDepth ≤ W) (hN : N = W + argDrop k := by decide)
    (hk : k = (sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide)
    (hk' : k < 120 := by decide) (ht : tablesFit sig.params ts = true := by decide) :
    Verified target (framedArgs k c) (K N) := by
  subst hN
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  rw [hK] at h hsat ⊢
  exact h.framedArgsPPC64LE hloc ht hk h0 hk' hdep hsat

/-- A function of which `k` arguments are on the stack, all public, whose cleanup is `scrubAll`, in its frame
(`framedArgs`), with `argDrop k` more bytes of stack: from the proof of the code with its cleanup, the check of the
code the cleanup needs (`scrubSide`), its contracts' locality (`LocalContract`), and a state that meets the
contract with the larger stack. -/
theorem framedArgsScrubbedAll {sig : Sig} {ts : List (String × List FnTable)} {K : Nat → Contract isa}
    {code : Prog isa} {cl : Impl.Scrub.PPC64LE.Clear} {d W rb N k : Nat}
    (hl : LocalContract (abi.withTables sig ts) sig K)
    (h : VerifiedScrubbed target (Impl.Scrub.PPC64LE.scrubAll rb d cl code) (K W) rb)
    (hs : scrubSide code d rb cl ts = true) (hsat : ∃ s, (K N).pre s) (hN : N = W + argDrop k := by decide)
    (hd : d ≤ W := by decide)
    (hk : k = (sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide)
    (hk' : k < 120 := by decide) (hpub : stackPub sig = true := by decide)
    (ht : tablesFit sig.params ts = true := by decide) :
    VerifiedScrubbed target (framedArgs k (Impl.Scrub.PPC64LE.scrubAll rb d cl code)) (K N) rb := by
  subst hN
  have hdep := depth_of_scrubSide hs
  have hkb : keepsB code cl (tableFns ts) = true := by
    simp only [scrubSide, Bool.and_eq_true] at hs; exact hs.1.2
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  rw [hK] at h hsat ⊢
  exact framedArgs_kept h hloc ht
    (fun _ _ hp n hn => tables_pub_syms (contract_pub hp) n (inames_of_keepsB hkb n (by rwa [inames_scrubAll] at hn)))
    (Nat.le_trans hdep hd) hk h0 hk' hpub hsat

end VG.PPC64LE
